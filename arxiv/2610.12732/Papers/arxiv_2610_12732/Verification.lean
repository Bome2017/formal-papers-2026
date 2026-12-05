module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueyang Zhong, Jun Li, Senthil
   Veeraraghavan, "Childcare Waitlists", arXiv:2610.12732v1, https://arxiv.org/abs/2610.12732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12732.WaitlistDefs

import Mathlib.Analysis.Convex.Deriv

/-!
# Waitlist Verification Equilibrium Definitions and Root Properties

Formalizes the equilibrium definitions and capacity-balance root characterization from Section 4
and Appendix A.4 of Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`). Waitlist composition,
throughput parameterization, and optimal review policy are developed in
`VerificationComposition` and `VerificationOptimal`.

## Main declarations

* `waitVerify`, `alphaVerify`: equilibrium wait and acceptance probability under verification.
* `verifyActiveQueueAt`, `verifyPhantomQueueAt`, `verifyUtilizationAt`, `verifyThroughputAt`,
  `verifyTotalCostAt`, `verifyCostDeriv`, `optVerifyThroughput`, `optVerifyFreq`: steady-state
  queues, utilization, throughput, cost, derivative, and optimal review definitions.
* `psiVerify_continuousOn`, `psiVerify_strictAntiOn`, `waitVerify_pos`, `waitVerify_bounds`,
  `waitVerify_zero`, `waitVerify_strictAntiOn`, `alphaVerify_pos`, `alphaVerify_lt_one`: basic
  equilibrium monotonicity and positivity properties.

## Source correspondence

* `sec4-verification.tex` and `A4-verification.tex`:
  `eq:alpha_nu`, `eq:capacity_const-alt`, `eq:AP_nu`, `eq:U`, `eq:reverify_cost`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology

/-! ### Auxiliary Algebra and Capacity Residual `psiVerify` -/

private lemma psiVerify_eq_split {κ δ γ lam p₀ θ w x : ℝ} (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hθw : 1 + θ * w ≠ 0) : psiVerify κ δ γ lam p₀ θ w x = lam * p₀ / δ / (1 + θ * w) +
      lam / γ * (1 - (1 - p₀ / (1 + θ * w)) * (1 - 1 / (1 + x * w))) - κ := by
  rw [psiVerify_def]; field_simp [hδ, hγ, hθw]; ring

/-- Under the standing verification regime, `0 < eMin < eMax`. -/
theorem throughput_bounds {κ δ γ lam p₀ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀_le : p₀ ≤ 1) (hlam_lt : lam < κ * γ) (hcap : κ * γ * δ / (γ + δ) < lam * p₀) :
    0 < verifyThroughputMin κ δ γ lam ∧
      verifyThroughputMin κ δ γ lam < verifyThroughputMax κ δ γ := by
  rw [verifyThroughputMin_def, verifyThroughputMax_def]
  have hmin : 0 < δ * (κ - lam / γ) := mul_pos hδ (sub_pos.mpr ((div_lt_iff₀ hγ).mpr hlam_lt))
  have hlam_ge := (div_lt_iff₀ (add_pos hγ hδ)).mp
    (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le))
  refine ⟨hmin, (lt_div_iff₀ (add_pos hγ hδ)).mpr ?_⟩
  have hdiff : 0 < lam * (γ + δ) - κ * γ * δ := sub_pos.mpr hlam_ge
  have hident : κ * γ * δ - δ * (κ - lam / γ) * (γ + δ) =
      δ / γ * (lam * (γ + δ) - κ * γ * δ) := by field_simp [hγ.ne']; ring
  rw [← sub_pos, hident]; positivity

private lemma wInf_bounds {κ δ γ lam p₀ θ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) :
    0 < (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ ∧
      (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ <
        (lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ := by
  obtain ⟨hmin_pos, hmin_lt⟩ := throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap
  rw [verifyThroughputMin_def] at hmin_pos hmin_lt; rw [verifyThroughputMax_def] at hmin_lt
  rw [div_lt_iff₀ (by positivity)] at hcap
  refine ⟨div_pos (sub_pos.mpr ((one_lt_div (by positivity)).mpr (by linarith))) hθ,
    div_lt_div_of_pos_right (sub_lt_sub_right ?_ 1) hθ⟩
  have heq : lam * p₀ * (γ + δ) / (κ * γ * δ) = lam * p₀ / (κ * γ * δ / (γ + δ)) := by
    field_simp [(add_pos hγ hδ).ne', hδ.ne', hγ.ne']
  rw [heq]; exact div_lt_div_of_pos_left (mul_pos hlam hp₀) hmin_pos hmin_lt

/-- Positivity of `κ * γ - (1 + γ / δ) * e` for `e < verifyThroughputMax κ δ γ`. -/
theorem aFactor_pos {κ δ γ e : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (he : e < verifyThroughputMax κ δ γ) : 0 < κ * γ - (1 + γ / δ) * e := by
  rw [verifyThroughputMax_def] at he
  have hmul := mul_lt_mul_of_pos_left he (show 0 < 1 + γ / δ by positivity)
  have heq : (1 + γ / δ) * (κ * γ * δ / (γ + δ)) = κ * γ := by
    field_simp [hδ.ne', (add_pos hγ hδ).ne']; ring
  linarith

/-- `psiVerify` is continuous in `w` on `[0, ∞)` when `0 ≤ θ` and `0 ≤ x`. -/
theorem psiVerify_continuousOn {κ δ γ lam p₀ θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    ContinuousOn (fun w ↦ psiVerify κ δ γ lam p₀ θ w x) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun w ↦ lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) +
      lam * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) / γ - κ) (Set.Ici 0) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop)
        fun w (hw : 0 ≤ w) ↦ by positivity) continuousOn_const
    · exact ContinuousOn.div_const (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun w (hw : 0 ≤ w) ↦ by positivity) _
  exact hcont.congr fun w _ ↦ by rw [psiVerify_def]

/-- `psiVerify` is strictly decreasing in `w` on `(0, ∞)` for any `x ≥ 0`. -/
theorem psiVerify_strictAntiOn {δ γ lam p₀ θ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hx : 0 ≤ x) (κ : ℝ) :
    StrictAntiOn (fun w ↦ psiVerify κ δ γ lam p₀ θ w x) (Set.Ioi 0) := by
  intro w₁ (hw₁ : 0 < w₁) w₂ (hw₂ : 0 < w₂) hlt
  have hθw₁ : 0 < 1 + θ * w₁ := by positivity
  have hxw₁ : 0 < 1 + x * w₁ := by positivity
  have hθw₂ : 0 < 1 + θ * w₂ := by positivity
  dsimp only
  rw [psiVerify_eq_split hδ.ne' hγ.ne' hθw₁.ne', psiVerify_eq_split hδ.ne' hγ.ne' hθw₂.ne']
  have h1 : lam * p₀ / δ / (1 + θ * w₂) < lam * p₀ / δ / (1 + θ * w₁) :=
    div_lt_div_of_pos_left (by positivity) hθw₁ (by linarith [mul_lt_mul_of_pos_left hlt hθ])
  have h2a : 0 ≤ 1 - p₀ / (1 + θ * w₁) :=
    sub_nonneg.mpr ((div_le_one hθw₁).mpr (by linarith [mul_nonneg hθ.le hw₁.le]))
  have h2b : 1 - p₀ / (1 + θ * w₁) ≤ 1 - p₀ / (1 + θ * w₂) := sub_le_sub_left
    (div_le_div_of_nonneg_left hp₀.le hθw₁ (by linarith [mul_lt_mul_of_pos_left hlt hθ])) 1
  have h3a : 0 ≤ 1 - 1 / (1 + x * w₁) :=
    sub_nonneg.mpr ((div_le_one hxw₁).mpr (by linarith [mul_nonneg hx hw₁.le]))
  have h3b : 1 - 1 / (1 + x * w₁) ≤ 1 - 1 / (1 + x * w₂) := sub_le_sub_left
    (div_le_div_of_nonneg_left zero_le_one hxw₁
      (by linarith [mul_le_mul_of_nonneg_left hlt.le hx])) 1
  have h2 : lam / γ * (1 - (1 - p₀ / (1 + θ * w₂)) * (1 - 1 / (1 + x * w₂))) ≤
      lam / γ * (1 - (1 - p₀ / (1 + θ * w₁)) * (1 - 1 / (1 + x * w₁))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul h2b h3b h3a (h2a.trans h2b)) 1)
      (div_pos hlam hγ).le
  linarith

/-- `psiVerify` is strictly decreasing in `x` on `[0, ∞)` whenever `w > 0`. -/
theorem psiVerify_strictAntiOn_x {γ lam p₀ θ w : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hw : 0 < w) (κ δ : ℝ) :
    StrictAntiOn (fun x ↦ psiVerify κ δ γ lam p₀ θ w x) (Set.Ici 0) := by
  intro x₁ (hx₁ : 0 ≤ x₁) x₂ (hx₂ : 0 ≤ x₂) hlt; dsimp only; rw [psiVerify_def, psiVerify_def]
  have hnum : 0 < lam * (1 - p₀ + θ * w) := mul_pos hlam (by linarith [mul_pos hθ hw])
  have hden1 : 0 < (1 + θ * w) * (1 + x₁ * w) := by positivity
  have hden_lt : (1 + θ * w) * (1 + x₁ * w) < (1 + θ * w) * (1 + x₂ * w) :=
    mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_right hlt hw]) (by positivity)
  linarith [div_lt_div_of_pos_right (div_lt_div_of_pos_left hnum hden1 hden_lt) hγ]

/-- At `w = 0`, `psiVerify` is strictly positive for any `x`. -/
theorem psiVerify_zero_pos {κ δ γ lam p₀ θ : ℝ} (x : ℝ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1) (hcap : κ * γ * δ / (γ + δ) < lam * p₀) :
    0 < psiVerify κ δ γ lam p₀ θ 0 x := by
  rw [psiVerify_def]; simp only [mul_zero, add_zero, one_mul, div_one]
  have hval : lam * p₀ * (δ⁻¹ + γ⁻¹) + lam * (1 - p₀) / γ - κ = lam * p₀ / δ + lam / γ - κ := by
    field_simp [hδ.ne', hγ.ne']; ring
  rw [hval]; have hlg := div_le_div_of_nonneg_right (mul_le_of_le_one_right hlam.le hp₀_le) hγ.le
  rw [div_lt_iff₀ (add_pos hγ hδ)] at hcap
  have hsum : lam * p₀ / δ + lam * p₀ / γ = lam * p₀ * (γ + δ) / (γ * δ) := by
    field_simp [hδ.ne', hγ.ne']
  have hk : κ < lam * p₀ * (γ + δ) / (γ * δ) := (lt_div_iff₀ (mul_pos hγ hδ)).mpr (by linarith)
  linarith

private lemma tendsto_inv_one_add_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦ (1 + c * w)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hc))

private lemma tendsto_psiVerify_parts {p₀ θ : ℝ} (hθ : 0 < θ) (c₁ : ℝ) :
    Tendsto (fun w ↦ c₁ * (1 + θ * w)⁻¹) atTop (nhds 0) ∧
      Tendsto (fun w ↦ 1 - p₀ * (1 + θ * w)⁻¹) atTop (nhds 1) := by
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := c₁)).mul (tendsto_inv_one_add_mul_atTop hθ)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := p₀)).mul (tendsto_inv_one_add_mul_atTop hθ))

/-- As `w → ∞` with `x > 0`, `psiVerify` tends to `-κ < 0`. -/
theorem tendsto_psiVerify_atTop_of_pos {κ δ γ lam p₀ θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    Tendsto (fun w ↦ psiVerify κ δ γ lam p₀ θ w x) atTop (nhds (-κ)) := by
  obtain ⟨h1, hsub⟩ := tendsto_psiVerify_parts (p₀ := p₀) hθ (lam * p₀ * (δ⁻¹ + γ⁻¹))
  have h2 := ((tendsto_const_nhds (x := lam / γ)).mul hsub).mul (tendsto_inv_one_add_mul_atTop hx)
  have hsum : Tendsto (fun w ↦ lam * p₀ * (δ⁻¹ + γ⁻¹) * (1 + θ * w)⁻¹ +
      (lam / γ) * (1 - p₀ * (1 + θ * w)⁻¹) * (1 + x * w)⁻¹ - κ) atTop (nhds (-κ)) := by
    simpa using (h1.add h2).sub (tendsto_const_nhds (x := κ))
  refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [psiVerify_def]
  field_simp [(by positivity : 1 + θ * w ≠ 0), (by positivity : 1 + x * w ≠ 0)]; ring

/-- As `w → ∞` with `x = 0`, `psiVerify` tends to `lam / γ - κ < 0`. -/
theorem tendsto_psiVerify_atTop_zero {κ δ γ lam p₀ θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun w ↦ psiVerify κ δ γ lam p₀ θ w 0) atTop (nhds (lam / γ - κ)) := by
  obtain ⟨h1, hsub⟩ := tendsto_psiVerify_parts (p₀ := p₀) hθ (lam * p₀ * (δ⁻¹ + γ⁻¹))
  have h2 := (tendsto_const_nhds (x := lam / γ)).mul hsub
  have hsum : Tendsto (fun w ↦ lam * p₀ * (δ⁻¹ + γ⁻¹) * (1 + θ * w)⁻¹ +
      (lam / γ) * (1 - p₀ * (1 + θ * w)⁻¹) - κ) atTop (nhds (lam / γ - κ)) := by
    simpa using (h1.add h2).sub (tendsto_const_nhds (x := κ))
  refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [psiVerify_def]; field_simp [(by positivity : 1 + θ * w ≠ 0)]; ring

/-! ### Equilibrium Definitions -/

/-- Equilibrium expected waiting time `W(ν)` under waitlist verification at frequency `ν`. -/
def waitVerify (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  sSup {w : ℝ | 0 < w ∧ 0 ≤ psiVerify κ δ γ lam p₀ θ w (φ * ν)}
theorem waitVerify_def (κ δ γ lam p₀ θ φ ν : ℝ) : waitVerify κ δ γ lam p₀ θ φ ν =
    sSup {w : ℝ | 0 < w ∧ 0 ≤ psiVerify κ δ γ lam p₀ θ w (φ * ν)} := rfl

/-- Equilibrium average acceptance probability `α*(ν)` under waitlist verification. -/
def alphaVerify (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  verifyAlphaOf p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν)
theorem alphaVerify_def (κ δ γ lam p₀ θ φ ν : ℝ) : alphaVerify κ δ γ lam p₀ θ φ ν =
    verifyAlphaOf p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν) := rfl

/-- Steady-state active waitlist `Q_a(ν)` under verification at frequency `ν`. -/
def verifyActiveQueueAt (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  verifyActiveQueue lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν)
theorem verifyActiveQueueAt_def (κ δ γ lam p₀ θ φ ν : ℝ) :
    verifyActiveQueueAt κ δ γ lam p₀ θ φ ν =
      verifyActiveQueue lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) := rfl

/-- Steady-state phantom waitlist `Q_p(ν)` under verification at frequency `ν`. -/
def verifyPhantomQueueAt (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  verifyPhantomQueue lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν)
theorem verifyPhantomQueueAt_def (κ δ γ lam p₀ θ φ ν : ℝ) :
    verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν =
      verifyPhantomQueue lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν) := rfl

/-- Steady-state slot utilization `U(ν)` under verification at frequency `ν`. -/
def verifyUtilizationAt (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  verifyUtilization κ δ lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν)
theorem verifyUtilizationAt_def (κ δ γ lam p₀ θ φ ν : ℝ) :
    verifyUtilizationAt κ δ γ lam p₀ θ φ ν =
      verifyUtilization κ δ lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) := rfl

/-- Enrollment throughput `e(ν) = λ p₀ / (1 + θ W(ν))` under verification frequency `ν`. -/
def verifyThroughputAt (κ δ γ lam p₀ θ φ ν : ℝ) : ℝ :=
  lam * p₀ / (1 + θ * waitVerify κ δ γ lam p₀ θ φ ν)
theorem verifyThroughputAt_def (κ δ γ lam p₀ θ φ ν : ℝ) : verifyThroughputAt κ δ γ lam p₀ θ φ ν =
    lam * p₀ / (1 + θ * waitVerify κ δ γ lam p₀ θ φ ν) := rfl

/-- Total expected cost rate `TC(ν)` evaluated at equilibrium wait `waitVerify`. -/
def verifyTotalCostAt (κ δ γ lam p₀ θ φ ν s r cNu : ℝ) : ℝ :=
  verifyTotalCost κ δ lam p₀ θ φ ν s r cNu (waitVerify κ δ γ lam p₀ θ φ ν)
theorem verifyTotalCostAt_def (κ δ γ lam p₀ θ φ ν s r cNu : ℝ) :
    verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu =
      verifyTotalCost κ δ lam p₀ θ φ ν s r cNu (waitVerify κ δ γ lam p₀ θ φ ν) := rfl

/-- First derivative `dTC/de` of `verifyCostOfThroughput` with respect to throughput `e`. -/
def verifyCostDeriv (κ δ γ lam φ s r cNu e : ℝ) : ℝ :=
  -s * (1 + γ / δ) - r / δ + (cNu / φ) * (1 + γ / δ) *
    ((κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) / (κ * γ - (1 + γ / δ) * e) ^ 2 +
      (γ / (γ + δ)) ^ 2)
theorem verifyCostDeriv_def (κ δ γ lam φ s r cNu e : ℝ) : verifyCostDeriv κ δ γ lam φ s r cNu e =
    -s * (1 + γ / δ) - r / δ + (cNu / φ) * (1 + γ / δ) *
      ((κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) / (κ * γ - (1 + γ / δ) * e) ^ 2 +
        (γ / (γ + δ)) ^ 2) := rfl

/-- Optimal enrollment throughput `e*` minimizing `verifyCostOfThroughput` on `[eMin, eMax)`. -/
def optVerifyThroughput (κ δ γ lam φ s r cNu : ℝ) : ℝ :=
  sInf {e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ) |
    0 ≤ verifyCostDeriv κ δ γ lam φ s r cNu e}
theorem optVerifyThroughput_def (κ δ γ lam φ s r cNu : ℝ) :
    optVerifyThroughput κ δ γ lam φ s r cNu =
      sInf {e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ) |
        0 ≤ verifyCostDeriv κ δ γ lam φ s r cNu e} := rfl

/-- Unique optimal verification frequency `ν* ≥ 0` minimizing total expected cost. -/
def optVerifyFreq (κ δ γ lam p₀ θ φ s r cNu : ℝ) : ℝ :=
  verifyFreqOfThroughput κ δ γ lam p₀ θ φ (optVerifyThroughput κ δ γ lam φ s r cNu)
theorem optVerifyFreq_def (κ δ γ lam p₀ θ φ s r cNu : ℝ) :
    optVerifyFreq κ δ γ lam p₀ θ φ s r cNu =
      verifyFreqOfThroughput κ δ γ lam p₀ θ φ (optVerifyThroughput κ δ γ lam φ s r cNu) := rfl

/-- Closed-form expression for `alphaVerify` in terms of `waitVerify`. -/
theorem alphaVerify_eq (κ δ γ lam p₀ θ φ ν : ℝ) : alphaVerify κ δ γ lam p₀ θ φ ν =
    p₀ * (1 + φ * ν * waitVerify κ δ γ lam p₀ θ φ ν) /
      (1 + (θ + p₀ * (φ * ν)) * waitVerify κ δ γ lam p₀ θ φ ν) := by
  rw [alphaVerify_def, verifyAlphaOf_def]

private lemma psiVerify_at_wInf_pos {κ δ γ lam p₀ θ x : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ)
    (hlam_lt : lam < κ * γ) (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hx : 0 ≤ x) :
    0 < psiVerify κ δ γ lam p₀ θ ((lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ) x := by
  let w := (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ
  have hw_pos := (wInf_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap).1
  have h1θw : 1 + θ * w = lam * p₀ * (γ + δ) / (κ * γ * δ) := by
    dsimp [w]; field_simp [hθ.ne']; ring
  have hfirst : lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) = κ := by
    rw [h1θw]; field_simp [hκ.ne', hδ.ne', hγ.ne', hlam.ne', hp₀.ne', (add_pos hγ hδ).ne']
  rw [psiVerify_def, hfirst]
  have h1θw_pos : 0 < 1 + θ * w := by positivity
  have h1xw_pos : 0 < 1 + x * w := by positivity
  have hnum : 0 < 1 - p₀ + θ * w := by linarith [mul_pos hθ hw_pos]
  linarith [show 0 < lam * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) / γ by positivity]

private lemma psiVerify_at_wZero_eq_zero {κ δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlam_lt : lam < κ * γ) :
    psiVerify κ δ γ lam p₀ θ ((lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ) 0 = 0 := by
  let w := (lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ
  have hmin_pos : 0 < δ * (κ - lam / γ) := mul_pos hδ (sub_pos.mpr ((div_lt_iff₀ hγ).mpr hlam_lt))
  have h1θw : 1 + θ * w = lam * p₀ / (δ * (κ - lam / γ)) := by
    dsimp [w]; field_simp [hθ.ne']; ring
  rw [psiVerify_def, h1θw]; field_simp [hδ.ne', hγ.ne', hlam.ne', hp₀.ne', hmin_pos.ne']; ring

private lemma psiVerify_at_wZero_le_zero {κ δ γ lam p₀ θ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hx : 0 ≤ x) :
    psiVerify κ δ γ lam p₀ θ ((lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ) x ≤ 0 := by
  have hκ_pos : 0 < κ := by linarith [div_pos hlam hγ, (div_lt_iff₀ hγ).mpr hlam_lt]
  have hw := wInf_bounds hκ_pos hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap
  exact (hx.eq_or_lt.elim (fun h ↦ by rw [← h]) fun h ↦
    (psiVerify_strictAntiOn_x hγ hlam hp₀_le hθ (lt_trans hw.1 hw.2) κ δ le_rfl hx h).le).trans
    (psiVerify_at_wZero_eq_zero hδ hγ hlam hp₀ hθ hlam_lt).le

private lemma waitVerify_eq_root {κ δ γ lam p₀ θ φ ν w : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hφ : 0 ≤ φ) (hν : 0 ≤ ν)
    (hw_pos : 0 < w) (hw_root : psiVerify κ δ γ lam p₀ θ w (φ * ν) = 0) :
    waitVerify κ δ γ lam p₀ θ φ ν = w := by
  rw [waitVerify_def]
  have hw_mem : w ∈ {u : ℝ | 0 < u ∧ 0 ≤ psiVerify κ δ γ lam p₀ θ u (φ * ν)} :=
    ⟨hw_pos, hw_root.ge⟩
  have hub : ∀ u ∈ {u : ℝ | 0 < u ∧ 0 ≤ psiVerify κ δ γ lam p₀ θ u (φ * ν)}, u ≤ w := by
    intro u ⟨hu_pos, hu_nonneg⟩; by_contra! hlt
    linarith [psiVerify_strictAntiOn hδ hγ hlam hp₀ hp₀_le hθ (mul_nonneg hφ hν)
      κ hw_pos hu_pos hlt]
  exact le_antisymm (csSup_le ⟨w, hw_mem⟩ hub) (le_csSup ⟨w, hub⟩ hw_mem)

/-- Any positive root of `psiVerify ... w (φ * ν) = 0` equals `waitVerify`. -/
theorem waitVerify_unique {κ δ γ lam p₀ θ φ ν w : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hφ : 0 ≤ φ) (hν : 0 ≤ ν) (hw_pos : 0 < w)
    (hw_root : psiVerify κ δ γ lam p₀ θ w (φ * ν) = 0) : w = waitVerify κ δ γ lam p₀ θ φ ν :=
  (waitVerify_eq_root hδ hγ hlam hp₀ hp₀_le hθ hφ hν hw_pos hw_root).symm

/-! ### Equilibrium Root Positivity, Bounds, and Monotonicity -/

section Standing

variable {κ δ γ lam p₀ θ : ℝ}
variable (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
  (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
  (hcap : κ * γ * δ / (γ + δ) < lam * p₀)

include hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap

/-- `waitVerify` is strictly positive and solves `psiVerify ... w (φ * ν) = 0`. -/
theorem waitVerify_spec {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < waitVerify κ δ γ lam p₀ θ φ ν ∧
      psiVerify κ δ γ lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν) = 0 := by
  let wInf := (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ
  let wZero := (lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ
  have hw := wInf_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap
  have hcont : ContinuousOn (fun w ↦ psiVerify κ δ γ lam p₀ θ w (φ * ν)) (Set.Icc wInf wZero) :=
    (psiVerify_continuousOn hθ.le (mul_nonneg hφ hν)).mono (fun w h ↦ le_trans hw.1.le h.1)
  obtain ⟨w, hw_mem, hw_root⟩ := intermediate_value_Icc' hw.2.le hcont
    ⟨psiVerify_at_wZero_le_zero hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap (mul_nonneg hφ hν),
     (psiVerify_at_wInf_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap (mul_nonneg hφ hν)).le⟩
  dsimp only at hw_root; have hw_pos : 0 < w := lt_of_lt_of_le hw.1 hw_mem.1
  have heq := waitVerify_eq_root hδ hγ hlam hp₀ hp₀_le hθ hφ hν hw_pos hw_root
  exact ⟨heq ▸ hw_pos, heq ▸ hw_root⟩

/-- `waitVerify` satisfies `psiVerify ... (waitVerify ...) (φ * ν) = 0`. -/
theorem psiVerify_waitVerify {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    psiVerify κ δ γ lam p₀ θ (waitVerify κ δ γ lam p₀ θ φ ν) (φ * ν) = 0 :=
  (waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν).2

/-- `waitVerify` is strictly positive. -/
theorem waitVerify_pos {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < waitVerify κ δ γ lam p₀ θ φ ν :=
  (waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν).1

/-- Explicit lower and upper bounds on `waitVerify`. -/
theorem waitVerify_bounds {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ < waitVerify κ δ γ lam p₀ θ φ ν ∧
      waitVerify κ δ γ lam p₀ θ φ ν ≤ (lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ := by
  have hx : 0 ≤ φ * ν := mul_nonneg hφ hν
  obtain ⟨hw_pos, _⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  have hw := wInf_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap
  have hpsi_inf := psiVerify_at_wInf_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hx
  have hpsi_zero := psiVerify_at_wZero_le_zero hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hx
  refine ⟨?_, ?_⟩
  · by_contra! hle; rcases hle.eq_or_lt with heq | hlt
    · rw [← heq] at hpsi_inf; linarith
    · linarith [psiVerify_strictAntiOn hδ hγ hlam hp₀ hp₀_le hθ hx κ hw_pos hw.1 hlt]
  · by_contra! hlt
    linarith [psiVerify_strictAntiOn hδ hγ hlam hp₀ hp₀_le hθ hx κ
      (lt_trans hw.1 hw.2) hw_pos hlt]

/-- At `ν = 0`, `waitVerify` equals its explicit baseline wait. -/
theorem waitVerify_zero {φ : ℝ} (hφ : 0 ≤ φ) :
    waitVerify κ δ γ lam p₀ θ φ 0 = (lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ := by
  have hw := wInf_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap
  have hroot : psiVerify κ δ γ lam p₀ θ
      ((lam * p₀ / (δ * (κ - lam / γ)) - 1) / θ) (φ * 0) = 0 := by
    simpa only [mul_zero] using psiVerify_at_wZero_eq_zero (θ := θ) hδ hγ hlam hp₀ hθ hlam_lt
  exact (waitVerify_unique hδ hγ hlam hp₀ hp₀_le hθ hφ le_rfl (lt_trans hw.1 hw.2) hroot).symm

/-- Equilibrium waiting time `waitVerify` is strictly decreasing in `ν` on `[0, ∞)`. -/
theorem waitVerify_strictAntiOn {φ : ℝ} (hφ : 0 < φ) :
    StrictAntiOn (fun ν ↦ waitVerify κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ (hν₁ : 0 ≤ ν₁) ν₂ (hν₂ : 0 ≤ ν₂) hlt
  obtain ⟨hw₁, hpsi₁⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₁
  obtain ⟨hw₂, hpsi₂⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hpsi_cmp := psiVerify_strictAntiOn_x hγ hlam hp₀_le hθ hw₁ κ δ
    (mul_nonneg hφ.le hν₁) (mul_nonneg hφ.le hν₂) (mul_lt_mul_of_pos_left hlt hφ)
  dsimp only at hpsi_cmp ⊢; rw [hpsi₁, ← hpsi₂] at hpsi_cmp
  by_contra! hle; rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hpsi_cmp; exact lt_irrefl _ hpsi_cmp
  · linarith [psiVerify_strictAntiOn hδ hγ hlam hp₀ hp₀_le hθ
      (mul_nonneg hφ.le hν₂) κ hw₁ hw₂ hgt]

/-- `alphaVerify` is strictly positive for all `ν ≥ 0`. -/
theorem alphaVerify_pos {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < alphaVerify κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [alphaVerify_eq]; positivity

/-- `alphaVerify` is strictly less than `1` for all `ν ≥ 0`. -/
theorem alphaVerify_lt_one {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    alphaVerify κ δ γ lam p₀ θ φ ν < 1 := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [alphaVerify_eq, div_lt_one (by positivity)]; nlinarith [mul_pos hθ hw]

end Standing

end Papers.arxiv_2610_12732
