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

public import Papers.arxiv_2610_12732.Verification

/-!
# Waitlist Composition, Utilization, and Throughput Under Verification
Formalizes `thm:alpha_nu`, `lemma:reverify_composition`, coupled steady-state flow-balance
uniqueness, Little's-law slot utilization, throughput parameterization, and cost equivalence from
Section 4 and Appendix A.4 (`arXiv:2610.12732v1`).
## Main declarations
* `IsVerificationEquilibrium`, `isVerificationEquilibrium_at`, `eq_of_isVerificationEquilibrium`,
  `existsUnique_verificationEquilibrium`: coupled steady-state verification equilibrium system.
* `thm_alpha_nu`, `thm_alpha_nu_policy`: equilibrium characterization under verification.
* `verifyUtilizationAt_eq_little`, `lemma_reverify_composition`,
  `lemma_reverify_composition_policy`: Little's law, waitlist composition, and utilization.
* `verifyThroughputAt_bijOn`, `verifyThroughputAt_continuousOn`,
  `verifyTotalCostAt_eq_verifyCostOfThroughput`: throughput bijection and cost equivalence.
## Source correspondence
`sec4-verification.tex` and `A4-verification.tex` (`thm:alpha_nu`, `lemma:reverify_composition`).
## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology

/-! ### Equilibrium (`thm:alpha_nu`) and Composition (`lemma:reverify_composition`) -/

/-- Steady-state verification equilibrium conditions (`A4-verification.tex`): positive expected
wait `0 < w`, active-family flow balance, phantom-family flow balance, slot-capacity balance,
active-share acceptance `α = qa / (qa + qp)`, and Little's-law slot utilization
`u = (qa / w) / (κ * δ)`. -/
def IsVerificationEquilibrium (κ δ γ lam p₀ θ φ ν w qa qp α u : ℝ) : Prop :=
  0 < w ∧ lam * p₀ = (θ + w⁻¹) * qa ∧ lam * (1 - p₀) + θ * qa = (φ * ν + w⁻¹) * qp ∧
    (qa / δ + (qa + qp) / γ) / w = κ ∧ α = qa / (qa + qp) ∧ u = (qa / w) / (κ * δ)

theorem IsVerificationEquilibrium_def (κ δ γ lam p₀ θ φ ν w qa qp α u : ℝ) :
    IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν w qa qp α u =
      (0 < w ∧ lam * p₀ = (θ + w⁻¹) * qa ∧ lam * (1 - p₀) + θ * qa = (φ * ν + w⁻¹) * qp ∧
        (qa / δ + (qa + qp) / γ) / w = κ ∧ α = qa / (qa + qp) ∧ u = (qa / w) / (κ * δ)) := by rfl

@[simp, grind =]
theorem isVerificationEquilibrium_iff (κ δ γ lam p₀ θ φ ν w qa qp α u : ℝ) :
    IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν w qa qp α u ↔
      0 < w ∧ lam * p₀ = (θ + w⁻¹) * qa ∧ lam * (1 - p₀) + θ * qa = (φ * ν + w⁻¹) * qp ∧
        (qa / δ + (qa + qp) / γ) / w = κ ∧ α = qa / (qa + qp) ∧ u = (qa / w) / (κ * δ) := by rfl

private lemma queues_eq_of_flow_balance {lam p₀ θ x w qa qp : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x)
    (hw : 0 < w) (hqa : lam * p₀ = (θ + w⁻¹) * qa)
    (hqp : lam * (1 - p₀) + θ * qa = (x + w⁻¹) * qp) :
    qa = verifyActiveQueue lam p₀ θ w ∧ qp = verifyPhantomQueue lam p₀ θ w x := by
  have hθw : 0 < 1 + θ * w := by positivity
  have hxw : 0 < 1 + x * w := by positivity
  have hqa_eq : qa = lam * p₀ * w / (1 + θ * w) := by
    apply eq_div_of_mul_eq hθw.ne'; have hmul := congrArg (· * w) hqa
    linarith [show (θ + w⁻¹) * qa * w = qa * (1 + θ * w) by field_simp [hw.ne']; ring]
  have hqp_eq : qp = lam * w * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) := by
    apply eq_div_of_mul_eq (mul_pos hθw hxw).ne'; have hmul := congrArg (· * w * (1 + θ * w)) hqp
    rw [hqa_eq] at hmul
    have hexp1 : (lam * (1 - p₀) + θ * (lam * p₀ * w / (1 + θ * w))) * w * (1 + θ * w) =
        lam * w * (1 - p₀ + θ * w) := by field_simp [hθw.ne']; ring
    linarith [show (x + w⁻¹) * qp * w * (1 + θ * w) = qp * ((1 + θ * w) * (1 + x * w)) by
      field_simp [hw.ne']; ring]
  rw [verifyActiveQueue_def, verifyPhantomQueue_def]; exact ⟨hqa_eq, hqp_eq⟩

section Standing

variable {κ δ γ lam p₀ θ : ℝ}
variable (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
  (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
  (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
include hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap

/-- Enrollment throughput `verifyThroughputAt` maps `[0, ∞)` into `[eMin, eMax)`. -/
theorem verifyThroughputAt_mem_Ico {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    verifyThroughputAt κ δ γ lam p₀ θ φ ν ∈
      Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ) := by
  have hbd := waitVerify_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  set w := waitVerify κ δ γ lam p₀ θ φ ν; have h1θw : 0 < 1 + θ * w := by positivity
  have hmp := (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).1
  rw [verifyThroughputMin_def] at hmp ⊢; rw [verifyThroughputMax_def, verifyThroughputAt_def]
  have hu : 1 + θ * w ≤ lam * p₀ / (δ * (κ - lam / γ)) := by
    have hmul := mul_le_mul_of_nonneg_left hbd.2 hθ.le
    rw [mul_div_cancel₀ _ hθ.ne'] at hmul; linarith
  have hl : lam * p₀ * (γ + δ) / (κ * γ * δ) < 1 + θ * w := by
    have hmul := mul_lt_mul_of_pos_left hbd.1 hθ
    rw [mul_div_cancel₀ _ hθ.ne'] at hmul; linarith
  rw [div_lt_iff₀ (by positivity)] at hl
  exact ⟨(le_div_iff₀ h1θw).mpr (by rw [mul_comm]; exact (le_div_iff₀ hmp).mp hu),
    (div_lt_iff₀ h1θw).mpr (by rw [div_mul_eq_mul_div, lt_div_iff₀ (add_pos hγ hδ)]; linarith)⟩

private lemma alphaVerify_eq_throughput_ratio {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    alphaVerify κ δ γ lam p₀ θ φ ν = verifyThroughputAt κ δ γ lam p₀ θ φ ν /
      (κ * γ - γ / δ * verifyThroughputAt κ δ γ lam p₀ θ φ ν) := by
  obtain ⟨hw, hpsi⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [psiVerify_def] at hpsi; rw [verifyThroughputAt_def, alphaVerify_eq]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  have hθw : 1 + θ * w ≠ 0 := by positivity
  have hxw : 1 + φ * ν * w ≠ 0 := by positivity
  have hden : 1 + (θ + p₀ * (φ * ν)) * w ≠ 0 := by positivity
  have hden_eq : κ * γ - γ / δ * (lam * p₀ / (1 + θ * w)) =
      lam * (1 + (θ + p₀ * (φ * ν)) * w) / ((1 + θ * w) * (1 + φ * ν * w)) := by
    have hpsi' := congrArg (· * γ) hpsi
    have hexp : (lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) + lam * (1 - p₀ + θ * w) /
        ((1 + θ * w) * (1 + φ * ν * w)) / γ - κ) * γ = lam * (1 + (θ + p₀ * (φ * ν)) * w) /
        ((1 + θ * w) * (1 + φ * ν * w)) - (κ * γ - γ / δ * (lam * p₀ / (1 + θ * w))) := by
      field_simp [hδ.ne', hγ.ne', hθw, hxw, mul_ne_zero hθw hxw]; ring
    linarith
  rw [hden_eq]; field_simp [hlam.ne', hθw, hxw, hden]

/-- Equilibrium acceptance probability `alphaVerify` is strictly increasing in `ν` on `[0, ∞)`. -/
theorem alphaVerify_strictMonoOn {φ : ℝ} (hφ : 0 < φ) :
    StrictMonoOn (fun ν ↦ alphaVerify κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hw₂ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hw_lt := waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  have he_lt : verifyThroughputAt κ δ γ lam p₀ θ φ ν₁ <
      verifyThroughputAt κ δ γ lam p₀ θ φ ν₂ := by
    rw [verifyThroughputAt_def, verifyThroughputAt_def]
    exact div_lt_div_of_pos_left (mul_pos hlam hp₀) (by positivity)
      (by linarith [mul_lt_mul_of_pos_left hw_lt hθ])
  have he₂_lt :=
    (verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂).2
  have hden₂ : 0 < κ * γ - γ / δ * verifyThroughputAt κ δ γ lam p₀ θ φ ν₂ := by
    have hA := aFactor_pos hδ hγ he₂_lt
    have he₂_pos : 0 < verifyThroughputAt κ δ γ lam p₀ θ φ ν₂ := by
      rw [verifyThroughputAt_def]; positivity
    linarith
  dsimp only
  rw [alphaVerify_eq_throughput_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₁,
    alphaVerify_eq_throughput_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂]
  exact div_lt_div₀ he_lt (by linarith [mul_lt_mul_of_pos_left he_lt (div_pos hγ hδ)])
    (by rw [verifyThroughputAt_def]; positivity) hden₂

/-- Zero-verification equilibrium acceptance probability `α*(0)`. -/
theorem alphaVerify_zero {φ : ℝ} (hφ : 0 ≤ φ) :
    alphaVerify κ δ γ lam p₀ θ φ 0 = δ * (κ * γ - lam) / (lam * γ) := by
  have hw0 := waitVerify_zero hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ (φ := φ)
  have hmp := (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).1
  rw [verifyThroughputMin_def] at hmp; rw [alphaVerify_eq]
  simp only [mul_zero, zero_mul, add_zero]
  rw [show 1 + θ * waitVerify κ δ γ lam p₀ θ φ 0 = lam * p₀ / (δ * (κ - lam / γ)) by
    rw [hw0, mul_div_cancel₀ _ hθ.ne', add_sub_cancel]]
  field_simp [hlam.ne', hp₀.ne', hδ.ne', hγ.ne', hmp.ne']

/-- Steady-state active-family flow balance: `λ p₀ = (θ + W(ν)⁻¹) * Q_a(ν)`. -/
theorem verifyActiveQueueAt_flow_balance {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    lam * p₀ = (θ + (waitVerify κ δ γ lam p₀ θ φ ν)⁻¹) *
      verifyActiveQueueAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyActiveQueueAt_def, verifyActiveQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hw.ne', (by positivity : 1 + θ * w ≠ 0)]; ring

/-- Steady-state phantom-family flow balance:
`λ (1 - p₀) + θ Q_a(ν) = (φ ν + W(ν)⁻¹) * Q_p(ν)`. -/
theorem verifyPhantomQueueAt_flow_balance {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    lam * (1 - p₀) + θ * verifyActiveQueueAt κ δ γ lam p₀ θ φ ν =
      (φ * ν + (waitVerify κ δ γ lam p₀ θ φ ν)⁻¹) *
        verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyActiveQueueAt_def, verifyPhantomQueueAt_def, verifyActiveQueue_def,
    verifyPhantomQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hw.ne', (by positivity : 1 + θ * w ≠ 0), (by positivity : 1 + φ * ν * w ≠ 0)]
  ring

/-- Total waitlist flow balance: `λ = (Q_a(ν) + Q_p(ν)) / W(ν) + (φ ν) * Q_p(ν)`. -/
theorem verifyTotalQueue_flow_balance {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    lam = (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν + verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν) /
        waitVerify κ δ γ lam p₀ θ φ ν + (φ * ν) * verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyActiveQueueAt_def, verifyPhantomQueueAt_def, verifyActiveQueue_def,
    verifyPhantomQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hw.ne', (by positivity : 1 + θ * w ≠ 0), (by positivity : 1 + φ * ν * w ≠ 0)]
  ring

/-- Capacity balance equation: `(Q_a(ν) / δ + (Q_a(ν) + Q_p(ν)) / γ) / W(ν) = K`. -/
theorem verifyCapacityBalance {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν / δ + (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν +
          verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν) / γ) / waitVerify κ δ γ lam p₀ θ φ ν = κ := by
  obtain ⟨hw, hpsi⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [psiVerify_def] at hpsi
  rw [← sub_eq_zero, ← hpsi, verifyActiveQueueAt_def, verifyPhantomQueueAt_def,
    verifyActiveQueue_def, verifyPhantomQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hδ.ne', hγ.ne', hw.ne', (by positivity : 1 + θ * w ≠ 0),
    (by positivity : 1 + φ * ν * w ≠ 0)]; ring

/-- Equilibrium active queue `Q_a(ν)` is strictly positive for all `ν ≥ 0`. -/
theorem verifyActiveQueueAt_pos {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < verifyActiveQueueAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyActiveQueueAt_def, verifyActiveQueue_def]; positivity

/-- Equilibrium phantom queue `Q_p(ν)` is strictly positive for all `ν ≥ 0`. -/
theorem verifyPhantomQueueAt_pos {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyPhantomQueueAt_def, verifyPhantomQueue_def]
  have hnum : 0 < 1 - p₀ + θ * waitVerify κ δ γ lam p₀ θ φ ν := by linarith [mul_pos hθ hw]
  positivity

/-- Acceptance probability equals `Q_a(ν) / (Q_a(ν) + Q_p(ν))`. -/
theorem alphaVerify_eq_queue_ratio {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    alphaVerify κ δ γ lam p₀ θ φ ν = verifyActiveQueueAt κ δ γ lam p₀ θ φ ν /
      (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν + verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν) := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [alphaVerify_eq, verifyActiveQueueAt_def, verifyPhantomQueueAt_def,
    verifyActiveQueue_def, verifyPhantomQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hlam.ne', hw.ne', (by positivity : 1 + θ * w ≠ 0),
    (by positivity : 1 + φ * ν * w ≠ 0), (by positivity : 1 + (θ + p₀ * (φ * ν)) * w ≠ 0)]; ring

/-- Active waitlist length `Q_a(ν)` strictly decreases in verification frequency `ν`. -/
theorem verifyActiveQueueAt_strictAntiOn {φ : ℝ} (hφ : 0 < φ) :
    StrictAntiOn (fun ν ↦ verifyActiveQueueAt κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hw₁ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₁
  have hw₂ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hw_lt := waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  dsimp only; rw [verifyActiveQueueAt_def, verifyActiveQueueAt_def, verifyActiveQueue_def,
    verifyActiveQueue_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hlam hp₀]

/-- Phantom waitlist length `Q_p(ν)` strictly decreases in verification frequency `ν`. -/
theorem verifyPhantomQueueAt_strictAntiOn {φ : ℝ} (hφ : 0 < φ) :
    StrictAntiOn (fun ν ↦ verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ (hν₁ : 0 ≤ ν₁) ν₂ (hν₂ : 0 ≤ ν₂) hlt
  have hw₁ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₁
  have hw₂ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hw_lt := waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  have hqa_lt := verifyActiveQueueAt_strictAntiOn
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  have hqa₁ := verifyActiveQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₁
  have hqp {ν} (hν : 0 ≤ ν) : verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν =
      (lam * (1 - p₀) + θ * verifyActiveQueueAt κ δ γ lam p₀ θ φ ν) /
        (φ * ν + (waitVerify κ δ γ lam p₀ θ φ ν)⁻¹) := by
    have := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
    exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans
      (verifyPhantomQueueAt_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν).symm)
  have h1p : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀_le; dsimp only; rw [hqp hν₁, hqp hν₂]
  exact div_lt_div₀ (by linarith [mul_lt_mul_of_pos_left hqa_lt hθ])
    (by linarith [mul_lt_mul_of_pos_left hlt hφ, inv_strictAnti₀ hw₂ hw_lt])
    (by positivity) (by positivity)

/-- As verification frequency `ν → ∞`, the phantom queue `Q_p(ν)` vanishes. -/
theorem tendsto_verifyPhantomQueueAt_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν ↦ verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν) atTop (nhds 0) := by
  have hzero : Tendsto (fun ν : ℝ ↦ (lam / φ) * ν⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := lam / φ)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hzero
    (eventually_ge_atTop (0 : ℝ) |>.mono fun ν hν ↦
      (verifyPhantomQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν.le
  rw [verifyPhantomQueueAt_def, verifyPhantomQueue_def]; set w := waitVerify κ δ γ lam p₀ θ φ ν
  have hfac1 : (1 - p₀ + θ * w) / (1 + θ * w) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hfac2 : w / (1 + φ * ν * w) ≤ (φ * ν)⁻¹ := by
    rw [div_le_iff₀ (by positivity), mul_add, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  calc lam * w * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + φ * ν * w))
      = lam * ((1 - p₀ + θ * w) / (1 + θ * w)) * (w / (1 + φ * ν * w)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ lam * 1 * (φ * ν)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hlam.le) hfac2 (by positivity) (by positivity)
    _ = (lam / φ) * ν⁻¹ := by field_simp [hφ.ne', hν.ne']

/-- As verification frequency `ν → ∞`, `alphaVerify` converges to `1`. -/
theorem tendsto_alphaVerify_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν ↦ alphaVerify κ δ γ lam p₀ θ φ ν) atTop (nhds 1) := by
  let wInf := (lam * p₀ * (γ + δ) / (κ * γ * δ) - 1) / θ
  have hwInf_pos : 0 < wInf := div_pos (sub_pos.mpr ((one_lt_div (by positivity)).mpr
    ((div_lt_iff₀ (add_pos hγ hδ)).mp hcap))) hθ
  let Qmin := lam * p₀ * wInf / (1 + θ * wInf); have hQmin_pos : 0 < Qmin := by positivity
  have hzero : Tendsto (fun ν ↦ 1 - verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν / Qmin)
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_verifyPhantomQueueAt_atTop
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ).div_const Qmin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero (tendsto_const_nhds (x := (1 : ℝ))) ?_
    (eventually_ge_atTop (0 : ℝ) |>.mono fun ν hν ↦
      (alphaVerify_lt_one hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν).le)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
  have hbd := (waitVerify_bounds hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν).1
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  have hqa := verifyActiveQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  have hqp := verifyPhantomQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  set Qa := verifyActiveQueueAt κ δ γ lam p₀ θ φ ν
  set Qp := verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν
  have hqa_ge : Qmin ≤ Qa := by
    dsimp [Qmin, Qa]; rw [verifyActiveQueueAt_def, verifyActiveQueue_def,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hlam hp₀]
  rw [alphaVerify_eq_queue_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν]
  have hsub : Qa / (Qa + Qp) = 1 - Qp / (Qa + Qp) := by field_simp [(add_pos hqa hqp).ne']; ring
  linarith [div_le_div_of_nonneg_left hqp.le hQmin_pos (by linarith : Qmin ≤ Qa + Qp)]

/-- Little's law for steady-state slot utilization (`A4-verification.tex`):
`U(ν) = (Q_a(ν) / W(ν)) / (K * δ)`. -/
theorem verifyUtilizationAt_eq_little {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    verifyUtilizationAt κ δ γ lam p₀ θ φ ν =
      (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν / waitVerify κ δ γ lam p₀ θ φ ν) / (κ * δ) := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyUtilizationAt_def, verifyUtilization_def, verifyActiveQueueAt_def,
    verifyActiveQueue_def]
  set w := waitVerify κ δ γ lam p₀ θ φ ν
  field_simp [hκ.ne', hδ.ne', hw.ne', (by positivity : 1 + θ * w ≠ 0)]

/-- The equilibrium tuple `(waitVerify, verifyActiveQueueAt, verifyPhantomQueueAt, alphaVerify,
verifyUtilizationAt)` satisfies `IsVerificationEquilibrium`. -/
theorem isVerificationEquilibrium_at {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν (waitVerify κ δ γ lam p₀ θ φ ν)
      (verifyActiveQueueAt κ δ γ lam p₀ θ φ ν) (verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν)
      (alphaVerify κ δ γ lam p₀ θ φ ν) (verifyUtilizationAt κ δ γ lam p₀ θ φ ν) := by
  exact ⟨waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν,
    verifyActiveQueueAt_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν,
    verifyPhantomQueueAt_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν,
    verifyCapacityBalance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν,
    alphaVerify_eq_queue_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν,
    verifyUtilizationAt_eq_little hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν⟩

/-- Any solution `(w, qa, qp, α, u)` to `IsVerificationEquilibrium` equals the canonical
equilibrium `(waitVerify, verifyActiveQueueAt, verifyPhantomQueueAt, alphaVerify,
verifyUtilizationAt)`. -/
theorem eq_of_isVerificationEquilibrium {φ ν w qa qp α u : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν)
    (heq : IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν w qa qp α u) :
    w = waitVerify κ δ γ lam p₀ θ φ ν ∧ qa = verifyActiveQueueAt κ δ γ lam p₀ θ φ ν ∧
      qp = verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν ∧ α = alphaVerify κ δ γ lam p₀ θ φ ν ∧
      u = verifyUtilizationAt κ δ γ lam p₀ θ φ ν := by
  obtain ⟨hw, hqa_bal, hqp_bal, hcap_bal, hα_eq, hu_eq⟩ := heq
  obtain ⟨hqa, hqp⟩ := queues_eq_of_flow_balance hθ (mul_nonneg hφ hν) hw hqa_bal hqp_bal
  have hpsi : psiVerify κ δ γ lam p₀ θ w (φ * ν) = 0 := by
    rw [← sub_eq_zero.mpr hcap_bal, psiVerify_def, hqa, hqp, verifyActiveQueue_def,
      verifyPhantomQueue_def]
    field_simp [hδ.ne', hγ.ne', hw.ne', (by positivity : 1 + θ * w ≠ 0),
      (by positivity : 1 + φ * ν * w ≠ 0)]; ring
  have hw_eq := waitVerify_unique hδ hγ hlam hp₀ hp₀_le hθ hφ hν hw hpsi
  subst hw_eq
  rw [← verifyActiveQueueAt_def] at hqa; rw [← verifyPhantomQueueAt_def] at hqp
  exact ⟨rfl, hqa, hqp, hα_eq.trans (by rw [hqa, hqp,
    ← alphaVerify_eq_queue_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν]),
    hu_eq.trans (by rw [hqa,
      ← verifyUtilizationAt_eq_little hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν])⟩

/-- There exists a unique steady-state verification equilibrium tuple `(w, qa, qp, α, u)`. -/
theorem existsUnique_verificationEquilibrium {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    ∃! t : ℝ × ℝ × ℝ × ℝ × ℝ,
      IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  refine ⟨(waitVerify κ δ γ lam p₀ θ φ ν, verifyActiveQueueAt κ δ γ lam p₀ θ φ ν,
      verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν, alphaVerify κ δ γ lam p₀ θ φ ν,
      verifyUtilizationAt κ δ γ lam p₀ θ φ ν),
    isVerificationEquilibrium_at hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν, ?_⟩
  rintro ⟨w, qa, qp, α, u⟩ ht
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    eq_of_isVerificationEquilibrium hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν ht
  rfl

/-- At `w = waitVerify ...`, active flow balance, phantom flow balance, and Little's law
uniquely determine `(Q_a(ν), Q_p(ν), U(ν))`. -/
theorem verifyComposition_unique {φ ν qa qp u : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν)
    (hqa : lam * p₀ = (θ + (waitVerify κ δ γ lam p₀ θ φ ν)⁻¹) * qa)
    (hqp : lam * (1 - p₀) + θ * qa = (φ * ν + (waitVerify κ δ γ lam p₀ θ φ ν)⁻¹) * qp)
    (hu : u = (qa / waitVerify κ δ γ lam p₀ θ φ ν) / (κ * δ)) :
    qa = verifyActiveQueueAt κ δ γ lam p₀ θ φ ν ∧
      qp = verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν ∧
      u = verifyUtilizationAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  obtain ⟨hqa_eq, hqp_eq⟩ := queues_eq_of_flow_balance hθ (mul_nonneg hφ hν) hw hqa hqp
  rw [← verifyActiveQueueAt_def] at hqa_eq; rw [← verifyPhantomQueueAt_def] at hqp_eq
  exact ⟨hqa_eq, hqp_eq, hu.trans (by rw [hqa_eq,
    ← verifyUtilizationAt_eq_little hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν])⟩

/-- Equilibrium characterization of the waitlist verification policy (`thm:alpha_nu`). -/
theorem thm_alpha_nu {φ ν : ℝ} (hφ : φ ∈ Set.Ioc 0 1) (hν : 0 ≤ ν) :
    let wStar := waitVerify κ δ γ lam p₀ θ φ ν
    let qaStar := verifyActiveQueueAt κ δ γ lam p₀ θ φ ν
    let qpStar := verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν
    let αStar := alphaVerify κ δ γ lam p₀ θ φ ν
    let uStar := verifyUtilizationAt κ δ γ lam p₀ θ φ ν
    (0 < wStar ∧ psiVerify κ δ γ lam p₀ θ wStar (φ * ν) = 0 ∧
      (∀ w > 0, psiVerify κ δ γ lam p₀ θ w (φ * ν) = 0 → w = wStar)) ∧
    (IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν wStar qaStar qpStar αStar uStar ∧
      ∀ w qa qp α u, IsVerificationEquilibrium κ δ γ lam p₀ θ φ ν w qa qp α u →
        w = wStar ∧ qa = qaStar ∧ qp = qpStar ∧ α = αStar ∧ u = uStar) ∧
    (αStar = p₀ * (1 + φ * ν * wStar) / (1 + (θ + p₀ * (φ * ν)) * wStar) ∧
      0 < αStar ∧ αStar < 1) ∧
    StrictAntiOn (fun ν' ↦ waitVerify κ δ γ lam p₀ θ φ ν') (Set.Ici 0) ∧
    StrictMonoOn (fun ν' ↦ alphaVerify κ δ γ lam p₀ θ φ ν') (Set.Ici 0) ∧
    alphaVerify κ δ γ lam p₀ θ φ 0 = δ * (κ * γ - lam) / (lam * γ) ∧
    Tendsto (fun ν' ↦ alphaVerify κ δ γ lam p₀ θ φ ν') atTop (nhds 1) :=
  ⟨⟨waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    psiVerify_waitVerify hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    fun _ hw hpsi ↦ waitVerify_unique hδ hγ hlam hp₀ hp₀_le hθ hφ.1.le hν hw hpsi⟩,
   ⟨isVerificationEquilibrium_at hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    fun _ _ _ _ _ heq ↦
      eq_of_isVerificationEquilibrium hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν heq⟩,
   ⟨alphaVerify_eq κ δ γ lam p₀ θ φ ν,
    alphaVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    alphaVerify_lt_one hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν⟩,
   waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
   alphaVerify_strictMonoOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
   alphaVerify_zero hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le,
   tendsto_alphaVerify_atTop hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1⟩

/-- Steady-state slot utilization `U(ν)` is strictly positive for all `ν ≥ 0`. -/
theorem verifyUtilizationAt_pos {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    0 < verifyUtilizationAt κ δ γ lam p₀ θ φ ν := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  rw [verifyUtilizationAt_def, verifyUtilization_def]; positivity

/-- Steady-state slot utilization `U(ν)` is strictly less than `1` for all `ν ≥ 0`. -/
theorem verifyUtilizationAt_lt_one {φ ν : ℝ} (hφ : 0 ≤ φ) (hν : 0 ≤ ν) :
    verifyUtilizationAt κ δ γ lam p₀ θ φ ν < 1 := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν
  have he := (verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν).2
  rw [verifyThroughputAt_def, verifyThroughputMax_def] at he
  have hkd : κ * γ * δ / (γ + δ) < κ * δ := by
    rw [div_lt_iff₀ (add_pos hγ hδ)]; nlinarith [mul_pos hκ hδ]
  rw [verifyUtilizationAt_def, verifyUtilization_def, div_lt_one (by positivity)]
  exact (div_lt_iff₀ (by positivity : 0 < 1 + θ * waitVerify κ δ γ lam p₀ θ φ ν)).mp
    (he.trans hkd)

/-- Steady-state slot utilization `U(ν)` strictly increases in verification frequency `ν`. -/
theorem verifyUtilizationAt_strictMonoOn {φ : ℝ} (hφ : 0 < φ) :
    StrictMonoOn (fun ν ↦ verifyUtilizationAt κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hw₂ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hw_lt := waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  dsimp only; rw [verifyUtilizationAt_def, verifyUtilizationAt_def, verifyUtilization_def,
    verifyUtilization_def]
  exact div_lt_div_of_pos_left (mul_pos hlam hp₀) (by positivity)
    (mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hw_lt hθ]) (mul_pos hκ hδ))

/-- Waitlist composition and utilization under verification (`lemma:reverify_composition`). -/
theorem lemma_reverify_composition {φ ν : ℝ} (hφ : φ ∈ Set.Ioc 0 1) (hν : 0 ≤ ν) :
    let wStar := waitVerify κ δ γ lam p₀ θ φ ν
    let qaStar := verifyActiveQueueAt κ δ γ lam p₀ θ φ ν
    let qpStar := verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν
    let uStar := verifyUtilizationAt κ δ γ lam p₀ θ φ ν
    (lam * p₀ = (θ + wStar⁻¹) * qaStar ∧
      lam * (1 - p₀) + θ * qaStar = (φ * ν + wStar⁻¹) * qpStar ∧
      uStar = (qaStar / wStar) / (κ * δ) ∧
      ∀ qa qp u, lam * p₀ = (θ + wStar⁻¹) * qa →
        lam * (1 - p₀) + θ * qa = (φ * ν + wStar⁻¹) * qp → u = (qa / wStar) / (κ * δ) →
        qa = qaStar ∧ qp = qpStar ∧ u = uStar) ∧
    (qaStar = lam * p₀ * wStar / (1 + θ * wStar) ∧ 0 < qaStar) ∧
    (qpStar = lam * wStar * (1 - p₀ + θ * wStar) / ((1 + θ * wStar) * (1 + φ * ν * wStar)) ∧
      0 < qpStar) ∧
    (uStar = lam * p₀ / (κ * δ * (1 + θ * wStar)) ∧ 0 < uStar ∧ uStar < 1) ∧
    alphaVerify κ δ γ lam p₀ θ φ ν = qaStar / (qaStar + qpStar) ∧
    StrictAntiOn (fun ν' ↦ verifyActiveQueueAt κ δ γ lam p₀ θ φ ν') (Set.Ici 0) ∧
    StrictAntiOn (fun ν' ↦ verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν') (Set.Ici 0) ∧
    Tendsto (fun ν' ↦ verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν') atTop (nhds 0) ∧
    StrictMonoOn (fun ν' ↦ verifyUtilizationAt κ δ γ lam p₀ θ φ ν') (Set.Ici 0) :=
  ⟨⟨verifyActiveQueueAt_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    verifyPhantomQueueAt_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    verifyUtilizationAt_eq_little hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    fun _ _ _ hqa hqp hu ↦
      verifyComposition_unique hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν hqa hqp hu⟩,
   ⟨by rw [verifyActiveQueueAt_def, verifyActiveQueue_def],
    verifyActiveQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν⟩,
   ⟨by rw [verifyPhantomQueueAt_def, verifyPhantomQueue_def],
    verifyPhantomQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν⟩,
   ⟨by rw [verifyUtilizationAt_def, verifyUtilization_def],
    verifyUtilizationAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
    verifyUtilizationAt_lt_one hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν⟩,
   alphaVerify_eq_queue_ratio hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1.le hν,
   verifyActiveQueueAt_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
   verifyPhantomQueueAt_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
   tendsto_verifyPhantomQueueAt_atTop hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
   verifyUtilizationAt_strictMonoOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1⟩

/-! ### Throughput Parameterization and Cost Equivalence (`prop:optimal_review`) -/

/-- At `ν = 0`, enrollment throughput equals `verifyThroughputMin κ δ γ lam`. -/
theorem verifyThroughputAt_zero {φ : ℝ} (hφ : 0 ≤ φ) :
    verifyThroughputAt κ δ γ lam p₀ θ φ 0 = verifyThroughputMin κ δ γ lam := by
  have hw0 := waitVerify_zero hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ (φ := φ)
  have hmp := (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).1
  rw [verifyThroughputMin_def] at hmp ⊢
  rw [verifyThroughputAt_def, hw0, mul_div_cancel₀ _ hθ.ne', add_sub_cancel]
  field_simp [hlam.ne', hp₀.ne', hmp.ne']

/-- `verifyThroughputAt` is strictly increasing on `[0, ∞)`. -/
theorem verifyThroughputAt_strictMonoOn {φ : ℝ} (hφ : 0 < φ) :
    StrictMonoOn (fun ν ↦ verifyThroughputAt κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hw₂ := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₂
  have hw_lt := waitVerify_strictAntiOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν₁ hν₂ hlt
  dsimp only; rw [verifyThroughputAt_def, verifyThroughputAt_def]
  exact div_lt_div_of_pos_left (mul_pos hlam hp₀) (by positivity)
    (by linarith [mul_lt_mul_of_pos_left hw_lt hθ])

end Standing

/-- `ChildcareClassroom` and `VerificationPolicy` form of `thm_alpha_nu`. -/
theorem thm_alpha_nu_policy (c : ChildcareClassroom) (p : VerificationPolicy)
    (hK : 0 < c.slots) (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate)
    (hlam : 0 < c.arrivalRate) (hp₀ : 0 < c.initAcceptProb) (hp₀_le : c.initAcceptProb ≤ 1)
    (hθ : 0 < c.impatienceRate) (hlam_lt : c.arrivalRate < (c.slots : ℝ) * c.offerRate)
    (hcap : (c.slots : ℝ) * c.offerRate * c.departureRate / (c.offerRate + c.departureRate) <
      c.arrivalRate * c.initAcceptProb) (hφ : p.accuracy ∈ Set.Ioc 0 1) (hν : 0 ≤ p.verifyFreq) :
    let wStar := waitVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let qaStar := verifyActiveQueueAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let qpStar := verifyPhantomQueueAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let αStar := alphaVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let uStar := verifyUtilizationAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    (0 < wStar ∧ psiVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate wStar (p.accuracy * p.verifyFreq) = 0 ∧
      (∀ w > 0, psiVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate w (p.accuracy * p.verifyFreq) = 0 → w = wStar)) ∧
    (IsVerificationEquilibrium (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
        wStar qaStar qpStar αStar uStar ∧
      ∀ w qa qp α u, IsVerificationEquilibrium (c.slots : ℝ) c.departureRate c.offerRate
        c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq w qa qp α u →
        w = wStar ∧ qa = qaStar ∧ qp = qpStar ∧ α = αStar ∧ u = uStar) ∧
    (αStar = c.initAcceptProb * (1 + p.accuracy * p.verifyFreq * wStar) /
        (1 + (c.impatienceRate + c.initAcceptProb * (p.accuracy * p.verifyFreq)) * wStar) ∧
      0 < αStar ∧ αStar < 1) ∧
    StrictAntiOn (fun ν' ↦ waitVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy ν') (Set.Ici 0) ∧
    StrictMonoOn (fun ν' ↦ alphaVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy ν') (Set.Ici 0) ∧
    alphaVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
      c.impatienceRate p.accuracy 0 = c.departureRate * ((c.slots : ℝ) * c.offerRate -
        c.arrivalRate) / (c.arrivalRate * c.offerRate) ∧
    Tendsto (fun ν' ↦ alphaVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy ν') atTop (nhds 1) :=
  thm_alpha_nu (Nat.cast_pos.mpr hK) hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν

/-- `ChildcareClassroom` and `VerificationPolicy` form of `lemma_reverify_composition`. -/
theorem lemma_reverify_composition_policy (c : ChildcareClassroom) (p : VerificationPolicy)
    (hK : 0 < c.slots) (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate)
    (hlam : 0 < c.arrivalRate) (hp₀ : 0 < c.initAcceptProb) (hp₀_le : c.initAcceptProb ≤ 1)
    (hθ : 0 < c.impatienceRate) (hlam_lt : c.arrivalRate < (c.slots : ℝ) * c.offerRate)
    (hcap : (c.slots : ℝ) * c.offerRate * c.departureRate / (c.offerRate + c.departureRate) <
      c.arrivalRate * c.initAcceptProb) (hφ : p.accuracy ∈ Set.Ioc 0 1) (hν : 0 ≤ p.verifyFreq) :
    let wStar := waitVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let qaStar := verifyActiveQueueAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let qpStar := verifyPhantomQueueAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    let uStar := verifyUtilizationAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate p.accuracy p.verifyFreq
    (c.arrivalRate * c.initAcceptProb = (c.impatienceRate + wStar⁻¹) * qaStar ∧
      c.arrivalRate * (1 - c.initAcceptProb) + c.impatienceRate * qaStar =
        (p.accuracy * p.verifyFreq + wStar⁻¹) * qpStar ∧
      uStar = (qaStar / wStar) / ((c.slots : ℝ) * c.departureRate) ∧
      ∀ qa qp u, c.arrivalRate * c.initAcceptProb = (c.impatienceRate + wStar⁻¹) * qa →
        c.arrivalRate * (1 - c.initAcceptProb) + c.impatienceRate * qa =
          (p.accuracy * p.verifyFreq + wStar⁻¹) * qp →
        u = (qa / wStar) / ((c.slots : ℝ) * c.departureRate) →
        qa = qaStar ∧ qp = qpStar ∧ u = uStar) ∧
    (qaStar = c.arrivalRate * c.initAcceptProb * wStar / (1 + c.impatienceRate * wStar) ∧
      0 < qaStar) ∧
    (qpStar = c.arrivalRate * wStar * (1 - c.initAcceptProb + c.impatienceRate * wStar) /
        ((1 + c.impatienceRate * wStar) * (1 + p.accuracy * p.verifyFreq * wStar)) ∧ 0 < qpStar) ∧
    (uStar = c.arrivalRate * c.initAcceptProb /
        ((c.slots : ℝ) * c.departureRate * (1 + c.impatienceRate * wStar)) ∧
      0 < uStar ∧ uStar < 1) ∧
    alphaVerify (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
      c.impatienceRate p.accuracy p.verifyFreq = qaStar / (qaStar + qpStar) ∧
    StrictAntiOn (fun ν' ↦ verifyActiveQueueAt (c.slots : ℝ) c.departureRate c.offerRate
      c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy ν') (Set.Ici 0) ∧
    StrictAntiOn (fun ν' ↦ verifyPhantomQueueAt (c.slots : ℝ) c.departureRate c.offerRate
      c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy ν') (Set.Ici 0) ∧
    Tendsto (fun ν' ↦ verifyPhantomQueueAt (c.slots : ℝ) c.departureRate c.offerRate
      c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy ν') atTop (nhds 0) ∧
    StrictMonoOn (fun ν' ↦ verifyUtilizationAt (c.slots : ℝ) c.departureRate c.offerRate
      c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy ν') (Set.Ici 0) :=
  lemma_reverify_composition (Nat.cast_pos.mpr hK) hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hν

section Throughput

variable {κ δ γ lam p₀ θ : ℝ}
variable (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1)
  (hθ : 0 < θ) (hlam_lt : lam < κ * γ) (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
include hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap

private lemma ico_throughput_facts {e : ℝ}
    (he : e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :
    0 < e ∧ e < lam * p₀ ∧ e < lam ∧ 0 ≤ lam - κ * γ + γ / δ * e ∧
      0 < κ * γ - (1 + γ / δ) * e ∧ 0 < (lam * p₀ / e - 1) / θ := by
  have hmp := (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).1
  rw [verifyThroughputMin_def] at he hmp; rw [verifyThroughputMax_def] at he
  have he_pos : 0 < e := lt_of_lt_of_le hmp he.1; have he_lp : e < lam * p₀ := lt_trans he.2 hcap
  have hm1 := mul_le_mul_of_nonneg_left he.1 (div_pos hγ hδ).le
  have hq1 : γ / δ * (δ * (κ - lam / γ)) = κ * γ - lam := by field_simp [hδ.ne', hγ.ne']
  have hm2 := mul_lt_mul_of_pos_left he.2 (show 0 < 1 + γ / δ by positivity)
  have hq2 : (1 + γ / δ) * (κ * γ * δ / (γ + δ)) = κ * γ := by
    field_simp [hδ.ne', (add_pos hγ hδ).ne']; ring
  exact ⟨he_pos, he_lp, lt_of_lt_of_le he_lp (mul_le_of_le_one_right hlam.le hp₀_le),
    by linarith, by linarith, div_pos (sub_pos.mpr ((one_lt_div he_pos).mpr he_lp)) hθ⟩

/-- `verifyFreqOfThroughput` is nonnegative on `[eMin, eMax)`. -/
theorem verifyFreqOfThroughput_nonneg {φ e : ℝ} (hφ : 0 < φ)
    (he : e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :
    0 ≤ verifyFreqOfThroughput κ δ γ lam p₀ θ φ e := by
  obtain ⟨_, _, _, h1, h2, h3⟩ := ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he
  rw [verifyFreqOfThroughput_def]; positivity

end Throughput

private lemma cost_verif_fraction_eq {κ δ γ lam e B : ℝ} (hδ : δ ≠ 0) (hγδ : γ + δ ≠ 0)
    (hB : B ≠ 0) (hBe : B = κ * γ - (1 + γ / δ) * e) :
    (lam - κ * γ + γ / δ * e) * (κ * γ - γ / δ * e) / B =
      (κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) / B +
        (γ / (γ + δ)) * (lam - 2 * (κ * γ * δ / (γ + δ))) - (γ / (γ + δ)) ^ 2 * B := by
  field_simp [hB]; rw [hBe]; field_simp [hδ, hγδ]; ring

section ThroughputStanding

variable {κ δ γ lam p₀ θ : ℝ}
variable (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
  (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
  (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
include hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap

/-- `verifyFreqOfThroughput` is strictly increasing on `[eMin, eMax)`. -/
theorem verifyFreqOfThroughput_strictMonoOn {φ : ℝ} (hφ : 0 < φ) :
    StrictMonoOn (fun e ↦ verifyFreqOfThroughput κ δ γ lam p₀ θ φ e)
      (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) := by
  intro e₁ he₁ e₂ he₂ hlt
  obtain ⟨he₁_pos, _, _, _, h2a, _⟩ :=
    ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he₁
  obtain ⟨_, _, _, _, h2b, h3b⟩ := ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he₂
  dsimp only; rw [verifyFreqOfThroughput_def, verifyFreqOfThroughput_def]
  have hn : lam - κ * γ + γ / δ * e₁ < lam - κ * γ + γ / δ * e₂ := by
    linarith [mul_lt_mul_of_pos_left hlt (div_pos hγ hδ)]
  have hd2 : κ * γ - (1 + γ / δ) * e₂ < κ * γ - (1 + γ / δ) * e₁ := by
    linarith [mul_lt_mul_of_pos_left hlt (show 0 < 1 + γ / δ by positivity)]
  have hd3 := div_lt_div_of_pos_right
    (sub_lt_sub_right (div_lt_div_of_pos_left (mul_pos hlam hp₀) he₁_pos hlt) 1) hθ
  exact div_lt_div₀ hn (mul_lt_mul_of_pos_right (mul_lt_mul hd2 hd3.le h3b h2a.le) hφ).le
    (by linarith) (by positivity)

/-- `verifyFreqOfThroughput` is left inverse to `verifyThroughputAt` on `[0, ∞)`. -/
theorem verifyFreqOfThroughput_comp_verifyThroughputAt {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) :
    verifyFreqOfThroughput κ δ γ lam p₀ θ φ (verifyThroughputAt κ δ γ lam p₀ θ φ ν) = ν := by
  have he_mem := verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  obtain ⟨_, _, _, _, h2, _⟩ := ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he_mem
  obtain ⟨hw, hpsi⟩ := waitVerify_spec hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  rw [psiVerify_def] at hpsi; rw [verifyFreqOfThroughput_def]; rw [verifyThroughputAt_def] at h2 ⊢
  set w := waitVerify κ δ γ lam p₀ θ φ ν; set e := lam * p₀ / (1 + θ * w)
  have hθw : 1 + θ * w ≠ 0 := by positivity
  have hxw : 1 + φ * ν * w ≠ 0 := by positivity
  have hw_eq : (lam * p₀ / e - 1) / θ = w := by
    dsimp [e]; field_simp [hlam.ne', hp₀.ne', hθ.ne', hθw]; ring
  set B := κ * γ - (1 + γ / δ) * e
  have he_eq : lam - κ * γ + γ / δ * e = B * (φ * ν * w) := by
    have hpsi' := congrArg (· * γ * (1 + φ * ν * w)) hpsi
    have hexp : (lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) + lam * (1 - p₀ + θ * w) /
        ((1 + θ * w) * (1 + φ * ν * w)) / γ - κ) * γ * (1 + φ * ν * w) =
        (lam - κ * γ + γ / δ * e) - B * (φ * ν * w) := by
      dsimp [e, B]; field_simp [hδ.ne', hγ.ne', hθw, hxw]; ring
    linarith
  rw [hw_eq, he_eq]; change B * (φ * ν * w) / (B * w * φ) = ν
  field_simp [h2.ne', hw.ne', hφ.ne']

/-- `verifyThroughputAt` is right inverse to `verifyFreqOfThroughput` on `[eMin, eMax)`. -/
theorem verifyThroughputAt_comp_verifyFreqOfThroughput {φ e : ℝ} (hφ : 0 < φ)
    (he : e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :
    verifyThroughputAt κ δ γ lam p₀ θ φ (verifyFreqOfThroughput κ δ γ lam p₀ θ φ e) = e := by
  obtain ⟨he_pos, _, he_lt_lam, _, h2, h3⟩ :=
    ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he
  have hν_nn := verifyFreqOfThroughput_nonneg hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ he
  set ν := verifyFreqOfThroughput κ δ γ lam p₀ θ φ e; set w := (lam * p₀ / e - 1) / θ
  have h1θw : 1 + θ * w = lam * p₀ / e := by dsimp [w]; field_simp [hθ.ne']; ring
  set B := κ * γ - (1 + γ / δ) * e
  have hφνw : φ * ν * w = (lam - κ * γ + γ / δ * e) / B := by
    dsimp [ν, B]; rw [verifyFreqOfThroughput_def]
    change φ * ((lam - κ * γ + γ / δ * e) / ((κ * γ - (1 + γ / δ) * e) * w * φ)) * w = _
    field_simp [h2.ne', h3.ne', hφ.ne']
  have h1xw : 1 + φ * ν * w = (lam - e) / B := by
    rw [hφνw, one_add_div h2.ne', show B + (lam - κ * γ + γ / δ * e) = lam - e by dsimp [B]; ring]
  have hroot : psiVerify κ δ γ lam p₀ θ w (φ * ν) = 0 := by
    rw [psiVerify_def, h1θw, h1xw]; dsimp [w, B]
    field_simp [hδ.ne', hγ.ne', hθ.ne', hlam.ne', hp₀.ne', he_pos.ne',
      (sub_pos.mpr he_lt_lam).ne', h2.ne']; ring
  have hw_eq := waitVerify_unique hδ hγ hlam hp₀ hp₀_le hθ hφ.le hν_nn h3 hroot
  rw [verifyThroughputAt_def, ← hw_eq, h1θw]; field_simp [hlam.ne', hp₀.ne']

/-- `verifyThroughputAt` maps `[0, ∞)` bijectively onto `[eMin, eMax)`. -/
theorem verifyThroughputAt_bijOn {φ : ℝ} (hφ : 0 < φ) :
    BijOn (verifyThroughputAt κ δ γ lam p₀ θ φ) (Set.Ici 0)
      (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :=
  ⟨fun _ hν ↦ verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν,
   (verifyThroughputAt_strictMonoOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ).injOn,
   fun e he ↦ ⟨verifyFreqOfThroughput κ δ γ lam p₀ θ φ e, verifyFreqOfThroughput_nonneg hκ hδ hγ
      hlam hp₀_le hθ hlam_lt hcap hφ he, verifyThroughputAt_comp_verifyFreqOfThroughput hκ hδ hγ
      hlam hp₀ hp₀_le hθ hlam_lt hcap hφ he⟩⟩

/-- `verifyThroughputAt` is continuous on `[0, ∞)`. -/
theorem verifyThroughputAt_continuousOn {φ : ℝ} (hφ : 0 < φ) :
    ContinuousOn (fun ν ↦ verifyThroughputAt κ δ γ lam p₀ θ φ ν) (Set.Ici 0) := by
  intro ν₀ (hν₀ : 0 ≤ ν₀)
  have hm := verifyThroughputAt_strictMonoOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ
  have him := (verifyThroughputAt_bijOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ).image_eq
  have he := verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν₀
  rcases hν₀.eq_or_lt with rfl | hν₀_pos
  · have him' : verifyThroughputAt κ δ γ lam p₀ θ φ '' Set.Ici 0 =
        Set.Ico (verifyThroughputAt κ δ γ lam p₀ θ φ 0) (verifyThroughputMax κ δ γ) := by
      rw [him, verifyThroughputAt_zero hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le]
    exact hm.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin
      (him' ▸ Ico_mem_nhdsGE he.2)
  · have he₀ : verifyThroughputMin κ δ γ lam < verifyThroughputAt κ δ γ lam p₀ θ φ ν₀ := by
      rw [← verifyThroughputAt_zero hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le (φ := φ)]
      exact hm le_rfl hν₀ hν₀_pos
    exact (hm.continuousAt_of_image_mem_nhds (Ici_mem_nhds hν₀_pos)
      (him ▸ Ico_mem_nhds he₀ he.2)).continuousWithinAt

/-- Equilibrium total cost equals `verifyCostOfThroughput` evaluated at `verifyThroughputAt`. -/
theorem verifyTotalCostAt_eq_verifyCostOfThroughput {φ ν : ℝ} (s r cNu : ℝ)
    (hφ : 0 < φ) (hν : 0 ≤ ν) :
    verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu =
      verifyCostOfThroughput κ δ γ lam φ s r cNu
        (verifyThroughputAt κ δ γ lam p₀ θ φ ν) := by
  have hw := waitVerify_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  have he_mem := verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  obtain ⟨_, _, _, _, hA_pos, _⟩ :=
    ico_throughput_facts hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap he_mem
  have hcap_bal := verifyCapacityBalance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  have htot_bal := verifyTotalQueue_flow_balance hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν
  set w := waitVerify κ δ γ lam p₀ θ φ ν; set e := verifyThroughputAt κ δ γ lam p₀ θ φ ν
  set qa := verifyActiveQueueAt κ δ γ lam p₀ θ φ ν
  set qp := verifyPhantomQueueAt κ δ γ lam p₀ θ φ ν; set B := κ * γ - (1 + γ / δ) * e
  have hqa_div : qa / w = e := by
    dsimp only [qa, e, w] at hw ⊢; rw [verifyActiveQueueAt_def, verifyActiveQueue_def,
      verifyThroughputAt_def]; field_simp [hw.ne', (by positivity : 1 + θ * _ ≠ 0)]
  have hqp_div : qp / w = B := by
    have hmul := congrArg (· * γ) hcap_bal
    dsimp [B]; rw [← hqa_div]; field_simp [hδ.ne', hγ.ne', hw.ne'] at hmul ⊢; linarith
  have hu_eq : verifyUtilization κ δ lam p₀ θ w = e / (κ * δ) := by
    rw [verifyUtilization_def]; dsimp only [e, w]; rw [verifyThroughputAt_def]
    rw [show κ * δ * (1 + θ * waitVerify κ δ γ lam p₀ θ φ ν) =
      (1 + θ * waitVerify κ δ γ lam p₀ θ φ ν) * (κ * δ) by ring, div_mul_eq_div_div]
  have hqsum : (qa + qp) / w = κ * γ - γ / δ * e := by
    rw [add_div, hqa_div, hqp_div]; dsimp [B]; ring
  have hqsum_eq : φ * ν * (qa + qp) = (lam - κ * γ + γ / δ * e) * (κ * γ - γ / δ * e) / B := by
    have hφν_qp : φ * ν * qp = lam - κ * γ + γ / δ * e := by rw [hqsum] at htot_bal; linarith
    have hqp_ne : qp ≠ 0 :=
      (verifyPhantomQueueAt_pos hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν).ne'
    rw [← hφν_qp, ← hqsum, ← hqp_div]; field_simp [hw.ne', hqp_ne, div_ne_zero hqp_ne hw.ne']
  rw [verifyTotalCostAt_def, verifyTotalCost_def, ← verifyActiveQueueAt_def,
    ← verifyPhantomQueueAt_def, verifyCostOfThroughput_def]
  change s * qp / w + r * κ * (1 - verifyUtilization κ δ lam p₀ θ w) + cNu * ν * (qa + qp) = _
  have hsplit : cNu * ν * (qa + qp) = cNu / φ * (φ * ν * (qa + qp)) := by field_simp [hφ.ne']
  rw [show s * qp / w = s * (qp / w) by ring, hqp_div, hu_eq, hsplit, hqsum_eq,
    cost_verif_fraction_eq hδ.ne' (add_pos hγ hδ).ne' hA_pos.ne' rfl]

end ThroughputStanding

end Papers.arxiv_2610_12732
