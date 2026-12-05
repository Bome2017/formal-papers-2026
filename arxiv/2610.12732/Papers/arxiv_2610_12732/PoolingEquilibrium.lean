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

public import Papers.arxiv_2610_12732.Transition

/-!
# Mixed-Age Equilibrium Through Flexible Slots
Formalizes the mixed-age flexible-capacity equilibrium (`\label{lemma:pooling_alpha}` and
`\eqref{eq:lendable}`) from Section 5 and Appendix A.5 of Zhong, Li, and Veeraraghavan
(`arXiv:2610.12732v1`), together with continuity, concavity, and boundary derivative formulas
for the pooling optimization, both over scalar parameters and specialized to `MixedAgeCenter`.
## Main declarations
* **Mixed-age equilibrium**: `poolingAlphaI`, `poolingMoveUp`, `poolingAlphaT`, `poolingLendable`,
  `poolingWaitI`, `poolingUtilI`, `poolingUtilT`, `poolingAlphaI_strictMonoOn`,
  `poolingAlphaI_strictConcaveOn`, `poolingMoveUp_continuousOn`, `poolingWaitI_strictAntiOn`,
  `mul_poolingUtilI_eq`, `mul_poolingUtilI_strictMonoOn`, and `mul_poolingUtilT_eq`.
* **Maximal flexibility & capacity relief**: `existsUnique_poolingMaxFlex`, `poolingMaxFlex`,
  `exists_poolingFeasible_pos_iff_grad_lt`, `poolingMaxFlex_pos_iff_grad_lt`,
  `toddlerWait_finite_on_Icc_of_hat`, `toddlerWait_finite_at_hat_of_gt`, `lemma_pooling_alpha`,
  and `lemma_pooling_alpha_center`.
* **Boundary derivatives & concavity**: `hasDerivAt_poolingAlphaI`,
  `hasDerivWithinAt_poolingAlphaI_zero`, `hasDerivWithinAt_poolingMoveUp_zero`,
  `hasDerivWithinAt_poolingAlphaT_zero`, `poolingAlphaT_continuousOn`, and
  `poolingTotalEnrollT_concaveOn`.
## Source correspondence
`sec5-pooling.tex` and `A5-pooling.tex` (`\eqref{eq:lendable}`).
## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_12732
open Filter Real Set Topology
open scoped ENNReal

/-! ### Mixed-Age Equilibrium with Flexible Slots -/

/-- Infant equilibrium acceptance probability `α_I*(f)` when `f` toddler slots are flexible. -/
def poolingAlphaI (κI δI γ lamI p₀ θ f : ℝ) : ℝ := alphaStar (κI + f) δI γ lamI p₀ θ

theorem poolingAlphaI_def (κI δI γ lamI p₀ θ f : ℝ) :
    poolingAlphaI κI δI γ lamI p₀ θ f = alphaStar (κI + f) δI γ lamI p₀ θ := rfl

/-- Infant move-up rate `g(f) = σ * λ_I * α_I*(f)` when `f` toddler slots are flexible. -/
def poolingMoveUp (κI δI γ lamI p₀ θ σ f : ℝ) : ℝ := σ * lamI * poolingAlphaI κI δI γ lamI p₀ θ f

theorem poolingMoveUp_def (κI δI γ lamI p₀ θ σ f : ℝ) :
    poolingMoveUp κI δI γ lamI p₀ θ σ f = σ * lamI * poolingAlphaI κI δI γ lamI p₀ θ f := rfl

/-- Toddler equilibrium external acceptance probability `α_T*(f)` at flexibility level `f`. -/
def poolingAlphaT (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) : ℝ :=
  toddlerAlpha κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f)

theorem poolingAlphaT_def (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f =
      toddlerAlpha κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f) := rfl

/-- Total toddler slots used by flexibility and enrollment: `f + (g(f) + λ_T α_T*(f)) / δ_T`. -/
def poolingLendable (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) : ℝ :=
  f + (poolingMoveUp κI δI γ lamI p₀ θ σ f +
    lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT

theorem poolingLendable_def (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f = f + (poolingMoveUp κI δI γ lamI p₀ θ σ f +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT := rfl

/-- Infant expected waiting time `W_I(f)` when `f` toddler slots are flexible. -/
def poolingWaitI (κI δI γ lamI p₀ θ f : ℝ) : ℝ≥0∞ :=
  expectedWait (κI + f) δI γ lamI (poolingAlphaI κI δI γ lamI p₀ θ f)

theorem poolingWaitI_def (κI δI γ lamI p₀ θ f : ℝ) :
    poolingWaitI κI δI γ lamI p₀ θ f =
      expectedWait (κI + f) δI γ lamI (poolingAlphaI κI δI γ lamI p₀ θ f) := rfl

/-- Infant slot utilization `U_I(f)` relative to pooled capacity `κ_I + f`. -/
def poolingUtilI (κI δI γ lamI p₀ θ f : ℝ) : ℝ :=
  slotUtilization (κI + f) δI γ lamI (poolingAlphaI κI δI γ lamI p₀ θ f)

theorem poolingUtilI_def (κI δI γ lamI p₀ θ f : ℝ) :
    poolingUtilI κI δI γ lamI p₀ θ f =
      slotUtilization (κI + f) δI γ lamI (poolingAlphaI κI δI γ lamI p₀ θ f) := rfl

/-- Toddler slot utilization `U_T(f)` at flexibility level `f`. -/
def poolingUtilT (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) : ℝ :=
  toddlerUtilAt κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f)

theorem poolingUtilT_def (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    poolingUtilT κI κT δI δT γ lamI lamT p₀ θ σ f =
      toddlerUtilAt κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f) := rfl

@[simp, grind =] theorem poolingAlphaI_zero (κI δI γ lamI p₀ θ : ℝ) :
    poolingAlphaI κI δI γ lamI p₀ θ 0 = alphaStar κI δI γ lamI p₀ θ := by
  rw [poolingAlphaI_def, add_zero]

@[simp, grind =] theorem poolingMoveUp_zero (κI δI γ lamI p₀ θ σ : ℝ) :
    poolingMoveUp κI δI γ lamI p₀ θ σ 0 = infantGrad κI δI γ lamI p₀ θ σ := by
  rw [poolingMoveUp_def, poolingAlphaI_zero, infantGrad_def]

@[simp, grind =] theorem poolingAlphaT_zero (κI κT δI δT γ lamI lamT p₀ θ σ : ℝ) :
    poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ 0 =
      toddlerAlpha κT δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ) := by
  rw [poolingAlphaT_def, poolingMoveUp_zero]

/-- `poolingAlphaI` is nonnegative everywhere. -/
theorem poolingAlphaI_nonneg (κI δI γ lamI p₀ θ f : ℝ) :
    0 ≤ poolingAlphaI κI δI γ lamI p₀ θ f := by rw [poolingAlphaI_def]; exact alphaStar_nonneg ..

/-- `poolingMoveUp` is nonnegative when `0 ≤ σ` and `0 ≤ λ_I`. -/
theorem poolingMoveUp_nonneg {κI δI γ lamI p₀ θ σ f : ℝ} (hσ : 0 ≤ σ) (hlamI : 0 ≤ lamI) :
    0 ≤ poolingMoveUp κI δI γ lamI p₀ θ σ f := by
  rw [poolingMoveUp_def]; exact mul_nonneg (mul_nonneg hσ hlamI) (poolingAlphaI_nonneg ..)

/-- `poolingAlphaT` is nonnegative everywhere. -/
theorem poolingAlphaT_nonneg (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    0 ≤ poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f := by
  rw [poolingAlphaT_def]; exact toddlerAlpha_nonneg ..

private lemma cap_add_ge_div {κI γ lamI f : ℝ} (hγ : 0 < γ) (hlamI_lt : lamI < κI * γ)
    (hf : 0 ≤ f) : lamI / γ ≤ κI + f := by linarith [(div_lt_iff₀ hγ).mpr hlamI_lt]

private lemma cap_add_pos {κI γ lamI f : ℝ} (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hlamI_lt : lamI < κI * γ) (hf : 0 ≤ f) : 0 < κI + f :=
  lt_of_lt_of_le (div_pos hlamI hγ) (cap_add_ge_div hγ hlamI_lt hf)

section InfantPooling
variable {κI δI γ lamI p₀ θ : ℝ}

/-- `poolingAlphaI` is continuous on `[0, ∞)` whenever `0 ≤ κ_I`. -/
theorem poolingAlphaI_continuousOn (hκI : 0 ≤ κI) (hδI : 0 < δI) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (poolingAlphaI κI δI γ lamI p₀ θ) (Set.Ici 0) := by
  rw [show poolingAlphaI κI δI γ lamI p₀ θ = (alphaStar · δI γ lamI p₀ θ) ∘ (κI + ·) from
    funext (poolingAlphaI_def κI δI γ lamI p₀ θ)]
  exact (alphaStar_continuousOn_capacity_nonneg hδI hγ hlamI hp₀ hθ).comp
    (continuousOn_const.add continuousOn_id) fun _ hf ↦ Set.mem_Ici.mpr (add_nonneg hκI hf)

/-- `poolingMoveUp` is continuous on `[0, ∞)` whenever `0 ≤ κ_I`. -/
theorem poolingMoveUp_continuousOn {σ : ℝ} (hκI : 0 ≤ κI) (hδI : 0 < δI) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (poolingMoveUp κI δI γ lamI p₀ θ σ) (Set.Ici 0) := by
  rw [show poolingMoveUp κI δI γ lamI p₀ θ σ = (σ * lamI * poolingAlphaI κI δI γ lamI p₀ θ ·) from
    funext (poolingMoveUp_def κI δI γ lamI p₀ θ σ)]
  exact continuousOn_const.mul (poolingAlphaI_continuousOn hκI hδI hγ hlamI hp₀ hθ)

/-- Under `λ_I < κ_I * γ` and `0 ≤ σ`, `poolingMoveUp` is monotone on `[0, ∞)`. -/
theorem poolingMoveUp_monotoneOn {σ : ℝ} (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ) :
    MonotoneOn (poolingMoveUp κI δI γ lamI p₀ θ σ) (Set.Ici 0) := fun f₁ hf₁ f₂ hf₂ hle ↦ by
  have hm := (alphaStar_strictMonoOn_capacity hδI hγ hlamI hp₀ hθ).monotoneOn
  rw [poolingMoveUp_def, poolingMoveUp_def, poolingAlphaI_def, poolingAlphaI_def]
  exact mul_le_mul_of_nonneg_left
    (hm (cap_add_ge_div hγ hlamI_lt hf₁) (cap_add_ge_div hγ hlamI_lt hf₂) (by linarith))
    (mul_nonneg hσ hlamI.le)

/-- Under `λ_I < κ_I * γ` and `0 < σ`, `poolingMoveUp` is strictly increasing on `[0, ∞)`. -/
theorem poolingMoveUp_strictMonoOn {σ : ℝ} (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 < σ) (hlamI_lt : lamI < κI * γ) :
    StrictMonoOn (poolingMoveUp κI δI γ lamI p₀ θ σ) (Set.Ici 0) := fun f₁ hf₁ f₂ hf₂ hlt ↦ by
  rw [poolingMoveUp_def, poolingMoveUp_def, poolingAlphaI_def, poolingAlphaI_def]
  exact mul_lt_mul_of_pos_left (alphaStar_strictMonoOn_capacity hδI hγ hlamI hp₀ hθ
    (cap_add_ge_div hγ hlamI_lt hf₁) (cap_add_ge_div hγ hlamI_lt hf₂) (by linarith))
    (mul_pos hσ hlamI)

/-- Under `λ_I < κ_I * γ` and `0 ≤ σ`, `poolingMoveUp` is concave on `[0, ∞)`. -/
theorem poolingMoveUp_concaveOn {σ : ℝ} (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ) :
    ConcaveOn ℝ (Set.Ici 0) (poolingMoveUp κI δI γ lamI p₀ θ σ) := by
  have hconc := (alphaStar_strictConcaveOn_capacity hδI hγ hlamI hp₀ hθ).concaveOn
  refine ⟨convex_Ici _, fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ ?_⟩
  have haff : a • (κI + f₁) + b • (κI + f₂) = κI + (a • f₁ + b • f₂) := by
    simp only [smul_eq_mul]; nlinarith
  have hle := hconc.2 (cap_add_ge_div hγ hlamI_lt hf₁) (cap_add_ge_div hγ hlamI_lt hf₂) ha hb hab
  rw [haff] at hle; simp only [poolingMoveUp_def, poolingAlphaI_def, smul_eq_mul] at hle ⊢
  nlinarith [mul_nonneg hσ hlamI.le]

section StableInfant
variable (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ)
  (hlamI_lt : lamI < κI * γ)
include hδI hγ hlamI hp₀ hθ hlamI_lt

/-- Under `λ_I < κ_I * γ`, `poolingAlphaI` is strictly increasing on `[0, ∞)`. -/
theorem poolingAlphaI_strictMonoOn :
    StrictMonoOn (poolingAlphaI κI δI γ lamI p₀ θ) (Set.Ici 0) := fun f₁ hf₁ f₂ hf₂ hlt ↦ by
  rw [poolingAlphaI_def, poolingAlphaI_def]
  exact alphaStar_strictMonoOn_capacity hδI hγ hlamI hp₀ hθ
    (cap_add_ge_div hγ hlamI_lt hf₁) (cap_add_ge_div hγ hlamI_lt hf₂) (by linarith)

/-- Under `λ_I < κ_I * γ`, `poolingAlphaI` is strictly concave on `[0, ∞)`. -/
theorem poolingAlphaI_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ici 0) (poolingAlphaI κI δI γ lamI p₀ θ) := by
  have hconc := alphaStar_strictConcaveOn_capacity (δ := δI) (γ := γ) (lam := lamI)
    (p₀ := p₀) (θ := θ) hδI hγ hlamI hp₀ hθ
  refine ⟨convex_Ici _, fun f₁ hf₁ f₂ hf₂ hne a b ha hb hab ↦ ?_⟩
  have haff : a • (κI + f₁) + b • (κI + f₂) = κI + (a • f₁ + b • f₂) := by
    simp only [smul_eq_mul]; nlinarith
  simpa only [poolingAlphaI_def, haff] using hconc.2 (cap_add_ge_div hγ hlamI_lt hf₁)
    (cap_add_ge_div hγ hlamI_lt hf₂) (fun heq ↦ hne (by linarith)) ha hb hab

/-- Under `λ_I < κ_I * γ`, `poolingWaitI` is strictly decreasing on `[0, ∞)`. -/
theorem poolingWaitI_strictAntiOn :
    StrictAntiOn (poolingWaitI κI δI γ lamI p₀ θ) (Set.Ici 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  have hκ₁ := cap_add_pos hγ hlamI hlamI_lt hf₁; have hκ₂ := cap_add_pos hγ hlamI hlamI_lt hf₂
  have hlt₁ : lamI < (κI + f₁) * γ :=
    (div_lt_iff₀ hγ).mp ((div_lt_iff₀ hγ).mpr hlamI_lt |>.trans_le (le_add_of_nonneg_right hf₁))
  have hlt₂ : lamI < (κI + f₂) * γ := hlt₁.trans (mul_lt_mul_of_pos_right (by linarith) hγ)
  have hα₁_pos := ((lemma_alpha_star hκ₁.le hδI hγ hlamI hp₀ hθ).1 hlt₁).1
  have hα_lt := poolingAlphaI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt hf₁ hf₂ hlt
  have hα₁_lt_p₀ := alphaStar_lt_p₀ hκ₁.le hδI hγ hlamI hp₀ hθ
  rw [poolingWaitI_def, poolingWaitI_def, poolingAlphaI_def, poolingAlphaI_def,
    expectedWait_alphaStar_of_lt hκ₁.le hδI hγ hlamI hp₀ hθ hlt₁,
    expectedWait_alphaStar_of_lt hκ₂.le hδI hγ hlamI hp₀ hθ hlt₂]
  rw [poolingAlphaI_def] at hα_lt
  have hdiv := div_lt_div_of_pos_left hp₀ hα₁_pos hα_lt
  have hpos₁ : 0 < (p₀ / alphaStar (κI + f₁) δI γ lamI p₀ θ - 1) / θ :=
    div_pos (sub_pos.mpr ((one_lt_div hα₁_pos).2 hα₁_lt_p₀)) hθ
  exact (ENNReal.ofReal_lt_ofReal_iff hpos₁).2
    (div_lt_div_of_pos_right (sub_lt_sub_right hdiv 1) hθ)

/-- On `[0, ∞)` with `λ_I < κ_I * γ`, `(κ_I + f) * U_I(f) = λ_I * α_I*(f) / δ_I`. -/
theorem mul_poolingUtilI_eq {f : ℝ} (hf : 0 ≤ f) :
    (κI + f) * poolingUtilI κI δI γ lamI p₀ θ f =
      lamI * poolingAlphaI κI δI γ lamI p₀ θ f / δI := by
  have hκ_pos := cap_add_pos hγ hlamI hlamI_lt hf
  rw [poolingUtilI_def, poolingAlphaI_def,
    slotUtilization_alphaStar_eq hκ_pos hδI hγ hlamI hp₀ hθ]
  field_simp [hκ_pos.ne', hδI.ne']

/-- Under `λ_I < κ_I * γ`, `f ↦ (κ_I + f) * U_I(f)` is strictly increasing on `[0, ∞)`. -/
theorem mul_poolingUtilI_strictMonoOn :
    StrictMonoOn (fun f ↦ (κI + f) * poolingUtilI κI δI γ lamI p₀ θ f) (Set.Ici 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt; dsimp only
  rw [mul_poolingUtilI_eq hδI hγ hlamI hp₀ hθ hlamI_lt hf₁,
    mul_poolingUtilI_eq hδI hγ hlamI hp₀ hθ hlamI_lt hf₂]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (poolingAlphaI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt hf₁ hf₂ hlt) hlamI) hδI

end StableInfant
end InfantPooling

/-- For `κ_T ≠ 0`, `κ_T * poolingUtilT f = (poolingMoveUp f + λ_T * poolingAlphaT f) / δ_T`. -/
theorem mul_poolingUtilT_eq {κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ} (hκT : κT ≠ 0) :
    κT * poolingUtilT κI κT δI δT γ lamI lamT p₀ θ σ f = (poolingMoveUp κI δI γ lamI p₀ θ σ f +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT := by
  rw [poolingUtilT_def, toddlerUtilAt_def, toddlerUtilization_def, poolingAlphaT_def]
  field_simp [hκT]

/-! ### Maximal Flexible Capacity `poolingMaxFlex` and `lemma_pooling_alpha` -/

section LendableHelpers
variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}

private lemma poolingLendable_zero_lt (hκT : 0 < κT) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT) :
    poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ 0 < κT := by
  rw [poolingLendable_def, poolingMoveUp_zero, poolingAlphaT_zero, zero_add]
  have hlt := toddlerUtilAt_lt_one_of_lt hκT hδT hγ hlamT hp₀ hθ hg0
  rw [toddlerUtilAt_def, toddlerUtilization_def, div_lt_one (mul_pos hκT hδT)] at hlt
  exact (div_lt_iff₀ hδT).mpr hlt

private lemma poolingLendable_continuousOn_of_le {a b : ℝ} (hκI : 0 ≤ κI) (hδI : 0 < δI)
    (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀)
    (hθ : 0 < θ) (ha : 0 ≤ a)
    (hle : ∀ f ∈ Set.Icc a b, poolingMoveUp κI δI γ lamI p₀ θ σ f ≤ κT * δT) :
    ContinuousOn (poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Icc a b) := by
  have hg : ContinuousOn (poolingMoveUp κI δI γ lamI p₀ θ σ) (Set.Icc a b) :=
    (poolingMoveUp_continuousOn (σ := σ) hκI hδI hγ hlamI hp₀ hθ).mono fun _ hf ↦
      Set.mem_Ici.mpr (ha.trans hf.1)
  have hαT : ContinuousOn (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Icc a b) := by
    rw [show poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ =
        toddlerAlpha κT δT γ lamT p₀ θ ∘ poolingMoveUp κI δI γ lamI p₀ θ σ from
      funext (poolingAlphaT_def κI κT δI δT γ lamI lamT p₀ θ σ)]
    exact (toddlerAlpha_continuousOn_Iic hδT hγ hlamT hp₀ hθ).comp hg fun f hf ↦
      Set.mem_Iic.mpr (hle f hf)
  rw [show poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ = fun f ↦ f +
      (poolingMoveUp κI δI γ lamI p₀ θ σ f +
        lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT from
    funext (poolingLendable_def κI κT δI δT γ lamI lamT p₀ θ σ)]
  exact continuousOn_id.add ((hg.add (continuousOn_const.mul hαT)).div_const δT)

private lemma poolingLendable_strictMono_of_le {f₁ f₂ : ℝ} (hδI : 0 < δI) (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ) (hf₁ : 0 ≤ f₁) (hf₂ : f₁ < f₂)
    (hg₂ : poolingMoveUp κI δI γ lamI p₀ θ σ f₂ ≤ κT * δT) :
    poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f₁ <
      poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f₂ := by
  have hm := poolingMoveUp_monotoneOn hδI hγ hlamI hp₀ hθ hσ hlamI_lt hf₁ (hf₁.trans hf₂.le)
    hf₂.le
  have hsum : poolingMoveUp κI δI γ lamI p₀ θ σ f₁ +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f₁ ≤
      poolingMoveUp κI δI γ lamI p₀ θ σ f₂ +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f₂ := by
    rw [poolingAlphaT_def, poolingAlphaT_def]
    exact hm.eq_or_lt.elim (fun h ↦ by rw [h]) fun h ↦
      (toddlerTotalEnroll_strictMonoOn_Iic hδT hγ hlamT hp₀ hθ (hm.trans hg₂) hg₂ h).le
  rw [poolingLendable_def, poolingLendable_def]
  exact add_lt_add_of_lt_of_le hf₂ (div_le_div_of_nonneg_right hsum hδT.le)

/-- Existence and uniqueness of the maximal flexible capacity `fHat ∈ (0, κ_T]` solving
`poolingLendable ... fHat = κ_T` with `poolingMoveUp ... fHat < κ_T * δ_T`. -/
theorem existsUnique_poolingMaxFlex (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hlamI_lt : lamI < κI * γ) (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT) :
    ∃! fHat, fHat ∈ Set.Ioc 0 κT ∧ poolingMoveUp κI δI γ lamI p₀ θ σ fHat < κT * δT ∧
      poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ fHat = κT := by
  have hκI_pos := (div_pos hlamI hγ).trans ((div_lt_iff₀ hγ).mpr hlamI_lt)
  have hl0 := poolingLendable_zero_lt (κI := κI) (lamI := lamI) hκT hδT hγ hlamT hp₀ hθ hg0
  have hmono_g := poolingMoveUp_monotoneOn (κI := κI) hδI hγ hlamI hp₀ hθ hσ hlamI_lt
  have hex : ∃ fHat ∈ Set.Ioc 0 κT, poolingMoveUp κI δI γ lamI p₀ θ σ fHat < κT * δT ∧
      poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ fHat = κT := by
    rcases lt_or_ge (poolingMoveUp κI δI γ lamI p₀ θ σ κT) (κT * δT) with hgK | hgK
    · have hl_cont := poolingLendable_continuousOn_of_le hκI_pos.le hδI hδT hγ hlamI hlamT hp₀ hθ
        le_rfl fun _ hf ↦ (hmono_g hf.1 hκT.le hf.2).trans hgK.le
      have hlK : κT ≤ poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ κT := by
        rw [poolingLendable_def]
        have hg_nn : 0 ≤ poolingMoveUp κI δI γ lamI p₀ θ σ κT := poolingMoveUp_nonneg hσ hlamI.le
        linarith [div_nonneg (add_nonneg hg_nn
          (mul_nonneg hlamT.le (poolingAlphaT_nonneg κI κT δI δT γ lamI lamT p₀ θ σ κT))) hδT.le]
      obtain ⟨fHat, hf_mem, hf_eq⟩ := intermediate_value_Icc hκT.le hl_cont ⟨hl0.le, hlK⟩
      exact ⟨fHat, ⟨lt_of_le_of_ne hf_mem.1 fun h0 ↦ by rw [← h0] at hf_eq; linarith, hf_mem.2⟩,
        (hmono_g hf_mem.1 hκT.le hf_mem.2).trans_lt hgK, hf_eq⟩
    · obtain ⟨f₁, hf₁_mem, hf₁_eq⟩ := intermediate_value_Icc hκT.le
        ((poolingMoveUp_continuousOn (σ := σ) hκI_pos.le hδI hγ hlamI hp₀ hθ).mono
          Set.Icc_subset_Ici_self) ⟨by rw [poolingMoveUp_zero]; exact hg0.le, hgK⟩
      have hσ_pos : 0 < σ := lt_of_le_of_ne hσ fun h0 ↦ by
        rw [poolingMoveUp_def, ← h0, zero_mul, zero_mul] at hf₁_eq; linarith [mul_pos hκT hδT]
      have hl_cont := poolingLendable_continuousOn_of_le hκI_pos.le hδI hδT hγ hlamI hlamT hp₀ hθ
        le_rfl fun _ hf ↦ (hmono_g hf.1 hf₁_mem.1 hf.2).trans hf₁_eq.le
      have hl₁ : κT < poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f₁ := by
        rw [poolingLendable_def, poolingAlphaT_def, hf₁_eq,
          toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ (toddlerCrit_lt_cap hδT hγ hlamT).le
            le_rfl, mul_zero, add_zero, mul_div_cancel_right₀ _ hδT.ne']
        exact lt_add_of_pos_left _ (lt_of_le_of_ne hf₁_mem.1 fun h0 ↦ by
          rw [← h0, poolingMoveUp_zero] at hf₁_eq; linarith)
      obtain ⟨fHat, hf_mem, hf_eq⟩ := intermediate_value_Icc hf₁_mem.1 hl_cont ⟨hl0.le, hl₁.le⟩
      have hf_lt : fHat < f₁ := lt_of_le_of_ne hf_mem.2 fun h1 ↦ by rw [h1] at hf_eq; linarith
      exact ⟨fHat, ⟨lt_of_le_of_ne hf_mem.1 fun h0 ↦ by rw [← h0] at hf_eq; linarith,
        hf_lt.le.trans hf₁_mem.2⟩, hf₁_eq ▸ poolingMoveUp_strictMonoOn hδI hγ hlamI hp₀ hθ hσ_pos
          hlamI_lt hf_mem.1 hf₁_mem.1 hf_lt, hf_eq⟩
  obtain ⟨fHat, hfHat, hlt, heq⟩ := hex
  refine ⟨fHat, ⟨hfHat, hlt, heq⟩, fun f ⟨hf_mem, hflt, hfeq⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hf_lt | hf_gt
  · linarith [poolingLendable_strictMono_of_le hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt
      hf_mem.1.le hf_lt hlt.le]
  · linarith [poolingLendable_strictMono_of_le hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt
      hfHat.1.le hf_gt hflt.le]

end LendableHelpers

/-- Maximal number of flexible toddler slots `fHat ∈ (0, κ_T]` solving `ℓ(fHat) = κ_T`
when `λ_I < κ_I * γ` and `g(0) < κ_T * δ_T` (defaulting to `0` off-domain). -/
def poolingMaxFlex (κI κT δI δT γ lamI lamT p₀ θ σ : ℝ) : ℝ :=
  if h : 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧ 0 < p₀ ∧ 0 < θ ∧
      0 ≤ σ ∧ lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT then
    (existsUnique_poolingMaxFlex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2).choose
  else 0

theorem poolingMaxFlex_def (κI κT δI δT γ lamI lamT p₀ θ σ : ℝ) :
    poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ =
      if h : 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧ 0 < p₀ ∧ 0 < θ ∧
          0 ≤ σ ∧ lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT then
        (existsUnique_poolingMaxFlex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
          h.2.2.2.2.2.2.2.2.2.2).choose
      else 0 := rfl

private lemma poolingMaxFlex_spec {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ} (hκT : 0 < κT)
    (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT) :
    poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ ∈ Set.Ioc 0 κT ∧
      poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) <
        κT * δT ∧
      poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) = κT := by
  rw [poolingMaxFlex_def]; split_ifs with h
  · exact (existsUnique_poolingMaxFlex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2).choose_spec.1
  · exfalso; exact h ⟨hκT, hδI, hδT, hγ, hlamI, hlamT, hp₀, hθ, hσ, hlamI_lt, hg0⟩

/-- `poolingMaxFlex` is nonnegative everywhere. -/
theorem poolingMaxFlex_nonneg (κI κT δI δT γ lamI lamT p₀ θ σ : ℝ) :
    0 ≤ poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ := by
  rw [poolingMaxFlex_def]; split_ifs with h
  · exact (existsUnique_poolingMaxFlex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2).choose_spec.1.1.1.le
  · exact le_rfl

/-- For `0 ≤ κ_T`, `poolingMaxFlex` is at most `κ_T`. -/
theorem poolingMaxFlex_le_κT {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ} (hκT : 0 ≤ κT) :
    poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ ≤ κT := by
  rw [poolingMaxFlex_def]; split_ifs with h
  · exact (existsUnique_poolingMaxFlex h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2).choose_spec.1.1.2
  · exact hκT

section MaxFlexProps
variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}
variable (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI)
  (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ)
include hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt

section WithGradBound
variable (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
include hg0

/-- Under `λ_I < κ_I * γ` and `g(0) < κ_T * δ_T`, `poolingMaxFlex` is strictly positive. -/
theorem poolingMaxFlex_pos : 0 < poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ :=
  (poolingMaxFlex_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).1.1

/-- Move-up rate at `poolingMaxFlex` stays strictly below `κ_T * δ_T`. -/
theorem poolingMaxFlex_moveUp_lt :
    poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) <
      κT * δT := (poolingMaxFlex_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).2.1

/-- `poolingMaxFlex` satisfies the lendable capacity balance `ℓ(fHat) = κ_T`. -/
theorem poolingMaxFlex_lendable_eq :
    poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) = κT :=
  (poolingMaxFlex_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).2.2

/-- Uniqueness characterization of `poolingMaxFlex`. -/
theorem poolingMaxFlex_unique {f : ℝ} (hf_mem : f ∈ Set.Ioc 0 κT)
    (hfg : poolingMoveUp κI δI γ lamI p₀ θ σ f < κT * δT)
    (hfl : poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f = κT) :
    f = poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ :=
  (existsUnique_poolingMaxFlex hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).unique
    ⟨hf_mem, hfg, hfl⟩ (poolingMaxFlex_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0)

/-- On `[0, fHat]`, `poolingMoveUp` stays strictly below `κ_T * δ_T`. -/
theorem poolingMaxFlex_moveUp_lt_on_Icc {f : ℝ}
    (hf : f ∈ Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :
    poolingMoveUp κI δI γ lamI p₀ θ σ f < κT * δT :=
  (poolingMoveUp_monotoneOn hδI hγ hlamI hp₀ hθ hσ hlamI_lt hf.1
    (poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).le hf.2).trans_lt
    (poolingMaxFlex_moveUp_lt hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0)

/-- On `[0, fHat]`, `poolingMoveUp` is at most `κ_T * δ_T`. -/
theorem poolingMaxFlex_moveUp_le_on_Icc {f : ℝ}
    (hf : f ∈ Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :
    poolingMoveUp κI δI γ lamI p₀ θ σ f ≤ κT * δT :=
  (poolingMaxFlex_moveUp_lt_on_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0 hf).le

/-- Finite external toddler wait at `fHat` implies `g(f) < g_c` and finite wait on `[0, fHat]`. -/
theorem toddlerWait_finite_on_Icc_of_hat (hwait_hat : toddlerExpectedWait κT δT γ lamT
    (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤) :
    ∀ f ∈ Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ),
      poolingMoveUp κI δI γ lamI p₀ θ σ f < toddlerCriticalGrad κT δT γ lamT ∧
        toddlerExpectedWait κT δT γ lamT (poolingMoveUp κI δI γ lamI p₀ θ σ f)
          (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) < ⊤ := by
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0
  rw [poolingAlphaT_def, toddlerWait_lt_top_iff hδT hγ hlamT hp₀ hθ] at hwait_hat
  intro f hf
  have hlt := (poolingMoveUp_monotoneOn hδI hγ hlamI hp₀ hθ hσ hlamI_lt hf.1 hfHat_pos.le
    hf.2).trans_lt hwait_hat
  exact ⟨hlt, by rw [poolingAlphaT_def]; exact (toddlerWait_lt_top_iff hδT hγ hlamT hp₀ hθ).2 hlt⟩

/-- When `λ_T / γ < fHat`, the external toddler wait at `f = fHat` is automatically finite. -/
theorem toddlerWait_finite_at_hat_of_gt
    (hfHat_gt : lamT / γ < poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) :
    toddlerExpectedWait κT δT γ lamT
      (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
      (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤ := by
  by_contra! hge
  rw [top_le_iff, poolingAlphaT_def, toddlerWait_eq_top_iff hδT hγ hlamT hp₀ hθ] at hge
  have hg_lt := poolingMaxFlex_moveUp_lt hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0
  have hα0 : poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) = 0 := by
    rw [poolingAlphaT_def]; exact toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ hge hg_lt.le
  have hl_eq := poolingMaxFlex_lendable_eq hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0
  rw [poolingLendable_def, hα0, mul_zero, add_zero] at hl_eq; rw [toddlerCriticalGrad_def] at hge
  have hdiv := div_le_div_of_nonneg_right hge hδT.le
  rw [mul_div_cancel_left₀ _ hδT.ne'] at hdiv; linarith

/-- **Capacity Relief and Move-Up Flow**: on `[0, fHat]`,
(i) `poolingAlphaI` and `f ↦ (κ_I + f) * poolingUtilI f` strictly increase while `poolingWaitI`
strictly decreases; (ii) if `0 < σ`, `poolingAlphaT` strictly decreases and
`f ↦ κ_T * poolingUtilT f` strictly increases, whereas if `σ = 0`, both are constant. -/
theorem lemma_pooling_alpha (hwait_hat : toddlerExpectedWait κT δT γ lamT
    (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤) :
    let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
    (StrictMonoOn (poolingAlphaI κI δI γ lamI p₀ θ) (Set.Icc 0 fHat) ∧
      StrictAntiOn (poolingWaitI κI δI γ lamI p₀ θ) (Set.Icc 0 fHat) ∧
      (∀ f ∈ Set.Icc 0 fHat, (κI + f) * poolingUtilI κI δI γ lamI p₀ θ f =
        lamI * poolingAlphaI κI δI γ lamI p₀ θ f / δI) ∧
      StrictMonoOn (fun f ↦ (κI + f) * poolingUtilI κI δI γ lamI p₀ θ f) (Set.Icc 0 fHat)) ∧
    ((0 < σ → StrictAntiOn (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Icc 0 fHat) ∧
        StrictMonoOn (fun f ↦ κT * poolingUtilT κI κT δI δT γ lamI lamT p₀ θ σ f)
          (Set.Icc 0 fHat)) ∧
      (σ = 0 →
        (∀ f ∈ Set.Icc 0 fHat, poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f =
          toddlerAlpha κT δT γ lamT p₀ θ 0) ∧
        (∀ f ∈ Set.Icc 0 fHat, κT * poolingUtilT κI κT δI δT γ lamI lamT p₀ θ σ f =
          κT * toddlerUtilAt κT δT γ lamT p₀ θ 0))) := by
  intro fHat
  have hfin := toddlerWait_finite_on_Icc_of_hat hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ
    hlamI_lt hg0 hwait_hat
  refine ⟨⟨(poolingAlphaI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt).mono Set.Icc_subset_Ici_self,
      (poolingWaitI_strictAntiOn hδI hγ hlamI hp₀ hθ hlamI_lt).mono Set.Icc_subset_Ici_self,
      fun f hf ↦ mul_poolingUtilI_eq hδI hγ hlamI hp₀ hθ hlamI_lt hf.1,
      (mul_poolingUtilI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt).mono Set.Icc_subset_Ici_self⟩,
    ⟨fun hσ_pos ↦ ⟨fun f₁ hf₁ f₂ hf₂ hlt ↦ ?_, fun f₁ hf₁ f₂ hf₂ hlt ↦ ?_⟩,
      fun h0 ↦ ⟨fun _ _ ↦ by rw [poolingAlphaT_def, poolingMoveUp_def, h0, zero_mul, zero_mul],
        fun _ _ ↦ by rw [poolingUtilT_def, poolingMoveUp_def, h0, zero_mul, zero_mul]⟩⟩⟩
  · rw [poolingAlphaT_def, poolingAlphaT_def]
    exact toddlerAlpha_strictAntiOn_Iic hδT hγ hlamT hp₀ hθ (hfin f₁ hf₁).1.le (hfin f₂ hf₂).1.le
      (poolingMoveUp_strictMonoOn hδI hγ hlamI hp₀ hθ hσ_pos hlamI_lt hf₁.1 hf₂.1 hlt)
  · dsimp only; rw [poolingUtilT_def, poolingUtilT_def]
    exact mul_lt_mul_of_pos_left (toddlerUtilAt_strictMonoOn hκT hδT hγ hlamT hp₀ hθ
      ⟨poolingMoveUp_nonneg hσ hlamI.le,
        (hfin f₁ hf₁).1.le.trans (toddlerCrit_lt_cap hδT hγ hlamT).le⟩
      ⟨poolingMoveUp_nonneg hσ hlamI.le,
        (hfin f₂ hf₂).1.le.trans (toddlerCrit_lt_cap hδT hγ hlamT).le⟩
      (poolingMoveUp_strictMonoOn hδI hγ hlamI hp₀ hθ hσ_pos hlamI_lt hf₁.1 hf₂.1 hlt)) hκT

end WithGradBound

/-- Positive feasible flexibility exists iff `infantGrad < κ_T * δ_T`. -/
theorem exists_poolingFeasible_pos_iff_grad_lt :
    (∃ f > 0, poolingMoveUp κI δI γ lamI p₀ θ σ f ≤ κT * δT ∧
        poolingLendable κI κT δI δT γ lamI lamT p₀ θ σ f ≤ κT) ↔
      infantGrad κI δI γ lamI p₀ θ σ < κT * δT := by
  constructor
  · rintro ⟨f, hf_pos, _, hfl⟩; rw [poolingLendable_def] at hfl
    have hα_nn := poolingAlphaT_nonneg κI κT δI δT γ lamI lamT p₀ θ σ f
    have h1 : poolingMoveUp κI δI γ lamI p₀ θ σ f / δT ≤
        (poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hlamT.le hα_nn)) hδT.le
    have hg_lt :=
      (div_lt_iff₀ hδT).mp (by linarith : poolingMoveUp κI δI γ lamI p₀ θ σ f / δT < κT)
    have hg_mono := poolingMoveUp_monotoneOn (κI := κI) hδI hγ hlamI hp₀ hθ hσ hlamI_lt
      le_rfl hf_pos.le hf_pos.le
    rw [poolingMoveUp_zero] at hg_mono; exact hg_mono.trans_lt hg_lt
  · exact fun hg0 ↦ ⟨poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ,
      poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0,
      (poolingMaxFlex_moveUp_lt hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).le,
      (poolingMaxFlex_lendable_eq hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).le⟩

/-- `0 < poolingMaxFlex` holds iff `infantGrad < κ_T * δ_T`. -/
theorem poolingMaxFlex_pos_iff_grad_lt :
    0 < poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ ↔
      infantGrad κI δI γ lamI p₀ θ σ < κT * δT := by
  refine ⟨fun hpos ↦ ?_, poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt⟩
  rw [poolingMaxFlex_def] at hpos; split_ifs at hpos with h
  · exact h.2.2.2.2.2.2.2.2.2.2
  · exact absurd hpos (lt_irrefl 0)

end MaxFlexProps

/-- `MixedAgeCenter` specialization of `lemma_pooling_alpha`. -/
theorem lemma_pooling_alpha_center (m : MixedAgeCenter) (hKT : 0 < m.toddlerSlots)
    (hδI : 0 < m.infantDepartureRate) (hδT : 0 < m.toddlerDepartureRate) (hγ : 0 < m.offerRate)
    (hlamI : 0 < m.infantArrivalRate) (hlamT : 0 < m.toddlerArrivalRate)
    (hp₀ : 0 < m.initAcceptProb) (hθ : 0 < m.impatienceRate) (hσ : 0 ≤ m.retentionProb)
    (hlamI_lt : m.infantArrivalRate < (m.infantSlots : ℝ) * m.offerRate)
    (hg0 : infantGrad (m.infantSlots : ℝ) m.infantDepartureRate m.offerRate m.infantArrivalRate
      m.initAcceptProb m.impatienceRate m.retentionProb <
        (m.toddlerSlots : ℝ) * m.toddlerDepartureRate) :
    let K_I : ℝ := m.infantSlots; let K_T : ℝ := m.toddlerSlots
    let δI := m.infantDepartureRate; let δT := m.toddlerDepartureRate; let γ := m.offerRate
    let lamI := m.infantArrivalRate; let lamT := m.toddlerArrivalRate; let p₀ := m.initAcceptProb
    let θ := m.impatienceRate; let σ := m.retentionProb
    let fHat := poolingMaxFlex K_I K_T δI δT γ lamI lamT p₀ θ σ
    toddlerExpectedWait K_T δT γ lamT (poolingMoveUp K_I δI γ lamI p₀ θ σ fHat)
        (poolingAlphaT K_I K_T δI δT γ lamI lamT p₀ θ σ fHat) < ⊤ →
      (StrictMonoOn (poolingAlphaI K_I δI γ lamI p₀ θ) (Set.Icc 0 fHat) ∧
        StrictAntiOn (poolingWaitI K_I δI γ lamI p₀ θ) (Set.Icc 0 fHat) ∧
        (∀ f ∈ Set.Icc 0 fHat, (K_I + f) * poolingUtilI K_I δI γ lamI p₀ θ f =
          lamI * poolingAlphaI K_I δI γ lamI p₀ θ f / δI) ∧
        StrictMonoOn (fun f ↦ (K_I + f) * poolingUtilI K_I δI γ lamI p₀ θ f) (Set.Icc 0 fHat)) ∧
      ((0 < σ → StrictAntiOn (poolingAlphaT K_I K_T δI δT γ lamI lamT p₀ θ σ) (Set.Icc 0 fHat) ∧
          StrictMonoOn (fun f ↦ K_T * poolingUtilT K_I K_T δI δT γ lamI lamT p₀ θ σ f)
            (Set.Icc 0 fHat)) ∧
        (σ = 0 →
          (∀ f ∈ Set.Icc 0 fHat, poolingAlphaT K_I K_T δI δT γ lamI lamT p₀ θ σ f =
            toddlerAlpha K_T δT γ lamT p₀ θ 0) ∧
          (∀ f ∈ Set.Icc 0 fHat, K_T * poolingUtilT K_I K_T δI δT γ lamI lamT p₀ θ σ f =
            K_T * toddlerUtilAt K_T δT γ lamT p₀ θ 0))) :=
  lemma_pooling_alpha (Nat.cast_pos.mpr hKT) hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0

section BoundaryRegularity
variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}

/-- Differentiability of `poolingAlphaI` at any `f ≥ 0` when `λ_I < κ_I * γ`. -/
theorem hasDerivAt_poolingAlphaI {f : ℝ} (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlamI_lt : lamI < κI * γ) (hf : 0 ≤ f) :
    HasDerivAt (poolingAlphaI κI δI γ lamI p₀ θ)
      (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ f))⁻¹ f := by
  have hlt : lamI / γ < κI + f := by linarith [(div_lt_iff₀ hγ).mpr hlamI_lt]
  have hcomp := (hasDerivAt_alphaStar_capacity (κ := κI + f) hδI hγ hlamI hp₀ hθ hlt).comp f
    ((hasDerivAt_id' f).const_add κI)
  rw [show ((alphaStar · δI γ lamI p₀ θ) ∘ (κI + ·)) = poolingAlphaI κI δI γ lamI p₀ θ from
    (funext (poolingAlphaI_def κI δI γ lamI p₀ θ)).symm] at hcomp
  simpa only [mul_one, poolingAlphaI_def] using hcomp

/-- Right derivative of `poolingAlphaI` at `f = 0`. -/
theorem hasDerivWithinAt_poolingAlphaI_zero (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlamI_lt : lamI < κI * γ) :
    HasDerivWithinAt (poolingAlphaI κI δI γ lamI p₀ θ)
      (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹ (Set.Ici 0) 0 :=
  (hasDerivAt_poolingAlphaI hδI hγ hlamI hp₀ hθ hlamI_lt le_rfl).hasDerivWithinAt

/-- Right derivative of `poolingMoveUp` at `f = 0`. -/
theorem hasDerivWithinAt_poolingMoveUp_zero (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlamI_lt : lamI < κI * γ) :
    HasDerivWithinAt (poolingMoveUp κI δI γ lamI p₀ θ σ)
      (σ * lamI * (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹)
      (Set.Ici 0) 0 := by
  rw [show poolingMoveUp κI δI γ lamI p₀ θ σ = (σ * lamI * poolingAlphaI κI δI γ lamI p₀ θ ·) from
    funext (poolingMoveUp_def κI δI γ lamI p₀ θ σ)]
  exact (hasDerivWithinAt_poolingAlphaI_zero hδI hγ hlamI hp₀ hθ hlamI_lt).const_mul (σ * lamI)

/-- Right derivative of `poolingAlphaT` at `f = 0` when `g(0) < g_c`. -/
theorem hasDerivWithinAt_poolingAlphaT_zero (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < toddlerCriticalGrad κT δT γ lamT) :
    HasDerivWithinAt (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ)
      (-(δT * eqCapacityDeriv δT γ lamT p₀ θ
          (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ 0))⁻¹ *
        (σ * lamI * (eqCapacityDeriv δI γ lamI p₀ θ
          (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹)) (Set.Ici 0) 0 := by
  have hg0' : poolingMoveUp κI δI γ lamI p₀ θ σ 0 < toddlerCriticalGrad κT δT γ lamT := by
    rwa [poolingMoveUp_zero]
  have hcomp := (hasDerivAt_toddlerAlpha_of_lt hδT hγ hlamT hp₀ hθ hg0').comp_hasDerivWithinAt 0
    (hasDerivWithinAt_poolingMoveUp_zero (κI := κI) (σ := σ) hδI hγ hlamI hp₀ hθ hlamI_lt)
  rw [show (toddlerAlpha κT δT γ lamT p₀ θ ∘ poolingMoveUp κI δI γ lamI p₀ θ σ) =
      poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ from
    (funext (poolingAlphaT_def κI κT δI δT γ lamI lamT p₀ θ σ)).symm] at hcomp
  simpa only [poolingAlphaT_def] using hcomp

/-- Continuity of `poolingAlphaT` on `[0, b]` whenever `g(b) ≤ κ_T * δ_T`. -/
theorem poolingAlphaT_continuousOn {b : ℝ} (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hlamI_lt : lamI < κI * γ) (hb : 0 ≤ b)
    (hgb : poolingMoveUp κI δI γ lamI p₀ θ σ b ≤ κT * δT) :
    ContinuousOn (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Icc 0 b) := by
  have hκI_pos := (div_pos hlamI hγ).trans ((div_lt_iff₀ hγ).mpr hlamI_lt)
  rw [show poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ =
      toddlerAlpha κT δT γ lamT p₀ θ ∘ poolingMoveUp κI δI γ lamI p₀ θ σ from
    funext (poolingAlphaT_def κI κT δI δT γ lamI lamT p₀ θ σ)]
  exact (toddlerAlpha_continuousOn_Iic hδT hγ hlamT hp₀ hθ).comp
    ((poolingMoveUp_continuousOn hκI_pos.le hδI hγ hlamI hp₀ hθ).mono Set.Icc_subset_Ici_self)
    fun _ hf ↦ Set.mem_Iic.mpr ((poolingMoveUp_monotoneOn hδI hγ hlamI hp₀ hθ hσ hlamI_lt
      hf.1 hb hf.2).trans hgb)

/-- Concavity of `g(f) + λ_T * α_T*(f)` on `[0, b]` whenever `g(b) ≤ g_c`. -/
theorem poolingTotalEnrollT_concaveOn {b : ℝ} (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hlamI_lt : lamI < κI * γ) (hb : 0 ≤ b)
    (hgb : poolingMoveUp κI δI γ lamI p₀ θ σ b ≤ toddlerCriticalGrad κT δT γ lamT) :
    ConcaveOn ℝ (Set.Icc 0 b)
      (fun f ↦ poolingMoveUp κI δI γ lamI p₀ θ σ f +
        lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) := by
  have hT_conc :=
    (toddlerTotalEnroll_strictConcaveOn_stable (κT := κT) hδT hγ hlamT hp₀ hθ).concaveOn
  have hT_mono := (toddlerTotalEnroll_strictMonoOn_Iic (κT := κT) hδT hγ hlamT hp₀ hθ).monotoneOn
  have hg_conc := poolingMoveUp_concaveOn (κI := κI) (σ := σ) hδI hγ hlamI hp₀ hθ hσ hlamI_lt
  have hcrit_le := (toddlerCrit_lt_cap (κT := κT) hδT hγ hlamT).le
  have hmem : ∀ f ∈ Set.Icc 0 b,
      poolingMoveUp κI δI γ lamI p₀ θ σ f ∈ Set.Iic (toddlerCriticalGrad κT δT γ lamT) :=
    fun _ hf ↦ Set.mem_Iic.mpr
      ((poolingMoveUp_monotoneOn hδI hγ hlamI hp₀ hθ hσ hlamI_lt hf.1 hb hf.2).trans hgb)
  refine ⟨convex_Icc 0 b, fun f₁ hf₁ f₂ hf₂ a b' ha hb' hab ↦ ?_⟩
  have hmid := (convex_Iic (toddlerCriticalGrad κT δT γ lamT)) (hmem f₁ hf₁) (hmem f₂ hf₂)
    ha hb' hab
  have h1 := hT_conc.2 (hmem f₁ hf₁) (hmem f₂ hf₂) ha hb' hab
  have h2 := hT_mono (hmid.trans hcrit_le)
    ((hmem (a • f₁ + b' • f₂) ((convex_Icc 0 b) hf₁ hf₂ ha hb' hab)).trans hcrit_le)
    (hg_conc.2 hf₁.1 hf₂.1 ha hb' hab)
  simpa only [poolingAlphaT_def] using h1.trans h2

end BoundaryRegularity
end Papers.arxiv_2610_12732
