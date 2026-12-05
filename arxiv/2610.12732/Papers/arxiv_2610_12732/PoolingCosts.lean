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

public import Papers.arxiv_2610_12732.PoolingEquilibrium

/-!
# Mixed-Age Classroom Pooling Cost Objective and Branch Regularity

Formalizes the two-sided capacity-pooling cost objective (`\eqref{eq:pooling_objective}`,
`\eqref{eq:TC-alt}`, and `\eqref{eq:pooling_threshold}`) from Section 5 and Appendix A.5 of
Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`): reverse capacity `poolingMaxReverse`,
two-branch extensions `poolingAlphaIFull`, `poolingMoveUpFull`, `poolingAlphaTFull`, and
`poolingTotalCost`, the marginal benefit threshold `poolingThresholdLHS` at `f = 0`, global
continuity and existence of global optima on `[-fCheck, fHat]`, strict monotonicity on the
reverse branch `[-fCheck, 0]`, and strict convexity and unique minimization on `[0, fHat]`.

## Main declarations

* **Reverse capacity and two-branch extensions**: `poolingMaxReverse`, `poolingMaxReverse_pos`,
  `poolingAlphaIFull`, `poolingMoveUpFull`, `poolingAlphaTFull`, `poolingTotalCost`, and
  `poolingThresholdLHS`.
* **Continuity, reverse-branch monotonicity, and forward-branch convexity**:
  `poolingTotalCost_continuousOn_right`, `poolingTotalCost_continuousOn`,
  `exists_poolingGlobalMin`, `poolingTotalCost_strictMonoOn_neg`,
  `poolingTotalCost_neg_lt_zero`, `poolingTotalCost_isMinOn_neg`,
  `poolingTotalCost_neg_unique`, `hasDerivWithinAt_poolingTotalCost_zero`,
  `poolingTotalCost_strictConvexOn`, and `existsUnique_poolingRightMin`.

## Source correspondence

* `sec5-pooling.tex` and `A5-pooling.tex`:
  `\eqref{eq:pooling_objective}`, `\eqref{eq:TC-alt}`, `\eqref{eq:pooling_threshold}`, and the
  branch-regularity steps of `\label{prop:optimal_pooling}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

/-! ### Reverse Capacity and Extended Piecewise Definitions -/

/-- Maximum number of infant slots `fCheck = κ_I - λ_I * α_I*(0) / δ_I` lendable to the toddler
classroom (`\check{f}`). -/
def poolingMaxReverse (κI δI γ lamI p₀ θ : ℝ) : ℝ :=
  κI - lamI * alphaStar κI δI γ lamI p₀ θ / δI

theorem poolingMaxReverse_def (κI δI γ lamI p₀ θ : ℝ) :
    poolingMaxReverse κI δI γ lamI p₀ θ = κI - lamI * alphaStar κI δI γ lamI p₀ θ / δI := rfl

/-- `poolingMaxReverse` equals expected empty infant slots `κ_I * (1 - U_I(α_I*(0)))`. -/
theorem poolingMaxReverse_eq_expectedEmptySlots {κI δI γ lamI p₀ θ : ℝ} (hκI : 0 < κI)
    (hδI : 0 < δI) (hγ : 0 < γ) (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    poolingMaxReverse κI δI γ lamI p₀ θ =
      expectedEmptySlots κI δI γ lamI (alphaStar κI δI γ lamI p₀ θ) := by
  rw [poolingMaxReverse_def, expectedEmptySlots_def,
    slotUtilization_alphaStar_eq hκI hδI hγ hlamI hp₀ hθ]
  field_simp [hκI.ne', hδI.ne']

/-- The maximum reverse flexibility capacity `poolingMaxReverse` is strictly positive. -/
theorem poolingMaxReverse_pos {κI δI γ lamI p₀ θ : ℝ} (hκI : 0 < κI) (hδI : 0 < δI)
    (hγ : 0 < γ) (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    0 < poolingMaxReverse κI δI γ lamI p₀ θ := by
  rw [poolingMaxReverse_eq_expectedEmptySlots hκI hδI hγ hlamI hp₀ hθ, expectedEmptySlots_def]
  exact mul_pos hκI
    (sub_pos.mpr (slotUtilization_lt_one hκI hδI hγ.le (alphaStar_nonneg _ _ _ _ _ _)))

/-- `poolingMaxReverse` never exceeds `κ_I` when `0 < δ_I` and `0 ≤ λ_I`. -/
theorem poolingMaxReverse_le {κI δI γ lamI p₀ θ : ℝ} (hδI : 0 < δI) (hlamI : 0 ≤ lamI) :
    poolingMaxReverse κI δI γ lamI p₀ θ ≤ κI := by
  rw [poolingMaxReverse_def]
  linarith [div_nonneg (mul_nonneg hlamI (alphaStar_nonneg κI δI γ lamI p₀ θ)) hδI.le]

/-- Infant acceptance probability extended to both branches: `α_I*(0)` on `f ≤ 0`,
`poolingAlphaI ... f` on `0 ≤ f`. -/
def poolingAlphaIFull (κI δI γ lamI p₀ θ f : ℝ) : ℝ :=
  poolingAlphaI κI δI γ lamI p₀ θ (max f 0)

theorem poolingAlphaIFull_def (κI δI γ lamI p₀ θ f : ℝ) :
    poolingAlphaIFull κI δI γ lamI p₀ θ f = poolingAlphaI κI δI γ lamI p₀ θ (max f 0) := rfl

@[simp, grind =] theorem poolingAlphaIFull_of_nonpos {κI δI γ lamI p₀ θ f : ℝ} (hf : f ≤ 0) :
    poolingAlphaIFull κI δI γ lamI p₀ θ f = alphaStar κI δI γ lamI p₀ θ := by
  rw [poolingAlphaIFull_def, max_eq_right hf, poolingAlphaI_zero]

@[simp, grind =] theorem poolingAlphaIFull_of_nonneg {κI δI γ lamI p₀ θ f : ℝ} (hf : 0 ≤ f) :
    poolingAlphaIFull κI δI γ lamI p₀ θ f = poolingAlphaI κI δI γ lamI p₀ θ f := by
  rw [poolingAlphaIFull_def, max_eq_left hf]

@[grind =] theorem poolingAlphaIFull_zero (κI δI γ lamI p₀ θ : ℝ) :
    poolingAlphaIFull κI δI γ lamI p₀ θ 0 = alphaStar κI δI γ lamI p₀ θ :=
  poolingAlphaIFull_of_nonpos le_rfl

/-- `poolingAlphaIFull` is nonnegative everywhere. -/
theorem poolingAlphaIFull_nonneg (κI δI γ lamI p₀ θ f : ℝ) :
    0 ≤ poolingAlphaIFull κI δI γ lamI p₀ θ f := by
  rw [poolingAlphaIFull_def]; exact poolingAlphaI_nonneg _ _ _ _ _ _ _

/-- `poolingAlphaIFull` is globally continuous on `ℝ` whenever `0 ≤ κ_I`. -/
theorem poolingAlphaIFull_continuous {κI δI γ lamI p₀ θ : ℝ} (hκI : 0 ≤ κI) (hδI : 0 < δI)
    (hγ : 0 < γ) (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    Continuous (poolingAlphaIFull κI δI γ lamI p₀ θ) := by
  rw [show poolingAlphaIFull κI δI γ lamI p₀ θ = poolingAlphaI κI δI γ lamI p₀ θ ∘ (max · 0)
      from funext (poolingAlphaIFull_def κI δI γ lamI p₀ θ), ← continuousOn_univ]
  exact (poolingAlphaI_continuousOn hκI hδI hγ hlamI hp₀ hθ).comp
    (continuous_id.max continuous_const).continuousOn fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ _)

/-- Infant move-up rate extended to both branches: `infantGrad` on `f ≤ 0`, `poolingMoveUp` on
`0 ≤ f`. -/
def poolingMoveUpFull (κI δI γ lamI p₀ θ σ f : ℝ) : ℝ :=
  σ * lamI * poolingAlphaIFull κI δI γ lamI p₀ θ f

theorem poolingMoveUpFull_def (κI δI γ lamI p₀ θ σ f : ℝ) :
    poolingMoveUpFull κI δI γ lamI p₀ θ σ f =
      σ * lamI * poolingAlphaIFull κI δI γ lamI p₀ θ f := rfl

@[simp, grind =] theorem poolingMoveUpFull_of_nonpos {κI δI γ lamI p₀ θ σ f : ℝ} (hf : f ≤ 0) :
    poolingMoveUpFull κI δI γ lamI p₀ θ σ f = infantGrad κI δI γ lamI p₀ θ σ := by
  rw [poolingMoveUpFull_def, poolingAlphaIFull_of_nonpos hf, infantGrad_def]

@[simp, grind =] theorem poolingMoveUpFull_of_nonneg {κI δI γ lamI p₀ θ σ f : ℝ} (hf : 0 ≤ f) :
    poolingMoveUpFull κI δI γ lamI p₀ θ σ f = poolingMoveUp κI δI γ lamI p₀ θ σ f := by
  rw [poolingMoveUpFull_def, poolingAlphaIFull_of_nonneg hf, poolingMoveUp_def]

@[grind =] theorem poolingMoveUpFull_zero (κI δI γ lamI p₀ θ σ : ℝ) :
    poolingMoveUpFull κI δI γ lamI p₀ θ σ 0 = infantGrad κI δI γ lamI p₀ θ σ :=
  poolingMoveUpFull_of_nonpos le_rfl

/-- `poolingMoveUpFull` is nonnegative when `0 ≤ σ` and `0 ≤ λ_I`. -/
theorem poolingMoveUpFull_nonneg {κI δI γ lamI p₀ θ σ f : ℝ} (hσ : 0 ≤ σ) (hlamI : 0 ≤ lamI) :
    0 ≤ poolingMoveUpFull κI δI γ lamI p₀ θ σ f := by
  rw [poolingMoveUpFull_def]
  exact mul_nonneg (mul_nonneg hσ hlamI) (poolingAlphaIFull_nonneg _ _ _ _ _ _ _)

/-- `poolingMoveUpFull` is globally continuous on `ℝ` whenever `0 ≤ κ_I`. -/
theorem poolingMoveUpFull_continuous {κI δI γ lamI p₀ θ σ : ℝ} (hκI : 0 ≤ κI) (hδI : 0 < δI)
    (hγ : 0 < γ) (hlamI : 0 < lamI) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    Continuous (poolingMoveUpFull κI δI γ lamI p₀ θ σ) := by
  rw [show poolingMoveUpFull κI δI γ lamI p₀ θ σ =
      fun f ↦ σ * lamI * poolingAlphaIFull κI δI γ lamI p₀ θ f from
    funext (poolingMoveUpFull_def κI δI γ lamI p₀ θ σ)]
  exact continuous_const.mul (poolingAlphaIFull_continuous hκI hδI hγ hlamI hp₀ hθ)

/-- External toddler acceptance extended to both branches: `toddlerAlpha (κ_T - f) ... g(0)` on
`f ≤ 0`, `poolingAlphaT ... f` on `0 ≤ f`. -/
def poolingAlphaTFull (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) : ℝ :=
  toddlerAlpha (κT + max (-f) 0) δT γ lamT p₀ θ (poolingMoveUpFull κI δI γ lamI p₀ θ σ f)

theorem poolingAlphaTFull_def (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f =
      toddlerAlpha (κT + max (-f) 0) δT γ lamT p₀ θ
        (poolingMoveUpFull κI δI γ lamI p₀ θ σ f) := rfl

@[simp, grind =] theorem poolingAlphaTFull_of_nonpos {κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ}
    (hf : f ≤ 0) : poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f =
      toddlerAlpha (κT - f) δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ) := by
  rw [poolingAlphaTFull_def, max_eq_left (neg_nonneg.mpr hf), poolingMoveUpFull_of_nonpos hf,
    sub_eq_add_neg]

@[simp, grind =] theorem poolingAlphaTFull_of_nonneg {κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ}
    (hf : 0 ≤ f) : poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f =
      poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f := by
  rw [poolingAlphaTFull_def, max_eq_right (neg_nonpos.mpr hf), add_zero,
    poolingMoveUpFull_of_nonneg hf, poolingAlphaT_def]

@[grind =] theorem poolingAlphaTFull_zero (κI κT δI δT γ lamI lamT p₀ θ σ : ℝ) :
    poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ 0 =
      toddlerAlpha κT δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ) := by
  simpa only [sub_zero] using poolingAlphaTFull_of_nonpos (κI := κI) (κT := κT) (δI := δI)
    (δT := δT) (γ := γ) (lamI := lamI) (lamT := lamT) (p₀ := p₀) (θ := θ) (σ := σ) le_rfl

/-- `poolingAlphaTFull` is nonnegative everywhere. -/
theorem poolingAlphaTFull_nonneg (κI κT δI δT γ lamI lamT p₀ θ σ f : ℝ) :
    0 ≤ poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f := by
  rw [poolingAlphaTFull_def]; exact toddlerAlpha_nonneg _ _ _ _ _ _ _

/-- `poolingAlphaTFull` is continuous on `(-∞, fHat]` when `λ_I < κ_I * γ` and
`g(0) < κ_T * δ_T`. -/
theorem poolingAlphaTFull_continuousOn {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ} (hκT : 0 < κT)
    (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT) :
    ContinuousOn (poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ)
      (Set.Iic (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) := by
  let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0
  have hcomp : ContinuousOn
      (fun f ↦ alphaStar (κT - f - infantGrad κI δI γ lamI p₀ θ σ / δT) δT γ lamT p₀ θ)
      (Set.Iic 0) := by
    refine (alphaStar_continuousOn_capacity_nonneg hδT hγ hlamT hp₀ hθ).comp
      ((continuousOn_const.sub continuousOn_id).sub continuousOn_const) fun f hf ↦ ?_
    rw [Set.mem_Ici, sub_nonneg]; linarith [(div_lt_iff₀ hδT).mpr hg0, Set.mem_Iic.mp hf]
  have hneg : ContinuousOn (poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Iic 0) :=
    hcomp.congr fun f hf ↦ by
      rw [poolingAlphaTFull_of_nonpos (Set.mem_Iic.mp hf), toddlerAlpha_def]
  have hpos : ContinuousOn (poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ) (Set.Icc 0 fHat) :=
    (poolingAlphaT_continuousOn hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hfHat_pos.le
      (poolingMaxFlex_moveUp_lt hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0).le).congr
      fun _ hf ↦ poolingAlphaTFull_of_nonneg hf.1
  rw [show Set.Iic fHat = Set.Iic 0 ∪ Set.Icc 0 fHat from
    (Set.Iic_union_Icc_eq_Iic hfHat_pos.le).symm]
  exact hneg.union_of_isClosed hpos isClosed_Iic isClosed_Icc

/-- Mixed-age center total cost rate `TC(f)` across both positive (`f ≥ 0`) and reverse (`f ≤ 0`)
flexibility directions. -/
def poolingTotalCost (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) (C : ℝ → ℝ) (f : ℝ) : ℝ :=
  poolingTotalCostFromAlphas κI κT δI δT lamI lamT σ s r C f
    (poolingAlphaIFull κI δI γ lamI p₀ θ f) (poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f)

theorem poolingTotalCost_def (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) (C : ℝ → ℝ) (f : ℝ) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C f =
      poolingTotalCostFromAlphas κI κT δI δT lamI lamT σ s r C f
        (poolingAlphaIFull κI δI γ lamI p₀ θ f)
        (poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f) := rfl

/-- Value-form decomposition of `poolingTotalCost` on the forward branch `0 ≤ f`. -/
theorem poolingTotalCost_eq_valueForm_of_nonneg {κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ}
    {C : ℝ → ℝ} {f : ℝ} (hf : 0 ≤ f) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C f =
      s * (lamI + lamT) + r * (κI + κT) -
        (infantEnrollValue δI δT σ s r - σ * toddlerEnrollValue δT s r) *
          (lamI * poolingAlphaI κI δI γ lamI p₀ θ f) -
        toddlerEnrollValue δT s r * (poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) + C f := by
  rw [poolingTotalCost_def, poolingAlphaIFull_of_nonneg hf, poolingAlphaTFull_of_nonneg hf,
    poolingTotalCostFromAlphas_eq_valueForm, poolingMoveUp_def]

/-- Linear enrollment decomposition of `poolingTotalCost` on `0 ≤ f`. -/
theorem poolingTotalCost_eq_enrollForm_of_nonneg {κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ}
    {C : ℝ → ℝ} {f : ℝ} (hf : 0 ≤ f) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C f =
      s * (lamI + lamT) + r * (κI + κT) -
        lamI * infantEnrollValue δI δT σ s r * poolingAlphaI κI δI γ lamI p₀ θ f -
        lamT * toddlerEnrollValue δT s r * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f +
        C f := by
  rw [poolingTotalCost_eq_valueForm_of_nonneg hf, poolingMoveUp_def]; ring

/-- Value-form decomposition of `poolingTotalCost` on the reverse branch `f ≤ 0`. -/
theorem poolingTotalCost_eq_of_nonpos {κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ}
    {C : ℝ → ℝ} {f : ℝ} (hf : f ≤ 0) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C f =
      s * (lamI + lamT) + r * (κI + κT) -
        (infantEnrollValue δI δT σ s r - σ * toddlerEnrollValue δT s r) *
          (lamI * alphaStar κI δI γ lamI p₀ θ) -
        toddlerEnrollValue δT s r * (infantGrad κI δI γ lamI p₀ θ σ +
          lamT * toddlerAlpha (κT - f) δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ)) +
        C f := by
  rw [poolingTotalCost_def, poolingAlphaIFull_of_nonpos hf, poolingAlphaTFull_of_nonpos hf,
    poolingTotalCostFromAlphas_eq_valueForm, infantGrad_def]

/-- Dedicated-classroom baseline evaluation of `poolingTotalCost` at `f = 0` when `C 0 = 0`. -/
theorem poolingTotalCost_zero_of_cost_zero {κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ}
    {C : ℝ → ℝ} (hC0 : C 0 = 0) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C 0 =
      s * (lamI * (1 - alphaStar κI δI γ lamI p₀ θ) +
          lamT * (1 - toddlerAlpha κT δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ))) +
        r * (κI + κT - lamI * alphaStar κI δI γ lamI p₀ θ / δI -
          (infantGrad κI δI γ lamI p₀ θ σ +
            lamT * toddlerAlpha κT δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ)) / δT) := by
  rw [poolingTotalCost_def, poolingTotalCostFromAlphas_def, poolingAlphaIFull_zero,
    poolingAlphaTFull_zero, infantGrad_def, hC0, add_zero]

/-- Marginal enrollment benefit `λ_I * α_I*'(0) * V_I + λ_T * α_T*'(0) * V_T` of the first
flexible toddler slot (`\eqref{eq:pooling_threshold}`). -/
def poolingThresholdLHS (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) : ℝ :=
  lamI * (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹ *
      infantEnrollValue δI δT σ s r +
    lamT * (-(δT * eqCapacityDeriv δT γ lamT p₀ θ
        (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ 0))⁻¹ *
      (σ * lamI * (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹)) *
      toddlerEnrollValue δT s r

theorem poolingThresholdLHS_def (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) :
    poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r =
      lamI * (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹ *
          infantEnrollValue δI δT σ s r +
        lamT * (-(δT * eqCapacityDeriv δT γ lamT p₀ θ
            (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ 0))⁻¹ *
          (σ * lamI * (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹)) *
          toddlerEnrollValue δT s r := rfl

/-! ### Calculus and Optimization Helpers -/

/-- Finite toddler wait at `fHat` implies baseline move-up rate `g(0) < g_c`. -/
theorem infantGrad_lt_criticalGrad {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ} (hκT : 0 < κT)
    (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
    (hwait_hat : toddlerExpectedWait κT δT γ lamT
      (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
      (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤) :
    infantGrad κI δI γ lamI p₀ θ σ < toddlerCriticalGrad κT δT γ lamT := by
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt hg0
  have hfin := (toddlerWait_finite_on_Icc_of_hat hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ hlamI_lt
    hg0 hwait_hat 0 ⟨le_rfl, hfHat_pos.le⟩).1
  rwa [poolingMoveUp_zero] at hfin

/-- On the reverse branch `f ≤ 0`, `g < g_c` implies `λ_T / γ < κ_T - f - g / δ_T`. -/
theorem lamT_div_lt_effectiveCap_of_nonpos {κT δT γ lamT g f : ℝ} (hδT : 0 < δT)
    (hg : g < toddlerCriticalGrad κT δT γ lamT) (hf : f ≤ 0) : lamT / γ < κT - f - g / δT := by
  rw [toddlerCriticalGrad_def] at hg
  linarith [(div_lt_iff₀ hδT).mpr (by simpa [mul_comm] using hg)]

/-- Marginal toddler enrollment value `V_T = s + r / δ_T` is strictly positive. -/
theorem toddlerEnrollValue_pos {δT s r : ℝ} (hδT : 0 < δT) (hs : 0 < s) (hr : 0 < r) :
    0 < toddlerEnrollValue δT s r := by
  rw [toddlerEnrollValue_def]; exact add_pos hs (div_pos hr hδT)

/-- Net infant-over-toddler enrollment value `V_I - σ * V_T` is nonnegative when `σ ≤ 1`. -/
theorem enrollValue_diff_nonneg {δI δT σ s r : ℝ} (hδI : 0 < δI) (hσ₁ : σ ≤ 1)
    (hs : 0 < s) (hr : 0 < r) :
    0 ≤ infantEnrollValue δI δT σ s r - σ * toddlerEnrollValue δT s r := by
  rw [infantEnrollValue_def, toddlerEnrollValue_def,
    show s + r / δI + σ * r / δT - σ * (s + r / δT) = s * (1 - σ) + r / δI by ring]
  exact add_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hσ₁)) (div_pos hr hδI).le

/-- Difference of `poolingTotalCost` across two flexibility cost curves `C₁, C₂` equals
`C₂ f - C₁ f`. -/
theorem poolingTotalCost_diff_C {κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ}
    (C₁ C₂ : ℝ → ℝ) (f : ℝ) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ f -
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ f = C₂ f - C₁ f := by
  rw [poolingTotalCost_def, poolingTotalCost_def, poolingTotalCostFromAlphas_def,
    poolingTotalCostFromAlphas_def]; ring

/-- Partial crowd-out bound `0 < 1 + λ_T * ∂α_T*/∂g` for `g < g_c`. -/
theorem one_add_lamT_toddlerAlphaDeriv_pos {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hg : g < toddlerCriticalGrad κT δT γ lamT) :
    0 < 1 + lamT *
      -(δT * eqCapacityDeriv δT γ lamT p₀ θ (toddlerAlpha κT δT γ lamT p₀ θ g))⁻¹ := by
  have hg_lt : g < κT * δT := by
    refine hg.trans ?_; rw [toddlerCriticalGrad_def]; nlinarith [div_pos hlamT hγ]
  have hκ' : 0 ≤ κT - g / δT := sub_nonneg.mpr ((div_le_iff₀ hδT).mpr hg_lt.le)
  set α := toddlerAlpha κT δT γ lamT p₀ θ g
  have hα_lt : α < p₀ := by
    dsimp only [α]; rw [toddlerAlpha_def]; exact alphaStar_lt_p₀ hκ' hδT hγ hlamT hp₀ hθ
  have hα0 : 0 ≤ α := toddlerAlpha_nonneg _ _ _ _ _ _ _
  have hsub_pos : 0 < p₀ - α := sub_pos.mpr hα_lt
  have hfirst_pos : 0 < δT * ((θ * p₀ / (p₀ - α) ^ 2) * (γ⁻¹ + α / δT)) := by positivity
  have hsecond_ge : lamT ≤ lamT + θ * α / (p₀ - α) := by
    linarith [show 0 ≤ θ * α / (p₀ - α) by positivity]
  have hden_eq : δT * eqCapacityDeriv δT γ lamT p₀ θ α =
      δT * ((θ * p₀ / (p₀ - α) ^ 2) * (γ⁻¹ + α / δT)) + (lamT + θ * α / (p₀ - α)) := by
    rw [eqCapacityDeriv_def, mul_add]; field_simp [hδT.ne']
  have hden_gt : lamT < δT * eqCapacityDeriv δT γ lamT p₀ θ α := by linarith
  have hinv_lt : lamT * (δT * eqCapacityDeriv δT γ lamT p₀ θ α)⁻¹ < 1 :=
    (mul_inv_lt_iff₀ (hlamT.trans hden_gt)).mpr (by linarith)
  linarith

/-- Forward-branch difference of `poolingTotalCost` across offer costs `s₁, s₂`. -/
theorem poolingTotalCost_cost_diff_s {κI κT δI δT γ lamI lamT p₀ θ σ s₁ s₂ r f : ℝ}
    {C : ℝ → ℝ} (hf : 0 ≤ f) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₂ r C f -
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C f =
      (s₂ - s₁) * (lamI * (1 - poolingAlphaI κI δI γ lamI p₀ θ f) +
        lamT * (1 - poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f)) := by
  rw [poolingTotalCost_def, poolingTotalCost_def, poolingTotalCostFromAlphas_def,
    poolingTotalCostFromAlphas_def, poolingAlphaIFull_of_nonneg hf,
    poolingAlphaTFull_of_nonneg hf]
  ring

/-- Forward-branch difference of `poolingTotalCost` across idle-slot costs `r₁, r₂`. -/
theorem poolingTotalCost_cost_diff_r {κI κT δI δT γ lamI lamT p₀ θ σ s r₁ r₂ f : ℝ}
    {C : ℝ → ℝ} (hf : 0 ≤ f) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₂ C f -
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C f =
      (r₂ - r₁) * (κI + κT - lamI * poolingAlphaI κI δI γ lamI p₀ θ f / δI -
        (poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT) := by
  rw [poolingTotalCost_def, poolingTotalCost_def, poolingTotalCostFromAlphas_def,
    poolingTotalCostFromAlphas_def, poolingAlphaIFull_of_nonneg hf,
    poolingAlphaTFull_of_nonneg hf, poolingMoveUp_def]
  ring

/-- Dominance over `-fCheck` under `C₁` inherited from a positive global minimizer under `C₂`
when `C₂ - C₁` is nondecreasing on `[-fCheck, fHat]`. -/
theorem poolingTotalCost_sub_neg_le_of_costDiff
    {κI κT δI δT γ lamI lamT p₀ θ σ s r f₁ fStar₂ : ℝ} {C₁ C₂ : ℝ → ℝ}
    (hκI : 0 < κI) (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ₀ : 0 ≤ σ) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
    (hf₁ : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ f₁ ≤
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ fStar₂)
    (hf₂_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₂)
    (hf₂_mem : fStar₂ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) (hf₂_pos : 0 < fStar₂)
    (hdiff : MonotoneOn (fun f ↦ C₂ f - C₁ f) (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ f₁ ≤
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁
        (-poolingMaxReverse κI δI γ lamI p₀ θ) := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hflex := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have h2 : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ fStar₂ ≤
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂
        (-poolingMaxReverse κI δI γ lamI p₀ θ) :=
    hf₂_min ⟨le_rfl, (neg_lt_zero.mpr hrev).le.trans hflex.le⟩
  have h3 :
      C₂ (-poolingMaxReverse κI δI γ lamI p₀ θ) - C₁ (-poolingMaxReverse κI δI γ lamI p₀ θ) ≤
        C₂ fStar₂ - C₁ fStar₂ :=
    hdiff ⟨le_rfl, (neg_lt_zero.mpr hrev).le.trans hflex.le⟩ hf₂_mem
      ((neg_lt_zero.mpr hrev).le.trans hf₂_pos.le)
  have h4a := poolingTotalCost_diff_C (κI := κI) (κT := κT) (δI := δI) (δT := δT) (γ := γ)
    (lamI := lamI) (lamT := lamT) (p₀ := p₀) (θ := θ) (σ := σ) (s := s) (r := r) C₁ C₂
    (-poolingMaxReverse κI δI γ lamI p₀ θ)
  have h4b := poolingTotalCost_diff_C (κI := κI) (κT := κT) (δI := δI) (δT := δT) (γ := γ)
    (lamI := lamI) (lamT := lamT) (p₀ := p₀) (θ := θ) (σ := σ) (s := s) (r := r) C₁ C₂ fStar₂
  linarith

/-! ### Branch Monotonicity, Strict Convexity, and Continuity -/

section BranchProperties

variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}
variable (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI)
  (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ₀ : 0 ≤ σ)
  (hlamI_lt : lamI < κI * γ) (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)

include hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0

private lemma poolingTotalCost_continuousOn_of_subset {s r : ℝ} {C : ℝ → ℝ} {S : Set ℝ}
    (hS : S ⊆ Set.Iic (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hC_cont : ContinuousOn C S) :
    ContinuousOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C) S := by
  have hκI_pos := (div_pos hlamI hγ).trans ((div_lt_iff₀ hγ).mpr hlamI_lt)
  have hαI := (poolingAlphaIFull_continuous hκI_pos.le hδI hγ hlamI hp₀ hθ).continuousOn (s := S)
  have hαT := (poolingAlphaTFull_continuousOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
    hlamI_lt hg0).mono hS
  rw [show poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C =
      fun f ↦ s * (lamI * (1 - poolingAlphaIFull κI δI γ lamI p₀ θ f) +
        lamT * (1 - poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f)) +
        r * (κI + κT - lamI * poolingAlphaIFull κI δI γ lamI p₀ θ f / δI -
          (σ * lamI * poolingAlphaIFull κI δI γ lamI p₀ θ f +
            lamT * poolingAlphaTFull κI κT δI δT γ lamI lamT p₀ θ σ f) / δT) + C f from
    funext fun f ↦ by rw [poolingTotalCost_def, poolingTotalCostFromAlphas_def]]
  exact ((continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.sub hαI)).add
    (continuousOn_const.mul (continuousOn_const.sub hαT)))).add
    (continuousOn_const.mul
      ((continuousOn_const.sub ((continuousOn_const.mul hαI).div_const δI)).sub
        (((continuousOn_const.mul hαI).add
          (continuousOn_const.mul hαT)).div_const δT)))).add hC_cont

/-- `poolingTotalCost` is continuous on `[0, fHat]`. -/
theorem poolingTotalCost_continuousOn_right {s r : ℝ} {C : ℝ → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) :
    ContinuousOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :=
  poolingTotalCost_continuousOn_of_subset hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    Set.Icc_subset_Iic_self hC_cont

/-- `poolingTotalCost` is continuous on the entire feasible interval `[-fCheck, fHat]`. -/
theorem poolingTotalCost_continuousOn {s r : ℝ} {C : ℝ → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) :
    ContinuousOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :=
  poolingTotalCost_continuousOn_of_subset hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    Set.Icc_subset_Iic_self hC_cont

/-- Existence of a global minimizer `f*` of `poolingTotalCost` on `[-fCheck, fHat]`. -/
theorem exists_poolingGlobalMin {s r : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI)
    (hC_cont : ContinuousOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) :
    ∃ fStar ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ),
      IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
        (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
          (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hflex := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  exact isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith))
    (poolingTotalCost_continuousOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hC_cont)

variable (hwait_hat : toddlerExpectedWait κT δT γ lamT
  (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
  (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
    (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤)

include hwait_hat

/-- On `[-fCheck, 0]`, `poolingTotalCost` is strictly increasing. -/
theorem poolingTotalCost_strictMonoOn_neg {s r : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0)) :
    StrictMonoOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0) := by
  have hg_crit := infantGrad_lt_criticalGrad hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    hwait_hat
  have hVT := toddlerEnrollValue_pos hδT hs hr
  have hmono_α := alphaStar_strictMonoOn_capacity (δ := δT) (γ := γ) (lam := lamT) (p₀ := p₀)
    (θ := θ) hδT hγ hlamT hp₀ hθ
  intro f₁ hf₁ f₂ hf₂ hlt
  rw [poolingTotalCost_eq_of_nonpos hf₁.2, poolingTotalCost_eq_of_nonpos hf₂.2]
  have hα_lt : toddlerAlpha (κT - f₂) δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ) <
      toddlerAlpha (κT - f₁) δT γ lamT p₀ θ (infantGrad κI δI γ lamI p₀ θ σ) := by
    rw [toddlerAlpha_def, toddlerAlpha_def]
    exact hmono_α (lamT_div_lt_effectiveCap_of_nonpos hδT hg_crit hf₂.2).le
      (lamT_div_lt_effectiveCap_of_nonpos hδT hg_crit hf₁.2).le (by linarith)
  have hC_le : C f₁ ≤ C f₂ := hC_mono hf₁ hf₂ hlt.le
  nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hα_lt hlamT) hVT]

/-- Under the standing hypotheses, `TC (-fCheck) < TC 0`. -/
theorem poolingTotalCost_neg_lt_zero {s r : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI) (hs : 0 < s)
    (hr : 0 < r) (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0)) :
    poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C (-poolingMaxReverse κI δI γ lamI p₀ θ) <
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C 0 := by
  have hpos := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  exact poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    hwait_hat hs hr hC_mono ⟨le_rfl, (neg_lt_zero.mpr hpos).le⟩
    ⟨(neg_lt_zero.mpr hpos).le, le_rfl⟩ (neg_lt_zero.mpr hpos)

/-- `-fCheck` minimizes `poolingTotalCost` on `[-fCheck, 0]`. -/
theorem poolingTotalCost_isMinOn_neg {s r : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI) (hs : 0 < s)
    (hr : 0 < r) (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0)) :
    IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0)
      (-poolingMaxReverse κI δI γ lamI p₀ θ) := fun _ hf ↦
  (poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    hwait_hat hs hr hC_mono).monotoneOn
    ⟨le_rfl, (neg_lt_zero.mpr (poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ)).le⟩ hf hf.1

/-- `-fCheck` is the unique minimizer of `poolingTotalCost` on `[-fCheck, 0]`. -/
theorem poolingTotalCost_neg_unique {s r f : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI) (hs : 0 < s)
    (hr : 0 < r) (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0))
    (hf_mem : f ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0)
    (hf_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0) f) :
    f = -poolingMaxReverse κI δI γ lamI p₀ θ := by
  have hpos := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hstrict := poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
    hlamI_lt hg0 hwait_hat hs hr hC_mono
  by_contra hne
  have h1 := hstrict ⟨le_rfl, (neg_lt_zero.mpr hpos).le⟩ hf_mem
    (lt_of_le_of_ne hf_mem.1 (Ne.symm hne))
  have h2 : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C f ≤
      poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
        (-poolingMaxReverse κI δI γ lamI p₀ θ) := hf_min ⟨le_rfl, (neg_lt_zero.mpr hpos).le⟩
  linarith

/-- Right derivative of `poolingTotalCost` at `f = 0` equals `c0 - poolingThresholdLHS`. -/
theorem hasDerivWithinAt_poolingTotalCost_zero {s r c0 : ℝ} {C : ℝ → ℝ}
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0) :
    HasDerivWithinAt (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (c0 - poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r) (Set.Ici 0) 0 := by
  have hg_crit := infantGrad_lt_criticalGrad hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
    hwait_hat
  have hdI := hasDerivWithinAt_poolingAlphaI_zero (κI := κI) hδI hγ hlamI hp₀ hθ hlamI_lt
  have hdT := hasDerivWithinAt_poolingAlphaT_zero hδI hδT hγ hlamI hlamT hp₀ hθ hlamI_lt hg_crit
  let aI' := (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ 0))⁻¹
  let aT' := -(δT * eqCapacityDeriv δT γ lamT p₀ θ
    (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ 0))⁻¹ * (σ * lamI * aI')
  have hsum : HasDerivWithinAt (fun f ↦ s * (lamI + lamT) + r * (κI + κT) -
        lamI * infantEnrollValue δI δT σ s r * poolingAlphaI κI δI γ lamI p₀ θ f -
        lamT * toddlerEnrollValue δT s r * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f + C f)
      (0 - lamI * infantEnrollValue δI δT σ s r * aI' -
        lamT * toddlerEnrollValue δT s r * aT' + c0) (Set.Ici 0) 0 :=
    ((((hasDerivWithinAt_const 0 (Set.Ici 0) (s * (lamI + lamT) + r * (κI + κT))).sub
      (hdI.const_mul _)).sub (hdT.const_mul _)).add hC_deriv)
  refine (hsum.congr (fun f hf ↦ poolingTotalCost_eq_enrollForm_of_nonneg hf)
    (poolingTotalCost_eq_enrollForm_of_nonneg le_rfl)).congr_deriv ?_
  rw [poolingThresholdLHS_def]; dsimp only [aI', aT']; ring

/-- Total toddler enrollment `g(f) + λ_T * α_T*(f)` is nondecreasing on `[0, fHat]` and strictly
increasing when `0 < σ`. -/
theorem poolingTotalEnrollT_mono_and_strictMono :
    MonotoneOn (fun f ↦ poolingMoveUp κI δI γ lamI p₀ θ σ f +
        lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) ∧
      (0 < σ → StrictMonoOn (fun f ↦ poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f)
        (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) := by
  have hpa := lemma_pooling_alpha hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat
  have heq : ∀ f, poolingMoveUp κI δI γ lamI p₀ θ σ f +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f =
      δT * (κT * poolingUtilT κI κT δI δT γ lamI lamT p₀ θ σ f) := fun f ↦ by
    rw [mul_poolingUtilT_eq hκT.ne']; field_simp [hδT.ne']
  have hstrict : 0 < σ → StrictMonoOn (fun f ↦ poolingMoveUp κI δI γ lamI p₀ θ σ f +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :=
    fun hσ_pos f₁ hf₁ f₂ hf₂ hlt ↦ by
      dsimp only; rw [heq f₁, heq f₂]
      exact mul_lt_mul_of_pos_left ((hpa.2.1 hσ_pos).2 hf₁ hf₂ hlt) hδT
  refine ⟨?_, hstrict⟩
  rcases hσ₀.eq_or_lt with rfl | hσ_pos
  · intro f₁ hf₁ f₂ hf₂ _
    dsimp only; rw [heq f₁, heq f₂, (hpa.2.2 rfl).2 f₁ hf₁, (hpa.2.2 rfl).2 f₂ hf₂]
  · exact (hstrict hσ_pos).monotoneOn

/-- Center-wide expected idle slots strictly decrease in `f` on `[0, fHat]`. -/
theorem infantIdleCoeff_strictAntiOn :
    StrictAntiOn (fun f ↦ κI + κT - lamI * poolingAlphaI κI δI γ lamI p₀ θ f / δI -
        (poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) / δT)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) := by
  have hαI := (poolingAlphaI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt).mono
    (Set.Icc_subset_Ici_self :
      Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ⊆ Set.Ici 0)
  obtain ⟨hE_mono, _⟩ := poolingTotalEnrollT_mono_and_strictMono hκT hδI hδT hγ hlamI hlamT hp₀
    hθ hσ₀ hlamI_lt hg0 hwait_hat
  intro f₁ hf₁ f₂ hf₂ hlt; dsimp only
  have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hαI hf₁ hf₂ hlt) hlamI) hδI
  have h2 := div_le_div_of_nonneg_right (hE_mono hf₁ hf₂ hlt.le) hδT.le
  linarith

variable (hσ₁ : σ ≤ 1)

include hσ₁

/-- Center-wide wasted-offer rate strictly decreases in `f` on `[0, fHat]` when `σ ≤ 1`. -/
theorem infantWastedCoeff_strictAntiOn :
    StrictAntiOn (fun f ↦ lamI * (1 - poolingAlphaI κI δI γ lamI p₀ θ f) +
        lamT * (1 - poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f))
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) := by
  have hαI := (poolingAlphaI_strictMonoOn hδI hγ hlamI hp₀ hθ hlamI_lt).mono
    (Set.Icc_subset_Ici_self :
      Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ⊆ Set.Ici 0)
  obtain ⟨hE_mono, hE_strict⟩ := poolingTotalEnrollT_mono_and_strictMono hκT hδI hδT hγ hlamI
    hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat
  have hid : ∀ f, lamI * (1 - poolingAlphaI κI δI γ lamI p₀ θ f) +
      lamT * (1 - poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) =
      lamI + lamT - (1 - σ) * lamI * poolingAlphaI κI δI γ lamI p₀ θ f -
        (poolingMoveUp κI δI γ lamI p₀ θ σ f +
          lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f) := fun f ↦ by
    rw [poolingMoveUp_def]; ring
  intro f₁ hf₁ f₂ hf₂ hlt; dsimp only; rw [hid f₁, hid f₂]
  have hI_lt := hαI hf₁ hf₂ hlt
  rcases hσ₀.eq_or_lt with rfl | hσ_pos
  · have hE_le := hE_mono hf₁ hf₂ hlt.le; nlinarith [sub_zero (1 : ℝ)]
  · have hE_lt := hE_strict hσ_pos hf₁ hf₂ hlt
    nlinarith [mul_le_mul_of_nonneg_left hI_lt.le (mul_nonneg (sub_nonneg.mpr hσ₁) hlamI.le)]

/-- On `[0, fHat]`, `poolingTotalCost` is strictly convex. -/
theorem poolingTotalCost_strictConvexOn {s r : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C) :
    StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
      (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C) := by
  let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
  let S := Set.Icc 0 fHat
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hfHat_lt := (toddlerWait_finite_on_Icc_of_hat hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
    hlamI_lt hg0 hwait_hat fHat ⟨hfHat_pos.le, le_rfl⟩).1
  let c₀ : ℝ := s * (lamI + lamT) + r * (κI + κT)
  let cI : ℝ := (infantEnrollValue δI δT σ s r - σ * toddlerEnrollValue δT s r) * lamI
  let cT : ℝ := toddlerEnrollValue δT s r
  have h1 : ConvexOn ℝ S (fun _ ↦ c₀) := convexOn_const c₀ (convex_Icc 0 fHat)
  have h2 : ConcaveOn ℝ S (fun f ↦ cI * poolingAlphaI κI δI γ lamI p₀ θ f) :=
    ((poolingAlphaI_strictConcaveOn hδI hγ hlamI hp₀ hθ hlamI_lt).concaveOn.subset
      Set.Icc_subset_Ici_self (convex_Icc 0 fHat)).smul
      (mul_nonneg (enrollValue_diff_nonneg hδI hσ₁ hs hr) hlamI.le)
  have h3 : ConcaveOn ℝ S (fun f ↦ cT * (poolingMoveUp κI δI γ lamI p₀ θ σ f +
      lamT * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ f)) :=
    (poolingTotalEnrollT_concaveOn hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hfHat_pos.le
      hfHat_lt.le).smul (toddlerEnrollValue_pos hδT hs hr).le
  refine (((h1.sub h2).sub h3).add_strictConvexOn hC_sc).congr fun f hf ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, c₀, cI, cT]
  rw [poolingTotalCost_eq_valueForm_of_nonneg hf.1]; ring

/-- Existence and uniqueness of the right-branch minimizer `f_+` on `[0, fHat]`. -/
theorem existsUnique_poolingRightMin {s r : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C) :
    ∃! f, f ∈ Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ∧
      IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
        (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) f := by
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hcont := poolingTotalCost_continuousOn_right (s := s) (r := r) hκT hδI hδT hγ hlamI hlamT
    hp₀ hθ hσ₀ hlamI_lt hg0 hC_cont
  have hsc := poolingTotalCost_strictConvexOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt
    hg0 hwait_hat hσ₁ hs hr hC_sc
  obtain ⟨f, hf_mem, hf_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hfHat_pos.le) hcont
  exact ⟨f, ⟨hf_mem, hf_min⟩,
    fun y ⟨hy_mem, hy_min⟩ ↦ hsc.eq_of_isMinOn hy_min hf_min hy_mem hf_mem⟩

end BranchProperties

end Papers.arxiv_2610_12732
