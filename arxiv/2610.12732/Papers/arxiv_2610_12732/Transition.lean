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

public import Papers.arxiv_2610_12732.ParadoxStatics

/-!
# Childcare Waitlist Move-Up Transition

Formalizes the infant-to-toddler move-up transition and toddler
acceptance regularity from Section 5 and Appendix A.5 of Zhong, Li, and Veeraraghavan
(`arXiv:2610.12732v1`), both over scalar parameters and specialized to `MixedAgeCenter`.

## Main declarations

* **Move-up transition**: `infantGrad`, `toddlerAlpha`, `toddlerCrit_lt_iff`,
  `toddlerCrit_le_iff`, `toddlerCrit_lt_cap`, `sub_div_pos_of_lt_crit`,
  `toddlerClearanceRate_iff_slotBalance`, `toddlerUtilAt`, `toddlerUtilAt_eq_twoStream_occupancy`,
  `moveUpShareAt`, `toddlerTotalEnroll_pos_of_pos_or_lt`, `toddlerAlpha_eq_ennreal`,
  `toddlerAlpha_unique_of_ennreal`, `existsUnique_toddlerWait_fixedPoint`,
  `toddlerAlpha_antitoneOn`, `toddlerAlpha_strictAntiOn_stable`,
  `toddlerTotalEnroll_strictMonoOn_Iic`, `toddlerUtilAt_strictMonoOn`, `lemma_transition`, and
  `lemma_transition_center`.
* **Toddler acceptance regularity**: `toddlerAlpha_continuousOn_Iic`,
  `toddlerAlpha_continuousOn`, `toddlerAlpha_strictConcaveOn_stable`,
  `toddlerTotalEnroll_strictConcaveOn_stable`, `hasDerivAt_toddlerAlpha_of_lt`, and
  `toddlerAlpha_deriv_neg_of_lt`.

## Source correspondence

* `sec5-pooling.tex` and `A5-pooling.tex`:
  `\eqref{eq:grad_flow}` and `\label{lemma:transition}` (`\eqref{eq:wait_T}`, `\eqref{eq:U_T}`,
  `\eqref{eq:mu-T}`).

## Formalization Notes

* `\label{lemma:transition}` (ii) (`sec5-pooling.tex`): states that external toddler acceptance
  strictly decreases as move-up rate `g` increases over `[0, κ_T * δ_T]`. When
  `g ≥ toddlerCriticalGrad κ_T δ_T γ λ_T`, however, `toddlerExpectedWait = ⊤` and
  `toddlerAlpha = 0` identically on `[max 0 g_c, κ_T * δ_T]`. Here `toddlerAlpha` is proved
  antitone on `[0, κ_T * δ_T]`, strictly antitone on `[0, max 0 g_c]`, and zero on
  `[max 0 g_c, κ_T * δ_T]`, while `toddlerUtilAt` strictly increases on all of `[0, κ_T * δ_T]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

/-! ### Move-Up Transition Definitions and Basic Bounds -/

/-- Steady-state infant move-up flow rate `g = σ * λ_I * α_I*`. -/
def infantGrad (κI δI γ lamI p₀ θ σ : ℝ) : ℝ := σ * lamI * alphaStar κI δI γ lamI p₀ θ

theorem infantGrad_def (κI δI γ lamI p₀ θ σ : ℝ) :
    infantGrad κI δI γ lamI p₀ θ σ = σ * lamI * alphaStar κI δI γ lamI p₀ θ := rfl

/-- The infant move-up flow rate `infantGrad` is nonnegative when `0 ≤ σ` and `0 ≤ λ_I`. -/
theorem infantGrad_nonneg {κI δI γ lamI p₀ θ σ : ℝ} (hσ : 0 ≤ σ) (hlamI : 0 ≤ lamI) :
    0 ≤ infantGrad κI δI γ lamI p₀ θ σ := by
  rw [infantGrad_def]; exact mul_nonneg (mul_nonneg hσ hlamI) (alphaStar_nonneg _ _ _ _ _ _)

/-- Equilibrium external acceptance probability `α_T*(g)` of a toddler classroom facing
infant move-up flow rate `g`, evaluated at effective capacity `κ_T - g / δ_T`. -/
def toddlerAlpha (κT δT γ lamT p₀ θ g : ℝ) : ℝ := alphaStar (κT - g / δT) δT γ lamT p₀ θ

theorem toddlerAlpha_def (κT δT γ lamT p₀ θ g : ℝ) :
    toddlerAlpha κT δT γ lamT p₀ θ g = alphaStar (κT - g / δT) δT γ lamT p₀ θ := rfl

/-- `toddlerAlpha` is nonnegative for all parameter tuples. -/
theorem toddlerAlpha_nonneg (κT δT γ lamT p₀ θ g : ℝ) :
    0 ≤ toddlerAlpha κT δT γ lamT p₀ θ g := by
  rw [toddlerAlpha_def]; exact alphaStar_nonneg _ _ _ _ _ _

/-- Move-up rate `g` is below `toddlerCriticalGrad` iff `λ_T < (κ_T - g / δ_T) * γ`. -/
lemma toddlerCrit_lt_iff {κT δT γ lamT g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ) :
    g < toddlerCriticalGrad κT δT γ lamT ↔ lamT < (κT - g / δT) * γ := by
  rw [toddlerCriticalGrad_def]
  constructor <;> intro h
  · have hdiv : g / δT < κT - lamT / γ := (div_lt_iff₀ hδT).mpr (by simpa [mul_comm] using h)
    exact (div_lt_iff₀ hγ).mp (by linarith)
  · have hdiv : g / δT < κT - lamT / γ := by linarith [(div_lt_iff₀ hγ).mpr h]
    nlinarith [(div_lt_iff₀ hδT).mp hdiv]

/-- Move-up rate `g` is at least `toddlerCriticalGrad` iff `(κ_T - g / δ_T) * γ ≤ λ_T`. -/
lemma toddlerCrit_le_iff {κT δT γ lamT g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ) :
    toddlerCriticalGrad κT δT γ lamT ≤ g ↔ (κT - g / δT) * γ ≤ lamT := by
  simpa only [not_lt] using not_congr (toddlerCrit_lt_iff (κT := κT) (lamT := lamT) hδT hγ)

private lemma sub_div_nonneg_of_le {κT δT g : ℝ} (hδT : 0 < δT) (hg : g ≤ κT * δT) :
    0 ≤ κT - g / δT := sub_nonneg.mpr ((div_le_iff₀ hδT).mpr hg)

/-- Critical move-up rate `toddlerCriticalGrad` is strictly below `κ_T * δ_T`. -/
lemma toddlerCrit_lt_cap {κT δT γ lamT : ℝ}
    (hδT : 0 < δT) (hγ : 0 < γ) (hlamT : 0 < lamT) :
    toddlerCriticalGrad κT δT γ lamT < κT * δT := by
  rw [toddlerCriticalGrad_def]; nlinarith [div_pos hlamT hγ]

/-- Effective toddler capacity `κ_T - g / δ_T` is positive when `g < toddlerCriticalGrad`. -/
lemma sub_div_pos_of_lt_crit {κT δT γ lamT g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hg : g < toddlerCriticalGrad κT δT γ lamT) : 0 < κT - g / δT :=
  sub_pos.mpr ((div_lt_iff₀ hδT).mpr (hg.trans (toddlerCrit_lt_cap hδT hγ hlamT)))

/-- On `g ≤ κ_T * δ_T`, `toddlerAlpha` is strictly less than `p₀`. -/
theorem toddlerAlpha_lt_p₀ {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g ≤ κT * δT) :
    toddlerAlpha κT δT γ lamT p₀ θ g < p₀ := by
  rw [toddlerAlpha_def]; exact alphaStar_lt_p₀ (sub_div_nonneg_of_le hδT hg) hδT hγ hlamT hp₀ hθ

/-- On `g ≤ κ_T * δ_T` with `p₀ ≤ 1`, `toddlerAlpha` lies in `[0, 1]`. -/
theorem toddlerAlpha_mem_Icc {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) (hθ : 0 < θ) (hg : g ≤ κT * δT) :
    toddlerAlpha κT δT γ lamT p₀ θ g ∈ Set.Icc 0 1 := by
  rw [toddlerAlpha_def]
  exact alphaStar_mem_Icc (sub_div_nonneg_of_le hδT hg) hδT hγ hlamT hp₀ hp₁ hθ

/-- In the stable toddler regime `g < g_c`, `toddlerAlpha` is strictly positive. -/
theorem toddlerAlpha_pos_of_lt {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g < toddlerCriticalGrad κT δT γ lamT) :
    0 < toddlerAlpha κT δT γ lamT p₀ θ g := by
  rw [toddlerAlpha_def]
  exact ((lemma_alpha_star (sub_div_pos_of_lt_crit hδT hγ hlamT hg).le hδT hγ hlamT hp₀ hθ).1
    ((toddlerCrit_lt_iff hδT hγ).mp hg)).1

/-- In the overloaded toddler regime `g_c ≤ g ≤ κ_T * δ_T`, `toddlerAlpha` equals `0`. -/
theorem toddlerAlpha_eq_zero_of_ge {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hg_ge : toddlerCriticalGrad κT δT γ lamT ≤ g) (hg_le : g ≤ κT * δT) :
    toddlerAlpha κT δT γ lamT p₀ θ g = 0 := by
  rw [toddlerAlpha_def]
  exact ((lemma_alpha_star (sub_div_nonneg_of_le hδT hg_le) hδT hγ hlamT hp₀ hθ).2
    ((toddlerCrit_le_iff hδT hγ).mp hg_ge)).1

/-- External toddler expected wait at `toddlerAlpha` is finite iff `g < toddlerCriticalGrad`. -/
theorem toddlerWait_lt_top_iff {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) < ⊤ ↔
      g < toddlerCriticalGrad κT δT γ lamT := by
  rw [toddlerExpectedWait_def, toddlerAlpha_def,
    expectedWait_lt_top_iff hδT hγ.le (alphaStar_nonneg _ _ _ _ _ _), toddlerCrit_lt_iff hδT hγ]
  constructor
  · intro hlt
    have hα0 := alphaStar_nonneg (κT - g / δT) δT γ lamT p₀ θ
    have hκ_pos : 0 < κT - g / δT := by
      by_contra! hnonpos; rw [effectiveClearanceRate_def] at hlt
      have : (κT - g / δT) * γ * δT /
          (alphaStar (κT - g / δT) δT γ lamT p₀ θ * γ + δT) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hnonpos hγ.le) hδT.le) (by positivity)
      linarith
    have hle : effectiveClearanceRate (κT - g / δT) γ δT
          (alphaStar (κT - g / δT) δT γ lamT p₀ θ) ≤ (κT - g / δT) * γ := by
      rw [effectiveClearanceRate_def, div_le_iff₀ (by positivity)]
      have hprod : 0 ≤ (κT - g / δT) * γ * (alphaStar (κT - g / δT) δT γ lamT p₀ θ * γ) :=
        by positivity
      linarith
    exact hlt.trans_le hle
  · intro hlt
    have hκ_nonneg := ((mul_pos_iff_of_pos_right hγ).mp (hlamT.trans hlt)).le
    exact ((lemma_alpha_star hκ_nonneg hδT hγ hlamT hp₀ hθ).1 hlt).2.2.1

/-- External toddler expected wait at `toddlerAlpha` is infinite iff `toddlerCriticalGrad ≤ g`. -/
theorem toddlerWait_eq_top_iff {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) = ⊤ ↔
      toddlerCriticalGrad κT δT γ lamT ≤ g := by
  rw [← not_ne_iff, ← lt_top_iff_ne_top, ← not_lt]
  exact not_congr (toddlerWait_lt_top_iff hδT hγ hlamT hp₀ hθ)

/-- Toddler slot-balance equation `μ / γ + (g + α * μ) / δ_T = κ_T` is equivalent to
`μ = toddlerClearanceRate κ_T δ_T γ g α`. -/
theorem toddlerClearanceRate_iff_slotBalance {κT δT γ g α μ : ℝ}
    (hδT : 0 < δT) (hγ : 0 < γ) (hα : 0 ≤ α) :
    μ / γ + (g + α * μ) / δT = κT ↔ μ = toddlerClearanceRate κT δT γ g α := by
  have hden : 0 < α * γ + δT := add_pos_of_nonneg_of_pos (mul_nonneg hα hγ.le) hδT
  rw [toddlerClearanceRate_def]
  field_simp [hδT.ne', hγ.ne', hden.ne']
  constructor <;> intro h <;> nlinarith

/-- Steady-state toddler slot utilization `U_T(g) = (g + λ_T * α_T*(g)) / (κ_T * δ_T)`. -/
def toddlerUtilAt (κT δT γ lamT p₀ θ g : ℝ) : ℝ :=
  toddlerUtilization κT δT lamT g (toddlerAlpha κT δT γ lamT p₀ θ g)

theorem toddlerUtilAt_def (κT δT γ lamT p₀ θ g : ℝ) :
    toddlerUtilAt κT δT γ lamT p₀ θ g =
      toddlerUtilization κT δT lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) := rfl

/-- `toddlerUtilAt` is nonnegative for nonnegative `g` and `λ_T` and positive `κ_T, δ_T`. -/
theorem toddlerUtilAt_nonneg {κT δT γ lamT p₀ θ g : ℝ} (hκT : 0 < κT) (hδT : 0 < δT)
    (hlamT : 0 ≤ lamT) (hg : 0 ≤ g) : 0 ≤ toddlerUtilAt κT δT γ lamT p₀ θ g := by
  rw [toddlerUtilAt_def, toddlerUtilization_def]
  exact div_nonneg (add_nonneg hg (mul_nonneg hlamT (toddlerAlpha_nonneg κT δT γ lamT p₀ θ g)))
    (mul_pos hκT hδT).le

/-- For `g ∈ [0, κ_T * δ_T)`, toddler slot utilization equals the total slot share occupied by
the move-up stream `g / δ_T` and external enrollments on the residual capacity `κ_T - g / δ_T`. -/
theorem toddlerUtilAt_eq_twoStream_occupancy {κT δT γ lamT p₀ θ g : ℝ}
    (hκT : 0 < κT) (hδT : 0 < δT) (hγ : 0 < γ) (hlamT : 0 < lamT)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g ∈ Set.Ico 0 (κT * δT)) :
    (g / δT + (κT - g / δT) *
        slotUtilization (κT - g / δT) δT γ lamT (toddlerAlpha κT δT γ lamT p₀ θ g)) / κT =
      toddlerUtilAt κT δT γ lamT p₀ θ g := by
  have hκ' : 0 < κT - g / δT := sub_pos.mpr ((div_lt_iff₀ hδT).mpr hg.2)
  have hsub : 0 < δT * κT - g := by linarith [hg.2]
  rw [toddlerAlpha_def, slotUtilization_alphaStar_eq hκ' hδT hγ hlamT hp₀ hθ,
    toddlerUtilAt_def, toddlerUtilization_def, toddlerAlpha_def]
  field_simp [hκT.ne', hδT.ne', hκ'.ne', hsub.ne']

/-- For `g < κ_T * δ_T`, toddler slot utilization is strictly less than `1`. -/
theorem toddlerUtilAt_lt_one_of_lt {κT δT γ lamT p₀ θ g : ℝ} (hκT : 0 < κT) (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g < κT * δT) :
    toddlerUtilAt κT δT γ lamT p₀ θ g < 1 := by
  rw [toddlerUtilAt_def, toddlerUtilization_def, div_lt_one (mul_pos hκT hδT)]
  rcases lt_or_ge g (toddlerCriticalGrad κT δT γ lamT) with hlt | hge
  · have hκ' := sub_div_pos_of_lt_crit hδT hγ hlamT hlt
    have hslot_lt := slotUtilization_lt_one hκ' hδT hγ.le
      (toddlerAlpha_nonneg κT δT γ lamT p₀ θ g) (lam := lamT)
    have hslot_eq := slotUtilization_alphaStar_eq hκ' hδT hγ hlamT hp₀ hθ
    rw [← toddlerAlpha_def] at hslot_eq
    rw [hslot_eq, div_lt_one (mul_pos hκ' hδT)] at hslot_lt
    have hmul : (κT - g / δT) * δT = κT * δT - g := by field_simp [hδT.ne']
    linarith
  · rw [toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ hge hg.le, mul_zero, add_zero]; exact hg

/-- On `g ∈ [0, κ_T * δ_T]`, toddler slot utilization lies in `[0, 1]`. -/
theorem toddlerUtilAt_mem_Icc {κT δT γ lamT p₀ θ g : ℝ} (hκT : 0 < κT) (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hg : g ∈ Set.Icc 0 (κT * δT)) : toddlerUtilAt κT δT γ lamT p₀ θ g ∈ Set.Icc 0 1 := by
  refine ⟨toddlerUtilAt_nonneg hκT hδT hlamT.le hg.1, ?_⟩
  rcases eq_or_lt_of_le hg.2 with rfl | hlt
  · rw [toddlerUtilAt_def, toddlerUtilization_def,
      toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ (toddlerCrit_lt_cap hδT hγ hlamT).le le_rfl,
      mul_zero, add_zero, div_self (mul_pos hκT hδT).ne']
  · exact (toddlerUtilAt_lt_one_of_lt hκT hδT hγ hlamT hp₀ hθ hlt).le

/-- Fraction `g / (g + λ_T * α_T*(g))` of toddler openings filled by infants moving up. -/
def moveUpShareAt (κT δT γ lamT p₀ θ g : ℝ) : ℝ :=
  moveUpOpeningShare lamT g (toddlerAlpha κT δT γ lamT p₀ θ g)

theorem moveUpShareAt_def (κT δT γ lamT p₀ θ g : ℝ) :
    moveUpShareAt κT δT γ lamT p₀ θ g =
      moveUpOpeningShare lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) := rfl

/-- Total toddler enrollment rate `g + λ_T * α_T*(g)` is strictly positive when `0 ≤ g` and
either `0 < g` or `g < toddlerCriticalGrad`. -/
theorem toddlerTotalEnroll_pos_of_pos_or_lt {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg0 : 0 ≤ g)
    (hpos : 0 < g ∨ g < toddlerCriticalGrad κT δT γ lamT) :
    0 < g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g := by
  rcases hpos with hg_pos | hg_lt
  · exact add_pos_of_pos_of_nonneg hg_pos
      (mul_nonneg hlamT.le (toddlerAlpha_nonneg κT δT γ lamT p₀ θ g))
  · exact add_pos_of_nonneg_of_pos hg0
      (mul_pos hlamT (toddlerAlpha_pos_of_lt hδT hγ hlamT hp₀ hθ hg_lt))

/-- Under positive total toddler enrollment (`0 < g` or `g < g_c`) with `0 ≤ g`,
`moveUpShareAt` lies in `[0, 1]`. -/
theorem moveUpShareAt_mem_Icc {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : 0 ≤ g)
    (hpos : 0 < g ∨ g < toddlerCriticalGrad κT δT γ lamT) :
    moveUpShareAt κT δT γ lamT p₀ θ g ∈ Set.Icc 0 1 := by
  rw [moveUpShareAt_def, moveUpOpeningShare_def]
  have hden := toddlerTotalEnroll_pos_of_pos_or_lt hδT hγ hlamT hp₀ hθ hg hpos
  have hprod : 0 ≤ lamT * toddlerAlpha κT δT γ lamT p₀ θ g :=
    mul_nonneg hlamT.le (toddlerAlpha_nonneg κT δT γ lamT p₀ θ g)
  exact ⟨div_nonneg hg hden.le, (div_le_one hden).mpr (le_add_of_nonneg_right hprod)⟩

/-- On `g ≤ κ_T * δ_T`, `toddlerAlpha` satisfies `α = p₀ / (1 + θ * W_T(α))`. -/
theorem toddlerAlpha_eq_ennreal {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g ≤ κT * δT) :
    toddlerAlpha κT δT γ lamT p₀ θ g =
      (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ *
          toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g))).toReal := by
  rw [toddlerAlpha_def, toddlerExpectedWait_def]
  exact alphaStar_eq_ennreal (sub_div_nonneg_of_le hδT hg) hδT hγ hlamT hp₀ hθ

/-- Uniqueness of `toddlerAlpha` among nonnegative solutions of `α = p₀ / (1 + θ * W_T(α))`
for `g ≤ κ_T * δ_T`. -/
theorem toddlerAlpha_unique_of_ennreal {κT δT γ lamT p₀ θ g α : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g ≤ κT * δT) (hα₀ : 0 ≤ α)
    (hα : α = (ENNReal.ofReal p₀ /
      (1 + ENNReal.ofReal θ * toddlerExpectedWait κT δT γ lamT g α)).toReal) :
    α = toddlerAlpha κT δT γ lamT p₀ θ g := by
  rw [toddlerAlpha_def]; rw [toddlerExpectedWait_def] at hα
  exact alphaStar_unique_of_ennreal (sub_div_nonneg_of_le hδT hg) hδT hγ hlamT hp₀ hθ hα₀ hα

/-- Existence and uniqueness of the nonnegative fixed point of `p₀ / (1 + θ * W_T(α))`
for `g ≤ κ_T * δ_T`. -/
theorem existsUnique_toddlerWait_fixedPoint {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g ≤ κT * δT) :
    ∃! α, 0 ≤ α ∧ α = (ENNReal.ofReal p₀ /
      (1 + ENNReal.ofReal θ * toddlerExpectedWait κT δT γ lamT g α)).toReal := by
  simpa only [toddlerExpectedWait_def] using
    existsUnique_wait_fixedPoint (sub_div_nonneg_of_le hδT hg) hδT hγ.le hp₀ hθ

/-! ### Monotonicity, Continuity, Concavity, and Derivative of `toddlerAlpha` -/

/-- `toddlerAlpha` is strictly decreasing on `(-∞, g_c]`. -/
theorem toddlerAlpha_strictAntiOn_Iic {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictAntiOn (toddlerAlpha κT δT γ lamT p₀ θ)
      (Set.Iic (toddlerCriticalGrad κT δT γ lamT)) := by
  have hmono := alphaStar_strictMonoOn_capacity (δ := δT) (γ := γ) (lam := lamT)
    (p₀ := p₀) (θ := θ) hδT hγ hlamT hp₀ hθ
  have hk : ∀ g ∈ Set.Iic (toddlerCriticalGrad κT δT γ lamT), lamT / γ ≤ κT - g / δT := by
    intro g hg; rw [Set.mem_Iic, toddlerCriticalGrad_def] at hg
    linarith [(div_le_iff₀ hδT).mpr (by simpa [mul_comm] using hg)]
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [toddlerAlpha_def, toddlerAlpha_def]
  exact hmono (hk g₂ hg₂) (hk g₁ hg₁) (sub_lt_sub_left (div_lt_div_of_pos_right hlt hδT) κT)

/-- `toddlerAlpha` is strictly decreasing on `[0, max 0 g_c]`. -/
theorem toddlerAlpha_strictAntiOn_stable {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictAntiOn (toddlerAlpha κT δT γ lamT p₀ θ)
      (Set.Icc 0 (max 0 (toddlerCriticalGrad κT δT γ lamT))) := by
  rcases le_or_gt (toddlerCriticalGrad κT δT γ lamT) 0 with hle | hpos
  · intro g₁ hg₁ g₂ hg₂ _; rw [max_eq_left hle] at hg₁ hg₂; linarith [hg₁.1, hg₂.2]
  · exact (toddlerAlpha_strictAntiOn_Iic hδT hγ hlamT hp₀ hθ).mono fun g hg ↦ by
      rw [max_eq_right hpos.le] at hg; exact hg.2

/-- `toddlerAlpha` is antitone on `[0, κ_T * δ_T]`. -/
theorem toddlerAlpha_antitoneOn {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    AntitoneOn (toddlerAlpha κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) := by
  intro g₁ _ g₂ hg₂ hle
  rcases le_or_gt g₂ (toddlerCriticalGrad κT δT γ lamT) with h₂ | h₂
  · exact (toddlerAlpha_strictAntiOn_Iic hδT hγ hlamT hp₀ hθ).antitoneOn (hle.trans h₂) h₂ hle
  · rw [toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ h₂.le hg₂.2]
    exact toddlerAlpha_nonneg _ _ _ _ _ _ _

private def toddlerGradOfClearance (κT δT γ lamT p₀ θ μ : ℝ) : ℝ :=
  κT * δT - (δT / γ) * μ - p₀ * μ * ((μ - lamT) / (μ - lamT + θ))

private def toddlerEnrollOfClearance (κT δT γ lamT p₀ θ μ : ℝ) : ℝ :=
  κT * δT - (δT / γ) * μ - p₀ * (μ - lamT) * ((μ - lamT) / (μ - lamT + θ))

private lemma toddlerRate_strictMonoOn {lamT θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (fun μ ↦ (μ - lamT) / (μ - lamT + θ)) (Set.Ici lamT) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt; rw [Set.mem_Ici] at hμ₁ hμ₂
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma toddlerGradOfClearance_strictAntiOn {κT δT γ lamT p₀ θ : ℝ}
    (hδT : 0 < δT) (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictAntiOn (toddlerGradOfClearance κT δT γ lamT p₀ θ) (Set.Ici lamT) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have h1 : 0 < μ₁ := hlamT.trans_le hμ₁
  have hT1 : 0 ≤ (μ₁ - lamT) / (μ₁ - lamT + θ) :=
    div_nonneg (sub_nonneg.mpr hμ₁) (by linarith [Set.mem_Ici.mp hμ₁])
  have hT_lt := toddlerRate_strictMonoOn hθ hμ₁ hμ₂ hlt
  have hprod : μ₁ * ((μ₁ - lamT) / (μ₁ - lamT + θ)) <
      μ₂ * ((μ₂ - lamT) / (μ₂ - lamT + θ)) := by nlinarith
  have hlin : (δT / γ) * μ₁ < (δT / γ) * μ₂ := mul_lt_mul_of_pos_left hlt (div_pos hδT hγ)
  dsimp only [toddlerGradOfClearance]; nlinarith

private lemma toddlerEnrollOfClearance_strictAntiOn {κT δT γ lamT p₀ θ : ℝ}
    (hδT : 0 < δT) (hγ : 0 < γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictAntiOn (toddlerEnrollOfClearance κT δT γ lamT p₀ θ) (Set.Ici lamT) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have hT1 : 0 ≤ (μ₁ - lamT) / (μ₁ - lamT + θ) :=
    div_nonneg (sub_nonneg.mpr hμ₁) (by linarith [Set.mem_Ici.mp hμ₁])
  have hT_lt := toddlerRate_strictMonoOn hθ hμ₁ hμ₂ hlt
  have hdiff1 : 0 ≤ μ₁ - lamT := sub_nonneg.mpr hμ₁
  have hprod : (μ₁ - lamT) * ((μ₁ - lamT) / (μ₁ - lamT + θ)) <
      (μ₂ - lamT) * ((μ₂ - lamT) / (μ₂ - lamT + θ)) := by nlinarith
  have hlin : (δT / γ) * μ₁ < (δT / γ) * μ₂ := mul_lt_mul_of_pos_left hlt (div_pos hδT hγ)
  dsimp only [toddlerEnrollOfClearance]; nlinarith

private lemma toddlerClearance_eqs_of_lt {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g < toddlerCriticalGrad κT δT γ lamT) :
    let α := toddlerAlpha κT δT γ lamT p₀ θ g
    let μ := toddlerClearanceRate κT δT γ g α
    lamT < μ ∧ toddlerGradOfClearance κT δT γ lamT p₀ θ μ = g ∧
      toddlerEnrollOfClearance κT δT γ lamT p₀ θ μ = g + lamT * α := by
  intro α μ
  have hκ' := sub_div_pos_of_lt_crit hδT hγ hlamT hg
  have hlam_lt : lamT < μ := by
    dsimp only [μ]; rw [toddlerClearanceRate_eq_effectiveClearanceRate hδT.ne']
    exact ((lemma_alpha_star hκ'.le hδT hγ hlamT hp₀ hθ).1
      ((toddlerCrit_lt_iff hδT hγ).mp hg)).2.2.1
  have hα_fp : α = p₀ * ((μ - lamT) / (μ - lamT + θ)) := by
    have hμ_eff : μ = effectiveClearanceRate (κT - g / δT) γ δT α :=
      toddlerClearanceRate_eq_effectiveClearanceRate hδT.ne'
    have hlam_lt' : lamT < effectiveClearanceRate (κT - g / δT) γ δT
        (alphaStar (κT - g / δT) δT γ lamT p₀ θ) := by rwa [← toddlerAlpha_def, ← hμ_eff]
    dsimp only [α]
    rw [toddlerAlpha_def, alphaStar_eq_acceptanceOp hκ'.le hδT hγ hlamT hp₀ hθ,
      acceptanceOp_eq_div hθ.le hlam_lt', ← toddlerAlpha_def, ← hμ_eff]; ring
  have hα0 := toddlerAlpha_nonneg κT δT γ lamT p₀ θ g
  have hden : α * γ + δT ≠ 0 := by positivity
  have hg_eq : g = κT * δT - (δT / γ) * μ - μ * α := by
    have hmul := (eq_div_iff hden).mp (toddlerClearanceRate_def κT δT γ g α)
    field_simp [hγ.ne']; linarith
  have h1 : p₀ * μ * ((μ - lamT) / (μ - lamT + θ)) = μ * α := by rw [hα_fp]; ring
  have h2 : p₀ * (μ - lamT) * ((μ - lamT) / (μ - lamT + θ)) = (μ - lamT) * α := by
    rw [hα_fp]; ring
  exact ⟨hlam_lt, by dsimp only [toddlerGradOfClearance]; rw [h1]; linarith,
    by dsimp only [toddlerEnrollOfClearance]; rw [h2]; linarith⟩

/-- Total toddler enrollment rate `g + λ_T * α_T*(g)` strictly increases on `(-∞, κ_T * δ_T]`. -/
lemma toddlerTotalEnroll_strictMonoOn_Iic {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictMonoOn (fun g ↦ g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g) (Set.Iic (κT * δT)) := by
  intro g₁ hg₁ g₂ hg₂ hlt; dsimp only
  rcases lt_or_ge g₂ (toddlerCriticalGrad κT δT γ lamT) with h₂ | h₂
  · obtain ⟨hμ₁, hg₁_eq, he₁_eq⟩ :=
      toddlerClearance_eqs_of_lt hδT hγ hlamT hp₀ hθ (hlt.trans h₂)
    obtain ⟨hμ₂, hg₂_eq, he₂_eq⟩ := toddlerClearance_eqs_of_lt hδT hγ hlamT hp₀ hθ h₂
    have hμ_lt : toddlerClearanceRate κT δT γ g₂ (toddlerAlpha κT δT γ lamT p₀ θ g₂) <
        toddlerClearanceRate κT δT γ g₁ (toddlerAlpha κT δT γ lamT p₀ θ g₁) := by
      by_contra! hle
      linarith [(toddlerGradOfClearance_strictAntiOn (κT := κT) hδT hγ hlamT hp₀ hθ).antitoneOn
        hμ₁.le hμ₂.le hle]
    linarith [toddlerEnrollOfClearance_strictAntiOn (κT := κT) hδT hγ hp₀ hθ hμ₂.le hμ₁.le hμ_lt]
  · rw [toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ h₂ hg₂, mul_zero, add_zero]
    rcases le_or_gt (toddlerCriticalGrad κT δT γ lamT) g₁ with h₁ | h₁
    · rw [toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ h₁ hg₁, mul_zero, add_zero]; exact hlt
    · obtain ⟨hμ₁, _, he₁_eq⟩ := toddlerClearance_eqs_of_lt hδT hγ hlamT hp₀ hθ h₁
      have he_lt := toddlerEnrollOfClearance_strictAntiOn (κT := κT) hδT hγ hp₀ hθ
        le_rfl hμ₁.le hμ₁
      have he_lam : toddlerEnrollOfClearance κT δT γ lamT p₀ θ lamT =
          toddlerCriticalGrad κT δT γ lamT := by
        dsimp only [toddlerEnrollOfClearance]
        rw [toddlerCriticalGrad_def, sub_self, mul_zero, zero_div, mul_zero, sub_zero]
        field_simp [hγ.ne']
      linarith

/-- Toddler slot utilization `toddlerUtilAt` is strictly increasing on `[0, κ_T * δ_T]`. -/
theorem toddlerUtilAt_strictMonoOn {κT δT γ lamT p₀ θ : ℝ} (hκT : 0 < κT) (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictMonoOn (toddlerUtilAt κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [toddlerUtilAt_def, toddlerUtilAt_def, toddlerUtilization_def, toddlerUtilization_def]
  exact div_lt_div_of_pos_right
    (toddlerTotalEnroll_strictMonoOn_Iic hδT hγ hlamT hp₀ hθ hg₁.2 hg₂.2 hlt) (mul_pos hκT hδT)

/-- **Move-Up Transition**:
(i) infant equilibrium acceptance, infant slot utilization, and move-up flow `infantGrad` in
`[0, λ_I * α_I*]`;
(ii) for any `g ∈ [0, κ_T * δ_T]`, toddler move-up opening share under positive total enrollment,
slot-balance clearance characterization, unique external fixed point `toddlerAlpha` with finite
wait iff `g < g_c`, toddler slot utilization and two-stream occupancy identity, and monotonicity
in `g` (`toddlerAlpha` is antitone on `[0, κ_T * δ_T]`, strictly antitone on `[0, max 0 g_c]`, and
`0` on `[max 0 g_c, κ_T * δ_T]`, while `toddlerUtilAt` strictly increases on `[0, κ_T * δ_T]`). -/
theorem lemma_transition {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ} (hκI : 0 < κI) (hκT : 0 < κT)
    (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI) (hlamT : 0 < lamT)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    (alphaStar κI δI γ lamI p₀ θ = (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ * expectedWait κI δI γ lamI (alphaStar κI δI γ lamI p₀ θ))).toReal ∧
      (∀ α, 0 ≤ α → α = (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ * expectedWait κI δI γ lamI α)).toReal →
          α = alphaStar κI δI γ lamI p₀ θ) ∧
      slotUtilization κI δI γ lamI (alphaStar κI δI γ lamI p₀ θ) =
        lamI * alphaStar κI δI γ lamI p₀ θ / (κI * δI) ∧
      0 ≤ infantGrad κI δI γ lamI p₀ θ σ ∧
      infantGrad κI δI γ lamI p₀ θ σ ≤ lamI * alphaStar κI δI γ lamI p₀ θ) ∧
    (∀ g ∈ Set.Icc 0 (κT * δT),
      ((0 < g ∨ g < toddlerCriticalGrad κT δT γ lamT) →
        0 < g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g ∧
          moveUpShareAt κT δT γ lamT p₀ θ g =
            g / (g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g) ∧
          moveUpShareAt κT δT γ lamT p₀ θ g ∈ Set.Icc 0 1) ∧
      (∀ μ : ℝ, μ / γ + (g + toddlerAlpha κT δT γ lamT p₀ θ g * μ) / δT = κT ↔
        μ = toddlerClearanceRate κT δT γ g (toddlerAlpha κT δT γ lamT p₀ θ g)) ∧
      (toddlerAlpha κT δT γ lamT p₀ θ g = (ENNReal.ofReal p₀ /
          (1 + ENNReal.ofReal θ *
            toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g))).toReal ∧
        (∀ α, 0 ≤ α → α = (ENNReal.ofReal p₀ /
          (1 + ENNReal.ofReal θ * toddlerExpectedWait κT δT γ lamT g α)).toReal →
            α = toddlerAlpha κT δT γ lamT p₀ θ g) ∧
        toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) =
          ENNReal.ofReal (toddlerAlpha κT δT γ lamT p₀ θ g * γ + δT) /
            ENNReal.ofReal (γ * (κT * δT - g) -
              toddlerAlpha κT δT γ lamT p₀ θ g * γ * lamT - δT * lamT) ∧
        (toddlerExpectedWait κT δT γ lamT g (toddlerAlpha κT δT γ lamT p₀ θ g) < ⊤ ↔
          g < toddlerCriticalGrad κT δT γ lamT)) ∧
      (toddlerUtilAt κT δT γ lamT p₀ θ g =
          (g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g) / (κT * δT) ∧
        toddlerUtilAt κT δT γ lamT p₀ θ g ∈ Set.Icc 0 1 ∧
        (g < κT * δT →
          (g / δT + (κT - g / δT) *
              slotUtilization (κT - g / δT) δT γ lamT (toddlerAlpha κT δT γ lamT p₀ θ g)) / κT =
            toddlerUtilAt κT δT γ lamT p₀ θ g))) ∧
    AntitoneOn (toddlerAlpha κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) ∧
    StrictAntiOn (toddlerAlpha κT δT γ lamT p₀ θ)
      (Set.Icc 0 (max 0 (toddlerCriticalGrad κT δT γ lamT))) ∧
    (∀ g ∈ Set.Icc (max 0 (toddlerCriticalGrad κT δT γ lamT)) (κT * δT),
      toddlerAlpha κT δT γ lamT p₀ θ g = 0) ∧
    StrictMonoOn (toddlerUtilAt κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) :=
  ⟨⟨alphaStar_eq_ennreal hκI.le hδI hγ hlamI hp₀ hθ,
      fun _ hα₀ hα ↦ alphaStar_unique_of_ennreal hκI.le hδI hγ hlamI hp₀ hθ hα₀ hα,
      slotUtilization_alphaStar_eq hκI hδI hγ hlamI hp₀ hθ,
      infantGrad_nonneg hσ hlamI.le,
      by rw [infantGrad_def, mul_assoc]
         exact mul_le_of_le_one_left (mul_nonneg hlamI.le (alphaStar_nonneg _ _ _ _ _ _)) hσ₁⟩,
    fun _ hg ↦
      ⟨fun hpos ↦ ⟨toddlerTotalEnroll_pos_of_pos_or_lt hδT hγ hlamT hp₀ hθ hg.1 hpos,
          by rw [moveUpShareAt_def, moveUpOpeningShare_def],
          moveUpShareAt_mem_Icc hδT hγ hlamT hp₀ hθ hg.1 hpos⟩,
        fun _ ↦ toddlerClearanceRate_iff_slotBalance hδT hγ (toddlerAlpha_nonneg _ _ _ _ _ _ _),
        ⟨toddlerAlpha_eq_ennreal hδT hγ hlamT hp₀ hθ hg.2,
          fun _ hα₀ hα ↦ toddlerAlpha_unique_of_ennreal hδT hγ hlamT hp₀ hθ hg.2 hα₀ hα,
          toddlerExpectedWait_eq hδT.ne', toddlerWait_lt_top_iff hδT hγ hlamT hp₀ hθ⟩,
        ⟨by rw [toddlerUtilAt_def, toddlerUtilization_def],
          toddlerUtilAt_mem_Icc hκT hδT hγ hlamT hp₀ hθ hg,
          fun hlt ↦ toddlerUtilAt_eq_twoStream_occupancy hκT hδT hγ hlamT hp₀ hθ ⟨hg.1, hlt⟩⟩⟩,
    toddlerAlpha_antitoneOn hδT hγ hlamT hp₀ hθ,
    toddlerAlpha_strictAntiOn_stable hδT hγ hlamT hp₀ hθ,
    fun _ hg ↦ toddlerAlpha_eq_zero_of_ge hδT hγ hlamT hp₀ hθ
      ((le_max_right _ _).trans hg.1) hg.2,
    toddlerUtilAt_strictMonoOn hκT hδT hγ hlamT hp₀ hθ⟩

/-- `MixedAgeCenter` specialization of `lemma_transition`. -/
theorem lemma_transition_center (m : MixedAgeCenter) (hKI : 0 < m.infantSlots)
    (hKT : 0 < m.toddlerSlots) (hδI : 0 < m.infantDepartureRate)
    (hδT : 0 < m.toddlerDepartureRate) (hγ : 0 < m.offerRate)
    (hlamI : 0 < m.infantArrivalRate) (hlamT : 0 < m.toddlerArrivalRate)
    (hp₀ : 0 < m.initAcceptProb) (hθ : 0 < m.impatienceRate)
    (hσ : 0 ≤ m.retentionProb) (hσ₁ : m.retentionProb ≤ 1) :
    let K_I : ℝ := m.infantSlots; let K_T : ℝ := m.toddlerSlots
    let δI := m.infantDepartureRate; let δT := m.toddlerDepartureRate; let γ := m.offerRate
    let lamI := m.infantArrivalRate; let lamT := m.toddlerArrivalRate; let p₀ := m.initAcceptProb
    let θ := m.impatienceRate; let σ := m.retentionProb
    (alphaStar K_I δI γ lamI p₀ θ = (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ *
          expectedWait K_I δI γ lamI (alphaStar K_I δI γ lamI p₀ θ))).toReal ∧
      (∀ α, 0 ≤ α → α = (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ * expectedWait K_I δI γ lamI α)).toReal →
          α = alphaStar K_I δI γ lamI p₀ θ) ∧
      slotUtilization K_I δI γ lamI (alphaStar K_I δI γ lamI p₀ θ) =
        lamI * alphaStar K_I δI γ lamI p₀ θ / (K_I * δI) ∧
      0 ≤ infantGrad K_I δI γ lamI p₀ θ σ ∧
      infantGrad K_I δI γ lamI p₀ θ σ ≤ lamI * alphaStar K_I δI γ lamI p₀ θ) ∧
    (∀ g ∈ Set.Icc 0 (K_T * δT),
      ((0 < g ∨ g < toddlerCriticalGrad K_T δT γ lamT) →
        0 < g + lamT * toddlerAlpha K_T δT γ lamT p₀ θ g ∧
          moveUpShareAt K_T δT γ lamT p₀ θ g =
            g / (g + lamT * toddlerAlpha K_T δT γ lamT p₀ θ g) ∧
          moveUpShareAt K_T δT γ lamT p₀ θ g ∈ Set.Icc 0 1) ∧
      (∀ μ : ℝ, μ / γ + (g + toddlerAlpha K_T δT γ lamT p₀ θ g * μ) / δT = K_T ↔
        μ = toddlerClearanceRate K_T δT γ g (toddlerAlpha K_T δT γ lamT p₀ θ g)) ∧
      (toddlerAlpha K_T δT γ lamT p₀ θ g = (ENNReal.ofReal p₀ /
          (1 + ENNReal.ofReal θ *
            toddlerExpectedWait K_T δT γ lamT g (toddlerAlpha K_T δT γ lamT p₀ θ g))).toReal ∧
        (∀ α, 0 ≤ α → α = (ENNReal.ofReal p₀ /
          (1 + ENNReal.ofReal θ * toddlerExpectedWait K_T δT γ lamT g α)).toReal →
            α = toddlerAlpha K_T δT γ lamT p₀ θ g) ∧
        toddlerExpectedWait K_T δT γ lamT g (toddlerAlpha K_T δT γ lamT p₀ θ g) =
          ENNReal.ofReal (toddlerAlpha K_T δT γ lamT p₀ θ g * γ + δT) /
            ENNReal.ofReal (γ * (K_T * δT - g) -
              toddlerAlpha K_T δT γ lamT p₀ θ g * γ * lamT - δT * lamT) ∧
        (toddlerExpectedWait K_T δT γ lamT g (toddlerAlpha K_T δT γ lamT p₀ θ g) < ⊤ ↔
          g < toddlerCriticalGrad K_T δT γ lamT)) ∧
      (toddlerUtilAt K_T δT γ lamT p₀ θ g =
          (g + lamT * toddlerAlpha K_T δT γ lamT p₀ θ g) / (K_T * δT) ∧
        toddlerUtilAt K_T δT γ lamT p₀ θ g ∈ Set.Icc 0 1 ∧
        (g < K_T * δT →
          (g / δT + (K_T - g / δT) * slotUtilization (K_T - g / δT) δT γ lamT
              (toddlerAlpha K_T δT γ lamT p₀ θ g)) / K_T =
            toddlerUtilAt K_T δT γ lamT p₀ θ g))) ∧
    AntitoneOn (toddlerAlpha K_T δT γ lamT p₀ θ) (Set.Icc 0 (K_T * δT)) ∧
    StrictAntiOn (toddlerAlpha K_T δT γ lamT p₀ θ)
      (Set.Icc 0 (max 0 (toddlerCriticalGrad K_T δT γ lamT))) ∧
    (∀ g ∈ Set.Icc (max 0 (toddlerCriticalGrad K_T δT γ lamT)) (K_T * δT),
      toddlerAlpha K_T δT γ lamT p₀ θ g = 0) ∧
    StrictMonoOn (toddlerUtilAt K_T δT γ lamT p₀ θ) (Set.Icc 0 (K_T * δT)) :=
  lemma_transition (Nat.cast_pos.mpr hKI) (Nat.cast_pos.mpr hKT) hδI hδT hγ hlamI hlamT hp₀ hθ
    hσ hσ₁

/-- `toddlerAlpha` is continuous in move-up rate `g` on `(-∞, κ_T * δ_T]`. -/
theorem toddlerAlpha_continuousOn_Iic {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (toddlerAlpha κT δT γ lamT p₀ θ) (Set.Iic (κT * δT)) := by
  rw [show toddlerAlpha κT δT γ lamT p₀ θ =
      (fun k ↦ alphaStar k δT γ lamT p₀ θ) ∘ (fun g ↦ κT - g / δT) from
    funext (toddlerAlpha_def κT δT γ lamT p₀ θ)]
  exact (alphaStar_continuousOn_capacity_nonneg hδT hγ hlamT hp₀ hθ).comp
    (continuousOn_const.sub (continuousOn_id.div_const δT)) fun _ hg ↦
      Set.mem_Ici.mpr (sub_div_nonneg_of_le hδT hg)

/-- `toddlerAlpha` is continuous in move-up rate `g` on `[0, κ_T * δ_T]`. -/
theorem toddlerAlpha_continuousOn {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (toddlerAlpha κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) :=
  (toddlerAlpha_continuousOn_Iic hδT hγ hlamT hp₀ hθ).mono Set.Icc_subset_Iic_self

/-- `toddlerAlpha` is strictly concave in `g` on `(-∞, g_c]`. -/
theorem toddlerAlpha_strictConcaveOn_stable {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Set.Iic (toddlerCriticalGrad κT δT γ lamT))
      (toddlerAlpha κT δT γ lamT p₀ θ) := by
  have hconc := alphaStar_strictConcaveOn_capacity (δ := δT) (γ := γ) (lam := lamT)
    (p₀ := p₀) (θ := θ) hδT hγ hlamT hp₀ hθ
  refine ⟨convex_Iic _, fun g₁ hg₁ g₂ hg₂ hne a b ha hb hab ↦ ?_⟩
  have hmem : ∀ g ∈ Set.Iic (toddlerCriticalGrad κT δT γ lamT),
      κT - g / δT ∈ Set.Ici (lamT / γ) := fun g hg ↦ by
    rw [Set.mem_Iic, toddlerCriticalGrad_def] at hg
    exact Set.mem_Ici.mpr (by linarith [(div_le_iff₀ hδT).mpr (by simpa [mul_comm] using hg)])
  have hne' : κT - g₁ / δT ≠ κT - g₂ / δT := fun heq ↦ hne <| by
    have hdiv : (g₁ - g₂) / δT = 0 := by rw [sub_div]; linarith
    exact (div_eq_zero_iff.mp hdiv).elim (fun h ↦ by linarith) (fun h ↦ absurd h hδT.ne')
  have haff : a • (κT - g₁ / δT) + b • (κT - g₂ / δT) = κT - (a • g₁ + b • g₂) / δT := by
    simp only [smul_eq_mul]
    calc a * (κT - g₁ / δT) + b * (κT - g₂ / δT)
        = (a + b) * κT - (a * g₁ + b * g₂) / δT := by ring
      _ = κT - (a * g₁ + b * g₂) / δT := by rw [hab, one_mul]
  simpa only [toddlerAlpha_def, haff] using hconc.2 (hmem g₁ hg₁) (hmem g₂ hg₂) hne' ha hb hab

/-- Total toddler enrollment rate `g + λ_T * α_T*(g)` is strictly concave on `(-∞, g_c]`. -/
theorem toddlerTotalEnroll_strictConcaveOn_stable {κT δT γ lamT p₀ θ : ℝ} (hδT : 0 < δT)
    (hγ : 0 < γ) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Set.Iic (toddlerCriticalGrad κT δT γ lamT))
      (fun g ↦ g + lamT * toddlerAlpha κT δT γ lamT p₀ θ g) := by
  have hconc := toddlerAlpha_strictConcaveOn_stable (κT := κT) hδT hγ hlamT hp₀ hθ
  refine ⟨convex_Iic _, fun g₁ hg₁ g₂ hg₂ hne a b ha hb hab ↦ ?_⟩
  have hlt := hconc.2 hg₁ hg₂ hne ha hb hab; simp only [smul_eq_mul] at hlt ⊢; nlinarith

/-- For `g < g_c`, `toddlerAlpha` is differentiable with strictly negative derivative
`-(δ_T * eqCapacityDeriv δ_T γ λ_T p₀ θ (toddlerAlpha ... g))⁻¹`. -/
theorem hasDerivAt_toddlerAlpha_of_lt {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g < toddlerCriticalGrad κT δT γ lamT) :
    HasDerivAt (toddlerAlpha κT δT γ lamT p₀ θ)
      (-(δT * eqCapacityDeriv δT γ lamT p₀ θ (toddlerAlpha κT δT γ lamT p₀ θ g))⁻¹) g := by
  have hlt_cap : lamT / γ < κT - g / δT :=
    (div_lt_iff₀ hγ).mpr ((toddlerCrit_lt_iff hδT hγ).mp hg)
  have houter := hasDerivAt_alphaStar_capacity (κ := κT - g / δT) hδT hγ hlamT hp₀ hθ hlt_cap
  have hinner : HasDerivAt (fun x ↦ κT - x / δT) (-δT⁻¹) g := by
    simpa only [one_div, zero_sub] using ((hasDerivAt_id' g).div_const δT).const_sub κT
  have hcomp := houter.comp g hinner
  rw [show ((fun k ↦ alphaStar k δT γ lamT p₀ θ) ∘ fun x ↦ κT - x / δT) =
      toddlerAlpha κT δT γ lamT p₀ θ from (funext (toddlerAlpha_def κT δT γ lamT p₀ θ)).symm]
    at hcomp
  convert hcomp using 1; rw [toddlerAlpha_def, mul_inv]; ring

/-- The derivative value in `hasDerivAt_toddlerAlpha_of_lt` is strictly negative for `g < g_c`. -/
theorem toddlerAlpha_deriv_neg_of_lt {κT δT γ lamT p₀ θ g : ℝ} (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hg : g < toddlerCriticalGrad κT δT γ lamT) :
    -(δT * eqCapacityDeriv δT γ lamT p₀ θ (toddlerAlpha κT δT γ lamT p₀ θ g))⁻¹ < 0 := by
  have hα_mem : toddlerAlpha κT δT γ lamT p₀ θ g ∈ Set.Ico 0 p₀ :=
    ⟨toddlerAlpha_nonneg _ _ _ _ _ _ _,
      alphaStar_lt_p₀ (sub_div_pos_of_lt_crit hδT hγ hlamT hg).le hδT hγ hlamT hp₀ hθ⟩
  exact neg_lt_zero.mpr
    (inv_pos.mpr (mul_pos hδT (eqCapacityDeriv_pos hδT hγ hlamT.le hp₀ hθ hα_mem)))

end Papers.arxiv_2610_12732
