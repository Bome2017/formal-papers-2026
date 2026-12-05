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

public import Papers.arxiv_2610_12732.PoolingCosts

import Mathlib.Analysis.Convex.Deriv

/-!
# Right-Branch Pooling Minimizer, Global Dichotomy, and Right-Branch Comparative Statics

Formalizes the right-branch minimizer `poolingRightMin` (`f_+` on `[0, fHat]`), the marginal
benefit-cost threshold characterization (`\eqref{eq:pooling_threshold}`), the dichotomy of
global minimizers between `-fCheck` and `poolingRightMin` (`\label{prop:optimal_pooling}` (i)),
and weak and strict comparative statics of `poolingRightMin` in wasted-offer cost `s`,
idle-slot cost `r`, and marginal flexibility cost `C'` (`\label{prop:optimal_pooling}` (ii))
from Section 5 and Appendix A.5 of Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`).

## Main declarations

* **Right-branch minimizer and threshold**: `poolingRightMin`, `poolingRightMin_nonneg`,
  `poolingRightMin_mem_Icc`, `poolingRightMin_isMinOn`, `poolingRightMin_unique`,
  `poolingRightMin_pos_iff`, and `poolingRightMin_eq_zero_of_not_threshold`.
* **Global minimizer dichotomy and threshold (`prop:optimal_pooling` (i))**:
  `poolingGlobalMin_dichotomy`, `poolingGlobalMin_pos_imp_threshold`, and
  `poolingGlobalMin_eq_neg_of_not_threshold`.
* **Right-branch comparative statics (`prop:optimal_pooling` (ii))**:
  `poolingRightMin_monoOn_s`, `poolingRightMin_monoOn_r`, `poolingRightMin_strictMono_s`,
  `poolingRightMin_strictMono_r`, `poolingRightMin_anti_costDiff`,
  `poolingRightMin_anti_of_deriv_le`, and `poolingRightMin_strictAnti_costDiff`.

## Source correspondence

* `sec5-pooling.tex` and `A5-pooling.tex`:
  `\eqref{eq:pooling_threshold}` and `\label{prop:optimal_pooling}` (i)–(ii).

## Formalization Notes

* `\label{prop:optimal_pooling}` (ii) (`sec5-pooling.tex`): monotonicity in `s`, `r`, and `C'`
  holds unconditionally for the right-branch minimizer `poolingRightMin` proved here; global
  minimizers can jump down to `-fCheck` when `r` or `s` increases, as analyzed in
  `PoolingOptimal.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

private lemma min_le_of_strictAntiOn_diff {F₁ F₂ : ℝ → ℝ} {S : Set ℝ} {f₁ f₂ : ℝ}
    (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hmin₁ : IsMinOn F₁ S f₁) (hmin₂ : IsMinOn F₂ S f₂)
    (hanti : StrictAntiOn (fun f ↦ F₂ f - F₁ f) S) : f₁ ≤ f₂ := by
  by_contra! hlt
  have h1 : F₁ f₁ ≤ F₁ f₂ := hmin₁ hf₂; have h2 : F₂ f₂ ≤ F₂ f₁ := hmin₂ hf₁
  linarith [hanti hf₂ hf₁ hlt]

private lemma min_le_of_monotoneOn_diff {F₁ F₂ : ℝ → ℝ} {S : Set ℝ} {f₁ f₂ : ℝ}
    (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hmin₁ : IsMinOn F₁ S f₁)
    (huniq₁ : ∀ x ∈ S, IsMinOn F₁ S x → x = f₁) (hmin₂ : IsMinOn F₂ S f₂)
    (hmono : MonotoneOn (fun f ↦ F₂ f - F₁ f) S) : f₂ ≤ f₁ := by
  by_contra! hlt
  have h1 : F₁ f₁ < F₁ f₂ :=
    lt_of_le_of_ne (hmin₁ hf₂) fun heq ↦ hlt.ne (huniq₁ f₂ hf₂ fun x hx ↦ heq ▸ hmin₁ hx).symm
  have h2 : F₂ f₂ ≤ F₂ f₁ := hmin₂ hf₁
  linarith [hmono hf₁ hf₂ hlt.le]

/-! ### Right-Branch Minimizer `poolingRightMin` and Global Dichotomy -/

/-- Unique minimizer `f_+` of `poolingTotalCost` on `[0, fHat]` (defaulting to `0` off-domain). -/
def poolingRightMin (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) (C : ℝ → ℝ) : ℝ := by
  classical
  exact if h : 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧ 0 < p₀ ∧ 0 < θ ∧
      0 ≤ σ ∧ σ ≤ 1 ∧ lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT ∧
      toddlerExpectedWait κT δT γ lamT
        (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
        (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
          (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤ ∧
      0 < s ∧ 0 < r ∧
      ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) ∧
      StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C then
    (existsUnique_poolingRightMin h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).choose
  else 0

theorem poolingRightMin_def (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) (C : ℝ → ℝ) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C = by
      classical
      exact if h : 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧ 0 < p₀ ∧ 0 < θ ∧
          0 ≤ σ ∧ σ ≤ 1 ∧ lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT ∧
          toddlerExpectedWait κT δT γ lamT
            (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
            (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
              (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤ ∧
          0 < s ∧ 0 < r ∧
          ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) ∧
          StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C then
        (existsUnique_poolingRightMin h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
          h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).choose
      else 0 := rfl

/-- `poolingRightMin` is nonnegative everywhere. -/
theorem poolingRightMin_nonneg (κI κT δI δT γ lamI lamT p₀ θ σ s r : ℝ) (C : ℝ → ℝ) :
    0 ≤ poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C := by
  classical
  rw [poolingRightMin_def]; split_ifs with h
  · exact (existsUnique_poolingRightMin h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).choose_spec.1.1.1
  · exact le_rfl

section RightBranch

variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}
variable (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI)
  (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
  (hlamI_lt : lamI < κI * γ) (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
  (hwait_hat : toddlerExpectedWait κT δT γ lamT
    (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤)

include hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat

section RightMinProps

variable {s r : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
  (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)

include hs hr hC_cont hC_sc

/-- Bundled membership and optimality specification of `poolingRightMin` on `[0, fHat]`. -/
theorem poolingRightMin_spec :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C ∈
        Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ∧
      IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
        (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
        (poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) := by
  classical
  rw [poolingRightMin_def]; split_ifs with h
  · exact (existsUnique_poolingRightMin h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).choose_spec.1
  · exfalso
    exact h ⟨hκT, hδI, hδT, hγ, hlamI, hlamT, hp₀, hθ, hσ₀, hσ₁, hlamI_lt, hg0, hwait_hat, hs,
      hr, hC_cont, hC_sc⟩

/-- `poolingRightMin` lies in `[0, fHat]`. -/
theorem poolingRightMin_mem_Icc :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C ∈
      Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) :=
  (poolingRightMin_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr
    hC_cont hC_sc).1

/-- `poolingRightMin` minimizes `poolingTotalCost` over `[0, fHat]`. -/
theorem poolingRightMin_isMinOn :
    IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
      (poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) :=
  (poolingRightMin_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr
    hC_cont hC_sc).2

/-- Any minimizer of `poolingTotalCost` on `[0, fHat]` equals `poolingRightMin`. -/
theorem poolingRightMin_unique {f : ℝ}
    (hf_mem : f ∈ Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) f) :
    f = poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C :=
  (existsUnique_poolingRightMin hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat hσ₁
    hs hr hC_cont hC_sc).unique ⟨hf_mem, hf_min⟩
    (poolingRightMin_spec hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr
      hC_cont hC_sc)

/-- `0 < poolingRightMin` holds if and only if `c0 < poolingThresholdLHS`. -/
theorem poolingRightMin_pos_iff {c0 : ℝ} (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0) :
    0 < poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C ↔
      c0 < poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r := by
  let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
  let TC := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
  let fPlus := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C
  have hfHat_pos := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hderiv := hasDerivWithinAt_poolingTotalCost_zero (s := s) (r := r) hκT hδI hδT hγ hlamI
    hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat hC_deriv
  have hsc := poolingTotalCost_strictConvexOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt
    hg0 hwait_hat hσ₁ hs hr hC_sc
  have hmem := poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC_cont hC_sc
  have hmin := poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC_cont hC_sc
  constructor
  · intro hpos
    have hlt := hsc.lt_slope_of_hasDerivWithinAt_Ioi ⟨le_rfl, hfHat_pos.le⟩ hmem hpos
      hderiv.Ioi_of_Ici
    have hle : slope TC 0 fPlus ≤ 0 := by
      rw [slope_def_field, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin ⟨le_rfl, hfHat_pos.le⟩)) hpos.le
    linarith
  · intro hlt
    obtain ⟨f, hslope, hf_mem⟩ := ((hderiv.Ioi_of_Ici.limsup_slope_le' (lt_irrefl 0)
      (sub_neg.mpr hlt)).and (Ioo_mem_nhdsGT hfHat_pos)).exists
    rw [slope_def_field, sub_zero] at hslope
    have hTC_lt : TC f < TC 0 := by
      have hsub := (div_neg_iff.mp hslope).elim (fun ⟨_, hneg⟩ ↦ absurd hf_mem.1 hneg.not_gt)
        (fun ⟨hneg, _⟩ ↦ hneg)
      linarith
    have hne : fPlus ≠ 0 := fun h0 ↦ by
      have hle : TC fPlus ≤ TC f := hmin ⟨hf_mem.1.le, hf_mem.2.le⟩
      rw [show fPlus = 0 from h0] at hle; linarith
    exact lt_of_le_of_ne (poolingRightMin_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) hne.symm

/-- When `poolingThresholdLHS ≤ c0`, `poolingRightMin = 0`. -/
theorem poolingRightMin_eq_zero_of_not_threshold {c0 : ℝ}
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0)
    (hle : poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r ≤ c0) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne (poolingRightMin_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) (Ne.symm hne)
  linarith [(poolingRightMin_pos_iff hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC_cont hC_sc hC_deriv).mp hpos]

end RightMinProps

section FullBranchProps

variable {s r : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI) (hs : 0 < s) (hr : 0 < r)
  (hC_cont : ContinuousOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
    (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0))
  (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)

include hκI hs hr hC_cont hC_mono hC_sc

/-- Global minimizer dichotomy: every global minimizer on `[-fCheck, fHat]` equals `-fCheck` or
`poolingRightMin`, and any nonnegative global minimizer equals `poolingRightMin` and is `> 0`. -/
theorem poolingGlobalMin_dichotomy {fStar : ℝ}
    (hfStar_mem : fStar ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hfStar_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar) :
    (fStar = -poolingMaxReverse κI δI γ lamI p₀ θ ∨
        fStar = poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) ∧
      (0 ≤ fStar →
        fStar = poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C ∧ 0 < fStar) := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hflex := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hC_contR := hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hnonneg : 0 ≤ fStar →
      fStar = poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C ∧ 0 < fStar := by
    intro hf0
    have heq := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
      hwait_hat hs hr hC_contR hC_sc ⟨hf0, hfStar_mem.2⟩
      (fun _ hx ↦ hfStar_min ⟨(neg_nonpos.mpr hrev.le).trans hx.1, hx.2⟩)
    have hlt_neg := poolingTotalCost_neg_lt_zero (s := s) (r := r) hκT hδI hδT hγ hlamI hlamT
      hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat hκI hs hr hC_mono
    have hle_neg : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C fStar ≤
        poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
          (-poolingMaxReverse κI δI γ lamI p₀ θ) := hfStar_min ⟨le_rfl, by linarith⟩
    exact ⟨heq, lt_of_le_of_ne hf0 fun h0 ↦ by rw [← h0] at hle_neg; linarith⟩
  refine ⟨?_, hnonneg⟩
  rcases le_or_gt fStar 0 with hle | hgt
  · left
    have hstrict := poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
      hlamI_lt hg0 hwait_hat hs hr hC_mono
    by_contra hne
    have hcost_lt := hstrict ⟨le_rfl, (neg_lt_zero.mpr hrev).le⟩ ⟨hfStar_mem.1, hle⟩
      (lt_of_le_of_ne hfStar_mem.1 (Ne.symm hne))
    have hle_neg : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C fStar ≤
        poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
          (-poolingMaxReverse κI δI γ lamI p₀ θ) := hfStar_min ⟨le_rfl, by linarith⟩
    linarith
  · right; exact (hnonneg hgt.le).1

/-- Any positive global minimizer requires `c0 < poolingThresholdLHS`. -/
theorem poolingGlobalMin_pos_imp_threshold {c0 fStar : ℝ}
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0)
    (hfStar_mem : fStar ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hfStar_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar) (hfStar_pos : 0 < fStar) :
    c0 < poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hC_contR := hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hdich := (poolingGlobalMin_dichotomy hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hκI hs hr hC_cont hC_mono hC_sc hfStar_mem hfStar_min).2 hfStar_pos.le
  rw [hdich.1] at hfStar_pos
  exact (poolingRightMin_pos_iff hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
    hs hr hC_contR hC_sc hC_deriv).mp hfStar_pos

/-- When `poolingThresholdLHS ≤ c0`, every global minimizer equals `-fCheck` and is negative. -/
theorem poolingGlobalMin_eq_neg_of_not_threshold {c0 fStar : ℝ}
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0)
    (hle : poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r ≤ c0)
    (hfStar_mem : fStar ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hfStar_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar) :
    fStar = -poolingMaxReverse κI δI γ lamI p₀ θ ∧ fStar < 0 := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hC_contR := hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hdich := poolingGlobalMin_dichotomy hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hκI hs hr hC_cont hC_mono hC_sc hfStar_mem hfStar_min
  rcases hdich.1 with rfl | heq
  · exact ⟨rfl, neg_lt_zero.mpr hrev⟩
  · exfalso
    have hf0 := poolingRightMin_eq_zero_of_not_threshold hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
      hlamI_lt hg0 hwait_hat hs hr hC_contR hC_sc hC_deriv hle
    have hlt_neg := poolingTotalCost_neg_lt_zero (s := s) (r := r) hκT hδI hδT hγ hlamI hlamT
      hp₀ hθ hσ₀ hlamI_lt hg0 hwait_hat hκI hs hr hC_mono
    have hle_neg : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C fStar ≤
        poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
          (-poolingMaxReverse κI δI γ lamI p₀ θ) :=
      hfStar_min ⟨le_rfl, (neg_lt_zero.mpr hrev).le.trans
        (poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0).le⟩
    rw [heq, hf0] at hle_neg; linarith

end FullBranchProps

/-! ### Comparative Statics on the Right Branch (`prop:optimal_pooling` (ii)) -/

/-- `poolingRightMin` is nondecreasing in wasted-offer cost `s` on `(0, ∞)`. -/
theorem poolingRightMin_monoOn_s {r : ℝ} {C : ℝ → ℝ} (hr : 0 < r)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C) :
    MonotoneOn (fun s ↦ poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine min_le_of_strictAntiOn_diff
      (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs₁ hr hC_cont hC_sc)
      (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs₂ hr hC_cont hC_sc)
      (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs₁ hr hC_cont hC_sc)
      (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs₂ hr hC_cont hC_sc)
      fun f₁ hf₁ f₂ hf₂ hf_lt ↦ ?_
    dsimp only; rw [poolingTotalCost_cost_diff_s hf₁.1, poolingTotalCost_cost_diff_s hf₂.1]
    exact mul_lt_mul_of_pos_left (infantWastedCoeff_strictAntiOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ
      hσ₀ hlamI_lt hg0 hwait_hat hσ₁ hf₁ hf₂ hf_lt) (sub_pos.mpr hlt)

/-- `poolingRightMin` is nondecreasing in idle-slot cost `r` on `(0, ∞)`. -/
theorem poolingRightMin_monoOn_r {s : ℝ} {C : ℝ → ℝ} (hs : 0 < s)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C) :
    MonotoneOn (fun r ↦ poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine min_le_of_strictAntiOn_diff
      (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr₁ hC_cont hC_sc)
      (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr₂ hC_cont hC_sc)
      (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr₁ hC_cont hC_sc)
      (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr₂ hC_cont hC_sc)
      fun f₁ hf₁ f₂ hf₂ hf_lt ↦ ?_
    dsimp only; rw [poolingTotalCost_cost_diff_r hf₁.1, poolingTotalCost_cost_diff_r hf₂.1]
    exact mul_lt_mul_of_pos_left (infantIdleCoeff_strictAntiOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ
      hσ₀ hlamI_lt hg0 hwait_hat hf₁ hf₂ hf_lt) (sub_pos.mpr hlt)

private lemma hasDerivAt_poolingTotalCost_interior {f : ℝ}
    (hf : f ∈ Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :
    ∃ B_s > 0, ∃ B_r > 0, ∀ (s r c' : ℝ) (C : ℝ → ℝ), HasDerivAt C c' f →
      HasDerivAt (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C)
        (c' - (s * B_s + r * B_r)) f := by
  have hg_lt := (toddlerWait_finite_on_Icc_of_hat hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
    hlamI_lt hg0 hwait_hat f ⟨hf.1.le, hf.2.le⟩).1
  have hdI := hasDerivAt_poolingAlphaI hδI hγ hlamI hp₀ hθ hlamI_lt hf.1.le
  have hαI_mem : poolingAlphaI κI δI γ lamI p₀ θ f ∈ Set.Ico 0 p₀ := by
    rw [poolingAlphaI_def]
    have hκI_pos := (div_pos hlamI hγ).trans ((div_lt_iff₀ hγ).mpr hlamI_lt)
    exact ⟨alphaStar_nonneg _ _ _ _ _ _, alphaStar_lt_p₀ (by linarith [hf.1]) hδI hγ hlamI hp₀ hθ⟩
  set aI' := (eqCapacityDeriv δI γ lamI p₀ θ (poolingAlphaI κI δI γ lamI p₀ θ f))⁻¹
  have haI'_pos : 0 < aI' := inv_pos.mpr (eqCapacityDeriv_pos hδI hγ hlamI.le hp₀ hθ hαI_mem)
  have hd_g : HasDerivAt (poolingMoveUp κI δI γ lamI p₀ θ σ) (σ * lamI * aI') f := by
    rw [show poolingMoveUp κI δI γ lamI p₀ θ σ =
        fun x ↦ σ * lamI * poolingAlphaI κI δI γ lamI p₀ θ x from
      funext (poolingMoveUp_def κI δI γ lamI p₀ θ σ)]
    exact hdI.const_mul (σ * lamI)
  have hdT : HasDerivAt (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ)
      (-(δT * eqCapacityDeriv δT γ lamT p₀ θ
          (toddlerAlpha κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f)))⁻¹ *
        (σ * lamI * aI')) f := by
    rw [show poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ =
        toddlerAlpha κT δT γ lamT p₀ θ ∘ poolingMoveUp κI δI γ lamI p₀ θ σ from
      funext (poolingAlphaT_def κI κT δI δT γ lamI lamT p₀ θ σ)]
    exact (hasDerivAt_toddlerAlpha_of_lt hδT hγ hlamT hp₀ hθ hg_lt).comp f hd_g
  set aT_g' := -(δT * eqCapacityDeriv δT γ lamT p₀ θ
    (toddlerAlpha κT δT γ lamT p₀ θ (poolingMoveUp κI δI γ lamI p₀ θ σ f)))⁻¹
  have h1_pos := one_add_lamT_toddlerAlphaDeriv_pos hδT hγ hlamT hp₀ hθ hg_lt
  have h1σ_pos : 0 < 1 + σ * lamT * aT_g' := by
    rw [show 1 + σ * lamT * aT_g' = (1 - σ) + σ * (1 + lamT * aT_g') by ring]
    rcases hσ₀.eq_or_lt with rfl | hσ_pos
    · norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hσ₁) (mul_pos hσ_pos h1_pos)
  refine ⟨lamI * aI' * (1 + σ * lamT * aT_g'), mul_pos (mul_pos hlamI haI'_pos) h1σ_pos,
    lamI * aI' / δI + σ * lamI * aI' * (1 + lamT * aT_g') / δT,
    add_pos_of_pos_of_nonneg (div_pos (mul_pos hlamI haI'_pos) hδI)
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hσ₀ hlamI.le) haI'_pos.le) h1_pos.le)
        hδT.le), fun s r c' C hC ↦ ?_⟩
  have hsum : HasDerivAt (fun x ↦ s * (lamI + lamT) + r * (κI + κT) -
        lamI * infantEnrollValue δI δT σ s r * poolingAlphaI κI δI γ lamI p₀ θ x -
        lamT * toddlerEnrollValue δT s r * poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ x + C x)
      (0 - lamI * infantEnrollValue δI δT σ s r * aI' -
        lamT * toddlerEnrollValue δT s r * (aT_g' * (σ * lamI * aI')) + c') f :=
    ((((hasDerivAt_const f (s * (lamI + lamT) + r * (κI + κT))).sub (hdI.const_mul _)).sub
      (hdT.const_mul _)).add hC)
  refine (hsum.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hf.1) fun x hx ↦
    poolingTotalCost_eq_enrollForm_of_nonneg hx.le)).congr_deriv ?_
  rw [infantEnrollValue_def, toddlerEnrollValue_def]; ring

private lemma poolingRightMin_interior_deriv_zero {s r : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)
    {f : ℝ} (hf_oo : f ∈ Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf_eq : f = poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C) {d : ℝ}
    (hderiv : HasDerivAt (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C) d f) : d = 0 :=
  ((hf_eq ▸ poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC_cont hC_sc).isLocalMin (Icc_mem_nhds hf_oo.1 hf_oo.2)).hasDerivAt_eq_zero
    hderiv

/-- Strict interior monotonicity of `poolingRightMin` in `s`: if `s₁ < s₂`, `0 < f₊(s₁) < fHat`,
and `C` is differentiable at `f₊(s₁)`, then `f₊(s₁) < f₊(s₂)`. -/
theorem poolingRightMin_strictMono_s {s₁ s₂ r : ℝ} {C : ℝ → ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hlt : s₁ < s₂) (hr : 0 < r)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)
    (hf₁_pos : 0 < poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C)
    (hf₁_lt : poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C <
      poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)
    (hC_diff : DifferentiableAt ℝ C (poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C)) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C <
      poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₂ r C := by
  let f₁ := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C
  have hle := poolingRightMin_monoOn_s hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hr hC_cont hC_sc hs₁ hs₂ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨B_s, hB_s, B_r, _, hderiv⟩ := hasDerivAt_poolingTotalCost_interior hκT hδI hδT hγ hlamI
    hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat ⟨hf₁_pos, hf₁_lt⟩
  have hz₁ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs₁ hr hC_cont hC_sc ⟨hf₁_pos, hf₁_lt⟩ rfl
    (hderiv s₁ r (deriv C f₁) C hC_diff.hasDerivAt)
  have hz₂ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs₂ hr hC_cont hC_sc ⟨hf₁_pos, hf₁_lt⟩ heq
    (hderiv s₂ r (deriv C f₁) C hC_diff.hasDerivAt)
  nlinarith

/-- Strict interior monotonicity of `poolingRightMin` in `r`: if `r₁ < r₂`, `0 < f₊(r₁) < fHat`,
and `C` is differentiable at `f₊(r₁)`, then `f₊(r₁) < f₊(r₂)`. -/
theorem poolingRightMin_strictMono_r {s r₁ r₂ : ℝ} {C : ℝ → ℝ} (hs : 0 < s) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hlt : r₁ < r₂)
    (hC_cont : ContinuousOn C (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)
    (hf₁_pos : 0 < poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C)
    (hf₁_lt : poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C <
      poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)
    (hC_diff : DifferentiableAt ℝ C (poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C)) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C <
      poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₂ C := by
  let f₁ := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C
  have hle := poolingRightMin_monoOn_r hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hC_cont hC_sc hr₁ hr₂ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨B_s, _, B_r, hB_r, hderiv⟩ := hasDerivAt_poolingTotalCost_interior hκT hδI hδT hγ hlamI
    hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat ⟨hf₁_pos, hf₁_lt⟩
  have hz₁ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs hr₁ hC_cont hC_sc ⟨hf₁_pos, hf₁_lt⟩ rfl
    (hderiv s r₁ (deriv C f₁) C hC_diff.hasDerivAt)
  have hz₂ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs hr₂ hC_cont hC_sc ⟨hf₁_pos, hf₁_lt⟩ heq
    (hderiv s r₂ (deriv C f₁) C hC_diff.hasDerivAt)
  nlinarith

section CostDiffProps

variable {s r : ℝ} {C₁ C₂ : ℝ → ℝ} (hs : 0 < s) (hr : 0 < r)
  (hC₁_cont : ContinuousOn C₁ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC₁_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₁)
  (hC₂_cont : ContinuousOn C₂ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC₂_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₂)

include hs hr hC₁_cont hC₁_sc hC₂_cont hC₂_sc

/-- `poolingRightMin` is nonincreasing when `C₂ - C₁` is nondecreasing on `[0, fHat]`. -/
theorem poolingRightMin_anti_costDiff
    (hdiff : MonotoneOn (fun f ↦ C₂ f - C₁ f)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ ≤
      poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ := by
  refine min_le_of_monotoneOn_diff
    (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
      hs hr hC₁_cont hC₁_sc)
    (poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
      hs hr hC₂_cont hC₂_sc)
    (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
      hs hr hC₁_cont hC₁_sc)
    (fun x hx hxmin ↦ poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
      hg0 hwait_hat hs hr hC₁_cont hC₁_sc hx hxmin)
    (poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
      hs hr hC₂_cont hC₂_sc)
    fun f₁ hf₁ f₂ hf₂ hle ↦ ?_
  dsimp only; rw [poolingTotalCost_diff_C, poolingTotalCost_diff_C]; exact hdiff hf₁ hf₂ hle

/-- Derivative version of `poolingRightMin_anti_costDiff`: if `deriv C₁ f ≤ deriv C₂ f` on
`(0, fHat)`, then `poolingRightMin ... C₂ ≤ poolingRightMin ... C₁`. -/
theorem poolingRightMin_anti_of_deriv_le
    (hC₁_diff : DifferentiableOn ℝ C₁ (Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC₂_diff : DifferentiableOn ℝ C₂ (Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hd : ∀ f ∈ Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ),
      deriv C₁ f ≤ deriv C₂ f) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ ≤
      poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ := by
  let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
  have hdiff : MonotoneOn (fun f ↦ C₂ f - C₁ f) (Set.Icc 0 fHat) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 fHat) (hC₂_cont.sub hC₁_cont)
      (by rw [interior_Icc]; exact hC₂_diff.sub hC₁_diff) fun f hf ↦ ?_
    rw [interior_Icc] at hf
    rw [show (fun f ↦ C₂ f - C₁ f) = C₂ - C₁ from rfl,
      deriv_sub ((hC₂_diff f hf).differentiableAt (isOpen_Ioo.mem_nhds hf))
        ((hC₁_diff f hf).differentiableAt (isOpen_Ioo.mem_nhds hf))]
    exact sub_nonneg.mpr (hd f hf)
  exact poolingRightMin_anti_costDiff hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC₁_cont hC₁_sc hC₂_cont hC₂_sc hdiff

/-- Strict interior anti-monotonicity of `poolingRightMin` in marginal flexibility cost:
if `deriv C₁ < deriv C₂` on `(0, fHat)` and at least one of `f₊(C₁), f₊(C₂)` lies in `(0, fHat)`,
then `f₊(C₂) < f₊(C₁)`. -/
theorem poolingRightMin_strictAnti_costDiff
    (hC₁_diff : DifferentiableOn ℝ C₁ (Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC₂_diff : DifferentiableOn ℝ C₂ (Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hd : ∀ f ∈ Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ),
      deriv C₁ f < deriv C₂ f)
    (hint : (0 < poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ ∧
        poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ <
          poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ∨
      (0 < poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ ∧
        poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ <
          poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) :
    poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ <
      poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ := by
  let f₁ := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁
  have hle := poolingRightMin_anti_of_deriv_le hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hs hr hC₁_cont hC₁_sc hC₂_cont hC₂_sc hC₁_diff hC₂_diff fun f hf ↦ (hd f hf).le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hf₁_oo : f₁ ∈ Set.Ioo 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) :=
    hint.elim id fun h ↦ by dsimp only [f₁]; rw [← heq]; exact h
  obtain ⟨B_s, _, B_r, _, hderiv⟩ := hasDerivAt_poolingTotalCost_interior hκT hδI hδT hγ hlamI
    hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hf₁_oo
  have hd₁ := (hC₁_diff f₁ hf₁_oo).differentiableAt (isOpen_Ioo.mem_nhds hf₁_oo)
  have hd₂ := (hC₂_diff f₁ hf₁_oo).differentiableAt (isOpen_Ioo.mem_nhds hf₁_oo)
  have hz₁ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs hr hC₁_cont hC₁_sc hf₁_oo rfl
    (hderiv s r (deriv C₁ f₁) C₁ hd₁.hasDerivAt)
  have hz₂ := poolingRightMin_interior_deriv_zero hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
    hlamI_lt hg0 hwait_hat hs hr hC₂_cont hC₂_sc hf₁_oo heq.symm
    (hderiv s r (deriv C₂ f₁) C₂ hd₂.hasDerivAt)
  linarith [hd f₁ hf₁_oo]

end CostDiffProps

end RightBranch

end Papers.arxiv_2610_12732
