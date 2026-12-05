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

public import Papers.arxiv_2610_12732.PoolingRightMin

/-!
# Optimal Mixed-Age Classroom Capacity Pooling

Formalizes the global comparative statics and bundled optimal flexible-capacity proposition from
Section 5 and Appendix A.5 of Zhong, Li, and Veeraraghavan
(`arXiv:2610.12732v1`), both over scalar parameters (`prop_optimal_pooling`) and specialized to
the domain structure `MixedAgeCenter` (`prop_optimal_pooling_center`).

## Main declarations

* **Global-optimum comparative statics (`prop:optimal_pooling` (ii))**:
  `poolingGlobalMin_mono_of_pos`, `poolingGlobalMin_anti_costDiff_of_both_pos`,
  `exists_poolingGlobalMin_anti_costDiff_of_pos`, and `poolingGlobalMin_anti_costDiff_of_pos`.
* **Bundled optimal pooling propositions (`prop:optimal_pooling`)**:
  `prop_optimal_pooling` and `prop_optimal_pooling_center`.

## Source correspondence

* `sec5-pooling.tex` and `A5-pooling.tex`:
  `\eqref{eq:pooling_objective}`, `\eqref{eq:TC-alt}`, `\eqref{eq:pooling_threshold}`, and
  `\label{prop:optimal_pooling}`.

## Formalization Notes

* `\label{prop:optimal_pooling}` (ii) (`sec5-pooling.tex`): states that when a global optimum `f*`
  is positive, `f*` is nondecreasing in `s` and `r` and nonincreasing in `C'`. As `A5-pooling.tex`
  shows, monotonicity holds unconditionally for the right-branch minimizer `f_+`
  (`poolingRightMin`), whereas increasing `r` or `s` can reduce total cost at `-fCheck` more than
  at `f_+` and cause the global minimizer `f*` to jump down to `-fCheck`, and in a boundary tie
  between `-fCheck` and `f_+` a weak change in `C` need not rule out `-fCheck`. Here we prove the
  sharp statements for `poolingRightMin` and for global minimizers conditioned on remaining on the
  positive branch (or under strict improvement over `-fCheck`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

private lemma isMinOn_right_of_full {F : ℝ → ℝ} {a b f : ℝ} (ha : a ≤ 0)
    (hmin : IsMinOn F (Set.Icc a b) f) : IsMinOn F (Set.Icc 0 b) f :=
  fun _ hx ↦ hmin ⟨ha.trans hx.1, hx.2⟩

/-! ### Global Comparative Statics on Positive Optima -/

section GlobalStatics

variable {κI κT δI δT γ lamI lamT p₀ θ σ : ℝ}
variable (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ) (hlamI : 0 < lamI)
  (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
  (hlamI_lt : lamI < κI * γ) (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
  (hwait_hat : toddlerExpectedWait κT δT γ lamT
    (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤)

include hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat

/-- Positive global minimizers are nondecreasing when `s₁ ≤ s₂` and `r₁ ≤ r₂`. -/
theorem poolingGlobalMin_mono_of_pos {s₁ s₂ r₁ r₂ fStar₁ fStar₂ : ℝ} {C : ℝ → ℝ} (hκI : 0 < κI)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs_le : s₁ ≤ s₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr_le : r₁ ≤ r₂) (hC_cont : ContinuousOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)
    (hf₁_mem : fStar₁ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf₁_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₁ r₁ C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₁) (hf₁_pos : 0 < fStar₁)
    (hf₂_mem : fStar₂ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf₂_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₂ r₂ C)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₂) (hf₂_pos : 0 < fStar₂) :
    fStar₁ ≤ fStar₂ := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hC_contR := hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have heq₁ := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs₁ hr₁ hC_contR hC_sc ⟨hf₁_pos.le, hf₁_mem.2⟩
    (isMinOn_right_of_full (neg_nonpos.mpr hrev.le) hf₁_min)
  have heq₂ := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs₂ hr₂ hC_contR hC_sc ⟨hf₂_pos.le, hf₂_mem.2⟩
    (isMinOn_right_of_full (neg_nonpos.mpr hrev.le) hf₂_min)
  rw [heq₁, heq₂]
  exact (poolingRightMin_monoOn_s hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
      hwait_hat hr₁ hC_contR hC_sc hs₁ hs₂ hs_le).trans
    (poolingRightMin_monoOn_r hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
      hwait_hat hs₂ hC_contR hC_sc hr₁ hr₂ hr_le)

/-- Any pair of positive global minimizers under `C₁, C₂` with `MonotoneOn (C₂ - C₁) [0, fHat]`
satisfies `fStar₂ ≤ fStar₁`. -/
theorem poolingGlobalMin_anti_costDiff_of_both_pos {s r fStar₁ fStar₂ : ℝ} {C₁ C₂ : ℝ → ℝ}
    (hκI : 0 < κI) (hs : 0 < s) (hr : 0 < r)
    (hC₁_cont : ContinuousOn C₁ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC₁_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₁)
    (hC₂_cont : ContinuousOn C₂ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC₂_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₂)
    (hdiff : MonotoneOn (fun f ↦ C₂ f - C₁ f)
      (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hf₁_mem : fStar₁ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf₁_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₁) (hf₁_pos : 0 < fStar₁)
    (hf₂_mem : fStar₂ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf₂_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₂) (hf₂_pos : 0 < fStar₂) :
    fStar₂ ≤ fStar₁ := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have heq₁ := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC₁_cont hC₁_sc ⟨hf₁_pos.le, hf₁_mem.2⟩
    (isMinOn_right_of_full (neg_nonpos.mpr hrev.le) hf₁_min)
  have heq₂ := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC₂_cont hC₂_sc ⟨hf₂_pos.le, hf₂_mem.2⟩
    (isMinOn_right_of_full (neg_nonpos.mpr hrev.le) hf₂_min)
  rw [heq₁, heq₂]
  exact poolingRightMin_anti_costDiff hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC₁_cont hC₁_sc hC₂_cont hC₂_sc hdiff

section GlobalCostDiff

variable {s r fStar₂ : ℝ} {C₁ C₂ : ℝ → ℝ} (hκI : 0 < κI) (hs : 0 < s) (hr : 0 < r)
  (hC₁_cont : ContinuousOn C₁ (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
    (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC₁_mono : MonotoneOn C₁ (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ) 0))
  (hC₁_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₁)
  (hC₂_cont : ContinuousOn C₂ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hC₂_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C₂)
  (hdiff : MonotoneOn (fun f ↦ C₂ f - C₁ f)
    (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
  (hf₂_mem : fStar₂ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
    (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
  (hf₂_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂)
    (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₂) (hf₂_pos : 0 < fStar₂)

include hκI hs hr hC₁_cont hC₁_mono hC₁_sc hC₂_cont hC₂_sc hdiff hf₂_mem hf₂_min hf₂_pos

/-- When `C₂ - C₁` is nondecreasing on `[-fCheck, fHat]` and a positive global minimizer `fStar₂`
exists under `C₂`, `poolingRightMin ... C₁` is a positive global minimizer under `C₁` with
`fStar₂ ≤ poolingRightMin ... C₁`. -/
theorem exists_poolingGlobalMin_anti_costDiff_of_pos :
    let f₁ := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₁
    f₁ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ) ∧
      IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁)
        (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
          (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) f₁ ∧
      0 < f₁ ∧ fStar₂ ≤ f₁ := by
  intro f₁
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hC₁_contR := hC₁_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hf₁_memR := poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hs hr hC₁_contR hC₁_sc
  have hf₁_minR := poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hs hr hC₁_contR hC₁_sc
  have heq₂ := poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
    hwait_hat hs hr hC₂_cont hC₂_sc ⟨hf₂_pos.le, hf₂_mem.2⟩
    (isMinOn_right_of_full (neg_nonpos.mpr hrev.le) hf₂_min)
  have hf₂_le_f₁ : fStar₂ ≤ f₁ := heq₂ ▸ poolingRightMin_anti_costDiff hκT hδI hδT hγ hlamI hlamT
    hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr hC₁_contR hC₁_sc hC₂_cont hC₂_sc
    (hdiff.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl))
  have hf₁_le_neg := poolingTotalCost_sub_neg_le_of_costDiff hκI hκT hδI hδT hγ hlamI hlamT hp₀ hθ
    hσ₀ hlamI_lt hg0 (hf₁_minR ⟨hf₂_pos.le, hf₂_mem.2⟩) hf₂_min hf₂_mem hf₂_pos hdiff
  refine ⟨⟨(neg_lt_zero.mpr hrev).le.trans hf₁_memR.1, hf₁_memR.2⟩, fun f hf ↦ ?_,
    hf₂_pos.trans_le hf₂_le_f₁, hf₂_le_f₁⟩
  rcases le_or_gt f 0 with hle | hgt
  · exact hf₁_le_neg.trans ((poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ
      hσ₀ hlamI_lt hg0 hwait_hat hs hr hC₁_mono).monotoneOn
      ⟨le_rfl, (neg_lt_zero.mpr hrev).le⟩ ⟨hf.1, hle⟩ hf.1)
  · exact hf₁_minR ⟨hgt.le, hf.2⟩

/-- If `C₂ - C₁` is nondecreasing on `[-fCheck, fHat]`, `fStar₂ > 0` is a global minimizer under
`C₂`, and either `fStar₂` strictly beats `-fCheck` under `C₂` or `C₂ - C₁` strictly increases from
`-fCheck` to `fStar₂`, then every global minimizer `fStar₁` under `C₁` is positive and satisfies
`fStar₂ ≤ fStar₁`. -/
theorem poolingGlobalMin_anti_costDiff_of_pos {fStar₁ : ℝ}
    (hstrict : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ fStar₂ <
        poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂
          (-poolingMaxReverse κI δI γ lamI p₀ θ) ∨
      C₂ (-poolingMaxReverse κI δI γ lamI p₀ θ) - C₁ (-poolingMaxReverse κI δI γ lamI p₀ θ) <
        C₂ fStar₂ - C₁ fStar₂)
    (hf₁_mem : fStar₁ ∈ Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
    (hf₁_min : IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁)
      (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) fStar₁) :
    0 < fStar₁ ∧ fStar₂ ≤ fStar₁ := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hflex := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hC₁_contR := hC₁_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hdich₁ := (poolingGlobalMin_dichotomy hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt
    hg0 hwait_hat hκI hs hr hC₁_cont hC₁_mono hC₁_sc hf₁_mem hf₁_min).1
  have hf₁_pos : 0 < fStar₁ := by
    rcases hdich₁ with rfl | heq
    · exfalso
      have h1 : poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁
            (-poolingMaxReverse κI δI γ lamI p₀ θ) ≤
          poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₁ fStar₂ := hf₁_min hf₂_mem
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
      rcases hstrict with hlt | hlt <;> linarith
    · rw [heq]
      exact (exists_poolingGlobalMin_anti_costDiff_of_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ
        hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hκI hs hr hC₁_cont hC₁_mono hC₁_sc hC₂_cont hC₂_sc hdiff
        hf₂_mem hf₂_min hf₂_pos).2.2.1
  exact ⟨hf₁_pos, poolingGlobalMin_anti_costDiff_of_both_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ
    hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hκI hs hr hC₁_contR hC₁_sc hC₂_cont hC₂_sc
    (hdiff.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)) hf₁_mem hf₁_min hf₁_pos
    hf₂_mem hf₂_min hf₂_pos⟩

end GlobalCostDiff

end GlobalStatics

/-! ### Bundled Optimal Pooling Propositions (`prop:optimal_pooling`) -/

/-- **Optimal Number of Flexible Slots**:
branch monotonicity and convexity, existence and dichotomy of global optima, marginal benefit-cost
threshold at `f = 0`, and repaired comparative statics in `s`, `r`, and `C'`. -/
theorem prop_optimal_pooling {κI κT δI δT γ lamI lamT p₀ θ σ s r c0 : ℝ} {C : ℝ → ℝ}
    (hκI : 0 < κI) (hκT : 0 < κT) (hδI : 0 < δI) (hδT : 0 < δT) (hγ : 0 < γ)
    (hlamI : 0 < lamI) (hlamT : 0 < lamT) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hlamI_lt : lamI < κI * γ)
    (hg0 : infantGrad κI δI γ lamI p₀ θ σ < κT * δT)
    (hwait_hat : toddlerExpectedWait κT δT γ lamT
      (poolingMoveUp κI δI γ lamI p₀ θ σ (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ))
      (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ
        (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) < ⊤)
    (hs : 0 < s) (hr : 0 < r)
    (hC_cont : ContinuousOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_mono : MonotoneOn C (Set.Icc (-poolingMaxReverse κI δI γ lamI p₀ θ)
      (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)))
    (hC_sc : StrictConvexOn ℝ (Set.Icc 0 (poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ)) C)
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0) :
    let fCheck := poolingMaxReverse κI δI γ lamI p₀ θ
    let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
    let TC := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C
    let fPlus := poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C
    (0 < fCheck ∧ 0 < fHat) ∧ StrictMonoOn TC (Set.Icc (-fCheck) 0) ∧
      StrictConvexOn ℝ (Set.Icc 0 fHat) TC ∧
      (fPlus ∈ Set.Icc 0 fHat ∧ IsMinOn TC (Set.Icc 0 fHat) fPlus ∧
        (∀ f ∈ Set.Icc 0 fHat, IsMinOn TC (Set.Icc 0 fHat) f → f = fPlus)) ∧
      (∃ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar) ∧
      (∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
        (fStar = -fCheck ∨ fStar = fPlus) ∧ (0 ≤ fStar → fStar = fPlus ∧ 0 < fStar)) ∧
      ((0 < fPlus ↔ c0 < poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r) ∧
        (∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
          0 < fStar → c0 < poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r) ∧
        (poolingThresholdLHS κI κT δI δT γ lamI lamT p₀ θ σ s r ≤ c0 →
          ∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
            fStar = -fCheck ∧ fStar < 0)) ∧
      (MonotoneOn (fun s' ↦ poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s' r C) (Set.Ioi 0) ∧
        MonotoneOn (fun r' ↦ poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r' C) (Set.Ioi 0) ∧
        (∀ C₂, ContinuousOn C₂ (Set.Icc 0 fHat) → StrictConvexOn ℝ (Set.Icc 0 fHat) C₂ →
          MonotoneOn (fun f ↦ C₂ f - C f) (Set.Icc 0 fHat) →
          poolingRightMin κI κT δI δT γ lamI lamT p₀ θ σ s r C₂ ≤ fPlus) ∧
        (∀ s₁ ∈ Set.Ioi 0, ∀ s₂ ∈ Set.Ioi 0, s₁ ≤ s₂ →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C)
              (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₂ r C)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₁ ≤ f₂) ∧
        (∀ r₁ ∈ Set.Ioi 0, ∀ r₂ ∈ Set.Ioi 0, r₁ ≤ r₂ →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C)
              (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₂ C)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₁ ≤ f₂) ∧
        (∀ C₂, ContinuousOn C₂ (Set.Icc 0 fHat) → StrictConvexOn ℝ (Set.Icc 0 fHat) C₂ →
          MonotoneOn (fun f ↦ C₂ f - C f) (Set.Icc 0 fHat) →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r C₂)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₂ ≤ f₁)) := by
  have hrev := poolingMaxReverse_pos hκI hδI hγ hlamI hp₀ hθ
  have hflex := poolingMaxFlex_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
  have hC_contR := hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev.le) le_rfl)
  have hC_monoL := hC_mono.mono (Set.Icc_subset_Icc le_rfl hflex.le)
  refine ⟨⟨hrev, hflex⟩,
    poolingTotalCost_strictMonoOn_neg hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
      hwait_hat hs hr hC_monoL,
    poolingTotalCost_strictConvexOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0
      hwait_hat hσ₁ hs hr hC_sc,
    ⟨poolingRightMin_mem_Icc hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr hC_contR hC_sc,
      poolingRightMin_isMinOn hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr hC_contR hC_sc,
      fun _ hf_mem hf_min ↦ poolingRightMin_unique hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
        hlamI_lt hg0 hwait_hat hs hr hC_contR hC_sc hf_mem hf_min⟩,
    exists_poolingGlobalMin hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hlamI_lt hg0 hκI hC_cont,
    fun _ hf_mem hf_min ↦ poolingGlobalMin_dichotomy hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀
      hσ₁ hlamI_lt hg0 hwait_hat hκI hs hr hC_cont hC_monoL hC_sc hf_mem hf_min,
    ⟨poolingRightMin_pos_iff hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hr hC_contR hC_sc hC_deriv,
      fun _ hf_mem hf_min hf_pos ↦ poolingGlobalMin_pos_imp_threshold hκT hδI hδT hγ hlamI
        hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hκI hs hr hC_cont hC_monoL hC_sc hC_deriv
        hf_mem hf_min hf_pos,
      fun hle _ hf_mem hf_min ↦ poolingGlobalMin_eq_neg_of_not_threshold hκT hδI hδT hγ hlamI
        hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hκI hs hr hC_cont hC_monoL hC_sc hC_deriv hle
        hf_mem hf_min⟩,
    ⟨poolingRightMin_monoOn_s hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hr hC_contR hC_sc,
      poolingRightMin_monoOn_r hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat
        hs hC_contR hC_sc,
      fun _ hC₂_cont hC₂_sc hdiff ↦ poolingRightMin_anti_costDiff hκT hδI hδT hγ hlamI hlamT
        hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr hC_contR hC_sc hC₂_cont hC₂_sc hdiff,
      fun _ hs₁ _ hs₂ hs_le _ hf₁_mem hf₁_min _ hf₂_mem hf₂_min hf₁_pos hf₂_pos ↦
        poolingGlobalMin_mono_of_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
          hwait_hat hκI hs₁ hs₂ hs_le hr hr le_rfl hC_cont hC_sc hf₁_mem hf₁_min hf₁_pos hf₂_mem
          hf₂_min hf₂_pos,
      fun _ hr₁ _ hr₂ hr_le _ hf₁_mem hf₁_min _ hf₂_mem hf₂_min hf₁_pos hf₂_pos ↦
        poolingGlobalMin_mono_of_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁ hlamI_lt hg0
          hwait_hat hκI hs hs le_rfl hr₁ hr₂ hr_le hC_cont hC_sc hf₁_mem hf₁_min hf₁_pos hf₂_mem
          hf₂_min hf₂_pos,
      fun _ hC₂_cont hC₂_sc hdiff _ hf₁_mem hf₁_min _ hf₂_mem hf₂_min hf₁_pos hf₂_pos ↦
        poolingGlobalMin_anti_costDiff_of_both_pos hκT hδI hδT hγ hlamI hlamT hp₀ hθ hσ₀ hσ₁
          hlamI_lt hg0 hwait_hat hκI hs hr hC_contR hC_sc hC₂_cont hC₂_sc hdiff hf₁_mem hf₁_min
          hf₁_pos hf₂_mem hf₂_min hf₂_pos⟩⟩

/-- `MixedAgeCenter` specialization of `prop_optimal_pooling`. -/
theorem prop_optimal_pooling_center (m : MixedAgeCenter) {c0 : ℝ} {C : ℝ → ℝ}
    (hKI : 0 < m.infantSlots) (hKT : 0 < m.toddlerSlots)
    (hδI : 0 < m.infantDepartureRate) (hδT : 0 < m.toddlerDepartureRate)
    (hγ : 0 < m.offerRate) (hlamI : 0 < m.infantArrivalRate)
    (hlamT : 0 < m.toddlerArrivalRate) (hp₀ : 0 < m.initAcceptProb)
    (hθ : 0 < m.impatienceRate) (hσ₀ : 0 ≤ m.retentionProb) (hσ₁ : m.retentionProb ≤ 1)
    (hlamI_lt : m.infantArrivalRate < (m.infantSlots : ℝ) * m.offerRate)
    (hg0 : infantGrad (m.infantSlots : ℝ) m.infantDepartureRate m.offerRate
      m.infantArrivalRate m.initAcceptProb m.impatienceRate m.retentionProb <
        (m.toddlerSlots : ℝ) * m.toddlerDepartureRate)
    (hwait_hat : toddlerExpectedWait (m.toddlerSlots : ℝ) m.toddlerDepartureRate m.offerRate
      m.toddlerArrivalRate
      (poolingMoveUp (m.infantSlots : ℝ) m.infantDepartureRate m.offerRate
        m.infantArrivalRate m.initAcceptProb m.impatienceRate m.retentionProb
        (poolingMaxFlex (m.infantSlots : ℝ) (m.toddlerSlots : ℝ) m.infantDepartureRate
          m.toddlerDepartureRate m.offerRate m.infantArrivalRate m.toddlerArrivalRate
          m.initAcceptProb m.impatienceRate m.retentionProb))
      (poolingAlphaT (m.infantSlots : ℝ) (m.toddlerSlots : ℝ) m.infantDepartureRate
        m.toddlerDepartureRate m.offerRate m.infantArrivalRate m.toddlerArrivalRate
        m.initAcceptProb m.impatienceRate m.retentionProb
        (poolingMaxFlex (m.infantSlots : ℝ) (m.toddlerSlots : ℝ) m.infantDepartureRate
          m.toddlerDepartureRate m.offerRate m.infantArrivalRate m.toddlerArrivalRate
          m.initAcceptProb m.impatienceRate m.retentionProb)) < ⊤)
    (hs : 0 < m.offerCost) (hr : 0 < m.idleCost)
    (hC_cont : ContinuousOn C
      (Set.Icc (-poolingMaxReverse (m.infantSlots : ℝ) m.infantDepartureRate m.offerRate
          m.infantArrivalRate m.initAcceptProb m.impatienceRate)
        (poolingMaxFlex (m.infantSlots : ℝ) (m.toddlerSlots : ℝ) m.infantDepartureRate
          m.toddlerDepartureRate m.offerRate m.infantArrivalRate m.toddlerArrivalRate
          m.initAcceptProb m.impatienceRate m.retentionProb)))
    (hC_mono : MonotoneOn C
      (Set.Icc (-poolingMaxReverse (m.infantSlots : ℝ) m.infantDepartureRate m.offerRate
          m.infantArrivalRate m.initAcceptProb m.impatienceRate)
        (poolingMaxFlex (m.infantSlots : ℝ) (m.toddlerSlots : ℝ) m.infantDepartureRate
          m.toddlerDepartureRate m.offerRate m.infantArrivalRate m.toddlerArrivalRate
          m.initAcceptProb m.impatienceRate m.retentionProb)))
    (hC_sc : StrictConvexOn ℝ
      (Set.Icc 0 (poolingMaxFlex (m.infantSlots : ℝ) (m.toddlerSlots : ℝ)
        m.infantDepartureRate m.toddlerDepartureRate m.offerRate m.infantArrivalRate
        m.toddlerArrivalRate m.initAcceptProb m.impatienceRate m.retentionProb)) C)
    (hC_deriv : HasDerivWithinAt C c0 (Set.Ici 0) 0) :
    let K_I : ℝ := m.infantSlots; let K_T : ℝ := m.toddlerSlots
    let δI := m.infantDepartureRate; let δT := m.toddlerDepartureRate; let γ := m.offerRate
    let lamI := m.infantArrivalRate; let lamT := m.toddlerArrivalRate; let p₀ := m.initAcceptProb
    let θ := m.impatienceRate; let σ := m.retentionProb
    let s := m.offerCost; let r := m.idleCost
    let fCheck := poolingMaxReverse K_I δI γ lamI p₀ θ
    let fHat := poolingMaxFlex K_I K_T δI δT γ lamI lamT p₀ θ σ
    let TC := poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s r C
    let fPlus := poolingRightMin K_I K_T δI δT γ lamI lamT p₀ θ σ s r C
    (0 < fCheck ∧ 0 < fHat) ∧ StrictMonoOn TC (Set.Icc (-fCheck) 0) ∧
      StrictConvexOn ℝ (Set.Icc 0 fHat) TC ∧
      (fPlus ∈ Set.Icc 0 fHat ∧ IsMinOn TC (Set.Icc 0 fHat) fPlus ∧
        (∀ f ∈ Set.Icc 0 fHat, IsMinOn TC (Set.Icc 0 fHat) f → f = fPlus)) ∧
      (∃ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar) ∧
      (∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
        (fStar = -fCheck ∨ fStar = fPlus) ∧ (0 ≤ fStar → fStar = fPlus ∧ 0 < fStar)) ∧
      ((0 < fPlus ↔ c0 < poolingThresholdLHS K_I K_T δI δT γ lamI lamT p₀ θ σ s r) ∧
        (∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
          0 < fStar → c0 < poolingThresholdLHS K_I K_T δI δT γ lamI lamT p₀ θ σ s r) ∧
        (poolingThresholdLHS K_I K_T δI δT γ lamI lamT p₀ θ σ s r ≤ c0 →
          ∀ fStar ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) fStar →
            fStar = -fCheck ∧ fStar < 0)) ∧
      (MonotoneOn (fun s' ↦ poolingRightMin K_I K_T δI δT γ lamI lamT p₀ θ σ s' r C) (Set.Ioi 0) ∧
        MonotoneOn (fun r' ↦ poolingRightMin K_I K_T δI δT γ lamI lamT p₀ θ σ s r' C)
          (Set.Ioi 0) ∧
        (∀ C₂, ContinuousOn C₂ (Set.Icc 0 fHat) → StrictConvexOn ℝ (Set.Icc 0 fHat) C₂ →
          MonotoneOn (fun f ↦ C₂ f - C f) (Set.Icc 0 fHat) →
          poolingRightMin K_I K_T δI δT γ lamI lamT p₀ θ σ s r C₂ ≤ fPlus) ∧
        (∀ s₁ ∈ Set.Ioi 0, ∀ s₂ ∈ Set.Ioi 0, s₁ ≤ s₂ →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s₁ r C)
              (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s₂ r C)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₁ ≤ f₂) ∧
        (∀ r₁ ∈ Set.Ioi 0, ∀ r₂ ∈ Set.Ioi 0, r₁ ≤ r₂ →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s r₁ C)
              (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s r₂ C)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₁ ≤ f₂) ∧
        (∀ C₂, ContinuousOn C₂ (Set.Icc 0 fHat) → StrictConvexOn ℝ (Set.Icc 0 fHat) C₂ →
          MonotoneOn (fun f ↦ C₂ f - C f) (Set.Icc 0 fHat) →
          ∀ f₁ ∈ Set.Icc (-fCheck) fHat, IsMinOn TC (Set.Icc (-fCheck) fHat) f₁ →
          ∀ f₂ ∈ Set.Icc (-fCheck) fHat,
            IsMinOn (poolingTotalCost K_I K_T δI δT γ lamI lamT p₀ θ σ s r C₂)
              (Set.Icc (-fCheck) fHat) f₂ →
          0 < f₁ → 0 < f₂ → f₂ ≤ f₁)) :=
  prop_optimal_pooling (Nat.cast_pos.mpr hKI) (Nat.cast_pos.mpr hKT) hδI hδT hγ hlamI hlamT hp₀
    hθ hσ₀ hσ₁ hlamI_lt hg0 hwait_hat hs hr hC_cont hC_mono hC_sc hC_deriv

end Papers.arxiv_2610_12732
