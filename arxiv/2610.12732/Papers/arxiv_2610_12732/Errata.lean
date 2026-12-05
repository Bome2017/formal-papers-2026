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

public import Papers.arxiv_2610_12732.PoolingOptimal

import Mathlib.Analysis.Convex.Deriv

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2610.12732v1`

Formalizes concrete positive-parameter counterexamples witnessing the two compiled-source
statement discrepancies in Section 5 of Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`).

## Main declarations

* `erratum_lemma_transition_not_strictAntiOn`: refutes `StrictAntiOn` of `toddlerAlpha` on
  `[0, κ_T * δ_T]`.
* `erratumFlexCost`, `erratumFlexCost_def`, `erratumFlexCost_apply`, `erratumFlexCost_zero`:
  smooth strictly increasing, strictly convex quadratic flexibility cost
  `C(f) = (2 * f + f ^ 2 / 2) / 100` with `C(0) = 0` and `C'(0) = 1 / 50`.
* `erratum_prop_optimal_pooling_r_sign_flip` and `erratum_prop_optimal_pooling_s_sign_flip`:
  positive global minimizer `f*` flips to `-fCheck < 0` when `r` or `s` increases under
  interior retention `σ = 1 / 100 ∈ (0, 1)`.

## Source correspondence

* `sec5-pooling.tex` (`arXiv:2610.12732v1`):
  `\label{lemma:transition}` (ii) and `\label{prop:optimal_pooling}` (ii).

## Formalization Notes

* `\label{lemma:transition}` (ii): `toddlerAlpha` is `0` on `[max 0 g_c, κ_T * δ_T]`.
* `\label{prop:optimal_pooling}` (ii): increasing `r` or `s` can lower total cost at `-fCheck`
  more than on `[0, fHat]`, causing a positive global minimizer `f*` to jump to `-fCheck < 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

/-! ### Counterexample 1: `toddlerAlpha` Not Strictly Antitone on `[0, κ_T * δ_T]` -/

/-- Counterexample to strict decrease of `toddlerAlpha` on `[0, κ_T * δ_T]`: at strictly positive
parameters, `toddlerAlpha` vanishes at two distinct feasible move-up rates `g₁ < g₂`. -/
theorem erratum_lemma_transition_not_strictAntiOn :
    let κT : ℝ := 20; let δT : ℝ := 1 / 18; let γ : ℝ := 4; let lamT : ℝ := 1 / 2
    let p₀ : ℝ := 19 / 50; let θ : ℝ := 3 / 40; let g₁ : ℝ := 221 / 200; let g₂ : ℝ := 111 / 100
    (0 < κT ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamT ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < θ) ∧
      g₁ ∈ Set.Icc 0 (κT * δT) ∧ g₂ ∈ Set.Icc 0 (κT * δT) ∧ g₁ < g₂ ∧
      toddlerAlpha κT δT γ lamT p₀ θ g₁ = 0 ∧ toddlerAlpha κT δT γ lamT p₀ θ g₂ = 0 ∧
      ¬ StrictAntiOn (toddlerAlpha κT δT γ lamT p₀ θ) (Set.Icc 0 (κT * δT)) := by
  dsimp only
  have h1 : toddlerAlpha 20 (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) (221 / 200) = 0 :=
    toddlerAlpha_eq_zero_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [toddlerCriticalGrad_def]; norm_num) (by norm_num)
  have h2 : toddlerAlpha 20 (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) (111 / 100) = 0 :=
    toddlerAlpha_eq_zero_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [toddlerCriticalGrad_def]; norm_num) (by norm_num)
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    h1, h2, fun hanti ↦ ?_⟩
  linarith [hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (221 / 200 : ℝ) < 111 / 100)]

/-! ### Counterexample 2: Sign Flip of Global Optimal Pooling in `r` and `s` -/

/-- Smooth quadratic flexibility cost `C(f) = (2 * f + f ^ 2 / 2) / 100`, satisfying
`C(0) = 0`, `C'(f) = (2 + f) / 100 > 0` on `[-1, ∞)`, and `C''(f) = 1 / 100 > 0` everywhere. -/
def erratumFlexCost (f : ℝ) : ℝ := (2 * f + f ^ 2 / 2) / 100

/-- Unapplied equation for `erratumFlexCost`. -/
theorem erratumFlexCost_def :
    erratumFlexCost = fun f ↦ (2 * f + f ^ 2 / 2) / 100 := funext fun _ ↦ rfl

@[simp, grind =] theorem erratumFlexCost_apply (f : ℝ) :
    erratumFlexCost f = (2 * f + f ^ 2 / 2) / 100 := by rfl

/-- `erratumFlexCost` vanishes at `0`. -/
theorem erratumFlexCost_zero : erratumFlexCost 0 = 0 := by simp [erratumFlexCost_apply]

private lemma erratumFlexCost_continuous : Continuous erratumFlexCost := by
  rw [erratumFlexCost_def]; fun_prop

private lemma erratumFlexCost_strictMonoOn_Ici :
    StrictMonoOn erratumFlexCost (Set.Ici (-1)) := fun x hx y _ hxy ↦ by
  rw [Set.mem_Ici] at hx
  rw [erratumFlexCost_apply, erratumFlexCost_apply]
  linarith [mul_pos (sub_pos.mpr hxy) (show 0 < 2 + (x + y) / 2 by linarith)]

private lemma erratumFlexCost_hasDerivAt (x : ℝ) :
    HasDerivAt erratumFlexCost ((2 + x) / 100) x := by
  have hpow : HasDerivAt (fun f : ℝ ↦ f ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
      (hasDerivAt_id' x).fun_pow 2
  have hlin : HasDerivAt (fun f : ℝ ↦ 2 * f) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hcomb : HasDerivAt erratumFlexCost ((2 + 2 * x / 2) / 100) x := by
    rw [erratumFlexCost_def]
    exact (hlin.fun_add (hpow.div_const 2)).div_const 100
  convert hcomb using 1; ring

private lemma erratumFlexCost_strictConvexOn_univ :
    StrictConvexOn ℝ Set.univ erratumFlexCost := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    erratumFlexCost_continuous.continuousOn ?_
  rw [interior_univ]
  exact (show StrictMonoOn (fun x : ℝ ↦ (2 + x) / 100) Set.univ from
    fun _ _ _ _ hlt ↦ by linarith).congr fun x _ ↦ (erratumFlexCost_hasDerivAt x).deriv.symm

private lemma erratumFlexCost_hasDerivWithinAt_zero :
    HasDerivWithinAt erratumFlexCost (1 / 50) (Set.Ici 0) 0 := by
  have h0 : ((2 + (0 : ℝ)) / 100 : ℝ) = 1 / 50 := by norm_num
  exact (h0 ▸ erratumFlexCost_hasDerivAt 0).hasDerivWithinAt

/-! #### Rational Monotonicity Bounds and Sign-Flip Infrastructure for `σ = 1 / 100` -/

private lemma alphaStar_gt_of_eqCapacity {κ δ γ lam p₀ θ a : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (ha₀ : 0 ≤ a) (ha₁ : a < p₀) (hlt : eqCapacity δ γ lam p₀ θ a < κ) :
    a < alphaStar κ δ γ lam p₀ θ := by
  have hcap_ge : lam / γ ≤ eqCapacity δ γ lam p₀ θ a := by
    rw [div_eq_mul_inv, ← eqCapacity_zero δ γ lam p₀ θ]
    exact (eqCapacity_strictMonoOn hδ hγ hlam.le hp₀ hθ).monotoneOn ⟨le_rfl, hp₀⟩ ⟨ha₀, ha₁⟩ ha₀
  rw [← (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hcap_ge ⟨ha₀, ha₁⟩).mpr rfl]
  exact alphaStar_strictMonoOn_capacity hδ hγ hlam hp₀ hθ hcap_ge (hcap_ge.trans hlt.le) hlt

private lemma alphaStar_lt_of_eqCapacity {κ δ γ lam p₀ θ a : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hκ : lam / γ ≤ κ) (ha₀ : 0 ≤ a) (ha₁ : a < p₀) (hlt : κ < eqCapacity δ γ lam p₀ θ a) :
    alphaStar κ δ γ lam p₀ θ < a := by
  rw [← (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ (hκ.trans hlt.le) ⟨ha₀, ha₁⟩).mpr rfl]
  exact alphaStar_strictMonoOn_capacity hδ hγ hlam hp₀ hθ hκ (hκ.trans hlt.le) hlt

private lemma alphaStar_1_10_bounds :
    2 / 25 < alphaStar 1 10 1 (4 / 5) (1 / 2) 1 ∧
      alphaStar 1 10 1 (4 / 5) (1 / 2) 1 < 81 / 1000 :=
  ⟨alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num),
    alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)⟩

private lemma alphaStar_1_tenth_bounds :
    19 / 1000 < alphaStar 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 ∧
      alphaStar 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 < 1 / 50 :=
  ⟨alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num),
    alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)⟩

private lemma four_fifths_lt_maxFlex {δI δT : ℝ} (hδI : 0 < δI) (hδT : 0 < δT)
    (hg0 : infantGrad 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) < 1 * δT)
    (hg_45 : poolingMoveUp 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) ≤ 1 * δT)
    (hlend_45 : poolingLendable 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) < 1) :
    4 / 5 < poolingMaxFlex 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) := by
  set fHat := poolingMaxFlex 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100)
  have hfHat_pos : 0 < fHat := poolingMaxFlex_pos (by norm_num) hδI hδT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0
  have hlend_hat : poolingLendable 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) fHat = 1 :=
    poolingMaxFlex_lendable_eq (by norm_num) hδI hδT (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0
  have hmove_mono := poolingMoveUp_monotoneOn (κI := 1) (δI := δI) (γ := 1) (lamI := 4 / 5)
    (p₀ := 1 / 2) (θ := 1) (σ := 1 / 100) hδI (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hlend_hat; linarith
  · have hm := hmove_mono hfHat_pos.le (by norm_num : (0 : ℝ) ≤ 4 / 5) hlt.le
    have hsum : poolingMoveUp 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) fHat +
        (4 / 5) * poolingAlphaT 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) fHat ≤
        poolingMoveUp 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) +
        (4 / 5) * poolingAlphaT 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) := by
      rw [poolingAlphaT_def, poolingAlphaT_def]
      exact hm.eq_or_lt.elim (fun h ↦ by rw [h]) fun h ↦
        (toddlerTotalEnroll_strictMonoOn_Iic (κT := 1) (δT := δT) (γ := 1) (lamT := 4 / 5)
          (p₀ := 1 / 2) (θ := 1) hδT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Set.mem_Iic.mpr (hm.trans hg_45)) (Set.mem_Iic.mpr hg_45) h).le
    rw [poolingLendable_def] at hlend_hat hlend_45
    linarith [div_le_div_of_nonneg_right hsum hδT.le]

private lemma cost_of_nonneg {δI δT s r f : ℝ} (hf : 0 ≤ f) :
    poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s r erratumFlexCost f =
      poolingTotalCostFromAlphas 1 1 δI δT (4 / 5) (4 / 5) (1 / 100) s r erratumFlexCost f
        (poolingAlphaI 1 δI 1 (4 / 5) (1 / 2) 1 f)
        (poolingAlphaT 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) f) := by
  rw [poolingTotalCost_def, poolingAlphaIFull_of_nonneg hf, poolingAlphaTFull_of_nonneg hf]

private lemma cost_of_nonpos {δI δT s r f : ℝ} (hf : f ≤ 0) :
    poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s r erratumFlexCost f =
      poolingTotalCostFromAlphas 1 1 δI δT (4 / 5) (4 / 5) (1 / 100) s r erratumFlexCost f
        (alphaStar 1 δI 1 (4 / 5) (1 / 2) 1)
        (toddlerAlpha (1 - f) δT 1 (4 / 5) (1 / 2) 1
          (infantGrad 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100))) := by
  rw [poolingTotalCost_def, poolingAlphaIFull_of_nonpos hf, poolingAlphaTFull_of_nonpos hf]

private lemma sign_flip_optima {δI δT s₁ r₁ s₂ r₂ : ℝ} (hδI : 0 < δI) (hδT : 0 < δT)
    (hs₁ : 0 < s₁) (hr₁ : 0 < r₁) (hs₂ : 0 < s₂) (hr₂ : 0 < r₂)
    (hg0 : infantGrad 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) < 1 * δT)
    (hfHat_gt : 4 / 5 < poolingMaxFlex 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100))
    (hTC1_lt : poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₁ r₁
        erratumFlexCost (4 / 5) <
      poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₁ r₁ erratumFlexCost
        (-poolingMaxReverse 1 δI 1 (4 / 5) (1 / 2) 1))
    (hTC2_right : ∀ f ∈ Set.Icc 0 (poolingMaxFlex 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100)),
      poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₂ r₂ erratumFlexCost
          (-poolingMaxReverse 1 δI 1 (4 / 5) (1 / 2) 1) <
        poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₂ r₂ erratumFlexCost f) :
    let fCheck := poolingMaxReverse 1 δI 1 (4 / 5) (1 / 2) 1
    let fHat := poolingMaxFlex 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100)
    let S := Set.Icc (-fCheck) fHat
    let TC₁ :=
      poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₁ r₁ erratumFlexCost
    let TC₂ :=
      poolingTotalCost 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) s₂ r₂ erratumFlexCost
    (infantGrad 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) < 1 * δT ∧
      toddlerExpectedWait 1 δT 1 (4 / 5) (poolingMoveUp 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) fHat)
        (poolingAlphaT 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) fHat) < ⊤ ∧
      erratumFlexCost 0 = 0 ∧ ContinuousOn erratumFlexCost S ∧ MonotoneOn erratumFlexCost S ∧
      StrictMonoOn erratumFlexCost S ∧ StrictConvexOn ℝ S erratumFlexCost ∧
      StrictConvexOn ℝ (Set.Icc 0 fHat) erratumFlexCost ∧
      HasDerivWithinAt erratumFlexCost (1 / 50) (Set.Ici 0) 0) ∧
    ((4 / 5 : ℝ) ∈ S ∧
      (∃ f₁ ∈ S, IsMinOn TC₁ S f₁ ∧ 0 < f₁) ∧ (∀ f₁ ∈ S, IsMinOn TC₁ S f₁ → 0 < f₁)) ∧
    (-fCheck ∈ S ∧ IsMinOn TC₂ S (-fCheck) ∧
      (∀ f₂ ∈ S, IsMinOn TC₂ S f₂ → f₂ = -fCheck ∧ f₂ < 0)) := by
  intro fCheck fHat S TC₁ TC₂
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h45 : (0 : ℝ) < 4 / 5 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hσ0 : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hσ1 : (1 / 100 : ℝ) ≤ 1 := by norm_num
  have hlt1 : (4 / 5 : ℝ) < 1 * 1 := by norm_num
  have hrev := poolingMaxReverse_pos h1 hδI h1 h45 h12 h1
  have hrev_le : fCheck ≤ 1 := poolingMaxReverse_le hδI h45.le
  have hflex := poolingMaxFlex_pos h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hlt1 hg0
  have hwait : toddlerExpectedWait 1 δT 1 (4 / 5)
      (poolingMoveUp 1 δI 1 (4 / 5) (1 / 2) 1 (1 / 100) fHat)
      (poolingAlphaT 1 1 δI δT 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) fHat) < ⊤ :=
    toddlerWait_finite_at_hat_of_gt h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hlt1 hg0 (by linarith)
  have hS_sub : S ⊆ Set.Ici (-1) := fun f hf ↦ Set.mem_Ici.mpr (by linarith [hf.1])
  have hC_cont : ContinuousOn erratumFlexCost S := erratumFlexCost_continuous.continuousOn
  have hC_smono : StrictMonoOn erratumFlexCost S := erratumFlexCost_strictMonoOn_Ici.mono hS_sub
  have hC_mono : MonotoneOn erratumFlexCost S := hC_smono.monotoneOn
  have hC_monoL := hC_mono.mono (Set.Icc_subset_Icc le_rfl hflex.le)
  have hC_scS : StrictConvexOn ℝ S erratumFlexCost :=
    erratumFlexCost_strictConvexOn_univ.subset (Set.subset_univ S) (convex_Icc (-fCheck) fHat)
  have hC_sc : StrictConvexOn ℝ (Set.Icc 0 fHat) erratumFlexCost :=
    erratumFlexCost_strictConvexOn_univ.subset (Set.subset_univ _) (convex_Icc 0 fHat)
  have h45_mem : (4 / 5 : ℝ) ∈ S := ⟨by linarith, hfHat_gt.le⟩
  have hneg_mem : -fCheck ∈ S := ⟨le_rfl, by linarith⟩
  have hall₁ : ∀ f₁ ∈ S, IsMinOn TC₁ S f₁ → 0 < f₁ := fun f₁ hf₁_mem hf₁_min ↦ by
    have hd := poolingGlobalMin_dichotomy h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hσ1
      hlt1 hg0 hwait h1 hs₁ hr₁ hC_cont hC_monoL hC_sc hf₁_mem hf₁_min
    exact hd.1.elim (fun h ↦ absurd (h ▸ hf₁_min h45_mem) hTC1_lt.not_ge)
      fun heq ↦ (hd.2 (heq ▸ poolingRightMin_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)).2
  obtain ⟨f₁, hf₁_mem, hf₁_min⟩ := exists_poolingGlobalMin (s := s₁) (r := r₁) h1 hδI hδT h1
    h45 h45 h12 h1 hσ0 hlt1 hg0 h1 hC_cont
  have hTC2_min : IsMinOn TC₂ S (-fCheck) := fun f hf ↦ (le_or_gt f 0).elim
    (fun hle ↦ poolingTotalCost_isMinOn_neg h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hlt1 hg0 hwait
      h1 hs₂ hr₂ hC_monoL ⟨hf.1, hle⟩) fun hgt ↦ (hTC2_right f ⟨hgt.le, hf.2⟩).le
  have hall₂ : ∀ f₂ ∈ S, IsMinOn TC₂ S f₂ → f₂ = -fCheck ∧ f₂ < 0 := fun f₂ hf₂_mem hf₂_min ↦ by
    rcases (poolingGlobalMin_dichotomy h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hσ1
        hlt1 hg0 hwait h1 hs₂ hr₂ hC_cont hC_monoL hC_sc hf₂_mem hf₂_min).1 with rfl | heq
    · exact ⟨rfl, by linarith⟩
    · exfalso
      have hmemR := poolingRightMin_mem_Icc (C := erratumFlexCost) (s := s₂) (r := r₂)
        h1 hδI hδT h1 h45 h45 h12 h1 hσ0 hσ1 hlt1 hg0 hwait hs₂ hr₂
        (hC_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) hC_sc
      exact (hTC2_right f₂ (heq ▸ hmemR)).not_ge (hf₂_min hneg_mem)
  exact ⟨⟨hg0, hwait, erratumFlexCost_zero, hC_cont, hC_mono, hC_smono, hC_scS, hC_sc,
      erratumFlexCost_hasDerivWithinAt_zero⟩,
    ⟨h45_mem, ⟨f₁, hf₁_mem, hf₁_min, hall₁ f₁ hf₁_mem hf₁_min⟩, hall₁⟩,
    ⟨hneg_mem, hTC2_min, hall₂⟩⟩

/-! #### Counterexample 2a: Increasing Idle-Slot Cost `r` Flips `f*` from Positive to Negative -/

/-- Counterexample to global monotonicity of `f*` in idle-slot cost `r` when `f* > 0`:
all standing hypotheses of `prop_optimal_pooling` hold under smooth strictly increasing and
strictly convex `erratumFlexCost` and interior retention `σ = 1 / 100`, at `r₁ = 1/100`
(`TC₁ (4/5) < TC₁ (-fCheck)`) a global minimizer exists and every global minimizer `f₁*` on
`[-fCheck, fHat]` satisfies `0 < f₁*`, yet at `r₂ = 100 > r₁` the unique global minimizer on
`[-fCheck, fHat]` is `f₂* = -fCheck < 0` (`f₂* < f₁*`). -/
theorem erratum_prop_optimal_pooling_r_sign_flip :
    let κI : ℝ := 1; let κT : ℝ := 1; let δI : ℝ := 10; let δT : ℝ := 1 / 10
    let γ : ℝ := 1; let lamI : ℝ := 4 / 5; let lamT : ℝ := 4 / 5
    let p₀ : ℝ := 1 / 2; let θ : ℝ := 1; let σ : ℝ := 1 / 100; let s : ℝ := 100
    let r₁ : ℝ := 1 / 100; let r₂ : ℝ := 100; let C := erratumFlexCost
    let fCheck := poolingMaxReverse κI δI γ lamI p₀ θ
    let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
    let S := Set.Icc (-fCheck) fHat
    let TC₁ := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₁ C
    let TC₂ := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s r₂ C
    (0 < κI ∧ 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧
        0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < θ ∧ 0 < σ ∧ σ < 1 ∧ 0 < s ∧ 0 < r₁ ∧ r₁ < r₂ ∧
        lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT ∧
        toddlerExpectedWait κT δT γ lamT (poolingMoveUp κI δI γ lamI p₀ θ σ fHat)
          (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ fHat) < ⊤ ∧
        C 0 = 0 ∧ ContinuousOn C S ∧ MonotoneOn C S ∧ StrictMonoOn C S ∧
        StrictConvexOn ℝ S C ∧ StrictConvexOn ℝ (Set.Icc 0 fHat) C ∧
        HasDerivWithinAt C (1 / 50) (Set.Ici 0) 0) ∧
      ((4 / 5 : ℝ) ∈ S ∧ TC₁ (4 / 5) < TC₁ (-fCheck) ∧
        (∃ f₁ ∈ S, IsMinOn TC₁ S f₁ ∧ 0 < f₁) ∧ (∀ f₁ ∈ S, IsMinOn TC₁ S f₁ → 0 < f₁)) ∧
      (-fCheck ∈ S ∧ IsMinOn TC₂ S (-fCheck) ∧ (∀ f ∈ Set.Icc 0 fHat, TC₂ (-fCheck) < TC₂ f) ∧
        (∀ f₂ ∈ S, IsMinOn TC₂ S f₂ → f₂ = -fCheck ∧ f₂ < 0)) := by
  dsimp only
  obtain ⟨ha10_lo, ha10_hi⟩ := alphaStar_1_10_bounds
  set fCheck := poolingMaxReverse 1 10 1 (4 / 5) (1 / 2) 1
  set fHat := poolingMaxFlex 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100)
  have hfCheck_eq : fCheck = 1 - 4 / 5 * alphaStar 1 10 1 (4 / 5) (1 / 2) 1 / 10 := rfl
  have hfCheck_pos : 0 < fCheck :=
    poolingMaxReverse_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hfCheck_le : fCheck ≤ 1 := poolingMaxReverse_le (by norm_num) (by norm_num)
  have hfHat_le : fHat ≤ 1 := poolingMaxFlex_le_κT (by norm_num)
  have hg0 : infantGrad 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100) < 1 * (1 / 10) := by
    rw [infantGrad_def]; linarith
  have haI_2_hi : poolingAlphaI 1 10 1 (4 / 5) (1 / 2) 1 1 < 27 / 100 := by
    rw [poolingAlphaI_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)
  have haI_mono := poolingAlphaI_strictMonoOn (κI := 1) (δI := 10) (γ := 1) (lamI := 4 / 5)
    (p₀ := 1 / 2) (θ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have haI_45_lo : 6 / 25 < poolingAlphaI 1 10 1 (4 / 5) (1 / 2) 1 (4 / 5) := by
    rw [poolingAlphaI_def]
    exact alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)
  have haT_0_lt : poolingAlphaT 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 0 <
      1 / 50 := by
    rw [poolingAlphaT_def, poolingMoveUp_zero, infantGrad_def, toddlerAlpha_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def]; linarith)
  have hg_45_le : poolingMoveUp 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) < 216 / 100000 := by
    rw [poolingMoveUp_def]
    have hlt := haI_mono (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (4 / 5 : ℝ) < 1)
    linarith
  have haT_anti := toddlerAlpha_antitoneOn (κT := 1) (δT := 1 / 10) (γ := 1) (lamT := 4 / 5)
    (p₀ := 1 / 2) (θ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have haT_45_le : poolingAlphaT 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) <
      1 / 50 := by
    have hg0_nn : 0 ≤ infantGrad 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100) :=
      infantGrad_nonneg (by norm_num) (by norm_num)
    have hm := poolingMoveUp_monotoneOn (κI := 1) (δI := 10) (γ := 1) (lamI := 4 / 5)
      (p₀ := 1 / 2) (θ := 1) (σ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_rfl : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
    rw [poolingMoveUp_zero] at hm
    have hle := haT_anti ⟨hg0_nn, by linarith⟩
      ⟨poolingMoveUp_nonneg (by norm_num) (by norm_num), by linarith⟩ hm
    rw [← poolingAlphaT_zero, poolingAlphaT_def] at hle
    exact hle.trans_lt haT_0_lt
  have hlend_45 :
      poolingLendable 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) < 1 := by
    rw [poolingLendable_def]; linarith
  have hfHat_gt : 4 / 5 < fHat :=
    four_fifths_lt_maxFlex (by norm_num) (by norm_num) hg0 (by linarith) hlend_45
  have haT_neg_lo : 9 / 100 <
      toddlerAlpha (1 - -fCheck) (1 / 10) 1 (4 / 5) (1 / 2) 1
        (infantGrad 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100)) := by
    rw [toddlerAlpha_def, infantGrad_def]
    exact alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def, hfCheck_eq]; linarith)
  have haT_neg_hi :
      toddlerAlpha (1 - -fCheck) (1 / 10) 1 (4 / 5) (1 / 2) 1
        (infantGrad 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100)) < 1 / 10 := by
    rw [toddlerAlpha_def, infantGrad_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hfCheck_eq]; linarith) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def, hfCheck_eq]; linarith)
  have hCneg_lo : -3 / 200 ≤ erratumFlexCost (-fCheck) := by
    rw [erratumFlexCost_apply]
    linarith [mul_nonneg (sub_nonneg.mpr hfCheck_le) (show 0 ≤ 3 - fCheck by linarith)]
  have hCneg_hi : erratumFlexCost (-fCheck) ≤ 0 := by
    have hle := erratumFlexCost_strictMonoOn_Ici.monotoneOn
      (Set.mem_Ici.mpr (by linarith : (-1 : ℝ) ≤ -fCheck))
      (Set.mem_Ici.mpr (by norm_num : (-1 : ℝ) ≤ 0)) (by linarith)
    rwa [erratumFlexCost_zero] at hle
  have hTC1_lt :
      poolingTotalCost 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 100 (1 / 100)
          erratumFlexCost (4 / 5) <
        poolingTotalCost 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 100 (1 / 100)
          erratumFlexCost (-fCheck) := by
    have haT_nn :=
      poolingAlphaT_nonneg 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5)
    have haI_nn := poolingAlphaI_nonneg 1 10 1 (4 / 5) (1 / 2) 1 (4 / 5)
    have haI_45_hi : poolingAlphaI 1 10 1 (4 / 5) (1 / 2) 1 (4 / 5) < 27 / 100 :=
      (haI_mono (by norm_num) (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)).trans haI_2_hi
    have h_hi := haT_neg_hi
    rw [infantGrad_def] at h_hi
    rw [cost_of_nonneg (by norm_num), cost_of_nonpos (by linarith),
      poolingTotalCostFromAlphas_def, poolingTotalCostFromAlphas_def, infantGrad_def,
      erratumFlexCost_apply]
    linarith [haT_nn, haI_nn, haI_45_lo, haI_45_hi, ha10_lo, ha10_hi, h_hi, hCneg_lo]
  have hTC2_right : ∀ f ∈ Set.Icc 0 fHat,
      poolingTotalCost 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 100 100
          erratumFlexCost (-fCheck) <
        poolingTotalCost 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 100 100
          erratumFlexCost f := fun f hf ↦ by
    have haI_le : poolingAlphaI 1 10 1 (4 / 5) (1 / 2) 1 f < 27 / 100 :=
      (haI_mono.monotoneOn hf.1 (by norm_num) (hf.2.trans hfHat_le)).trans_lt haI_2_hi
    have hg_mono := poolingMoveUp_monotoneOn (κI := 1) (δI := 10) (γ := 1) (lamI := 4 / 5)
      (p₀ := 1 / 2) (θ := 1) (σ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have hg_le_1 : poolingMoveUp 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100) f < 216 / 100000 := by
      have hm := hg_mono hf.1 (by norm_num : (0 : ℝ) ≤ 1) (hf.2.trans hfHat_le)
      simp only [poolingMoveUp_def] at hm ⊢; linarith
    have haT_le : poolingAlphaT 1 1 10 (1 / 10) 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) f <
        1 / 50 := by
      have hg0_nn : 0 ≤ infantGrad 1 10 1 (4 / 5) (1 / 2) 1 (1 / 100) :=
        infantGrad_nonneg (by norm_num) (by norm_num)
      have hm := hg_mono (le_rfl : (0 : ℝ) ≤ 0) hf.1 hf.1
      rw [poolingMoveUp_zero] at hm
      have hle := haT_anti ⟨hg0_nn, by linarith⟩
        ⟨poolingMoveUp_nonneg (by norm_num) (by norm_num), by linarith⟩ hm
      rw [← poolingAlphaT_zero, poolingAlphaT_def] at hle
      exact hle.trans_lt haT_0_lt
    have hCf_nn : 0 ≤ erratumFlexCost f := by
      rw [erratumFlexCost_apply]; nlinarith [hf.1, sq_nonneg f]
    have h_lo := haT_neg_lo
    rw [infantGrad_def] at h_lo
    rw [cost_of_nonpos (by linarith), cost_of_nonneg hf.1,
      poolingTotalCostFromAlphas_def, poolingTotalCostFromAlphas_def, infantGrad_def]
    linarith [ha10_lo, ha10_hi, h_lo, haI_le, haT_le, hCneg_hi, hCf_nn]
  obtain ⟨⟨hg0', hwait, hC0, hC_cont, hC_mono, hC_smono, hC_scS, hC_sc, hC_deriv⟩,
      ⟨h45_mem, hex₁, hall₁⟩, ⟨hneg_mem, hTC2_min, hall₂⟩⟩ := sign_flip_optima (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0 hfHat_gt hTC1_lt
    hTC2_right
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hg0', hwait, hC0, hC_cont, hC_mono, hC_smono, hC_scS,
      hC_sc, hC_deriv⟩,
    ⟨h45_mem, hTC1_lt, hex₁, hall₁⟩, ⟨hneg_mem, hTC2_min, hTC2_right, hall₂⟩⟩

/-! #### Counterexample 2b: Increasing Offer Cost `s` Flips `f*` from Positive to Negative -/

/-- Counterexample to global monotonicity of `f*` in wasted-offer cost `s` when `f* > 0`:
all standing hypotheses of `prop_optimal_pooling` hold under smooth strictly increasing and
strictly convex `erratumFlexCost` and interior retention `σ = 1 / 100`, at `s₁ = 1/100`
(`TC₁ (4/5) < TC₁ (-fCheck)`) a global minimizer exists and every global minimizer `f₁*`
satisfies `0 < f₁*`, yet at `s₂ = 1000 > s₁` the unique global minimizer is `f₂* = -fCheck < 0`
(`f₂* < f₁*`). -/
theorem erratum_prop_optimal_pooling_s_sign_flip :
    let κI : ℝ := 1; let κT : ℝ := 1; let δI : ℝ := 1 / 10; let δT : ℝ := 10
    let γ : ℝ := 1; let lamI : ℝ := 4 / 5; let lamT : ℝ := 4 / 5
    let p₀ : ℝ := 1 / 2; let θ : ℝ := 1; let σ : ℝ := 1 / 100; let r : ℝ := 100
    let s₁ : ℝ := 1 / 100; let s₂ : ℝ := 1000; let C := erratumFlexCost
    let fCheck := poolingMaxReverse κI δI γ lamI p₀ θ
    let fHat := poolingMaxFlex κI κT δI δT γ lamI lamT p₀ θ σ
    let S := Set.Icc (-fCheck) fHat
    let TC₁ := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₁ r C
    let TC₂ := poolingTotalCost κI κT δI δT γ lamI lamT p₀ θ σ s₂ r C
    (0 < κI ∧ 0 < κT ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧ 0 < lamI ∧ 0 < lamT ∧
        0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < θ ∧ 0 < σ ∧ σ < 1 ∧ 0 < r ∧ 0 < s₁ ∧ s₁ < s₂ ∧
        lamI < κI * γ ∧ infantGrad κI δI γ lamI p₀ θ σ < κT * δT ∧
        toddlerExpectedWait κT δT γ lamT (poolingMoveUp κI δI γ lamI p₀ θ σ fHat)
          (poolingAlphaT κI κT δI δT γ lamI lamT p₀ θ σ fHat) < ⊤ ∧
        C 0 = 0 ∧ ContinuousOn C S ∧ MonotoneOn C S ∧ StrictMonoOn C S ∧
        StrictConvexOn ℝ S C ∧ StrictConvexOn ℝ (Set.Icc 0 fHat) C ∧
        HasDerivWithinAt C (1 / 50) (Set.Ici 0) 0) ∧
      ((4 / 5 : ℝ) ∈ S ∧ TC₁ (4 / 5) < TC₁ (-fCheck) ∧
        (∃ f₁ ∈ S, IsMinOn TC₁ S f₁ ∧ 0 < f₁) ∧ (∀ f₁ ∈ S, IsMinOn TC₁ S f₁ → 0 < f₁)) ∧
      (-fCheck ∈ S ∧ IsMinOn TC₂ S (-fCheck) ∧ (∀ f ∈ Set.Icc 0 fHat, TC₂ (-fCheck) < TC₂ f) ∧
        (∀ f₂ ∈ S, IsMinOn TC₂ S f₂ → f₂ = -fCheck ∧ f₂ < 0)) := by
  dsimp only
  obtain ⟨ha01_lo, ha01_hi⟩ := alphaStar_1_tenth_bounds
  set fCheck := poolingMaxReverse 1 (1 / 10) 1 (4 / 5) (1 / 2) 1
  set fHat := poolingMaxFlex 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100)
  have hfCheck_eq : fCheck =
      1 - 4 / 5 * alphaStar 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 / (1 / 10) := rfl
  have hfCheck_pos : 0 < fCheck :=
    poolingMaxReverse_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hfCheck_le : fCheck ≤ 1 := poolingMaxReverse_le (by norm_num) (by norm_num)
  have hfHat_le : fHat ≤ 1 := poolingMaxFlex_le_κT (by norm_num)
  have hg0 : infantGrad 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100) < 1 * 10 := by
    rw [infantGrad_def]; linarith
  have haI_2_hi : poolingAlphaI 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 1 < 19 / 200 := by
    rw [poolingAlphaI_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)
  have haI_mono := poolingAlphaI_strictMonoOn (κI := 1) (δI := 1 / 10) (γ := 1) (lamI := 4 / 5)
    (p₀ := 1 / 2) (θ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have haI_45_lo : 2 / 25 < poolingAlphaI 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (4 / 5) := by
    rw [poolingAlphaI_def]
    exact alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; norm_num)
  have haT_0_lt : poolingAlphaT 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 0 <
      81 / 1000 := by
    rw [poolingAlphaT_def, poolingMoveUp_zero, infantGrad_def, toddlerAlpha_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def]; linarith)
  have hg_45_lt :
      poolingMoveUp 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) < 76 / 100000 := by
    rw [poolingMoveUp_def]
    have hlt := haI_mono (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (4 / 5 : ℝ) < 1)
    linarith
  have haT_anti := toddlerAlpha_antitoneOn (κT := 1) (δT := 10) (γ := 1) (lamT := 4 / 5)
    (p₀ := 1 / 2) (θ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have haT_45_lt : poolingAlphaT 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) <
      81 / 1000 := by
    have hg0_nn : 0 ≤ infantGrad 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100) :=
      infantGrad_nonneg (by norm_num) (by norm_num)
    have hm := poolingMoveUp_monotoneOn (κI := 1) (δI := 1 / 10) (γ := 1) (lamI := 4 / 5)
      (p₀ := 1 / 2) (θ := 1) (σ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_rfl : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
    rw [poolingMoveUp_zero] at hm
    have hle := haT_anti ⟨hg0_nn, by linarith⟩
      ⟨poolingMoveUp_nonneg (by norm_num) (by norm_num), by linarith⟩ hm
    rw [← poolingAlphaT_zero, poolingAlphaT_def] at hle
    exact hle.trans_lt haT_0_lt
  have hlend_45 :
      poolingLendable 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) < 1 := by
    rw [poolingLendable_def]; linarith
  have hfHat_gt : 4 / 5 < fHat :=
    four_fifths_lt_maxFlex (by norm_num) (by norm_num) hg0 (by linarith) hlend_45
  have haT_45_lo : 2 / 25 <
      poolingAlphaT 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5) := by
    rw [poolingAlphaT_def, toddlerAlpha_def]
    exact alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [eqCapacity_def]; linarith)
  have haT_neg_lo : 49 / 200 <
      toddlerAlpha (1 - -fCheck) 10 1 (4 / 5) (1 / 2) 1
        (infantGrad 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100)) := by
    rw [toddlerAlpha_def, infantGrad_def]
    exact alphaStar_gt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def, hfCheck_eq]; linarith)
  have haT_neg_hi :
      toddlerAlpha (1 - -fCheck) 10 1 (4 / 5) (1 / 2) 1
        (infantGrad 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100)) < 13 / 50 := by
    rw [toddlerAlpha_def, infantGrad_def]
    exact alphaStar_lt_of_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hfCheck_eq]; linarith) (by norm_num) (by norm_num)
      (by rw [eqCapacity_def, hfCheck_eq]; linarith)
  have hCneg_lo : -3 / 200 ≤ erratumFlexCost (-fCheck) := by
    rw [erratumFlexCost_apply]
    linarith [mul_nonneg (sub_nonneg.mpr hfCheck_le) (show 0 ≤ 3 - fCheck by linarith)]
  have hCneg_hi : erratumFlexCost (-fCheck) ≤ 0 := by
    have hle := erratumFlexCost_strictMonoOn_Ici.monotoneOn
      (Set.mem_Ici.mpr (by linarith : (-1 : ℝ) ≤ -fCheck))
      (Set.mem_Ici.mpr (by norm_num : (-1 : ℝ) ≤ 0)) (by linarith)
    rwa [erratumFlexCost_zero] at hle
  have hTC1_lt :
      poolingTotalCost 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (1 / 100) 100
          erratumFlexCost (4 / 5) <
        poolingTotalCost 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (1 / 100) 100
          erratumFlexCost (-fCheck) := by
    have haT_nn :=
      poolingAlphaT_nonneg 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) (4 / 5)
    have haI_nn := poolingAlphaI_nonneg 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (4 / 5)
    have haI_45_hi : poolingAlphaI 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (4 / 5) < 19 / 200 :=
      (haI_mono (by norm_num) (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)).trans haI_2_hi
    have h_hi := haT_neg_hi
    rw [infantGrad_def] at h_hi
    rw [cost_of_nonneg (by norm_num), cost_of_nonpos (by linarith),
      poolingTotalCostFromAlphas_def, poolingTotalCostFromAlphas_def, infantGrad_def,
      erratumFlexCost_apply]
    linarith [haT_nn, haI_nn, haI_45_lo, haI_45_hi, haT_45_lo, ha01_lo, ha01_hi, h_hi, hCneg_lo]
  have hTC2_right : ∀ f ∈ Set.Icc 0 fHat,
      poolingTotalCost 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 1000 100
          erratumFlexCost (-fCheck) <
        poolingTotalCost 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) 1000 100
          erratumFlexCost f := fun f hf ↦ by
    have haI_le : poolingAlphaI 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 f < 19 / 200 :=
      (haI_mono.monotoneOn hf.1 (by norm_num) (hf.2.trans hfHat_le)).trans_lt haI_2_hi
    have hg_mono := poolingMoveUp_monotoneOn (κI := 1) (δI := 1 / 10) (γ := 1) (lamI := 4 / 5)
      (p₀ := 1 / 2) (θ := 1) (σ := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have hg_le_1 : poolingMoveUp 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100) f < 76 / 100000 := by
      have hm := hg_mono hf.1 (by norm_num : (0 : ℝ) ≤ 1) (hf.2.trans hfHat_le)
      simp only [poolingMoveUp_def] at hm ⊢; linarith
    have haT_le : poolingAlphaT 1 1 (1 / 10) 10 1 (4 / 5) (4 / 5) (1 / 2) 1 (1 / 100) f <
        81 / 1000 := by
      have hg0_nn : 0 ≤ infantGrad 1 (1 / 10) 1 (4 / 5) (1 / 2) 1 (1 / 100) :=
        infantGrad_nonneg (by norm_num) (by norm_num)
      have hm := hg_mono (le_rfl : (0 : ℝ) ≤ 0) hf.1 hf.1
      rw [poolingMoveUp_zero] at hm
      have hle := haT_anti ⟨hg0_nn, by linarith⟩
        ⟨poolingMoveUp_nonneg (by norm_num) (by norm_num), by linarith⟩ hm
      rw [← poolingAlphaT_zero, poolingAlphaT_def] at hle
      exact hle.trans_lt haT_0_lt
    have hCf_nn : 0 ≤ erratumFlexCost f := by
      rw [erratumFlexCost_apply]; nlinarith [hf.1, sq_nonneg f]
    have h_lo := haT_neg_lo
    rw [infantGrad_def] at h_lo
    rw [cost_of_nonpos (by linarith), cost_of_nonneg hf.1,
      poolingTotalCostFromAlphas_def, poolingTotalCostFromAlphas_def, infantGrad_def]
    linarith [ha01_lo, ha01_hi, h_lo, haI_le, haT_le, hCneg_hi, hCf_nn]
  obtain ⟨⟨hg0', hwait, hC0, hC_cont, hC_mono, hC_smono, hC_scS, hC_sc, hC_deriv⟩,
      ⟨h45_mem, hex₁, hall₁⟩, ⟨hneg_mem, hTC2_min, hall₂⟩⟩ := sign_flip_optima (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0 hfHat_gt hTC1_lt
    hTC2_right
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hg0', hwait, hC0, hC_cont, hC_mono, hC_smono, hC_scS,
      hC_sc, hC_deriv⟩,
    ⟨h45_mem, hTC1_lt, hex₁, hall₁⟩, ⟨hneg_mem, hTC2_min, hTC2_right, hall₂⟩⟩

end Papers.arxiv_2610_12732
