module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30039.DavieReedsGame

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Davie–Reeds Value Bound, Optimizer Characterization, and Quantitative Stability

This file formalizes Section 4.1 (Stability analysis) from `arXiv:2603.30039v2`:

* `Papers.arxiv_2603_30039.calculus_stability` (Lemma 4.5): if
  `0 ≤ ε < 0.02` and `F(C) ≥ F(C*) - ε` for `C ≥ 0`, then `|C - C*| ≤ 3 √ε`.
* `Papers.arxiv_2603_30039.bathtub_stability` (Lemma 4.4): if
  `γ(S) = γ(S*) = 2 Φ(-C)` and `𝔼 |X_0| 1_S(X) ≥ 2 φ(C) - ε`, then `γ(S ∆ S*) ≤ 4 √ε`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2603_30039

section CalculusStability

/-- One-dimensional Davie–Reeds objective `F(C) = 4 φ(C)^2 - λ* (4 Φ(-C) - 1)` from
Lemma 4.5 and Equation (18). -/
@[expose] noncomputable def drOptFn (C : ℝ) : ℝ :=
  4 * phi C ^ 2 - lambdaStar * (4 * Phi (-C) - 1)

theorem drOptFn_def (C : ℝ) :
    drOptFn C = 4 * phi C ^ 2 - lambdaStar * (4 * Phi (-C) - 1) :=
  rfl

/-- First derivative `F'(C) = 4 φ(C) (λ* - 2 C φ(C))` from Equation (19). -/
@[expose] noncomputable def drOptFnDeriv (C : ℝ) : ℝ :=
  4 * phi C * (lambdaStar - 2 * C * phi C)

/-- Second derivative `F''(C) = -4 λ* C φ(C) + 8 φ(C)^2 (2 C^2 - 1)` from Equation `(19)`. -/
@[expose] noncomputable def drOptFnSecondDeriv (C : ℝ) : ℝ :=
  -4 * lambdaStar * C * phi C + 8 * phi C ^ 2 * (2 * C ^ 2 - 1)

theorem hasDerivAt_drOptFn (C : ℝ) :
    HasDerivAt drOptFn (drOptFnDeriv C) C := by
  have hphi2 : HasDerivAt (fun t : ℝ ↦ 4 * phi t ^ 2) (-8 * C * phi C ^ 2) C := by
    convert (((hasDerivAt_phi C).pow 2).const_mul 4) using 1
    ring
  have hPhi_neg : HasDerivAt (fun t : ℝ ↦ Phi (-t)) (-phi C) C := by
    convert ((hasDerivAt_Phi (-C)).comp C (hasDerivAt_neg C)) using 1
    · rfl
    · simp [phi_even]
  have hsub : HasDerivAt (fun t : ℝ ↦ lambdaStar * (4 * Phi (-t) - 1))
      (-4 * lambdaStar * phi C) C := by
    convert (((hPhi_neg.const_mul 4).sub_const 1).const_mul lambdaStar) using 1
    ring
  convert hphi2.sub hsub using 1
  · ext t
    dsimp only [drOptFn, Pi.sub_apply]
  · dsimp only [drOptFnDeriv]
    ring

theorem hasDerivAt_drOptFnDeriv (C : ℝ) :
    HasDerivAt drOptFnDeriv (drOptFnSecondDeriv C) C := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * phi t) (-4 * C * phi C) C := by
    convert ((hasDerivAt_phi C).const_mul 4) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ lambdaStar - 2 * t * phi t)
      (2 * (C ^ 2 - 1) * phi C) C := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t * phi t)
        (2 * phi C + 2 * C * (-C * phi C)) C := by
      have hid : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 C := by
        simpa using (hasDerivAt_id C).const_mul 2
      convert hid.mul (hasDerivAt_phi C) using 1
    convert (hmul.const_sub lambdaStar) using 1
    ring
  convert h1.mul h2 using 1
  · ext t
    dsimp only [drOptFnDeriv, Pi.mul_apply]
  · dsimp only [drOptFnDeriv, drOptFnSecondDeriv]
    ring

theorem continuous_drOptFn : Continuous drOptFn :=
  continuous_iff_continuousAt.2 fun C ↦ (hasDerivAt_drOptFn C).continuousAt

theorem continuous_drOptFnDeriv : Continuous drOptFnDeriv :=
  continuous_iff_continuousAt.2 fun C ↦ (hasDerivAt_drOptFnDeriv C).continuousAt

theorem drOptFn_cStar : drOptFn cStar = davieReedsVal :=
  rfl

private theorem strictMonoOn_two_mul_id_mul_phi :
    StrictMonoOn (fun t : ℝ ↦ 2 * t * phi t) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (by simp only [phi_def]; fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt (fun u : ℝ ↦ 2 * u * phi u) (2 * (1 - t ^ 2) * phi t) t := by
    have hid : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert hid.mul (hasDerivAt_phi t) using 1
    ring
  rw [hd.deriv]
  have hsq : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  exact mul_pos (mul_pos zero_lt_two (by linarith)) (phi_pos t)

private theorem monotoneOn_drOptFn_Icc_zero_cStar :
    MonotoneOn drOptFn (Set.Icc 0 cStar) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 cStar)
    continuous_drOptFn.continuousOn
    (fun t _ ↦ (hasDerivAt_drOptFn t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_drOptFn t).deriv]
  dsimp only [drOptFnDeriv]
  have hmono := strictMonoOn_two_mul_id_mul_phi
    ⟨ht.1.le, ht.2.le.trans cStar_lt_one.le⟩
    ⟨cStar_pos.le, cStar_lt_one.le⟩ ht.2
  have hlam : 2 * cStar * phi cStar = lambdaStar := rfl
  exact mul_nonneg (mul_nonneg (by norm_num) (phi_nonneg t)) (by linarith)

private theorem antitoneOn_drOptFn_Icc_cStar_one :
    AntitoneOn drOptFn (Set.Icc cStar 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc cStar 1)
    continuous_drOptFn.continuousOn
    (fun t _ ↦ (hasDerivAt_drOptFn t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_drOptFn t).deriv]
  dsimp only [drOptFnDeriv]
  have hmono := strictMonoOn_two_mul_id_mul_phi
    ⟨cStar_pos.le, cStar_lt_one.le⟩
    ⟨cStar_pos.le.trans ht.1.le, ht.2.le⟩ ht.1
  have hlam : 2 * cStar * phi cStar = lambdaStar := rfl
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (phi_nonneg t)) (by linarith)

private theorem sqrt_two_pi_gt : (2506628 / 1000000 : ℝ) < √(2 * Real.pi) := by
  have h : (2506628 / 1000000 : ℝ) = √((2506628 / 1000000 : ℝ) ^ 2) :=
    (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [Real.pi_gt_d20])

private theorem sqrt_two_pi_lt : √(2 * Real.pi) < (2506629 / 1000000 : ℝ) := by
  have h : (2506629 / 1000000 : ℝ) = √((2506629 / 1000000 : ℝ) ^ 2) :=
    (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_lt_d20])

private theorem phi_one_le : phi 1 ≤ (0.242 : ℝ) := by
  rw [phi_def]
  have h1 : (1 : ℝ) / √(2 * Real.pi) ≤ 1 / (2506628 / 1000000) :=
    (one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt).le
  have h2 : Real.exp (-((1 : ℝ) ^ 2) / 2) ≤ expNegPoly (2 * 3 + 1) ((1 : ℝ) ^ 2 / 2) := by
    have h := le_expNegPoly_odd 3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) ^ 2 / 2)
    simpa [neg_div] using h
  have hnum : ((1 : ℝ) / (2506628 / 1000000)) * expNegPoly 7 ((1 : ℝ) ^ 2 / 2) ≤ (0.242 : ℝ) := by
    simp only [expNegPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    norm_num
  calc (1 : ℝ) / √(2 * Real.pi) * Real.exp (-((1 : ℝ) ^ 2) / 2)
      ≤ (1 / (2506628 / 1000000)) * Real.exp (-((1 : ℝ) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ ≤ (1 / (2506628 / 1000000)) * expNegPoly 7 ((1 : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 0.242 := hnum

private theorem drOptFn_le_of_one_le {C : ℝ} (hC : 1 ≤ C) :
    drOptFn C ≤ (0.432 : ℝ) := by
  have hphi : phi C ≤ phi 1 := by
    rw [phi_def, phi_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : (1 : ℝ) ^ 2 ≤ C ^ 2 := by nlinarith
    linarith
  have hphi_sq : phi C ^ 2 ≤ (0.242 : ℝ) ^ 2 := by
    have hle : phi C ≤ 0.242 := hphi.trans phi_one_le
    nlinarith [phi_nonneg C]
  have hPhi : 0 ≤ Phi (-C) := Phi_nonneg (-C)
  rw [drOptFn_def]
  have hlam : lambdaStar ≤ 0.1976 := lambdaStar_le
  have hlam0 : 0 ≤ lambdaStar := lambdaStar_pos.le
  nlinarith

private theorem phi_half_ge : (0.352 : ℝ) ≤ phi (1 / 2) := by
  rw [phi_def]
  have h1 : 1 / (2506629 / 1000000 : ℝ) < 1 / √(2 * Real.pi) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity)) sqrt_two_pi_lt
  have h2 : expNegPoly (2 * 2) ((1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) := by
    have h := expNegPoly_even_le 2 (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / 2)
    simpa [neg_div] using h
  have hpoly_pos : 0 ≤ expNegPoly 4 ((1 / 2 : ℝ) ^ 2 / 2) := by
    simp only [expNegPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    norm_num
  have hnum : (0.352 : ℝ) ≤
      (1 / (2506629 / 1000000)) * expNegPoly 4 ((1 / 2 : ℝ) ^ 2 / 2) := by
    simp only [expNegPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    norm_num
  calc (0.352 : ℝ)
      ≤ (1 / (2506629 / 1000000)) * expNegPoly 4 ((1 / 2 : ℝ) ^ 2 / 2) := hnum
    _ ≤ (1 / (2506629 / 1000000)) * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) := by gcongr
    _ ≤ (1 / √(2 * Real.pi)) * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) := by gcongr

private theorem phi_half_le : phi (1 / 2) ≤ (0.3521 : ℝ) := by
  rw [phi_def]
  have h1 : (1 : ℝ) / √(2 * Real.pi) < 1 / (2506628 / 1000000) :=
    one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt
  have h2 : Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) ≤
      expNegPoly (2 * 2 + 1) ((1 / 2 : ℝ) ^ 2 / 2) := by
    have h := le_expNegPoly_odd 2 (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / 2)
    simpa [neg_div] using h
  have hnum : (1 / (2506628 / 1000000)) * expNegPoly 5 ((1 / 2 : ℝ) ^ 2 / 2) ≤
      (0.3521 : ℝ) := by
    simp only [expNegPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial]
    norm_num
  calc (1 : ℝ) / √(2 * Real.pi) * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2)
      ≤ (1 / (2506628 / 1000000)) * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) := by gcongr
    _ ≤ (1 / (2506628 / 1000000)) * expNegPoly 5 ((1 / 2 : ℝ) ^ 2 / 2) := by gcongr
    _ ≤ 0.3521 := hnum

private theorem drOptFn_half_le : drOptFn (1 / 2) ≤ (0.457 : ℝ) := by
  have hint : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), phi t ≤ (0.1995 : ℝ) := by
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), phi t ≤ (0.399 : ℝ) := fun t _ ↦ by
      have h1 := phi_le_inv_sqrt_two_pi t
      have h2 : (1 : ℝ) / √(2 * Real.pi) < 1 / (2506628 / 1000000) :=
        one_div_lt_one_div_of_lt (by norm_num) sqrt_two_pi_gt
      linarith
    have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      integrable_phi.intervalIntegrable intervalIntegrable_const hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  have hPhi : (0.202 : ℝ) ≤ 4 * Phi (-(1 / 2 : ℝ)) - 1 := by
    rw [Phi_neg, Phi_def]
    linarith
  have hphi_sq : phi (1 / 2) ^ 2 ≤ (0.3521 : ℝ) ^ 2 := by
    nlinarith [phi_half_le, phi_nonneg (1 / 2)]
  rw [drOptFn_def]
  have hlam : (0.1974 : ℝ) ≤ lambdaStar := lambdaStar_ge
  nlinarith

/-- Global maximum of `F(C) = 4 φ(C)^2 - λ* (4 Φ(-C) - 1)` on `[0, ∞)` is achieved at `C*`
with value `davieReedsVal`. -/
theorem drOptFn_le_davieReedsVal {C : ℝ} (hC : 0 ≤ C) :
    drOptFn C ≤ davieReedsVal := by
  rw [← drOptFn_cStar]
  by_cases h1 : C ≤ cStar
  · exact monotoneOn_drOptFn_Icc_zero_cStar ⟨hC, h1⟩ ⟨cStar_pos.le, le_rfl⟩ h1
  · push Not at h1
    by_cases h2 : C ≤ 1
    · exact antitoneOn_drOptFn_Icc_cStar_one ⟨le_rfl, cStar_lt_one.le⟩
        ⟨h1.le, h2⟩ h1.le
    · push Not at h2
      linarith [drOptFn_le_of_one_le h2.le, drOptFn_cStar, davieReedsVal_ge]

private theorem drOptFnSecondDeriv_le_neg {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2) :
    drOptFnSecondDeriv ξ ≤ (-0.49 : ℝ) := by
  have hphi_ge : (0.352 : ℝ) ≤ phi ξ := by
    refine phi_half_ge.trans ?_
    rw [phi_def, phi_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq : ξ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    linarith
  have hphi_sq : (0.352 : ℝ) ^ 2 ≤ phi ξ ^ 2 := by nlinarith
  have hterm1 : -4 * lambdaStar * ξ * phi ξ ≤ 0 := by
    have hprod : 0 ≤ 4 * lambdaStar * ξ * phi ξ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lambdaStar_pos.le) hξ0) (phi_nonneg ξ)
    linarith
  have h2ξ : 2 * ξ ^ 2 - 1 ≤ (-1 / 2 : ℝ) := by nlinarith
  dsimp only [drOptFnSecondDeriv]
  nlinarith

private theorem drOptFn_sub_cStar_le_on_half {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1 / 2) :
    0.245 * (C - cStar) ^ 2 ≤ davieReedsVal - drOptFn C := by
  by_cases hEq : C = cStar
  · subst hEq
    simp [drOptFn_cStar]
  · have hderiv_cStar : drOptFnDeriv cStar = 0 := by
      dsimp only [drOptFnDeriv]
      have hlam : 2 * cStar * phi cStar = lambdaStar := rfl
      rw [hlam, sub_self, mul_zero]
    have h_exists : ∃ ξ ∈ Set.Icc (0 : ℝ) (1 / 2),
        2 * (drOptFn C - drOptFn cStar) = drOptFnSecondDeriv ξ * (C - cStar) ^ 2 := by
      rcases lt_trichotomy C cStar with hlt | rfl | hgt
      · obtain ⟨ξ₁, hξ₁_mem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (fun t ↦ drOptFn t - drOptFn cStar)
          (fun t ↦ 4 * phi t * (lambdaStar - 2 * t * phi t))
          hlt
          (continuous_drOptFn.sub continuous_const).continuousOn
          (fun t _ ↦ (hasDerivAt_drOptFn t).sub_const _)
          (fun t ↦ (t - cStar) ^ 2)
          (fun t ↦ 2 * (t - cStar))
          ((continuous_id.sub continuous_const).pow 2).continuousOn
          (fun t _ ↦ by
            have hd : HasDerivAt (fun x : ℝ ↦ (x - cStar) ^ 2)
                (2 * (t - cStar) ^ (2 - 1) * 1) t :=
              ((hasDerivAt_id' t).sub_const cStar).pow 2
            convert hd using 1
            ring)
        obtain ⟨ξ₂, hξ₂_mem, hslope⟩ := exists_hasDerivAt_eq_slope drOptFnDeriv
          drOptFnSecondDeriv hξ₁_mem.2 continuous_drOptFnDeriv.continuousOn
          (fun t _ ↦ hasDerivAt_drOptFnDeriv t)
        refine ⟨ξ₂, ⟨hC0.trans (hξ₁_mem.1.le.trans hξ₂_mem.1.le),
          hξ₂_mem.2.le.trans (cStar_le.trans (by norm_num))⟩, ?_⟩
        have h1 : (drOptFn C - drOptFn cStar) * (2 * (ξ₁ - cStar)) =
            (C - cStar) ^ 2 * drOptFnDeriv ξ₁ := by
          dsimp only [drOptFnDeriv]
          linarith
        have h2 : drOptFnDeriv ξ₁ = drOptFnSecondDeriv ξ₂ * (ξ₁ - cStar) := by
          rw [hderiv_cStar, eq_div_iff (sub_ne_zero.2 hξ₁_mem.2.ne')] at hslope
          linarith
        rw [h2] at h1
        have hne' : ξ₁ - cStar ≠ 0 := sub_ne_zero.2 hξ₁_mem.2.ne
        exact mul_right_cancel₀ hne' (by linarith)
      · exact absurd rfl hEq
      · obtain ⟨ξ₁, hξ₁_mem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (fun t ↦ drOptFn t - drOptFn cStar)
          (fun t ↦ 4 * phi t * (lambdaStar - 2 * t * phi t))
          hgt
          (continuous_drOptFn.sub continuous_const).continuousOn
          (fun t _ ↦ (hasDerivAt_drOptFn t).sub_const _)
          (fun t ↦ (t - cStar) ^ 2)
          (fun t ↦ 2 * (t - cStar))
          ((continuous_id.sub continuous_const).pow 2).continuousOn
          (fun t _ ↦ by
            have hd : HasDerivAt (fun x : ℝ ↦ (x - cStar) ^ 2)
                (2 * (t - cStar) ^ (2 - 1) * 1) t :=
              ((hasDerivAt_id' t).sub_const cStar).pow 2
            convert hd using 1
            ring)
        obtain ⟨ξ₂, hξ₂_mem, hslope⟩ := exists_hasDerivAt_eq_slope drOptFnDeriv
          drOptFnSecondDeriv hξ₁_mem.1 continuous_drOptFnDeriv.continuousOn
          (fun t _ ↦ hasDerivAt_drOptFnDeriv t)
        refine ⟨ξ₂, ⟨cStar_pos.le.trans hξ₂_mem.1.le,
          (hξ₂_mem.2.le.trans hξ₁_mem.2.le).trans hC1⟩, ?_⟩
        have h1 : (drOptFn C - drOptFn cStar) * (2 * (ξ₁ - cStar)) =
            (C - cStar) ^ 2 * drOptFnDeriv ξ₁ := by
          dsimp only [drOptFnDeriv]
          linarith
        have h2 : drOptFnDeriv ξ₁ = drOptFnSecondDeriv ξ₂ * (ξ₁ - cStar) := by
          rw [hderiv_cStar, eq_div_iff (sub_ne_zero.2 hξ₁_mem.1.ne')] at hslope
          linarith
        rw [h2] at h1
        have hne' : ξ₁ - cStar ≠ 0 := sub_ne_zero.2 hξ₁_mem.1.ne'
        exact mul_right_cancel₀ hne' (by linarith)
    obtain ⟨ξ, hξ, hrem⟩ := h_exists
    have hsec := drOptFnSecondDeriv_le_neg hξ.1 hξ.2
    rw [← drOptFn_cStar]
    nlinarith [sq_nonneg (C - cStar)]

/-- **Lemma 4.5**: Let
`F(C) = 4 φ(C)^2 - λ* (4 Φ(-C) - 1)` and `0 ≤ ε < 0.02`. If `C ≥ 0` and
`F(C) ≥ F(C*) - ε`, then `|C - C*| ≤ 3 √ε`. -/
theorem calculus_stability {C ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε1 : ε < 0.02)
    (hF : drOptFn cStar - ε ≤ drOptFn C) :
    |C - cStar| ≤ 3 * √ε := by
  rw [drOptFn_cStar] at hF
  have hF_gt : (0.4582 : ℝ) < drOptFn C := by linarith [davieReedsVal_ge]
  have hC_lt_one : C < 1 := by
    by_contra hge
    push Not at hge
    linarith [drOptFn_le_of_one_le hge]
  have hC_le_half : C ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have hant := antitoneOn_drOptFn_Icc_cStar_one
      ⟨by linarith [cStar_le], by norm_num⟩ ⟨by linarith [cStar_le], hC_lt_one.le⟩ hgt.le
    linarith [drOptFn_half_le]
  have hquad := drOptFn_sub_cStar_le_on_half hC hC_le_half
  have hsq : (C - cStar) ^ 2 ≤ (3 * √ε) ^ 2 := by
    calc (C - cStar) ^ 2
        ≤ (davieReedsVal - drOptFn C) / 0.245 := by
          rw [le_div_iff₀ (by norm_num)]
          linarith
      _ ≤ ε / 0.245 := by gcongr; linarith
      _ ≤ 9 * ε := by
          rw [div_le_iff₀ (by norm_num)]
          linarith
      _ = (3 * √ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε0]; ring
  have hnonneg : 0 ≤ 3 * √ε := by positivity
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end CalculusStability

section BathtubStability

/-- Canonical symmetric tail set `S_C = {x ∈ ℝ^n | |x_0| ≥ C}` along coordinate `0`. -/
def drStripSet (n : ℕ) [NeZero n] (C : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | C ≤ |x 0|}

theorem mem_drStripSet (n : ℕ) [NeZero n] (C : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ drStripSet n C ↔ C ≤ |x 0| :=
  Iff.rfl

theorem measurableSet_drStripSet (n : ℕ) [NeZero n] (C : ℝ) :
    MeasurableSet (drStripSet n C) :=
  measurableSet_Ici.preimage (continuous_abs.measurable.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable)

theorem stdGaussian_real_drStripSet (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real (drStripSet (m + 1) C) =
      2 * Phi (-C) := by
  have hpre : drStripSet (m + 1) C =
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹' {t : ℝ | C ≤ |t|} := rfl
  have hmeas : MeasurableSet {t : ℝ | C ≤ |t|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [hpre, Measure.real_def,
    (measurePreserving_coord_zero m).measure_preimage hmeas.nullMeasurableSet,
    ← Measure.real_def, gaussianReal_abs_ge_eq hC]

private theorem integral_abs_mul_indicator_abs_ge {C : ℝ} (hC : 0 ≤ C) :
    ∫ t : ℝ, |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
      ∂gaussianReal 0 1 = 2 * phi C := by
  have hdens : ∫ t : ℝ, |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
        ∂gaussianReal 0 1 =
      ∫ t : ℝ, |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF_def, phi_eq_gaussianPDFReal,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
    ring
  have hi_t : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
      Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1)).abs
  have hmeas_set : MeasurableSet {u : ℝ | C ≤ |u|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  have hi_prod : Integrable
      (fun t : ℝ ↦ |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
      (gaussianReal 0 1) := by
    have hcomp : (fun t : ℝ ↦ |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
        ({u : ℝ | C ≤ |u|}).indicator (fun t : ℝ ↦ |t|) := by
      ext t
      simp [Set.indicator_apply]
    rw [hcomp]
    exact hi_t.indicator hmeas_set
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi_prod
  have hi_vol : Integrable
      (fun t : ℝ ↦ |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t) := by
    refine hi_prod.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [gaussianPDF_def, phi_eq_gaussianPDFReal,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  have hsplit : ∫ t : ℝ, |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t =
      (∫ t in Set.Iio (0 : ℝ),
        |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t) +
      (∫ t in Set.Ioi (0 : ℝ),
        |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t) := by
    have hci : ∫ t in Set.Ici (0 : ℝ),
          |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t =
        ∫ t in Set.Ioi (0 : ℝ),
          |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [← hci, ← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hi_vol.integrableOn hi_vol.integrableOn, Set.Iio_union_Ici, setIntegral_univ]
  have hneg : ∫ t in Set.Iio (0 : ℝ),
        |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t =
      ∫ t in Set.Ioi (0 : ℝ),
        |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun t ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun s ↦ |s| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) s * phi s) t)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, abs_neg, phi_even]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases hlt : t < 0
      · simp [hlt, neg_pos.2 hlt]
      · have hgt : 0 < t := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm ht0)
        simp [hlt, show ¬(0 < -t) by linarith]
  have hpos : ∫ t in Set.Ioi (0 : ℝ),
        |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t =
      ∫ t in Set.Ioi C, t * phi t := by
    rw [setIntegral_congr_set (s := Set.Ioi C) (t := Set.Ici C) Ioi_ae_eq_Ici,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ici, Set.mem_ofPred_eq]
    by_cases hgt : 0 < t
    · simp [hgt, abs_of_pos hgt]
    · by_cases hC0 : C = 0
      · subst hC0
        by_cases h0 : 0 ≤ t
        · have ht0 : t = 0 := le_antisymm (not_lt.1 hgt) h0
          subst ht0
          simp
        · simp [hgt, h0]
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        simp [hgt, show ¬(C ≤ t) by linarith]
  have htail : ∫ t in Set.Ioi C, t * phi t = phi C := by
    have hderiv : ∀ t ∈ Set.Ioi C, HasDerivAt (fun u : ℝ ↦ -phi u) (t * phi t) t := fun t _ ↦ by
      convert (hasDerivAt_phi t).neg using 1
      ring
    have htend : Tendsto (fun u : ℝ ↦ -phi u) atTop (𝓝 0) := by
      have h0 : Tendsto phi atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun u : ℝ ↦ 2 / u ^ 2)
          (eventually_atTop.2 ⟨1, fun u hu ↦ ?_⟩) ?_
        · have hp : 0 ≤ u ^ 2 / 2 := by positivity
          have hexp : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
            have hs := Real.sum_le_exp_of_nonneg hp 2
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial] at hs
            norm_num at hs
            linarith
          rw [Real.norm_eq_abs, abs_of_pos (phi_pos u), phi_def]
          have hinv : Real.exp (-(u ^ 2) / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [hinv]
          have hsqrt : 1 / √(2 * Real.pi) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
            linarith [sqrt_two_pi_gt]
          have hu2 : 0 < u ^ 2 := by positivity
          calc 1 / √(2 * Real.pi) * (Real.exp (u ^ 2 / 2))⁻¹
              ≤ 1 * (Real.exp (u ^ 2 / 2))⁻¹ :=
                mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.2 (Real.exp_pos _).le)
            _ ≤ 2 / u ^ 2 := by
                rw [one_mul, inv_eq_one_div,
                  div_le_div_iff₀ (Real.exp_pos _) hu2]
                linarith
        · simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
            (tendsto_pow_atTop (by decide : 2 ≠ 0))
      simpa using h0.neg
    have hint_tail : IntegrableOn (fun t : ℝ ↦ t * phi t) (Set.Ioi C) := by
      have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
        simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h1
      have heq : (fun t : ℝ ↦ t * phi t) =
          fun t : ℝ ↦ t * (gaussianPDF 0 1 t).toReal := by
        ext t
        rw [gaussianPDF_def, phi_eq_gaussianPDFReal,
          ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
      rw [heq]
      exact h1.integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (hasDerivAt_phi C).neg.continuousAt.continuousWithinAt hderiv hint_tail htend
    simp at hftc
    linarith
  rw [hdens, hsplit, hneg, hpos, htail]
  ring

theorem integral_abs_coord_zero_mul_drStripSet (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * (drStripSet (m + 1) C).indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 2 * phi C := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * (drStripSet (m + 1) C).indicator
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x) =
      fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |x 0| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x 0) := by
    ext x
    simp [drStripSet, Set.indicator_apply]
  rw [hcomp, integral_comp_coord_zero m (fun t : ℝ ↦
    |t| * ({u : ℝ | C ≤ |u|}).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)]
  exact integral_abs_mul_indicator_abs_ge hC

private theorem integrable_abs_coord_zero_mul_indicator (m : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : MeasurableSet S) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * S.indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x)
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|)
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
    have h1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
        Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1)).abs
    exact (measurePreserving_coord_zero m).integrable_comp_of_integrable h1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * S.indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x) =
      S.indicator (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hcomp]
  exact hi0.indicator hS

/-- Exact bathtub energy-deficit identity:
`𝔼 |C - |X_0|| 1_{S ∆ S*}(X) = 𝔼 |X_0| 1_{S*}(X) - 𝔼 |X_0| 1_S(X) + C (γ(S) - γ(S*))`. -/
theorem bathtub_identity (m : ℕ) (C : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : MeasurableSet S) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |C - (|x 0|)| * (symmDiff S (drStripSet (m + 1) C)).indicator
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * (drStripSet (m + 1) C).indicator
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) -
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S.indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) +
    C * ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S -
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real (drStripSet (m + 1) C)) := by
  let Sstar := drStripSet (m + 1) C
  have hSstar : MeasurableSet Sstar := measurableSet_drStripSet (m + 1) C
  have hi_Sstar := integrable_abs_coord_zero_mul_indicator m hSstar
  have hi_S := integrable_abs_coord_zero_mul_indicator m hS
  have hi_C : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      C * (S.indicator (fun _ ↦ (1 : ℝ)) x - Sstar.indicator (fun _ ↦ (1 : ℝ)) x))
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) :=
    (((integrable_const (1 : ℝ)).indicator hS).sub
      ((integrable_const (1 : ℝ)).indicator hSstar)).const_mul C
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      |C - (|x 0|)| * (symmDiff S Sstar).indicator (fun _ ↦ (1 : ℝ)) x =
      (|x 0| * Sstar.indicator (fun _ ↦ (1 : ℝ)) x -
        |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x) +
      C * (S.indicator (fun _ ↦ (1 : ℝ)) x - Sstar.indicator (fun _ ↦ (1 : ℝ)) x) := by
    intro x
    by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ Sstar
    · have hnot : x ∉ symmDiff S Sstar := by simp [symmDiff_def, hxS, hxC]
      simp [hxS, hxC, hnot]
    · have hmem : x ∈ symmDiff S Sstar := by simp [symmDiff_def, hxS, hxC]
      have hlt : |x 0| < C := by
        simp only [Sstar, drStripSet, Set.mem_ofPred_eq, not_le] at hxC
        exact hxC
      simp only [hxS, hxC, hmem, Set.indicator_of_mem, Set.indicator_of_notMem,
        not_false_eq_true, mul_one, mul_zero, sub_zero, zero_sub]
      rw [abs_of_pos (by linarith)]
      ring
    · have hmem : x ∈ symmDiff S Sstar := by simp [symmDiff_def, hxS, hxC]
      have hle : C ≤ |x 0| := by
        simp only [Sstar, drStripSet, Set.mem_ofPred_eq] at hxC
        exact hxC
      simp only [hxS, hxC, hmem, Set.indicator_of_mem, Set.indicator_of_notMem,
        not_false_eq_true, mul_one, mul_zero, sub_zero, zero_sub]
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hnot : x ∉ symmDiff S Sstar := by simp [symmDiff_def, hxS, hxC]
      simp [hxS, hxC, hnot]
  refine (integral_congr_ae (ae_of_all _ hpoint)).trans
    ((integral_add (hi_Sstar.sub hi_S) hi_C).trans ?_)
  dsimp only [Pi.sub_apply]
  rw [integral_sub hi_Sstar hi_S, integral_const_mul,
    integral_sub ((integrable_const (1 : ℝ)).indicator hS)
      ((integrable_const (1 : ℝ)).indicator hSstar),
    integral_indicator hS, integral_indicator hSstar, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]

private theorem gaussianReal_abs_sub_le (C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {u : ℝ | |C - (|u|)| ≤ t} ≤ (4 / √(2 * Real.pi)) * t := by
  have hsub : {u : ℝ | |C - (|u|)| ≤ t} ⊆
      Set.Icc (C - t) (C + t) ∪ Set.Icc (-C - t) (-C + t) := by
    intro u hu
    simp only [Set.mem_ofPred_eq, abs_le] at hu
    simp only [Set.mem_union, Set.mem_Icc]
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0] at hu
      exact Or.inl ⟨by linarith, by linarith⟩
    · push Not at hu0
      rw [abs_of_neg hu0] at hu
      exact Or.inr ⟨by linarith, by linarith⟩
  have hIcc : ∀ a b : ℝ, a ≤ b →
      (gaussianReal 0 1).real (Set.Icc a b) ≤ (1 / √(2 * Real.pi)) * (b - a) := by
    intro a b hab
    have hdiff : Set.Icc a b = Set.Iic b \ Set.Iio a := by
      ext u
      simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
    have hnull : (gaussianReal 0 1) {a} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton a), lintegral_singleton]
      simp
    have hio : (gaussianReal 0 1).real (Set.Iio a) = Phi a := by
      rw [← gaussianReal_Iic_eq_Phi a]
      exact measureReal_congr (Iio_ae_eq_Iic' hnull)
    rw [hdiff, measureReal_sdiff (s₁ := Set.Iic b) (s₂ := Set.Iio a)
      (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.2 hab))
      measurableSet_Iio (measure_ne_top _ _),
      gaussianReal_Iic_eq_Phi, hio, Phi_def, Phi_def]
    have hsub_int : (1 / 2 + ∫ u in (0 : ℝ)..b, phi u) - (1 / 2 + ∫ u in (0 : ℝ)..a, phi u) =
        ∫ u in a..b, phi u := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (integrable_phi.intervalIntegrable (a := 0) (b := a))
        (integrable_phi.intervalIntegrable (a := a) (b := b))
      linarith
    rw [hsub_int]
    have hmono := intervalIntegral.integral_mono_on hab
      integrable_phi.intervalIntegrable intervalIntegrable_const
      (fun u _ ↦ phi_le_inv_sqrt_two_pi u)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have h1 := measureReal_mono hsub
    (measure_ne_top (gaussianReal 0 1) _)
  have h2 := measureReal_union_le (μ := gaussianReal 0 1)
    (Set.Icc (C - t) (C + t)) (Set.Icc (-C - t) (-C + t))
  have hb1 : (gaussianReal 0 1).real (Set.Icc (C - t) (C + t)) ≤
      (2 / √(2 * Real.pi)) * t := by
    have h := hIcc (C - t) (C + t) (by linarith)
    linarith [show (1 / √(2 * Real.pi)) * (C + t - (C - t)) = (2 / √(2 * Real.pi)) * t by ring]
  have hb2 : (gaussianReal 0 1).real (Set.Icc (-C - t) (-C + t)) ≤
      (2 / √(2 * Real.pi)) * t := by
    have h := hIcc (-C - t) (-C + t) (by linarith)
    linarith [show (1 / √(2 * Real.pi)) * (-C + t - (-C - t)) = (2 / √(2 * Real.pi)) * t by ring]
  linarith [show (2 / √(2 * Real.pi)) * t + (2 / √(2 * Real.pi)) * t =
    (4 / √(2 * Real.pi)) * t by ring]

/-- Sharp quantitative bathtub stability (`γ(S ∆ S*) ≤ 3 √ε`). -/
theorem bathtub_stability_three (m : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : MeasurableSet S)
    (hmeas : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S =
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real (drStripSet (m + 1) C))
    (hexp : 2 * phi C - ε ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S.indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real
      (symmDiff S (drStripSet (m + 1) C)) ≤ 3 * √ε := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  let Sstar := drStripSet (m + 1) C
  have hSstar : MeasurableSet Sstar := measurableSet_drStripSet (m + 1) C
  have hsymm_meas : MeasurableSet (symmDiff S Sstar) := hS.symmDiff hSstar
  have hdef : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |C - (|x 0|)| * (symmDiff S Sstar).indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤ ε := by
    rw [bathtub_identity m C hS, hmeas, sub_self, mul_zero, add_zero,
      integral_abs_coord_zero_mul_drStripSet m hC]
    linarith
  have ht_bound : ∀ t : ℝ, 0 < t →
      γ.real (symmDiff S Sstar) ≤ (4 / √(2 * Real.pi)) * t + ε / t := by
    intro t ht
    let A1 : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | |C - (|x 0|)| ≤ t}
    let A2 : Set (EuclideanSpace ℝ (Fin (m + 1))) := symmDiff S Sstar ∩ {x | t < |C - (|x 0|)|}
    have hA1_meas : MeasurableSet A1 :=
      measurableSet_Iic.preimage (continuous_abs.measurable.comp
        (measurable_const.sub (continuous_abs.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable)))
    have hA2_meas : MeasurableSet A2 :=
      hsymm_meas.inter (measurableSet_Ioi.preimage (continuous_abs.measurable.comp
        (measurable_const.sub (continuous_abs.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable))))
    have hcov : symmDiff S Sstar ⊆ A1 ∪ A2 := by
      intro x hx
      by_cases hle : |C - (|x 0|)| ≤ t
      · exact Or.inl hle
      · exact Or.inr ⟨hx, lt_of_not_ge hle⟩
    have hA1_bound : γ.real A1 ≤ (4 / √(2 * Real.pi)) * t := by
      have hpre : A1 = (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹'
          {u : ℝ | |C - (|u|)| ≤ t} := rfl
      have hm1d : MeasurableSet {u : ℝ | |C - (|u|)| ≤ t} :=
        measurableSet_Iic.preimage (continuous_abs.measurable.comp
          (measurable_const.sub continuous_abs.measurable))
      rw [hpre, Measure.real_def,
        (measurePreserving_coord_zero m).measure_preimage hm1d.nullMeasurableSet,
        ← Measure.real_def]
      exact gaussianReal_abs_sub_le C ht.le
    have hi_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        t * A2.indicator (fun _ ↦ (1 : ℝ)) x) γ :=
      ((integrable_const (1 : ℝ)).indicator hA2_meas).const_mul t
    have hi_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |C - (|x 0|)| * (symmDiff S Sstar).indicator (fun _ ↦ (1 : ℝ)) x) γ := by
      have h1 := integrable_abs_coord_zero_mul_indicator m hsymm_meas
      have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          C * (symmDiff S Sstar).indicator (fun _ ↦ (1 : ℝ)) x) γ :=
        ((integrable_const (1 : ℝ)).indicator hsymm_meas).const_mul C
      refine (h2.add h1).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_abs.measurable.comp (measurable_const.sub
          (continuous_abs.measurable.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable))).mul
          (measurable_const.indicator hsymm_meas)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_abs]
        dsimp only [Pi.add_apply]
        by_cases hx : x ∈ symmDiff S Sstar
        · simp only [hx, Set.indicator_of_mem, abs_one, mul_one]
          linarith [abs_sub C (|x 0|), abs_of_nonneg hC, abs_abs (x 0)]
        · simp [hx]
    have hA2_int : t * γ.real A2 ≤ ε := by
      have hmono := integral_mono hi_lhs hi_rhs fun x ↦ ?_
      · rw [integral_const_mul, integral_indicator hA2_meas, setIntegral_const,
          smul_eq_mul, mul_one] at hmono
        exact hmono.trans hdef
      · by_cases hxS : x ∈ symmDiff S Sstar
        · by_cases hxT : t < |C - (|x 0|)|
          · have hxA2 : x ∈ A2 := ⟨hxS, hxT⟩
            simp [hxA2, hxS, hxT.le]
          · have hxA2 : x ∉ A2 := fun h ↦ hxT h.2
            simp [hxA2, hxS, abs_nonneg]
        · have hxA2 : x ∉ A2 := fun h ↦ hxS h.1
          simp [hxA2, hxS]
    have hA2_bound : γ.real A2 ≤ ε / t := by
      rw [le_div_iff₀ ht, mul_comm]
      exact hA2_int
    have hm1 := measureReal_mono hcov (measure_ne_top γ _)
    have hm2 := measureReal_union_le (μ := γ) A1 A2
    linarith
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    have hcoeff_pos : 0 < 4 / √(2 * Real.pi) := by positivity
    let t : ℝ := γ.real (symmDiff S Sstar) / (2 * (4 / √(2 * Real.pi)))
    have ht : 0 < t := div_pos hgt (mul_pos zero_lt_two hcoeff_pos)
    have hb := ht_bound t ht
    rw [zero_div, add_zero] at hb
    have hprod : (4 / √(2 * Real.pi)) * t = γ.real (symmDiff S Sstar) / 2 := by
      dsimp only [t]
      field_simp
    linarith
  · have hsq_pos : 0 < √ε := Real.sqrt_pos.2 hε_pos
    have hb := ht_bound (√ε) hsq_pos
    have hdiv : ε / √ε = √ε := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hε]
    rw [hdiv] at hb
    have hcoeff : 4 / √(2 * Real.pi) + 1 ≤ 3 := by
      have h1 : 4 / √(2 * Real.pi) < 4 / (2506628 / 1000000 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_two_pi_gt
      linarith
    nlinarith

/-- **Lemma 4.4**: Let `S ⊆ ℝ^n` be measurable and
`S* = {x ∈ ℝ^n | |x_0| ≥ C}` with `C ≥ 0` chosen so that `γ(S) = γ(S*) = 2 Φ(-C)`.
If `𝔼_{X ∼ γ} |X_0| 1_S(X) ≥ 2 φ(C) - ε`, then `γ(S ∆ S*) ≤ 4 √ε`. -/
theorem bathtub_stability (m : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : MeasurableSet S)
    (hmeas : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S =
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real (drStripSet (m + 1) C))
    (hexp : 2 * phi C - ε ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S.indicator (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real
      (symmDiff S (drStripSet (m + 1) C)) ≤ 4 * √ε :=
  (bathtub_stability_three m hC hε hS hmeas hexp).trans (by nlinarith [Real.sqrt_nonneg ε])

end BathtubStability

end Papers.arxiv_2603_30039
