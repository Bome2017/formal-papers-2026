module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.BernsteinConvergenceRate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Counterexample: Failure of `O(h²)` Equilibrium Expansion Under Finite First Moment

This module formalizes a counterexample showing that Appendix C (`\label{app:remainders}`,
`\label{thm:rate}`) of Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial
Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), fails to yield an `O(h²)`
equilibrium remainder under finite total mass and finite first spectral moment alone when the second
spectral moment diverges (`∫ γ² dμ = ∞`), under standard Lean axioms.

Specifically, for the completely monotone autocovariance `C(τ) = ∑_{n=0}^∞ 8^{-n} e^{-4^n τ}`
represented by the finite Bernstein measure `μ = ∑_{n=0}^∞ 8^{-n} δ_{4^n}`, we have `C(0) = 8/7`,
finite first moment `∫ γ dμ = 2 < ∞` (so `exists_bernsteinEquilibrium_firstOrder` supplies a
unique local equilibrium branch with first-order convergence rate `c₁`), and infinite second
moment `∫ γ² dμ = ∞`; along `h_k = 4^{-k} → 0⁺`, every root branch `κ_eq` converging to
`χ(σ) = 1` violates `|κ_eq h - (χ(σ) + c₁ h)| ≤ C_rem h²`.

## Main declarations

* `bernsteinEquilibrium_quadratic_expansion_counterexample_of_finiteFirstMoment` (in
  `namespace Papers.«arxiv-2608.07228»`): counterexample establishing finite mass, finite first
  moment, divergence of `∫ γ² dμ`, first-order convergence via
  `exists_bernsteinEquilibrium_firstOrder`, and failure of every `O(h²)` remainder bound along
  `h_k = 4^{-k}`.

## Source correspondence

* `\label{thm:rate}`, `\label{app:remainders}` (`report.tex:1388–1460`):
  `bernsteinEquilibrium_quadratic_expansion_counterexample_of_finiteFirstMoment`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### Failure of `O(h²)` Expansion Under Finite First Moment Alone -/

private lemma unitModeM_one (γ h : ℝ) : unitModeM γ 1 h = unitZeroLag (γ * h) := by
  simp [unitModeM_eq_unitZeroLag_unitPosProd (by norm_num : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2)]

private lemma unitModeX_one (γ h : ℝ) : unitModeX γ 1 h = unitPosProd (γ * h) := by
  simp [unitModeX_def, unitModeCross_eq_unitPosProd]

private lemma abs_unitZeroLag_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |unitZeroLag u - 1| ≤ lemmaRSlopeM 1 * u := by
  simpa [unitModeM_one] using
    (abs_unitModeM_sub_le (γ := 1) (κ := 1) (h := u) zero_le_one (by norm_num) hu).trans
      (min_le_left _ _)

private lemma abs_unitPosProd_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |unitPosProd u - 1| ≤ lemmaRSlopeX 1 * u := by
  simpa [unitModeX_one] using
    (abs_unitModeX_sub_le (γ := 1) (κ := 1) (h := u) zero_le_one (by norm_num) hu).trans
      (min_le_left _ _)

private noncomputable def ctexModeGap (σ u : ℝ) : ℝ :=
  (1 + 2 * σ) * (unitZeroLag u - (1 - u / 3)) - (3 + σ) * (unitPosProd u - (1 - u))

private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (hp : ∀ t > 0, 0 < f' t) {u : ℝ} (hu : 0 < u) : 0 < f u := by
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hu
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn (fun t _ ↦ hf t)
  rw [h0, sub_zero, sub_zero,
    eq_div_iff hu.ne'] at hc_eq; rw [← hc_eq]; exact mul_pos (hp c hc.1) hu

private lemma ctexModeGap_neg {u : ℝ} (hu : 0 < u) : ctexModeGap (sigmaOfChi 1) u < 0 := by
  set σ := sigmaOfChi 1; have hσ : 0 < σ := sigmaOfChi_pos (by norm_num)
  have hpoly : σ * 1 ^ 2 * (σ + 2 - 1) = (2 - 1) ^ 2 :=
    (poly_eq_iff_eq_sigmaOfChi hσ (by norm_num)).mpr rfl
  have hσ_lt : σ < 1 := by nlinarith [sq_pos_of_pos hσ]
  let G : ℝ → ℝ := fun t ↦ (t ^ 3 - t ^ 2 + 1 - 2 * Real.exp (-t) + Real.exp (-2 * t)) -
    σ * (t ^ 3 / 3 - t ^ 2 + 2 * t - 2 + 2 * Real.exp (-t))
  let G1 : ℝ → ℝ := fun t ↦ (3 * t ^ 2 - 2 * t + 2 * Real.exp (-t) - 2 * Real.exp (-2 * t)) -
    σ * (t ^ 2 - 2 * t + 2 - 2 * Real.exp (-t))
  let G2 : ℝ → ℝ := fun t ↦ (6 * t - 2 - 2 * Real.exp (-t) + 4 * Real.exp (-2 * t)) -
    σ * (2 * t - 2 + 2 * Real.exp (-t))
  let G3 : ℝ → ℝ := fun t ↦ 2 * (1 - Real.exp (-t)) * (3 + 4 * Real.exp (-t) - σ)
  have hG1 : ∀ t, HasDerivAt G (G1 t) t := fun t ↦ by
    convert (((((hasDerivAt_pow 3 t).sub (hasDerivAt_pow 2 t)).add (hasDerivAt_const t 1)).sub
      ((hasDerivAt_id t).neg.exp.const_mul 2)).add ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).sub
      ((((((hasDerivAt_pow 3 t).div_const 3).sub (hasDerivAt_pow 2 t)).add
        ((hasDerivAt_id t).const_mul 2)).sub (hasDerivAt_const t 2)).add
        ((hasDerivAt_id t).neg.exp.const_mul 2) |>.const_mul σ) using 1
    · ext x; simp [G]
    · simp only [G1, id_eq, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hG2 : ∀ t, HasDerivAt G1 (G2 t) t := fun t ↦ by
    convert (((((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id t).const_mul 2)).add
      ((hasDerivAt_id t).neg.exp.const_mul 2)).sub
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul 2)).sub
      ((((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)).add
        (hasDerivAt_const t 2)).sub ((hasDerivAt_id t).neg.exp.const_mul 2) |>.const_mul σ)
      using 1
    · ext x; simp [G1]
    · simp only [G2, id_eq, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hG3 : ∀ t, HasDerivAt G2 (G3 t) t := fun t ↦ by
    convert (((((hasDerivAt_id t).const_mul 6).sub (hasDerivAt_const t 2)).sub
      ((hasDerivAt_id t).neg.exp.const_mul 2)).add
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul 4)).sub
      ((((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t 2)).add
        ((hasDerivAt_id t).neg.exp.const_mul 2) |>.const_mul σ) using 1
    · ext x; simp [G2]
    · simp only [G3, id_eq, Pi.neg_apply]
      rw [show (-2 : ℝ) * t = -t + -t by ring, Real.exp_add]; ring
  have hG3_pos : ∀ t > 0, 0 < G3 t := fun t ht ↦ by
    have h1 : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
    have h2 : 0 < 3 + 4 * Real.exp (-t) - σ := by linarith [Real.exp_pos (-t)]
    dsimp [G3]; positivity
  have hG_pos : 0 < G u := pos_of_hasDerivAt_pos hG1 (by simp [G]; norm_num)
    (fun t ht ↦ pos_of_hasDerivAt_pos hG2 (by simp [G1])
      (fun s hs ↦ pos_of_hasDerivAt_pos hG3 (by simp [G2]; norm_num) hG3_pos hs) ht) hu
  have heq : ctexModeGap σ u = -(3 + σ) * (G u / u ^ 2) := by
    rw [ctexModeGap, unitZeroLag_def, unitPosProd_def,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hu.ne',
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hu.ne']
    have he2 : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have h12s : 1 + 2 * σ = σ * (3 + σ) := by linear_combination -hpoly
    dsimp [G]; rw [he2, h12s]; field_simp [hu.ne']; ring
  rw [heq]; exact mul_neg_of_neg_of_pos (by linarith) (div_pos hG_pos (sq_pos_of_pos hu))

private lemma ctexModeGap_nonpos {u : ℝ} (hu : 0 ≤ u) : ctexModeGap (sigmaOfChi 1) u ≤ 0 := by
  rcases hu.eq_or_lt with rfl | hu; · simp [ctexModeGap]
  · exact (ctexModeGap_neg hu).le

private lemma abs_ctexModeGap_le {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) :
    |ctexModeGap σ u| ≤ ((1 + 2 * σ) * (lemmaRSlopeM 1 + 1 / 3) +
      (3 + σ) * (lemmaRSlopeX 1 + 1)) * u := by
  have h1 : |unitZeroLag u - (1 - u / 3)| ≤ (lemmaRSlopeM 1 + 1 / 3) * u := by
    rw [show unitZeroLag u - (1 - u / 3) = (unitZeroLag u - 1) + u / 3 by ring]
    have h := abs_add_le (unitZeroLag u - 1) (u / 3)
    rw [abs_of_nonneg (div_nonneg hu zero_le_three)] at h; linarith [abs_unitZeroLag_sub_one_le hu]
  have h2 : |unitPosProd u - (1 - u)| ≤ (lemmaRSlopeX 1 + 1) * u := by
    rw [show unitPosProd u - (1 - u) = (unitPosProd u - 1) + u by ring]
    have h := abs_add_le (unitPosProd u - 1) u; rw [abs_of_nonneg hu] at h
    linarith [abs_unitPosProd_sub_one_le hu]
  have htri := abs_sub ((1 + 2 * σ) * (unitZeroLag u - (1 - u / 3)))
    ((3 + σ) * (unitPosProd u - (1 - u)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + 2 * σ),
    abs_of_nonneg (by linarith : 0 ≤ 3 + σ)] at htri
  dsimp [ctexModeGap]; nlinarith

private lemma abs_unitMode_sub_one_le {γ κ h : ℝ} (hγ : 0 ≤ γ)
    (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) (hh : 0 ≤ h) :
    |(unitModeM γ κ h - 1 / κ ^ 2) - (unitModeM γ 1 h - 1)| ≤
        (4 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * |κ - 1| * (γ * h) ∧
    |(unitModeX γ κ h - 1 / κ ^ 2) - (unitModeX γ 1 h - 1)| ≤
        (5 * lemmaRSlopeM 1 + 72 * lemmaRSlopeX 1 + 36) * |κ - 1| * (γ * h) := by
  set u := γ * h; have hu : 0 ≤ u := mul_nonneg hγ hh
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hκpos : 0 < κ := hκ_Ioo.1; have h2κ : 0 < 2 - κ := sub_pos.mpr hκ_Ioo.2
  have hRM1 : 0 ≤ lemmaRSlopeM 1 := (lemmaRSlopeM_pos (by norm_num)).le
  have hRX1 : 0 ≤ lemmaRSlopeX 1 := (lemmaRSlopeX_pos (by norm_num)).le
  have hb_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hb_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdb : |Real.exp (-u) - 1| ≤ u := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp (-u)]
  have hdF := abs_unitZeroLag_sub_one_le hu; have hdG := abs_unitPosProd_sub_one_le hu
  have ha1 : |1 - κ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have ha1' : |κ - 1| ≤ 1 := by rw [abs_sub_comm]; linarith
  have hκ_le : |κ| ≤ 2 := by rw [abs_of_pos hκpos]; linarith [hκ.2]
  have hq_ge : 1 / 2 ≤ 1 - (1 - κ) * Real.exp (-u) := by
    have h1 : |(1 - κ) * Real.exp (-u)| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos hb_pos]; nlinarith
    linarith [(abs_le.mp h1).2]
  have hq_pos : 0 < 1 - (1 - κ) * Real.exp (-u) := by linarith
  have hkp : 1 / 4 ≤ κ * (2 - κ) := by nlinarith [hκ.1, hκ.2]
  have hden1_ge : 1 / 16 ≤ κ ^ 2 * (2 - κ) * (1 - (1 - κ) * Real.exp (-u)) :=
    (by norm_num : (1 : ℝ) / 16 = (1 / 4 * (1 / 2)) * (1 / 2)) ▸ mul_le_mul
      (mul_le_mul (by nlinarith [hκ.1]) (by linarith [hκ.2]) (by norm_num) (by positivity))
      hq_ge (by norm_num) (by positivity)
  have hden2_ge : 1 / 4 ≤ κ * (1 - (1 - κ) * Real.exp (-u)) := by nlinarith [hκ.1]
  have hM_id : (unitModeM γ κ h - 1 / κ ^ 2) - (unitModeM γ 1 h - 1) =
      (κ - 1) ^ 2 / (κ * (2 - κ)) * (unitZeroLag u - 1) +
        2 * (1 - κ) * (κ * (unitPosProd u - 1) + (1 - κ) * (Real.exp (-u) - 1)) /
          (κ ^ 2 * (2 - κ) * (1 - (1 - κ) * Real.exp (-u))) := by
    rw [unitModeM_eq_unitZeroLag_unitPosProd hκ_Ioo, unitModeM_one,
      show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring, show -γ * h = -u by ring]
    field_simp [hκpos.ne', h2κ.ne', hq_pos.ne']; ring
  have hM_t1 : |(κ - 1) ^ 2 / (κ * (2 - κ)) * (unitZeroLag u - 1)| ≤
      4 * lemmaRSlopeM 1 * |κ - 1| * u := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (mul_pos hκpos h2κ)]
    have hdiv : |κ - 1| ^ 2 / (κ * (2 - κ)) ≤ 4 * |κ - 1| := by
      rw [div_le_iff₀ (mul_pos hκpos h2κ), sq]
      calc |κ - 1| * |κ - 1| ≤ |κ - 1| * 1 := by gcongr
        _ ≤ |κ - 1| * (4 * (κ * (2 - κ))) := by gcongr; linarith
        _ = 4 * |κ - 1| * (κ * (2 - κ)) := by ring
    exact (mul_le_mul hdiv hdF (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hM_t2 : |2 * (1 - κ) * (κ * (unitPosProd u - 1) + (1 - κ) * (Real.exp (-u) - 1)) /
      (κ ^ 2 * (2 - κ) * (1 - (1 - κ) * Real.exp (-u)))| ≤
      (64 * lemmaRSlopeX 1 + 32) * |κ - 1| * u := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity :
        0 < κ ^ 2 * (2 - κ) * (1 - (1 - κ) * Real.exp (-u)))]
    have hin : |κ * (unitPosProd u - 1) + (1 - κ) * (Real.exp (-u) - 1)| ≤
        (2 * lemmaRSlopeX 1 + 1) * u := by
      have htri := abs_add_le (κ * (unitPosProd u - 1)) ((1 - κ) * (Real.exp (-u) - 1))
      rw [abs_mul, abs_mul] at htri
      linarith [mul_le_mul hκ_le hdG (abs_nonneg _) zero_le_two,
        mul_le_mul (by linarith : |1 - κ| ≤ 1) hdb (abs_nonneg _) zero_le_one]
    have hnum : 2 * |1 - κ| * |κ * (unitPosProd u - 1) + (1 - κ) * (Real.exp (-u) - 1)| ≤
        2 * |κ - 1| * ((2 * lemmaRSlopeX 1 + 1) * u) := by rw [abs_sub_comm]; gcongr
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hden1_ge).trans_eq (by ring)
  have hM_bnd : |(unitModeM γ κ h - 1 / κ ^ 2) - (unitModeM γ 1 h - 1)| ≤
      (4 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * |κ - 1| * u := by
    rw [hM_id]; exact (abs_add_le _ _).trans (by linarith)
  have hX_id : (unitModeX γ κ h - 1 / κ ^ 2) - (unitModeX γ 1 h - 1) =
      (1 - κ) * (unitModeM γ κ h - 1 / κ ^ 2) +
        (1 - κ) * ((Real.exp (-u) - 1) + κ * Real.exp (-u) * (unitPosProd u - 1)) /
          (κ * (1 - (1 - κ) * Real.exp (-u))) := by
    rw [unitModeX_def, unitModeCross_eq_unitPosProd, unitModeX_one, show -γ * h = -u by ring]
    field_simp [hκpos.ne', hq_pos.ne']; ring
  have hX_t1 : |(1 - κ) * (unitModeM γ κ h - 1 / κ ^ 2)| ≤
      (5 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * |κ - 1| * u := by
    have hM_cur : |unitModeM γ κ h - 1 / κ ^ 2| ≤
        (5 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * u := by
      have h1 := abs_add_le ((unitModeM γ κ h - 1 / κ ^ 2) - (unitModeM γ 1 h - 1))
        (unitModeM γ 1 h - 1)
      rw [show (unitModeM γ κ h - 1 / κ ^ 2 - (unitModeM γ 1 h - 1)) + (unitModeM γ 1 h - 1) =
        unitModeM γ κ h - 1 / κ ^ 2 by ring] at h1
      have h2 : |unitModeM γ 1 h - 1| ≤ lemmaRSlopeM 1 * u := by simpa [unitModeM_one] using hdF
      have h3 : (4 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * |κ - 1| * u ≤
          (4 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32) * 1 * u := by gcongr
      linarith
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hM_cur (abs_nonneg _)).trans_eq (by ring)
  have hX_t2 : |(1 - κ) * ((Real.exp (-u) - 1) + κ * Real.exp (-u) * (unitPosProd u - 1)) /
      (κ * (1 - (1 - κ) * Real.exp (-u)))| ≤ (4 + 8 * lemmaRSlopeX 1) * |κ - 1| * u := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hκpos hq_pos)]
    have hin : |(Real.exp (-u) - 1) + κ * Real.exp (-u) * (unitPosProd u - 1)| ≤
        (1 + 2 * lemmaRSlopeX 1) * u := by
      have htri := abs_add_le (Real.exp (-u) - 1) (κ * Real.exp (-u) * (unitPosProd u - 1))
      rw [abs_mul, abs_mul, abs_of_pos hb_pos] at htri
      have h_a : |κ| * Real.exp (-u) * |unitPosProd u - 1| ≤ 2 * 1 * (lemmaRSlopeX 1 * u) := by
        gcongr
      linarith
    have hnum : |1 - κ| * |(Real.exp (-u) - 1) + κ * Real.exp (-u) * (unitPosProd u - 1)| ≤
        |κ - 1| * ((1 + 2 * lemmaRSlopeX 1) * u) := by rw [abs_sub_comm]; gcongr
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hden2_ge).trans_eq (by ring)
  exact ⟨hM_bnd, by rw [hX_id]; exact (abs_add_le _ _).trans (by linarith)⟩

private lemma bernsteinMhat_sub_scaling_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s_e : ℝ)
    {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    bernsteinMhat μ s_e κ h - scalingMomentM (μ.real Set.univ) s_e κ =
      ∫ γ : ℝ≥0, (unitModeM (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ := by
  rw [bernsteinMhat_def, scalingMomentM_def, integral_sub
    (integrable_unitMode_nnreal μ hκ hh).1 (integrable_const _), integral_const, smul_eq_mul]; ring

private lemma bernsteinXhat_sub_scaling_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s_e : ℝ)
    {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    bernsteinXhat μ s_e κ h - scalingMomentX (μ.real Set.univ) s_e κ =
      ∫ γ : ℝ≥0, (unitModeX (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ := by
  rw [bernsteinXhat_def, scalingMomentX_def, scalingMomentM_def, integral_sub
    (integrable_unitMode_nnreal μ hκ hh).2 (integrable_const _), integral_const, smul_eq_mul]
  field_simp [hκ.1.ne', (sub_pos.mpr hκ.2).ne']; ring

private lemma abs_one_sub_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 - Real.exp (-x) - x| ≤ x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx_pos; · simp
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t) - t ^ 2 / 2
  have hf : ∀ t : ℝ, HasDerivAt f (-Real.exp (-t) + 1 - t) t := fun t ↦ by
    convert (((hasDerivAt_id t).neg.exp).sub ((hasDerivAt_const t 1).sub
      (hasDerivAt_id t))).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
    · ext y; simp [f]
    · simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hx_pos
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn (fun t _ ↦ hf t)
  rw [show f 0 = 0 by simp [f], sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hc_eq
  have hfx : f x ≤ 0 := by
    rw [← hc_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.add_one_le_exp (-c)]) hx_pos.le
  rw [show 1 - Real.exp (-x) - x = -(Real.exp (-x) - (1 - x)) by ring, abs_neg,
    abs_of_nonneg (by linarith [Real.add_one_le_exp (-x)])]
  dsimp [f] at hfx; linarith [sq_nonneg x]

private lemma abs_integral_unitMode_diff_le {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) {u : ℝ → ℝ → ℝ → ℝ} {C κ h : ℝ}
    (hu_k : Integrable (fun γ : ℝ≥0 ↦ u (γ : ℝ) κ h) μ)
    (hu_1 : Integrable (fun γ : ℝ≥0 ↦ u (γ : ℝ) 1 h) μ)
    (hbnd : ∀ γ : ℝ≥0, |(u (γ : ℝ) κ h - 1 / κ ^ 2) - (u (γ : ℝ) 1 h - 1)| ≤
      C * |κ - 1| * ((γ : ℝ) * h)) :
    |(∫ γ : ℝ≥0, (u (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ) - (∫ γ : ℝ≥0, (u (γ : ℝ) 1 h - 1) ∂μ)| ≤
      C * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * |κ - 1| * h := by
  have hf : Integrable (fun γ : ℝ≥0 ↦ u (γ : ℝ) κ h - 1 / κ ^ 2) μ := hu_k.sub (integrable_const _)
  have hg : Integrable (fun γ : ℝ≥0 ↦ u (γ : ℝ) 1 h - 1) μ := hu_1.sub (integrable_const _)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  calc ‖∫ γ : ℝ≥0, ((u (γ : ℝ) κ h - 1 / κ ^ 2) - (u (γ : ℝ) 1 h - 1)) ∂μ‖
      ≤ ∫ γ : ℝ≥0, ‖(u (γ : ℝ) κ h - 1 / κ ^ 2) - (u (γ : ℝ) 1 h - 1)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ γ : ℝ≥0, (C * |κ - 1| * h) * (γ : ℝ) ∂μ :=
        integral_mono (hf.sub hg).norm (hL.const_mul _) fun γ ↦
          (by simpa [Real.norm_eq_abs] using (hbnd γ).trans_eq (by ring))
    _ = _ := by rw [integral_const_mul]; ring

private lemma abs_mul_lip {x x₀ y y₀ Cx Cy Bx By₀ t : ℝ} (hx : |x - x₀| ≤ Cx * t)
    (hy : |y - y₀| ≤ Cy * t) (hxB : |x| ≤ Bx) (hy0 : |y₀| ≤ By₀) :
    |x * y - x₀ * y₀| ≤ (Bx * Cy + By₀ * Cx) * t := by
  rw [show x * y - x₀ * y₀ = x * (y - y₀) + (x - x₀) * y₀ by ring]
  have h1 : 0 ≤ Cx * t := (abs_nonneg _).trans hx; have h2 : 0 ≤ Cy * t := (abs_nonneg _).trans hy
  have hBx : 0 ≤ Bx := (abs_nonneg _).trans hxB; have hBy0 : 0 ≤ By₀ := (abs_nonneg _).trans hy0
  calc |x * (y - y₀) + (x - x₀) * y₀| ≤ |x| * |y - y₀| + |x - x₀| * |y₀| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ Bx * (Cy * t) + (Cx * t) * By₀ := by gcongr
    _ = _ := by ring

private lemma abs_scalingMoment_diff_le {C₀ s_e t : ℝ} (hC₀ : 0 ≤ C₀) (hs : 0 ≤ s_e)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    |scalingMomentM C₀ s_e t - scalingMomentM C₀ s_e 1| ≤ (12 * C₀ + 4 * s_e) * |t - 1| ∧
    |scalingMomentX C₀ s_e t - scalingMomentX C₀ s_e 1| ≤ (12 * C₀ + 4 * s_e) * |t - 1| := by
  have htp : 0 < t := by linarith [ht.1]
  have ht2 : 0 < 2 - t := by linarith [ht.2]
  have hsq : 1 / 4 ≤ t ^ 2 := by nlinarith [ht.1]
  have hprod : 1 / 4 ≤ t * (2 - t) := by nlinarith [ht.1, ht.2]
  have ha1 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht1 : |t + 1| ≤ 3 := by rw [abs_of_pos (by linarith)]; linarith [ht.2]
  have hM : |scalingMomentM C₀ s_e t| ≤ 4 * C₀ + 4 * s_e := by
    rw [scalingMomentM_def, abs_of_nonneg (by positivity)]
    linarith [div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [hC₀] :
        C₀ ≤ 4 * C₀ * t ^ 2),
      div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [hs] :
        s_e ≤ 4 * s_e * (t * (2 - t)))]
  refine ⟨?_, ?_⟩
  · rw [scalingMomentM_def, scalingMomentM_def, show C₀ / t ^ 2 + s_e / (t * (2 - t)) -
        (C₀ / 1 ^ 2 + s_e / (1 * (2 - 1))) = C₀ * (-(t - 1) * (t + 1) / t ^ 2) +
        s_e * ((t - 1) ^ 2 / (t * (2 - t))) by field_simp [htp.ne', ht2.ne']; ring]
    have h1 : |-(t - 1) * (t + 1) / t ^ 2| ≤ 12 * |t - 1| := by
      rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos htp]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [abs_nonneg (t - 1)])
    have h2 : |(t - 1) ^ 2 / (t * (2 - t))| ≤ 4 * |t - 1| := by
      rw [abs_div, abs_pow, abs_of_pos (mul_pos htp ht2), sq]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [abs_nonneg (t - 1)])
    have htri := abs_add_le (C₀ * (-(t - 1) * (t + 1) / t ^ 2))
      (s_e * ((t - 1) ^ 2 / (t * (2 - t))))
    rw [abs_mul, abs_mul, abs_of_nonneg hC₀, abs_of_nonneg hs] at htri; nlinarith
  · rw [scalingMomentX_def, scalingMomentX_def, show (1 - t) * scalingMomentM C₀ s_e t + C₀ / t -
        ((1 - 1) * scalingMomentM C₀ s_e 1 + C₀ / 1) =
        (1 - t) * scalingMomentM C₀ s_e t + C₀ * ((1 - t) / t) by field_simp [htp.ne']; ring]
    have htri := abs_add_le ((1 - t) * scalingMomentM C₀ s_e t) (C₀ * ((1 - t) / t))
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hC₀, abs_of_pos htp, abs_sub_comm] at htri
    have h1 := mul_le_mul_of_nonneg_left hM (abs_nonneg (t - 1))
    have h2 : |t - 1| / t ≤ 2 * |t - 1| :=
      div_le_of_le_mul₀ htp.le (by positivity) (by nlinarith [ht.1, abs_nonneg (t - 1)])
    nlinarith [abs_nonneg (t - 1)]

private lemma abs_bernsteinPhi_lip_pure {q r B LDM LDX CML CXL ρ : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hLDM : 0 ≤ LDM) (hLDX : 0 ≤ LDX)
    (hCML : 0 ≤ CML) (hCXL : 0 ≤ CXL) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (M0k M01 Mhk Mh1 X0k X01 Xhk Xh1 β κ h : ℝ),
      0 ≤ h → h ≤ 1 → κ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) → |M01| ≤ B → |X01| ≤ B →
      |M0k - M01| ≤ B * |κ - 1| → |X0k - X01| ≤ B * |κ - 1| →
      |Mhk - M0k| ≤ LDM * h → |Mh1 - M01| ≤ LDM * h →
      |Xhk - X0k| ≤ LDX * h → |Xh1 - X01| ≤ LDX * h →
      |(Mhk - M0k) - (Mh1 - M01)| ≤ CML * |κ - 1| * h →
      |(Xhk - X0k) - (Xh1 - X01)| ≤ CXL * |κ - 1| * h →
      0 < β → β ≤ 1 → |1 - β| ≤ ρ * h →
      |((κ * (Mhk + M0k) - β * κ ^ 2 * Xhk) * (Mhk - M0k) +
          (-κ * β * (Xhk + X0k) - β * κ ^ 2 * M0k) * (Xhk - X0k) +
          (κ * X0k ^ 2 + κ ^ 2 * M0k * X0k) * (1 - β) - β * (q * h ^ 2 / r) * Mhk * Xhk) -
       ((1 * (Mh1 + M01) - β * 1 ^ 2 * Xh1) * (Mh1 - M01) +
          (-1 * β * (Xh1 + X01) - β * 1 ^ 2 * M01) * (Xh1 - X01) +
          (1 * X01 ^ 2 + 1 ^ 2 * M01 * X01) * (1 - β) -
          β * (q * h ^ 2 / r) * Mh1 * Xh1)| ≤ C * |κ - 1| * h := by
  let M := 2 * B + LDM + LDX; let KM := CML + M; let KX := CXL + M
  let Ca1 := (2 * (KM + M) + 2 * M) + (4 * KX + 3 * M)
  let Ca2 := (2 * (KX + M) + 2 * M) + (4 * M + 3 * M)
  let Ca3 := (2 * (2 * M ^ 2) + M ^ 2) + (4 * (2 * M ^ 2) + 3 * M ^ 2)
  let C := (8 * M * CML + Ca1 * LDM) + (8 * M * CXL + Ca2 * LDX) +
    Ca3 * ρ + (|q| / r) * (M * KX + M * KM) + 1
  refine ⟨C, by dsimp [C, Ca1, Ca2, Ca3, KM, KX, M]; positivity,
    fun M0k M01 Mhk Mh1 X0k X01 Xhk Xh1 β κ h hh0 hh1 hκ hM01B hX01B hM0dB hX0dB
      hdMk hdM1 hdXk hdX1 hdMd hdXd hβp hβl h1mβ ↦ ?_⟩
  have hadd : ∀ {u v e1 e2 : ℝ}, |u - v| ≤ e1 → |v| ≤ e2 → |u| ≤ e1 + e2 := by
    intro u v e1 e2 h1 h2; have := abs_add_le (u - v) v; rw [sub_add_cancel] at this; linarith
  have hκ_half : |κ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hM01 : |M01| ≤ M := by dsimp [M]; linarith
  have hX01 : |X01| ≤ M := by dsimp [M]; linarith
  have hM0d : |M0k - M01| ≤ M * |κ - 1| :=
    hM0dB.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _))
  have hX0d : |X0k - X01| ≤ M * |κ - 1| :=
    hX0dB.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _))
  have hM0k2B : |M0k| ≤ 2 * B := by
    have := hadd hM0dB hM01B; have := mul_le_of_le_one_right hB hκ_half; linarith
  have hX0k2B : |X0k| ≤ 2 * B := by
    have := hadd hX0dB hX01B; have := mul_le_of_le_one_right hB hκ_half; linarith
  have hM0k : |M0k| ≤ M := by dsimp [M]; linarith
  have hX0k : |X0k| ≤ M := by dsimp [M]; linarith
  have hMh1 : |Mh1| ≤ M := by
    have := hadd hdM1 hM01B; have := mul_le_of_le_one_right hLDM hh1; dsimp [M]; linarith
  have hXh1 : |Xh1| ≤ M := by
    have := hadd hdX1 hX01B; have := mul_le_of_le_one_right hLDX hh1; dsimp [M]; linarith
  have hMhk : |Mhk| ≤ M := by
    have := hadd hdMk hM0k2B; have := mul_le_of_le_one_right hLDM hh1; dsimp [M]; linarith
  have hXhk : |Xhk| ≤ M := by
    have := hadd hdXk hX0k2B; have := mul_le_of_le_one_right hLDX hh1; dsimp [M]; linarith
  have hκ_abs : |κ| ≤ 2 := by rw [abs_of_pos (by linarith [hκ.1])]; linarith [hκ.2]
  have hβ_abs : |β| ≤ 1 := (abs_of_pos hβp).symm ▸ hβl
  have hκsq_abs : |κ ^ 2| ≤ 4 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hκ_abs 2).trans_eq (by norm_num)
  have hβκsq : |β * κ ^ 2| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul hβ_abs hκsq_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
  have hκβ : |κ * β| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul hκ_abs hβ_abs (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
  have hκsq : |κ ^ 2 - 1 ^ 2| ≤ 3 * |κ - 1| := by
    have h3 : |κ + 1| ≤ 3 := by rw [abs_of_pos (by linarith [hκ.1])]; linarith [hκ.2]
    rw [show κ ^ 2 - 1 ^ 2 = (κ - 1) * (κ + 1) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_eq (mul_comm _ 3)
  have hMhd : |Mhk - Mh1| ≤ KM * |κ - 1| := by
    rw [show Mhk - Mh1 = ((Mhk - M0k) - (Mh1 - M01)) + (M0k - M01) by ring]
    have := hdMd.trans (mul_le_of_le_one_right (by positivity) hh1)
    exact (abs_add_le _ _).trans (by dsimp [KM]; linarith)
  have hXhd : |Xhk - Xh1| ≤ KX * |κ - 1| := by
    rw [show Xhk - Xh1 = ((Xhk - X0k) - (Xh1 - X01)) + (X0k - X01) by ring]
    have := hdXd.trans (mul_le_of_le_one_right (by positivity) hh1)
    exact (abs_add_le _ _).trans (by dsimp [KX]; linarith)
  have hMs : |(Mhk + M0k) - (Mh1 + M01)| ≤ (KM + M) * |κ - 1| := by
    rw [show (Mhk + M0k) - (Mh1 + M01) = (Mhk - Mh1) + (M0k - M01) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hXs : |(Xhk + X0k) - (Xh1 + X01)| ≤ (KX + M) * |κ - 1| := by
    rw [show (Xhk + X0k) - (Xh1 + X01) = (Xhk - Xh1) + (X0k - X01) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hsumM1 : |Mh1 + M01| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hsumX1 : |Xh1 + X01| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hβκ_d : |β * κ ^ 2 - β * 1 ^ 2| ≤ 3 * |κ - 1| := by
    rw [show β * κ ^ 2 - β * 1 ^ 2 = β * (κ ^ 2 - 1 ^ 2) by ring, abs_mul]
    exact (mul_le_mul hβ_abs hκsq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hκβ_d : |κ * β - 1 * β| ≤ 1 * |κ - 1| := by
    rw [show κ * β - 1 * β = (κ - 1) * β by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left hβ_abs (abs_nonneg _)).trans_eq (by ring)
  set a1k := κ * (Mhk + M0k) - β * κ ^ 2 * Xhk; set a11 := 1 * (Mh1 + M01) - β * 1 ^ 2 * Xh1
  set a2k := -κ * β * (Xhk + X0k) - β * κ ^ 2 * M0k
  set a21 := -1 * β * (Xh1 + X01) - β * 1 ^ 2 * M01
  set a3k := κ * X0k ^ 2 + κ ^ 2 * M0k * X0k; set a31 := 1 * X01 ^ 2 + 1 ^ 2 * M01 * X01
  set dMk := Mhk - M0k; set dM1 := Mh1 - M01; set dXk := Xhk - X0k; set dX1 := Xh1 - X01
  have ha1_b : |a1k| ≤ 8 * M := by
    have hs : |Mhk + M0k| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    dsimp only [a1k]
    calc _ ≤ |κ| * |Mhk + M0k| + |β * κ ^ 2| * |Xhk| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 2 * (2 * M) + 4 * M := by gcongr
      _ = _ := by ring
  have ha2_b : |a2k| ≤ 8 * M := by
    have hs : |Xhk + X0k| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    have h2 : |-κ| ≤ 2 := by rw [abs_neg]; exact hκ_abs
    dsimp only [a2k]
    calc _ ≤ |-κ| * |β| * |Xhk + X0k| + |β * κ ^ 2| * |M0k| :=
        (abs_sub _ _).trans_eq (by simp only [abs_mul])
      _ ≤ 2 * 1 * (2 * M) + 4 * M := by gcongr
      _ = _ := by ring
  have ha1_d : |a1k - a11| ≤ Ca1 * |κ - 1| := by
    have h1 := abs_mul_lip (show |κ - 1| ≤ 1 * |κ - 1| by rw [one_mul]) hMs hκ_abs hsumM1
    have h2 := abs_mul_lip hβκ_d hXhd hβκsq hXh1
    rw [show a1k - a11 = (κ * (Mhk + M0k) - 1 * (Mh1 + M01)) -
      (β * κ ^ 2 * Xhk - β * 1 ^ 2 * Xh1) by dsimp only [a1k, a11]; ring]
    exact (abs_sub _ _).trans (by dsimp [Ca1]; linarith)
  have ha2_d : |a2k - a21| ≤ Ca2 * |κ - 1| := by
    have h1 := abs_mul_lip hκβ_d hXs hκβ hsumX1
    have h2 := abs_mul_lip hβκ_d hM0d hβκsq hM01
    rw [show a2k - a21 = -((κ * β * (Xhk + X0k) - 1 * β * (Xh1 + X01)) +
      (β * κ ^ 2 * M0k - β * 1 ^ 2 * M01)) by dsimp only [a2k, a21]; ring, abs_neg]
    exact (abs_add_le _ _).trans (by dsimp [Ca2]; linarith)
  have hXsq : |X0k ^ 2 - X01 ^ 2| ≤ 2 * M ^ 2 * |κ - 1| := by
    have hs : |X0k + X01| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    rw [show X0k ^ 2 - X01 ^ 2 = (X0k - X01) * (X0k + X01) by ring, abs_mul]
    exact (mul_le_mul hX0d hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hMX : |M0k * X0k - M01 * X01| ≤ 2 * M ^ 2 * |κ - 1| :=
    (abs_mul_lip hM0d hX0d hM0k hX01).trans_eq (by ring)
  have ha3_d : |a3k - a31| ≤ Ca3 * |κ - 1| := by
    have h1 := abs_mul_lip (show |κ - 1| ≤ 1 * |κ - 1| by rw [one_mul]) hXsq hκ_abs
      (show |X01 ^ 2| ≤ M ^ 2 by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hX01 2)
    have h2 := abs_mul_lip hκsq hMX hκsq_abs (show |M01 * X01| ≤ M ^ 2 by
      rw [abs_mul]; exact (mul_le_mul hM01 hX01 (abs_nonneg _) hM_nn).trans_eq (sq M).symm)
    rw [show a3k - a31 = (κ * X0k ^ 2 - 1 * X01 ^ 2) +
      (κ ^ 2 * (M0k * X0k) - 1 ^ 2 * (M01 * X01)) by dsimp only [a3k, a31]; ring]
    exact (abs_add_le _ _).trans (by dsimp [Ca3]; linarith)
  have ht1 : |a1k * dMk - a11 * dM1| ≤ (8 * M * CML + Ca1 * LDM) * |κ - 1| * h := by
    rw [show a1k * dMk - a11 * dM1 = a1k * (dMk - dM1) + (a1k - a11) * dM1 by ring]
    calc _ ≤ |a1k| * |dMk - dM1| + |a1k - a11| * |dM1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (8 * M) * (CML * |κ - 1| * h) + (Ca1 * |κ - 1|) * (LDM * h) := by gcongr
      _ = _ := by ring
  have ht2 : |a2k * dXk - a21 * dX1| ≤ (8 * M * CXL + Ca2 * LDX) * |κ - 1| * h := by
    rw [show a2k * dXk - a21 * dX1 = a2k * (dXk - dX1) + (a2k - a21) * dX1 by ring]
    calc _ ≤ |a2k| * |dXk - dX1| + |a2k - a21| * |dX1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (8 * M) * (CXL * |κ - 1| * h) + (Ca2 * |κ - 1|) * (LDX * h) := by gcongr
      _ = _ := by ring
  have ht3 : |(a3k - a31) * (1 - β)| ≤ Ca3 * ρ * |κ - 1| * h := by
    rw [abs_mul]; exact (mul_le_mul ha3_d h1mβ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |β * (q * h ^ 2 / r) * (Mhk * Xhk - Mh1 * Xh1)| ≤
      (|q| / r) * (M * KX + M * KM) * |κ - 1| * h := by
    have hMXh := abs_mul_lip hMhd hXhd hMhk hXh1
    have hhq : h ^ 2 ≤ h := by simpa [sq] using mul_le_mul_of_nonneg_left hh1 hh0
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos hβp, abs_of_pos hr, abs_of_nonneg hh0]
    calc β * (|q| * h ^ 2 / r) * |Mhk * Xhk - Mh1 * Xh1| ≤
          1 * (|q| * h / r) * ((M * KX + M * KM) * |κ - 1|) := by gcongr
      _ = _ := by ring
  change |(a1k * dMk + a2k * dXk + a3k * (1 - β) - β * (q * h ^ 2 / r) * Mhk * Xhk) -
    (a11 * dM1 + a21 * dX1 + a31 * (1 - β) - β * (q * h ^ 2 / r) * Mh1 * Xh1)| ≤ _
  rw [show (a1k * dMk + a2k * dXk + a3k * (1 - β) - β * (q * h ^ 2 / r) * Mhk * Xhk) -
      (a11 * dM1 + a21 * dX1 + a31 * (1 - β) - β * (q * h ^ 2 / r) * Mh1 * Xh1) =
    (a1k * dMk - a11 * dM1) + (a2k * dXk - a21 * dX1) + (a3k - a31) * (1 - β) -
      β * (q * h ^ 2 / r) * (Mhk * Xhk - Mh1 * Xh1) by ring]
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hpos : 0 ≤ |κ - 1| * h := mul_nonneg (abs_nonneg _) hh0
  calc _ ≤ |a1k * dMk - a11 * dM1| + |a2k * dXk - a21 * dX1| + |(a3k - a31) * (1 - β)| +
        |β * (q * h ^ 2 / r) * (Mhk * Xhk - Mh1 * Xh1)| := htri _ _ _ _
    _ ≤ (8 * M * CML + Ca1 * LDM) * |κ - 1| * h + (8 * M * CXL + Ca2 * LDX) * |κ - 1| * h +
        Ca3 * ρ * |κ - 1| * h + (|q| / r) * (M * KX + M * KM) * |κ - 1| * h :=
      add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ ≤ _ + |κ - 1| * h := le_add_of_nonneg_right hpos
    _ = C * |κ - 1| * h := by dsimp [C]; ring

private lemma bernsteinPhi_at_one_gap {ρ q r : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hC₀ : 0 < μ.real Set.univ) (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ)
    (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let C₀ := μ.real Set.univ; let σ := sigmaOfChi 1
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀
    ∃ C > 0, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      |(bernsteinEquilibriumPhi ρ q r μ (σ * C₀) h 1 - limitEquilibriumPhi C₀ (σ * C₀) 1) -
          h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 -
          C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ| ≤ C * h ^ 2 := by
  intro C₀ σ γ_bar
  have hσ : 0 < σ := sigmaOfChi_pos (by norm_num)
  set s_e : ℝ := σ * C₀; set L : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂μ
  have hL_nn : 0 ≤ L := integral_nonneg fun γ ↦ γ.2
  have h1m : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by norm_num
  have h1o : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  obtain ⟨DM, hDM, hDM_b⟩ := exists_uniform_bernsteinMhat_bound μ hL s_e
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  obtain ⟨DX, hDX, hDX_b⟩ := exists_uniform_bernsteinXhat_bound μ hL s_e
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  let M01 := C₀ * (1 + σ); let X01 := C₀
  let C : ℝ := (L * DM + ρ * C₀ + L * DX) * (L * DM) +
    (ρ * (2 * X01 + M01) + L * DX) * (L * DX) + C₀ ^ 2 * (2 + σ) * ρ ^ 2 +
    (|q| / r) * (M01 + L * DM) * (X01 + L * DX) + 1
  refine ⟨C, by dsimp [C, M01, X01]; positivity, fun h hh ↦ ?_⟩
  set Mh1 := bernsteinMhat μ s_e 1 h; set Xh1 := bernsteinXhat μ s_e 1 h
  have hM0_1 : scalingMomentM C₀ s_e 1 = M01 := by rw [scalingMomentM_def]; dsimp [s_e, M01]; ring
  have hX0_1 : scalingMomentX C₀ s_e 1 = X01 := by rw [scalingMomentX_def]; dsimp [X01]; ring
  set dM₁ := Mh1 - M01; set dX₁ := Xh1 - X01
  have hdM1 : |dM₁| ≤ L * DM * h := by
    have h1 := hDM_b 1 h1m h hh.1; rw [hM0_1] at h1; exact h1.trans_eq (by dsimp only [L]; ring)
  have hdX1 : |dX₁| ≤ L * DX * h := by
    have h1 := hDX_b 1 h1m h hh.1; rw [hX0_1] at h1; exact h1.trans_eq (by dsimp only [L]; ring)
  have hM1_b : |Mh1| ≤ M01 + L * DM := by
    have h1 := abs_add_le dM₁ M01
    rw [show dM₁ + M01 = Mh1 by ring, abs_of_nonneg (mul_nonneg hC₀.le (by linarith))] at h1
    linarith [mul_le_of_le_one_right (mul_nonneg hL_nn hDM.le) hh.2]
  have hX1_b : |Xh1| ≤ X01 + L * DX := by
    have h1 := abs_add_le dX₁ X01
    rw [show dX₁ + X01 = Xh1 by ring, abs_of_nonneg hC₀.le] at h1
    linarith [mul_le_of_le_one_right (mul_nonneg hL_nn hDX.le) hh.2]
  set β := Real.exp (-ρ * h); have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_le : β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hρ, hh.1])
  have h1mβ : |1 - β| ≤ ρ * h := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp (-ρ * h)]
  have h1mβq : |1 - β - ρ * h| ≤ ρ ^ 2 * h ^ 2 := by
    simpa [mul_pow, ← neg_mul] using abs_one_sub_exp_neg_sub_le (mul_nonneg hρ hh.1)
  have hcoeff_eq : C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 =
      C₀ ^ 2 * (2 + σ) * ρ - C₀ * (1 + 2 * σ) * (L / 3) + C₀ * (3 + σ) * L := by
    have hCne : C₀ ≠ 0 := hC₀.ne'
    rw [bernsteinFirstOrderPhiCoeff_def, normMomentM_def, normMomentX_def, unitModeMDeriv_def,
      unitModeXDeriv_def]; dsimp only [γ_bar, L]; field_simp [hCne]; ring
  have hgap_int : C₀ * (1 + 2 * σ) * (dM₁ + h * L / 3) - C₀ * (3 + σ) * (dX₁ + h * L) =
      C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ := by
    have hiM : Integrable (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) 1 h - 1) μ :=
      (integrable_unitMode_nnreal μ h1o hh.1).1.sub (integrable_const 1)
    have hiX : Integrable (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) 1 h - 1) μ :=
      (integrable_unitMode_nnreal μ h1o hh.1).2.sub (integrable_const 1)
    have hi1 : Integrable (fun γ : ℝ≥0 ↦
        (1 + 2 * σ) * ((unitModeM (γ : ℝ) 1 h - 1) + (h / 3) * (γ : ℝ))) μ :=
      (hiM.add (hL.const_mul _)).const_mul _
    have hi2 : Integrable (fun γ : ℝ≥0 ↦
        (3 + σ) * ((unitModeX (γ : ℝ) 1 h - 1) + h * (γ : ℝ))) μ :=
      (hiX.add (hL.const_mul _)).const_mul _
    rw [show (fun γ : ℝ≥0 ↦ ctexModeGap σ ((γ : ℝ) * h)) = fun γ : ℝ≥0 ↦
        (1 + 2 * σ) * ((unitModeM (γ : ℝ) 1 h - 1) + (h / 3) * (γ : ℝ)) -
          (3 + σ) * ((unitModeX (γ : ℝ) 1 h - 1) + h * (γ : ℝ)) by
      ext γ; rw [ctexModeGap, unitModeM_one, unitModeX_one]; ring,
      integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_add hiM (hL.const_mul _), integral_add hiX (hL.const_mul _),
      integral_const_mul, integral_const_mul]
    have hIM : ∫ γ : ℝ≥0, (unitModeM (γ : ℝ) 1 h - 1) ∂μ = dM₁ := by
      have h1 := (bernsteinMhat_sub_scaling_eq μ s_e h1o hh.1).symm
      simp only [one_pow, div_one] at h1; rw [h1, hM0_1]
    have hIX : ∫ γ : ℝ≥0, (unitModeX (γ : ℝ) 1 h - 1) ∂μ = dX₁ := by
      have h1 := (bernsteinXhat_sub_scaling_eq μ s_e h1o hh.1).symm
      simp only [one_pow, div_one] at h1; rw [h1, hX0_1]
    rw [hIM, hIX]; change _ = C₀ * ((1 + 2 * σ) * (dM₁ + (h / 3) * L) - (3 + σ) * (dX₁ + h * L))
    ring
  have hid : (bernsteinEquilibriumPhi ρ q r μ s_e h 1 - limitEquilibriumPhi C₀ s_e 1) -
      h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 -
      C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ =
      (dM₁ + (1 - β) * X01 - β * dX₁) * dM₁ + ((1 - β) * (2 * X01 + M01) - β * dX₁) * dX₁ +
      C₀ ^ 2 * (2 + σ) * (1 - β - ρ * h) - β * (q * h ^ 2 / r) * Mh1 * Xh1 := by
    have hphi := bernsteinPhi_sub_limit_eq ρ q r s_e h 1 μ
    change bernsteinEquilibriumPhi ρ q r μ s_e h 1 - limitEquilibriumPhi C₀ s_e 1 = _ at hphi
    rw [mul_assoc h, hcoeff_eq, ← hgap_int, hphi, hM0_1, hX0_1]; dsimp [M01, X01, dM₁, dX₁]; ring
  have ht1 : |(dM₁ + (1 - β) * X01 - β * dX₁) * dM₁| ≤
      (L * DM + ρ * C₀ + L * DX) * (L * DM) * h ^ 2 := by
    have h1 := abs_sub (dM₁ + (1 - β) * X01) (β * dX₁)
    have h2 := abs_add_le dM₁ ((1 - β) * X01)
    rw [abs_mul, abs_of_pos hβ_pos] at h1; rw [abs_mul, abs_of_nonneg hC₀.le] at h2
    have hlin : |dM₁ + (1 - β) * X01 - β * dX₁| ≤ (L * DM + ρ * C₀ + L * DX) * h := by
      linarith [mul_le_mul_of_nonneg_right h1mβ hC₀.le,
        mul_le_mul hβ_le hdX1 (abs_nonneg _) zero_le_one]
    rw [abs_mul]
    exact (mul_le_mul hlin hdM1 (abs_nonneg _) (mul_nonneg (by positivity) hh.1)).trans_eq (by ring)
  have hXM_nn : 0 ≤ 2 * X01 + M01 := by dsimp [X01, M01]; nlinarith [hC₀.le, hσ]
  have ht2 : |((1 - β) * (2 * X01 + M01) - β * dX₁) * dX₁| ≤
      (ρ * (2 * X01 + M01) + L * DX) * (L * DX) * h ^ 2 := by
    have h1 := abs_sub ((1 - β) * (2 * X01 + M01)) (β * dX₁)
    rw [abs_mul, abs_mul, abs_of_pos hβ_pos, abs_of_nonneg hXM_nn] at h1
    have hlin : |(1 - β) * (2 * X01 + M01) - β * dX₁| ≤ (ρ * (2 * X01 + M01) + L * DX) * h := by
      linarith [mul_le_mul_of_nonneg_right h1mβ hXM_nn,
        mul_le_mul hβ_le hdX1 (abs_nonneg _) zero_le_one]
    rw [abs_mul]; exact (mul_le_mul hlin hdX1 (abs_nonneg _)
      (mul_nonneg (add_nonneg (mul_nonneg hρ hXM_nn) (mul_nonneg hL_nn hDX.le)) hh.1)).trans_eq
      (by ring)
  have ht3 : |C₀ ^ 2 * (2 + σ) * (1 - β - ρ * h)| ≤ C₀ ^ 2 * (2 + σ) * ρ ^ 2 * h ^ 2 := by
    have hC2s : 0 ≤ C₀ ^ 2 * (2 + σ) := mul_nonneg (sq_nonneg C₀) (by linarith [hσ])
    rw [abs_mul, abs_of_nonneg hC2s]
    exact (mul_le_mul_of_nonneg_left h1mβq hC2s).trans_eq (by ring)
  have ht4 : |β * (q * h ^ 2 / r) * Mh1 * Xh1| ≤
      (|q| / r) * (M01 + L * DM) * (X01 + L * DX) * h ^ 2 := by
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos hβ_pos, abs_of_pos hr, abs_of_nonneg hh.1]
    calc β * (|q| * h ^ 2 / r) * |Mh1| * |Xh1| ≤
          1 * (|q| * h ^ 2 / r) * (M01 + L * DM) * (X01 + L * DX) := by gcongr
      _ = (|q| / r) * (M01 + L * DM) * (X01 + L * DX) * h ^ 2 := by ring
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  rw [hid]; dsimp [C]; exact (htri _ _ _ _).trans (by linarith [sq_nonneg h])

private lemma bernsteinPhi_ctex_gap_bound {ρ q r K_κ : ℝ} {μ : Measure ℝ≥0}
    [IsFiniteMeasure μ] (hC₀ : 0 < μ.real Set.univ) (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ)
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hKκ : 0 ≤ K_κ) :
    let C₀ := μ.real Set.univ; let σ := sigmaOfChi 1
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀
    ∃ C > 0, ∀ κ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ h ∈ Set.Icc (0 : ℝ) 1, |κ - 1| ≤ K_κ * h →
      |(bernsteinEquilibriumPhi ρ q r μ (σ * C₀) h κ - limitEquilibriumPhi C₀ (σ * C₀) κ) -
          h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 -
          C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ| ≤ C * h ^ 2 := by
  intro C₀ σ γ_bar
  have hσ : 0 < σ := sigmaOfChi_pos (by norm_num)
  set s_e : ℝ := σ * C₀; have hse : 0 < s_e := mul_pos hσ hC₀
  set L : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂μ; have hL_nn : 0 ≤ L := integral_nonneg fun γ ↦ γ.2
  obtain ⟨C₁, hC₁, hgap1⟩ := bernsteinPhi_at_one_gap (ρ := ρ) (q := q) (r := r) hC₀ hL hρ hr
  obtain ⟨DM, hDM, hDM_b⟩ := exists_uniform_bernsteinMhat_bound μ hL s_e
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  obtain ⟨DX, hDX, hDX_b⟩ := exists_uniform_bernsteinXhat_bound μ hL s_e
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  have hRM1 : 0 ≤ lemmaRSlopeM 1 := (lemmaRSlopeM_pos (by norm_num)).le
  have hRX1 : 0 ≤ lemmaRSlopeX 1 := (lemmaRSlopeX_pos (by norm_num)).le
  let CM := 4 * lemmaRSlopeM 1 + 64 * lemmaRSlopeX 1 + 32
  let CX := 5 * lemmaRSlopeM 1 + 72 * lemmaRSlopeX 1 + 36
  let B := 12 * C₀ + 4 * s_e + 1
  obtain ⟨C_lip, hClip, hlip⟩ := abs_bernsteinPhi_lip_pure (q := q) (r := r) (B := B)
    hρ hr (mul_nonneg hL_nn hDM.le) (mul_nonneg hL_nn hDX.le)
    (mul_nonneg (by dsimp [CM]; positivity) hL_nn : 0 ≤ CM * L)
    (mul_nonneg (by dsimp [CX]; positivity) hL_nn : 0 ≤ CX * L) (by dsimp [B]; positivity)
  refine ⟨C₁ + C_lip * K_κ, by positivity, fun κ hκ h hh hκh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1; have h1m : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by norm_num
  have hκo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have h1o : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  set M0 := scalingMomentM C₀ s_e; set X0 := scalingMomentX C₀ s_e
  set Mh := fun t ↦ bernsteinMhat μ s_e t h; set Xh := fun t ↦ bernsteinXhat μ s_e t h
  have hSM1 := abs_scalingMoment_diff_le hC₀.le hse.le hκ
  have hM01 : |M0 1| ≤ B := by
    rw [show M0 1 = C₀ + s_e by dsimp [M0]; rw [scalingMomentM_def]; ring,
      abs_of_nonneg (by positivity)]
    dsimp [B]; linarith
  have hX01 : |X0 1| ≤ B := by
    rw [show X0 1 = C₀ by dsimp [X0]; rw [scalingMomentX_def]; ring, abs_of_nonneg hC₀.le]
    dsimp [B]; linarith
  have hM0d : |M0 κ - M0 1| ≤ B * |κ - 1| :=
    hSM1.1.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (abs_nonneg _))
  have hX0d : |X0 κ - X0 1| ≤ B * |κ - 1| :=
    hSM1.2.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (abs_nonneg _))
  have hdM : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |Mh t - M0 t| ≤ L * DM * h := fun t ht ↦
    (hDM_b t ht h hh0).trans_eq (by dsimp only [L]; ring)
  have hdX : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |Xh t - X0 t| ≤ L * DX * h := fun t ht ↦
    (hDX_b t ht h hh0).trans_eq (by dsimp only [L]; ring)
  have hdMd : |(Mh κ - M0 κ) - (Mh 1 - M0 1)| ≤ CM * L * |κ - 1| * h := by
    rw [bernsteinMhat_sub_scaling_eq μ s_e hκo hh0, bernsteinMhat_sub_scaling_eq μ s_e h1o hh0]
    simpa [one_pow, div_one] using abs_integral_unitMode_diff_le hL
      (integrable_unitMode_nnreal μ hκo hh0).1 (integrable_unitMode_nnreal μ h1o hh0).1
      (fun γ ↦ (abs_unitMode_sub_one_le γ.2 hκ hh0).1)
  have hdXd : |(Xh κ - X0 κ) - (Xh 1 - X0 1)| ≤ CX * L * |κ - 1| * h := by
    rw [bernsteinXhat_sub_scaling_eq μ s_e hκo hh0, bernsteinXhat_sub_scaling_eq μ s_e h1o hh0]
    simpa [one_pow, div_one] using abs_integral_unitMode_diff_le hL
      (integrable_unitMode_nnreal μ hκo hh0).2 (integrable_unitMode_nnreal μ h1o hh0).2
      (fun γ ↦ (abs_unitMode_sub_one_le γ.2 hκ hh0).2)
  set β := Real.exp (-ρ * h); have hβl : β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hρ, hh0])
  have h1mβ : |1 - β| ≤ ρ * h := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp (-ρ * h)]
  have hdiff := hlip (M0 κ) (M0 1) (Mh κ) (Mh 1) (X0 κ) (X0 1) (Xh κ) (Xh 1) β κ h hh0 hh.2 hκ
    hM01 hX01 hM0d hX0d (hdM κ hκ) (hdM 1 h1m) (hdX κ hκ) (hdX 1 h1m) hdMd hdXd
    (Real.exp_pos _) hβl h1mβ
  rw [← bernsteinPhi_sub_limit_eq ρ q r s_e h κ μ, ← bernsteinPhi_sub_limit_eq ρ q r s_e h 1 μ]
    at hdiff
  set F : ℝ → ℝ := fun t ↦ bernsteinEquilibriumPhi ρ q r μ s_e h t - limitEquilibriumPhi C₀ s_e t
  have hlip2 : |F κ - F 1| ≤ C_lip * K_κ * h ^ 2 :=
    hdiff.trans (by calc C_lip * |κ - 1| * h ≤ C_lip * (K_κ * h) * h := by gcongr
      _ = _ := by ring)
  have htri := abs_add_le (F κ - F 1)
    (F 1 - h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 -
      C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ)
  rw [show (F κ - F 1) + (F 1 - h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 -
      C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ) = F κ - h * C₀ ^ 2 *
      bernsteinFirstOrderPhiCoeff σ ρ γ_bar 1 - C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ
    by ring] at htri
  have hg1 := hgap1 h hh; dsimp only [F] at htri; change _ ≤ (C₁ + C_lip * K_κ) * h ^ 2
  linarith

private noncomputable def ctexMeasure : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ((8 : ℝ≥0∞) ^ n)⁻¹ • Measure.dirac ((4 : ℝ≥0) ^ n)

private lemma ctexMeasure_univ :
    ctexMeasure Set.univ = ENNReal.ofReal (8 / 7) ∧ ctexMeasure.real Set.univ = 8 / 7 := by
  have hu : ctexMeasure Set.univ = ENNReal.ofReal (8 / 7) := by
    rw [ctexMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_pow, ENNReal.tsum_geometric]
    rw [show (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num), inv_div]
  exact ⟨hu, by rw [Measure.real, hu, ENNReal.toReal_ofReal (by norm_num)]⟩

private lemma integrable_coe_ctexMeasure :
    Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) ctexMeasure ∧ ∫ γ : ℝ≥0, (γ : ℝ) ∂ctexMeasure = 2 := by
  have hc : ∀ n : ℕ, ((8 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
    fun n ↦ ENNReal.inv_ne_top.mpr (pow_ne_zero n (by norm_num))
  have hterm : ∀ n : ℕ, ((8 : ℝ≥0∞) ^ n)⁻¹.toReal * (((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ) =
      ((1 : ℝ) / 2) ^ n := fun n ↦ by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, NNReal.coe_pow,
      NNReal.coe_ofNat, ← div_eq_inv_mul, ← div_pow]; norm_num
  exact ⟨(by
      rw [ctexMeasure, integrable_sum_dirac_iff hc]
      exact Summable.congr hasSum_geometric_two.summable fun n ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), hterm n]),
    (by
      rw [ctexMeasure, integral_sum_dirac hc]
      exact (hasSum_geometric_two.congr_fun fun n ↦ by rw [smul_eq_mul, hterm n]).tsum_eq)⟩

private lemma not_integrable_sq_ctexMeasure :
    ¬ Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) ctexMeasure := by
  have hc : ∀ n : ℕ, ((8 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
    fun n ↦ ENNReal.inv_ne_top.mpr (pow_ne_zero n (by norm_num))
  rw [ctexMeasure, integrable_sum_dirac_iff hc]; intro hsum
  have htend := hsum.tendsto_atTop_zero
  have heq : (fun n : ℕ ↦ ((8 : ℝ≥0∞) ^ n)⁻¹.toReal * ‖(((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ^ 2‖) =
      fun n : ℕ ↦ (2 : ℝ) ^ n := funext fun n ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, NNReal.coe_pow, NNReal.coe_ofNat, ← pow_mul, ← div_eq_inv_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul,
      div_eq_iff (by positivity), ← pow_add]; ring_nf
  rw [heq] at htend; obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]

private lemma ctexMeasure_modeGap_lower_bound (k : ℕ) :
    (-ctexModeGap (sigmaOfChi 1) 1) * (8 : ℝ)⁻¹ ^ k ≤
      -∫ γ : ℝ≥0, ctexModeGap (sigmaOfChi 1) ((γ : ℝ) * (4 : ℝ)⁻¹ ^ k) ∂ctexMeasure := by
  have hc : ∀ n : ℕ, ((8 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
    fun n ↦ ENNReal.inv_ne_top.mpr (pow_ne_zero n (by norm_num))
  set σ := sigmaOfChi 1; have hσ_nn : 0 ≤ σ := (sigmaOfChi_pos (by norm_num)).le
  let C := (1 + 2 * σ) * (lemmaRSlopeM 1 + 1 / 3) + (3 + σ) * (lemmaRSlopeX 1 + 1)
  have hsum : Summable fun n : ℕ ↦ ((8 : ℝ≥0∞) ^ n)⁻¹.toReal •
      (-ctexModeGap σ ((((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * (4 : ℝ)⁻¹ ^ k)) := by
    refine Summable.of_norm_bounded (hasSum_geometric_two.summable.mul_left (C * (4 : ℝ)⁻¹ ^ k))
      fun n ↦ ?_
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ((8 : ℝ≥0∞) ^ n)⁻¹.toReal *
          |ctexModeGap σ ((((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * (4 : ℝ)⁻¹ ^ k)|
        ≤ ((8 : ℝ≥0∞) ^ n)⁻¹.toReal * (C * ((((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * (4 : ℝ)⁻¹ ^ k)) :=
          mul_le_mul_of_nonneg_left (abs_ctexModeGap_le hσ_nn (by positivity))
            ENNReal.toReal_nonneg
      _ = C * (4 : ℝ)⁻¹ ^ k * ((1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, NNReal.coe_pow,
            NNReal.coe_ofNat, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, div_pow, one_pow]
          field_simp
  rw [← integral_neg]
  change _ ≤ ∫ γ : ℝ≥0, (-ctexModeGap σ ((γ : ℝ) * (4 : ℝ)⁻¹ ^ k)) ∂ctexMeasure
  rw [ctexMeasure, integral_sum_dirac hc]
  refine (hsum.le_tsum k fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.mpr (ctexModeGap_nonpos (by positivity)))).trans_eq' ?_
  rw [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, NNReal.coe_pow,
    NNReal.coe_ofNat, inv_pow, mul_inv_cancel₀ (pow_ne_zero k (by norm_num)), ← inv_pow, mul_comm]

/-- **Counterexample refuting Appendix C's `O(h²)` claim under finite first moment alone**:
for the completely monotone autocovariance `C(τ) = ∑_{n=0}^∞ 8^{-n} e^{-4^n τ}` (represented by
`μ = ∑_{n=0}^∞ 8^{-n} δ_{4^n}`), `μ` is finite (`C(0) = 8/7 > 0`) with finite first moment
`∫ γ dμ = 2 < ∞` (so `exists_bernsteinEquilibrium_firstOrder` provides a unique local root branch
with first-order rate `c₁`), while `∫ γ² dμ = ∞` and EVERY root branch `κ_eq` converging to
`χ(σ) = 1` violates the `O(h²)` remainder bound `|κ_eq h - (χ(σ) + c₁ h)| ≤ C_rem h²` along
`h_k = 4^{-k} → 0⁺`. -/
theorem bernsteinEquilibrium_quadratic_expansion_counterexample_of_finiteFirstMoment :
    let μ : Measure ℝ≥0 :=
      Measure.sum fun n : ℕ ↦ ((8 : ℝ≥0∞) ^ n)⁻¹ • Measure.dirac ((4 : ℝ≥0) ^ n)
    let C : ℝ → ℝ := TauCeti.laplaceTransform μ
    let σ := sigmaOfChi 1; let s_e := σ * (8 / 7)
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / μ.real Set.univ
    IsFiniteMeasure μ ∧ μ.real Set.univ = 8 / 7 ∧
    Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ ∧ ∫ γ : ℝ≥0, (γ : ℝ) ∂μ = 2 ∧
    ¬ Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ ∧
    TauCeti.IsContinuousCompletelyMonotoneOnIoi C ∧ C 0 = 8 / 7 ∧
    TauCeti.bernsteinMeasure C = μ ∧ (0 : ℝ) < 1 / 20 ∧ (0 : ℝ) < 1 ∧ 0 < s_e ∧
    (∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
      ∃ κ_eq : ℝ → ℝ, (∀ᶠ h in 𝓝[>] (0 : ℝ),
          κ_eq h ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ∧
          bernsteinEquilibriumPhi (1 / 20) 1 1 μ s_e h (κ_eq h) = 0 ∧
          (∀ κ' ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ),
            bernsteinEquilibriumPhi (1 / 20) 1 1 μ s_e h κ' = 0 → κ' = κ_eq h)) ∧
        Tendsto κ_eq (𝓝[>] 0) (𝓝 (chiOfSigma σ)) ∧
        Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
          (𝓝 (rateCoeffC1 σ (1 / 20) γ_bar))) ∧
    (∀ κ_eq : ℝ → ℝ,
      (∀ᶠ h in 𝓝[>] (0 : ℝ), bernsteinEquilibriumPhi (1 / 20) 1 1 μ s_e h (κ_eq h) = 0) →
      Tendsto κ_eq (𝓝[>] 0) (𝓝 (chiOfSigma σ)) →
      ¬ ∃ C_rem : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |κ_eq h - (chiOfSigma σ + rateCoeffC1 σ (1 / 20) γ_bar * h)| ≤ C_rem * h ^ 2) := by
  intro μ C σ s_e γ_bar
  have hμ_def : μ = ctexMeasure := rfl
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_def, ctexMeasure_univ.1]; exact ENNReal.ofReal_lt_top⟩
  have hreal : μ.real Set.univ = 8 / 7 := by rw [hμ_def]; exact ctexMeasure_univ.2
  have hC₀ : 0 < μ.real Set.univ := by rw [hreal]; norm_num
  have hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ := by
    rw [hμ_def]; exact integrable_coe_ctexMeasure.1
  have hσ : 0 < σ := sigmaOfChi_pos (by norm_num)
  have hse : 0 < s_e := by dsimp [s_e]; positivity
  have hχ : chiOfSigma σ = 1 := chiOfSigma_sigmaOfChi (by norm_num)
  have hσ_eq : s_e / μ.real Set.univ = σ := by dsimp [s_e]; rw [hreal]; field_simp
  refine ⟨hfin, hreal, hL, by rw [hμ_def]; exact integrable_coe_ctexMeasure.2,
    by rw [hμ_def]; exact not_integrable_sq_ctexMeasure,
    TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ,
    by rw [show C 0 = μ.real Set.univ from TauCeti.laplaceTransform_zero μ, hreal],
    (TauCeti.eq_bernsteinMeasure μ (TauCeti.representsLaplace_iff.mpr ⟨hfin, fun _ _ ↦ rfl⟩)).symm,
    by norm_num, one_pos, hse, ?_, ?_⟩
  · obtain ⟨δ, hδ, hsub, κ_eq, hev, hrate⟩ := exists_bernsteinEquilibrium_firstOrder
      (ρ := 1 / 20) (q := 1) (r := 1) hC₀ hL hse (by norm_num) one_pos
    rw [hσ_eq] at hsub hev hrate
    have hm := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0)).mul hrate
    rw [zero_mul] at hm
    have hcon : (fun h : ℝ ↦ chiOfSigma σ + h * ((κ_eq h - chiOfSigma σ) / h)) =ᶠ[𝓝[>] 0] κ_eq :=
      Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by field_simp [hh.ne']; ring
    exact ⟨δ, hδ, hsub, κ_eq, hev, ((tendsto_const_nhds.add hm).congr' hcon).trans (by simp), hrate⟩
  · intro κ_eq hev_zero _ ⟨C_rem, hev_rem⟩
    set C₀ := μ.real Set.univ; set c₁ := rateCoeffC1 σ (1 / 20) γ_bar
    have hs_e_eq : s_e = σ * C₀ := by dsimp [s_e]; rw [hreal]
    obtain ⟨h₀, hh₀, hh_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev_zero.and hev_rem)
    let K_κ : ℝ := |C_rem| + |c₁| + 1; have hKκ : 0 < K_κ := by dsimp [K_κ]; positivity
    obtain ⟨C_gap, _, hgap_b⟩ := bernsteinPhi_ctex_gap_bound (ρ := 1 / 20) (q := 1) (r := 1)
      hC₀ hL (by norm_num) one_pos hKκ.le
    obtain ⟨C_Φ, _, hPhi_quad⟩ := normLimitPhi_quadratic_rem hσ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    set d₀ := normPhiDerivKappa σ 1
    have hd₀ : 0 < d₀ := by dsimp only [d₀]; rw [← hχ]; exact normPhiDerivKappa_chiOfSigma_pos hσ
    have hA1 : bernsteinFirstOrderPhiCoeff σ (1 / 20) γ_bar 1 = -(d₀ * c₁) := by
      dsimp only [d₀, c₁]; rw [← hχ]
      have hd : normPhiDerivKappa σ (chiOfSigma σ) ≠ 0 := (normPhiDerivKappa_chiOfSigma_pos hσ).ne'
      rw [bernsteinFirstOrderPhiCoeff_def, rateCoeffC1_def, rateCoeffRhoFactor_def,
        rateCoeffGammaFactor_def]; field_simp [hd]; ring
    let K_tot : ℝ := C_gap + C₀ ^ 2 * C_Φ * K_κ ^ 2 + C₀ ^ 2 * d₀ * |C_rem|
    set g₁ : ℝ := -ctexModeGap σ 1; have hg₁ : 0 < g₁ := neg_pos.mpr (ctexModeGap_neg one_pos)
    let h_cut : ℝ := min 1 (min (1 / (2 * K_κ)) h₀)
    have hh_cut : 0 < h_cut := lt_min one_pos (lt_min (div_pos one_pos (by positivity)) hh₀)
    have ht2 : Tendsto (fun k : ℕ ↦ K_tot * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K_tot)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    obtain ⟨k, hk1, hk2⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).eventually (gt_mem_nhds hh_cut)).and
      (ht2.eventually (gt_mem_nhds (mul_pos hC₀ hg₁)))).exists
    set h : ℝ := (4 : ℝ)⁻¹ ^ k; have hh_pos : 0 < h := by dsimp [h]; positivity
    have hh_le_1 : h ≤ 1 := hk1.le.trans (min_le_left _ _)
    have hh_le_Kk : K_κ * h ≤ 1 / 2 := by
      have hle := hk1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at hle; linarith
    obtain ⟨hPhi_zero, hrem⟩ :=
      hh_sub ⟨hh_pos, hk1.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    rw [hχ] at hrem
    have hκh : |κ_eq h - 1| ≤ K_κ * h := by
      have h1 := abs_add_le (κ_eq h - (1 + c₁ * h)) (c₁ * h)
      rw [show κ_eq h - (1 + c₁ * h) + c₁ * h = κ_eq h - 1 by ring, abs_mul,
        abs_of_pos hh_pos] at h1
      have h2 : C_rem * h ^ 2 ≤ |C_rem| * h := by
        calc
          C_rem * h ^ 2 ≤ |C_rem| * h ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self C_rem) (sq_nonneg h)
          _ = |C_rem| * (h * h) := by rw [sq]
          _ ≤ |C_rem| * h :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh_pos.le hh_le_1) (abs_nonneg C_rem)
      dsimp [K_κ]; linarith
    have hκ_mem : κ_eq h ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
      abs_le.mp (hκh.trans hh_le_Kk) |> fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩
    have hg := hgap_b (κ_eq h) hκ_mem h ⟨hh_pos.le, hh_le_1⟩ hκh
    change |(_ - limitEquilibriumPhi C₀ (σ * C₀) (κ_eq h)) -
        h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ (1 / 20) γ_bar 1 -
        C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ| ≤ C_gap * h ^ 2 at hg
    rw [← hs_e_eq, hPhi_zero, zero_sub] at hg
    have hPhi0_rem : |limitEquilibriumPhi C₀ s_e (κ_eq h) +
        h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ (1 / 20) γ_bar 1| ≤
        (C₀ ^ 2 * C_Φ * K_κ ^ 2 + C₀ ^ 2 * d₀ * |C_rem|) * h ^ 2 := by
      rw [limitEquilibriumPhi_eq_sq_mul_normLimitPhi hC₀.ne', hσ_eq, hA1,
        show C₀ ^ 2 * normLimitPhi σ (κ_eq h) + h * C₀ ^ 2 * -(d₀ * c₁) =
          C₀ ^ 2 * (normLimitPhi σ (κ_eq h) - d₀ * (κ_eq h - 1)) +
          C₀ ^ 2 * d₀ * (κ_eq h - (1 + c₁ * h)) by ring]
      have h1 : |normLimitPhi σ (κ_eq h) - d₀ * (κ_eq h - 1)| ≤ C_Φ * |κ_eq h - 1| ^ 2 := by
        have hq := hPhi_quad (κ_eq h) hκ_mem; rw [hχ] at hq; simpa [d₀, sq_abs] using hq
      have h2 : |κ_eq h - 1| ^ 2 ≤ K_κ ^ 2 * h ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hκh 2
      have h3 : C₀ ^ 2 * |normLimitPhi σ (κ_eq h) - d₀ * (κ_eq h - 1)| ≤
          C₀ ^ 2 * C_Φ * K_κ ^ 2 * h ^ 2 := by
        calc _ ≤ C₀ ^ 2 * (C_Φ * |κ_eq h - 1| ^ 2) := by gcongr
          _ ≤ C₀ ^ 2 * (C_Φ * (K_κ ^ 2 * h ^ 2)) := by gcongr
          _ = _ := by ring
      have h4 : C₀ ^ 2 * d₀ * |κ_eq h - (1 + c₁ * h)| ≤ C₀ ^ 2 * d₀ * |C_rem| * h ^ 2 := by
        have hcr := mul_le_mul_of_nonneg_right (le_abs_self C_rem) (sq_nonneg h)
        calc _ ≤ C₀ ^ 2 * d₀ * (|C_rem| * h ^ 2) := by gcongr; exact hrem.trans hcr
          _ = _ := by ring
      have htri := abs_add_le (C₀ ^ 2 * (normLimitPhi σ (κ_eq h) - d₀ * (κ_eq h - 1)))
        (C₀ ^ 2 * d₀ * (κ_eq h - (1 + c₁ * h)))
      simp only [abs_mul, abs_of_nonneg (sq_nonneg C₀), abs_of_pos hd₀] at htri; linarith
    have hupper : C₀ * (-∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ) ≤ K_tot * h ^ 2 := by
      have hid_eq : C₀ * (-∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ) =
          (-limitEquilibriumPhi C₀ s_e (κ_eq h) -
            h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ (1 / 20) γ_bar 1 -
            C₀ * ∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ) +
          (limitEquilibriumPhi C₀ s_e (κ_eq h) +
            h * C₀ ^ 2 * bernsteinFirstOrderPhiCoeff σ (1 / 20) γ_bar 1) := by ring
      rw [hid_eq]; linarith [(abs_le.mp hg).2, (abs_le.mp hPhi0_rem).2]
    have hlower : C₀ * (g₁ * (8 : ℝ)⁻¹ ^ k) ≤ C₀ * (-∫ γ : ℝ≥0, ctexModeGap σ ((γ : ℝ) * h) ∂μ) :=
      mul_le_mul_of_nonneg_left (by simpa only [g₁, σ, h, hμ_def] using
        ctexMeasure_modeGap_lower_bound k) hC₀.le
    have hpow : h ^ 2 = (8 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k := by
      dsimp [h]; rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    have hcomb : C₀ * g₁ * (8 : ℝ)⁻¹ ^ k ≤ K_tot * (2 : ℝ)⁻¹ ^ k * (8 : ℝ)⁻¹ ^ k := calc
      _ = C₀ * (g₁ * (8 : ℝ)⁻¹ ^ k) := by ring
      _ ≤ K_tot * h ^ 2 := hlower.trans hupper
      _ = _ := by rw [hpow]; ring
    linarith [le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (8 : ℝ)⁻¹ ^ k)]

end Papers.arxiv_2608_07228

end
