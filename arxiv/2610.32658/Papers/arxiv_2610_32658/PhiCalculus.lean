module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2610_32658.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytic Properties of Talagrand's Function $\varphi$ and Its Perspective $F$

This module formalizes all analytic estimates for Talagrand's function
$\varphi(x) = x / \log(e / x)$ (`talagrandPhi`) and its perspective
$F(R, s) = R\,\varphi(s / R)$ (`talagrandPersp`) from Lemma `lem:phi` (`abkt.tex:1647-1692`,
proof in `abkt.tex:3627-3700`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.32658».talagrandPhi_strictMonoOn`,
  `Papers.«arxiv-2610.32658».talagrandPhi_continuousOn`,
  `Papers.«arxiv-2610.32658».talagrandPhi_convexOn`,
  `Papers.«arxiv-2610.32658».talagrandPhi_sub_le`: strict monotonicity, continuity, convexity,
  and first-derivative increment bound for `talagrandPhi` on $[0, 1]$.
- `Papers.«arxiv-2610.32658».talagrandPersp_nonneg`,
  `Papers.«arxiv-2610.32658».talagrandPersp_smul`: nonnegativity and positive homogeneity.
- `Papers.«arxiv-2610.32658».talagrandPersp_convexOn`,
  `Papers.«arxiv-2610.32658».talagrandPersp_convexOn_cone`,
  `Papers.«arxiv-2610.32658».talagrandPersp_convex_comb`,
  `Papers.«arxiv-2610.32658».talagrandPersp_sum_le`: joint convexity and Jensen finite-sum
  inequalities (Lemma `lem:phi` part (i)).
- `Papers.«arxiv-2610.32658».talagrandPersp_zero_right_mem`,
  `Papers.«arxiv-2610.32658».talagrandPersp_eq_zero_of_nonpos`: boundary vanishing (part (ii)).
- `Papers.«arxiv-2610.32658».talagrandPersp_antitone_fst`,
  `Papers.«arxiv-2610.32658».talagrandPersp_monotone_snd`: monotonicity in each variable
  (part (iii)).
- `Papers.«arxiv-2610.32658».talagrandPersp_comp_strictMonoOn`,
  `Papers.«arxiv-2610.32658».talagrandPersp_comp_convexOn`: strict monotonicity and convexity of
  $u \mapsto F(R, pq\,u)$ on $[0, R / (pq)]$ (part (iv)).
- `Papers.«arxiv-2610.32658».talagrandPersp_sub_le`,
  `Papers.«arxiv-2610.32658».talagrandPersp_comp_sub_le`: increment bound for
  $u \mapsto F(R, pq\,u)$ (part (v)).

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`):
  - Lemma `lem:phi` (`abkt.tex:1647-1692`, proof `abkt.tex:3627-3700`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open Set
open scoped Topology

/-! ### Calculus, monotonicity, and convexity of `talagrandPhi` -/

section TalagrandPhi

/-- Strict monotonicity of `talagrandPhi` on `[0, 1]`. -/
theorem talagrandPhi_strictMonoOn : StrictMonoOn talagrandPhi (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have hy_pos : 0 < y := hxy
    rw [talagrandPhi_zero, talagrandPhi_of_pos_eq hy_pos]
    have hden : 0 < 1 - Real.log y := by
      linarith [Real.log_nonpos hy_pos.le hy.2]
    exact div_pos hy_pos hden
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [talagrandPhi_of_pos_eq hx_pos, talagrandPhi_of_pos_eq hy_pos]
    have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx_pos hxy
    have hden_y : 0 < 1 - Real.log y := by
      linarith [Real.log_nonpos hy_pos.le hy.2]
    have hden_lt : 1 - Real.log y < 1 - Real.log x := by linarith
    have hden_x : 0 < 1 - Real.log x := hden_y.trans hden_lt
    calc
      x / (1 - Real.log x) < y / (1 - Real.log x) :=
        div_lt_div_of_pos_right hxy hden_x
      _ < y / (1 - Real.log y) :=
        div_lt_div_of_pos_left hy_pos hden_y hden_lt

/-- Continuity of `talagrandPhi` on `[0, 1]`. -/
theorem talagrandPhi_continuousOn : ContinuousOn talagrandPhi (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [ContinuousWithinAt, talagrandPhi_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) continuousWithinAt_id ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact talagrandPhi_nonneg ht.2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact talagrandPhi_le_self ht.1 ht.2
  · have heq : talagrandPhi =ᶠ[𝓝 x] fun t ↦ t / (1 - Real.log t) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with t ht
      exact talagrandPhi_of_pos_eq ht
    have hden : 1 - Real.log x ≠ 0 := by
      linarith [Real.log_nonpos hx_pos.le hx.2]
    have hcont : ContinuousAt (fun t ↦ t / (1 - Real.log t)) x :=
      continuousAt_id.div (continuousAt_const.sub (Real.continuousAt_log hx_pos.ne')) hden
    exact (hcont.congr heq.symm).continuousWithinAt

private lemma hasDerivAt_talagrandPhi {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt talagrandPhi ((2 - Real.log t) / (1 - Real.log t) ^ 2) t := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hden : 1 - Real.log t ≠ 0 := by linarith
  have hL : HasDerivAt (fun x ↦ 1 - Real.log x) (-t⁻¹) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_log ht0.ne')
  have hdiv := (hasDerivAt_id' t).fun_div hL hden
  have hval :
      (1 * (1 - Real.log t) - t * (-t⁻¹)) / (1 - Real.log t) ^ 2 =
        (2 - Real.log t) / (1 - Real.log t) ^ 2 := by
    rw [mul_neg, mul_inv_cancel₀ ht0.ne']
    ring
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0] with x hx
  exact talagrandPhi_of_pos_eq hx

private lemma hasDerivAt_talagrandPhiDeriv {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    HasDerivAt (fun x ↦ (2 - Real.log x) / (1 - Real.log x) ^ 2)
      ((3 - Real.log t) / (t * (1 - Real.log t) ^ 3)) t := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hden : 1 - Real.log t ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x ↦ 2 - Real.log x) (-t⁻¹) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (2 : ℝ)).fun_sub (Real.hasDerivAt_log ht0.ne')
  have hL : HasDerivAt (fun x ↦ 1 - Real.log x) (-t⁻¹) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_log ht0.ne')
  have hden_sq : HasDerivAt (fun x ↦ (1 - Real.log x) ^ 2)
      (2 * (1 - Real.log t) ^ 1 * (-t⁻¹)) t := hL.fun_pow 2
  have hdiv := hnum.fun_div hden_sq (pow_ne_zero 2 hden)
  have hval :
      ((-t⁻¹) * (1 - Real.log t) ^ 2 -
        (2 - Real.log t) * (2 * (1 - Real.log t) ^ 1 * (-t⁻¹))) /
          ((1 - Real.log t) ^ 2) ^ 2 =
        (3 - Real.log t) / (t * (1 - Real.log t) ^ 3) := by
    field_simp [ht0.ne', hden]
    ring
  rwa [hval] at hdiv

/-- Convexity of `talagrandPhi` on `[0, 1]`. -/
theorem talagrandPhi_convexOn : ConvexOn ℝ (Set.Icc 0 1) talagrandPhi := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) talagrandPhi_continuousOn
    (f' := fun t ↦ (2 - Real.log t) / (1 - Real.log t) ^ 2)
    (f'' := fun t ↦ (3 - Real.log t) / (t * (1 - Real.log t) ^ 3)) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_talagrandPhi hx.1 hx.2.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_talagrandPhiDeriv hx.1 hx.2.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    exact div_nonneg (by linarith) (mul_nonneg hx.1.le (pow_nonneg (by linarith) 3))

/-- First-derivative increment bound for `talagrandPhi` on `[0, 1]`:
$\varphi(y) \le \varphi(x) + 2(y - x) / \log(e / y)$ for $0 \le x < y \le 1$. -/
theorem talagrandPhi_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    talagrandPhi y ≤ talagrandPhi x + 2 * (y - x) / Real.log (Real.exp 1 / y) := by
  have hy0 : 0 < y := hx0.trans_lt hxy
  have hlog_eq : Real.log (Real.exp 1 / y) = 1 - Real.log y := by
    rw [Real.log_div (Real.exp_pos 1).ne' hy0.ne', Real.log_exp]
  have hLy_pos : 0 < 1 - Real.log y := by
    linarith [Real.log_nonpos hy0.le hy1]
  rw [hlog_eq]
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [talagrandPhi_zero, talagrandPhi_of_pos_eq hy0, zero_add, sub_zero]
    exact div_le_div_of_nonneg_right (by linarith) hLy_pos.le
  · have hsub_Icc : Set.Icc x y ⊆ Set.Icc 0 1 :=
      Icc_subset_Icc hx0 hy1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope talagrandPhi
      (fun t ↦ (2 - Real.log t) / (1 - Real.log t) ^ 2) hxy
      (talagrandPhi_continuousOn.mono hsub_Icc)
      (fun t ht ↦ hasDerivAt_talagrandPhi (hx_pos.trans ht.1) (ht.2.le.trans hy1))
    have hc0 : 0 < c := hx_pos.trans hc.1
    have hc1 : c ≤ 1 := hc.2.le.trans hy1
    have hLc_ge : 1 - Real.log y ≤ 1 - Real.log c := by
      linarith [Real.log_le_log hc0 hc.2.le]
    have hLc_ge_one : 1 ≤ 1 - Real.log c := by
      linarith [Real.log_nonpos hc0.le hc1]
    have hLc_pos : 0 < 1 - Real.log c := zero_lt_one.trans_le hLc_ge_one
    have hderiv_le : (2 - Real.log c) / (1 - Real.log c) ^ 2 ≤ 2 / (1 - Real.log y) := by
      calc
        (2 - Real.log c) / (1 - Real.log c) ^ 2
            ≤ (2 * (1 - Real.log c)) / (1 - Real.log c) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              linarith
        _ = 2 / (1 - Real.log c) := by
              rw [sq, mul_div_mul_right _ _ hLc_pos.ne']
        _ ≤ 2 / (1 - Real.log y) :=
              div_le_div_of_nonneg_left zero_le_two hLy_pos hLc_ge
    have hslope_le : (talagrandPhi y - talagrandPhi x) / (y - x) ≤ 2 / (1 - Real.log y) :=
      hslope ▸ hderiv_le
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hmul := (div_le_iff₀ hyx).mp hslope_le
    linarith [show 2 / (1 - Real.log y) * (y - x) = 2 * (y - x) / (1 - Real.log y) by ring]

end TalagrandPhi

/-! ### Joint convexity, boundary vanishing, and monotonicity of `talagrandPersp` -/

section TalagrandPersp

/-- Representation `talagrandPersp R s = R * talagrandPhi (s / R)` valid whenever `0 < R` and
`0 ≤ s` (including `s = 0`). -/
theorem talagrandPersp_eq_mul_of_pos_of_nonneg {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    talagrandPersp R s = R * talagrandPhi (s / R) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · rw [talagrandPersp_def, ite_eq_right_iff]
    exact fun h ↦ absurd h (by rcases h with h1 | h2 <;> linarith)

/-- Nonnegativity of `talagrandPersp R s` when `0 ≤ s ≤ R`. -/
theorem talagrandPersp_nonneg {R s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R) :
    0 ≤ talagrandPersp R s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · have hR : 0 < R := hs_pos.trans_le hsR
    rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR hs]
    exact mul_nonneg hR.le (talagrandPhi_nonneg ((div_le_one hR).mpr hsR))

/-- Positive homogeneity of `talagrandPersp`. -/
theorem talagrandPersp_smul {t R s : ℝ} (ht : 0 ≤ t) :
    talagrandPersp (t * R) (t * s) = t * talagrandPersp R s := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · by_cases h : R ≤ 0 ∨ s ≤ 0
    · have h' : t * R ≤ 0 ∨ t * s ≤ 0 := by
        rcases h with hR | hs
        · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hR)
        · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hs)
      rw [talagrandPersp_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
        talagrandPersp_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_zero]
    · push Not at h
      have hR' : 0 < t * R := mul_pos ht_pos h.1
      have hs' : 0 < t * s := mul_pos ht_pos h.2
      rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR' hs'.le,
        talagrandPersp_eq_mul_of_pos_of_nonneg h.1 h.2.le,
        mul_div_mul_left s R ht_pos.ne', mul_assoc]

/-- Two-point joint convexity of `talagrandPersp` on `{x : ℝ × ℝ | 0 ≤ x.2 ∧ x.2 ≤ x.1}`. -/
theorem talagrandPersp_convex_comb {R₁ R₂ s₁ s₂ a b : ℝ}
    (hs₁ : 0 ≤ s₁) (h₁ : s₁ ≤ R₁) (hs₂ : 0 ≤ s₂) (h₂ : s₂ ≤ R₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    talagrandPersp (a * R₁ + b * R₂) (a * s₁ + b * s₂) ≤
      a * talagrandPersp R₁ s₁ + b * talagrandPersp R₂ s₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hR₁ : 0 ≤ R₁ := hs₁.trans h₁
  have hR₂ : 0 ≤ R₂ := hs₂.trans h₂
  rcases hR₁.eq_or_lt with rfl | hR₁_pos
  · have hs₁_zero : s₁ = 0 := le_antisymm h₁ hs₁
    subst hs₁_zero
    simp only [mul_zero, zero_add, talagrandPersp_zero_left]
    rw [talagrandPersp_smul hb_pos.le]
  rcases hR₂.eq_or_lt with rfl | hR₂_pos
  · have hs₂_zero : s₂ = 0 := le_antisymm h₂ hs₂
    subst hs₂_zero
    simp only [mul_zero, add_zero, talagrandPersp_zero_left]
    rw [talagrandPersp_smul ha_pos.le]
  let R : ℝ := a * R₁ + b * R₂
  let s : ℝ := a * s₁ + b * s₂
  have hR_pos : 0 < R := add_pos (mul_pos ha_pos hR₁_pos) (mul_pos hb_pos hR₂_pos)
  have hs_nonneg : 0 ≤ s := add_nonneg (mul_nonneg ha_pos.le hs₁) (mul_nonneg hb_pos.le hs₂)
  let θ₁ : ℝ := a * R₁ / R
  let θ₂ : ℝ := b * R₂ / R
  have hθ₁ : 0 ≤ θ₁ := div_nonneg (mul_nonneg ha_pos.le hR₁_pos.le) hR_pos.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg (mul_nonneg hb_pos.le hR₂_pos.le) hR_pos.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp only [θ₁, θ₂, R]
    rw [← add_div, div_self hR_pos.ne']
  have hm₁ : s₁ / R₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₁ hR₁_pos.le, (div_le_one hR₁_pos).mpr h₁⟩
  have hm₂ : s₂ / R₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₂ hR₂_pos.le, (div_le_one hR₂_pos).mpr h₂⟩
  have harg : θ₁ * (s₁ / R₁) + θ₂ * (s₂ / R₂) = s / R := by
    dsimp only [θ₁, θ₂, R, s]
    field_simp [hR_pos.ne', hR₁_pos.ne', hR₂_pos.ne']
  have hconv := talagrandPhi_convexOn.2 hm₁ hm₂ hθ₁ hθ₂ hθ_sum
  simp only [smul_eq_mul] at hconv
  rw [harg] at hconv
  rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos hs_nonneg,
    talagrandPersp_eq_mul_of_pos_of_nonneg hR₁_pos hs₁,
    talagrandPersp_eq_mul_of_pos_of_nonneg hR₂_pos hs₂]
  have hmul := mul_le_mul_of_nonneg_left hconv hR_pos.le
  have hrhs :
      R * (θ₁ * talagrandPhi (s₁ / R₁) + θ₂ * talagrandPhi (s₂ / R₂)) =
        a * (R₁ * talagrandPhi (s₁ / R₁)) + b * (R₂ * talagrandPhi (s₂ / R₂)) := by
    dsimp only [θ₁, θ₂]
    field_simp [hR_pos.ne']
  exact hmul.trans_eq hrhs

/-- Joint convexity of `talagrandPersp` on the cone `{x : ℝ × ℝ | 0 ≤ x.2 ∧ x.2 ≤ x.1}`. -/
theorem talagrandPersp_convexOn_cone :
    ConvexOn ℝ {x : ℝ × ℝ | 0 ≤ x.2 ∧ x.2 ≤ x.1} (fun x ↦ talagrandPersp x.1 x.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R₁, s₁⟩ hx ⟨R₂, s₂⟩ hy a b ha hb _
    simp only [mem_ofPred_eq] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  · rintro ⟨R₁, s₁⟩ hx ⟨R₂, s₂⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    exact talagrandPersp_convex_comb hx.1 hx.2 hy.1 hy.2 ha hb hab

/-- Joint convexity of `talagrandPersp` on `{(R, s) | 0 ≤ s ≤ R ≤ 1}`. -/
theorem talagrandPersp_convexOn :
    ConvexOn ℝ {x : ℝ × ℝ | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1}
      (fun x ↦ talagrandPersp x.1 x.2) := by
  refine talagrandPersp_convexOn_cone.subset (fun x hx ↦ ⟨hx.1, hx.2.1⟩) ?_
  rintro ⟨R₁, s₁⟩ hx ⟨R₂, s₂⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- Jensen's inequality for `talagrandPersp` over any finite convex combination in
`{(R, s) | 0 ≤ s ≤ R}`. -/
theorem talagrandPersp_sum_le {ι : Type*} (S : Finset ι) {w R s : ι → ℝ}
    (hw₀ : ∀ i ∈ S, 0 ≤ w i) (hw₁ : ∑ i ∈ S, w i = 1)
    (hs₀ : ∀ i ∈ S, 0 ≤ s i) (hsR : ∀ i ∈ S, s i ≤ R i) :
    talagrandPersp (∑ i ∈ S, w i * R i) (∑ i ∈ S, w i * s i) ≤
      ∑ i ∈ S, w i * talagrandPersp (R i) (s i) := by
  have hsum := talagrandPersp_convexOn_cone.map_sum_le (t := S) (w := w)
    (p := fun i ↦ (R i, s i)) hw₀ hw₁ (fun i hi ↦ ⟨hs₀ i hi, hsR i hi⟩)
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hsum

/-- Boundary vanishing `talagrandPersp R 0 = 0` for `R ∈ [0, 1]`. -/
theorem talagrandPersp_zero_right_mem {R : ℝ} (hR : R ∈ Set.Icc (0 : ℝ) 1) :
    talagrandPersp R 0 = 0 := by
  rcases hR.1.eq_or_lt with rfl | hR_pos
  · exact talagrandPersp_zero_right 0
  · rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos le_rfl, zero_div,
      talagrandPhi_zero, mul_zero]

/-- `talagrandPersp R s = 0` whenever `R ≤ 0 ∨ s ≤ 0`. -/
theorem talagrandPersp_eq_zero_of_nonpos {R s : ℝ} (h : R ≤ 0 ∨ s ≤ 0) :
    talagrandPersp R s = 0 := by
  rw [talagrandPersp_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- Antitonicity of `R ↦ talagrandPersp R s` for `0 ≤ s ≤ R₁ ≤ R₂`. -/
theorem talagrandPersp_antitone_fst {R₁ R₂ s : ℝ} (hs : 0 ≤ s) (hsR₁ : s ≤ R₁)
    (hR : R₁ ≤ R₂) :
    talagrandPersp R₂ s ≤ talagrandPersp R₁ s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · have hR₁ : 0 < R₁ := hs_pos.trans_le hsR₁
    have hR₂ : 0 < R₂ := hR₁.trans_le hR
    rw [talagrandPersp_pos_eq hR₁ hs_pos, talagrandPersp_pos_eq hR₂ hs_pos]
    have hlog₁ : 0 < Real.log (Real.exp 1 * R₁ / s) := by
      have harg : 1 < Real.exp 1 * R₁ / s := by
        rw [lt_div_iff₀ hs_pos, one_mul]
        have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        nlinarith
      exact Real.log_pos harg
    have harg_le : Real.exp 1 * R₁ / s ≤ Real.exp 1 * R₂ / s :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (Real.exp_pos 1).le) hs_pos.le
    have hlog_le : Real.log (Real.exp 1 * R₁ / s) ≤ Real.log (Real.exp 1 * R₂ / s) :=
      Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hR₁) hs_pos) harg_le
    exact div_le_div_of_nonneg_left hs_pos.le hlog₁ hlog_le

/-- Monotonicity of `s ↦ talagrandPersp R s` for `0 ≤ s₁ ≤ s₂ ≤ R`. -/
theorem talagrandPersp_monotone_snd {R s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (hs₂R : s₂ ≤ R) :
    talagrandPersp R s₁ ≤ talagrandPersp R s₂ := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs
  rcases (hs₂.trans hs₂R).eq_or_lt with hR0 | hR_pos
  · have hs₁0 : s₁ = 0 := le_antisymm (hs.trans (hs₂R.trans_eq hR0.symm)) hs₁
    have hs₂0 : s₂ = 0 := le_antisymm (hs₂R.trans_eq hR0.symm) hs₂
    subst hs₁0 hs₂0
    simp
  · rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos hs₁,
      talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos hs₂]
    refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
    exact talagrandPhi_strictMonoOn.monotoneOn
      ⟨div_nonneg hs₁ hR_pos.le, (div_le_one hR_pos).mpr (hs.trans hs₂R)⟩
      ⟨div_nonneg hs₂ hR_pos.le, (div_le_one hR_pos).mpr hs₂R⟩
      (div_le_div_of_nonneg_right hs hR_pos.le)

/-- Strict monotonicity of `u ↦ talagrandPersp R (p * (1 - p) * u)` on
`[0, R / (p * (1 - p))]` for `0 < R` and `p ∈ (0, 1)`. -/
theorem talagrandPersp_comp_strictMonoOn {R p : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fun u ↦ talagrandPersp R (p * (1 - p) * u))
      (Set.Icc 0 (R / (p * (1 - p)))) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  intro u hu v hv huv
  dsimp only
  have hsu : 0 ≤ p * (1 - p) * u := mul_nonneg hpq.le hu.1
  have hsv : 0 ≤ p * (1 - p) * v := mul_nonneg hpq.le hv.1
  rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR hsu,
    talagrandPersp_eq_mul_of_pos_of_nonneg hR hsv]
  refine mul_lt_mul_of_pos_left ?_ hR
  have hu_mem : p * (1 - p) * u / R ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hsu hR.le, (div_le_one hR).mpr ?_⟩
    exact (le_div_iff₀' hpq).mp hu.2
  have hv_mem : p * (1 - p) * v / R ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hsv hR.le, (div_le_one hR).mpr ?_⟩
    exact (le_div_iff₀' hpq).mp hv.2
  exact talagrandPhi_strictMonoOn hu_mem hv_mem
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv hpq) hR)

/-- Convexity of `u ↦ talagrandPersp R (p * (1 - p) * u)` on `[0, R / (p * (1 - p))]`
for `0 < R` and `p ∈ (0, 1)`. -/
theorem talagrandPersp_comp_convexOn {R p : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ (Set.Icc 0 (R / (p * (1 - p))))
      (fun u ↦ talagrandPersp R (p * (1 - p) * u)) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨convex_Icc 0 (R / (p * (1 - p))), ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  have hsu : 0 ≤ p * (1 - p) * u := mul_nonneg hpq.le hu.1
  have hsv : 0 ≤ p * (1 - p) * v := mul_nonneg hpq.le hv.1
  have hsuv : 0 ≤ p * (1 - p) * (a * u + b * v) :=
    mul_nonneg hpq.le (add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1))
  rw [talagrandPersp_eq_mul_of_pos_of_nonneg hR hsuv,
    talagrandPersp_eq_mul_of_pos_of_nonneg hR hsu,
    talagrandPersp_eq_mul_of_pos_of_nonneg hR hsv]
  have hu_mem : p * (1 - p) * u / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hsu hR.le, (div_le_one hR).mpr ((le_div_iff₀' hpq).mp hu.2)⟩
  have hv_mem : p * (1 - p) * v / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hsv hR.le, (div_le_one hR).mpr ((le_div_iff₀' hpq).mp hv.2)⟩
  have hconv := talagrandPhi_convexOn.2 hu_mem hv_mem ha hb hab
  simp only [smul_eq_mul] at hconv
  have harg : a * (p * (1 - p) * u / R) + b * (p * (1 - p) * v / R) =
      p * (1 - p) * (a * u + b * v) / R := by ring
  rw [harg] at hconv
  linarith [mul_le_mul_of_nonneg_left hconv hR.le]

/-- Increment bound for `talagrandPersp`:
$F(R, s_2) \le F(R, s_1) + 2(s_2 - s_1) / \log(e R / s_2)$ for $0 \le s_1 < s_2 \le R$. -/
theorem talagrandPersp_sub_le {R s₁ s₂ : ℝ} (hR : 0 < R) (hs₁ : 0 ≤ s₁)
    (hs : s₁ < s₂) (hs₂R : s₂ ≤ R) :
    talagrandPersp R s₂ ≤
      talagrandPersp R s₁ + 2 * (s₂ - s₁) / Real.log (Real.exp 1 * R / s₂) := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs.le
  have hphi := talagrandPhi_sub_le (div_nonneg hs₁ hR.le)
    (div_lt_div_of_pos_right hs hR) ((div_le_one hR).mpr hs₂R)
  have hmul := mul_le_mul_of_nonneg_left hphi hR.le
  rw [← talagrandPersp_eq_mul_of_pos_of_nonneg hR hs₂] at hmul
  have hs₂_pos : 0 < s₂ := hs₁.trans_lt hs
  have harg : Real.exp 1 / (s₂ / R) = Real.exp 1 * R / s₂ := by
    field_simp [hR.ne', hs₂_pos.ne']
  have hterm :
      R * (talagrandPhi (s₁ / R) + 2 * (s₂ / R - s₁ / R) / Real.log (Real.exp 1 / (s₂ / R))) =
        talagrandPersp R s₁ + 2 * (s₂ - s₁) / Real.log (Real.exp 1 * R / s₂) := by
    rw [mul_add, ← talagrandPersp_eq_mul_of_pos_of_nonneg hR hs₁, harg]
    congr 1
    field_simp [hR.ne']
  exact hmul.trans_eq hterm

/-- Increment bound for $u \mapsto F(R, pq\,u)$:
$F(R, pq\,v) \le F(R, pq\,u) + 2pq\,(v - u) / \log(eR / (pq\,v))$ for
$0 < R$, $p \in (0, 1)$, and $0 \le u < v \le R / (pq)$. -/
theorem talagrandPersp_comp_sub_le {R p u v : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1)
    (hu : 0 ≤ u) (huv : u < v) (hvR : v ≤ R / (p * (1 - p))) :
    talagrandPersp R (p * (1 - p) * v) ≤
      talagrandPersp R (p * (1 - p) * u) +
        2 * (p * (1 - p)) * (v - u) / Real.log (Real.exp 1 * R / (p * (1 - p) * v)) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have h := talagrandPersp_sub_le hR (mul_nonneg hpq.le hu)
    (mul_lt_mul_of_pos_left huv hpq) ((le_div_iff₀' hpq).mp hvR)
  simpa only [← mul_sub, mul_assoc] using h

end TalagrandPersp

end Papers.arxiv_2610_32658
