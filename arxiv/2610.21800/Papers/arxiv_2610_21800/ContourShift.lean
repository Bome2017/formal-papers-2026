module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.Defs
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Higher-Order Vertical Contour Shifts and Steen Function Specializations

This module provides:
1. Higher-order vertical contour shifts (`vertical_contour_shift_pole` and
   `vertical_contour_shift_two_poles`), proved inductively from
   `TauCeti.LFunctions.vertical_contour_shift_simple_pole` via `dslope` peeling;
2. Evaluation of the Steen function and Koshliakov's Mellin–Barnes integral in special cases:
   $V(x \mid 0) = e^{-x}$, $\tilde{Z}_{0, r_2}(x) = V(x \mid \bar{0}_{r_2})$, and
   $\tilde{Z}_{r_1, 0}(x) = 2 V(x^2 \mid \bar{0}_{r_1})$.

## Main declarations

* `Papers.arxiv_2610_21800.vertical_contour_shift_pole`
* `Papers.arxiv_2610_21800.vertical_contour_shift_holomorphic`
* `Papers.arxiv_2610_21800.vertical_contour_shift_two_poles`
* `Papers.arxiv_2610_21800.steenFunction_singleton_zero`
* `Papers.arxiv_2610_21800.koshliakovZ_zero_left`
* `Papers.arxiv_2610_21800.koshliakovZ_zero_right`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex`:
  - Eq. `\eqref{Exp fn formula}`: `steenFunction_singleton_zero`
  - Eq. `\eqref{Z value real}`: `koshliakovZ_zero_left`, `koshliakovZ_zero_right`
  - Contour shifts in Lemma `\ref{Special integral lemma}`, Theorem
    `\ref{Theorem Number field analogue Id 220}`, and Theorem
    `\ref{Theorem Number field analogue Id 2nd paper}`: `vertical_contour_shift_pole`,
    `vertical_contour_shift_two_poles`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Vertical Line Integrals of Pure Higher-Order Poles -/

private lemma norm_inv_vertical_pow_le {d y : ℝ} (hd : d ≠ 0) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖(((d : ℂ) + ((t - y : ℝ) : ℂ) * I) ^ (m + 1))⁻¹‖ ≤
      max 8 ((1 + (2 * max (|y| + 1) 1) ^ 2) / |d| ^ (m + 1)) * (1 + t ^ 2)⁻¹ := by
  set R : ℝ := max (|y| + 1) 1
  set z : ℂ := (d : ℂ) + ((t - y : ℝ) : ℂ) * I
  have hd_le : |d| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have ht_le : |t - y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  rw [norm_inv, norm_pow]
  by_cases hbig : 2 * R ≤ |t|
  · have hty : |t| / 2 ≤ |t - y| := by
      have hy : |y| ≤ |t| / 2 := by linarith [le_max_left (|y| + 1) 1]
      linarith [abs_sub_abs_le_abs_sub t y]
    have ht1 : 1 ≤ |t| / 2 := by linarith [le_max_right (|y| + 1) 1]
    have hz1 : 1 ≤ ‖z‖ := ht1.trans (hty.trans ht_le)
    have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ (m + 1) := pow_le_pow_right₀ hz1 (by omega)
    have hsq : (1 + t ^ 2) / 8 ≤ ‖z‖ ^ 2 := by
      have h1 : (|t| / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hty.trans ht_le) 2
      have h2 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
      linarith
    have hden : (1 + t ^ 2) / 8 ≤ ‖z‖ ^ (m + 1) := hsq.trans hpow
    calc (‖z‖ ^ (m + 1))⁻¹ ≤ ((1 + t ^ 2) / 8)⁻¹ := inv_anti₀ (by positivity) hden
      _ = 8 * (1 + t ^ 2)⁻¹ := by field_simp
      _ ≤ max 8 ((1 + (2 * R) ^ 2) / |d| ^ (m + 1)) * (1 + t ^ 2)⁻¹ := by
          gcongr
          exact le_max_left _ _
  · push Not at hbig
    have hpow : |d| ^ (m + 1) ≤ ‖z‖ ^ (m + 1) := pow_le_pow_left₀ (abs_nonneg d) hd_le _
    have ht_sq : 1 + t ^ 2 ≤ 1 + (2 * R) ^ 2 := by
      have : t ^ 2 ≤ (2 * R) ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      linarith
    have hd_pow_pos : 0 < |d| ^ (m + 1) := pow_pos (abs_pos.mpr hd) _
    have h1_le : (1 : ℝ) ≤ (1 + (2 * R) ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact ht_sq
    calc (‖z‖ ^ (m + 1))⁻¹ ≤ (|d| ^ (m + 1))⁻¹ := inv_anti₀ hd_pow_pos hpow
      _ ≤ ((1 + (2 * R) ^ 2) / |d| ^ (m + 1)) * (1 + t ^ 2)⁻¹ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd_pow_pos, inv_mul_cancel₀ hd_pow_pos.ne']
          exact h1_le
      _ ≤ max 8 ((1 + (2 * R) ^ 2) / |d| ^ (m + 1)) * (1 + t ^ 2)⁻¹ := by
          gcongr
          exact le_max_right _ _

private lemma integrable_inv_vertical_pow {d y : ℝ} (hd : d ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun t : ℝ ↦ (((d : ℂ) + ((t - y : ℝ) : ℂ) * I) ^ (m + 1))⁻¹) := by
  have hne (t : ℝ) : (d : ℂ) + ((t - y : ℝ) : ℂ) * I ≠ 0 := fun h ↦
    hd (by simpa using congrArg Complex.re h)
  have hcont : Continuous (fun t : ℝ ↦ (((d : ℂ) + ((t - y : ℝ) : ℂ) * I) ^ (m + 1))⁻¹) :=
    ((continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).mul continuous_const)).pow (m + 1)).inv₀
      (fun t ↦ pow_ne_zero _ (hne t))
  refine (integrable_inv_one_add_sq.const_mul _).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (norm_inv_vertical_pow_le hd hm))

private lemma integral_inv_vertical_pow_eq_zero {d y : ℝ} (hd : d ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t : ℝ, (((d : ℂ) + ((t - y : ℝ) : ℂ) * I) ^ (m + 1))⁻¹ = 0 := by
  have hint := integrable_inv_vertical_pow (y := y) hd hm
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  let z : ℝ → ℂ := fun t ↦ (d : ℂ) + ((t - y : ℝ) : ℂ) * I
  have hzne (t : ℝ) : z t ≠ 0 := fun h ↦ hd (by simpa [z] using congrArg Complex.re h)
  have hderiv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ I / (m : ℂ) * (z u ^ m)⁻¹) ((z t ^ (m + 1))⁻¹) t := by
    have hz : HasDerivAt z I t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ ((u - y : ℝ) : ℂ)) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const y).ofReal_comp
      simpa [z] using (h1.mul_const I).const_add (d : ℂ)
    have hpow := (hz.pow m).inv (pow_ne_zero m (hzne t))
    have hd1 := hpow.const_mul (I / (m : ℂ))
    refine hd1.congr_deriv ?_
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzt0 : z t ≠ 0 := hzne t
    dsimp only [Pi.pow_apply]
    rw [div_mul_div_comm]
    have hnum : I * -(↑m * z t ^ (m - 1) * I) = (m : ℂ) * z t ^ (m - 1) := by
      calc I * -(↑m * z t ^ (m - 1) * I)
          = -(↑m * (I * I) * z t ^ (m - 1)) := by ring
        _ = (m : ℂ) * z t ^ (m - 1) := by rw [Complex.I_mul_I]; ring
    rw [hnum]
    have hzp : z t ^ (m + 1) = z t ^ (m - 1) * z t ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have hzm : z t ^ m = z t ^ (m - 1) * z t := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hzm0 : z t ^ (m - 1) ≠ 0 := pow_ne_zero _ hzt0
    rw [hzp, hzm]
    field_simp [hm0, hzt0, hzm0]
  have heval (T : ℝ) :
      ∫ t in (-T)..T, ((z t ^ (m + 1))⁻¹) =
        I / (m : ℂ) * (z T ^ m)⁻¹ - I / (m : ℂ) * (z (-T) ^ m)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      hint.intervalIntegrable
  have htend_side (s : ℝ → ℝ) (hs : Tendsto (fun T : ℝ ↦ |s T - y|) atTop atTop) :
      Tendsto (fun T : ℝ ↦ I / (m : ℂ) * (z (s T) ^ m)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun T : ℝ ↦ ‖I / (m : ℂ)‖ * (|s T - y| ^ m)⁻¹) atTop (𝓝 0) := by
      have hp : Tendsto (fun T : ℝ ↦ |s T - y| ^ m) atTop atTop :=
        (tendsto_pow_atTop (by omega : m ≠ 0)).comp hs
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hs.eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_inv, norm_pow]
    have hle : |s T - y| ≤ ‖z (s T)‖ := by
      simpa [z] using Complex.abs_im_le_norm (z (s T))
    have hp_le : |s T - y| ^ m ≤ ‖z (s T)‖ ^ m := pow_le_pow_left₀ hT.le hle m
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hT m) hp_le) (norm_nonneg _)
  have hlim2 : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, ((z t ^ (m + 1))⁻¹)) atTop (𝓝 (0 - 0)) := by
    simp_rw [heval]
    refine (htend_side id ?_).sub (htend_side Neg.neg ?_)
    · exact tendsto_abs_atTop_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    · have hneg : Tendsto (fun T : ℝ ↦ -T - y) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
      exact tendsto_abs_atBot_atTop.comp hneg
  rw [sub_self] at hlim2
  exact tendsto_nhds_unique hlim hlim2

/-! ### 2. Higher-Order Vertical Contour Shift -/

private lemma residue_sub_pow_eq_zero {c : ℂ} {m : ℕ} (hm : 1 ≤ m) (s₀ : ℂ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ c / (s - s₀) ^ (m + 1)) s₀ = 0 := by
  have han : AnalyticAt ℂ (fun _ : ℂ ↦ c) s₀ := analyticAt_const
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [TauCeti.Contour.residue_div_sub_pow_of_analyticAt han (k + 1), iteratedDeriv_succ']
  simp [deriv_const']

/-- **Higher-order vertical contour shift across a single pole**: if `g` is holomorphic on an open
strip `{s | a - ε < s.re ∧ s.re < b + ε}` containing `[a, b]` (`ε > 0`, `a < Re s₀ < b`) and
`g(s) / (s - s₀)^m` (`m ≥ 1`) satisfies uniform `O(1 / (1 + t²))` decay for `|t| ≥ T₀`, then
`verticalLineIntegral b (fun s ↦ g s / (s - s₀)^m) = residue (fun s ↦ g s / (s - s₀)^m) s₀ +
verticalLineIntegral a (fun s ↦ g s / (s - s₀)^m)`. -/
theorem vertical_contour_shift_pole {g : ℂ → ℂ} {a b ε : ℝ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b)
    (hg_diff : DifferentiableOn ℂ g {s : ℂ | a - ε < s.re ∧ s.re < b + ε})
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |s₀.im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - s₀) ^ m‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ g ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) ^ m) ∧
    Integrable (fun t : ℝ ↦ g ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) ^ m) ∧
    verticalLineIntegral b (fun s ↦ g s / (s - s₀) ^ m) =
      TauCeti.Contour.residue (fun s ↦ g s / (s - s₀) ^ m) s₀ +
        verticalLineIntegral a (fun s ↦ g s / (s - s₀) ^ m) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, pow_one] at hdecay ⊢
      obtain ⟨B, T₀, hB, hT₀, hdec⟩ := hdecay
      let shift : ℝ := 1 - a
      let s₀' : ℂ := s₀ + (shift : ℂ)
      let g' : ℂ → ℂ := fun w ↦ g (w - (shift : ℂ))
      let R : ℂ := g s₀
      let Φ : ℂ → ℂ := fun w ↦ g' w / (w - s₀')
      let Ψ : ℂ → ℂ := fun w ↦ dslope g' s₀' w + R / (w + 2)
      have hopen : IsOpen {s : ℂ | a - ε < s.re ∧ s.re < b + ε} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      have hopen' : IsOpen {w : ℂ | (1 - ε : ℝ) < w.re ∧ w.re < b + shift + ε} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      have hg'_diff :
          DifferentiableOn ℂ g' {w : ℂ | (1 - ε : ℝ) < w.re ∧ w.re < b + shift + ε} := by
        intro w hw
        have hw' : w - (shift : ℂ) ∈ {s : ℂ | a - ε < s.re ∧ s.re < b + ε} := by
          simp only [mem_ofPred_eq, sub_re, ofReal_re, shift] at hw ⊢
          constructor <;> linarith [hw.1, hw.2]
        exact ((hg_diff _ hw').differentiableAt (hopen.mem_nhds hw')).comp w
          (differentiableAt_id.sub (differentiableAt_const _)) |>.differentiableWithinAt
      have hs₀'_open : s₀' ∈ {w : ℂ | (1 - ε : ℝ) < w.re ∧ w.re < b + shift + ε} := by
        simp only [mem_ofPred_eq, s₀', add_re, ofReal_re, shift]
        constructor <;> linarith
      have hdslope'_diff :
          DifferentiableOn ℂ (dslope g' s₀')
            {w : ℂ | (1 - ε : ℝ) < w.re ∧ w.re < b + shift + ε} :=
        (Complex.differentiableOn_dslope (hopen'.mem_nhds hs₀'_open)).mpr hg'_diff
      have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc 1 (b + shift)) := by
        intro w hw
        have hw_open : w ∈ {w : ℂ | (1 - ε : ℝ) < w.re ∧ w.re < b + shift + ε} := by
          simp only [mem_preimage, mem_Icc] at hw
          simp only [mem_ofPred_eq]
          constructor <;> linarith [hw.1, hw.2]
        have hd1 : DifferentiableAt ℂ (dslope g' s₀') w :=
          (hdslope'_diff w hw_open).differentiableAt (hopen'.mem_nhds hw_open)
        have hw2 : w + 2 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h
          simp only [mem_preimage, mem_Icc] at hw
          simp at this
          linarith [hw.1]
        have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ R / (u + 2)) w :=
          (differentiableAt_const R).div
            (differentiableAt_id.add (differentiableAt_const 2)) hw2
        exact (hd1.add hd2).differentiableWithinAt
      have hΨ_eq : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ b + shift → w ≠ s₀' →
          Ψ w = Φ w - R * ((w - s₀')⁻¹ - (w + 2)⁻¹) := by
        intro w _ _ hw
        dsimp only [Ψ, Φ, R, g']
        rw [dslope_of_ne _ hw, slope_def_field]
        have hs₀'_sub : s₀' - (shift : ℂ) = s₀ := by dsimp only [s₀']; ring
        rw [hs₀'_sub]
        field_simp [sub_ne_zero.mpr hw]
        ring
      have hs₀'_im : s₀'.im = s₀.im := by simp [s₀']
      have hshift_eq (σ t : ℝ) :
          Φ (((σ + shift : ℝ) : ℂ) + (t : ℂ) * I) =
            g ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - s₀) := by
        dsimp only [Φ, g', s₀']
        have h1 : (((σ + shift : ℝ) : ℂ) + (t : ℂ) * I) - (shift : ℂ) =
            (σ : ℂ) + (t : ℂ) * I := by push_cast; ring
        have h2 : (((σ + shift : ℝ) : ℂ) + (t : ℂ) * I) - (s₀ + (shift : ℂ)) =
            ((σ : ℂ) + (t : ℂ) * I) - s₀ := by push_cast; ring
        rw [h1, h2]
      have h_simple := TauCeti.LFunctions.vertical_contour_shift_simple_pole
        (a := 1) (b := b + shift) (s₀ := s₀') (R := R)
        (by dsimp [shift]; linarith)
        (by simp [s₀', shift]; linarith)
        (by simp [s₀', shift]; linarith)
        (by norm_num)
        hΨ_diff hΨ_eq
        ⟨B, T₀, hB, by rwa [hs₀'_im], fun σ' t hσ' ht ↦ by
          have hσ : σ' - shift ∈ Icc a b := ⟨by dsimp [shift] at hσ' ⊢; linarith [hσ'.1],
            by dsimp [shift] at hσ' ⊢; linarith [hσ'.2]⟩
          have heq := hshift_eq (σ' - shift) t
          have hσ_add : σ' - shift + shift = σ' := sub_add_cancel σ' shift
          rw [hσ_add] at heq
          rw [heq]
          exact hdec (σ' - shift) t hσ ht⟩
      have ha_eq : (1 : ℝ) = a + shift := by dsimp [shift]; ring
      have hs₀_in : s₀ ∈ {s : ℂ | a - ε < s.re ∧ s.re < b + ε} := by
        simp only [mem_ofPred_eq]
        constructor <;> linarith
      have hres : TauCeti.Contour.residue (fun s ↦ g s / (s - s₀)) s₀ = R := by
        have hg_an : AnalyticAt ℂ g s₀ := (hg_diff.analyticOnNhd hopen) s₀ hs₀_in
        simpa [R] using TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0
      refine ⟨?_, ?_, ?_⟩
      · have hb1 := h_simple.1
        have hfun_b : (fun t : ℝ ↦ Φ (((b + shift : ℝ) : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ ↦ g ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) :=
          funext (hshift_eq b)
        rwa [hfun_b] at hb1
      · have ha1 := h_simple.2.1
        rw [ha_eq] at ha1
        have hfun_a : (fun t : ℝ ↦ Φ (((a + shift : ℝ) : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ ↦ g ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) :=
          funext (hshift_eq a)
        rwa [hfun_a] at ha1
      · rw [verticalLineIntegral_def, verticalLineIntegral_def, hres]
        have h3 := h_simple.2.2
        have hint_b : ∫ t : ℝ, Φ (((b + shift : ℝ) : ℂ) + (t : ℂ) * I) =
            ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) :=
          integral_congr_ae (Eventually.of_forall (hshift_eq b))
        have hint_a : ∫ t : ℝ, Φ (((1 : ℝ) : ℂ) + (t : ℂ) * I) =
            ∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) := by
          rw [ha_eq]
          exact integral_congr_ae (Eventually.of_forall (hshift_eq a))
        rw [hint_b, hint_a] at h3
        exact h3
    · obtain ⟨B, T₀, hB, hT₀, hdec⟩ := hdecay
      have hopen : IsOpen {s : ℂ | a - ε < s.re ∧ s.re < b + ε} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      have hs₀_mem : s₀ ∈ {s : ℂ | a - ε < s.re ∧ s.re < b + ε} := ⟨by linarith, by linarith⟩
      have hdslope_diff : DifferentiableOn ℂ (dslope g s₀) {s : ℂ | a - ε < s.re ∧ s.re < b + ε} :=
        (Complex.differentiableOn_dslope (hopen.mem_nhds hs₀_mem)).mpr hg_diff
      have hsplit (s : ℂ) (hs : s ≠ s₀) :
          g s / (s - s₀) ^ (m + 1) =
            dslope g s₀ s / (s - s₀) ^ m + g s₀ / (s - s₀) ^ (m + 1) := by
        rw [dslope_of_ne _ hs, slope_def_field]
        have hs' : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
        rw [pow_succ']
        field_simp [hs']
        ring
      have hdec' : ∃ B' T₀' : ℝ, 0 < B' ∧ |s₀.im| + 1 ≤ T₀' ∧
          ∀ σ t : ℝ, σ ∈ Icc a b → T₀' ≤ |t| →
            ‖dslope g s₀ ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - s₀) ^ m‖ ≤
              B' / (1 + t ^ 2) := by
        set T₀' : ℝ := max T₀ (2 * max (|s₀.im| + 1) 1)
        refine ⟨B + ‖g s₀‖ * 8, T₀', by positivity,
          le_trans (by linarith [le_max_left (|s₀.im| + 1) 1, abs_nonneg s₀.im]) (le_max_right _ _),
          fun σ t hσ ht ↦ ?_⟩
        set s : ℂ := (σ : ℂ) + (t : ℂ) * I
        have ht_big : 2 * max (|s₀.im| + 1) 1 ≤ |t| := (le_max_right _ _).trans ht
        have hty : |t| / 2 ≤ |t - s₀.im| := by
          have hy : |s₀.im| ≤ |t| / 2 := by linarith [le_max_left (|s₀.im| + 1) 1]
          linarith [abs_sub_abs_le_abs_sub t s₀.im]
        have ht1 : 1 ≤ |t| / 2 := by linarith [le_max_right (|s₀.im| + 1) 1]
        have hs_im_le : |t - s₀.im| ≤ ‖s - s₀‖ := by
          simpa [s] using Complex.abs_im_le_norm (s - s₀)
        have hs_ne : s ≠ s₀ := fun h ↦ by
          rw [h, sub_self, norm_zero] at hs_im_le
          linarith
        have hsub_eq : dslope g s₀ s / (s - s₀) ^ m =
            g s / (s - s₀) ^ (m + 1) - g s₀ / (s - s₀) ^ (m + 1) := by
          rw [hsplit s hs_ne]; ring
        rw [hsub_eq]
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖g s / (s - s₀) ^ (m + 1)‖ ≤ B / (1 + t ^ 2) :=
          hdec σ t hσ ((le_max_left _ _).trans ht)
        have hnorm1 : 1 ≤ ‖s - s₀‖ := ht1.trans (hty.trans hs_im_le)
        have hpow : ‖s - s₀‖ ^ 2 ≤ ‖s - s₀‖ ^ (m + 1) := pow_le_pow_right₀ hnorm1 (by omega)
        have hsq : (1 + t ^ 2) / 8 ≤ ‖s - s₀‖ ^ 2 := by
          have h1' : (|t| / 2) ^ 2 ≤ ‖s - s₀‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hty.trans hs_im_le) 2
          have h2' : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
          linarith
        have hden : (1 + t ^ 2) / 8 ≤ ‖s - s₀‖ ^ (m + 1) := hsq.trans hpow
        have hinv : (‖s - s₀‖ ^ (m + 1))⁻¹ ≤ 8 / (1 + t ^ 2) := by
          calc (‖s - s₀‖ ^ (m + 1))⁻¹ ≤ ((1 + t ^ 2) / 8)⁻¹ := inv_anti₀ (by positivity) hden
            _ = 8 / (1 + t ^ 2) := by field_simp
        have h2 : ‖g s₀ / (s - s₀) ^ (m + 1)‖ ≤ ‖g s₀‖ * 8 / (1 + t ^ 2) := by
          rw [norm_div, norm_pow, div_eq_mul_inv, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        rw [add_div]
        linarith
      obtain ⟨hint_b', hint_a', hshift'⟩ := ih hm_pos hdslope_diff hdec'
      have hpole_int (σ : ℝ) (hσ : σ ≠ s₀.re) :
          Integrable (fun t : ℝ ↦ g s₀ / (((σ : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1)) ∧
          ∫ t : ℝ, g s₀ / (((σ : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1) = 0 := by
        have hzeq (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) - s₀ =
            ((σ - s₀.re : ℝ) : ℂ) + ((t - s₀.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        simp_rw [div_eq_mul_inv, hzeq]
        refine ⟨(integrable_inv_vertical_pow (sub_ne_zero.mpr hσ) hm_pos).const_mul _, ?_⟩
        rw [integral_const_mul, integral_inv_vertical_pow_eq_zero (sub_ne_zero.mpr hσ) hm_pos,
          mul_zero]
      have hb_split :
          (fun t : ℝ ↦ g ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1)) =
          fun t : ℝ ↦ dslope g s₀ ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) ^ m +
            g s₀ / (((b : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1) := by
        funext t
        exact hsplit _ (fun h ↦ hs₀_hi.ne' (by simpa using congrArg Complex.re h))
      have ha_split :
          (fun t : ℝ ↦ g ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1)) =
          fun t : ℝ ↦ dslope g s₀ ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) ^ m +
            g s₀ / (((a : ℂ) + (t : ℂ) * I) - s₀) ^ (m + 1) := by
        funext t
        exact hsplit _ (fun h ↦ hs₀_lo.ne (by simpa using congrArg Complex.re h))
      have hres_eq : TauCeti.Contour.residue (fun s ↦ g s / (s - s₀) ^ (m + 1)) s₀ =
          TauCeti.Contour.residue (fun s ↦ dslope g s₀ s / (s - s₀) ^ m) s₀ := by
        have hmero1 : MeromorphicAt (fun s ↦ dslope g s₀ s / (s - s₀) ^ m) s₀ := by
          have hd : AnalyticAt ℂ (dslope g s₀) s₀ := (hdslope_diff.analyticOnNhd hopen) s₀ hs₀_mem
          exact hd.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow m).meromorphicAt
        have hmero2 : MeromorphicAt (fun s ↦ g s₀ / (s - s₀) ^ (m + 1)) s₀ :=
          analyticAt_const.meromorphicAt.div
            ((analyticAt_id.sub analyticAt_const).pow (m + 1)).meromorphicAt
        have hcongr : (fun s ↦ g s / (s - s₀) ^ (m + 1)) =ᶠ[𝓝[≠] s₀]
            (fun s ↦ dslope g s₀ s / (s - s₀) ^ m) + (fun s ↦ g s₀ / (s - s₀) ^ (m + 1)) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hsplit s hs
        rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
          TauCeti.Contour.residue_add hmero1 hmero2,
          residue_sub_pow_eq_zero hm_pos s₀, add_zero]
      refine ⟨hb_split ▸ hint_b'.add (hpole_int b hs₀_hi.ne').1,
        ha_split ▸ hint_a'.add (hpole_int a hs₀_lo.ne).1, ?_⟩
      rw [verticalLineIntegral_def, verticalLineIntegral_def, hb_split, ha_split,
        integral_add hint_b' (hpole_int b hs₀_hi.ne').1, (hpole_int b hs₀_hi.ne').2, add_zero,
        integral_add hint_a' (hpole_int a hs₀_lo.ne).1, (hpole_int a hs₀_lo.ne).2, add_zero,
        hres_eq]
      simpa only [verticalLineIntegral_def] using hshift'

/-- **Holomorphic vertical contour shift** (pole-free strip): if `f` is holomorphic on an open
strip `{s | a - ε < s.re ∧ s.re < b + ε}` containing `[a, b]` (`ε > 0`, `a < b`) with uniform
`O(1 / (1 + t²))` decay for `|t| ≥ T₀`, then `verticalLineIntegral b f = verticalLineIntegral a f`.
-/
theorem vertical_contour_shift_holomorphic {f : ℂ → ℂ} {a b ε : ℝ} (hε : 0 < ε) (hab : a < b)
    (hf_diff : DifferentiableOn ℂ f {s : ℂ | a - ε < s.re ∧ s.re < b + ε})
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ f ((b : ℂ) + (t : ℂ) * I)) ∧
    Integrable (fun t : ℝ ↦ f ((a : ℂ) + (t : ℂ) * I)) ∧
    verticalLineIntegral b f = verticalLineIntegral a f := by
  obtain ⟨B, T₀, hB, hT₀, hdec⟩ := hdecay
  let s₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  let g : ℂ → ℂ := fun s ↦ f s * (s - s₀)
  have hs₀_lo : a < s₀.re := by simp [s₀]; linarith
  have hs₀_hi : s₀.re < b := by simp [s₀]; linarith
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | a - ε < s.re ∧ s.re < b + ε} :=
    hf_diff.mul (differentiableOn_id.sub (differentiableOn_const s₀))
  have hdiv_eq (s : ℂ) (hs : s ≠ s₀) : g s / (s - s₀) ^ 1 = f s := by
    simp only [g, pow_one]
    exact mul_div_cancel_right₀ (f s) (sub_ne_zero.mpr hs)
  have hdec' : ∃ B' T₀' : ℝ, 0 < B' ∧ |s₀.im| + 1 ≤ T₀' ∧
      ∀ σ t : ℝ, σ ∈ Icc a b → T₀' ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - s₀) ^ 1‖ ≤ B' / (1 + t ^ 2) := by
    refine ⟨B, T₀, hB, by simpa [s₀] using hT₀, fun σ t hσ ht ↦ ?_⟩
    have hne : (σ : ℂ) + (t : ℂ) * I ≠ s₀ := fun h ↦ by
      have him : t = 0 := by
        have h1 := congrArg Complex.im h
        simp only [add_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
          s₀] at h1
        exact h1
      subst him
      simp only [abs_zero] at ht
      linarith
    rw [hdiv_eq _ hne]
    exact hdec σ t hσ ht
  obtain ⟨hb, ha, hshift⟩ := vertical_contour_shift_pole (m := 1) le_rfl hε hs₀_lo hs₀_hi
    hg_diff hdec'
  have hb_eq : (fun t : ℝ ↦ g ((b : ℂ) + (t : ℂ) * I) / (((b : ℂ) + (t : ℂ) * I) - s₀) ^ 1) =
      fun t : ℝ ↦ f ((b : ℂ) + (t : ℂ) * I) := by
    funext t
    exact hdiv_eq _ (fun h ↦ hs₀_hi.ne' (by simpa using congrArg Complex.re h))
  have ha_eq : (fun t : ℝ ↦ g ((a : ℂ) + (t : ℂ) * I) / (((a : ℂ) + (t : ℂ) * I) - s₀) ^ 1) =
      fun t : ℝ ↦ f ((a : ℂ) + (t : ℂ) * I) := by
    funext t
    exact hdiv_eq _ (fun h ↦ hs₀_lo.ne (by simpa using congrArg Complex.re h))
  have hres0 : TauCeti.Contour.residue (fun s ↦ g s / (s - s₀) ^ 1) s₀ = 0 := by
    have hopen : IsOpen {s : ℂ | a - ε < s.re ∧ s.re < b + ε} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hs₀_mem : s₀ ∈ {s : ℂ | a - ε < s.re ∧ s.re < b + ε} := ⟨by linarith, by linarith⟩
    have hgan : AnalyticAt ℂ g s₀ := (hg_diff.analyticOnNhd hopen) s₀ hs₀_mem
    simpa [g] using TauCeti.Contour.residue_div_sub_pow_of_analyticAt hgan 0
  refine ⟨hb_eq ▸ hb, ha_eq ▸ ha, ?_⟩
  rw [verticalLineIntegral_def, verticalLineIntegral_def] at hshift ⊢
  rw [hb_eq, ha_eq, hres0, zero_add] at hshift
  exact hshift

/-- **Vertical contour shift across two poles** (`a < Re s₁ < c < Re s₂ < b`). -/
theorem vertical_contour_shift_two_poles {F : ℂ → ℂ} {a c b : ℝ} {s₁ s₂ : ℂ}
    (hshift1 : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * I)) ∧
      Integrable (fun t : ℝ ↦ F ((a : ℂ) + (t : ℂ) * I)) ∧
      verticalLineIntegral c F = TauCeti.Contour.residue F s₁ + verticalLineIntegral a F)
    (hshift2 : Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * I)) ∧
      Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * I)) ∧
      verticalLineIntegral b F = TauCeti.Contour.residue F s₂ + verticalLineIntegral c F) :
    Integrable (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * I)) ∧
    Integrable (fun t : ℝ ↦ F ((a : ℂ) + (t : ℂ) * I)) ∧
    verticalLineIntegral b F =
      TauCeti.Contour.residue F s₁ + TauCeti.Contour.residue F s₂ + verticalLineIntegral a F := by
  refine ⟨hshift2.1, hshift1.2.1, ?_⟩
  rw [hshift2.2.2, hshift1.2.2]
  ring

/-! ### 3. Steen Function and Koshliakov's $\tilde{Z}_{r_1, r_2}$ Specializations -/

/-- Eq. `\eqref{Exp fn formula}`: $V(x \mid 0) = e^{-x}$ for $x > 0$ and $c > 0$. -/
theorem steenFunction_singleton_zero {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    steenFunction (x : ℂ) [0] c = (Real.exp (-x) : ℝ) := by
  rw [steenFunction_def, verticalLineIntegral_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero]
  have hfun : (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) =
      fun t : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) * Complex.Gamma ((c : ℂ) + (t : ℂ) * I) := by
    funext t; ring
  rw [hfun, Complex.integral_cpow_neg_mul_Gamma hc hx]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Eq. `\eqref{Z value real}` (left): $\tilde{Z}_{0, r_2}(x) = V(x \mid \bar{0}_{r_2})$. -/
theorem koshliakovZ_zero_left (r₂ : ℕ) (x : ℂ) (c : ℝ) :
    koshliakovZ 0 r₂ x c = steenFunction x (List.replicate r₂ 0) c := by
  rw [koshliakovZ_def, steenFunction_def, verticalLineIntegral_def, verticalLineIntegral_def]
  congr 2
  funext t
  simp [List.map_replicate, List.prod_replicate]

/-- Eq. `\eqref{Z value real}` (right): $\tilde{Z}_{r_1, 0}(x) = 2 V(x^2 \mid \bar{0}_{r_1})$ for
$x > 0$ and any $c \in \mathbb{R}$. -/
theorem koshliakovZ_zero_right (r₁ : ℕ) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    koshliakovZ r₁ 0 (x : ℂ) c =
      2 * steenFunction ((x : ℂ) ^ 2) (List.replicate r₁ 0) (c / 2) := by
  rw [koshliakovZ_def, steenFunction_def, verticalLineIntegral_def, verticalLineIntegral_def]
  simp only [pow_zero, mul_one, List.map_replicate, List.prod_replicate, add_zero]
  have hsub : ∫ t : ℝ, Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ r₁ *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) =
      (2 : ℂ) * ∫ u : ℝ, Complex.Gamma (((c / 2 : ℝ) : ℂ) + (u : ℂ) * I) ^ r₁ *
        ((x : ℂ) ^ 2) ^ (-(((c / 2 : ℝ) : ℂ) + (u : ℂ) * I)) := by
    have hch := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.Gamma (((c / 2 : ℝ) : ℂ) + (u : ℂ) * I) ^ r₁ *
        ((x : ℂ) ^ 2) ^ (-(((c / 2 : ℝ) : ℂ) + (u : ℂ) * I))) (1 / 2 : ℝ)
    simp only [one_div, inv_inv, Complex.real_smul] at hch
    rw [show |(2 : ℝ)| = (2 : ℝ) by norm_num] at hch
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hch ⊢
    rw [← hch]
    congr 1
    funext t
    have harg : ((c : ℂ) + (t : ℂ) * I) / 2 =
        (c : ℂ) / 2 + ((2⁻¹ * t : ℝ) : ℂ) * I := by
      push_cast; ring
    have hpow : (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) =
        ((x : ℂ) ^ 2) ^ (-((c : ℂ) / 2 + ((2⁻¹ * t : ℝ) : ℂ) * I)) := by
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hx2 : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx2]
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_log (sq_nonneg x),
        ← Complex.ofReal_log hx.le, Real.log_pow]
      push_cast
      ring
    rw [harg, hpow]
  rw [hsub]
  ring

end Papers.arxiv_2610_21800
