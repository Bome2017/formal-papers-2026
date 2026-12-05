module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.Asymptotics
public import Papers.arxiv_2602_10721.Main

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Disproof of the `(1 + o(t))` Error Claim in `(3.5)` (Source Label `\eqref{4.10}`)

In Section 3 (`Hu-Ma-Song-Wang-3-6-1.tex`, `arXiv:2602.10721v2`, lines 492–496, `(3.5)`,
source label `\eqref{4.10}`), the proof of Proposition 2.5 writes
`H_ℓ(1 - t) t^{(ℓ+3)/2} = K_ℓ · (1 + o(t))` as `t → 0⁺`. While the leading asymptotic
`H_ℓ(1 - t) t^{(ℓ+3)/2} → K_ℓ` (Proposition 2.5) and all resulting moment equivalences in
Theorem 1.1 remain completely true, the `o(t)` remainder rate fails already at `c = 1, ℓ = 0`,
where `H_0(1 - t) t^{3/2} - K_0` is of order `-Θ(√t)` (specifically `≤ -(1 / 4) * √t` for all
sufficiently small `t > 0`) rather than `o(t)`.

## Main declarations

* `Papers.arxiv_2602_10721.IsORRW.errata_4_10_not_littleO_t`: disproof of
  `H_0(1 - t) t^{3/2} - K_0 = o(t)` as `t → 0⁺` for any `IsORRW 1 P ℱ X`.
* `Papers.arxiv_2602_10721.errata_4_10_not_littleO_t`: canonical path-space disproof on
  `(ℕ → ℕ, orrwLaw 1)` for `orrwCoord`.

## Source correspondence

Corresponds to Section 3, `(3.5)` (source label `\eqref{4.10}`, lines 492–496 of
`Hu-Ma-Song-Wang-3-6-1.tex`, `arXiv:2602.10721v2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2602_10721

/-! ### 1. Elementary calculus and numerical integration bounds -/

section CalculusHelpers

private lemma exp_le_one_add_add_sq {z : ℝ} (hz : z ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
  by_cases hz0 : z ≤ 0
  · let k : ℝ → ℝ := fun u ↦ 1 + u + u ^ 2 / 2 - Real.exp u
    have hk_cont : ContinuousOn k (Set.Iic 0) :=
      (((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2)).sub
        Real.continuous_exp).continuousOn
    have hk_deriv : ∀ u ∈ interior (Set.Iic (0 : ℝ)),
        HasDerivWithinAt k (1 + u - Real.exp u) (interior (Set.Iic (0 : ℝ))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have hd2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u :=
        ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
      have hsub : HasDerivAt k (1 + u - Real.exp u) u := by
        convert (hd1.add hd2).sub (Real.hasDerivAt_exp u) using 1
      exact hsub.hasDerivWithinAt
    have hanti : AntitoneOn k (Set.Iic 0) := by
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (f := fun u ↦ -k u)
        (f' := fun u ↦ -(1 + u - Real.exp u)) (convex_Iic 0) hk_cont.neg
        (fun u hu ↦ (hk_deriv u hu).neg)
        (fun u _ ↦ by linarith [Real.add_one_le_exp u])
      intro a ha b hb hab
      have := hmono ha hb hab
      dsimp only at this
      linarith
    have hle := hanti (Set.mem_Iic.mpr hz0) (Set.mem_Iic.mpr le_rfl) hz0
    have hk0 : k 0 = 0 := by simp [k]
    rw [hk0] at hle
    dsimp only [k] at hle
    nlinarith [sq_nonneg z]
  · have hz_ge : 0 ≤ z := le_of_not_ge hz0
    let h : ℝ → ℝ := fun u ↦ Real.exp (-u) * (1 + u + u ^ 2)
    have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
      ((Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.add continuous_id).add (continuous_pow 2))).continuousOn
    have hh_deriv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1),
        HasDerivWithinAt h (Real.exp (-u) * (u * (1 - u))) (interior (Set.Icc (0 : ℝ) 1)) u :=
      fun u _ ↦ by
      have hd_exp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        convert (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u) using 1
        · rfl
        · ring
      have hd_poly : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2) (1 + 2 * u) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).add
          (hasDerivAt_pow 2 u) using 1
        · ext v; simp
        · simp
      have hmul : HasDerivAt h (Real.exp (-u) * (u * (1 - u))) u :=
        (hd_exp.mul hd_poly).congr_deriv (by ring)
      exact hmul.hasDerivWithinAt
    have hmono : MonotoneOn h (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hh_cont hh_deriv fun u hu ↦ by
        rw [interior_Icc] at hu
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hu.1.le (by linarith [hu.2]))
    have hle := hmono (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
      (Set.mem_Icc.mpr ⟨hz_ge, hz⟩) hz_ge
    have hh0 : h 0 = 1 := by simp [h]
    rw [hh0] at hle
    dsimp only [h] at hle
    have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    calc Real.exp z = Real.exp z * 1 := (mul_one _).symm
      _ ≤ Real.exp z * (Real.exp (-z) * (1 + z + z ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hexp_pos.le
      _ = (Real.exp z * Real.exp (-z)) * (1 + z + z ^ 2) := by ring
      _ = 1 + z + z ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma log_one_add_ge_sub {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let F : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun u hu ↦ by
    have hu1 : 1 + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    exact (((continuousAt_const.add continuousAt_id).log hu1).sub
      (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
  have hF_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt F (u ^ 2 / (1 + u)) (interior (Set.Ici (0 : ℝ))) u := fun u hu ↦ by
    rw [interior_Ici] at hu
    have hu1 : 1 + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + u)) u :=
      (((hasDerivAt_id u).const_add 1).log hu1).congr_deriv (by simp [one_div])
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u :=
      ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
    have hsub : HasDerivAt F (u ^ 2 / (1 + u)) u :=
      (hlog.sub ((hasDerivAt_id u).sub hsq)).congr_deriv (by field_simp [hu1]; ring)
    exact hsub.hasDerivWithinAt
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hF_cont hF_deriv fun u hu ↦ by
      rw [interior_Ici] at hu
      have hu1 : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
      exact div_nonneg (sq_nonneg u) hu1.le
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hle
  dsimp only [F] at hle
  linarith

private lemma trapezoid_error_bound {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (_hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |(∫ y in a..b, f y) - ((b - a) / 2) * (f a + f b)| ≤ (1 / 6 : ℝ) * M * (b - a) ^ 3 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let ψ : ℝ → ℝ := fun y ↦ (y - a) * f' y - f y
  have hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ ((y - a) * f'' y) y := fun y hy ↦
    ((((hasDerivAt_id y).sub_const a).mul (hf' y hy)).sub (hf y hy)).congr_deriv (by simp)
  have hψ_bound : ∀ x ∈ Set.Icc a b, |ψ x - ψ a| ≤ M * (x - a) ^ 2 := fun x hx ↦ by
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hx.2
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hψ_deriv y (hsub hy)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        have hyx : y - a ≤ x - a := by linarith [hy.2]
        exact mul_le_mul hyx (hbd y (hsub hy)) (abs_nonneg _) (sub_nonneg.mpr hx.1))
      (convex_Icc a x) (Set.mem_Icc.mpr ⟨le_rfl, hx.1⟩) (Set.mem_Icc.mpr ⟨hx.1, le_rfl⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hlip
    linarith [show ((x - a) * M) * (x - a) = M * (x - a) ^ 2 by ring]
  let Φ : ℝ → ℝ := fun x ↦ (∫ y in a..x, f y) - ((x - a) / 2) * (f a + f x)
  let Φ' : ℝ → ℝ := fun x ↦ f x - (1 / 2) * (f a + f x) - ((x - a) / 2) * f' x
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := by
    have hint_cont : ContinuousOn (fun x ↦ ∫ y in a..x, f y) (Set.Icc a b) :=
      Set.uIcc_of_le hlt.le ▸ intervalIntegral.continuousOn_primitive_interval'
        (hcont.intervalIntegrable_of_Icc hlt.le) Set.left_mem_uIcc
    exact hint_cont.sub ((((continuous_id.sub continuous_const).div_const 2).continuousOn).mul
      (continuousOn_const.add hcont))
  have hΦ_deriv : ∀ x ∈ interior (Set.Icc a b),
      HasDerivWithinAt Φ (Φ' x) (interior (Set.Icc a b)) x := fun x hx ↦ by
    have hx_icc : x ∈ Set.Icc a b := interior_subset hx
    have hfact : Fact (x ∈ Set.Icc a b) := ⟨hx_icc⟩
    have hint_d : HasDerivWithinAt (fun t ↦ ∫ y in a..t, f y) (f x) (Set.Icc a b) x :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hcont.mono (Set.Icc_subset_Icc le_rfl hx_icc.2)).intervalIntegrable_of_Icc hx_icc.1)
        (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
        (hcont.continuousWithinAt hx_icc)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - a) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const 2
    have hpoly_d : HasDerivAt (fun t ↦ ((t - a) / 2) * (f a + f t))
        ((1 / 2) * (f a + f x) + ((x - a) / 2) * f' x) x :=
      hd1.mul ((hf x hx_icc).const_add (f a))
    exact ((hint_d.mono interior_subset).sub hpoly_d.hasDerivWithinAt).congr_deriv
      (by dsimp only [Φ']; ring)
  have hΦ'_bound : ∀ x ∈ Set.Icc a b, |Φ' x| ≤ (1 / 2 : ℝ) * M * (x - a) ^ 2 := fun x hx ↦ by
    have hid : Φ' x = -(1 / 2 : ℝ) * (ψ x - ψ a) := by dsimp only [Φ', ψ]; ring
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hψ_bound x hx]
  let U : ℝ → ℝ := fun x ↦ (1 / 6 : ℝ) * M * (x - a) ^ 3 - Φ x
  let L : ℝ → ℝ := fun x ↦ (1 / 6 : ℝ) * M * (x - a) ^ 3 + Φ x
  have hcub_cont : ContinuousOn (fun x ↦ (1 / 6 : ℝ) * M * (x - a) ^ 3) (Set.Icc a b) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn
  have hcub_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * M * (t - a) ^ 3)
      ((1 / 2 : ℝ) * M * (x - a) ^ 2) x := fun x ↦
    ((((hasDerivAt_id x).sub_const a).pow 3).const_mul ((1 / 6 : ℝ) * M)).congr_deriv
      (by dsimp only [id]; ring)
  have hU_mono : MonotoneOn U (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hcub_cont.sub hΦ_cont)
      (fun x hx ↦ ((hcub_d x).hasDerivWithinAt).sub (hΦ_deriv x hx))
      (fun x hx ↦ by linarith [(abs_le.mp (hΦ'_bound x (interior_subset hx))).2])
  have hL_mono : MonotoneOn L (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hcub_cont.add hΦ_cont)
      (fun x hx ↦ ((hcub_d x).hasDerivWithinAt).add (hΦ_deriv x hx))
      (fun x hx ↦ by linarith [(abs_le.mp (hΦ'_bound x (interior_subset hx))).1])
  have hU_le := hU_mono (Set.mem_Icc.mpr ⟨le_rfl, hlt.le⟩)
    (Set.mem_Icc.mpr ⟨hlt.le, le_rfl⟩) hlt.le
  have hL_le := hL_mono (Set.mem_Icc.mpr ⟨le_rfl, hlt.le⟩)
    (Set.mem_Icc.mpr ⟨hlt.le, le_rfl⟩) hlt.le
  have hΦa : Φ a = 0 := by simp [Φ]
  have hUa : U a = 0 := by simp [U, hΦa]
  have hLa : L a = 0 := by simp [L, hΦa]
  rw [hUa] at hU_le; rw [hLa] at hL_le
  dsimp only [U, L, Φ] at hU_le hL_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma riemann_left_error_bound {f f' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) :
    |(b - a) * f a - ∫ x in a..b, f x| ≤ M * (b - a) ^ 2 := by
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ f a) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint_f : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hsub : (b - a) * f a - ∫ x in a..b, f x = ∫ x in a..b, (f a - f x) := by
    rw [intervalIntegral.integral_sub hint_const hint_f, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [hsub]
  have hpt : ∀ x ∈ Set.Icc a b, ‖f a - f x‖ ≤ M * (b - a) := fun x hx ↦ by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hf y hy).hasDerivWithinAt)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hbd y hy)
      (convex_Icc a b) hx (Set.mem_Icc.mpr ⟨le_rfl, hab⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm a x,
      abs_of_nonneg (sub_nonneg.mpr hx.1)] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := M * (b - a)) fun x hx ↦ hpt x (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab ▸ hx))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  calc |∫ x in a..b, f a - f x| ≤ M * (b - a) * (b - a) := hnorm
    _ = M * (b - a) ^ 2 := by ring

private lemma sum_trapezoid_eq (f : ℝ → ℝ) (u : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, (u / 2) * (f ((k : ℝ) * u) + f (((k + 1 : ℕ) : ℝ) * u)) =
      ∑ k ∈ Finset.range M, u * f ((k : ℝ) * u) - (u / 2) * f 0 +
        (u / 2) * f ((M : ℝ) * u) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma tendsto_mul_log_sq_div_sqrt :
    Tendsto (fun t : ℝ ↦ (t * (Real.log t) ^ 2) / Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
  have h_top : Tendsto (fun y : ℝ ↦ y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h3 : Tendsto (fun y : ℝ ↦ ((2 : ℝ) * y) ^ 2 * Real.exp (-((2 : ℝ) * y))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop (by norm_num))
    have h4 : Tendsto (fun y : ℝ ↦ (1 / 4 : ℝ) * (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y)))
        atTop (𝓝 0) := by
      refine (h3.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).congr fun y ↦ ?_
      simp only [Function.comp_apply, id_eq]; ring_nf
    simpa only [mul_zero] using (h4.const_mul (4 : ℝ)).congr fun y ↦ by ring
  have h_comp := h_top.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine h_comp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, neg_sq]
  have hsq : Real.sqrt t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
  have ht_exp : t = Real.exp (Real.log t) := (Real.exp_log ht).symm
  have hdiv : t / Real.sqrt t = Real.exp (-(1 / 2 : ℝ) * -Real.log t) := by
    rw [hsq]; nth_rw 1 [ht_exp]; rw [← Real.exp_sub]; congr 1; ring
  rw [← hdiv]; ring

end CalculusHelpers

/-! ### 2. Exact `c = 1, ℓ = 0` integral representations -/

section IntegralSetup

private noncomputable def step0 (t x : ℝ) : ℝ :=
  if 0 < x then ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun 1 i (1 - t) else 0

private lemma step0_of_pos {t x : ℝ} (hx : 0 < x) :
    step0 t x = ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun 1 i (1 - t) := by
  simp [step0, hx]

private lemma step0_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : ℝ) : 0 ≤ step0 t x := by
  by_cases hx : 0 < x
  · rw [step0_of_pos hx]
    exact Finset.prod_nonneg fun i _ ↦
      (GFun_pos zero_le_one (Nat.cast_nonneg i) (sub_pos.mpr ht1) (sub_lt_self 1 ht0)).le
  · simp [step0, hx]

private lemma step0_eq_on_Ioc {t : ℝ} (ht0 : 0 < t) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc ((k : ℝ) * Real.sqrt (2 * t)) (((k + 1 : ℕ) : ℝ) * Real.sqrt (2 * t))) :
    step0 t x = ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) := by
  have hu : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  have hceil : Nat.ceil (x / Real.sqrt (2 * t)) = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    simpa [Nat.succ_sub_one] using And.intro ((lt_div_iff₀ hu).mpr hx.1) ((div_le_iff₀ hu).mpr hx.2)
  rw [step0_of_pos hxpos, hceil]

private lemma interval_partition_Ioi0 {u : ℝ} (hu : 0 < u) :
    (⋃ k : ℕ, Set.Ioc ((k : ℝ) * u) (((k + 1 : ℕ) : ℝ) * u)) = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨k, hx1, _⟩; exact lt_of_le_of_lt (by positivity) hx1
  · intro hx
    have h1 : 1 ≤ Nat.ceil (x / u) := Nat.one_le_ceil_iff.mpr (div_pos hx hu)
    obtain ⟨hk1, hk2⟩ := (Nat.ceil_eq_iff (Nat.one_le_iff_ne_zero.mp h1)).mp rfl
    refine ⟨Nat.ceil (x / u) - 1, (lt_div_iff₀ hu).mp hk1, ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact (div_le_iff₀ hu).mp hk2

private lemma pairwise_disjoint_Ioc_mul0 {u : ℝ} (hu : 0 < u) :
    Pairwise fun m n : ℕ ↦
      Disjoint (Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u))
        (Set.Ioc ((n : ℝ) * u) (((n + 1 : ℕ) : ℝ) * u)) := by
  intro m n hmn
  wlog hlt : m < n with H
  · exact (H hu hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hmn1 : ((m + 1 : ℕ) : ℝ) * u ≤ (n : ℝ) * u := by gcongr; exact_mod_cast hlt
  linarith [hxm.2, hxn.1]

private lemma step0_integrableOn_and_eq_tsum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (step0 t) (Set.Ioi (0 : ℝ)) ∧
      ∫ x in Set.Ioi (0 : ℝ), step0 t x =
        Real.sqrt (2 * t) * ∑' k : ℕ, ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) := by
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hs1 : 1 - t < 1 := sub_lt_self 1 ht0
  have hsumm := summable_hSeriesRHS zero_le_one 0 hs0 hs1
  let B : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * u) (((k + 1 : ℕ) : ℝ) * u)
  let cTerm : ℕ → ℝ := fun k ↦ u * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t)
  have hpiece : ∀ k : ℕ, ∫ x in B k, step0 t x = cTerm k := fun k ↦ by
    have hcongr : ∫ x in B k, step0 t x =
        ∫ _x in B k, ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ step0_eq_on_Ioc ht0 k hx
    have hk_le : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ k
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hk_le,
      show (((k + 1 : ℕ) : ℝ) * u - (k : ℝ) * u) = u by push_cast; ring]
  have hsumm_c : Summable cTerm := by
    have hfn : cTerm = fun k ↦ (u / (1 - t)) * ((risingProd (k + 1) 0 : ℝ) *
        ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t))) := by
      ext k; dsimp only [cTerm]; simp only [risingProd_zero, Nat.cast_one, one_mul]
      field_simp [hs0.ne']
    rw [hfn]; exact hsumm.mul_left _
  have hint_B : ∀ k : ℕ, IntegrableOn (step0 t) (B k) := fun k ↦
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).congr_fun
      (fun x hx ↦ (step0_eq_on_Ioc ht0 k hx).symm) measurableSet_Ioc
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ x in B k, ‖step0 t x‖ := by
    refine hsumm_c.congr fun k ↦ ?_; rw [← hpiece k]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
      (Real.norm_of_nonneg (step0_nonneg ht0 ht1 x)).symm
  have hint_Ioi : IntegrableOn (step0 t) (Set.Ioi (0 : ℝ)) := by
    rw [← interval_partition_Ioi0 hu]
    exact integrableOn_iUnion_of_summable_integral_norm hint_B hnorm_sum
  refine ⟨hint_Ioi, ?_⟩
  rw [← interval_partition_Ioi0 hu,
    integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_mul0 hu)
      ((interval_partition_Ioi0 hu).symm ▸ hint_Ioi),
    tsum_congr hpiece, ← tsum_mul_left]

private noncomputable def F0 (x : ℝ) : ℝ :=
  2 * (Real.exp x / (Real.exp (2 * x) + 1))

private lemma F0_eq_exp_neg_integral (x : ℝ) :
    F0 x = Real.exp (-∫ y in (0 : ℝ)..x, phiFun (2 * y)) := by
  have h := exp_neg_mul_integral_phiFun 1 x
  rw [F0]
  simpa only [neg_one_mul, Real.rpow_one] using h.symm

private lemma F0_pos (x : ℝ) : 0 < F0 x := by rw [F0]; positivity

private lemma F0_le_one (x : ℝ) : F0 x ≤ 1 := by
  rw [F0]
  have hsq : 2 * Real.exp x ≤ Real.exp (2 * x) + 1 := by
    have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp x - 1)]
  rw [← mul_div_assoc, div_le_one (by positivity)]
  exact hsq

private lemma F0_le_two_mul_exp_neg (x : ℝ) : F0 x ≤ 2 * Real.exp (-x) := by
  rw [F0]
  have h2 : Real.exp x / (Real.exp (2 * x) + 1) ≤ Real.exp x / Real.exp (2 * x) :=
    div_le_div_of_nonneg_left (Real.exp_pos x).le (Real.exp_pos (2 * x)) (by linarith)
  have h3 : Real.exp x / Real.exp (2 * x) = Real.exp (-x) := by
    rw [← Real.exp_sub]; congr 1; ring
  linarith [h2.trans_eq h3]

private lemma integrableOn_F0 : IntegrableOn F0 (Set.Ioi (0 : ℝ)) := by
  have h : IntegrableOn
      (fun x : ℝ ↦ 2 * (x ^ (1 - 1 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ (1 : ℝ)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_jIntegrand_pow zero_lt_one 0).const_mul 2
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Nat.sub_self, pow_zero, one_mul, Real.rpow_one, F0]

private lemma setIntegral_F0_eq : ∫ x in Set.Ioi (0 : ℝ), F0 x = Real.pi / 2 := by
  have hJ := JConst_one_one
  rw [JConst_def, Real.rpow_one] at hJ
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), F0 x =
      (2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ (1 - 1 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ (1 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [F0]
  exact hcongr.trans hJ

private lemma KConst_one_zero_eq :
    KConst 1 0 = (1 / Real.sqrt 2) * ∫ x in Set.Ioi (0 : ℝ), F0 x := by
  rw [KConst_def, Nat.cast_zero, zero_add]
  have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by rw [← Real.sqrt_eq_rpow]
  have hcongr : (2 : ℝ) ^ (1 : ℝ) *
      ∫ x in Set.Ioi (0 : ℝ), x ^ (0 : ℕ) * (Real.exp x / (Real.exp (2 * x) + 1)) ^ (1 : ℝ) =
      ∫ x in Set.Ioi (0 : ℝ), F0 x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [F0]
  rw [hpow, mul_assoc, hcongr]

private lemma hFun_sub_KConst_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    (hX : IsORRW 1 P ℱ X) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hFun P X 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0 ≤
      (1 / Real.sqrt 2) *
        ((∫ x in Set.Ioi (0 : ℝ), step0 t x) - ∫ x in Set.Ioi (0 : ℝ), F0 x) := by
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hs1 : 1 - t < 1 := sub_lt_self 1 ht0
  rw [hX.hFun_eq_hSeriesRHS zero_lt_one 0 hs0 hs1, hSeriesRHS_def]
  have hstep := (step0_integrableOn_and_eq_tsum ht0 ht1).2
  have hpow : t ^ (3 / 2 : ℝ) = t * (Real.sqrt (2 * t) / Real.sqrt 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_lt_two.le,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  have htsum_eq :
      (∑' k : ℕ, (risingProd (k + 1) 0 : ℝ) *
        ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t))) =
      (1 - t) * ∑' k : ℕ, ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by simp [risingProd_zero]
  have hLHS :
      (((0 : ℕ) + 1 : ℝ) / (1 - (1 - t)) *
        ∑' k : ℕ, (risingProd (k + 1) 0 : ℝ) *
          ((1 - t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t))) *
        t ^ (3 / 2 : ℝ) =
      (1 / Real.sqrt 2) * (1 - t) * ∫ x in Set.Ioi (0 : ℝ), step0 t x := by
    rw [Nat.cast_zero, zero_add, htsum_eq, hpow, hstep, show 1 - (1 - t) = t by ring]
    field_simp [ht0.ne']
  have hint_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), step0 t x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ step0_nonneg ht0 ht1 x
  have hdrop : (1 / Real.sqrt 2) * (1 - t) * ∫ x in Set.Ioi (0 : ℝ), step0 t x ≤
      (1 / Real.sqrt 2) * ∫ x in Set.Ioi (0 : ℝ), step0 t x := by
    have hle : (1 - t) * ∫ x in Set.Ioi (0 : ℝ), step0 t x ≤
        1 * ∫ x in Set.Ioi (0 : ℝ), step0 t x :=
      mul_le_mul_of_nonneg_right (by linarith) hint_nn
    rw [one_mul] at hle
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hLHS, KConst_one_zero_eq]
  linarith

end IntegralSetup

/-! ### 3. Tail decay bound for `c = 1` -/

section TailBound

private lemma one_div_one_add_le_exp_neg_half_0 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 / (1 + y) ≤ Real.exp (-y / 2) := by
  have hexp_le : Real.exp (y / 2) ≤ 1 + y := by
    have h1y : 0 < 1 - y / 2 := by linarith
    have hexp_neg : 1 - y / 2 ≤ Real.exp (-y / 2) := by linarith [Real.add_one_le_exp (-y / 2)]
    have hinv : Real.exp (y / 2) = (Real.exp (-y / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hmul : Real.exp (y / 2) ≤ (1 - y / 2)⁻¹ := hinv ▸ inv_anti₀ h1y hexp_neg
    refine hmul.trans ?_; rw [inv_le_iff_one_le_mul₀ h1y]; nlinarith [sq_nonneg y]
  rw [show -y / 2 = -(y / 2) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) hexp_le

private lemma param_bounds_of_le_64 {t : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64) :
    t < 1 ∧ 0 < 1 - t ∧ 1 - t < 1 ∧ 0 < Real.sqrt (2 * t) ∧
      Real.sqrt (2 * t) ^ 2 = 2 * t ∧ Real.sqrt (2 * t) ≤ 1 / 4 := by
  have ht1 : t < 1 := lt_of_le_of_lt ht16 (by norm_num)
  refine ⟨ht1, sub_pos.mpr ht1, sub_lt_self 1 ht0, Real.sqrt_pos.mpr (by positivity),
    Real.sq_sqrt (by positivity), ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma gFun1_prod_tail_bound {t x : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64) (_hx : 0 < x) :
    ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / Real.sqrt (2 * t))), GFun 1 i (1 - t) ≤
      Real.exp (1 / 32) * Real.exp (-(1 / 64) * x) := by
  obtain ⟨ht1, hs0, hs1, hu, husq, hu_le⟩ := param_bounds_of_le_64 ht0 ht16
  set u := Real.sqrt (2 * t)
  have hsq_ge : u / 2 ≤ Real.sqrt (t * (2 - t)) := by
    have h2t : (u / 2) ^ 2 ≤ t * (2 - t) := by nlinarith [husq]
    calc u / 2 = Real.sqrt ((u / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (t * (2 - t)) := Real.sqrt_le_sqrt h2t
  have hf_ge : u / 2 ≤ fFun t := le_trans hsq_ge (sqrt_le_fFun ht0 ht1)
  let a : ℕ → ℝ := fun i ↦ min ((1 / 8 : ℝ) * ((i : ℝ) * u) * u) ((1 / 8 : ℝ) * u)
  have ha_nn : ∀ i : ℕ, 0 ≤ a i := fun i ↦ le_min (by positivity) (by positivity)
  have ha_le1 : ∀ i : ℕ, a i ≤ 1 := fun i ↦ min_le_of_right_le (by linarith)
  have hGFun_le : ∀ i : ℕ, GFun 1 i (1 - t) ≤ Real.exp (-a i / 2) := fun i ↦ by
    rw [GFun_eq_phiFun 1 i hs0 hs1]
    have hsq_eq : Real.sqrt (1 - (1 - t) ^ 2) = Real.sqrt (t * (2 - t)) := by congr 1; ring
    have hphi_ge : min ((i : ℝ) * u / 4) (1 / 4 : ℝ) ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) := by
      have harg : (i : ℝ) * u ≤ 2 * (i : ℝ) * fFun t := by
        have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith
      refine le_trans (min_le_phiFun (by positivity)) (phiFun_mono ?_)
      change (i : ℝ) * u ≤ 2 * (i : ℝ) * dFun (1 - t); rwa [← fFun_def]
    have harg_ge :
        a i ≤ 1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2) := by
      have hmin : min ((1 / 8 : ℝ) * ((i : ℝ) * u) * u) ((1 / 8 : ℝ) * u) ≤
          1 * min ((i : ℝ) * u / 4) (1 / 4 : ℝ) * (u / 2) := by
        rcases le_or_gt ((i : ℝ) * u / 4) (1 / 4) with h | h
        · rw [min_eq_left h]; exact min_le_of_left_le (by linarith)
        · rw [min_eq_right h.le]; exact min_le_of_right_le (by linarith)
      refine hmin.trans ?_
      have hphi_nn : 0 ≤ min ((i : ℝ) * u / 4) (1 / 4 : ℝ) := by positivity
      have h1 : 1 * min ((i : ℝ) * u / 4) (1 / 4 : ℝ) * (u / 2) ≤
          1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * (u / 2) := by gcongr
      have h2 : 1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * (u / 2) ≤
          1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2) := by
        have hphi0 : 0 ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) := le_trans hphi_nn hphi_ge
        rw [hsq_eq]; gcongr
      exact h1.trans h2
    have hdiv_le : (1 - t) /
          (1 + 1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * Real.sqrt (1 - (1 - t) ^ 2)) ≤
        1 / (1 + a i) :=
      div_le_div₀ (by positivity) (by linarith) (by linarith [ha_nn i]) (by linarith)
    exact hdiv_le.trans (one_div_one_add_le_exp_neg_half_0 (ha_nn i) (ha_le1 i))
  have hprod_le : ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), GFun 1 i (1 - t) ≤
      Real.exp (-(∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), a i) / 2) := by
    calc ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), GFun 1 i (1 - t)
        ≤ ∏ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), Real.exp (-a i / 2) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (GFun_pos zero_le_one (Nat.cast_nonneg i) hs0 hs1).le)
            fun i _ ↦ hGFun_le i
      _ = Real.exp (∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), (-a i / 2)) := by rw [Real.exp_sum]
      _ = Real.exp (-(∑ i ∈ Finset.Ico 1 (Nat.ceil (x / u)), a i) / 2) := by
          congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [← Real.exp_add]
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  set N := Nat.ceil (x / u)
  have hxN : x ≤ (N : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil (x / u))
  by_cases hx2 : x ≤ 2
  · have ha_sum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 N, a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
    linarith
  · have hxgt2 : 2 < x := lt_of_not_ge hx2
    have hge_one : ∀ i : ℕ, 1 ≤ (i : ℝ) * u → (1 / 8 : ℝ) * u ≤ a i := fun i hi ↦ by
      dsimp only [a]; refine le_min ?_ le_rfl
      calc (1 / 8 : ℝ) * u = (1 / 8 : ℝ) * 1 * u := by ring
        _ ≤ (1 / 8 : ℝ) * ((i : ℝ) * u) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hu.le
    let m : ℕ := Nat.ceil (1 / u)
    have hm_ge : 1 ≤ (m : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil (1 / u))
    have hm_lt : (m : ℝ) * u < 1 + u := by
      have hm2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / u)) hu
      rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at hm2
    have hm_le_N : m ≤ N := by
      exact_mod_cast le_of_mul_le_mul_right (by linarith : (m : ℝ) * u ≤ (N : ℝ) * u) hu
    have h1_le_m : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
    have hsub_sum : ∑ i ∈ Finset.Ico m N, a i ≤ ∑ i ∈ Finset.Ico 1 N, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h1_le_m)
        (fun i _ _ ↦ ha_nn i)
    have hlower : ((N : ℝ) - (m : ℝ)) * ((1 / 8 : ℝ) * u) ≤ ∑ i ∈ Finset.Ico m N, a i := by
      calc ((N : ℝ) - (m : ℝ)) * ((1 / 8 : ℝ) * u)
          = ((Finset.Ico m N).card : ℝ) * ((1 / 8 : ℝ) * u) := by
            rw [Nat.card_Ico, Nat.cast_sub hm_le_N]
        _ = ∑ _i ∈ Finset.Ico m N, ((1 / 8 : ℝ) * u) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico m N, a i :=
            Finset.sum_le_sum fun i hi ↦ hge_one i (hm_ge.trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) hu.le))
    have hlen : x / 4 ≤ ((N : ℝ) - (m : ℝ)) * u := by linarith
    have hsum_ge : (1 / 32 : ℝ) * x ≤ ∑ i ∈ Finset.Ico 1 N, a i := by
      calc (1 / 32 : ℝ) * x = (1 / 8 : ℝ) * (x / 4) := by ring
        _ ≤ (1 / 8 : ℝ) * (((N : ℝ) - (m : ℝ)) * u) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = ((N : ℝ) - (m : ℝ)) * ((1 / 8 : ℝ) * u) := by ring
        _ ≤ ∑ i ∈ Finset.Ico m N, a i := hlower
        _ ≤ ∑ i ∈ Finset.Ico 1 N, a i := hsub_sum
    linarith

private lemma setIntegral_exp_neg_div64_Ioi (B : ℝ) :
    ∫ x in Set.Ioi B, Real.exp (-(1 / 64 : ℝ) * x) = 64 * Real.exp (-(1 / 64 : ℝ) * B) := by
  let G : ℝ → ℝ := fun x ↦ -64 * Real.exp (-(1 / 64 : ℝ) * x)
  have hderiv : ∀ x ∈ Set.Ici B, HasDerivAt G (Real.exp (-(1 / 64 : ℝ) * x)) x := fun x _ ↦ by
    have h1 := ((Real.hasDerivAt_exp (-(1 / 64 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (-(1 / 64 : ℝ)))).const_mul (-64 : ℝ)
    exact h1.congr_deriv (by ring)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 64 : ℝ) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [mul_zero] using hexp.const_mul (-64 : ℝ)
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 64 : ℝ) * x)) (Set.Ioi B) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 64 : ℝ) < 0) B).congr_fun
      (fun x _ ↦ rfl) measurableSet_Ioi
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  dsimp only [G]; ring

private lemma step0_tail_integral_le {t B : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64) (hB : 0 ≤ B) :
    ∫ x in Set.Ioi B, step0 t x ≤
      64 * Real.exp (1 / 32) * Real.exp (-(1 / 64 : ℝ) * B) := by
  have ht1 : t < 1 := lt_of_le_of_lt ht16 (by norm_num)
  have hint_step : IntegrableOn (step0 t) (Set.Ioi B) :=
    (step0_integrableOn_and_eq_tsum ht0 ht1).1.mono_set (Set.Ioi_subset_Ioi hB)
  have hint_bd : IntegrableOn
      (fun x : ℝ ↦ Real.exp (1 / 32) * Real.exp (-(1 / 64 : ℝ) * x)) (Set.Ioi B) :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 64 : ℝ) < 0) B).congr_fun
      (fun x _ ↦ rfl) measurableSet_Ioi).const_mul _
  have hmono := setIntegral_mono_on hint_step hint_bd measurableSet_Ioi fun x hx ↦ by
    have hxpos : 0 < x := lt_of_le_of_lt hB (Set.mem_Ioi.mp hx)
    rw [step0_of_pos hxpos]
    exact gFun1_prod_tail_bound ht0 ht16 hxpos
  rw [integral_const_mul, setIntegral_exp_neg_div64_Ioi B] at hmono
  linarith

end TailBound

/-! ### 4. Quantitative product bound and `phiFun` / `F0` estimates -/

section BulkEstimates

private lemma abs_phiFun_le_one (w : ℝ) : |phiFun w| ≤ 1 := by
  rw [phiFun_def, abs_div, abs_of_pos (by positivity : 0 < Real.exp w + 1),
    div_le_one (by positivity)]
  exact abs_le.mpr ⟨by linarith [Real.exp_pos w], by linarith⟩

private lemma hasDerivAt_phiFun_two_mul (y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ phiFun (2 * v)) (1 - (phiFun (2 * y)) ^ 2) y := by
  have hnum : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v) - 1) (2 * Real.exp (2 * y)) y := by
    simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * y)).comp y
      ((hasDerivAt_id y).const_mul 2)).sub_const 1
  have hden : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v) + 1) (2 * Real.exp (2 * y)) y := by
    simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * y)).comp y
      ((hasDerivAt_id y).const_mul 2)).add_const 1
  have hne : Real.exp (2 * y) + 1 ≠ 0 := by positivity
  convert hnum.div hden hne using 1
  · ext v; exact phiFun_def (2 * v)
  · rw [phiFun_def]; field_simp [hne]; ring

private lemma hasDerivAt_one_sub_phiFun_sq (y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ 1 - (phiFun (2 * v)) ^ 2)
      (-2 * phiFun (2 * y) * (1 - (phiFun (2 * y)) ^ 2)) y :=
  (((hasDerivAt_phiFun_two_mul y).pow 2).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_F0 (x : ℝ) :
    HasDerivAt F0 (-F0 x * phiFun (2 * x)) x := by
  have hnum : HasDerivAt (fun v : ℝ ↦ 2 * Real.exp v) (2 * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul 2
  have hden : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v) + 1) (2 * Real.exp (2 * x)) x := by
    simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).add_const 1
  have hne : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  convert hnum.div hden hne using 1
  · ext v; simp [F0]; ring
  · rw [F0, phiFun_def]; field_simp [hne]; ring

private lemma hasDerivAt_neg_F0_mul_phiFun (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ -F0 v * phiFun (2 * v))
      ((2 * (phiFun (2 * x)) ^ 2 - 1) * F0 x) x :=
  ((hasDerivAt_F0 x).neg.mul (hasDerivAt_phiFun_two_mul x)).congr_deriv
    (by simp only [Pi.neg_apply]; ring)

private lemma hasDerivAt_F0_mul_phiFun (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ F0 v * phiFun (2 * v))
      ((1 - 2 * (phiFun (2 * x)) ^ 2) * F0 x) x :=
  ((hasDerivAt_F0 x).mul (hasDerivAt_phiFun_two_mul x)).congr_deriv (by ring)

private lemma continuous_phiFun_two_mul : Continuous fun y : ℝ ↦ phiFun (2 * y) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_phiFun_two_mul y).continuousAt

private lemma continuous_F0 : Continuous F0 :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_F0 x).continuousAt

private lemma continuous_F0_mul_phiFun : Continuous fun x : ℝ ↦ F0 x * phiFun (2 * x) :=
  continuous_F0.mul continuous_phiFun_two_mul

private lemma phiFun_two_mul_sum_lower_bound {u : ℝ} (_hu : 0 < u) (k : ℕ) :
    (∫ y in (0 : ℝ)..((k : ℝ) * u), phiFun (2 * y)) + (u / 2) * phiFun (2 * (k : ℝ) * u) -
        (1 / 3 : ℝ) * ((k : ℝ) * u) * u ^ 2 ≤
      ∑ i ∈ Finset.Ico 1 (k + 1), u * phiFun (2 * (i : ℝ) * u) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [phiFun_def]
  have hpiece : ∀ j ∈ Finset.range k,
      |(∫ y in ((j : ℝ) * u)..(((j + 1 : ℕ) : ℝ) * u), phiFun (2 * y)) -
        (u / 2) * (phiFun (2 * ((j : ℝ) * u)) + phiFun (2 * (((j + 1 : ℕ) : ℝ) * u)))| ≤
      (1 / 3 : ℝ) * u ^ 3 := fun j _ ↦ by
    have hj_le : (j : ℝ) * u ≤ ((j + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ j
    have htrap := trapezoid_error_bound (f := fun y ↦ phiFun (2 * y))
      (f' := fun y ↦ 1 - (phiFun (2 * y)) ^ 2)
      (f'' := fun y ↦ -2 * phiFun (2 * y) * (1 - (phiFun (2 * y)) ^ 2))
      hj_le (by norm_num : (0 : ℝ) ≤ 2)
      (fun y _ ↦ hasDerivAt_phiFun_two_mul y)
      (fun y _ ↦ hasDerivAt_one_sub_phiFun_sq y)
      continuous_phiFun_two_mul.continuousOn
      (fun y _ ↦ by
        have hp := abs_phiFun_le_one (2 * y)
        have hsq1 : (phiFun (2 * y)) ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hp]
        have hsq : 0 ≤ 1 - (phiFun (2 * y)) ^ 2 := sub_nonneg.mpr hsq1
        have hsq_le : 1 - (phiFun (2 * y)) ^ 2 ≤ 1 := by linarith [sq_nonneg (phiFun (2 * y))]
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hsq]
        nlinarith only [hp, hsq, hsq_le])
    rw [show ((j + 1 : ℕ) : ℝ) * u - (j : ℝ) * u = u by push_cast; ring] at htrap
    linarith only [htrap]
  have hsum_int : ∑ j ∈ Finset.range k,
      ∫ y in ((j : ℝ) * u)..(((j + 1 : ℕ) : ℝ) * u), phiFun (2 * y) =
      ∫ y in (0 : ℝ)..((k : ℝ) * u), phiFun (2 * y) := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ) * u) (μ := volume) (f := fun y ↦ phiFun (2 * y)) (n := k)
      (fun j _ ↦ continuous_phiFun_two_mul.intervalIntegrable _ _)
  have hsum_trap : ∑ j ∈ Finset.range k,
      (u / 2) * (phiFun (2 * ((j : ℝ) * u)) + phiFun (2 * (((j + 1 : ℕ) : ℝ) * u))) =
      ∑ i ∈ Finset.Ico 1 (k + 1), u * phiFun (2 * (i : ℝ) * u) -
        (u / 2) * phiFun (2 * (k : ℝ) * u) := by
    have htr := sum_trapezoid_eq (fun y ↦ phiFun (2 * y)) u k
    have h0 : phiFun (2 * 0) = 0 := by norm_num [phiFun_def]
    have h00 : phiFun 0 = 0 := by norm_num [phiFun_def]
    have hsplit1 : ∑ j ∈ Finset.range k, u * phiFun (2 * ((j : ℝ) * u)) =
        ∑ j ∈ Finset.Ico 1 k, u * phiFun (2 * ((j : ℝ) * u)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, Nat.cast_zero, zero_mul,
        mul_zero, h00, mul_zero, zero_add]
    have hsplit2 := Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hk)
      (fun i ↦ u * phiFun (2 * (i : ℝ) * u))
    have hcongr : ∑ j ∈ Finset.Ico 1 k, u * phiFun (2 * ((j : ℝ) * u)) =
        ∑ i ∈ Finset.Ico 1 k, u * phiFun (2 * (i : ℝ) * u) :=
      Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [htr, h0, mul_zero, sub_zero, hsplit1, hsplit2, hcongr]
    ring_nf
  have hdiff :
      |(∫ y in (0 : ℝ)..((k : ℝ) * u), phiFun (2 * y)) -
        (∑ i ∈ Finset.Ico 1 (k + 1), u * phiFun (2 * (i : ℝ) * u) -
          (u / 2) * phiFun (2 * (k : ℝ) * u))| ≤
      (1 / 3 : ℝ) * ((k : ℝ) * u) * u ^ 2 := by
    rw [← hsum_int, ← hsum_trap, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range k,
          |(∫ y in ((j : ℝ) * u)..(((j + 1 : ℕ) : ℝ) * u), phiFun (2 * y)) -
            (u / 2) * (phiFun (2 * ((j : ℝ) * u)) + phiFun (2 * (((j + 1 : ℕ) : ℝ) * u)))|
        ≤ ∑ _j ∈ Finset.range k, (1 / 3 : ℝ) * u ^ 3 := Finset.sum_le_sum hpiece
      _ = (k : ℝ) * ((1 / 3 : ℝ) * u ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 3 : ℝ) * ((k : ℝ) * u) * u ^ 2 := by ring
  linarith only [(abs_le.mp hdiff).2]

private lemma one_sub_phiFun_sq_sum_lower_bound {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (u / 2) * phiFun (2 * (k : ℝ) * u) - u ^ 2 / 2 ≤
      (u ^ 2 / 2) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, mul_zero, Finset.Ico_self, Finset.sum_empty]
    norm_num [phiFun_def]
    linarith [sq_nonneg u]
  let g' : ℝ → ℝ := fun y ↦ 1 - (phiFun (2 * y)) ^ 2
  have hg'_cont : Continuous g' := continuous_const.sub (continuous_phiFun_two_mul.pow 2)
  have hg'_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g' b ≤ g' a := fun {a b} ha hab ↦ by
    have hphi_a : 0 ≤ phiFun (2 * a) := phiFun_nonneg (by linarith)
    have hphi_le : phiFun (2 * a) ≤ phiFun (2 * b) := phiFun_mono (by linarith)
    dsimp only [g']; nlinarith only [hphi_a, hphi_le]
  have hpiece : ∀ i ∈ Finset.Ico 1 (k + 1),
      ∫ y in ((i : ℝ) * u)..(((i + 1 : ℕ) : ℝ) * u), g' y ≤ u * g' ((i : ℝ) * u) :=
    fun i _ ↦ by
    have hi_nn : 0 ≤ (i : ℝ) * u := by positivity
    have hab : (i : ℝ) * u ≤ ((i + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ i
    have hint := hg'_cont.intervalIntegrable (μ := volume) ((i : ℝ) * u) (((i + 1 : ℕ) : ℝ) * u)
    have hconst := (continuous_const (y := g' ((i : ℝ) * u))).intervalIntegrable
      (μ := volume) ((i : ℝ) * u) (((i + 1 : ℕ) : ℝ) * u)
    have hle := intervalIntegral.integral_mono_on hab hint hconst fun y hy ↦ hg'_anti hi_nn hy.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((i + 1 : ℕ) : ℝ) * u - (i : ℝ) * u = u by push_cast; ring] at hle
    exact hle
  have hsum_ge : phiFun (2 * ((k + 1 : ℕ) : ℝ) * u) - phiFun (2 * u) ≤
      ∑ i ∈ Finset.Ico 1 (k + 1), u * g' ((i : ℝ) * u) := by
    have htrans := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun i : ℕ ↦ (i : ℝ) * u) (μ := volume) (f := g') (by omega : 1 ≤ k + 1)
      (fun i _ ↦ hg'_cont.intervalIntegrable _ _)
    have hftc : ∫ y in u..((k + 1 : ℕ) : ℝ) * u, g' y =
        phiFun (2 * ((k + 1 : ℕ) : ℝ) * u) - phiFun (2 * u) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_phiFun_two_mul y)
        (hg'_cont.intervalIntegrable u (((k + 1 : ℕ) : ℝ) * u))
      simpa only [Nat.cast_one, one_mul, show ∀ x, 2 * (x * u) = 2 * x * u by intro x; ring] using h
    have hsplit : ∫ y in ((1 : ℕ) : ℝ) * u..((k + 1 : ℕ) : ℝ) * u, g' y ≤
        ∑ i ∈ Finset.Ico 1 (k + 1), u * g' ((i : ℝ) * u) := by
      simpa only [htrans] using Finset.sum_le_sum hpiece
    rw [Nat.cast_one, one_mul, hftc] at hsplit
    exact hsplit
  have hmono_k : phiFun (2 * (k : ℝ) * u) ≤ phiFun (2 * ((k + 1 : ℕ) : ℝ) * u) :=
    phiFun_mono (by push_cast; nlinarith)
  have hphi_u : phiFun (2 * u) ≤ u := by
    have h1 := abs_phiFun_sub_le (2 * u) 0
    have h0 : phiFun 0 = 0 := by simp [phiFun_def]
    rw [h0, sub_zero, sub_zero, abs_of_nonneg (phiFun_nonneg (by linarith)),
      abs_of_pos (by linarith : 0 < 2 * u)] at h1
    linarith
  have hsum_final : phiFun (2 * (k : ℝ) * u) - u ≤
      ∑ i ∈ Finset.Ico 1 (k + 1), u * (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) := by
    have hrew : ∑ i ∈ Finset.Ico 1 (k + 1), u * g' ((i : ℝ) * u) =
        ∑ i ∈ Finset.Ico 1 (k + 1), u * (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [g']; ring_nf
    linarith only [hsum_ge, hmono_k, hphi_u, hrew]
  have hmul := mul_le_mul_of_nonneg_left hsum_final (by positivity : 0 ≤ u / 2)
  have hrhs : (u / 2) * ∑ i ∈ Finset.Ico 1 (k + 1), u * (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) =
      (u ^ 2 / 2) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith only [hmul, hrhs]

private lemma gFun1_log_upper_bound {t : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64) (i : ℕ) :
    Real.log (GFun 1 i (1 - t)) ≤
      -Real.sqrt (2 * t) * phiFun (2 * (i : ℝ) * Real.sqrt (2 * t)) -
        ((Real.sqrt (2 * t)) ^ 2 / 2) * (1 - (phiFun (2 * (i : ℝ) * Real.sqrt (2 * t))) ^ 2) +
        (8 * (i : ℝ) * t ^ 2 + 2 * t * Real.sqrt (2 * t)) := by
  obtain ⟨_ht1, hs0, hs1, hu, husq, hu_le⟩ := param_bounds_of_le_64 ht0 ht16
  set u := Real.sqrt (2 * t)
  set v := Real.sqrt (t * (2 - t))
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv_le_u : v ≤ u := Real.sqrt_le_sqrt (by nlinarith)
  have hsq_eq : Real.sqrt (1 - (1 - t) ^ 2) = v := by dsimp only [v]; congr 1; ring
  have hphi_nn : 0 ≤ phiFun (2 * (i : ℝ) * dFun (1 - t)) :=
    phiFun_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg i)) (dFun_pos hs0 hs1).le)
  set y := phiFun (2 * (i : ℝ) * dFun (1 - t)) * v
  have hy0 : 0 ≤ y := mul_nonneg hphi_nn hv0
  have hden_ne : 1 + 1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * v ≠ 0 := by nlinarith [hphi_nn, hv0]
  rw [GFun_eq_phiFun 1 i hs0 hs1, hsq_eq, Real.log_div hs0.ne' hden_ne]
  have hy_le_u : y ≤ u :=
    (mul_le_mul_of_nonneg_right (phiFun_lt_one _).le hv0).trans
      ((one_mul v).symm ▸ hv_le_u)
  have hlog1 : Real.log (1 - t) ≤ -u ^ 2 / 2 := by
    rw [husq]; linarith [Real.log_le_sub_one_of_pos hs0]
  have hlog_step : Real.log (1 - t) - Real.log (1 + y) ≤ -y - (u ^ 2 - y ^ 2) / 2 := by
    linarith [hlog1, log_one_add_ge_sub hy0]
  have hf_diff : |fFun t - u| ≤ 3 * t * Real.sqrt t := by
    have h1 := abs_fFun_sub_sqrt_le ht0 (by linarith : t ≤ 1 / 2)
    have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    change |fFun t - u| ≤ 3 * t ^ (3 / 2 : ℝ) at h1
    rwa [hrpow, ← mul_assoc] at h1
  have hu_sub_v : u - v ≤ t * Real.sqrt t := by
    have hsum : 0 < u + v := by positivity
    have hvsq : v ^ 2 = t * (2 - t) := Real.sq_sqrt (by nlinarith)
    have hdiff : u - v = t ^ 2 / (u + v) := by field_simp [hsum.ne']; nlinarith
    have hst : Real.sqrt t ≤ u + v := by
      linarith [Real.sqrt_le_sqrt (by linarith : t ≤ 2 * t), hv0]
    have hdiv : t ^ 2 / Real.sqrt t = t * Real.sqrt t := by
      have htsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      field_simp [(Real.sqrt_pos.mpr ht0).ne']; nlinarith
    rw [hdiff]
    exact (div_le_div_of_nonneg_left (sq_nonneg t) (Real.sqrt_pos.mpr ht0) hst).trans_eq hdiv
  set p := phiFun (2 * (i : ℝ) * u)
  have hp0 : 0 ≤ p := phiFun_nonneg (by positivity)
  have hp1 : p ≤ 1 := (phiFun_lt_one _).le
  have hphi_diff : |phiFun (2 * (i : ℝ) * dFun (1 - t)) - p| ≤ 3 * (i : ℝ) * t * Real.sqrt t := by
    have h1 := abs_phiFun_sub_le (2 * (i : ℝ) * dFun (1 - t)) (2 * (i : ℝ) * u)
    have h2 : |2 * (i : ℝ) * dFun (1 - t) - 2 * (i : ℝ) * u| = 2 * (i : ℝ) * |fFun t - u| := by
      rw [show 2 * (i : ℝ) * dFun (1 - t) - 2 * (i : ℝ) * u = 2 * (i : ℝ) * (fFun t - u) by
        rw [fFun_def]; ring, abs_mul, abs_of_nonneg (by positivity)]
    rw [h2] at h1
    calc |phiFun (2 * (i : ℝ) * dFun (1 - t)) - p| ≤ (i : ℝ) * |fFun t - u| := by linarith
      _ ≤ (i : ℝ) * (3 * t * Real.sqrt t) := mul_le_mul_of_nonneg_left hf_diff (Nat.cast_nonneg i)
      _ = 3 * (i : ℝ) * t * Real.sqrt t := by ring
  have hy_diff : |y - p * u| ≤ 6 * (i : ℝ) * t ^ 2 + t * u := by
    have ht_sqrt2 : t * Real.sqrt t * u ≤ 2 * t ^ 2 := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hmul : Real.sqrt t * u = Real.sqrt 2 * t := by
        dsimp only [u]; rw [← Real.sqrt_mul ht0.le, show t * (2 * t) = 2 * t ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq ht0.le]
      calc t * Real.sqrt t * u = Real.sqrt 2 * t ^ 2 := by rw [mul_assoc, hmul]; ring
        _ ≤ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsqrt2 (sq_nonneg t)
    have hsqrt_le_u : Real.sqrt t ≤ u := Real.sqrt_le_sqrt (by linarith)
    rw [show y - p * u = (phiFun (2 * (i : ℝ) * dFun (1 - t)) - p) * v + p * (v - u) by
      dsimp only [y]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg hp0, abs_sub_comm v u,
      abs_of_nonneg (sub_nonneg.mpr hv_le_u)]
    have hterm1 : |phiFun (2 * (i : ℝ) * dFun (1 - t)) - p| * v ≤ 6 * (i : ℝ) * t ^ 2 :=
      (mul_le_mul hphi_diff hv_le_u hv0 (by positivity)).trans (by
        calc (3 * (i : ℝ) * t * Real.sqrt t) * u = 3 * (i : ℝ) * (t * Real.sqrt t * u) := by ring
          _ ≤ 3 * (i : ℝ) * (2 * t ^ 2) := mul_le_mul_of_nonneg_left ht_sqrt2 (by positivity)
          _ = 6 * (i : ℝ) * t ^ 2 := by ring)
    have hterm2 : p * (u - v) ≤ t * u :=
      (mul_le_mul hp1 hu_sub_v (sub_nonneg.mpr hv_le_u) (by positivity)).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hsqrt_le_u ht0.le)
    exact add_le_add hterm1 hterm2
  have hsq_diff : |y ^ 2 - (p * u) ^ 2| ≤ (1 / 2 : ℝ) * (6 * (i : ℝ) * t ^ 2 + t * u) := by
    have hsum_le : |y + p * u| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith only [hy_le_u, hu_le, hp1, hu]
    rw [show y ^ 2 - (p * u) ^ 2 = (y + p * u) * (y - p * u) by ring, abs_mul]
    exact mul_le_mul hsum_le hy_diff (abs_nonneg _) (by positivity)
  have h1 : -y ≤ -u * p + (6 * (i : ℝ) * t ^ 2 + t * u) := by linarith [(abs_le.mp hy_diff).1]
  have h2 : -(u ^ 2 - y ^ 2) / 2 ≤ -(u ^ 2 / 2) * (1 - p ^ 2) +
      (1 / 4 : ℝ) * (6 * (i : ℝ) * t ^ 2 + t * u) := by linarith [(abs_le.mp hsq_diff).2]
  have h3 : (5 / 4 : ℝ) * (6 * (i : ℝ) * t ^ 2 + t * u) ≤ 8 * (i : ℝ) * t ^ 2 + 2 * t * u := by
    have hit : 0 ≤ (i : ℝ) * t ^ 2 := by positivity
    have htu : 0 ≤ t * u := by positivity
    linarith only [hit, htu]
  rw [show 1 * phiFun (2 * (i : ℝ) * dFun (1 - t)) * v = y by dsimp only [y]; ring]
  linarith only [hlog_step, h1, h2, h3]

private lemma gFun1_prod_bulk_bound {t : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64) (k : ℕ) :
    ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) ≤
      F0 ((k : ℝ) * Real.sqrt (2 * t)) *
        Real.exp (-Real.sqrt (2 * t) * phiFun (2 * (k : ℝ) * Real.sqrt (2 * t)) +
          (1 + 3 * ((k : ℝ) * Real.sqrt (2 * t)) +
            4 * ((k : ℝ) * Real.sqrt (2 * t)) ^ 2) * t) := by
  obtain ⟨_ht1, hs0, hs1, hu, husq, _hu_le⟩ := param_bounds_of_le_64 ht0 ht16
  set u := Real.sqrt (2 * t)
  have hprod_exp : ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) =
      Real.exp (∑ i ∈ Finset.Ico 1 (k + 1), Real.log (GFun 1 i (1 - t))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      (Real.exp_log (GFun_pos zero_le_one (Nat.cast_nonneg i) hs0 hs1)).symm
  rw [hprod_exp, F0_eq_exp_neg_integral, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum_log : ∑ i ∈ Finset.Ico 1 (k + 1), Real.log (GFun 1 i (1 - t)) ≤
      -(∑ i ∈ Finset.Ico 1 (k + 1), u * phiFun (2 * (i : ℝ) * u)) -
        (u ^ 2 / 2) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) +
        ∑ i ∈ Finset.Ico 1 (k + 1), (8 * (i : ℝ) * t ^ 2 + 2 * t * u) := by
    have hle := Finset.sum_le_sum (s := Finset.Ico 1 (k + 1))
      fun i _ ↦ gFun1_log_upper_bound ht0 ht16 i
    have hsplit : ∑ i ∈ Finset.Ico 1 (k + 1),
          (-u * phiFun (2 * (i : ℝ) * u) -
            (u ^ 2 / 2) * (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) +
            (8 * (i : ℝ) * t ^ 2 + 2 * t * u)) =
        -(∑ i ∈ Finset.Ico 1 (k + 1), u * phiFun (2 * (i : ℝ) * u)) -
          (u ^ 2 / 2) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 - (phiFun (2 * (i : ℝ) * u)) ^ 2) +
          ∑ i ∈ Finset.Ico 1 (k + 1), (8 * (i : ℝ) * t ^ 2 + 2 * t * u) := by
      simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    exact hle.trans_eq hsplit
  have hsum_err : ∑ i ∈ Finset.Ico 1 (k + 1), (8 * (i : ℝ) * t ^ 2 + 2 * t * u) ≤
      (2 * ((k : ℝ) * u) + 4 * ((k : ℝ) * u) ^ 2) * t := by
    have hcard : (Finset.Ico 1 (k + 1)).card = k := by simp
    have hi_le : ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℝ)
          ≤ ∑ _i ∈ Finset.Ico 1 (k + 1), (k : ℝ) := Finset.sum_le_sum fun i hi ↦
              by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
        _ = (k : ℝ) ^ 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul, ← sq]
    have hku_sq : 8 * (k : ℝ) ^ 2 * t ^ 2 = 4 * ((k : ℝ) * u) ^ 2 * t := by
      calc 8 * (k : ℝ) ^ 2 * t ^ 2 = 4 * (k : ℝ) ^ 2 * (2 * t) * t := by ring
        _ = 4 * (k : ℝ) ^ 2 * u ^ 2 * t := by rw [husq]
        _ = 4 * ((k : ℝ) * u) ^ 2 * t := by ring
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have h8 : ∑ i ∈ Finset.Ico 1 (k + 1), 8 * (i : ℝ) * t ^ 2 ≤ 8 * (k : ℝ) ^ 2 * t ^ 2 := by
      rw [show (∑ i ∈ Finset.Ico 1 (k + 1), 8 * (i : ℝ) * t ^ 2) =
          (8 * t ^ 2) * ∑ i ∈ Finset.Ico 1 (k + 1), (i : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
      linarith only [mul_le_mul_of_nonneg_left hi_le (by positivity : 0 ≤ 8 * t ^ 2)]
    linarith only [h8, hku_sq]
  have h1 := phiFun_two_mul_sum_lower_bound hu k
  have h2 := one_sub_phiFun_sq_sum_lower_bound hu k
  have hu2_t : (1 / 3 : ℝ) * ((k : ℝ) * u) * u ^ 2 = (2 / 3 : ℝ) * ((k : ℝ) * u) * t := by
    rw [husq]; ring
  have hu2_half : u ^ 2 / 2 = t := by rw [husq]; ring
  have hku_t_nn : 0 ≤ (1 / 3 : ℝ) * ((k : ℝ) * u) * t := by positivity
  linarith only [hsum_log, hsum_err, h1, h2, hu2_t, hu2_half, hku_t_nn]

end BulkEstimates

/-! ### 5. Main disproof of the `o(t)` claim in `\eqref{4.10}` -/

section Disproof

private lemma integral_Ioi_split_bulk_tail {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (0 : ℝ)))
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi (0 : ℝ), f x =
      (∫ x in Set.Ioc (0 : ℝ) a, f x) + ∫ x in Set.Ioi a, f x := by
  have hunion : Set.Ioc (0 : ℝ) a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
  rw [← hunion] at hf ⊢
  exact setIntegral_union hdisj measurableSet_Ioi (hf.mono_set Set.subset_union_left)
    (hf.mono_set Set.subset_union_right)

private lemma setIntegral_step0_Ioc_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (M : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) ((M : ℝ) * Real.sqrt (2 * t)), step0 t x =
      ∑ k ∈ Finset.range M,
        Real.sqrt (2 * t) * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) := by
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hint_all := (step0_integrableOn_and_eq_tsum ht0 ht1).1
  induction M with
  | zero => simp
  | succ m ih =>
    have hm_le : (m : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ m
    have hunion : Set.Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * u) =
        Set.Ioc (0 : ℝ) ((m : ℝ) * u) ∪ Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by positivity) hm_le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((m : ℝ) * u))
        (Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hpiece : ∫ x in Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u), step0 t x =
        u * ∏ i ∈ Finset.Ico 1 (m + 1), GFun 1 i (1 - t) := by
      have hcongr : ∫ x in Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u), step0 t x =
          ∫ _x in Set.Ioc ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u),
            ∏ i ∈ Finset.Ico 1 (m + 1), GFun 1 i (1 - t) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ step0_eq_on_Ioc ht0 m hx
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hm_le,
        show (((m + 1 : ℕ) : ℝ) * u - (m : ℝ) * u) = u by push_cast; ring]
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_all.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by positivity)))),
      ih, hpiece, Finset.sum_range_succ]

private lemma F0_sum_upper_bound {u : ℝ} (hu : 0 < u) (M : ℕ) :
    ∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) ≤
      (∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x) + u / 2 + (1 / 6 : ℝ) * ((M : ℝ) * u) * u ^ 2 := by
  have hpiece : ∀ k ∈ Finset.range M,
      (u / 2) * (F0 ((k : ℝ) * u) + F0 (((k + 1 : ℕ) : ℝ) * u)) -
        (∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x) ≤ (1 / 6 : ℝ) * u ^ 3 :=
    fun k _ ↦ by
    have hk_le : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ k
    have htrap := trapezoid_error_bound (f := F0)
      (f' := fun x ↦ -F0 x * phiFun (2 * x))
      (f'' := fun x ↦ (2 * (phiFun (2 * x)) ^ 2 - 1) * F0 x)
      hk_le zero_le_one (fun x _ ↦ hasDerivAt_F0 x)
      (fun x _ ↦ hasDerivAt_neg_F0_mul_phiFun x) continuous_F0.continuousOn
      (fun x _ ↦ by
        have hsq : (phiFun (2 * x)) ^ 2 ≤ 1 := by
          nlinarith only [abs_le.mp (abs_phiFun_le_one (2 * x))]
        have h1 : |2 * (phiFun (2 * x)) ^ 2 - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [sq_nonneg (phiFun (2 * x))], by linarith⟩
        have hF : |F0 x| ≤ 1 := abs_le.mpr ⟨by linarith [F0_pos x], F0_le_one x⟩
        rw [abs_mul]
        nlinarith only [h1, hF, abs_nonneg (2 * (phiFun (2 * x)) ^ 2 - 1), abs_nonneg (F0 x)])
    rw [show ((k + 1 : ℕ) : ℝ) * u - (k : ℝ) * u = u by push_cast; ring] at htrap
    linarith only [(abs_le.mp htrap).1]
  have hsum_int : ∑ k ∈ Finset.range M,
      ∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x =
      ∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * u) (μ := volume) (f := F0) (n := M)
      (fun k _ ↦ continuous_F0.intervalIntegrable _ _)
  have hdiff : ∑ k ∈ Finset.range M,
        ((u / 2) * (F0 ((k : ℝ) * u) + F0 (((k + 1 : ℕ) : ℝ) * u)) -
          ∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x) ≤
      (1 / 6 : ℝ) * ((M : ℝ) * u) * u ^ 2 := by
    calc ∑ k ∈ Finset.range M,
          ((u / 2) * (F0 ((k : ℝ) * u) + F0 (((k + 1 : ℕ) : ℝ) * u)) -
            ∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x)
        ≤ ∑ _k ∈ Finset.range M, (1 / 6 : ℝ) * u ^ 3 := Finset.sum_le_sum hpiece
      _ = (M : ℝ) * ((1 / 6 : ℝ) * u ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 6 : ℝ) * ((M : ℝ) * u) * u ^ 2 := by ring
  rw [Finset.sum_sub_distrib, sum_trapezoid_eq F0 u M, hsum_int] at hdiff
  have hF0_0 : F0 0 = 1 := by norm_num [F0, Real.exp_zero]
  have hF0_M : 0 ≤ (u / 2) * F0 ((M : ℝ) * u) := mul_nonneg (by positivity) (F0_pos _).le
  rw [hF0_0, mul_one] at hdiff
  linarith only [hdiff, hF0_M]

private lemma F0_mul_phiFun_sum_lower_bound {u : ℝ} (_hu : 0 < u) (M : ℕ) :
    1 - F0 ((M : ℝ) * u) - ((M : ℝ) * u) * u ≤
      ∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u) := by
  have hpiece : ∀ k ∈ Finset.range M,
      (∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x * phiFun (2 * x)) -
        u * (F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) ≤ u ^ 2 := fun k _ ↦ by
    have hk_le : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := by gcongr; exact_mod_cast Nat.le_succ k
    have hriem := riemann_left_error_bound (f := fun x ↦ F0 x * phiFun (2 * x))
      (f' := fun x ↦ (1 - 2 * (phiFun (2 * x)) ^ 2) * F0 x)
      hk_le zero_le_one (fun x _ ↦ hasDerivAt_F0_mul_phiFun x)
      continuous_F0_mul_phiFun.continuousOn
      (fun x _ ↦ by
        have hsq : (phiFun (2 * x)) ^ 2 ≤ 1 := by
          nlinarith only [abs_le.mp (abs_phiFun_le_one (2 * x))]
        have h1 : |1 - 2 * (phiFun (2 * x)) ^ 2| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (phiFun (2 * x))]⟩
        have hF : |F0 x| ≤ 1 := abs_le.mpr ⟨by linarith [F0_pos x], F0_le_one x⟩
        rw [abs_mul]
        nlinarith only [h1, hF, abs_nonneg (1 - 2 * (phiFun (2 * x)) ^ 2), abs_nonneg (F0 x)])
    rw [show ((k + 1 : ℕ) : ℝ) * u - (k : ℝ) * u = u by push_cast; ring] at hriem
    simp only [mul_assoc] at hriem ⊢
    linarith only [(abs_le.mp hriem).1]
  have hsum_int : ∑ k ∈ Finset.range M,
      ∫ x in ((k : ℝ) * u)..(((k + 1 : ℕ) : ℝ) * u), F0 x * phiFun (2 * x) =
      ∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x * phiFun (2 * x) := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * u) (μ := volume) (f := fun x ↦ F0 x * phiFun (2 * x))
      (n := M) (fun k _ ↦ continuous_F0_mul_phiFun.intervalIntegrable _ _)
  have hftc : ∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x * phiFun (2 * x) = 1 - F0 ((M : ℝ) * u) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun v ↦ -F0 v) (F0 x * phiFun (2 * x)) x := fun x ↦ by
      convert (hasDerivAt_F0 x).neg using 1; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (continuous_F0_mul_phiFun.intervalIntegrable 0 ((M : ℝ) * u))
    have hF0_0 : F0 0 = 1 := by norm_num [F0, Real.exp_zero]
    rw [hF0_0] at h
    linarith only [h]
  have hsum := Finset.sum_le_sum hpiece
  rw [Finset.sum_sub_distrib, hsum_int, hftc, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, show ∑ k ∈ Finset.range M, u * (F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) =
      ∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u) from
      Finset.sum_congr rfl fun k _ ↦ by ring] at hsum
  linarith only [hsum]

private lemma step0_sub_F0_pointwise_bound {t : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 64)
    (hB1 : 1 ≤ -128 * Real.log t)
    (hE_half : (1 + 3 * ((Nat.ceil ((-128 * Real.log t) / Real.sqrt (2 * t)) : ℝ) *
        Real.sqrt (2 * t)) +
        4 * ((Nat.ceil ((-128 * Real.log t) / Real.sqrt (2 * t)) : ℝ) *
          Real.sqrt (2 * t)) ^ 2) * t ≤ 1 / 2) :
    (∫ x in Set.Ioi (0 : ℝ), step0 t x) - ∫ x in Set.Ioi (0 : ℝ), F0 x ≤
      -Real.sqrt (2 * t) / 2 +
        12 * ((1 + 3 * ((Nat.ceil ((-128 * Real.log t) / Real.sqrt (2 * t)) : ℝ) *
            Real.sqrt (2 * t)) +
            4 * ((Nat.ceil ((-128 * Real.log t) / Real.sqrt (2 * t)) : ℝ) *
              Real.sqrt (2 * t)) ^ 2) * t) +
        (14 + 64 * Real.exp (1 / 32)) * t := by
  have ht1 : t < 1 := lt_of_le_of_lt ht16 (by norm_num)
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have husq : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hu_le : u ≤ 1 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; exact Real.sqrt_le_sqrt (by nlinarith)
  set B := -128 * Real.log t
  have hB_pos : 0 < B := by linarith only [hB1]
  set M := Nat.ceil (B / u)
  have hBMu : B ≤ (M : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil (B / u))
  have hMu_nn : 0 ≤ (M : ℝ) * u := by positivity
  set E := (1 + 3 * ((M : ℝ) * u) + 4 * ((M : ℝ) * u) ^ 2) * t
  have hE_nn : 0 ≤ E := by positivity
  have hMu_u_t : u / 2 + (1 / 3 : ℝ) * ((M : ℝ) * u) * t ≤ 1 := by
    have h1 : (1 / 3 : ℝ) * ((M : ℝ) * u) * t ≤ E := by
      dsimp only [E]
      have hpos : 0 ≤ (1 + (8 / 3 : ℝ) * ((M : ℝ) * u) + 4 * ((M : ℝ) * u) ^ 2) * t := by positivity
      linarith only [hpos]
    linarith only [hu_le, hE_half, h1]
  have hF0_Ioc_le : ∫ x in Set.Ioc (0 : ℝ) ((M : ℝ) * u), F0 x ≤ 2 := by
    have hsplit_F0 := integral_Ioi_split_bulk_tail integrableOn_F0 hMu_nn
    have htail_F0 : 0 ≤ ∫ x in Set.Ioi ((M : ℝ) * u), F0 x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (F0_pos x).le
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    linarith only [hsplit_F0, htail_F0, setIntegral_F0_eq, hpi]
  have hF0_sum_bd : ∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) ≤
      (∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x) + u / 2 + (1 / 3 : ℝ) * ((M : ℝ) * u) * t := by
    have h := F0_sum_upper_bound hu M
    have heq : (1 / 6 : ℝ) * ((M : ℝ) * u) * u ^ 2 = (1 / 3 : ℝ) * ((M : ℝ) * u) * t := by
      rw [husq]; ring
    linarith only [h, heq]
  have hF0_sum_3 : ∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) ≤ 3 := by
    have hIoc_eq : ∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x =
        ∫ x in Set.Ioc (0 : ℝ) ((M : ℝ) * u), F0 x :=
      intervalIntegral.integral_of_le hMu_nn
    linarith only [hF0_sum_bd, hF0_Ioc_le, hMu_u_t, hIoc_eq]
  have hbulk_each : ∀ k ∈ Finset.range M,
      ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) ≤
        F0 ((k : ℝ) * u) * (1 - u * phiFun (2 * (k : ℝ) * u) + 3 * E + 4 * t) := fun k hk ↦ by
    have hku_le : (k : ℝ) * u ≤ (M : ℝ) * u :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hu.le
    set Ek := (1 + 3 * ((k : ℝ) * u) + 4 * ((k : ℝ) * u) ^ 2) * t
    have hEk_nn : 0 ≤ Ek := by positivity
    have hEk_le : Ek ≤ E := by
      dsimp only [Ek, E]
      refine mul_le_mul_of_nonneg_right ?_ ht0.le
      nlinarith only [hku_le, show 0 ≤ (k : ℝ) * u by positivity]
    have hz_le1 : -u * phiFun (2 * (k : ℝ) * u) + Ek ≤ 1 := by
      have hup : 0 ≤ u * phiFun (2 * (k : ℝ) * u) :=
        mul_nonneg hu.le (phiFun_nonneg (by positivity))
      linarith only [hup, hEk_le, hE_half]
    have hexp_bd := exp_le_one_add_add_sq hz_le1
    have hsq_bd : (-u * phiFun (2 * (k : ℝ) * u) + Ek) ^ 2 ≤ 4 * t + 2 * Ek := by
      have hphi1 : phiFun (2 * (k : ℝ) * u) ≤ 1 := (phiFun_lt_one _).le
      have h1 : (-u * phiFun (2 * (k : ℝ) * u) + Ek) ^ 2 ≤
          2 * (u * phiFun (2 * (k : ℝ) * u)) ^ 2 + 2 * Ek ^ 2 := by
        nlinarith only [sq_nonneg (u * phiFun (2 * (k : ℝ) * u) + Ek)]
      have h2 : (u * phiFun (2 * (k : ℝ) * u)) ^ 2 ≤ 2 * t := by
        have h0 : 0 ≤ u * phiFun (2 * (k : ℝ) * u) :=
          mul_nonneg hu.le (phiFun_nonneg (by positivity))
        have hle : u * phiFun (2 * (k : ℝ) * u) ≤ u := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hphi1 hu.le
        nlinarith only [h0, hle, husq]
      have hEk_sq : Ek ^ 2 ≤ Ek := by nlinarith only [hEk_nn, hEk_le, hE_half]
      linarith only [h1, h2, hEk_sq]
    exact (gFun1_prod_bulk_bound ht0 ht16 k).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hexp_bd, hsq_bd, hEk_le]) (F0_pos _).le)
  have hbulk_sum : ∫ x in Set.Ioc (0 : ℝ) ((M : ℝ) * u), step0 t x ≤
      (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u)) -
        u * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) +
        (3 * E + 4 * t) * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u)) := by
    rw [setIntegral_step0_Ioc_mul ht0 ht1 M]
    have hsum1 : ∑ k ∈ Finset.range M,
          u * ∏ i ∈ Finset.Ico 1 (k + 1), GFun 1 i (1 - t) ≤
        ∑ k ∈ Finset.range M,
          u * (F0 ((k : ℝ) * u) * (1 - u * phiFun (2 * (k : ℝ) * u) + 3 * E + 4 * t)) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hbulk_each k hk) hu.le
    have hrhs_eq : ∑ k ∈ Finset.range M,
          u * (F0 ((k : ℝ) * u) * (1 - u * phiFun (2 * (k : ℝ) * u) + 3 * E + 4 * t)) =
        (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u)) -
          u * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) +
          (3 * E + 4 * t) * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u)) := by
      have hterm : ∀ k ∈ Finset.range M,
          u * (F0 ((k : ℝ) * u) * (1 - u * phiFun (2 * (k : ℝ) * u) + 3 * E + 4 * t)) =
            u * F0 ((k : ℝ) * u) -
              u * (u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) +
              (3 * E + 4 * t) * (u * F0 ((k : ℝ) * u)) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hsum1.trans_eq hrhs_eq
  have hF0_M_bd : F0 ((M : ℝ) * u) ≤ 2 * t := by
    have h1 := F0_le_two_mul_exp_neg ((M : ℝ) * u)
    have h2 : Real.exp (-((M : ℝ) * u)) ≤ Real.exp (-B) :=
      Real.exp_le_exp.mpr (by linarith only [hBMu])
    have h3 : Real.exp (-B) = t ^ (128 : ℕ) := by
      dsimp only [B]
      rw [show -(-128 * Real.log t) = Real.log t * ((128 : ℕ) : ℝ) by ring,
        ← Real.rpow_def_of_pos ht0, Real.rpow_natCast]
    have h4 : t ^ (128 : ℕ) ≤ t := by
      calc t ^ (128 : ℕ) = t * t ^ (127 : ℕ) := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1.le) ht0.le
        _ = t := mul_one t
    linarith only [h1, h2, h3, h4]
  have hphi_sum_bd : -u * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) ≤
      -u + 2 * t + 2 * ((M : ℝ) * u) * t := by
    have hlow := F0_mul_phiFun_sum_lower_bound hu M
    have hmul : -u * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u) * phiFun (2 * (k : ℝ) * u)) ≤
        -u * (1 - F0 ((M : ℝ) * u) - ((M : ℝ) * u) * u) := by
      nlinarith only [hu, hlow]
    have hexp : -u * (1 - F0 ((M : ℝ) * u) - ((M : ℝ) * u) * u) =
        -u + u * F0 ((M : ℝ) * u) + 2 * ((M : ℝ) * u) * t := by
      calc -u * (1 - F0 ((M : ℝ) * u) - ((M : ℝ) * u) * u)
          = -u + u * F0 ((M : ℝ) * u) + ((M : ℝ) * u) * u ^ 2 := by ring
        _ = -u + u * F0 ((M : ℝ) * u) + 2 * ((M : ℝ) * u) * t := by rw [husq]; ring
    have huF : u * F0 ((M : ℝ) * u) ≤ 2 * t := by
      nlinarith only [hu, hu_le, hF0_M_bd, (F0_pos ((M : ℝ) * u)).le]
    linarith only [hmul, hexp, huF]
  have htail_step_bd : ∫ x in Set.Ioi ((M : ℝ) * u), step0 t x ≤ 64 * Real.exp (1 / 32) * t := by
    have hmono : ∫ x in Set.Ioi ((M : ℝ) * u), step0 t x ≤ ∫ x in Set.Ioi B, step0 t x :=
      setIntegral_mono_set
        ((step0_integrableOn_and_eq_tsum ht0 ht1).1.mono_set (Set.Ioi_subset_Ioi hB_pos.le))
        (Eventually.of_forall fun x ↦ step0_nonneg ht0 ht1 x)
        (Set.Ioi_subset_Ioi hBMu).eventuallySubset
    have htailB := step0_tail_integral_le ht0 ht16 hB_pos.le
    have hexpB : Real.exp (-(1 / 64 : ℝ) * B) = t ^ (2 : ℕ) := by
      dsimp only [B]
      rw [show -(1 / 64 : ℝ) * (-128 * Real.log t) = Real.log t * ((2 : ℕ) : ℝ) by ring,
        ← Real.rpow_def_of_pos ht0, Real.rpow_natCast]
    have ht2_le : t ^ (2 : ℕ) ≤ t := by nlinarith only [ht0, ht1]
    have hexp_pos : 0 < 64 * Real.exp (1 / 32) := by positivity
    nlinarith only [hmono, htailB, hexpB, ht2_le, hexp_pos]
  have hsplit_step := integral_Ioi_split_bulk_tail (step0_integrableOn_and_eq_tsum ht0 ht1).1 hMu_nn
  have hsplit_F0 := integral_Ioi_split_bulk_tail integrableOn_F0 hMu_nn
  have htail_F0_nn : 0 ≤ ∫ x in Set.Ioi ((M : ℝ) * u), F0 x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (F0_pos x).le
  have hIoc_eq : ∫ x in (0 : ℝ)..((M : ℝ) * u), F0 x =
      ∫ x in Set.Ioc (0 : ℝ) ((M : ℝ) * u), F0 x :=
    intervalIntegral.integral_of_le hMu_nn
  have hE_dom_Mu : (1 / 3 : ℝ) * ((M : ℝ) * u) * t + 2 * ((M : ℝ) * u) * t ≤ 3 * E := by
    dsimp only [E]
    have hpos : 0 ≤ (3 + (20 / 3 : ℝ) * ((M : ℝ) * u) + 12 * ((M : ℝ) * u) ^ 2) * t := by
      positivity
    linarith only [hpos]
  have h3 : (3 * E + 4 * t) * (∑ k ∈ Finset.range M, u * F0 ((k : ℝ) * u)) ≤
      3 * (3 * E + 4 * t) :=
    (mul_le_mul_of_nonneg_left hF0_sum_3 (by positivity : 0 ≤ 3 * E + 4 * t)).trans_eq
      (mul_comm _ 3)
  linarith only [hsplit_step, hsplit_F0, htail_F0_nn, hbulk_sum, hF0_sum_bd, hIoc_eq,
    hphi_sum_bd, htail_step_bd, h3, hE_dom_Mu]

private lemma step0_sub_F0_integral_eventually_le :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ x in Set.Ioi (0 : ℝ), step0 t x) - ∫ x in Set.Ioi (0 : ℝ), F0 x ≤
        -(1 / 4 : ℝ) * Real.sqrt (2 * t) := by
  have h_neglog : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hB_ge1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ -128 * Real.log t := by
    have h := (h_neglog.const_mul_atTop (by norm_num : (0 : ℝ) < 128)).eventually
      (eventually_ge_atTop (1 : ℝ))
    filter_upwards [h] with t ht
    linarith only [ht]
  have hlog_sq_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (t * (Real.log t) ^ 2) / Real.sqrt t < 1 / (2 * 10 ^ 7) :=
    tendsto_mul_log_sq_div_sqrt.eventually (Iio_mem_nhds (by positivity))
  have hsqrt_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Real.sqrt t < 1 / (2 * 10 ^ 7) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact h0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64),
    hB_ge1, hlog_sq_small, hsqrt_small] with t ht hB1 hlog_sm hsq_sm
  have ht0 : 0 < t := ht.1
  have ht16 : t ≤ 1 / 64 := ht.2.le
  set u := Real.sqrt (2 * t)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_le : u ≤ 1 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; exact Real.sqrt_le_sqrt (by nlinarith)
  set B := -128 * Real.log t
  have hB_pos : 0 < B := by linarith only [hB1]
  set M := Nat.ceil (B / u)
  have hMu_lt : (M : ℝ) * u < B + u := by
    have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hB_pos hu).le) hu
    rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h2
  have hMu_nn : 0 ≤ (M : ℝ) * u := by positivity
  set L := -Real.log t
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hB1]
  have hMu_le_L : (M : ℝ) * u ≤ 128 * L + 1 := by
    dsimp only [B, L] at hMu_lt ⊢; linarith only [hMu_lt, hu_le]
  have hMu_poly : 1 + 3 * ((M : ℝ) * u) + 4 * ((M : ℝ) * u) ^ 2 ≤
      300000 * L ^ 2 + 128 := by
    have hL_sq : L ≤ L ^ 2 + 1 := by nlinarith only [sq_nonneg (L - 1 / 2)]
    have hMu_sq : ((M : ℝ) * u) ^ 2 ≤ (128 * L + 1) ^ 2 :=
      pow_le_pow_left₀ hMu_nn hMu_le_L 2
    nlinarith only [hL_pos, hMu_nn, hMu_le_L, hL_sq, hMu_sq]
  set E := (1 + 3 * ((M : ℝ) * u) + 4 * ((M : ℝ) * u) ^ 2) * t
  have hE_le : E ≤ 300000 * (t * (Real.log t) ^ 2) + 128 * t := by
    have hLsq : L ^ 2 = (Real.log t) ^ 2 := by dsimp only [L]; ring
    have hmul := mul_le_mul_of_nonneg_right hMu_poly ht0.le
    rw [hLsq] at hmul; dsimp only [E]; linarith only [hmul]
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have ht_eq_sq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
  have hlog_bd : t * (Real.log t) ^ 2 ≤ Real.sqrt t / (2 * 10 ^ 7) := by
    have h1 := (div_lt_iff₀ hsqt_pos).mp hlog_sm
    linarith only [h1, mul_comm (Real.sqrt t) (1 / (2 * 10 ^ 7))]
  have ht_bd : t ≤ Real.sqrt t / (2 * 10 ^ 7) := by nlinarith only [ht_eq_sq, hsq_sm, hsqt_pos]
  have hE_half : E ≤ 1 / 2 := by
    have hsq1 : Real.sqrt t ≤ 1 / 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]; exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith only [hE_le, hlog_bd, ht_bd, hsq1, hsqt_pos]
  have hpt := step0_sub_F0_pointwise_bound ht0 ht16 hB1 hE_half
  have hexp32_lt : Real.exp (1 / 32 : ℝ) < 2 := by
    linarith only [exp_le_one_add_add_sq (by norm_num : (1 / 32 : ℝ) ≤ 1)]
  have herr_bd : 12 * E + (14 + 64 * Real.exp (1 / 32)) * t ≤
      3600000 * (t * (Real.log t) ^ 2) + 1700 * t := by
    nlinarith only [hE_le, hexp32_lt, ht0]
  have hu_ge : Real.sqrt t ≤ u := Real.sqrt_le_sqrt (by linarith only [ht0])
  have herr_small : 3600000 * (t * (Real.log t) ^ 2) + 1700 * t ≤ (1 / 4 : ℝ) * u := by
    nlinarith only [hlog_bd, ht_bd, hu_ge, hsqt_pos]
  linarith only [hpt, herr_bd, herr_small]

/-- **Section 4 erratum (`\eqref{4.10}`)**: for any `IsORRW 1 P ℱ X`, the remainder
`H_0(1 - t) t^{3/2} - K_0` is not `o(t)` as `t → 0⁺` (in fact it is `≤ -(1 / 4) * √t`
for all sufficiently small `t > 0`, contradicting `\eqref{4.10}`). -/
theorem IsORRW.errata_4_10_not_littleO_t {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    (hX : IsORRW 1 P ℱ X) :
    ¬ ((fun t : ℝ ↦ hFun P X 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0) =o[𝓝[>] 0]
      (fun t ↦ t)) := by
  intro ho
  have hev_upper : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      hFun P X 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0 ≤ -(1 / 4 : ℝ) * Real.sqrt t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64),
      step0_sub_F0_integral_eventually_le] with t ht hdiff
    have hle := hFun_sub_KConst_le hX ht.1 (lt_of_lt_of_le ht.2 (by norm_num))
    have hsqrt_div : (1 / Real.sqrt 2) * (-(1 / 4 : ℝ) * Real.sqrt (2 * t)) =
        -(1 / 4 : ℝ) * Real.sqrt t := by
      rw [Real.sqrt_mul zero_lt_two.le]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 / Real.sqrt 2)
    rw [hsqrt_div] at hmul
    exact hle.trans hmul
  have hev_o : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖hFun P X 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0‖ ≤ 1 * ‖t‖ :=
    Asymptotics.isLittleO_iff.mp ho zero_lt_one
  have hbot : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 32), hev_upper, hev_o] with
      t ht hup hnorm
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos ht0] at hnorm
    have hlow : -t ≤ hFun P X 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0 := (abs_le.mp hnorm).1
    have hsq_le : (1 / 4 : ℝ) * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by
      rw [Real.mul_self_sqrt ht0.le]; linarith only [hup, hlow]
    have h14_le : (1 / 4 : ℝ) ≤ Real.sqrt t := by
      nlinarith only [hsq_le, Real.sqrt_pos.mpr ht0]
    have hsq_lt : Real.sqrt t < 1 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_lt_sqrt ht0.le (by linarith only [ht.2])
    linarith only [h14_le, hsq_lt]
  exact absurd hbot.exists (by rintro ⟨_, h⟩; exact h)

/-- Canonical path-space disproof of the `o(t)` claim in `\eqref{4.10}` on `(ℕ → ℕ, orrwLaw 1)`
for `orrwCoord` at `c = 1, ℓ = 0`. -/
theorem errata_4_10_not_littleO_t :
    ¬ ((fun t : ℝ ↦ hFun (orrwLaw 1) orrwCoord 0 (1 - t) * t ^ (3 / 2 : ℝ) - KConst 1 0)
      =o[𝓝[>] 0] (fun t ↦ t)) :=
  (isORRW_orrwCoord 1).errata_4_10_not_littleO_t

end Disproof

end Papers.arxiv_2602_10721
