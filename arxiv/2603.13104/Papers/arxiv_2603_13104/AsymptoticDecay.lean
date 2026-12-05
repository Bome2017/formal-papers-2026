module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.GlobalExistence
public import PaperLib.Analysis.ODE.TwoSidedLimit

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bianchi Types VIII and IX: Asymptotic Decay of `Δ` and `ω`-Limit Localization

Formalization of the forward asymptotic decay `lim_{τ_- → ∞} Δ(τ_-) = 0` for all `v ∈ (0, 1)`,
boundary localization of `ω`-limit sets for Bianchi types VIII and IX, and asymptotic bounds
`0 ≤ liminf Ω_k`, `limsup Ω_k ≤ 1`, and `limsup Σ² ≤ 1` in both 5D Misner and 6D variables under
standard Lean axioms.

## Main declarations

* **Asymptotic decay `Δ → 0`**: `tendsto_delta5_atTop_zero`, `tendsto_delta6_atTop_zero`.
* **`ω`-limit localization**: `delta5_eq_zero_of_mem_omegaLimitSet`,
  `omegaLimitSet_subset_of_mem_bianchiIX5`, `omegaLimitSet_subset_of_isSolution5On`.
* **Asymptotic curvature & shear bounds**: `liminf_omegaK5_nonneg`, `limsup_omegaK5_le_one`,
  `limsup_sigmaSq5_le_one`, `liminf_omegaK6_nonneg`, `limsup_omegaK6_le_one`,
  `limsup_sigmaSq6_le_one`.

## Source correspondence

* `main.tex`: `\label{Delta0}`, `\label{lem:bdd}`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 4. Decay `lim_{τ_- → ∞} Δ(τ_-) = 0` and Asymptotic Bounds on `Ω_k` and `Σ²` -/

section AsymptoticDecay

private noncomputable def sfSq (a b c : ℝ) : ℝ :=
  shearForcePlus5 a b c ^ 2 + shearForceMinus5 a b c ^ 2

private def omK (a b c : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a

private theorem six_mul_sfSq (a b c : ℝ) :
    6 * sfSq a b c =
      shearForce6 0 a b c ^ 2 + shearForce6 1 a b c ^ 2 + shearForce6 2 a b c ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [sfSq]
  rw [shearForcePlus5_def, shearForceMinus5_def,
    shearForce6_zero, shearForce6_one, shearForce6_two]
  ring_nf; rw [hsq3]; ring

private theorem omK_swap (a b c : ℝ) : omK b a c = omK a b c := by dsimp [omK]; ring
private theorem omK_cycle (a b c : ℝ) : omK b c a = omK a b c := by dsimp [omK]; ring
private theorem omK_neg (a b c : ℝ) : omK (-a) (-b) (-c) = omK a b c := by dsimp [omK]; ring

private theorem sfSq_swap (a b c : ℝ) : sfSq b a c = sfSq a b c := by
  have h1 := six_mul_sfSq b a c; have h2 := six_mul_sfSq a b c
  have h3 : shearForce6 0 b a c ^ 2 + shearForce6 1 b a c ^ 2 + shearForce6 2 b a c ^ 2 =
      shearForce6 0 a b c ^ 2 + shearForce6 1 a b c ^ 2 + shearForce6 2 a b c ^ 2 := by
    simp only [shearForce6_zero, shearForce6_one, shearForce6_two]; ring
  linarith

private theorem sfSq_cycle (a b c : ℝ) : sfSq b c a = sfSq a b c := by
  have h1 := six_mul_sfSq b c a; have h2 := six_mul_sfSq a b c
  have h3 : shearForce6 0 b c a ^ 2 + shearForce6 1 b c a ^ 2 + shearForce6 2 b c a ^ 2 =
      shearForce6 0 a b c ^ 2 + shearForce6 1 a b c ^ 2 + shearForce6 2 a b c ^ 2 := by
    simp only [shearForce6_zero, shearForce6_one, shearForce6_two]; ring
  linarith

private theorem sfSq_neg (a b c : ℝ) : sfSq (-a) (-b) (-c) = sfSq a b c := by
  have h1 := six_mul_sfSq (-a) (-b) (-c); have h2 := six_mul_sfSq a b c
  have h3 : shearForce6 0 (-a) (-b) (-c) ^ 2 + shearForce6 1 (-a) (-b) (-c) ^ 2 +
      shearForce6 2 (-a) (-b) (-c) ^ 2 =
      shearForce6 0 a b c ^ 2 + shearForce6 1 a b c ^ 2 + shearForce6 2 a b c ^ 2 := by
    simp only [shearForce6_zero, shearForce6_one, shearForce6_two]; ring
  linarith

private theorem exists_sorted_abs_triple (n1 n2 n3 : ℝ) :
    ∃ a b c : ℝ, |a| ≤ |b| ∧ |b| ≤ c ∧
      c = max |n1| (max |n2| |n3|) ∧
      a ^ 2 + b ^ 2 + c ^ 2 = n1 ^ 2 + n2 ^ 2 + n3 ^ 2 ∧
      omK a b c = omK n1 n2 n3 ∧ sfSq a b c = sfSq n1 n2 n3 ∧
      |a * b * c| = |n1 * n2 * n3| := by
  have habs_perm : ∀ a b c : ℝ, |a * b * c| = |n1 * n2 * n3| ↔
      |a| * |b| * |c| = |n1| * |n2| * |n3| := fun a b c ↦ by simp only [abs_mul]
  have hperm : ∃ x y z : ℝ, |x| ≤ |y| ∧ |y| ≤ |z| ∧ |z| = max |n1| (max |n2| |n3|) ∧
      x ^ 2 + y ^ 2 + z ^ 2 = n1 ^ 2 + n2 ^ 2 + n3 ^ 2 ∧
      omK x y z = omK n1 n2 n3 ∧ sfSq x y z = sfSq n1 n2 n3 ∧
      |x * y * z| = |n1 * n2 * n3| := by
    rcases le_total |n1| |n2| with h12 | h21
    · rcases le_total |n2| |n3| with h23 | h32
      · exact ⟨n1, n2, n3, h12, h23, by grind, rfl, rfl, rfl, rfl⟩
      · rcases le_total |n1| |n3| with h13 | h31
        · exact ⟨n1, n3, n2, h13, h32, by grind, by ring,
            (omK_cycle n1 n3 n2).symm.trans ((omK_swap n2 n3 n1).trans (omK_cycle n1 n2 n3)),
            (sfSq_cycle n1 n3 n2).symm.trans ((sfSq_swap n2 n3 n1).trans (sfSq_cycle n1 n2 n3)),
            (habs_perm _ _ _).mpr (by ring)⟩
        · exact ⟨n3, n1, n2, h31, h12, by grind, by ring,
            (omK_cycle n3 n1 n2).symm, (sfSq_cycle n3 n1 n2).symm,
            (habs_perm _ _ _).mpr (by ring)⟩
    · rcases le_total |n1| |n3| with h13 | h31
      · exact ⟨n2, n1, n3, h21, h13, by grind, by ring, omK_swap n1 n2 n3, sfSq_swap n1 n2 n3,
          (habs_perm _ _ _).mpr (by ring)⟩
      · rcases le_total |n2| |n3| with h23 | h32
        · exact ⟨n2, n3, n1, h23, h31, by grind, by ring, omK_cycle n1 n2 n3, sfSq_cycle n1 n2 n3,
            (habs_perm _ _ _).mpr (by ring)⟩
        · exact ⟨n3, n2, n1, h32, h21, by grind, by ring,
            (omK_swap n2 n3 n1).trans (omK_cycle n1 n2 n3),
            (sfSq_swap n2 n3 n1).trans (sfSq_cycle n1 n2 n3), (habs_perm _ _ _).mpr (by ring)⟩
  obtain ⟨x, y, z, hxy, hyz, hmax, hQ, hom, hsf, habc⟩ := hperm
  rcases le_total 0 z with hz | hz
  · have hza : |z| = z := abs_of_nonneg hz
    exact ⟨x, y, z, hxy, hza ▸ hyz, hza ▸ hmax, hQ, hom, hsf, habc⟩
  · have hza : |z| = -z := abs_of_nonpos hz
    exact ⟨-x, -y, -z, by simpa using hxy, by simpa [hza] using hyz, hza ▸ hmax,
      by linear_combination hQ, (omK_neg x y z).trans hom, (sfSq_neg x y z).trans hsf,
      by rw [show -x * -y * -z = -(x * y * z) by ring, abs_neg, habc]⟩

private theorem sfSq_pos_of_omK_pos {a b c : ℝ} (h : 0 < omK a b c) : 0 < sfSq a b c := by
  dsimp [sfSq]; by_contra hle; push Not at hle
  have hp : shearForcePlus5 a b c = 0 := by
    nlinarith [sq_nonneg (shearForcePlus5 a b c), sq_nonneg (shearForceMinus5 a b c)]
  have hm : shearForceMinus5 a b c = 0 := by
    nlinarith [sq_nonneg (shearForcePlus5 a b c), sq_nonneg (shearForceMinus5 a b c)]
  rw [shearForcePlus5_def] at hp; rw [shearForceMinus5_def] at hm
  have hrt3 : 2 * Real.sqrt 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  rcases mul_eq_zero.mp hm with h12 | h3
  · have hcb : c = b := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hrt3)
    subst hcb
    have hfac : a * (a - c) = 0 := by linear_combination -hp / 4
    rcases mul_eq_zero.mp hfac with rfl | hab
    · dsimp [omK] at h; ring_nf at h; linarith
    · have hac : a = c := sub_eq_zero.mp hab
      rw [hac] at h; dsimp [omK] at h; ring_nf at h; nlinarith [sq_nonneg c]
  · have habc : a = b + c := by linarith
    subst habc
    have hbc : b * c = 0 := by linear_combination -hp / 8
    rcases mul_eq_zero.mp hbc with rfl | rfl <;> (dsimp [omK] at h; ring_nf at h; linarith)

private theorem sfSq_ratio_ge_one_sixth_of_large {n1 n2 n3 K_r : ℝ} (hK : 0 ≤ K_r)
    (hom : 1 / 2 ≤ omK n1 n2 n3) (hr : |n1 * n2 * n3| ≤ K_r)
    (hQ : 3 * (64 * K_r + 4) ^ 2 ≤ n1 ^ 2 + n2 ^ 2 + n3 ^ 2) :
    1 / 6 ≤ sfSq n1 n2 n3 / (1 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2) := by
  obtain ⟨a, b, c, hab, hbc, -, hQeq, homeq, hsfeq, hreq⟩ := exists_sorted_abs_triple n1 n2 n3
  rw [show 1 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1 + (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) by ring,
    ← hQeq, ← hsfeq]
  have hQ3c : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * c ^ 2 := by
    have h1 : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr hab
    have h2 : b ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (hbc.trans (le_abs_self c))
    linarith only [h1, h2]
  have hc0 : 0 ≤ c := (abs_nonneg b).trans hbc
  have hc_ge : 64 * K_r + 4 ≤ c := by nlinarith only [hQeq, hQ, hQ3c, hc0, hK]
  have hc4 : 4 ≤ c := by linarith only [hc_ge, hK]
  have hsf_ge : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * sfSq a b c := by
    rcases le_or_gt b 0 with hb0 | hb0
    · have habs_b : |b| = -b := abs_of_nonpos hb0
      have ha_bounds : b ≤ a ∧ a ≤ -b := by
        have := abs_le.mp (habs_b ▸ hab); exact ⟨by linarith only [this.1], this.2⟩
      have hbc' : -b ≤ c := habs_b ▸ hbc
      have hsp_ge : 2 * c ^ 2 ≤ shearForcePlus5 a b c := by
        have hid : (c - b) ^ 2 - a * (2 * a - b - c) =
            c ^ 2 + c * (-b) + (a - b) * ((c - a) + (-b - a)) := by ring
        have h1 : 0 ≤ c * (-b) := mul_nonneg hc0 (by linarith only [hb0])
        have h2 : 0 ≤ (a - b) * ((c - a) + (-b - a)) :=
          mul_nonneg (by linarith only [ha_bounds.1])
            (add_nonneg (by linarith only [ha_bounds.2, hbc']) (by linarith only [ha_bounds.2]))
        rw [shearForcePlus5_def, hid]; linarith only [h1, h2]
      have hsp_sq : 4 * c ^ 4 ≤ shearForcePlus5 a b c ^ 2 := by
        nlinarith only [hsp_ge, sq_nonneg c]
      have hc2_ge1 : 1 ≤ c ^ 2 := by nlinarith only [hc4]
      have hc2_le4 : c ^ 2 ≤ c ^ 4 := by nlinarith only [hc2_ge1, sq_nonneg c]
      dsimp [sfSq]; nlinarith only [hQ3c, hsp_sq, hc2_le4, sq_nonneg (shearForceMinus5 a b c)]
    · have habs_b : |b| = b := abs_of_pos hb0
      have hbc' : b ≤ c := habs_b ▸ hbc
      have ha_le_b : a ≤ b ∧ -b ≤ a := ⟨(le_abs_self a).trans (habs_b ▸ hab),
        by linarith only [(neg_le_abs a).trans (habs_b ▸ hab)]⟩
      have hcb_sq : 1 / 4 ≤ (c - b) ^ 2 := by
        rcases le_or_gt b (c / 2) with hbh | hbh
        · nlinarith only [hbh, hc4]
        · have habc_eq : |a * b * c| = |a| * b * c := by
            rw [abs_mul, abs_mul, abs_of_pos hb0, abs_of_pos (by linarith only [hc4] : 0 < c)]
          have habc_le : |a| * (c / 2) * c ≤ K_r := by
            have h1 : |a| * (c / 2) * c ≤ |a| * b * c := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbh.le (abs_nonneg a)) hc0
            linarith only [h1, habc_eq, hreq, hr]
          have hac_small : |a| * c ≤ 1 / 32 := by
            nlinarith only [habc_le, hc_ge, hc4, hK, abs_nonneg a]
          have ha_small : |a| ≤ 1 / 128 := by nlinarith only [hac_small, hc4, abs_nonneg a]
          have hom_a : 1 / 2 ≤ (c - b) ^ 2 + a ^ 2 - 2 * a * (b + c) := by
            have h0 : 1 / 2 ≤ omK a b c := by linarith only [homeq, hom]
            dsimp [omK] at h0; linarith only [h0]
          have h2a : -2 * a * (b + c) ≤ 4 * (|a| * c) := by
            have h1 : |a * (b + c)| ≤ |a| * (2 * c) := by
              rw [abs_mul, abs_of_pos (by linarith only [hb0, hc4] : 0 < b + c)]
              exact mul_le_mul_of_nonneg_left (by linarith only [hbc']) (abs_nonneg a)
            linarith only [h1, neg_abs_le (a * (b + c))]
          have ha_sq : a ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
            rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha_small 2
          linarith only [hom_a, h2a, hac_small, ha_sq]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h12 : shearForceMinus5 a b c ^ 2 = 12 * (c - b) ^ 2 * (a - b - c) ^ 2 := by
        rw [shearForceMinus5_def]; ring_nf; rw [hsq3]; ring
      have hsm_sq : 3 * c ^ 2 ≤ shearForceMinus5 a b c ^ 2 := by
        have hsum_ge : c ^ 2 ≤ (a - b - c) ^ 2 := by nlinarith only [ha_le_b.1, hb0, hc0]
        have hm := mul_le_mul hcb_sq hsum_ge (sq_nonneg c) (sq_nonneg (c - b))
        linarith only [h12, hm]
      dsimp [sfSq]; nlinarith only [hQ3c, hsm_sq, sq_nonneg (shearForcePlus5 a b c)]
  have hQ_ge1 : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by nlinarith only [hQ, hQeq, hK]
  rw [le_div_iff₀ (by linarith only [hQ_ge1])]; linarith only [hsf_ge, hQ_ge1]

private noncomputable def sfSqRatio (p : (ℝ × ℝ) × ℝ) : ℝ :=
  sfSq p.1.1 p.1.2 p.2 / (1 + p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)

private theorem continuous_sfSqRatio : Continuous sfSqRatio := by
  let p1 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1
  let p2 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.2
  let p3 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.2
  have hp1 : Continuous p1 := continuous_fst.comp continuous_fst
  have hp2 : Continuous p2 := continuous_snd.comp continuous_fst
  have hp3 : Continuous p3 := continuous_snd
  have hsp : Continuous fun p : (ℝ × ℝ) × ℝ ↦ shearForcePlus5 p.1.1 p.1.2 p.2 := by
    simp only [shearForcePlus5_def]
    exact continuous_const.mul (((hp3.sub hp2).pow 2).sub
      (hp1.mul (((continuous_const.mul hp1).sub hp2).sub hp3)))
  have hsm : Continuous fun p : (ℝ × ℝ) × ℝ ↦ shearForceMinus5 p.1.1 p.1.2 p.2 := by
    simp only [shearForceMinus5_def]
    exact (continuous_const.mul (hp3.sub hp2)).mul ((hp1.sub hp2).sub hp3)
  have hden : Continuous fun p : (ℝ × ℝ) × ℝ ↦ 1 + p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 :=
    ((continuous_const.add (hp1.pow 2)).add (hp2.pow 2)).add (hp3.pow 2)
  exact ((hsp.pow 2).add (hsm.pow 2)).div hden fun p ↦ by positivity

private theorem exists_compact_sfSqRatio_min (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    ∃ c₀ > 0, ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ R₀ ^ 2 → 1 / 2 ≤ omK a b c →
      c₀ ≤ sfSqRatio ((a, b), c) := by
  let Bbox : Set ((ℝ × ℝ) × ℝ) := (Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀) ×ˢ Icc (-R₀) R₀
  let C : Set ((ℝ × ℝ) × ℝ) :=
    {p ∈ Bbox | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R₀ ^ 2 ∧ 1 / 2 ≤ omK p.1.1 p.1.2 p.2}
  have hp1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hp3 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.2) := continuous_snd
  have hcont_q : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2) :=
    ((hp1.pow 2).add (hp2.pow 2)).add (hp3.pow 2)
  have hcont_om : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ omK p.1.1 p.1.2 p.2) :=
    ((((((hp1.pow 2).add (hp2.pow 2)).add (hp3.pow 2)).sub
      ((continuous_const.mul hp1).mul hp2)).sub
      ((continuous_const.mul hp2).mul hp3)).sub
      ((continuous_const.mul hp3).mul hp1))
  have hC_closed : IsClosed C :=
    ((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).inter
      ((isClosed_le hcont_q continuous_const).inter (isClosed_le continuous_const hcont_om))
  have hC_comp : IsCompact C :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).of_isClosed_subset hC_closed
      (fun _ hp ↦ hp.1)
  have hC_ne : C.Nonempty := ⟨((1, 0), 0),
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨by nlinarith [hR₀], by simp [omK]; norm_num⟩⟩
  obtain ⟨p₀, hp₀C, hp₀min⟩ := hC_comp.exists_isMinOn hC_ne continuous_sfSqRatio.continuousOn
  have hgp₀_pos : 0 < sfSqRatio p₀ :=
    div_pos (sfSq_pos_of_omK_pos (by linarith [hp₀C.2.2])) (by positivity)
  refine ⟨sfSqRatio p₀, hgp₀_pos, fun a b c hq hom ↦ ?_⟩
  have hcoord_le : ∀ z : ℝ, z ^ 2 ≤ R₀ ^ 2 → z ∈ Icc (-R₀) R₀ := fun z hz ↦
    abs_le.mp (by rw [← abs_of_nonneg (by linarith : 0 ≤ R₀)]; exact sq_le_sq.mp hz)
  have hpC : ((a, b), c) ∈ C :=
    ⟨⟨⟨hcoord_le _ (by linarith [sq_nonneg b, sq_nonneg c]),
       hcoord_le _ (by linarith [sq_nonneg a, sq_nonneg c])⟩,
      hcoord_le _ (by linarith [sq_nonneg a, sq_nonneg b])⟩, hq, hom⟩
  exact hp₀min hpC

private theorem exists_sfSq_ratio_lower_bound (D : ℝ) :
    ∃ c₀ > 0, ∀ y : EuclideanSpace ℝ (Fin 5), 1 / 2 ≤ omegaK5 y → delta5 y ≤ D →
      c₀ ≤ sfSq (y 2) (y 3) (y 4) / (1 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) := by
  let K_r : ℝ := Real.sqrt (D ^ 3 / 27)
  have hKr : 0 ≤ K_r := Real.sqrt_nonneg _
  let R₀ : ℝ := Real.sqrt 3 * (64 * K_r + 4)
  have hR₀_ge1 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_compact_sfSqRatio_min R₀ hR₀_ge1
  refine ⟨min (1 / 6) c₁, lt_min (by norm_num) hc₁_pos, fun y hom hdel ↦ ?_⟩
  have hom' : 1 / 2 ≤ omK (y 2) (y 3) (y 4) := by simpa [omK, omegaK5_def] using hom
  rcases le_or_gt (y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) (R₀ ^ 2) with hle | hgt
  · exact (min_le_right _ _).trans (hc₁_le (y 2) (y 3) (y 4) hle hom')
  · have hR₀_sq : R₀ ^ 2 = 3 * (64 * K_r + 4) ^ 2 := by
      dsimp [R₀]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hr : |y 2 * y 3 * y 4| ≤ K_r := by
      rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
      have hcb : delta5 y ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (delta5_nonneg y) hdel 3
      rw [cube_delta5_eq] at hcb; linarith
    exact (min_le_left _ _).trans
      (sfSq_ratio_ge_one_sixth_of_large hKr hom' hr (hR₀_sq ▸ hgt.le))

private noncomputable def auxNum (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  y 0 * shearForcePlus5 (y 2) (y 3) (y 4) + y 1 * shearForceMinus5 (y 2) (y 3) (y 4)

private def auxDen (y : EuclideanSpace ℝ (Fin 5)) : ℝ := 1 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2

private noncomputable def auxH (y : EuclideanSpace ℝ (Fin 5)) : ℝ := auxNum y / auxDen y

private theorem abs_shearForce_bounds (a b c : ℝ) :
    |shearForcePlus5 a b c| ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
    |shearForceMinus5 a b c| ≤ 9 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [shearForcePlus5_def]
    have : 0 ≤ (a + b) ^ 2 + (a + c) ^ 2 + 2 * (b - c) ^ 2 + 5 * (b ^ 2 + c ^ 2) := by positivity
    linarith
  · rw [shearForcePlus5_def]
    have : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + 8 * a ^ 2 + 2 * (b + c) ^ 2 + b ^ 2 + c ^ 2 := by
      positivity
    linarith
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 9 * (a ^ 2 + b ^ 2 + c ^ 2))]
    refine Real.sqrt_le_sqrt ?_
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsm : shearForceMinus5 a b c ^ 2 = 12 * (c - b) ^ 2 * (a - b - c) ^ 2 := by
      rw [shearForceMinus5_def]; ring_nf; rw [hsq3]; ring
    rw [hsm]
    have h1 : (c - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have : 0 ≤ 2 * a ^ 2 + (b + c) ^ 2 := by positivity
      linarith
    have h2 : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have : 0 ≤ (a + b) ^ 2 + (a + c) ^ 2 + (b - c) ^ 2 := by positivity
      linarith
    nlinarith [mul_le_mul h1 h2 (sq_nonneg _) (by positivity)]

private theorem abs_lin3_le {a1 a2 a3 x1 x2 x3 S : ℝ}
    (h1 : |a1| ≤ 8 * S) (h2 : |a2| ≤ 8 * S) (h3 : |a3| ≤ 8 * S) :
    |a1 * x1 + a2 * x2 + a3 * x3| ≤ 8 * S * (|x1| + |x2| + |x3|) := by
  have f : ∀ {a : ℝ} (x : ℝ), |a| ≤ 8 * S → |a * x| ≤ 8 * S * |x| := fun x ha ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have htri : |a1 * x1 + a2 * x2 + a3 * x3| ≤ |a1 * x1| + |a2 * x2| + |a3 * x3| :=
    (abs_add_le (a1 * x1 + a2 * x2) (a3 * x3)).trans
      (add_le_add (abs_add_le (a1 * x1) (a2 * x2)) le_rfl)
  linarith [htri, f x1 h1, f x2 h2, f x3 h3,
    show 8 * S * (|x1| + |x2| + |x3|) = 8 * S * |x1| + 8 * S * |x2| + 8 * S * |x3| by ring]

private theorem auxH_bound_and_deriv {v D : ℝ} (hv : v ∈ Ioo 0 1) (hD : 0 ≤ D)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} {t : ℝ}
    (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hsigD : sigmaSq5 (γ t) ≤ 1 + D) :
    |auxH (γ t)| ≤ 15 * (1 + D) ∧
    ∃ h' : ℝ, HasDerivWithinAt (fun τ ↦ auxH (γ τ)) h' I t ∧
      sfSq (γ t 2) (γ t 3) (γ t 4) / auxDen (γ t) -
        500 * (2 + D) ^ 2 * Real.sqrt (sigmaSq5 (γ t)) ≤ h' := by
  set y : EuclideanSpace ℝ (Fin 5) := γ t
  set y0 : ℝ := y 0; set y1 : ℝ := y 1; set y2 : ℝ := y 2; set y3 : ℝ := y 3; set y4 : ℝ := y 4
  set σ : ℝ := Real.sqrt (sigmaSq5 y)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = sigmaSq5 y := Real.sq_sqrt (sigmaSq5_nonneg y)
  have hσ_le : σ ≤ 1 + D := by
    have : σ ^ 2 ≤ (1 + D) ^ 2 := by rw [hσ_sq]; nlinarith only [hsigD, hD]
    nlinarith only [this, hσ_nn, hD]
  have hs0 : |y0| ≤ σ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
      have : sigmaSq5 y = y0 ^ 2 + y1 ^ 2 := sigmaSq5_def y; linarith only [this, sq_nonneg y1])
  have hs1 : |y1| ≤ σ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
      have : sigmaSq5 y = y0 ^ 2 + y1 ^ 2 := sigmaSq5_def y; linarith only [this, sq_nonneg y0])
  set Q : ℝ := y2 ^ 2 + y3 ^ 2 + y4 ^ 2
  have hQ_nn : 0 ≤ Q := by positivity
  have hden_eq : auxDen y = 1 + Q := by dsimp [auxDen, Q, y2, y3, y4]; ring
  have hden_pos : 0 < auxDen y := by linarith only [hden_eq, hQ_nn]
  have ⟨hsp_b, hsm_b⟩ := abs_shearForce_bounds y2 y3 y4
  set sp : ℝ := shearForcePlus5 y2 y3 y4
  set sm : ℝ := shearForceMinus5 y2 y3 y4
  have hnum_eq : auxNum y = y0 * sp + y1 * sm := rfl
  have hnum_b : |auxNum y| ≤ 15 * σ * Q := by
    rw [hnum_eq]
    have htri : |y0 * sp + y1 * sm| ≤ |y0| * |sp| + |y1| * |sm| := by
      simpa only [abs_mul] using abs_add_le (y0 * sp) (y1 * sm)
    have m1 : |y0| * |sp| ≤ σ * (6 * Q) := mul_le_mul hs0 hsp_b (abs_nonneg _) hσ_nn
    have m2 : |y1| * |sm| ≤ σ * (9 * Q) := mul_le_mul hs1 hsm_b (abs_nonneg _) hσ_nn
    linarith only [htri, m1, m2]
  have hH_b : |auxH y| ≤ 15 * (1 + D) := by
    dsimp [auxH]; rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    nlinarith only [hnum_b, hσ_le, hQ_nn, hden_eq, hD]
  rw [hasDerivWithinAt_euclidean_iff] at ht
  set d0 : ℝ := bianchi5VF v y 0; set d1 : ℝ := bianchi5VF v y 1
  set d2 : ℝ := bianchi5VF v y 2; set d3 : ℝ := bianchi5VF v y 3; set d4 : ℝ := bianchi5VF v y 4
  set sp' : ℝ := 2 * (2 * (y4 - y3) * (d4 - d3) -
    (d2 * (2 * y2 - y3 - y4) + y2 * (2 * d2 - d3 - d4)))
  set sm' : ℝ := 2 * Real.sqrt 3 * ((d4 - d3) * (y2 - y3 - y4) + (y4 - y3) * (d2 - d3 - d4))
  set den' : ℝ := 2 * y2 * d2 + 2 * y3 * d3 + 2 * y4 * d4
  have hsp_d : HasDerivWithinAt (fun τ ↦ shearForcePlus5 (γ τ 2) (γ τ 3) (γ τ 4)) sp' I t := by
    have h := ((((ht 4).sub (ht 3)).pow 2).sub
      ((ht 2).mul ((((ht 2).const_mul 2).sub (ht 3)).sub (ht 4)))).const_mul 2
    exact (h.congr (fun τ _ ↦ by simp [shearForcePlus5_def])
      (by simp [shearForcePlus5_def])).congr_deriv
      (by dsimp [sp', y2, y3, y4, y, d2, d3, d4]; ring)
  have hsm_d :
      HasDerivWithinAt (fun τ ↦ shearForceMinus5 (γ τ 2) (γ τ 3) (γ τ 4)) sm' I t := by
    have h := ((((ht 4).sub (ht 3)).const_mul (2 * Real.sqrt 3)).mul
      (((ht 2).sub (ht 3)).sub (ht 4)))
    exact (h.congr (fun τ _ ↦ by simp [shearForceMinus5_def])
      (by simp [shearForceMinus5_def])).congr_deriv
      (by dsimp [sm', y2, y3, y4, y, d2, d3, d4]; ring)
  have hnum_d : HasDerivWithinAt (fun τ ↦ auxNum (γ τ))
      (d0 * sp + y0 * sp' + (d1 * sm + y1 * sm')) I t :=
    ((ht 0).mul hsp_d).add ((ht 1).mul hsm_d)
  have hden_d : HasDerivWithinAt (fun τ ↦ auxDen (γ τ)) den' I t := by
    have h := (((hasDerivWithinAt_const t I (1 : ℝ)).add ((ht 2).pow 2)).add
      ((ht 3).pow 2)).add ((ht 4).pow 2)
    exact h.congr_deriv (by dsimp [den', y2, y3, y4, y, d2, d3, d4]; ring)
  refine ⟨hH_b, _, hnum_d.div hden_d hden_pos.ne', ?_⟩
  have hrt3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  set Bσ : ℝ := 4 * (1 + D) + 6
  have hBσ_nn : 0 ≤ Bσ := by linarith only [hD]
  have hd_rate : 4 * σ ^ 2 + 6 * σ ≤ Bσ * σ := by nlinarith only [hσ_le, hσ_nn]
  have b0 := abs_le.mp hs0; have b1 := abs_le.mp hs1
  have hrate_d : ∀ {x r : ℝ}, |r| ≤ 4 * σ ^ 2 + 6 * σ → |r * x| ≤ Bσ * σ * |x| := fun hr ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hr.trans hd_rate) (abs_nonneg _)
  have hd2_eq : d2 = -2 * (2 * v * sigmaSq5 y - 2 * y0) * y2 := by
    simp only [d2, y0, y2, bianchi5VF_apply, Matrix.cons_val]
  have hd3_eq : d3 = -2 * (2 * v * sigmaSq5 y + y0 + Real.sqrt 3 * y1) * y3 := by
    simp only [d3, y0, y1, y3, bianchi5VF_apply, Matrix.cons_val]
  have hd4_eq : d4 = -2 * (2 * v * sigmaSq5 y + y0 - Real.sqrt 3 * y1) * y4 := by
    simp only [d4, y0, y1, y4, bianchi5VF_apply, Matrix.cons_val]
  have hd2_b : |d2| ≤ Bσ * σ * |y2| := hd2_eq ▸ hrate_d (abs_le.mpr
    ⟨by nlinarith only [hv.1, hv.2, b0.1, b0.2, hσ_sq, hσ_nn],
     by nlinarith only [hv.1, hv.2, b0.1, b0.2, hσ_sq, hσ_nn]⟩)
  have hd3_b : |d3| ≤ Bσ * σ * |y3| := hd3_eq ▸ hrate_d (abs_le.mpr
    ⟨by nlinarith only [hv.1, hv.2, b0.1, b0.2, b1.1, b1.2, hσ_sq, hσ_nn, hrt3, hrt3_nn],
     by nlinarith only [hv.1, hv.2, b0.1, b0.2, b1.1, b1.2, hσ_sq, hσ_nn, hrt3, hrt3_nn]⟩)
  have hd4_b : |d4| ≤ Bσ * σ * |y4| := hd4_eq ▸ hrate_d (abs_le.mpr
    ⟨by nlinarith only [hv.1, hv.2, b0.1, b0.2, b1.1, b1.2, hσ_sq, hσ_nn, hrt3, hrt3_nn],
     by nlinarith only [hv.1, hv.2, b0.1, b0.2, b1.1, b1.2, hσ_sq, hσ_nn, hrt3, hrt3_nn]⟩)
  set S : ℝ := |y2| + |y3| + |y4|
  have hS0 : 0 ≤ S := by positivity
  have hS_sq : S ^ 2 ≤ 3 * Q := by
    have : 0 ≤ (|y2| - |y3|) ^ 2 + (|y3| - |y4|) ^ 2 + (|y4| - |y2|) ^ 2 := by positivity
    nlinarith only [this, sq_abs y2, sq_abs y3, sq_abs y4]
  have hd_sum : |d2| + |d3| + |d4| ≤ Bσ * σ * S := by linarith only [hd2_b, hd3_b, hd4_b]
  have hsp_prime_b : |sp'| ≤ 24 * Bσ * σ * Q := by
    have hlin : sp' = (-8 * y2 + 2 * y3 + 2 * y4) * d2 +
        (2 * y2 + 4 * y3 - 4 * y4) * d3 + (2 * y2 - 4 * y3 + 4 * y4) * d4 := by
      dsimp [sp']; ring
    have hc_bound : ∀ c2 c3 c4 : ℝ, |c2| ≤ 8 → |c3| ≤ 8 → |c4| ≤ 8 →
        |c2 * y2 + c3 * y3 + c4 * y4| ≤ 8 * S := fun c2 c3 c4 h2 h3 h4 ↦ by
      simpa only [mul_one] using abs_lin3_le (x1 := y2) (x2 := y3) (x3 := y4) (S := 1)
        (by linarith only [h2]) (by linarith only [h3]) (by linarith only [h4])
    rw [hlin]
    have htri := abs_lin3_le (x1 := d2) (x2 := d3) (x3 := d4)
      (hc_bound (-8) 2 2 (by norm_num) (by norm_num) (by norm_num))
      (by simpa [sub_eq_add_neg, neg_mul] using
        hc_bound 2 4 (-4) (by norm_num) (by norm_num) (by norm_num))
      (by simpa [sub_eq_add_neg, neg_mul] using
        hc_bound 2 (-4) 4 (by norm_num) (by norm_num) (by norm_num))
    calc _ ≤ 8 * S * (Bσ * σ * S) := htri.trans (mul_le_mul_of_nonneg_left hd_sum (by positivity))
      _ = 8 * Bσ * σ * S ^ 2 := by ring
      _ ≤ 8 * Bσ * σ * (3 * Q) := mul_le_mul_of_nonneg_left hS_sq (by positivity)
      _ = 24 * Bσ * σ * Q := by ring
  have hsm_prime_b : |sm'| ≤ 24 * Bσ * σ * Q := by
    dsimp [sm']
    have hf1 : |(d4 - d3) * (y2 - y3 - y4)| ≤ (|d2| + |d3| + |d4|) * S := by
      rw [abs_mul]; refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · linarith only [abs_sub d4 d3, abs_nonneg d2]
      · linarith only [abs_sub y2 y3, abs_sub (y2 - y3) y4]
    have hf2 : |(y4 - y3) * (d2 - d3 - d4)| ≤ S * (|d2| + |d3| + |d4|) := by
      rw [abs_mul]; refine mul_le_mul ?_ ?_ (abs_nonneg _) hS0
      · linarith only [abs_sub y4 y3, abs_nonneg y2]
      · linarith only [abs_sub d2 d3, abs_sub (d2 - d3) d4]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 3)]
    have hsum2 : |(d4 - d3) * (y2 - y3 - y4) + (y4 - y3) * (d2 - d3 - d4)| ≤
        2 * S * (Bσ * σ * S) := by
      have h1 := (abs_add_le ((d4 - d3) * (y2 - y3 - y4)) ((y4 - y3) * (d2 - d3 - d4))).trans
        (add_le_add hf1 hf2)
      have h2 := mul_le_mul_of_nonneg_left hd_sum (by positivity : 0 ≤ 2 * S)
      linarith only [h1, h2]
    have hmul := mul_le_mul (by linarith only [hrt3] : 2 * Real.sqrt 3 ≤ 4) hsum2 (abs_nonneg _)
      (by norm_num)
    have hq := mul_le_mul_of_nonneg_left hS_sq (by positivity : 0 ≤ 8 * Bσ * σ)
    linarith only [hmul, hq]
  have hden_prime_b : |den'| ≤ 2 * Bσ * σ * Q := by
    dsimp [den']
    have h1 : |2 * y2 * d2 + 2 * y3 * d3 + 2 * y4 * d4| ≤
        2 * |y2| * |d2| + 2 * |y3| * |d3| + 2 * |y4| * |d4| := by
      have := (abs_add_le (2 * y2 * d2 + 2 * y3 * d3) (2 * y4 * d4)).trans
        (add_le_add (abs_add_le (2 * y2 * d2) (2 * y3 * d3)) le_rfl)
      simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using this
    have m2 := mul_le_mul_of_nonneg_left hd2_b (by positivity : 0 ≤ 2 * |y2|)
    have m3 := mul_le_mul_of_nonneg_left hd3_b (by positivity : 0 ≤ 2 * |y3|)
    have m4 := mul_le_mul_of_nonneg_left hd4_b (by positivity : 0 ≤ 2 * |y4|)
    have heq : 2 * |y2| * (Bσ * σ * |y2|) + 2 * |y3| * (Bσ * σ * |y3|) +
        2 * |y4| * (Bσ * σ * |y4|) = 2 * Bσ * σ * Q := by
      dsimp [Q]; ring_nf; rw [sq_abs, sq_abs, sq_abs]; ring
    linarith only [h1, m2, m3, m4, heq]
  have hd01 : d0 * sp + d1 * sm = sfSq y2 y3 y4 + 4 * v * (1 - sigmaSq5 y) * auxNum y := by
    simp only [d0, d1, sp, sm, y2, y3, y4, sfSq, auxNum, bianchi5VF_apply, Matrix.cons_val]; ring
  have h1msig : |4 * v * (1 - sigmaSq5 y) * auxNum y| ≤ 60 * (2 + D) * σ * Q := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hv.1] : 0 < 4 * v)]
    have h1 : |1 - sigmaSq5 y| ≤ 2 + D :=
      abs_le.mpr ⟨by linarith only [hsigD], by linarith only [sigmaSq5_nonneg y, hD]⟩
    have hm := mul_le_mul
      (mul_le_mul (by linarith only [hv.2] : 4 * v ≤ 4) h1 (abs_nonneg _) (by norm_num))
      hnum_b (abs_nonneg _) (by positivity)
    linarith only [hm]
  have hnum_low : sfSq y2 y3 y4 - (60 * (2 + D) + 48 * Bσ * (1 + D)) * σ * Q ≤
      d0 * sp + y0 * sp' + (d1 * sm + y1 * sm') := by
    have hysp : |y0 * sp'| ≤ 24 * Bσ * (1 + D) * σ * Q := by
      rw [abs_mul]
      have := mul_le_mul (hs0.trans hσ_le) hsp_prime_b (abs_nonneg sp') (by linarith only [hD])
      linarith only [this]
    have hysm : |y1 * sm'| ≤ 24 * Bσ * (1 + D) * σ * Q := by
      rw [abs_mul]
      have := mul_le_mul (hs1.trans hσ_le) hsm_prime_b (abs_nonneg sm') (by linarith only [hD])
      linarith only [this]
    linarith only [hd01, (abs_le.mp h1msig).1, (abs_le.mp hysp).1, (abs_le.mp hysm).1]
  have hquot_err : |auxNum y * den'| ≤ 30 * (1 + D) * Bσ * σ * Q * auxDen y := by
    rw [abs_mul]
    have h1 : |auxNum y| ≤ 15 * (1 + D) * auxDen y := by
      nlinarith only [hnum_b, hσ_le, hQ_nn, hden_eq, hD]
    have hm := mul_le_mul h1 hden_prime_b (abs_nonneg den') (by positivity)
    linarith only [hm]
  change sfSq y2 y3 y4 / auxDen y - 500 * (2 + D) ^ 2 * σ ≤ _
  rw [sub_le_iff_le_add]
  have hgoal_num : sfSq y2 y3 y4 * auxDen y ≤
      (d0 * sp + y0 * sp' + (d1 * sm + y1 * sm')) * auxDen y -
        auxNum y * den' + 500 * (2 + D) ^ 2 * σ * auxDen y ^ 2 := by
    have hQA : Q ≤ auxDen y := by linarith only [hden_eq]
    have hcoef :
        60 * (2 + D) + 48 * Bσ * (1 + D) + 30 * (1 + D) * Bσ ≤ 500 * (2 + D) ^ 2 := by
      nlinarith only [hD]
    have hmul1 := mul_le_mul_of_nonneg_right hnum_low hden_pos.le
    have h2 : (60 * (2 + D) + 48 * Bσ * (1 + D)) * σ * Q * auxDen y +
        30 * (1 + D) * Bσ * σ * Q * auxDen y ≤ 500 * (2 + D) ^ 2 * σ * auxDen y ^ 2 := by
      have hm1 := mul_le_mul hcoef hQA hQ_nn (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hσ_nn hden_pos.le)
      nlinarith only [hm2]
    linarith only [hmul1, h2, (abs_le.mp hquot_err).2]
  have hden2_pos : 0 < auxDen y ^ 2 := sq_pos_of_pos hden_pos
  have hdiv := (div_le_div_iff_of_pos_right hden2_pos).mpr hgoal_num
  have hsimp1 : sfSq y2 y3 y4 * auxDen y / auxDen y ^ 2 = sfSq y2 y3 y4 / auxDen y := by
    rw [sq, mul_div_mul_right _ _ hden_pos.ne']
  have hsimp2 : ((d0 * sp + y0 * sp' + (d1 * sm + y1 * sm')) * auxDen y -
        auxNum y * den' + 500 * (2 + D) ^ 2 * σ * auxDen y ^ 2) / auxDen y ^ 2 =
      ((d0 * sp + y0 * sp' + (d1 * sm + y1 * sm')) * auxDen y - auxNum y * den') /
        auxDen y ^ 2 + 500 * (2 + D) ^ 2 * σ := by
    rw [add_div, mul_div_cancel_right₀ _ hden2_pos.ne']
  rwa [hsimp1, hsimp2] at hdiv

/-- **Asymptotic decay `lim_{t → ∞} Δ(γ t) = 0`**: for any `v ∈ (0, 1)` and any
constrained 5D Misner solution `γ` on `[t₀, ∞)`, `delta5 (γ t) → 0` as `t → ∞`. -/
theorem tendsto_delta5_atTop_zero {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    Tendsto (fun t ↦ delta5 (γ t)) atTop (𝓝 0) := by
  classical
  have hanti := antitoneOn_delta5 hv.1.le (convex_Ici t₀) hγ.isODE5On
  let g : ℝ → ℝ := fun t ↦ delta5 (γ (max t t₀))
  have hg_anti : Antitone g := fun a b hab ↦
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right t₀ hab)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact delta5_nonneg _⟩
  let L : ℝ := ⨅ t, g t
  have hL_nn : 0 ≤ L := le_ciInf fun t ↦ delta5_nonneg _
  have h_tendsto : Tendsto (fun t ↦ delta5 (γ t)) atTop (𝓝 L) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (eventually_atTop.mpr ⟨t₀, fun t ht ↦ by dsimp [g]; rw [max_eq_left ht]⟩)
  suffices hL0 : L = 0 by rwa [hL0] at h_tendsto
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
  let D : ℝ := delta5 (γ t₀)
  have hD_nn : 0 ≤ D := delta5_nonneg _
  have hL_le : ∀ t ∈ Ici t₀, L ≤ delta5 (γ t) ∧ delta5 (γ t) ≤ D := fun t ht ↦
    ⟨(ciInf_le hg_bdd t).trans_eq (by dsimp [g]; rw [max_eq_left ht]),
     hanti (le_rfl : t₀ ∈ Ici t₀) ht ht⟩
  have hD_pos : 0 < D := lt_of_lt_of_le hL_pos (hL_le t₀ le_rfl).1
  let C_int : ℝ := Real.log (D / L) / (8 * v)
  have hint_bound : ∀ T ∈ Ici t₀, ∫ s in t₀..T, sigmaSq5 (γ s) ≤ C_int := fun T hT ↦ by
    have hexp := delta5_eq_mul_exp_of_isODE5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
      hγ.isODE5On T hT
    rw [intervalIntegral.integral_const_mul] at hexp
    have hle_exp : L / D ≤ Real.exp ((-8 * v) * ∫ τ in t₀..T, sigmaSq5 (γ τ)) := by
      rw [div_le_iff₀ hD_pos, mul_comm]; linarith [(hL_le T hT).1]
    have hlog := (Real.log_le_iff_le_exp (div_pos hL_pos hD_pos)).mpr hle_exp
    have hneg : -Real.log (L / D) = Real.log (D / L) := by rw [← Real.log_inv, inv_div]
    dsimp [C_int]; rw [le_div_iff₀ (by linarith [hv.1])]; linarith
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_sfSq_ratio_lower_bound D
  let C₃ : ℝ := 500 * (2 + D) ^ 2
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  let ε₀ : ℝ := min (1 / 2) ((c₀ / (2 * C₃)) ^ 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hc₀_pos (by positivity)))
  let C₅ : ℝ := (c₀ / 2 + C₃ * (1 + D)) / ε₀
  have hC₅_pos : 0 < C₅ := div_pos (by positivity) hε₀_pos
  have hpointwise : ∀ t ∈ Ici t₀, |auxH (γ t)| ≤ 15 * (1 + D) ∧
      ∃ h' : ℝ, HasDerivWithinAt (fun τ ↦ auxH (γ τ)) h' (Ici t₀) t ∧
        c₀ / 2 - C₅ * sigmaSq5 (γ t) ≤ h' := fun t ht ↦ by
    have hcon := (hγ t ht).2
    have hsigD : sigmaSq5 (γ t) ≤ 1 + D :=
      (sigmaSq5_le_one_add_delta5_of_constraint5 hcon).trans (by linarith [(hL_le t ht).2])
    obtain ⟨hb, h', hd, hlow⟩ := auxH_bound_and_deriv hv hD_nn (hγ t ht).1 hsigD
    refine ⟨hb, h', hd, ?_⟩
    rcases le_or_gt (sigmaSq5 (γ t)) ε₀ with hsmall | hlarge
    · have hsig_half : sigmaSq5 (γ t) ≤ 1 / 2 := hsmall.trans (min_le_left _ _)
      have hom_half : 1 / 2 ≤ omegaK5 (γ t) := by rw [constraint5_def] at hcon; linarith
      have hsf_c₀ := hc₀_le (γ t) hom_half (hL_le t ht).2
      have hsqrt_le : C₃ * Real.sqrt (sigmaSq5 (γ t)) ≤ c₀ / 2 := by
        have : Real.sqrt (sigmaSq5 (γ t)) ≤ c₀ / (2 * C₃) := by
          rw [← Real.sqrt_sq (div_pos hc₀_pos (by positivity)).le]
          exact Real.sqrt_le_sqrt (hsmall.trans (min_le_right _ _))
        calc C₃ * Real.sqrt (sigmaSq5 (γ t)) ≤ C₃ * (c₀ / (2 * C₃)) :=
              mul_le_mul_of_nonneg_left this hC₃_pos.le
          _ = c₀ / 2 := by field_simp [hC₃_pos.ne']
      have hC₅_nn : 0 ≤ C₅ * sigmaSq5 (γ t) := mul_nonneg hC₅_pos.le (sigmaSq5_nonneg _)
      dsimp [auxDen] at hlow; linarith
    · have hsf_nn : 0 ≤ sfSq (γ t 2) (γ t 3) (γ t 4) / auxDen (γ t) :=
        div_nonneg (by dsimp [sfSq]; positivity) (by dsimp [auxDen]; positivity)
      have hsqrt_D : Real.sqrt (sigmaSq5 (γ t)) ≤ 1 + D := by
        have : Real.sqrt (sigmaSq5 (γ t)) ^ 2 ≤ (1 + D) ^ 2 := by
          rw [Real.sq_sqrt (sigmaSq5_nonneg _)]; nlinarith
        nlinarith [Real.sqrt_nonneg (sigmaSq5 (γ t))]
      have hC₅_big : c₀ / 2 + C₃ * (1 + D) ≤ C₅ * sigmaSq5 (γ t) := by
        calc c₀ / 2 + C₃ * (1 + D) = C₅ * ε₀ := (div_mul_cancel₀ _ hε₀_pos.ne').symm
          _ ≤ C₅ * sigmaSq5 (γ t) := mul_le_mul_of_nonneg_left hlarge.le hC₅_pos.le
      nlinarith
  have hsig_cont : ContinuousOn (fun s ↦ sigmaSq5 (γ s)) (Ici t₀) :=
    continuousOn_sigmaSq5_of_isODE5On hγ.isODE5On
  let W : ℝ → ℝ := fun t ↦ auxH (γ t) - c₀ / 2 * (t - t₀) + C₅ * ∫ s in t₀..t, sigmaSq5 (γ s)
  have hW_cont : ContinuousOn W (Ici t₀) := by
    have hH_cont : ContinuousOn (fun t ↦ auxH (γ t)) (Ici t₀) := fun t ht ↦
      (hpointwise t ht).2.choose_spec.1.continuousWithinAt
    have hI_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, sigmaSq5 (γ s)) (Ici t₀) := fun t ht ↦ by
      have hu : uIcc t₀ (t + 1) = Icc t₀ (t + 1) := uIcc_of_le (by linarith [ht.out])
      have hint : IntervalIntegrable (fun s ↦ sigmaSq5 (γ s)) MeasureTheory.volume t₀ (t + 1) :=
        (hsig_cont.mono (by rw [hu]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hcont_u := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      have ht_mem : t ∈ uIcc t₀ (t + 1) := by rw [hu]; exact ⟨ht, by linarith⟩
      have hnhds : uIcc t₀ (t + 1) ∈ 𝓝[Ici t₀] t :=
        mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun s hs ↦ by
          rw [hu]; exact ⟨hs.2, hs.1.le⟩⟩
      exact (hcont_u t ht_mem).mono_of_mem_nhdsWithin hnhds
    exact (hH_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
      (continuousOn_const.mul hI_cont)
  have hW_deriv_int : ∀ t ∈ interior (Ici t₀),
      ∃ w' : ℝ, HasDerivWithinAt W w' (interior (Ici t₀)) t ∧ 0 ≤ w' := fun t ht ↦ by
    have hmem : t ∈ Ici t₀ := interior_subset ht
    obtain ⟨-, h', hdH, hlow⟩ := hpointwise t hmem
    have hnhds : Ici t₀ ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    have hint_at : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, sigmaSq5 (γ s)) (sigmaSq5 (γ t)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hsig_cont.mono (by rw [uIcc_of_le hmem]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hsig_cont.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t ht)
        (hsig_cont.continuousAt hnhds)
    have hd_lin :
        HasDerivWithinAt (fun τ ↦ c₀ / 2 * (τ - t₀)) (c₀ / 2) (interior (Ici t₀)) t :=
      (((hasDerivAt_id' t).sub_const t₀).const_mul (c₀ / 2)).hasDerivWithinAt.congr_deriv
        (mul_one _)
    exact ⟨h' - c₀ / 2 + C₅ * sigmaSq5 (γ t),
      ((hdH.mono interior_subset).sub hd_lin).add (hint_at.hasDerivWithinAt.const_mul C₅),
      by linarith⟩
  have hW_mono : MonotoneOn W (Ici t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hW_cont
      (f' := fun t ↦ if ht : t ∈ interior (Ici t₀) then (hW_deriv_int t ht).choose else 0)
      (fun t ht ↦ by
        split_ifs
        · exact (hW_deriv_int t ht).choose_spec.1
        · contradiction)
      (fun t ht ↦ by
        split_ifs
        · exact (hW_deriv_int t ht).choose_spec.2
        · contradiction)
  let M_H : ℝ := 15 * (1 + D)
  let B_tot : ℝ := 2 * M_H + C₅ * max C_int 0 + 1
  have hB_pos : 0 < B_tot := by dsimp [B_tot, M_H]; positivity
  let T : ℝ := t₀ + B_tot / (c₀ / 2)
  have hT_ge : t₀ ≤ T := le_add_of_nonneg_right (div_nonneg hB_pos.le (by positivity))
  have hWT := hW_mono (le_rfl : t₀ ∈ Ici t₀) hT_ge hT_ge
  have hWt₀ : W t₀ = auxH (γ t₀) := by simp [W]
  have hHT := (hpointwise T hT_ge).1; have hHt₀ := (hpointwise t₀ le_rfl).1
  have hintT : C₅ * ∫ s in t₀..T, sigmaSq5 (γ s) ≤ C₅ * max C_int 0 :=
    mul_le_mul_of_nonneg_left ((hint_bound T hT_ge).trans (le_max_left _ _)) hC₅_pos.le
  have hlin_T : c₀ / 2 * (T - t₀) = B_tot := by
    dsimp [T]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]
  dsimp [W] at hWT; linarith [abs_le.mp hHT, abs_le.mp hHt₀]

theorem tendsto_delta6_atTop_zero {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀)) :
    Tendsto (fun t ↦ delta6 (γ t)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    tendsto_delta5_atTop_zero hv (isSolution5On_comp_sixToMisner_of_isSolution6On hγ)

theorem delta5_eq_zero_of_mem_omegaLimitSet {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ ODE.omegaLimitSet γ) :
    delta5 y = 0 ∧ constraint5 y = 0 := by
  have hcon_closed : IsClosed {z : EuclideanSpace ℝ (Fin 5) | constraint5 z = 0} := by
    let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    have hsig : Continuous sigmaSq5 := ((c 0).pow 2).add ((c 1).pow 2)
    have hom : Continuous omegaK5 :=
      ((((((c 2).pow 2).add ((c 3).pow 2)).add ((c 4).pow 2)).sub
        (((c 2).const_mul 2).mul (c 3))).sub (((c 3).const_mul 2).mul (c 4))).sub
        (((c 4).const_mul 2).mul (c 2))
    exact isClosed_eq ((continuous_const.sub hsig).sub hom) continuous_const
  have hcon : constraint5 y = 0 :=
    ODE.omegaLimitSet_subset_of_isClosed hcon_closed (fun t ht ↦ (hγ t ht).2) hy
  have hdel_le : ∀ ε > 0, delta5 y ≤ ε := fun ε hε ↦ by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_delta5_atTop_zero hv hγ).eventually (Iic_mem_nhds hε))
    exact ODE.omegaLimitSet_subset_of_isClosed (isClosed_le continuous_delta5 continuous_const)
      (t₀ := T) (fun t ht ↦ hT t ht) hy
  exact ⟨le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hdel_le ε hε)
    (delta5_nonneg y), hcon⟩

theorem omegaLimitSet_subset_of_mem_bianchiIX5 {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIX5) :
    ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 ∪ BianchiVII0Five := by
  intro y hy
  obtain ⟨hdel, hcon⟩ := delta5_eq_zero_of_mem_omegaLimitSet hv hγ hy
  have hprod : y 2 * y 3 * y 4 = 0 := delta5_eq_zero_iff.mp hdel
  let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  have hsame : (0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4) ∨ (y 2 ≤ 0 ∧ y 3 ≤ 0 ∧ y 4 ≤ 0) := by
    rcases hm.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      exact ODE.omegaLimitSet_subset_of_isClosed
        ((isClosed_le continuous_const (c 2)).inter
          ((isClosed_le continuous_const (c 3)).inter (isClosed_le continuous_const (c 4))))
        (t₀ := t₀) (fun t ht ↦ by
          have hp := mem_bianchiIXPos5_of_isSolution5On (convex_Ici t₀)
            (le_rfl : t₀ ∈ Ici t₀) hγ ⟨hm.1, h1, h2, h3⟩ t ht
          exact ⟨hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) hy
    · right
      exact ODE.omegaLimitSet_subset_of_isClosed
        ((isClosed_le (c 2) continuous_const).inter
          ((isClosed_le (c 3) continuous_const).inter (isClosed_le (c 4) continuous_const)))
        (t₀ := t₀) (fun t ht ↦
          ⟨(n1_neg_of_isODE5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
              hγ.isODE5On h1 t ht).le,
           (n2_neg_of_isODE5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
              hγ.isODE5On h2 t ht).le,
           (n3_neg_of_isODE5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
              hγ.isODE5On h3 t ht).le⟩) hy
  have hpair_pos : ∀ {a b : ℝ}, ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) →
      a ≠ 0 → b ≠ 0 → 0 < a * b := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩) hne1 hne2
    · exact mul_pos (lt_of_le_of_ne ha hne1.symm) (lt_of_le_of_ne hb hne2.symm)
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne ha hne1) (lt_of_le_of_ne hb hne2)
  by_cases h2 : y 2 = 0 <;> by_cases h3 : y 3 = 0 <;> by_cases h4 : y 4 = 0
  · exact Or.inl (Or.inl ⟨hcon, h2, h3, h4⟩)
  · exact Or.inl (Or.inr ⟨hcon, Or.inr (Or.inr ⟨h2, h3, h4⟩)⟩)
  · exact Or.inl (Or.inr ⟨hcon, Or.inr (Or.inl ⟨h2, h3, h4⟩)⟩)
  · exact Or.inr ⟨hcon, Or.inl ⟨h2, hpair_pos (hsame.imp (fun h ↦ h.2) (fun h ↦ h.2)) h3 h4⟩⟩
  · exact Or.inl (Or.inr ⟨hcon, Or.inl ⟨h2, h3, h4⟩⟩)
  · exact Or.inr ⟨hcon, Or.inr (Or.inl ⟨h3,
      hpair_pos (hsame.imp (fun h ↦ ⟨h.2.2, h.1⟩) (fun h ↦ ⟨h.2.2, h.1⟩)) h4 h2⟩)⟩
  · exact Or.inr ⟨hcon, Or.inr (Or.inr ⟨h4,
      hpair_pos (hsame.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)) h2 h3⟩)⟩
  · exact absurd hprod (mul_ne_zero (mul_ne_zero h2 h3) h4)

/-- General `ω`-limit localization for any constrained 5D solution (in particular, Bianchi type
`VIII`): `ω(γ) ⊆ BianchiI5 ∪ BianchiII5 ∪ BianchiVI0Five ∪ BianchiVII0Five`. -/
theorem omegaLimitSet_subset_of_isSolution5On {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 ∪ BianchiVI0Five ∪ BianchiVII0Five := by
  intro y hy
  obtain ⟨hdel, hcon⟩ := delta5_eq_zero_of_mem_omegaLimitSet hv hγ hy
  have hprod : y 2 * y 3 * y 4 = 0 := delta5_eq_zero_iff.mp hdel
  by_cases h2 : y 2 = 0 <;> by_cases h3 : y 3 = 0 <;> by_cases h4 : y 4 = 0
  · exact Or.inl (Or.inl (Or.inl ⟨hcon, h2, h3, h4⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hcon, Or.inr (Or.inr ⟨h2, h3, h4⟩)⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hcon, Or.inr (Or.inl ⟨h2, h3, h4⟩)⟩))
  · rcases lt_or_gt_of_ne (mul_ne_zero h3 h4) with hlt | hgt
    · exact Or.inl (Or.inr ⟨hcon, Or.inl ⟨h2, hlt⟩⟩)
    · exact Or.inr ⟨hcon, Or.inl ⟨h2, hgt⟩⟩
  · exact Or.inl (Or.inl (Or.inr ⟨hcon, Or.inl ⟨h2, h3, h4⟩⟩))
  · rcases lt_or_gt_of_ne (mul_ne_zero h4 h2) with hlt | hgt
    · exact Or.inl (Or.inr ⟨hcon, Or.inr (Or.inl ⟨h3, hlt⟩)⟩)
    · exact Or.inr ⟨hcon, Or.inr (Or.inl ⟨h3, hgt⟩)⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero h2 h3) with hlt | hgt
    · exact Or.inl (Or.inr ⟨hcon, Or.inr (Or.inr ⟨h4, hlt⟩)⟩)
    · exact Or.inr ⟨hcon, Or.inr (Or.inr ⟨h4, hgt⟩)⟩
  · exact absurd hprod (mul_ne_zero (mul_ne_zero h2 h3) h4)

theorem liminf_omegaK5_nonneg {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    0 ≤ Filter.liminf (fun t ↦ omegaK5 (γ t)) atTop := by
  have hneg : Tendsto (fun t ↦ -delta5 (γ t)) atTop (𝓝 0) := by
    simpa using (tendsto_delta5_atTop_zero hv hγ).neg
  rw [← hneg.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall fun t ↦ neg_delta5_le_omegaK5 (γ t))
    hneg.isBoundedUnder_ge (Filter.isCoboundedUnder_ge_of_eventually_le atTop
      (eventually_atTop.mpr ⟨t₀, fun t ht ↦ omegaK5_le_one_of_constraint5 (hγ t ht).2⟩))

theorem limsup_omegaK5_le_one {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    Filter.limsup (fun t ↦ omegaK5 (γ t)) atTop ≤ 1 := by
  have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  rw [← hc.limsup_eq]
  refine Filter.limsup_le_limsup
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ omegaK5_le_one_of_constraint5 (hγ t ht).2⟩) ?_
    hc.isBoundedUnder_le
  exact Filter.isCoboundedUnder_le_of_eventually_le atTop
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ by
      change -delta5 (γ t₀) ≤ omegaK5 (γ t)
      have hdel := delta5_le_of_isODE5On hv.1.le (convex_Ici t₀) hγ.isODE5On
        (le_rfl : t₀ ∈ Ici t₀) ht ht
      linarith [neg_delta5_le_omegaK5 (γ t)]⟩)

theorem limsup_sigmaSq5_le_one {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    Filter.limsup (fun t ↦ sigmaSq5 (γ t)) atTop ≤ 1 := by
  have h1 : Tendsto (fun t ↦ 1 + delta5 (γ t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_delta5_atTop_zero hv hγ)
  rw [← h1.limsup_eq]
  exact Filter.limsup_le_limsup (eventually_atTop.mpr ⟨t₀, fun t ht ↦
      sigmaSq5_le_one_add_delta5_of_constraint5 (hγ t ht).2⟩)
    (Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun t ↦ sigmaSq5_nonneg (γ t))) h1.isBoundedUnder_le

theorem liminf_omegaK6_nonneg {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀)) :
    0 ≤ Filter.liminf (fun t ↦ omegaK6 (γ t)) atTop := by
  simpa [Function.comp_def] using
    liminf_omegaK5_nonneg hv (isSolution5On_comp_sixToMisner_of_isSolution6On hγ)

theorem limsup_omegaK6_le_one {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀)) :
    Filter.limsup (fun t ↦ omegaK6 (γ t)) atTop ≤ 1 := by
  simpa [Function.comp_def] using
    limsup_omegaK5_le_one hv (isSolution5On_comp_sixToMisner_of_isSolution6On hγ)

theorem limsup_sigmaSq6_le_one {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀)) :
    Filter.limsup (fun t ↦ sigmaSq6 (γ t)) atTop ≤ 1 := by
  have h5 := limsup_sigmaSq5_le_one hv (isSolution5On_comp_sixToMisner_of_isSolution6On hγ)
  have heq :
      (fun t ↦ sigmaSq5 ((sixToMisner ∘ γ) t)) =ᶠ[atTop] fun t ↦ sigmaSq6 (γ t) :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ sigmaSq5_sixToMisner (hγ t ht).2.2⟩
  rwa [Filter.limsup_congr heq] at h5

end AsymptoticDecay

end Papers.arxiv_2603_13104
