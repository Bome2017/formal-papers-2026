module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27491.Gamma
public import Papers.arxiv_2608_27491.RolleFourth

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Rational `artanh` Bounds and Positivity of the Auxiliary Function `H(u)`

This module formalizes Appendix A (`\label{sec:appendix}`) of Stanley Rabinowitz,
*The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`):

* `artanh_gt_pade` (`\label{lem:atanhbound}`): the `[5/4]` Padé rational lower bound
  `t * (945 - 735 * t ^ 2 + 64 * t ^ 4) / (15 * (63 - 70 * t ^ 2 + 15 * t ^ 4)) < artanh t`
  for `0 < t < 1`.
* `artanh_gt_trunc7` and `artanh_lt_trunc7`: the seventh-degree Taylor truncation lower and
  upper bounds for `artanh t` on `(0, 1)`.
* `auxH`: the one-variable auxiliary function
  `H(u) = Γ(1 - 2 * u ^ 2) + 2 * Γ(u) - 1 - 2 * κ * u * (1 - u)` on `[0, 1]`, together with its
  boundary and midpoint evaluations (`auxH_zero`, `auxH_one`, `auxH_half`, `deriv_auxH_half`),
  continuity on `[0, 1]`, and `C^∞` smoothness on `(0, 1)`.
* `iteratedDeriv_four_auxH_neg` (`\label{lem:H4}`): strict negativity `H⁽⁴⁾(u) < 0` on `(0, 1)`,
  proved by combining the closed-form fourth derivative away from `1 / √2` with the Padé bound on
  `(0, 1 / √2)`, the seventh-degree Taylor bounds on `(1 / √2, 1)`, and left-hand continuity at
  `1 / √2`.
* `auxH_nonneg` and `auxH_eq_zero_iff` (`\label{lem:H}`): nonnegativity `0 ≤ H(u)` on `(0, 1)`
  with equality if and only if `u = 1 / 2`, deduced from `rolle_fourth_deriv_nonneg` and
  `rolle_fourth_deriv_eq_zero_iff`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2608_27491

open Filter Set
open scoped Topology

/-! ### Rational and Taylor Truncation Bounds for `artanh` -/

private lemma padeDen_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 63 - 70 * t ^ 2 + 15 * t ^ 4 := by
  have hfac :
      63 - 70 * t ^ 2 + 15 * t ^ 4 =
        8 + 40 * (1 - t ^ 2) + 15 * (1 - t ^ 2) ^ 2 := by ring
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [hfac]
  positivity

/-- The `[5/4]` Padé rational lower bound for `artanh t` on `(0, 1)`. -/
theorem artanh_gt_pade {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * (945 - 735 * t ^ 2 + 64 * t ^ 4) / (15 * (63 - 70 * t ^ 2 + 15 * t ^ 4)) <
      Real.artanh t := by
  let f : ℝ → ℝ := fun x =>
    Real.artanh x -
      x * (945 - 735 * x ^ 2 + 64 * x ^ 4) / (15 * (63 - 70 * x ^ 2 + 15 * x ^ 4))
  have hf0 : f 0 = 0 := by simp [f]
  have hden_ne : ∀ x ∈ Ico (0 : ℝ) 1, 15 * (63 - 70 * x ^ 2 + 15 * x ^ 4) ≠ 0 := fun x hx =>
    mul_ne_zero (by norm_num) (padeDen_pos hx.1 hx.2.le).ne'
  have hrat_cont :
      ContinuousOn
        (fun x : ℝ =>
          x * (945 - 735 * x ^ 2 + 64 * x ^ 4) / (15 * (63 - 70 * x ^ 2 + 15 * x ^ 4)))
        (Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne
  have hf_cont : ContinuousOn f (Ico (0 : ℝ) 1) :=
    (Real.continuousOn_artanh.mono (Ico_subset_Ioo_left (by norm_num))).sub hrat_cont
  have hf_deriv_pos : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv f x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hden : 63 - 70 * x ^ 2 + 15 * x ^ 4 ≠ 0 :=
      (padeDen_pos hx.1.le hx.2.le).ne'
    have hnum :
        HasDerivAt (fun y : ℝ => y * (945 - 735 * y ^ 2 + 64 * y ^ 4))
          (945 - 2205 * x ^ 2 + 320 * x ^ 4) x := by
      have hp :
          HasDerivAt (fun y : ℝ => 945 - 735 * y ^ 2 + 64 * y ^ 4)
            (-1470 * x + 256 * x ^ 3) x :=
        ((((hasDerivAt_pow 2 x).const_mul 735).const_sub 945).add
          ((hasDerivAt_pow 4 x).const_mul 64)).congr_deriv (by ring)
      refine ((hasDerivAt_id x).mul hp).congr_deriv ?_
      dsimp only [id_eq]
      ring
    have hq :
        HasDerivAt (fun y : ℝ => 15 * (63 - 70 * y ^ 2 + 15 * y ^ 4))
          (15 * (-140 * x + 60 * x ^ 3)) x :=
      (((((hasDerivAt_pow 2 x).const_mul 70).const_sub 63).add
        ((hasDerivAt_pow 4 x).const_mul 15)).const_mul 15).congr_deriv (by ring)
    have hq_ne : 15 * (63 - 70 * x ^ 2 + 15 * x ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hden
    have hd :
        HasDerivAt f (64 * x ^ 10 / ((1 - x ^ 2) * (63 - 70 * x ^ 2 + 15 * x ^ 4) ^ 2)) x := by
      refine ((Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩).sub
        (hnum.div hq hq_ne)).congr_deriv ?_
      have hq2 : (15 * (63 - 70 * x ^ 2 + 15 * x ^ 4)) ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
      have hrhs_ne : (1 - x ^ 2) * (63 - 70 * x ^ 2 + 15 * x ^ 4) ^ 2 ≠ 0 :=
        mul_ne_zero h1x2 (pow_ne_zero 2 hden)
      rw [inv_eq_one_div, div_sub_div _ _ h1x2 hq2, div_eq_div_iff (mul_ne_zero h1x2 hq2) hrhs_ne]
      ring
    rw [hd.deriv]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden_pos : 0 < 63 - 70 * x ^ 2 + 15 * x ^ 4 := padeDen_pos hx.1.le hx.2.le
    have hx10 : 0 < x ^ 10 := pow_pos hx.1 10
    positivity
  have hmono : StrictMonoOn f (Ico (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hf_cont hf_deriv_pos
  have hlt : f 0 < f t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hf0] at hlt
  dsimp only [f] at hlt
  linarith

/-- Seventh-degree Taylor truncation lower bound for `artanh t` on `(0, 1)`. -/
theorem artanh_gt_trunc7 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 < Real.artanh t := by
  let g : ℝ → ℝ := fun x => Real.artanh x - (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (Ico (0 : ℝ) 1) :=
    (Real.continuousOn_artanh.mono (Ico_subset_Ioo_left (by norm_num))).sub (by fun_prop)
  have hg_deriv_pos : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv g x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hpoly :
        HasDerivAt (fun y : ℝ => y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)
          (1 + x ^ 2 + x ^ 4 + x ^ 6) x := by
      have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x :=
        ((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by ring)
      have hp7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (x ^ 6) x :=
        ((hasDerivAt_pow 7 x).div_const 7).congr_deriv (by ring)
      exact (((hasDerivAt_id x).add hp3).add hp5).add hp7
    have hd : HasDerivAt g (x ^ 8 / (1 - x ^ 2)) x := by
      refine ((Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩).sub hpoly).congr_deriv ?_
      field_simp [h1x2]
      ring
    rw [hd.deriv]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx8 : 0 < x ^ 8 := pow_pos hx.1 8
    positivity
  have hmono : StrictMonoOn g (Ico (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont hg_deriv_pos
  have hlt : g 0 < g t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hg0] at hlt
  dsimp only [g] at hlt
  linarith

/-- Seventh-degree geometric-tail upper bound for `artanh t` on `(0, 1)`. -/
theorem artanh_lt_trunc7 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.artanh t < t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2)) := by
  let h : ℝ → ℝ := fun x =>
    x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2)) - Real.artanh x
  have hh0 : h 0 = 0 := by simp [h]
  have hden_ne : ∀ x ∈ Ico (0 : ℝ) 1, 7 * (1 - x ^ 2) ≠ 0 := fun x hx =>
    mul_ne_zero (by norm_num) (by nlinarith [hx.1, hx.2] : (0 : ℝ) < 1 - x ^ 2).ne'
  have htail_cont : ContinuousOn (fun x : ℝ => x ^ 7 / (7 * (1 - x ^ 2))) (Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne
  have hh_cont : ContinuousOn h (Ico (0 : ℝ) 1) :=
    (ContinuousOn.add (by fun_prop) htail_cont).sub
      (Real.continuousOn_artanh.mono (Ico_subset_Ioo_left (by norm_num)))
  have hh_deriv_pos : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv h x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x :=
      ((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by ring)
    have hq7 :
        HasDerivAt (fun y : ℝ => y ^ 7 / (7 * (1 - y ^ 2)))
          ((7 * x ^ 6 * (7 * (1 - x ^ 2)) - x ^ 7 * (-14 * x)) / (7 * (1 - x ^ 2)) ^ 2) x := by
      have hd7 : HasDerivAt (fun y : ℝ => y ^ 7) (7 * x ^ 6) x :=
        (hasDerivAt_pow 7 x).congr_deriv (by norm_num)
      have hden7 : HasDerivAt (fun y : ℝ => 7 * (1 - y ^ 2)) (-14 * x) x :=
        ((((hasDerivAt_pow 2 x).const_sub 1).const_mul 7)).congr_deriv (by ring)
      exact hd7.div hden7 (mul_ne_zero (by norm_num) h1x2)
    have hd : HasDerivAt h (2 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)) x := by
      refine (((((hasDerivAt_id x).add hp3).add hp5).add hq7).sub
        (Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩)).congr_deriv ?_
      field_simp [h1x2]
      ring
    rw [hd.deriv]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx8 : 0 < x ^ 8 := pow_pos hx.1 8
    positivity
  have hmono : StrictMonoOn h (Ico (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hh_cont hh_deriv_pos
  have hlt : h 0 < h t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hh0] at hlt
  dsimp only [h] at hlt
  linarith

/-! ### The Auxiliary Function `H(u)` and Its Basic Properties -/

/-- The auxiliary function `H(u) = Γ(1 - 2 * u ^ 2) + 2 * Γ(u) - 1 - 2 * κ * u * (1 - u)`
on `[0, 1]`. -/
noncomputable def auxH (u : ℝ) : ℝ :=
  gamma (1 - 2 * u ^ 2) + 2 * gamma u - 1 - 2 * kappa * u * (1 - u)

/-- Definitional unfolding of `auxH`. -/
theorem auxH_def (u : ℝ) :
    auxH u = gamma (1 - 2 * u ^ 2) + 2 * gamma u - 1 - 2 * kappa * u * (1 - u) :=
  rfl

/-- `auxH` vanishes at `0`. -/
@[simp]
theorem auxH_zero : auxH 0 = 0 := by
  simp [auxH_def]

/-- `auxH` vanishes at `1`. -/
@[simp]
theorem auxH_one : auxH 1 = 0 := by
  have h1 : (1 : ℝ) - 2 * (1 : ℝ) ^ 2 = -1 := by norm_num
  rw [auxH_def, h1, gamma_neg_one, gamma_one]
  ring

/-- `auxH` vanishes at the midpoint `1 / 2`. -/
theorem auxH_half : auxH (1 / 2 : ℝ) = 0 := by
  have h1 : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [auxH_def, h1, gamma_half, kappa_def]
  ring

/-- `auxH` is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_auxH_Icc : ContinuousOn auxH (Icc (0 : ℝ) 1) := by
  have hmap1 : MapsTo (fun u : ℝ => 1 - 2 * u ^ 2) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1]⟩
  have hmap2 : MapsTo (fun u : ℝ => u) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun u hu =>
    ⟨by linarith [hu.1], hu.2⟩
  refine (((continuousOn_gamma_Icc.comp (by fun_prop) hmap1).add
    ((continuousOn_gamma_Icc.comp continuousOn_id hmap2).const_mul 2)).sub
      continuousOn_const).sub ?_
  fun_prop

/-- `auxH` is infinitely differentiable (`C^∞`) on `(0, 1)`. -/
theorem contDiffOn_auxH_Ioo : ContDiffOn ℝ ⊤ auxH (Ioo (0 : ℝ) 1) := by
  have hmap1 : MapsTo (fun u : ℝ => 1 - 2 * u ^ 2) (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1]⟩
  have hmap2 : MapsTo (fun u : ℝ => u) (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) := fun u hu =>
    ⟨by linarith [hu.1], hu.2⟩
  have hpoly1 : ContDiffOn ℝ ⊤ (fun u : ℝ => 1 - 2 * u ^ 2) (Ioo (0 : ℝ) 1) := by fun_prop
  have hpoly2 : ContDiffOn ℝ ⊤ (fun u : ℝ => 2 * kappa * u * (1 - u)) (Ioo (0 : ℝ) 1) := by fun_prop
  have hg1 : ContDiffOn ℝ ⊤ gamma (Ioo (0 : ℝ) 1) :=
    contDiffOn_gamma_Ioo.comp contDiffOn_id hmap2
  exact (((contDiffOn_gamma_Ioo.comp hpoly1 hmap1).add (contDiffOn_const.mul hg1)).sub
    contDiffOn_const).sub hpoly2

/-- The first derivative of `auxH` vanishes at `1 / 2`. -/
theorem deriv_auxH_half : deriv auxH (1 / 2 : ℝ) = 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨by norm_num, by norm_num⟩
  have hmem' : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 2 ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨by norm_num, by norm_num⟩
  have ha : HasDerivAt (fun u : ℝ => 1 - 2 * u ^ 2) (-2) (1 / 2 : ℝ) :=
    (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h1 :
      HasDerivAt (fun u : ℝ => gamma (1 - 2 * u ^ 2))
        ((2 * (Real.artanh (1 / 2 : ℝ) - 1 / 2) / (1 / 2 : ℝ) ^ 3) * (-2)) (1 / 2 : ℝ) := by
    have hc : HasDerivAt (gamma ∘ fun u : ℝ => 1 - 2 * u ^ 2)
        ((2 * (Real.artanh (1 - 2 * (1 / 2 : ℝ) ^ 2) - (1 - 2 * (1 / 2 : ℝ) ^ 2)) /
          (1 - 2 * (1 / 2 : ℝ) ^ 2) ^ 3) * (-2)) (1 / 2 : ℝ) :=
      (hasDerivAt_gamma hmem').comp (1 / 2 : ℝ) ha
    have heq : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rw [heq] at hc
    exact hc
  have h2 :
      HasDerivAt (fun u : ℝ => 2 * gamma u)
        (2 * (2 * (Real.artanh (1 / 2 : ℝ) - 1 / 2) / (1 / 2 : ℝ) ^ 3)) (1 / 2 : ℝ) :=
    (hasDerivAt_gamma hmem).const_mul 2
  have h3 : HasDerivAt (fun u : ℝ => 2 * kappa * u * (1 - u)) 0 (1 / 2 : ℝ) := by
    have hq := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * kappa)).mul
      ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
    refine hq.congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hd : HasDerivAt auxH 0 (1 / 2 : ℝ) :=
    (((h1.add h2).sub_const 1).sub h3).congr_deriv (by ring)
  exact hd.deriv

/-! ### Closed-Form Fourth Derivative of `H(u)` Away from `1 / √2` -/

private noncomputable def gD1 (t : ℝ) : ℝ :=
  2 * (Real.artanh t - t) / t ^ 3

private noncomputable def gD2 (t : ℝ) : ℝ :=
  2 * (3 - 2 * t ^ 2) / (t ^ 3 * (1 - t ^ 2)) - 6 / t ^ 4 * Real.artanh t

private noncomputable def gD3 (t : ℝ) : ℝ :=
  24 / t ^ 5 * Real.artanh t - 4 * (3 * t ^ 4 - 10 * t ^ 2 + 6) / (t ^ 4 * (1 - t ^ 2) ^ 2)

private noncomputable def gD4 (t : ℝ) : ℝ :=
  8 * (15 - 40 * t ^ 2 + 33 * t ^ 4 - 6 * t ^ 6) / (t ^ 5 * (1 - t ^ 2) ^ 3) -
    120 / t ^ 6 * Real.artanh t

private lemma hasDerivAt_gD1 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gD1 (gD2 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hnum : HasDerivAt (fun x : ℝ => 2 * (Real.artanh x - x)) (2 * ((1 - t ^ 2)⁻¹ - 1)) t :=
    ((Real.hasDerivAt_artanh ht.1).sub (hasDerivAt_id t)).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t :=
    (hasDerivAt_pow 3 t).congr_deriv (by ring)
  refine (hnum.div hden (pow_ne_zero 3 ht0)).congr_deriv ?_
  dsimp [gD2]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gD2 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gD2 (gD3 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hnum1 : HasDerivAt (fun x : ℝ => 2 * (3 - 2 * x ^ 2)) (-8 * t) t :=
    ((((hasDerivAt_pow 2 t).const_mul 2).const_sub 3).const_mul 2).congr_deriv (by ring)
  have hden1 :
      HasDerivAt (fun x : ℝ => x ^ 3 * (1 - x ^ 2))
        (3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (-2 * t)) t :=
    ((hasDerivAt_pow 3 t).congr_deriv (by ring)).mul
      (((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring))
  have h1 := hnum1.div hden1 (mul_ne_zero (pow_ne_zero 3 ht0) h1t2)
  have h2a := (hasDerivAt_const t (6 : ℝ)).div (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht0)
  refine (h1.sub (h2a.mul (Real.hasDerivAt_artanh ht.1))).congr_deriv ?_
  dsimp [gD3]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gD3 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gD3 (gD4 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have h1a := (hasDerivAt_const t (24 : ℝ)).div (hasDerivAt_pow 5 t) (pow_ne_zero 5 ht0)
  have hnum2 :
      HasDerivAt (fun x : ℝ => 4 * (3 * x ^ 4 - 10 * x ^ 2 + 6))
        (4 * (12 * t ^ 3 - 20 * t)) t :=
    ((((((hasDerivAt_pow 4 t).const_mul 3).sub
      ((hasDerivAt_pow 2 t).const_mul 10)).add_const 6).const_mul 4)).congr_deriv (by ring)
  have hb0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
  have hb : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-2 * t)) t := by
    have hmul : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ 2))
        ((-2 * t) * (1 - t ^ 2) + (1 - t ^ 2) * (-2 * t)) t := hb0.mul hb0
    simpa only [← sq] using hmul.congr_deriv (by ring)
  have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t :=
    (hasDerivAt_pow 4 t).congr_deriv (by norm_num)
  have h2 := hnum2.div (hp4.mul hb) (mul_ne_zero (pow_ne_zero 4 ht0) (pow_ne_zero 2 h1t2))
  refine ((h1a.mul (Real.hasDerivAt_artanh ht.1)).sub h2).congr_deriv ?_
  dsimp [gD4]
  field_simp [ht0, h1t2]
  ring

private lemma one_sub_two_sq_mem_Ioo_ne {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    1 - 2 * u ^ 2 ∈ Ioo (-1 : ℝ) 1 \ {0} := by
  refine ⟨⟨by nlinarith [hu.1.1, hu.1.2], by nlinarith [hu.1.1]⟩, fun h => hu.2 ?_⟩
  rw [mem_singleton_iff] at h
  have hsq : u ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    have h2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · have hrt : 0 < 1 / Real.sqrt 2 := by positivity
    linarith [hu.1.1]

private noncomputable def auxHD1 (u : ℝ) : ℝ :=
  -4 * u * gD1 (1 - 2 * u ^ 2) + 2 * gD1 u - 2 * kappa * (1 - 2 * u)

private noncomputable def auxHD2 (u : ℝ) : ℝ :=
  -4 * gD1 (1 - 2 * u ^ 2) + 16 * u ^ 2 * gD2 (1 - 2 * u ^ 2) + 2 * gD2 u + 4 * kappa

private noncomputable def auxHD3 (u : ℝ) : ℝ :=
  48 * u * gD2 (1 - 2 * u ^ 2) - 64 * u ^ 3 * gD3 (1 - 2 * u ^ 2) + 2 * gD3 u

private noncomputable def auxHD4 (u : ℝ) : ℝ :=
  48 * gD2 (1 - 2 * u ^ 2) - 384 * u ^ 2 * gD3 (1 - 2 * u ^ 2) +
    256 * u ^ 4 * gD4 (1 - 2 * u ^ 2) + 2 * gD4 u

private lemma hasDerivAt_auxH_of_ne {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    HasDerivAt auxH (auxHD1 u) u := by
  have hu_mem : u ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨by linarith [hu.1.1], hu.1.2⟩, hu.1.1.ne'⟩
  have ha_mem := one_sub_two_sq_mem_Ioo_ne hu
  have ha : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ => gamma (1 - 2 * x ^ 2)) (-4 * u * gD1 (1 - 2 * u ^ 2)) u := by
    change HasDerivAt (gamma ∘ fun x : ℝ => 1 - 2 * x ^ 2) _ u
    exact ((hasDerivAt_gamma ha_mem).comp u ha).congr_deriv (by dsimp [gD1]; ring)
  have h2 : HasDerivAt (fun x : ℝ => 2 * gamma x) (2 * gD1 u) u :=
    (hasDerivAt_gamma hu_mem).const_mul 2
  have h3 : HasDerivAt (fun x : ℝ => 2 * kappa * x * (1 - x)) (2 * kappa * (1 - 2 * u)) u := by
    have hq := ((hasDerivAt_id u).const_mul (2 * kappa)).mul ((hasDerivAt_id u).const_sub 1)
    refine hq.congr_deriv ?_
    dsimp only [id_eq]
    ring
  refine (((h1.add h2).sub_const 1).sub h3).congr_deriv ?_
  dsimp [auxHD1]

private lemma hasDerivAt_auxHD1 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    HasDerivAt auxHD1 (auxHD2 u) u := by
  have hu_mem : u ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨by linarith [hu.1.1], hu.1.2⟩, hu.1.1.ne'⟩
  have ha_mem := one_sub_two_sq_mem_Ioo_ne hu
  have ha : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h1a : HasDerivAt (fun x : ℝ => -4 * x) (-4) u :=
    ((hasDerivAt_id u).const_mul (-4)).congr_deriv (by ring)
  have h1b : HasDerivAt (fun x : ℝ => gD1 (1 - 2 * x ^ 2)) (gD2 (1 - 2 * u ^ 2) * (-4 * u)) u := by
    change HasDerivAt (gD1 ∘ fun x : ℝ => 1 - 2 * x ^ 2) _ u
    exact (hasDerivAt_gD1 ha_mem).comp u ha
  have h2 : HasDerivAt (fun x : ℝ => 2 * gD1 x) (2 * gD2 u) u := (hasDerivAt_gD1 hu_mem).const_mul 2
  have h3 : HasDerivAt (fun x : ℝ => 2 * kappa * (1 - 2 * x)) (-4 * kappa) u :=
    ((((hasDerivAt_id u).const_mul 2).const_sub 1).const_mul (2 * kappa)).congr_deriv (by ring)
  refine (((h1a.mul h1b).add h2).sub h3).congr_deriv ?_
  dsimp [auxHD2]
  ring

private lemma hasDerivAt_auxHD2 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    HasDerivAt auxHD2 (auxHD3 u) u := by
  have hu_mem : u ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨by linarith [hu.1.1], hu.1.2⟩, hu.1.1.ne'⟩
  have ha_mem := one_sub_two_sq_mem_Ioo_ne hu
  have ha : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h1 :
      HasDerivAt (fun x : ℝ => -4 * gD1 (1 - 2 * x ^ 2))
        (-4 * (gD2 (1 - 2 * u ^ 2) * (-4 * u))) u := by
    change HasDerivAt (fun x : ℝ => -4 * (gD1 ∘ fun y : ℝ => 1 - 2 * y ^ 2) x) _ u
    exact ((hasDerivAt_gD1 ha_mem).comp u ha).const_mul (-4)
  have h2a : HasDerivAt (fun x : ℝ => 16 * x ^ 2) (32 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul 16).congr_deriv (by ring)
  have h2b : HasDerivAt (fun x : ℝ => gD2 (1 - 2 * x ^ 2)) (gD3 (1 - 2 * u ^ 2) * (-4 * u)) u := by
    change HasDerivAt (gD2 ∘ fun x : ℝ => 1 - 2 * x ^ 2) _ u
    exact (hasDerivAt_gD2 ha_mem).comp u ha
  have h3 : HasDerivAt (fun x : ℝ => 2 * gD2 x) (2 * gD3 u) u := (hasDerivAt_gD2 hu_mem).const_mul 2
  refine (((h1.add (h2a.mul h2b)).add h3).add_const (4 * kappa)).congr_deriv ?_
  dsimp [auxHD3]
  ring

private lemma hasDerivAt_auxHD3 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    HasDerivAt auxHD3 (auxHD4 u) u := by
  have hu_mem : u ∈ Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨by linarith [hu.1.1], hu.1.2⟩, hu.1.1.ne'⟩
  have ha_mem := one_sub_two_sq_mem_Ioo_ne hu
  have ha : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * u) u :=
    (((hasDerivAt_pow 2 u).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h1a : HasDerivAt (fun x : ℝ => 48 * x) 48 u :=
    ((hasDerivAt_id u).const_mul 48).congr_deriv (by ring)
  have h1b : HasDerivAt (fun x : ℝ => gD2 (1 - 2 * x ^ 2)) (gD3 (1 - 2 * u ^ 2) * (-4 * u)) u := by
    change HasDerivAt (gD2 ∘ fun x : ℝ => 1 - 2 * x ^ 2) _ u
    exact (hasDerivAt_gD2 ha_mem).comp u ha
  have h2a : HasDerivAt (fun x : ℝ => 64 * x ^ 3) (192 * u ^ 2) u :=
    ((hasDerivAt_pow 3 u).const_mul 64).congr_deriv (by ring)
  have h2b : HasDerivAt (fun x : ℝ => gD3 (1 - 2 * x ^ 2)) (gD4 (1 - 2 * u ^ 2) * (-4 * u)) u := by
    change HasDerivAt (gD3 ∘ fun x : ℝ => 1 - 2 * x ^ 2) _ u
    exact (hasDerivAt_gD3 ha_mem).comp u ha
  have h3 : HasDerivAt (fun x : ℝ => 2 * gD3 x) (2 * gD4 u) u := (hasDerivAt_gD3 hu_mem).const_mul 2
  refine (((h1a.mul h1b).sub (h2a.mul h2b)).add h3).congr_deriv ?_
  dsimp [auxHD4]
  ring

private noncomputable def polyN16 (u : ℝ) : ℝ :=
  384 * u ^ 16 - 480 * u ^ 15 - 3072 * u ^ 14 + 960 * u ^ 13 + 8800 * u ^ 12 +
    564 * u ^ 11 - 13120 * u ^ 10 - 1884 * u ^ 9 + 11560 * u ^ 8 + 743 * u ^ 7 -
    6272 * u ^ 6 + 106 * u ^ 5 + 2066 * u ^ 4 - u ^ 3 - 380 * u ^ 2 + 30

private lemma iteratedDeriv_four_auxH_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) :
    iteratedDeriv 4 auxH u =
      8 * polyN16 u / (u ^ 5 * (u - 1) ^ 3 * (u + 1) ^ 3 * (2 * u ^ 2 - 1) ^ 5) -
        240 / u ^ 6 * Real.artanh u -
        96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          Real.artanh (1 - 2 * u ^ 2) := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) := isOpen_Ioo.sdiff isClosed_singleton
  have ev {f f' : ℝ → ℝ} (hf : ∀ {x}, x ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2} → HasDerivAt f (f' x) x)
      {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1 \ {1 / Real.sqrt 2}) : deriv f =ᶠ[𝓝 x] f' := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (hf hy).deriv
  have h4 : iteratedDeriv 4 auxH u = auxHD4 u := by
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq 3 (ev hasDerivAt_auxH_of_ne hu),
      iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq 2 (ev hasDerivAt_auxHD1 hu),
      iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq 1 (ev hasDerivAt_auxHD2 hu),
      iteratedDeriv_one]
    exact (hasDerivAt_auxHD3 hu).deriv
  rw [h4]
  have hu0 : u ≠ 0 := hu.1.1.ne'
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.1.2.ne
  have hup1 : u + 1 ≠ 0 := by linarith [hu.1.1]
  have ha0 : 1 - 2 * u ^ 2 ≠ 0 := (one_sub_two_sq_mem_Ioo_ne hu).2
  have hb0 : 2 * u ^ 2 - 1 ≠ 0 := fun h => ha0 (by linarith)
  have h1u2 : 1 - u ^ 2 ≠ 0 := (by nlinarith [hu.1.1, hu.1.2] : (0 : ℝ) < 1 - u ^ 2).ne'
  have h1a2 : 1 - (1 - 2 * u ^ 2) ^ 2 ≠ 0 := by
    have := (one_sub_two_sq_mem_Ioo_ne hu).1
    exact (by nlinarith [this.1, this.2] : (0 : ℝ) < 1 - (1 - 2 * u ^ 2) ^ 2).ne'
  dsimp [auxHD4, gD2, gD3, gD4, polyN16]
  field_simp [hu0, hum1, hup1, ha0, hb0, h1u2, h1a2]
  ring

/-! ### Negativity of `H⁽⁴⁾(u)` on `(0, 1)` (`\label{lem:H4}`) -/

private noncomputable def denomD1 (u : ℝ) : ℝ :=
  (15 * u ^ 4 - 70 * u ^ 2 + 63) * (30 * u ^ 8 - 60 * u ^ 6 + 10 * u ^ 4 + 20 * u ^ 2 + 1)

private noncomputable def polyP15 (u : ℝ) : ℝ :=
  7800 * u ^ 15 - 150 * u ^ 14 - 12000 * u ^ 13 - 12515 * u ^ 12 -
    20800 * u ^ 11 + 78035 * u ^ 10 + 38800 * u ^ 9 - 138383 * u ^ 8 -
    2740 * u ^ 7 + 88504 * u ^ 6 - 10680 * u ^ 5 - 17089 * u ^ 4 -
    540 * u ^ 3 + 1603 * u ^ 2 + 315

private noncomputable def polyP10 (u : ℝ) : ℝ :=
  840 * u ^ 10 - 75 * u ^ 9 - 1596 * u ^ 8 + 120 * u ^ 7 + 928 * u ^ 6 -
    85 * u ^ 5 + 102 * u ^ 4 - 30 * u ^ 3 - 174 * u ^ 2 + 40

private lemma polyP15_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < polyP15 u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  set y : ℝ := u / (1 - u)
  have hy : 0 < y := div_pos hu0 h1u
  have hy1 : 0 < 1 + y := by linarith
  have huy : u = y / (1 + y) := by
    dsimp [y]
    field_simp [h1u.ne']
    ring
  have hid :
      (1 + y) ^ 15 * polyP15 u =
        315 + 4725 * y + 34678 * y ^ 2 + 163624 * y ^ 3 + 531440 * y ^ 4 +
          1170104 * y ^ 5 + 1645729 * y ^ 6 + 1316297 * y ^ 7 + 454964 * y ^ 8 +
          118180 * y ^ 9 + 397704 * y ^ 10 + 494324 * y ^ 11 + 279824 * y ^ 12 +
          93360 * y ^ 13 + 8320 * y ^ 14 + 160 * y ^ 15 := by
    rw [huy]
    dsimp [polyP15]
    field_simp [hy1.ne']
    ring
  have hpos : 0 < (1 + y) ^ 15 * polyP15 u := by
    rw [hid]
    positivity
  exact pos_of_mul_pos_right hpos (pow_nonneg hy1.le 15)

private lemma denomD1_pos {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ^ 2 ≤ 1 / 2) : 0 < denomD1 u := by
  have hu1 : u ≤ 1 := by nlinarith
  have ha0 : 0 ≤ 1 - 2 * u ^ 2 := by linarith
  have ha1 : 1 - 2 * u ^ 2 ≤ 1 := by nlinarith
  have hf1 : 0 < 15 * u ^ 4 - 70 * u ^ 2 + 63 := by
    have := padeDen_pos hu0 hu1
    linarith
  have hf2 : 0 < 30 * u ^ 8 - 60 * u ^ 6 + 10 * u ^ 4 + 20 * u ^ 2 + 1 := by
    have h := padeDen_pos ha0 ha1
    have hid :
        30 * u ^ 8 - 60 * u ^ 6 + 10 * u ^ 4 + 20 * u ^ 2 + 1 =
          (1 / 8) * (63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4) := by ring
    rw [hid]
    positivity
  exact mul_pos hf1 hf2

private lemma case1_bound_neg {u : ℝ} (hu0 : 0 < u) (hu2 : u ^ 2 ≤ 1 / 2) :
    8 * polyP15 u / (5 * u ^ 2 * (u ^ 2 - 1) ^ 3 * denomD1 u) < 0 := by
  have hu1 : u < 1 := by nlinarith
  have hnum : 0 < 8 * polyP15 u := mul_pos (by norm_num) (polyP15_pos hu0 hu1)
  have hu2_neg : u ^ 2 - 1 < 0 := by linarith
  have hden : 5 * u ^ 2 * (u ^ 2 - 1) ^ 3 * denomD1 u < 0 := by
    have h1 : 0 < 5 * u ^ 2 := by positivity
    have h2 : (u ^ 2 - 1) ^ 3 < 0 := Odd.pow_neg (by decide) hu2_neg
    have h3 : 0 < denomD1 u := denomD1_pos hu0.le hu2
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
  exact div_neg_of_pos_of_neg hnum hden

private lemma iteratedDeriv_four_auxH_le_case1 {u : ℝ} (hu0 : 0 < u) (hu_lt : u < 1 / Real.sqrt 2) :
    iteratedDeriv 4 auxH u ≤ 8 * polyP15 u / (5 * u ^ 2 * (u ^ 2 - 1) ^ 3 * denomD1 u) := by
  have hu2 : u ^ 2 < 1 / 2 := by
    have hrt : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hu1 : u < 1 := by nlinarith
  have ha0 : 0 < 1 - 2 * u ^ 2 := by linarith
  have ha1 : 1 - 2 * u ^ 2 < 1 := by nlinarith
  have hb1 : Real.artanh u ≥
      u * (945 - 735 * u ^ 2 + 64 * u ^ 4) / (15 * (63 - 70 * u ^ 2 + 15 * u ^ 4)) :=
    (artanh_gt_pade hu0 hu1).le
  have hb2 : Real.artanh (1 - 2 * u ^ 2) ≥
      (1 - 2 * u ^ 2) * (945 - 735 * (1 - 2 * u ^ 2) ^ 2 + 64 * (1 - 2 * u ^ 2) ^ 4) /
        (15 * (63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4)) :=
    (artanh_gt_pade ha0 ha1).le
  have hc1 : 0 < 240 / u ^ 6 := by positivity
  have hc2 : 0 < 96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 := by
    have hb0 : 2 * u ^ 2 - 1 ≠ 0 := by linarith
    positivity
  have h1 :
      -(240 / u ^ 6 * Real.artanh u) ≤
        -(240 / u ^ 6 *
          (u * (945 - 735 * u ^ 2 + 64 * u ^ 4) / (15 * (63 - 70 * u ^ 2 + 15 * u ^ 4)))) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hb1 hc1.le)
  have h2 :
      -(96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 * Real.artanh (1 - 2 * u ^ 2)) ≤
        -(96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          ((1 - 2 * u ^ 2) * (945 - 735 * (1 - 2 * u ^ 2) ^ 2 + 64 * (1 - 2 * u ^ 2) ^ 4) /
            (15 * (63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4)))) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hb2 hc2.le)
  rw [iteratedDeriv_four_auxH_eq ⟨⟨hu0, hu1⟩, hu_lt.ne⟩]
  have hid :
      8 * polyN16 u / (u ^ 5 * (u - 1) ^ 3 * (u + 1) ^ 3 * (2 * u ^ 2 - 1) ^ 5) -
        240 / u ^ 6 *
          (u * (945 - 735 * u ^ 2 + 64 * u ^ 4) / (15 * (63 - 70 * u ^ 2 + 15 * u ^ 4))) -
        96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          ((1 - 2 * u ^ 2) * (945 - 735 * (1 - 2 * u ^ 2) ^ 2 + 64 * (1 - 2 * u ^ 2) ^ 4) /
            (15 * (63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4))) =
        8 * polyP15 u / (5 * u ^ 2 * (u ^ 2 - 1) ^ 3 * denomD1 u) := by
    have hu_ne : u ≠ 0 := hu0.ne'
    have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
    have hup1 : u + 1 ≠ 0 := by linarith
    have hu2m1 : u ^ 2 - 1 ≠ 0 := by linarith
    have hb_ne : 2 * u ^ 2 - 1 ≠ 0 := by linarith
    have hd1 : 63 - 70 * u ^ 2 + 15 * u ^ 4 ≠ 0 := (padeDen_pos hu0.le hu1.le).ne'
    have hd2 : 63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4 ≠ 0 :=
      (padeDen_pos ha0.le ha1.le).ne'
    have hdenD1 : denomD1 u ≠ 0 := (denomD1_pos hu0.le hu2.le).ne'
    have hD_A : u ^ 5 * (u - 1) ^ 3 * (u + 1) ^ 3 * (2 * u ^ 2 - 1) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hu_ne) (pow_ne_zero 3 hum1))
        (pow_ne_zero 3 hup1)) (pow_ne_zero 5 hb_ne)
    have hD_B : u ^ 6 * (15 * (63 - 70 * u ^ 2 + 15 * u ^ 4)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hu_ne) (mul_ne_zero (by norm_num) hd1)
    have hD_C :
        (2 * u ^ 2 - 1) ^ 6 * (15 * (63 - 70 * (1 - 2 * u ^ 2) ^ 2 + 15 * (1 - 2 * u ^ 2) ^ 4)) ≠
          0 :=
      mul_ne_zero (pow_ne_zero 6 hb_ne) (mul_ne_zero (by norm_num) hd2)
    have hD_R : 5 * u ^ 2 * (u ^ 2 - 1) ^ 3 * denomD1 u ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne))
        (pow_ne_zero 3 hu2m1)) hdenD1
    rw [div_mul_div_comm, div_mul_div_comm, div_sub_div _ _ hD_A hD_B,
      div_sub_div _ _ (mul_ne_zero hD_A hD_B) hD_C,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hD_A hD_B) hD_C) hD_R]
    dsimp [polyN16, polyP15, denomD1]
    ring
  linarith

private lemma polyP10_pos {u : ℝ} (hu_gt : 3 / 5 < u) (hu1 : u < 1) : 0 < polyP10 u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  set y : ℝ := (u - 3 / 5) / (1 - u)
  have hy : 0 < y := div_pos (sub_pos.mpr hu_gt) h1u
  have hy1 : 0 < 1 + y := by linarith
  have huy : u = (3 / 5 + y) / (1 + y) := by
    dsimp [y]
    field_simp [h1u.ne']
    ring
  have hid :
      5 ^ 9 * (1 + y) ^ 10 * polyP10 u =
        3246602 + 16762640 * y + 93221670 * y ^ 2 + 536913600 * y ^ 3 +
          1813552500 * y ^ 4 + 3534460000 * y ^ 5 + 4220537500 * y ^ 6 +
          3261000000 * y ^ 7 + 1738281250 * y ^ 8 + 656250000 * y ^ 9 +
          136718750 * y ^ 10 := by
    rw [huy]
    dsimp [polyP10]
    field_simp [hy1.ne']
    ring
  have hpos : 0 < 5 ^ 9 * (1 + y) ^ 10 * polyP10 u := by
    rw [hid]
    positivity
  exact pos_of_mul_pos_right hpos (by positivity)

private lemma iteratedDeriv_four_auxH_neg_case2 {u : ℝ}
    (hu_gt : 1 / Real.sqrt 2 < u) (hu1 : u < 1) :
    iteratedDeriv 4 auxH u < 0 := by
  have hrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hu0 : 0 < u := lt_trans hrt_pos hu_gt
  have hu2 : 1 / 2 < u ^ 2 := by
    have hrt : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  set b : ℝ := 2 * u ^ 2 - 1
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; nlinarith
  have h_artanh_a : Real.artanh (1 - 2 * u ^ 2) = -Real.artanh b := by
    have : 1 - 2 * u ^ 2 = -b := by dsimp [b]; ring
    rw [this, Real.artanh_neg_eq_neg_artanh]
  have hlow := (artanh_gt_trunc7 hu0 hu1).le
  have hupp := (artanh_lt_trunc7 hb0 hb1).le
  have hc1 : 0 < 240 / u ^ 6 := by positivity
  have hc2 : 0 < 96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 := by
    have hb_ne : 2 * u ^ 2 - 1 ≠ 0 := hb0.ne'
    positivity
  rw [iteratedDeriv_four_auxH_eq ⟨⟨hu0, hu1⟩, hu_gt.ne'⟩, h_artanh_a]
  have h1 :
      -(240 / u ^ 6 * Real.artanh u) ≤
        -(240 / u ^ 6 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hlow hc1.le)
  have h2 :
      -(96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 * (-Real.artanh b)) ≤
        96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          (b + b ^ 3 / 3 + b ^ 5 / 5 + b ^ 7 / (7 * (1 - b ^ 2))) := by
    have hmul := mul_le_mul_of_nonneg_left hupp hc2.le
    linarith
  have hid :
      8 * polyN16 u / (u ^ 5 * (u - 1) ^ 3 * (u + 1) ^ 3 * (2 * u ^ 2 - 1) ^ 5) -
        240 / u ^ 6 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) +
        96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          (b + b ^ 3 / 3 + b ^ 5 / 5 + b ^ 7 / (7 * (1 - b ^ 2))) =
        16 * polyP10 u / (35 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3) := by
    have hu_ne : u ≠ 0 := hu0.ne'
    have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
    have hup1 : u + 1 ≠ 0 := by linarith
    have hb_ne : 2 * u ^ 2 - 1 ≠ 0 := hb0.ne'
    have h1b2 : 1 - b ^ 2 ≠ 0 := by nlinarith
    have hD_A : u ^ 5 * (u - 1) ^ 3 * (u + 1) ^ 3 * (2 * u ^ 2 - 1) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hu_ne) (pow_ne_zero 3 hum1))
        (pow_ne_zero 3 hup1)) (pow_ne_zero 5 hb_ne)
    have hD_B : u ^ 6 ≠ 0 := pow_ne_zero 6 hu_ne
    have hD_C : (2 * u ^ 2 - 1) ^ 6 * (7 * (1 - b ^ 2)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hb_ne) (mul_ne_zero (by norm_num) h1b2)
    have hD_R : 35 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne))
        (pow_ne_zero 3 hum1)) (pow_ne_zero 3 hup1)
    have hC_rewrite :
        96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) / (2 * u ^ 2 - 1) ^ 6 *
          (b + b ^ 3 / 3 + b ^ 5 / 5 + b ^ 7 / (7 * (1 - b ^ 2))) =
          (96 * (140 * u ^ 4 + 84 * u ^ 2 + 3) *
            ((b + b ^ 3 / 3 + b ^ 5 / 5) * (7 * (1 - b ^ 2)) + b ^ 7)) /
            ((2 * u ^ 2 - 1) ^ 6 * (7 * (1 - b ^ 2))) := by
      have h7 : 7 * (1 - b ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h1b2
      rw [add_div' _ _ _ h7, div_mul_div_comm]
    rw [hC_rewrite, div_mul_eq_mul_div, div_sub_div _ _ hD_A hD_B,
      div_add_div _ _ (mul_ne_zero hD_A hD_B) hD_C,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hD_A hD_B) hD_C) hD_R]
    dsimp [b, polyN16, polyP10]
    ring
  have h35 : 3 / 5 < 1 / Real.sqrt 2 := by
    have hsq : (3 / 5 : ℝ) ^ 2 < (1 / Real.sqrt 2 : ℝ) ^ 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hnum : 0 < 16 * polyP10 u := mul_pos (by norm_num) (polyP10_pos (lt_trans h35 hu_gt) hu1)
  have hden : 35 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3 < 0 := by
    have h1 : 0 < 35 * u ^ 2 := by positivity
    have h2 : (u - 1) ^ 3 < 0 := Odd.pow_neg (by decide) (sub_neg.mpr hu1)
    have h3 : 0 < (u + 1) ^ 3 := by positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
  have hrhs : 16 * polyP10 u / (35 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3) < 0 :=
    div_neg_of_pos_of_neg hnum hden
  linarith

/-- Fourth derivative sign (`\label{lem:H4}`): `iteratedDeriv 4 auxH u < 0` for all
`u ∈ (0, 1)`. -/
theorem iteratedDeriv_four_auxH_neg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 4 auxH u < 0 := by
  set u₀ : ℝ := 1 / Real.sqrt 2
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · have hu2 : u ^ 2 ≤ 1 / 2 := by
      have hrt : u₀ ^ 2 = 1 / 2 := by
        dsimp [u₀]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hu.1]
    exact (iteratedDeriv_four_auxH_le_case1 hu.1 hlt).trans_lt (case1_bound_neg hu.1 hu2)
  · have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu₀_sq : u₀ ^ 2 = 1 / 2 := by
      dsimp [u₀]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    let B₁ : ℝ → ℝ := fun x => 8 * polyP15 x / (5 * x ^ 2 * (x ^ 2 - 1) ^ 3 * denomD1 x)
    have hcont4 : ContinuousAt (iteratedDeriv 4 auxH) u₀ := by
      have hco : ContinuousOn (iteratedDeriv 4 auxH) (Ioo (0 : ℝ) 1) :=
        (contDiffOn_auxH_Ioo.continuousOn_iteratedDerivWithin (m := 4) le_top
          isOpen_Ioo.uniqueDiffOn).congr
          (fun _ hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)
      exact hco.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hB1_cont : ContinuousAt B₁ u₀ := by
      refine ContinuousAt.div ?_ ?_ ?_
      · dsimp [polyP15]; fun_prop
      · dsimp [denomD1]; fun_prop
      · have hden_neg : 5 * u₀ ^ 2 * (u₀ ^ 2 - 1) ^ 3 * denomD1 u₀ < 0 := by
          have h1 : 0 < 5 * u₀ ^ 2 := by positivity
          have h2 : (u₀ ^ 2 - 1) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
          have h3 : 0 < denomD1 u₀ := denomD1_pos hu₀_pos.le hu₀_sq.le
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
        exact hden_neg.ne
    have hev : ∀ᶠ x in 𝓝[<] u₀, iteratedDeriv 4 auxH x ≤ B₁ x := by
      filter_upwards [Ioo_mem_nhdsLT hu₀_pos] with x hx
      exact iteratedDeriv_four_auxH_le_case1 hx.1 hx.2
    have hle : iteratedDeriv 4 auxH u₀ ≤ B₁ u₀ :=
      le_of_tendsto_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hcont4.tendsto)
        (tendsto_nhdsWithin_of_tendsto_nhds hB1_cont.tendsto) hev
    exact hle.trans_lt (case1_bound_neg hu₀_pos hu₀_sq.le)
  · exact iteratedDeriv_four_auxH_neg_case2 hgt hu.2

/-! ### Nonnegativity and Equality Characterization of `H(u)` (`\label{lem:H}`) -/

/-- Nonnegativity (`\label{lem:H}`): `0 ≤ auxH u` for all `u ∈ (0, 1)`. -/
theorem auxH_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 ≤ auxH u := by
  have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k auxH) (Ioo (0 : ℝ) 1) := fun k hk =>
    differentiableOn_iteratedDeriv_of_contDiffOn isOpen_Ioo contDiffOn_auxH_Ioo
      (WithTop.coe_lt_top (k : ℕ∞))
  have hmid : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  exact rolle_fourth_deriv_nonneg zero_lt_one continuousOn_auxH_Icc hdiff
    (fun _ hx => iteratedDeriv_four_auxH_neg hx) auxH_zero auxH_one
    (by rw [hmid]; exact deriv_auxH_half) (by rw [hmid]; exact auxH_half.ge)
    ⟨hu0.le, hu1.le⟩

/-- Equality characterization (`\label{lem:H}`): for `u ∈ (0, 1)`, `auxH u = 0` if and only if
`u = 1 / 2`. -/
theorem auxH_eq_zero_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : auxH u = 0 ↔ u = 1 / 2 := by
  have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k auxH) (Ioo (0 : ℝ) 1) := fun k hk =>
    differentiableOn_iteratedDeriv_of_contDiffOn isOpen_Ioo contDiffOn_auxH_Ioo
      (WithTop.coe_lt_top (k : ℕ∞))
  have hmid : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  simpa [hmid] using rolle_fourth_deriv_eq_zero_iff zero_lt_one continuousOn_auxH_Icc hdiff
    (fun _ hx => iteratedDeriv_four_auxH_neg hx) auxH_zero auxH_one
    (by rw [hmid]; exact deriv_auxH_half) (by rw [hmid]; exact auxH_half) ⟨hu0, hu1⟩

end Papers.arxiv_2608_27491
