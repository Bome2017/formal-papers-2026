/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensGmProps
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sign Characterization and Resolvent Identity for $G_m$

Formalizes Section 4.1 (`L425–575`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under
standard Lean axioms:

* Remark `\ref{necesario}`: necessary sign condition `0 ≤ m * G_m(t, s)` when `G_m` has
  constant sign on `[-T, T] × [-T, T]`.
* Critical root `\overline{c} ∈ (0, π / 2)` of `\tan c = \coth c` (`\eqref{solc}`), uniqueness
  and smallest-positive-root characterization, and rigorous bounds `0.937 < \overline{c} < 0.938`.
* Resolvent identity (`L566`) and monotonicity of `G_m` in `m` when `G_m` preserves constant sign.
* All five items of Theorem `\ref{signog}` characterizing positivity, boundary zeros,
  negativity, and sign change of `G_m` across parameter regimes.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Remark `\ref{necesario}` — Necessary sign condition -/

/-- Necessary condition (`\ref{necesario}`): if `G_m` has constant sign on `[-T, T] × [-T, T]`,
then `0 ≤ m * G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
theorem mul_greensGm_nonneg_of_constantSign {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m)
    (hconst : (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m t s) ∨
      (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m t s ≤ 0)) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ m * greensGm T m t s := by
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  have hint : (∫ s in (-T)..T, greensGm T m 0 s) = 1 / m :=
    integral_greensGm_eq_inv hT hm 0 h0_mem
  intro t ht s hs
  rcases hconst with hpos | hneg
  · have h_nonneg : 0 ≤ ∫ r in (-T)..T, greensGm T m 0 r := by
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ ?_
      exact hpos 0 h0_mem r (mem_symInterval_iff.mpr hr)
    have hm_nonneg : 0 ≤ m := one_div_nonneg.mp (hint ▸ h_nonneg)
    exact mul_nonneg hm_nonneg (hpos t ht s hs)
  · have h_nonneg_neg : 0 ≤ ∫ r in (-T)..T, -greensGm T m 0 r := by
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ ?_
      exact neg_nonneg.mpr (hneg 0 h0_mem r (mem_symInterval_iff.mpr hr))
    rw [intervalIntegral.integral_neg, hint] at h_nonneg_neg
    have h_nonpos : 1 / m ≤ 0 := by linarith
    have hm_nonpos : m ≤ 0 := one_div_nonpos.mp h_nonpos
    exact mul_nonneg_of_nonpos_of_nonpos hm_nonpos (hneg t ht s hs)

/-! ### Section 2: Critical root `\overline{c}` of `\tan c = \coth c` (`\eqref{solc}`) -/

/-- The transcendental equation `\tan c = \coth c` (`\eqref{solc}`). -/
def tanEqCoth (c : ℝ) : Prop := Real.tan c = 1 / Real.tanh c

/-- Definitional equation for `tanEqCoth`. -/
lemma tanEqCoth_def (c : ℝ) : tanEqCoth c = (Real.tan c = 1 / Real.tanh c) := by
  rw [tanEqCoth]

/-- Characterization of `tanEqCoth`. -/
@[simp] lemma tanEqCoth_iff {c : ℝ} : tanEqCoth c ↔ Real.tan c = 1 / Real.tanh c := Iff.rfl

private def tanCothFun (c : ℝ) : ℝ := Real.sin c * Real.sinh c - Real.cos c * Real.cosh c

private lemma continuous_tanCothFun : Continuous tanCothFun := by
  unfold tanCothFun
  fun_prop

private lemma tanCothFun_hasDerivAt (c : ℝ) :
    HasDerivAt tanCothFun (2 * Real.sin c * Real.cosh c) c := by
  have h1 := (Real.hasDerivAt_sin c).mul (Real.hasDerivAt_sinh c)
  have h2 := (Real.hasDerivAt_cos c).mul (Real.hasDerivAt_cosh c)
  change HasDerivAt (fun x ↦ Real.sin x * Real.sinh x - Real.cos x * Real.cosh x)
    (2 * Real.sin c * Real.cosh c) c
  convert h1.sub h2 using 1
  ring

private lemma tanCothFun_strictMonoOn_Icc : StrictMonoOn tanCothFun (Icc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) continuous_tanCothFun.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(tanCothFun_hasDerivAt x).deriv]
  exact mul_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)) (Real.cosh_pos x)

private def pExp7 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

private def pCos6 (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720

private def pSin7 (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

private def pSinh7 (x : ℝ) : ℝ := x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040

private def pCosh6 (x : ℝ) : ℝ := 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720

private lemma exp_sub_pExp7_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - pExp7 x| ≤ 1 / 35840 := by
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) = pExp7 x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pExp7]
    norm_num
  have hpow : |x| ^ 8 ≤ (1 : ℝ) := pow_le_one₀ (abs_nonneg x) hx
  have hnum : |x| ^ 8 * ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ))) ≤ 1 / 35840 := by
    have hfac : ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ))) = 1 / 35840 := by
      simp only [Nat.factorial]
      norm_num
    rw [hfac]
    nlinarith
  rw [hsum] at h
  exact h.trans hnum

private lemma sinh_sub_pSinh7_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - pSinh7 x| ≤ 1 / 35840 := by
  have h1 := exp_sub_pExp7_abs_le hx
  have h2 := exp_sub_pExp7_abs_le (x := -x) (by simpa [abs_neg] using hx)
  have halg : Real.sinh x - pSinh7 x =
      ((Real.exp x - pExp7 x) - (Real.exp (-x) - pExp7 (-x))) / 2 := by
    rw [Real.sinh_eq]
    dsimp only [pSinh7, pExp7]
    ring
  rw [halg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(Real.exp x - pExp7 x) - (Real.exp (-x) - pExp7 (-x))| ≤
      |Real.exp x - pExp7 x| + |Real.exp (-x) - pExp7 (-x)| := abs_sub _ _
  linarith

private lemma cosh_sub_pCosh6_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - pCosh6 x| ≤ 1 / 35840 := by
  have h1 := exp_sub_pExp7_abs_le hx
  have h2 := exp_sub_pExp7_abs_le (x := -x) (by simpa [abs_neg] using hx)
  have halg : Real.cosh x - pCosh6 x =
      ((Real.exp x - pExp7 x) + (Real.exp (-x) - pExp7 (-x))) / 2 := by
    rw [Real.cosh_eq]
    dsimp only [pCosh6, pExp7]
    ring
  rw [halg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(Real.exp x - pExp7 x) + (Real.exp (-x) - pExp7 (-x))| ≤
      |Real.exp x - pExp7 x| + |Real.exp (-x) - pExp7 (-x)| := abs_add_le _ _
  linarith

private lemma complex_exp_mul_I_bound8 (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        (∑ m ∈ Finset.range 8, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))‖ ≤
      1 / 35840 := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] using hx
  have h := Complex.exp_bound hnorm (n := 8) (by norm_num)
  have hpow : ‖(x : ℂ) * Complex.I‖ ^ 8 ≤ (1 : ℝ) := pow_le_one₀ (norm_nonneg _) hnorm
  have hnum : ‖(x : ℂ) * Complex.I‖ ^ 8 *
      ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ))) ≤ 1 / 35840 := by
    have hfac : ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ))) = 1 / 35840 := by
      simp only [Nat.factorial]
      norm_num
    rw [hfac]
    nlinarith
  exact h.trans hnum

private lemma range8_sum_expand (z : ℂ) :
    (∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
        z ^ 6 / 720 + z ^ 7 / 5040 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
  norm_num

private lemma cos_sub_pCos6_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - pCos6 x| ≤ 1 / 35840 := by
  let S : ℂ := ∑ m ∈ Finset.range 8, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hS_re : S.re = pCos6 x := by
    dsimp only [S, pCos6]
    rw [range8_sum_expand]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp [pow_succ]
    ring
  have hre : (Complex.exp ((x : ℂ) * Complex.I) - S).re = Real.cos x - pCos6 x := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hS_re]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans (complex_exp_mul_I_bound8 x hx)

private lemma sin_sub_pSin7_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - pSin7 x| ≤ 1 / 35840 := by
  let S : ℂ := ∑ m ∈ Finset.range 8, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hS_im : S.im = pSin7 x := by
    dsimp only [S, pSin7]
    rw [range8_sum_expand]
    simp only [Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp [pow_succ]
    ring
  have him : (Complex.exp ((x : ℂ) * Complex.I) - S).im = Real.sin x - pSin7 x := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, hS_im]
  rw [← him]
  exact (Complex.abs_im_le_norm _).trans (complex_exp_mul_I_bound8 x hx)

private lemma tanCothFun_neg_at_937 : tanCothFun (937 / 1000) < 0 := by
  have hx : |(937 / 1000 : ℝ)| ≤ 1 := by norm_num
  have hsin := (abs_sub_le_iff.mp (sin_sub_pSin7_abs_le hx)).1
  have hsinh := (abs_sub_le_iff.mp (sinh_sub_pSinh7_abs_le hx)).1
  have hcos := (abs_sub_le_iff.mp (cos_sub_pCos6_abs_le hx)).2
  have hcosh := (abs_sub_le_iff.mp (cosh_sub_pCosh6_abs_le hx)).2
  have hsinh_nn : 0 ≤ Real.sinh (937 / 1000) := Real.sinh_nonneg_iff.mpr (by norm_num)
  have hcos_nn : 0 ≤ pCos6 (937 / 1000) - 1 / 35840 := by norm_num [pCos6]
  have hcosh_nn : 0 ≤ pCosh6 (937 / 1000) - 1 / 35840 := by norm_num [pCosh6]
  have hsin_hi : Real.sin (937 / 1000) ≤ pSin7 (937 / 1000) + 1 / 35840 := by linarith
  have hsinh_hi : Real.sinh (937 / 1000) ≤ pSinh7 (937 / 1000) + 1 / 35840 := by linarith
  have hcos_lo : pCos6 (937 / 1000) - 1 / 35840 ≤ Real.cos (937 / 1000) := by linarith
  have hcosh_lo : pCosh6 (937 / 1000) - 1 / 35840 ≤ Real.cosh (937 / 1000) := by linarith
  have hmul1 : Real.sin (937 / 1000) * Real.sinh (937 / 1000) ≤
      (pSin7 (937 / 1000) + 1 / 35840) * (pSinh7 (937 / 1000) + 1 / 35840) :=
    mul_le_mul hsin_hi hsinh_hi hsinh_nn (by norm_num [pSin7])
  have hmul2 : (pCos6 (937 / 1000) - 1 / 35840) * (pCosh6 (937 / 1000) - 1 / 35840) ≤
      Real.cos (937 / 1000) * Real.cosh (937 / 1000) :=
    mul_le_mul hcos_lo hcosh_lo hcosh_nn (le_trans hcos_nn hcos_lo)
  have hnum : (pSin7 (937 / 1000) + 1 / 35840) * (pSinh7 (937 / 1000) + 1 / 35840) <
      (pCos6 (937 / 1000) - 1 / 35840) * (pCosh6 (937 / 1000) - 1 / 35840) := by
    norm_num [pSin7, pSinh7, pCos6, pCosh6]
  dsimp only [tanCothFun]
  linarith

private lemma tanCothFun_pos_at_938 : 0 < tanCothFun (938 / 1000) := by
  have hx : |(938 / 1000 : ℝ)| ≤ 1 := by norm_num
  have hsin := (abs_sub_le_iff.mp (sin_sub_pSin7_abs_le hx)).2
  have hsinh := (abs_sub_le_iff.mp (sinh_sub_pSinh7_abs_le hx)).2
  have hcos := (abs_sub_le_iff.mp (cos_sub_pCos6_abs_le hx)).1
  have hcosh := (abs_sub_le_iff.mp (cosh_sub_pCosh6_abs_le hx)).1
  have hcosh_nn : 0 ≤ Real.cosh (938 / 1000) := (Real.cosh_pos _).le
  have hsin_nn : 0 ≤ pSin7 (938 / 1000) - 1 / 35840 := by norm_num [pSin7]
  have hsinh_nn : 0 ≤ pSinh7 (938 / 1000) - 1 / 35840 := by norm_num [pSinh7]
  have hsin_lo : pSin7 (938 / 1000) - 1 / 35840 ≤ Real.sin (938 / 1000) := by linarith
  have hsinh_lo : pSinh7 (938 / 1000) - 1 / 35840 ≤ Real.sinh (938 / 1000) := by linarith
  have hcos_hi : Real.cos (938 / 1000) ≤ pCos6 (938 / 1000) + 1 / 35840 := by linarith
  have hcosh_hi : Real.cosh (938 / 1000) ≤ pCosh6 (938 / 1000) + 1 / 35840 := by linarith
  have hmul1 : (pSin7 (938 / 1000) - 1 / 35840) * (pSinh7 (938 / 1000) - 1 / 35840) ≤
      Real.sin (938 / 1000) * Real.sinh (938 / 1000) :=
    mul_le_mul hsin_lo hsinh_lo hsinh_nn (le_trans hsin_nn hsin_lo)
  have hmul2 : Real.cos (938 / 1000) * Real.cosh (938 / 1000) ≤
      (pCos6 (938 / 1000) + 1 / 35840) * (pCosh6 (938 / 1000) + 1 / 35840) :=
    mul_le_mul hcos_hi hcosh_hi hcosh_nn (by norm_num [pCos6])
  have hnum : (pCos6 (938 / 1000) + 1 / 35840) * (pCosh6 (938 / 1000) + 1 / 35840) <
      (pSin7 (938 / 1000) - 1 / 35840) * (pSinh7 (938 / 1000) - 1 / 35840) := by
    norm_num [pSin7, pSinh7, pCos6, pCosh6]
  dsimp only [tanCothFun]
  linarith

private lemma exists_tanCothRoot :
    ∃ c ∈ Ioo (937 / 1000 : ℝ) (938 / 1000), tanCothFun c = 0 := by
  have hivt := intermediate_value_Icc (by norm_num : (937 / 1000 : ℝ) ≤ 938 / 1000)
    continuous_tanCothFun.continuousOn
  have hmem : (0 : ℝ) ∈ Icc (tanCothFun (937 / 1000)) (tanCothFun (938 / 1000)) :=
    ⟨tanCothFun_neg_at_937.le, tanCothFun_pos_at_938.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := hivt hmem
  have hc1 : (937 / 1000 : ℝ) < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by
    rw [← h] at hc_eq
    exact tanCothFun_neg_at_937.ne hc_eq
  have hc2 : c < 938 / 1000 := lt_of_le_of_ne hc_mem.2 fun h ↦ by
    rw [h] at hc_eq
    exact tanCothFun_pos_at_938.ne' hc_eq
  exact ⟨c, ⟨hc1, hc2⟩, hc_eq⟩

/-- Critical root `\overline{c} ∈ (0, π / 2)` solving `\tan \overline{c} = \coth \overline{c}`
(`\eqref{solc}`). -/
def tanCothRoot : ℝ := Classical.choose exists_tanCothRoot

/-- Rigorous decimal bounds `0.937 < tanCothRoot < 0.938` (`\overline{c} ≈ 0.937552`). -/
theorem tanCothRoot_bounds : (0.937 : ℝ) < tanCothRoot ∧ tanCothRoot < 0.938 := by
  have h := (Classical.choose_spec exists_tanCothRoot).1
  change (937 / 1000 : ℝ) < tanCothRoot ∧ tanCothRoot < 938 / 1000 at h
  norm_num at h ⊢
  exact h

/-- `tanCothRoot` lies strictly in `(0, π / 2)`. -/
theorem tanCothRoot_mem_Ioo : tanCothRoot ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hb := tanCothRoot_bounds
  exact ⟨by linarith, by linarith [Real.pi_gt_d2]⟩

/-- `tanCothRoot` satisfies `sin c * sinh c - cos c * cosh c = 0`. -/
theorem tanCothRoot_eq :
    Real.sin tanCothRoot * Real.sinh tanCothRoot -
      Real.cos tanCothRoot * Real.cosh tanCothRoot = 0 :=
  (Classical.choose_spec exists_tanCothRoot).2

private lemma tanEqCoth_iff_tanCothFun_of_Ioo {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    tanEqCoth c ↔ tanCothFun c = 0 := by
  have hcos : Real.cos c ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], hc.2⟩).ne'
  have hsinh : Real.sinh c ≠ 0 := (Real.sinh_pos_iff.mpr hc.1).ne'
  rw [tanEqCoth_iff, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh, one_div_div,
    div_eq_div_iff hcos hsinh, tanCothFun, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- `tanCothRoot` solves `tan c = 1 / tanh c`. -/
theorem tanEqCoth_tanCothRoot : tanEqCoth tanCothRoot :=
  (tanEqCoth_iff_tanCothFun_of_Ioo tanCothRoot_mem_Ioo).mpr tanCothRoot_eq

/-- Uniqueness of the solution of `tan c = 1 / tanh c` on `(0, π / 2)`. -/
theorem tanCothRoot_unique_Ioo {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (ht : tanEqCoth c) : c = tanCothRoot := by
  have hf : tanCothFun c = 0 := (tanEqCoth_iff_tanCothFun_of_Ioo hc).mp ht
  have hf0 : tanCothFun tanCothRoot = 0 := tanCothRoot_eq
  have hc_Icc : c ∈ Icc 0 Real.pi := ⟨hc.1.le, by linarith [hc.2, Real.pi_pos]⟩
  have h0_Icc : tanCothRoot ∈ Icc 0 Real.pi :=
    ⟨tanCothRoot_mem_Ioo.1.le, by linarith [tanCothRoot_mem_Ioo.2, Real.pi_pos]⟩
  exact tanCothFun_strictMonoOn_Icc.injOn hc_Icc h0_Icc (hf.trans hf0.symm)

/-- `tanCothRoot` is the smallest positive solution of `tan c = 1 / tanh c`. -/
theorem tanCothRoot_le_of_pos {c : ℝ} (hc : 0 < c) (ht : tanEqCoth c) : tanCothRoot ≤ c := by
  rcases lt_or_ge c (Real.pi / 2) with hlt | hge
  · rw [tanCothRoot_unique_Ioo ⟨hc, hlt⟩ ht]
  · exact le_trans tanCothRoot_mem_Ioo.2.le hge

/-- Full specification of `tanCothRoot`: location in `(0, π / 2)`, algebraic equation,
`tanEqCoth`, uniqueness on `(0, π / 2)`, and minimality among positive roots. -/
theorem tanCothRoot_spec :
    tanCothRoot ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      Real.sin tanCothRoot * Real.sinh tanCothRoot -
        Real.cos tanCothRoot * Real.cosh tanCothRoot = 0 ∧
      tanEqCoth tanCothRoot ∧
      (∀ c ∈ Ioo (0 : ℝ) (Real.pi / 2), tanEqCoth c → c = tanCothRoot) ∧
      (∀ c : ℝ, 0 < c → tanEqCoth c → tanCothRoot ≤ c) :=
  ⟨tanCothRoot_mem_Ioo, tanCothRoot_eq, tanEqCoth_tanCothRoot,
    fun _ hc ht ↦ tanCothRoot_unique_Ioo hc ht,
    fun _ hc ht ↦ tanCothRoot_le_of_pos hc ht⟩

/-- `0 < 2 * tanCothRoot < π`. -/
theorem two_mul_tanCothRoot_mem_Ioo : 0 < 2 * tanCothRoot ∧ 2 * tanCothRoot < Real.pi :=
  ⟨by linarith [tanCothRoot_mem_Ioo.1], by linarith [tanCothRoot_mem_Ioo.2]⟩

/-- `0 < sin (2 * tanCothRoot)`. -/
theorem sin_two_mul_tanCothRoot_pos : 0 < Real.sin (2 * tanCothRoot) :=
  Real.sin_pos_of_pos_of_lt_pi two_mul_tanCothRoot_mem_Ioo.1 two_mul_tanCothRoot_mem_Ioo.2

/-! ### Section 3: Resolvent identity (`L566`) and monotonicity (`L564–570`) -/

private lemma integral_eq_sub_of_hasDerivAt_except_one {g g' : ℝ → ℝ} (hg : Continuous g)
    (hg' : Continuous g') {s : ℝ} (hd : ∀ τ : ℝ, τ ≠ s → HasDerivAt g (g' τ) τ) (a b : ℝ) :
    ∫ τ in a..b, g' τ = g b - g a := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab), neg_sub]
  by_cases hs : s ∈ Ioo a b
  · have h1 : ∫ τ in a..s, g' τ = g s - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hg.continuousOn
        (fun τ hτ ↦ hd τ hτ.2.ne) (hg'.intervalIntegrable a s)
    have h2 : ∫ τ in s..b, g' τ = g b - g s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hg.continuousOn
        (fun τ hτ ↦ hd τ hτ.1.ne') (hg'.intervalIntegrable s b)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg'.intervalIntegrable a s) (hg'.intervalIntegrable s b), h1, h2]
    ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg.continuousOn
      (fun τ hτ ↦ hd τ fun h ↦ hs (h ▸ hτ)) (hg'.intervalIntegrable a b)

private lemma greensGm_diff_isSimpBVP1Sol {T m₀ m₁ : ℝ} (hT : 0 < T)
    (hm₀ : IsNonResonantSimp T m₀) (hm₁ : IsNonResonantSimp T m₁)
    {s : ℝ} (hs : s ∈ Ioo (-T) T) :
    IsSimpBVP1Sol T m₁ (fun t ↦ (m₁ - m₀) * greensGm T m₀ (-t) s)
      (fun t ↦ greensGm T m₀ t s - greensGm T m₁ t s) := by
  let u : ℝ → ℝ := fun t ↦ greensGm T m₀ t s - greensGm T m₁ t s
  let σ : ℝ → ℝ := fun t ↦ (m₁ - m₀) * greensGm T m₀ (-t) s
  let du : ℝ → ℝ := fun t ↦
    if t = s then greensGmSmoothDerivT T m₀ s s - greensGmSmoothDerivT T m₁ s s
    else deriv (fun x ↦ greensGm T m₀ x s) t - deriv (fun x ↦ greensGm T m₁ x s) t
  have hu_cont : Continuous u :=
    ((greensGm_continuous T m₀).comp (continuous_id.prodMk continuous_const)).sub
      ((greensGm_continuous T m₁).comp (continuous_id.prodMk continuous_const))
  have hdu_tendsto_left : Tendsto du (𝓝[<] s) (𝓝 (du s)) := by
    have hs_eq : du s = (greensGmSmoothDerivT T m₀ s s - 1) -
        (greensGmSmoothDerivT T m₁ s s - 1) := by
      simp only [du, ↓reduceIte]
      ring
    rw [hs_eq]
    refine ((greensGm_deriv_t_tendsto_left hT hm₀ s).sub
      (greensGm_deriv_t_tendsto_left hT hm₁ s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    dsimp only [du]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (mem_Iio.mp hτ).ne).symm
  have hdu_tendsto_right : Tendsto du (𝓝[>] s) (𝓝 (du s)) := by
    have hs_eq : du s = greensGmSmoothDerivT T m₀ s s - greensGmSmoothDerivT T m₁ s s := by
      simp only [du, ↓reduceIte]
    rw [hs_eq]
    refine ((greensGm_deriv_t_tendsto_right hT hm₀ s).sub
      (greensGm_deriv_t_tendsto_right hT hm₁ s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    dsimp only [du]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (mem_Ioi.mp hτ).ne').symm
  have hdu_cont : Continuous du := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t s with rfl | hts
    · exact continuousAt_iff_continuous_left'_right'.mpr ⟨hdu_tendsto_left, hdu_tendsto_right⟩
    · have hc₀ : ContinuousAt (fun x ↦ deriv (fun y ↦ greensGm T m₀ y s) x) t :=
        ContinuousAt.comp (f := fun x ↦ (x, s)) (x := t)
          (greensGm_deriv_t_continuousAt hT hm₀ hts) (continuousAt_id.prodMk continuousAt_const)
      have hc₁ : ContinuousAt (fun x ↦ deriv (fun y ↦ greensGm T m₁ y s) x) t :=
        ContinuousAt.comp (f := fun x ↦ (x, s)) (x := t)
          (greensGm_deriv_t_continuousAt hT hm₁ hts) (continuousAt_id.prodMk continuousAt_const)
      refine (hc₀.sub hc₁).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hts] with τ hτ
      dsimp only [du]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hτ).symm
  have hu_hasDerivAt_ne : ∀ τ : ℝ, τ ≠ s → HasDerivAt u (du τ) τ := by
    intro τ hτ
    have hd := (greensGm_hasDerivAt_t hT hm₀ hτ).sub (greensGm_hasDerivAt_t hT hm₁ hτ)
    have hdu_eq : du τ = deriv (fun x ↦ greensGm T m₀ x s) τ -
        deriv (fun x ↦ greensGm T m₁ x s) τ := by
      dsimp only [du]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hτ
    rwa [hdu_eq]
  have hu_prim : ∀ x : ℝ, u x = u 0 + ∫ τ in 0..x, du τ := fun x ↦ by
    linarith [integral_eq_sub_of_hasDerivAt_except_one hu_cont hdu_cont hu_hasDerivAt_ne 0 x]
  have hu_hasDerivAt : ∀ t : ℝ, HasDerivAt u (du t) t := by
    intro t
    have hd := (hdu_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u 0)
    have hfun : u = fun x ↦ u 0 + ∫ τ in 0..x, du τ := funext hu_prim
    rwa [← hfun] at hd
  have hderiv_u : deriv u = du := funext fun t ↦ (hu_hasDerivAt t).deriv
  have hu_c1 : ContDiffOn ℝ 1 u (symInterval T) := by
    refine (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hu_hasDerivAt t).differentiableAt, ?_⟩).contDiffOn
    rwa [hderiv_u]
  let φ : ℝ → ℝ := fun t ↦ σ t - m₁ * u (-t)
  have hφ_cont : Continuous φ := by
    have hc₀ : Continuous (fun t ↦ greensGm T m₀ (-t) s) :=
      (greensGm_continuous T m₀).comp (continuous_neg.prodMk continuous_const)
    have hc₁ : Continuous (fun t ↦ u (-t)) := hu_cont.comp continuous_neg
    exact (continuous_const.mul hc₀).sub (continuous_const.mul hc₁)
  have hφ_eq : ∀ t : ℝ, φ t = (-m₀ * greensGm T m₀ (-t) s) - (-m₁ * greensGm T m₁ (-t) s) := by
    intro t
    dsimp only [φ, σ, u]
    ring
  have hdu_hasDerivAt_ne : ∀ τ : ℝ, τ ≠ s → HasDerivAt du (φ τ) τ := by
    intro τ hτ
    have hd := (greensGm_secondDeriv_t_add_mul_neg hT hm₀ hτ).sub
      (greensGm_secondDeriv_t_add_mul_neg hT hm₁ hτ)
    rw [← hφ_eq τ] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hτ] with x hx
    dsimp only [du]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hdu_prim : ∀ x : ℝ, du x = du (-T) + ∫ τ in (-T)..x, φ τ := fun x ↦ by
    linarith [integral_eq_sub_of_hasDerivAt_except_one hdu_cont hφ_cont hdu_hasDerivAt_ne (-T) x]
  have hac : AbsolutelyContinuousOnInterval (deriv u) (-T) T := by
    have hp : AbsolutelyContinuousOnInterval (fun x ↦ du (-T) + ∫ τ in (-T)..x, φ τ) (-T) T :=
      (contDiffOn_const (c := du (-T))).absolutelyContinuousOnInterval.add
        ((hφ_cont.intervalIntegrable (-T) T).absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩))
    refine hp.congr fun x _ ↦ ?_
    rw [hderiv_u]
    exact (hdu_prim x).symm
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv u) (σ t - m₁ * u (-t) - 0 * u (piecewiseArg t)) t := by
    refine Eventually.of_forall fun t ↦ ?_
    have hd := (hφ_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt.const_add (du (-T))
    have hfun : deriv u = fun x ↦ du (-T) + ∫ τ in (-T)..x, φ τ := by
      rw [hderiv_u]
      exact funext hdu_prim
    rw [← hfun] at hd
    convert hd using 1
    dsimp only [φ]
    ring
  have hs_mem : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le⟩
  have hbc1 : u T = u (-T) := by
    dsimp only [u]
    rw [greensGm_periodic_t hT s hs_mem, greensGm_periodic_t hT s hs_mem]
  have hbc2 : deriv u (-T) = deriv u T := by
    rw [hderiv_u]
    have hnt : (-T : ℝ) ≠ s := hs.1.ne
    have ht : T ≠ s := hs.2.ne'
    dsimp only [du]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt, ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      greensGm_deriv_t_periodic hT hm₀ s hs, greensGm_deriv_t_periodic hT hm₁ s hs]
  exact (isSimpBVP1Sol_iff).mpr
    ((isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hu_c1, hac⟩, hae, hbc1, hbc2⟩)

private lemma continuous_resolvent_rhs (T m₀ m₁ t : ℝ) (hT : 0 < T) :
    Continuous (fun s : ℝ ↦ greensGm T m₁ t s +
      (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s) := by
  have hG₁ : Continuous (fun s ↦ greensGm T m₁ t s) :=
    (greensGm_continuous T m₁).comp (continuous_const.prodMk continuous_id)
  refine hG₁.add (continuous_const.mul ?_)
  rw [continuous_iff_continuousAt]
  intro s₀
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ greensGm T m₁ t p.2 * greensGm T m₀ (-p.2) p.1) :=
    ((greensGm_continuous T m₁).comp (continuous_const.prodMk continuous_snd)).mul
      ((greensGm_continuous T m₀).comp (continuous_snd.neg.prodMk continuous_fst))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hK_cont.continuousOn (s := Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (-T) T))
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ max M 0) volume (-T) T :=
    intervalIntegrable_const
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ max M 0) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hcont : Continuous (fun r ↦ greensGm T m₁ t r * greensGm T m₀ (-r) s) :=
      ((greensGm_continuous T m₁).comp (continuous_const.prodMk continuous_id)).mul
        ((greensGm_continuous T m₀).comp (continuous_neg.prodMk continuous_const))
    exact hcont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1)]
      with s hs
    refine Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le (by linarith)] at hr
    exact (hM (s, r) ⟨⟨hs.1.le, hs.2.le⟩, ⟨hr.1.le, hr.2⟩⟩).trans (le_max_left _ _)
  · refine Eventually.of_forall fun r _ ↦ ?_
    have hcont : Continuous (fun s ↦ greensGm T m₁ t r * greensGm T m₀ (-r) s) :=
      continuous_const.mul ((greensGm_continuous T m₀).comp (continuous_const.prodMk continuous_id))
    exact hcont.continuousAt

/-- Resolvent identity (`L566`) for `G_m`:
`G_{m₀}(t, s) = G_{m₁}(t, s) + (m₁ - m₀) ∫_{-T}^T G_{m₁}(t, r) G_{m₀}(-r, s) dr`. -/
theorem greensGm_resolvent_eq {T m₀ m₁ : ℝ} (hT : 0 < T)
    (hm₀ : IsNonResonantSimp T m₀) (hm₁ : IsNonResonantSimp T m₁) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensGm T m₀ t s = greensGm T m₁ t s +
        (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s := by
  intro t ht s hs
  have hIoo : ∀ σ ∈ Ioo (-T) T,
      greensGm T m₀ t σ = greensGm T m₁ t σ +
        (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) σ := by
    intro σ hσ
    have hsol := greensGm_diff_isSimpBVP1Sol hT hm₀ hm₁ hσ
    have hσ_cont : Continuous (fun r ↦ (m₁ - m₀) * greensGm T m₀ (-r) σ) :=
      continuous_const.mul
        ((greensGm_continuous T m₀).comp (continuous_neg.prodMk continuous_const))
    have hσ_int : IntegrableOn (fun r ↦ (m₁ - m₀) * greensGm T m₀ (-r) σ) (symInterval T) := by
      rw [symInterval_def]
      exact hσ_cont.continuousOn.integrableOn_Icc
    have hrep := isSimpBVP1Sol_eq_integral_greensGm hT hm₁ hσ_int hsol t ht
    have hmul : (∫ r in (-T)..T, greensGm T m₁ t r * ((m₁ - m₀) * greensGm T m₀ (-r) σ)) =
        (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hmul] at hrep
    linarith
  have hcontL : Continuous (fun σ ↦ greensGm T m₀ t σ) :=
    (greensGm_continuous T m₀).comp (continuous_const.prodMk continuous_id)
  have hcontR := continuous_resolvent_rhs T m₀ m₁ t hT
  have hcl : symInterval T ⊆ closure (Ioo (-T) T) := by
    rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), symInterval_def]
  exact Set.EqOn.closure hIoo hcontL hcontR (hcl hs)

/-- Monotonicity (`L570`, nonnegative case): if `m₀ < m₁` and `G_{m₀}, G_{m₁} ≥ 0` on
`[-T, T] × [-T, T]`, then `G_{m₁}(t, s) ≤ G_{m₀}(t, s)`. -/
theorem greensGm_antitone_of_nonneg {T m₀ m₁ : ℝ} (hT : 0 < T)
    (hm₀ : IsNonResonantSimp T m₀) (hm₁ : IsNonResonantSimp T m₁) (hlt : m₀ < m₁)
    (hpos₀ : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m₀ t s)
    (hpos₁ : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m₁ t s) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₁ t s ≤ greensGm T m₀ t s := by
  intro t ht s hs
  have hres := greensGm_resolvent_eq hT hm₀ hm₁ t ht s hs
  have hint : 0 ≤ ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s := by
    refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ ?_
    have hr_mem : r ∈ symInterval T := mem_symInterval_iff.mpr hr
    have hnr_mem : -r ∈ symInterval T :=
      mem_symInterval_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact mul_nonneg (hpos₁ t ht r hr_mem) (hpos₀ (-r) hnr_mem s hs)
  have hmul : 0 ≤ (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s :=
    mul_nonneg (sub_nonneg.mpr hlt.le) hint
  linarith

/-- Monotonicity (`L570`, nonpositive case): if `m₀ < m₁` and `G_{m₀}, G_{m₁} ≤ 0` on
`[-T, T] × [-T, T]`, then `G_{m₁}(t, s) ≤ G_{m₀}(t, s)`. -/
theorem greensGm_antitone_of_nonpos {T m₀ m₁ : ℝ} (hT : 0 < T)
    (hm₀ : IsNonResonantSimp T m₀) (hm₁ : IsNonResonantSimp T m₁) (hlt : m₀ < m₁)
    (hneg₀ : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₀ t s ≤ 0)
    (hneg₁ : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₁ t s ≤ 0) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₁ t s ≤ greensGm T m₀ t s := by
  intro t ht s hs
  have hres := greensGm_resolvent_eq hT hm₀ hm₁ t ht s hs
  have hint : 0 ≤ ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s := by
    refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ ?_
    have hr_mem : r ∈ symInterval T := mem_symInterval_iff.mpr hr
    have hnr_mem : -r ∈ symInterval T :=
      mem_symInterval_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact mul_nonneg_of_nonpos_of_nonpos (hneg₁ t ht r hr_mem) (hneg₀ (-r) hnr_mem s hs)
  have hmul : 0 ≤ (m₁ - m₀) * ∫ r in (-T)..T, greensGm T m₁ t r * greensGm T m₀ (-r) s :=
    mul_nonneg (sub_nonneg.mpr hlt.le) hint
  linarith

/-- Monotonicity (`L570`): when `G_{m₀}` and `G_{m₁}` share the same constant sign on
`[-T, T] × [-T, T]` and `m₀ < m₁`, we have `G_{m₁}(t, s) ≤ G_{m₀}(t, s)`. -/
theorem greensGm_antitone_of_sameSign {T m₀ m₁ : ℝ} (hT : 0 < T)
    (hm₀ : IsNonResonantSimp T m₀) (hm₁ : IsNonResonantSimp T m₁) (hlt : m₀ < m₁)
    (hsame : ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m₀ t s) ∧
        (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m₁ t s)) ∨
      ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₀ t s ≤ 0) ∧
        (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₁ t s ≤ 0))) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m₁ t s ≤ greensGm T m₀ t s := by
  rcases hsame with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact greensGm_antitone_of_nonneg hT hm₀ hm₁ hlt h0 h1
  · exact greensGm_antitone_of_nonpos hT hm₀ hm₁ hlt h0 h1

/-! ### Section 4: Non-resonance helpers and analytic lemmas -/

private lemma isNonResonantSimp_of_pos_le_pi_div_two_sq {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m ≤ (Real.pi / (2 * T)) ^ 2) : IsNonResonantSimp T m := by
  rw [isNonResonantSimp_iff]
  intro k heq
  rw [abs_of_pos hm0] at heq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at heq; linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : Real.pi / (2 * T) < Real.pi / T := by
      rw [div_lt_div_iff₀ (by positivity) hT]
      nlinarith [Real.pi_pos]
    have h2 : Real.pi / T ≤ k * Real.pi / T := by
      gcongr; exact le_mul_of_one_le_left Real.pi_pos.le hk1
    have hlt : Real.pi / (2 * T) < k * Real.pi / T := lt_of_lt_of_le h1 h2
    have hsq : (Real.pi / (2 * T)) ^ 2 < (k * Real.pi / T) ^ 2 := by gcongr
    linarith

/-- Every `m ∈ (0, (π / (2 T))²)` is non-resonant for `(simp1)`. -/
theorem isNonResonantSimp_of_pos_lt_pi_div_two_sq {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : IsNonResonantSimp T m :=
  isNonResonantSimp_of_pos_le_pi_div_two_sq hT hm0 hm.le

/-- The threshold `m = (π / (2 T))²` is non-resonant for `(simp1)`. -/
theorem isNonResonantSimp_pi_div_two_sq {T : ℝ} (hT : 0 < T) :
    IsNonResonantSimp T ((Real.pi / (2 * T)) ^ 2) :=
  isNonResonantSimp_of_pos_le_pi_div_two_sq hT (by positivity) le_rfl

/-- Every `m ∈ (-(π / T)², 0)` is non-resonant for `(simp1)`. -/
theorem isNonResonantSimp_of_neg_ge {T m : ℝ} (hT : 0 < T)
    (hm_lo : -(Real.pi / T) ^ 2 < m) (hm_hi : m < 0) : IsNonResonantSimp T m := by
  rw [isNonResonantSimp_iff]
  intro k heq
  rw [abs_of_neg hm_hi] at heq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at heq; linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hle : Real.pi / T ≤ k * Real.pi / T := by
      gcongr; exact le_mul_of_one_le_left Real.pi_pos.le hk1
    have hsq : (Real.pi / T) ^ 2 ≤ (k * Real.pi / T) ^ 2 := by gcongr
    linarith

private lemma isNonResonantSimp_neg_two_mul_tanCothRoot_div_sq {T : ℝ} (hT : 0 < T) :
    IsNonResonantSimp T (-(2 * tanCothRoot / T) ^ 2) := by
  have h1 : 2 * tanCothRoot / T < Real.pi / T :=
    div_lt_div_of_pos_right two_mul_tanCothRoot_mem_Ioo.2 hT
  have h0 : 0 < 2 * tanCothRoot / T := div_pos two_mul_tanCothRoot_mem_Ioo.1 hT
  have hsq : (2 * tanCothRoot / T) ^ 2 < (Real.pi / T) ^ 2 := by gcongr
  exact isNonResonantSimp_of_neg_ge hT (by linarith) (neg_lt_zero.mpr (sq_pos_of_pos h0))

private lemma strictAntiOn_sin_div_sinh :
    StrictAntiOn (fun x : ℝ ↦ Real.sin x / Real.sinh x) (Ioc 0 Real.pi) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.cos x * Real.sinh x - Real.sin x * Real.cosh x
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_deriv : ∀ x, HasDerivAt ψ (-2 * Real.sin x * Real.sinh x) x := fun x ↦ by
    have h1 := (Real.hasDerivAt_cos x).mul (Real.hasDerivAt_sinh x)
    have h2 := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cosh x)
    convert h1.sub h2 using 1
    ring
  have hψ_anti : StrictAntiOn ψ (Icc 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hψ_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hψ_deriv x).deriv]
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
    nlinarith
  have hψ_neg : ∀ x ∈ Ioc 0 Real.pi, ψ x < 0 := fun x hx ↦ by
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hψ_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hf_cont : ContinuousOn (fun x : ℝ ↦ Real.sin x / Real.sinh x) (Ioc 0 Real.pi) := by
    refine ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_sinh.continuousOn ?_
    intro x hx
    exact (Real.sinh_pos_iff.mpr hx.1).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) hf_cont ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hsinh : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx.1).ne'
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y / Real.sinh y) (ψ x / Real.sinh x ^ 2) x := by
    have := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_sinh x) hsinh
    convert this using 1
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (hψ_neg x ⟨hx.1, hx.2.le⟩) (sq_pos_of_ne_zero hsinh)

private lemma sin_div_cosh_le_peak {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    Real.sin x / Real.cosh x ≤ Real.sin tanCothRoot / Real.cosh tanCothRoot ∧
      (Real.sin x / Real.cosh x = Real.sin tanCothRoot / Real.cosh tanCothRoot ↔
        x = tanCothRoot) := by
  let g : ℝ → ℝ := fun y ↦ Real.sin y / Real.cosh y
  have hc_mem := tanCothRoot_mem_Ioo
  have hc_le : tanCothRoot ≤ Real.pi := by linarith [hc_mem.2, Real.pi_pos]
  have hg_cont : Continuous g :=
    Real.continuous_sin.div Real.continuous_cosh (fun y ↦ (Real.cosh_pos y).ne')
  have hg_deriv : ∀ y, HasDerivAt g (-tanCothFun y / Real.cosh y ^ 2) y := fun y ↦ by
    have := (Real.hasDerivAt_sin y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
    convert this using 1
    dsimp only [tanCothFun]
    ring
  have hmono : StrictMonoOn g (Icc 0 tanCothRoot) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 tanCothRoot) hg_cont.continuousOn ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hg_deriv y).deriv]
    have hy_neg : tanCothFun y < 0 := by
      rw [← tanCothRoot_eq]
      exact tanCothFun_strictMonoOn_Icc ⟨hy.1.le, le_trans hy.2.le hc_le⟩
        ⟨hc_mem.1.le, hc_le⟩ hy.2
    exact div_pos (neg_pos.mpr hy_neg) (sq_pos_of_pos (Real.cosh_pos y))
  have hanti : StrictAntiOn g (Icc tanCothRoot Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc tanCothRoot Real.pi) hg_cont.continuousOn ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hg_deriv y).deriv]
    have hy_pos : 0 < tanCothFun y := by
      rw [← tanCothRoot_eq]
      exact tanCothFun_strictMonoOn_Icc ⟨hc_mem.1.le, hc_le⟩
        ⟨le_trans hc_mem.1.le hy.1.le, hy.2.le⟩ hy.1
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hy_pos) (sq_pos_of_pos (Real.cosh_pos y))
  rcases le_total x tanCothRoot with hle | hge
  · have hmem : x ∈ Icc 0 tanCothRoot := ⟨hx.1, hle⟩
    have hcmem : tanCothRoot ∈ Icc 0 tanCothRoot := ⟨hc_mem.1.le, le_rfl⟩
    exact ⟨hmono.monotoneOn hmem hcmem hle,
      ⟨fun heq ↦ hmono.injOn hmem hcmem heq, fun heq ↦ heq ▸ rfl⟩⟩
  · have hmem : x ∈ Icc tanCothRoot Real.pi := ⟨hge, hx.2⟩
    have hcmem : tanCothRoot ∈ Icc tanCothRoot Real.pi := ⟨le_rfl, hc_le⟩
    exact ⟨hanti.antitoneOn hcmem hmem hge,
      ⟨fun heq ↦ hanti.injOn hmem hcmem heq, fun heq ↦ heq ▸ rfl⟩⟩

private lemma sin_div_cosh_peak_sq :
    (Real.sin tanCothRoot / Real.cosh tanCothRoot) ^ 2 =
      Real.sin (2 * tanCothRoot) / Real.sinh (2 * tanCothRoot) := by
  have hcosh : Real.cosh tanCothRoot ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh : Real.sinh tanCothRoot ≠ 0 :=
    (Real.sinh_pos_iff.mpr tanCothRoot_mem_Ioo.1).ne'
  rw [Real.sin_two_mul, Real.sinh_two_mul, div_pow]
  have hceq := tanCothRoot_eq
  field_simp [hcosh, hsinh]
  linear_combination Real.sin tanCothRoot * hceq

private lemma foldTriangle_mem_fundamental {T t s : ℝ}
    (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    0 ≤ (foldTriangle t s).1 ∧ (foldTriangle t s).1 ≤ T ∧
      -(foldTriangle t s).1 ≤ (foldTriangle t s).2 ∧
      (foldTriangle t s).2 ≤ (foldTriangle t s).1 := by
  have hbd := foldTriangle_fst_ge_abs_snd t s
  have h0 : 0 ≤ (foldTriangle t s).1 := by linarith [hbd.1, hbd.2]
  rw [mem_symInterval_iff] at ht hs
  have hT_le : (foldTriangle t s).1 ≤ T := by
    rw [foldTriangle_def]
    split_ifs <;> dsimp only <;> linarith [ht.1, ht.2, hs.1, hs.2]
  exact ⟨h0, hT_le, hbd.1, hbd.2⟩

private lemma foldTriangle_mem_pos_boundary_iff {T t s : ℝ} (hT : 0 < T) :
    (foldTriangle t s = (0, 0) ∨ foldTriangle t s = (T, T) ∨ foldTriangle t s = (T, -T)) ↔
      (t, s) ∈ ({(-T, -T), (0, 0), (T, T), (T, -T), (-T, T)} : Set (ℝ × ℝ)) := by
  rw [foldTriangle_eq_abs]
  simp only [Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have ha : |t + s| = 0 := by linarith
      have hb : |t - s| = 0 := by linarith
      rw [abs_eq_zero] at ha hb
      right; left; exact ⟨by linarith, by linarith⟩
    · have ha : |t + s| = 2 * T := by linarith
      have hb : |t - s| = 0 := by linarith
      rw [abs_eq_zero] at hb
      have hts : t = s := by linarith
      subst hts
      rw [show t + t = 2 * t by ring, abs_mul, abs_of_pos two_pos] at ha
      have habs : |t| = T := by linarith
      rcases abs_eq hT.le |>.mp habs with rfl | rfl
      · right; right; left; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
    · have ha : |t + s| = 0 := by linarith
      have hb : |t - s| = 2 * T := by linarith
      rw [abs_eq_zero] at ha
      have hts : s = -t := by linarith
      subst hts
      rw [show t - -t = 2 * t by ring, abs_mul, abs_of_pos two_pos] at hb
      have habs : |t| = T := by linarith
      rcases abs_eq hT.le |>.mp habs with rfl | rfl
      · right; right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; right; exact ⟨rfl, by ring⟩
  · rintro (⟨ht, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hs⟩) <;> rw [ht, hs]
    · right; left
      rw [show -T + -T = -(2 * T) by ring, sub_self, abs_zero, abs_neg, abs_of_pos (by linarith)]
      constructor <;> ring
    · left; simp
    · right; left
      rw [sub_self, abs_zero, show T + T = 2 * T by ring, abs_of_pos (by linarith)]
      constructor <;> ring
    · right; right
      rw [add_neg_cancel, abs_zero, show T - -T = 2 * T by ring, abs_of_pos (by linarith)]
      constructor <;> ring
    · right; right
      rw [neg_add_cancel, abs_zero, show -T - T = -(2 * T) by ring, abs_neg,
        abs_of_pos (by linarith)]
      constructor <;> ring

private lemma foldTriangle_eq_half_iff {T t s : ℝ} (hT : 0 < T) :
    foldTriangle t s = (T / 2, -T / 2) ↔
      (t = T / 2 ∧ s = -T / 2) ∨ (t = -T / 2 ∧ s = T / 2) := by
  rw [foldTriangle_eq_abs]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : |t + s| = 0 := by linarith
    have hb : |t - s| = T := by linarith
    rw [abs_eq_zero] at ha
    have hts : s = -t := by linarith
    subst hts
    rw [show t - -t = 2 * t by ring, abs_mul, abs_of_pos two_pos] at hb
    have habs : |t| = T / 2 := by linarith
    rcases abs_eq (by linarith : 0 ≤ T / 2) |>.mp habs with rfl | rfl
    · left; exact ⟨rfl, by ring⟩
    · right; exact ⟨by ring, by ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [show T / 2 + -T / 2 = 0 by ring, abs_zero, show T / 2 - -T / 2 = T by ring,
        abs_of_pos hT]
      constructor <;> ring
    · rw [show -T / 2 + T / 2 = 0 by ring, abs_zero, show -T / 2 - T / 2 = -T by ring,
        abs_neg, abs_of_pos hT]
      constructor <;> ring

/-! ### Section 5: Theorem `\ref{signog}` — Positivity, negativity, boundaries, and sign change -/

private lemma two_mul_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma two_mul_sinh_mul_sinh (a b : ℝ) :
    2 * Real.sinh a * Real.sinh b = Real.cosh (a + b) - Real.cosh (a - b) := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

private lemma greensGmTriPos_diag_nonneg {T m u : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hw_le : Real.sqrt m * T ≤ Real.pi / 2) (hu0 : 0 ≤ u) (huT : u ≤ T) :
    0 ≤ greensGmTriPos T m u u ∧
      (Real.sqrt m * T < Real.pi / 2 → 0 < greensGmTriPos T m u u) ∧
      (Real.sqrt m * T = Real.pi / 2 →
        (greensGmTriPos T m u u = 0 ↔ u = 0 ∨ u = T)) := by
  set β := Real.sqrt m
  set w := β * T
  have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hw0 : 0 < w := mul_pos hβ hT
  have hw_pi : w < Real.pi := lt_of_le_of_lt hw_le (half_lt_self Real.pi_pos)
  have hsin_w : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 hw_pi
  have hsinh_w : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw0
  let h : ℝ → ℝ := fun x ↦
    (Real.cos x + Real.cos w) / Real.sin w + (Real.cosh x - Real.cosh w) / Real.sinh w
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hh_deriv : ∀ x, HasDerivAt h (-Real.sin x / Real.sin w + Real.sinh x / Real.sinh w) x :=
    fun x ↦ by
      have h1 := ((Real.hasDerivAt_cos x).add_const (Real.cos w)).div_const (Real.sin w)
      have h2 := ((Real.hasDerivAt_cosh x).sub_const (Real.cosh w)).div_const (Real.sinh w)
      convert h1.add h2 using 1
  have hh_anti : StrictAntiOn h (Icc 0 w) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 w) hh_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hh_deriv x).deriv]
    have hcomp := strictAntiOn_sin_div_sinh ⟨hx.1, le_trans hx.2.le hw_pi.le⟩
      ⟨hw0, hw_pi.le⟩ hx.2
    have hsinh_x : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
    have hlt : Real.sinh x / Real.sinh w < Real.sin x / Real.sin w := by
      rw [div_lt_div_iff₀ hsinh_w hsin_w]
      rw [div_lt_div_iff₀ hsinh_w hsinh_x] at hcomp
      linarith
    rw [neg_div]
    linarith
  have hh_even : ∀ x, h (-x) = h x := fun x ↦ by
    dsimp only [h]; rw [Real.cos_neg, Real.cosh_neg]
  have halg : 4 * β * greensGmTriPos T m u u = h (2 * β * u - w) := by
    rw [greensGmTriPos_def, show Real.sqrt m = β from rfl, show β * T = w from rfl]
    dsimp only [h]
    have hc := two_mul_cos_mul_cos (β * u) (β * (u - T))
    have hs := two_mul_sinh_mul_sinh (β * u) (β * (u - T))
    have ha1 : β * u + β * (u - T) = 2 * β * u - w := by dsimp [w]; ring
    have ha2 : β * u - β * (u - T) = w := by dsimp [w]; ring
    rw [ha1, ha2] at hc hs
    have hc' : Real.cos (β * u) * Real.cos (β * (u - T)) =
        (Real.cos (2 * β * u - w) + Real.cos w) / 2 := by linarith
    have hs' : Real.sinh (β * u) * Real.sinh (β * (u - T)) =
        (Real.cosh (2 * β * u - w) - Real.cosh w) / 2 := by linarith
    rw [hc', hs']
    field_simp [hβ.ne', hsin_w.ne', hsinh_w.ne']
    ring
  set y := 2 * β * u - w
  have hy_abs : |y| ≤ w := by
    rw [abs_le]; constructor <;> dsimp [y, w] <;> nlinarith [hβ]
  have hh_abs : h y = h |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, hh_even]
  have hhw : h w = 2 * Real.cos w / Real.sin w := by dsimp only [h]; ring
  have hge_w : h w ≤ h y := by
    rw [hh_abs]; exact hh_anti.antitoneOn ⟨abs_nonneg y, hy_abs⟩ ⟨hw0.le, le_rfl⟩ hy_abs
  have hcos_nn : 0 ≤ Real.cos w :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hw_le⟩
  have h_nn : 0 ≤ greensGmTriPos T m u u := by
    have h0 : 0 ≤ h w := by rw [hhw]; positivity
    nlinarith [hβ]
  refine ⟨h_nn, fun hw_lt ↦ ?_, fun hw_eq ↦ ?_⟩
  · have hcos_pos : 0 < Real.cos w :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw_lt⟩
    have hpos_w : 0 < h w := by rw [hhw]; positivity
    nlinarith [hβ]
  · have hhw0 : h w = 0 := by rw [hhw, hw_eq, Real.cos_pi_div_two]; simp
    constructor
    · intro h0
      have hy0 : h |y| = h w := by rw [← hh_abs, ← halg, h0, mul_zero, hhw0]
      have hy_eq : |y| = w := hh_anti.injOn ⟨abs_nonneg y, hy_abs⟩ ⟨hw0.le, le_rfl⟩ hy0
      rcases abs_eq hw0.le |>.mp hy_eq with hpos_y | hneg_y
      · right
        have : 2 * β * u = 2 * (β * T) := by dsimp [y, w] at hpos_y; linarith
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hβ.ne') (by linarith)
      · left
        have : 2 * β * u = 0 := by dsimp [y, w] at hneg_y; linarith
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hβ.ne')
    · rintro (rfl | hu_eq)
      · have hy_eq : y = -w := by dsimp [y, w]; ring
        have h0' : 4 * β * greensGmTriPos T m 0 0 = 0 := by rw [halg, hy_eq, hh_even, hhw0]
        exact (mul_eq_zero.mp h0').resolve_left (by positivity)
      · have hy_eq : y = w := by dsimp [y, w]; rw [hu_eq]; ring
        have h0' : 4 * β * greensGmTriPos T m u u = 0 := by rw [halg, hy_eq, hhw0]
        exact (mul_eq_zero.mp h0').resolve_left (by positivity)

private lemma greensGmTriPos_fundamental_sign {T m u v : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hw_le : Real.sqrt m * T ≤ Real.pi / 2) (hu0 : 0 ≤ u) (huT : u ≤ T)
    (huv1 : -u ≤ v) (huv2 : v ≤ u) :
    0 ≤ greensGmTriPos T m u v ∧
      (Real.sqrt m * T < Real.pi / 2 → 0 < greensGmTriPos T m u v) ∧
      (Real.sqrt m * T = Real.pi / 2 →
        (greensGmTriPos T m u v = 0 ↔
          (u, v) = (0, 0) ∨ (u, v) = (T, T) ∨ (u, v) = (T, -T))) := by
  set β := Real.sqrt m
  set w := β * T
  have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hw0 : 0 < w := mul_pos hβ hT
  have hw_pi : w < Real.pi := lt_of_le_of_lt hw_le (half_lt_self Real.pi_pos)
  have hsin_w : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 hw_pi
  have hsinh_w : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw0
  rcases le_or_gt v 0 with hv0 | hv0
  · have hbv_mem : β * v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by dsimp [w] at *; nlinarith, by linarith [Real.pi_pos, show β * v ≤ 0 by nlinarith]⟩
    have hbuT_mem : β * (u - T) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by dsimp [w] at *; nlinarith, by linarith [Real.pi_pos, show β * (u - T) ≤ 0 by nlinarith]⟩
    have ht1_nn : 0 ≤ Real.cos (β * v) * Real.cos (β * (u - T)) / Real.sin w :=
      div_nonneg (mul_nonneg (Real.cos_nonneg_of_mem_Icc hbv_mem)
        (Real.cos_nonneg_of_mem_Icc hbuT_mem)) hsin_w.le
    have ht2_nn : 0 ≤ Real.sinh (β * v) * Real.sinh (β * (u - T)) / Real.sinh w :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith))
        (Real.sinh_nonpos_iff.mpr (by nlinarith))) hsinh_w.le
    have hg_nn : 0 ≤ greensGmTriPos T m u v := by
      rw [greensGmTriPos_def]; exact div_nonneg (add_nonneg ht1_nn ht2_nn) (by positivity)
    refine ⟨hg_nn, fun hw_lt ↦ ?_, fun hw_eq ↦ ?_⟩
    · have hbv_Ioo : β * v ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by dsimp [w] at *; nlinarith,
          by linarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos hβ.le hv0]⟩
      have hbuT_Ioo : β * (u - T) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by dsimp [w] at *; nlinarith,
          by linarith [Real.pi_pos, show β * (u - T) ≤ 0 by nlinarith]⟩
      have ht1_pos : 0 < Real.cos (β * v) * Real.cos (β * (u - T)) / Real.sin w :=
        div_pos (mul_pos (Real.cos_pos_of_mem_Ioo hbv_Ioo) (Real.cos_pos_of_mem_Ioo hbuT_Ioo))
          hsin_w
      rw [greensGmTriPos_def]
      exact div_pos (add_pos_of_pos_of_nonneg ht1_pos ht2_nn) (by positivity)
    · rw [greensGmTriPos_def]
      have hzero : (Real.cos (β * v) * Real.cos (β * (u - T)) / Real.sin w +
          Real.sinh (β * v) * Real.sinh (β * (u - T)) / Real.sinh w) / (2 * β) = 0 ↔
          (Real.cos (β * v) = 0 ∨ Real.cos (β * (u - T)) = 0) ∧
            (Real.sinh (β * v) = 0 ∨ Real.sinh (β * (u - T)) = 0) := by
        rw [div_eq_zero_iff, or_iff_left (by positivity : (2 * β) ≠ 0),
          add_eq_zero_iff_of_nonneg ht1_nn ht2_nn, div_eq_zero_iff, div_eq_zero_iff,
          or_iff_left hsin_w.ne', or_iff_left hsinh_w.ne', mul_eq_zero, mul_eq_zero]
      rw [hzero]
      constructor
      · rintro ⟨hc_zero | hc_zero, _⟩
        · have hbv_eq : β * v = -(Real.pi / 2) := by
            by_contra hne
            exact (Real.cos_pos_of_mem_Ioo ⟨lt_of_le_of_ne hbv_mem.1 (Ne.symm hne),
              by linarith [Real.pi_pos, show β * v ≤ 0 by nlinarith]⟩).ne' hc_zero
          have hv_eq : v = -T :=
            mul_left_cancel₀ hβ.ne' (by
              rw [mul_neg]; dsimp [w] at hw_eq; linarith [hw_eq, hbv_eq])
          right; right; exact Prod.ext (by linarith) hv_eq
        · have hbu_eq : β * (u - T) = -(Real.pi / 2) := by
            by_contra hne
            exact (Real.cos_pos_of_mem_Ioo ⟨lt_of_le_of_ne hbuT_mem.1 (Ne.symm hne),
              by linarith [Real.pi_pos, show β * (u - T) ≤ 0 by nlinarith]⟩).ne' hc_zero
          have hu_eq : u = 0 := by
            have : β * (u - T) = -(β * T) := by linarith [hw_eq]
            exact (mul_eq_zero.mp (by linarith : β * u = 0)).resolve_left hβ.ne'
          left; exact Prod.ext hu_eq (by linarith)
      · rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact ⟨Or.inr (by rw [zero_sub, mul_neg, Real.cos_neg]; simpa [w] using
            (by rw [hw_eq, Real.cos_pi_div_two] : Real.cos w = 0)), Or.inl (by simp)⟩
        · exact ⟨Or.inl (by simpa [w] using (by rw [hw_eq, Real.cos_pi_div_two] : Real.cos w = 0)),
            Or.inr (by simp)⟩
        · exact ⟨Or.inl (by rw [mul_neg, Real.cos_neg]; simpa [w] using
            (by rw [hw_eq, Real.cos_pi_div_two] : Real.cos w = 0)), Or.inr (by simp)⟩
  · have hu_pos : 0 < u := lt_of_lt_of_le hv0 huv2
    have hdiag := greensGmTriPos_diag_nonneg hT hm0 hw_le hu0 huT
    rcases huv2.eq_or_lt with rfl | hv_lt
    · refine ⟨hdiag.1, hdiag.2.1, fun hw_eq ↦ ?_⟩
      rw [hdiag.2.2 hw_eq]; simp only [Prod.mk.injEq]
      constructor
      · rintro (rfl | rfl)
        · exact False.elim (lt_irrefl 0 hv0)
        · right; left; exact ⟨rfl, rfl⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact False.elim (by linarith)
        · right; exact h1
        · exact False.elim (by linarith)
    · let f : ℝ → ℝ := fun y ↦ greensGmTriPos T m u y
      let A : ℝ := Real.cos (β * (u - T)) / Real.sin w
      let B : ℝ := -Real.sinh (β * (u - T)) / Real.sinh w
      have hA_pos : 0 < A := div_pos (Real.cos_pos_of_mem_Ioo ⟨by dsimp [w] at *; nlinarith,
        by linarith [Real.pi_pos, show β * (u - T) ≤ 0 by nlinarith]⟩) hsin_w
      have hB_nn : 0 ≤ B :=
        div_nonneg (neg_nonneg.mpr (Real.sinh_nonpos_iff.mpr (by nlinarith))) hsinh_w.le
      have hfun : f = fun y ↦ (A * Real.cos (β * y) - B * Real.sinh (β * y)) / (2 * β) := by
        ext y; dsimp only [f, A, B]; rw [greensGmTriPos_def]; ring
      have hf_cont : Continuous f := by rw [hfun]; fun_prop
      have hf_deriv : ∀ y, HasDerivAt f (-(A * Real.sin (β * y) + B * Real.cosh (β * y)) / 2) y :=
        fun y ↦ by
          have hlin : HasDerivAt (fun z ↦ β * z) β y := by simpa using (hasDerivAt_id y).const_mul β
          have h1 : HasDerivAt (fun z ↦ A * Real.cos (β * z)) (A * (-Real.sin (β * y) * β)) y :=
            ((Real.hasDerivAt_cos (β * y)).comp y hlin).const_mul A
          have h2 : HasDerivAt (fun z ↦ B * Real.sinh (β * z)) (B * (Real.cosh (β * y) * β)) y :=
            ((Real.hasDerivAt_sinh (β * y)).comp y hlin).const_mul B
          rw [hfun]
          convert (h1.sub h2).div_const (2 * β) using 1
          field_simp [hβ.ne']; ring
      have hderiv_anti : StrictAntiOn (deriv f) (interior (Icc 0 u)) := by
        rw [interior_Icc]
        intro y₁ hy₁ y₂ hy₂ hy12
        rw [(hf_deriv y₁).deriv, (hf_deriv y₂).deriv]
        have hm1 : β * y₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, mul_pos hβ hy₁.1], by
            have : β * y₁ ≤ w := by dsimp [w]; nlinarith [hy₁.2]
            linarith⟩
        have hm2 : β * y₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, mul_pos hβ hy₂.1], by
            have : β * y₂ ≤ w := by dsimp [w]; nlinarith [hy₂.2]
            linarith⟩
        have hsin_lt : Real.sin (β * y₁) < Real.sin (β * y₂) :=
          Real.strictMonoOn_sin hm1 hm2 (mul_lt_mul_of_pos_left hy12 hβ)
        have hcosh_lt : Real.cosh (β * y₁) < Real.cosh (β * y₂) := by
          rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos hβ hy₁.1), abs_of_pos (mul_pos hβ hy₂.1)]
          exact mul_lt_mul_of_pos_left hy12 hβ
        nlinarith
      have hf_concave := hderiv_anti.strictConcaveOn_of_deriv (convex_Icc 0 u) hf_cont.continuousOn
      have hf0_nn : 0 ≤ f 0 := by
        dsimp only [f]
        rw [greensGmTriPos_def, mul_zero, Real.cos_zero, Real.sinh_zero, one_mul, zero_mul,
          zero_div, add_zero]
        exact div_nonneg hA_pos.le (by positivity)
      have ha : 0 < 1 - v / u := sub_pos.mpr ((div_lt_one hu_pos).mpr hv_lt)
      have hb : 0 < v / u := div_pos hv0 hu_pos
      have hcomb : (1 - v / u) • (0 : ℝ) + (v / u) • u = v := by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hu_pos.ne']
      have hlt := hf_concave.2 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu_pos.ne ha hb (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hlt
      have hf_pos : 0 < f v :=
        lt_of_le_of_lt (add_nonneg (mul_nonneg ha.le hf0_nn) (mul_nonneg hb.le hdiag.1)) hlt
      refine ⟨hf_pos.le, fun _ ↦ hf_pos, fun _ ↦ ⟨fun h0 ↦ absurd h0 hf_pos.ne', ?_⟩⟩
      rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨hu, hv⟩ <;> linarith

private lemma greensGm_eq_triPos_fold {T m t s : ℝ} (hm0 : 0 < m) :
    greensGm T m t s = greensGmTriPos T m (foldTriangle t s).1 (foldTriangle t s).2 := by
  rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h]

/-- Theorem `\ref{signog}` item 1 (`L439`): for `m ∈ (0, (π / (2 T))²)`, `G_m` is strictly
positive everywhere on `[-T, T] × [-T, T]`. -/
theorem greensGm_pos_of_pos_lt_pi_div_two_sq {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensGm T m t s := by
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  have hw_lt : Real.sqrt m * T < Real.pi / 2 := by
    have h1 := (Real.sqrt_lt' (by positivity)).mpr hm
    calc
      Real.sqrt m * T < Real.pi / (2 * T) * T := mul_lt_mul_of_pos_right h1 hT
      _ = Real.pi / 2 := by field_simp [hT.ne']
  rw [greensGm_eq_triPos_fold hm0]
  exact (greensGmTriPos_fundamental_sign hT hm0 hw_lt.le hfund.1 hfund.2.1 hfund.2.2.1
    hfund.2.2.2).2.1 hw_lt

/-- Green's kernel characterization for `(simp1)` in the strictly positive regime
`m ∈ (0, (π / (2 T))²)`. -/
theorem isGreensKernelTot1_greensGm_of_pos_lt_pi_div_two_sq {T m : ℝ} (hT : 0 < T)
    (hm0 : 0 < m) (hm : m < (Real.pi / (2 * T)) ^ 2) :
    IsGreensKernelTot1 T m 0 (greensGm T m) :=
  isGreensKernelTot1_greensGm hT (isNonResonantSimp_of_pos_lt_pi_div_two_sq hT hm0 hm)

/-- Theorem `\ref{signog}` item 2 (nonnegativity, `L440`): at `m = (π / (2 T))²`, `G_m ≥ 0`
everywhere on `[-T, T] × [-T, T]`. -/
theorem greensGm_nonneg_of_eq_pi_div_two_sq {T m : ℝ} (hT : 0 < T)
    (hm : m = (Real.pi / (2 * T)) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ greensGm T m t s := by
  subst hm
  have hm0 : 0 < (Real.pi / (2 * T)) ^ 2 := by positivity
  have hw_eq : Real.sqrt ((Real.pi / (2 * T)) ^ 2) * T = Real.pi / 2 := by
    rw [Real.sqrt_sq (by positivity)]; field_simp [hT.ne']
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  rw [greensGm_eq_triPos_fold hm0]
  exact (greensGmTriPos_fundamental_sign hT hm0 hw_eq.le hfund.1 hfund.2.1 hfund.2.2.1
    hfund.2.2.2).1

/-- Theorem `\ref{signog}` item 2 (zero locus, `L440`): at `m = (π / (2 T))²`, `G_m(t, s) = 0` on
`[-T, T] × [-T, T]` if and only if `(t, s) ∈ {(-T, -T), (0, 0), (T, T), (T, -T), (-T, T)}`. -/
theorem greensGm_eq_zero_iff_of_pi_div_two_sq {T m : ℝ} (hT : 0 < T)
    (hm : m = (Real.pi / (2 * T)) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensGm T m t s = 0 ↔
        (t, s) ∈ ({(-T, -T), (0, 0), (T, T), (T, -T), (-T, T)} : Set (ℝ × ℝ)) := by
  subst hm
  have hm0 : 0 < (Real.pi / (2 * T)) ^ 2 := by positivity
  have hw_eq : Real.sqrt ((Real.pi / (2 * T)) ^ 2) * T = Real.pi / 2 := by
    rw [Real.sqrt_sq (by positivity)]; field_simp [hT.ne']
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  rw [greensGm_eq_triPos_fold hm0]
  rw [(greensGmTriPos_fundamental_sign hT hm0 hw_eq.le hfund.1 hfund.2.1 hfund.2.2.1
    hfund.2.2.2).2.2 hw_eq]
  exact foldTriangle_mem_pos_boundary_iff hT

/-- Theorem `\ref{signog}` item 2 (strict positivity away from boundary zeros, `L440`): at
`m = (π / (2 T))²`, `0 < G_m(t, s)` for `(t, s) ∈ (I × I) \ P`. -/
theorem greensGm_pos_of_eq_pi_div_two_sq_of_not_mem {T m : ℝ} (hT : 0 < T)
    (hm : m = (Real.pi / (2 * T)) ^ 2) {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T)
    (hnot : (t, s) ∉ ({(-T, -T), (0, 0), (T, T), (T, -T), (-T, T)} : Set (ℝ × ℝ))) :
    0 < greensGm T m t s := by
  have hnn := greensGm_nonneg_of_eq_pi_div_two_sq hT hm t ht s hs
  exact lt_of_le_of_ne hnn fun h0 ↦
    hnot ((greensGm_eq_zero_iff_of_pi_div_two_sq hT hm t ht s hs).mp h0.symm)

private lemma greensGmTriNeg_fundamental_sign {T m u v : ℝ} (hT : 0 < T) (hm0 : m < 0)
    (hw_le : Real.sqrt (-m) * T ≤ 2 * tanCothRoot) (hu0 : 0 ≤ u) (huT : u ≤ T)
    (huv1 : -u ≤ v) (huv2 : v ≤ u) :
    greensGmTriNeg T m u v ≤ 0 ∧
      (Real.sqrt (-m) * T < 2 * tanCothRoot → greensGmTriNeg T m u v < 0) ∧
      (Real.sqrt (-m) * T = 2 * tanCothRoot →
        (greensGmTriNeg T m u v = 0 ↔ u = T / 2 ∧ v = -T / 2)) := by
  set α := Real.sqrt (-m)
  set w := α * T
  have hα : 0 < α := Real.sqrt_pos.mpr (neg_pos.mpr hm0)
  have hw0 : 0 < w := mul_pos hα hT
  have hw_pi : w < Real.pi := lt_of_le_of_lt hw_le two_mul_tanCothRoot_mem_Ioo.2
  have hsin_w : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 hw_pi
  have hsinh_w : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw0
  rcases le_or_gt 0 v with hv0 | hv0
  · have hsin1 : 0 ≤ Real.sin (α * v) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by
      have : α * v ≤ w := by dsimp [w]; nlinarith
      linarith [hw_pi])
    have hsin2 : Real.sin (α * (u - T)) ≤ 0 := by
      rw [show α * (u - T) = -(α * (T - u)) by ring, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by
        have : α * (T - u) ≤ w := by dsimp [w]; nlinarith
        linarith [hw_pi])
    have ht1_np : Real.sin (α * v) * Real.sin (α * (u - T)) / Real.sin w ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hsin1 hsin2) hsin_w.le
    have ht2_pos : 0 < Real.cosh (α * v) * Real.cosh (α * (u - T)) / Real.sinh w :=
      div_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) hsinh_w
    have hneg : greensGmTriNeg T m u v < 0 := by
      rw [greensGmTriNeg_def]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_lt ht1_np ht2_pos)) (by positivity)
    refine ⟨hneg.le, fun _ ↦ hneg, fun _ ↦ ⟨fun h0 ↦ absurd h0 hneg.ne, fun h ↦ by linarith⟩⟩
  · set x₁ := -α * v
    set x₂ := α * (T - u)
    have hx₁_pos : 0 < x₁ := by dsimp [x₁]; nlinarith
    have hx₂_nn : 0 ≤ x₂ := by dsimp [x₂]; nlinarith
    have hsum_le : x₁ + x₂ ≤ w := by dsimp [x₁, x₂, w]; nlinarith
    have hx₁_mem : x₁ ∈ Icc 0 Real.pi := ⟨hx₁_pos.le, by linarith [hw_pi]⟩
    have hx₂_mem : x₂ ∈ Icc 0 Real.pi := ⟨hx₂_nn, by linarith [hw_pi]⟩
    have hg₁ := sin_div_cosh_le_peak hx₁_mem
    have hg₂ := sin_div_cosh_le_peak hx₂_mem
    have hg₁_nn : 0 ≤ Real.sin x₁ / Real.cosh x₁ :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx₁_mem.1 hx₁_mem.2) (Real.cosh_pos _).le
    have hg₂_nn : 0 ≤ Real.sin x₂ / Real.cosh x₂ :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx₂_mem.1 hx₂_mem.2) (Real.cosh_pos _).le
    have hpeak_pos : 0 < Real.sin tanCothRoot / Real.cosh tanCothRoot :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi tanCothRoot_mem_Ioo.1
        (lt_trans tanCothRoot_mem_Ioo.2 (half_lt_self Real.pi_pos))) (Real.cosh_pos _)
    have hprod_le : (Real.sin x₁ / Real.cosh x₁) * (Real.sin x₂ / Real.cosh x₂) ≤
        Real.sin (2 * tanCothRoot) / Real.sinh (2 * tanCothRoot) := by
      rw [← sin_div_cosh_peak_sq, sq]; exact mul_le_mul hg₁.1 hg₂.1 hg₂_nn hpeak_pos.le
    have h2c_le : Real.sin (2 * tanCothRoot) / Real.sinh (2 * tanCothRoot) ≤
        Real.sin w / Real.sinh w :=
      strictAntiOn_sin_div_sinh.antitoneOn
        ⟨hw0, hw_pi.le⟩ ⟨two_mul_tanCothRoot_mem_Ioo.1, two_mul_tanCothRoot_mem_Ioo.2.le⟩ hw_le
    have hscale : 0 < Real.cosh x₁ * Real.cosh x₂ / Real.sin w :=
      div_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) hsin_w
    have htri_eq : greensGmTriNeg T m u v =
        (Real.cosh x₁ * Real.cosh x₂ / Real.sin w) / (2 * α) *
          ((Real.sin x₁ / Real.cosh x₁) * (Real.sin x₂ / Real.cosh x₂) -
            Real.sin w / Real.sinh w) := by
      rw [greensGmTriNeg_def, show Real.sqrt (-m) = α from rfl, show α * T = w from rfl]
      have ha1 : α * v = -x₁ := by dsimp [x₁]; ring
      have ha2 : α * (u - T) = -x₂ := by dsimp [x₂]; ring
      rw [ha1, ha2, Real.sin_neg, Real.sin_neg, Real.cosh_neg, Real.cosh_neg]
      have hc1 : Real.cosh x₁ ≠ 0 := (Real.cosh_pos _).ne'
      have hc2 : Real.cosh x₂ ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hα.ne', hsin_w.ne', hsinh_w.ne', hc1, hc2]
    have h_le : greensGmTriNeg T m u v ≤ 0 := by
      rw [htri_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hscale.le (by positivity))
        (sub_nonpos.mpr (hprod_le.trans h2c_le))
    refine ⟨h_le, fun hw_lt ↦ ?_, fun hw_eq ↦ ?_⟩
    · have h2c_lt := strictAntiOn_sin_div_sinh ⟨hw0, hw_pi.le⟩
        ⟨two_mul_tanCothRoot_mem_Ioo.1, two_mul_tanCothRoot_mem_Ioo.2.le⟩ hw_lt
      rw [htri_eq]
      exact mul_neg_of_pos_of_neg (div_pos hscale (by positivity))
        (sub_neg.mpr (lt_of_le_of_lt hprod_le h2c_lt))
    · have hzero : greensGmTriNeg T m u v = 0 ↔
          (Real.sin x₁ / Real.cosh x₁) * (Real.sin x₂ / Real.cosh x₂) =
            (Real.sin tanCothRoot / Real.cosh tanCothRoot) ^ 2 := by
        rw [htri_eq, mul_eq_zero, or_iff_right (div_pos hscale (by positivity)).ne',
          sub_eq_zero, hw_eq, sin_div_cosh_peak_sq]
      rw [hzero]
      constructor
      · intro hprod_eq
        have h_eq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ Real.sin tanCothRoot / Real.cosh tanCothRoot →
            b ≤ Real.sin tanCothRoot / Real.cosh tanCothRoot →
            a * b = (Real.sin tanCothRoot / Real.cosh tanCothRoot) ^ 2 →
            a = Real.sin tanCothRoot / Real.cosh tanCothRoot := by
          intro a b ha0 hb0 ha_le hb_le hab
          by_contra hne
          have hlt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
            (lt_of_le_of_ne ha_le hne) hb_le ha0 hpeak_pos
          rw [← sq] at hlt
          exact hlt.ne hab
        have hx1_eq := hg₁.2.mp (h_eq hg₁_nn hg₂_nn hg₁.1 hg₂.1 hprod_eq)
        have hx2_eq := hg₂.2.mp (h_eq hg₂_nn hg₁_nn hg₂.1 hg₁.1 (by linarith))
        have hv_eq : v = -T / 2 := by
          have : -α * v = α * T / 2 := by dsimp [x₁] at hx1_eq; dsimp [w] at hw_eq; linarith
          exact mul_left_cancel₀ hα.ne' (by linarith)
        have hu_eq : u = T / 2 := by
          have : α * (T - u) = α * T / 2 := by dsimp [x₂] at hx2_eq; dsimp [w] at hw_eq; linarith
          exact mul_left_cancel₀ hα.ne' (by linarith : α * u = α * (T / 2))
        exact ⟨hu_eq, hv_eq⟩
      · rintro ⟨rfl, rfl⟩
        have hx1_eq : x₁ = tanCothRoot := by dsimp [x₁]; dsimp [w] at hw_eq; linarith
        have hx2_eq : x₂ = tanCothRoot := by dsimp [x₂]; dsimp [w] at hw_eq; linarith
        rw [hx1_eq, hx2_eq, sq]

private lemma greensGm_eq_triNeg_fold {T m t s : ℝ} (hm0 : m < 0) :
    greensGm T m t s = greensGmTriNeg T m (foldTriangle t s).1 (foldTriangle t s).2 := by
  rw [greensGm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hm0 h]

/-- Theorem `\ref{signog}` item 3 (`L447`): for `m ∈ (-(2 \overline{c} / T)², 0)`, `G_m` is
strictly negative everywhere on `[-T, T] × [-T, T]`. -/
theorem greensGm_neg_of_neg_gt {T m : ℝ} (hT : 0 < T)
    (hm_lo : -(2 * tanCothRoot / T) ^ 2 < m) (hm_hi : m < 0) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m t s < 0 := by
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  have hw_lt : Real.sqrt (-m) * T < 2 * tanCothRoot := by
    have h1 : Real.sqrt (-m) < 2 * tanCothRoot / T :=
      (Real.sqrt_lt' (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT)).mpr (by linarith)
    calc
      Real.sqrt (-m) * T < (2 * tanCothRoot / T) * T := mul_lt_mul_of_pos_right h1 hT
      _ = 2 * tanCothRoot := div_mul_cancel₀ _ hT.ne'
  rw [greensGm_eq_triNeg_fold hm_hi]
  exact (greensGmTriNeg_fundamental_sign hT hm_hi hw_lt.le hfund.1 hfund.2.1 hfund.2.2.1
    hfund.2.2.2).2.1 hw_lt

/-- Theorem `\ref{signog}` item 4 (nonpositivity, `L458`): at `m = -(2 \overline{c} / T)²`,
`G_m ≤ 0` everywhere on `[-T, T] × [-T, T]`. -/
theorem greensGm_nonpos_of_eq_neg_c {T m : ℝ} (hT : 0 < T)
    (hm : m = -(2 * tanCothRoot / T) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensGm T m t s ≤ 0 := by
  subst hm
  have hm0 : -(2 * tanCothRoot / T) ^ 2 < 0 :=
    neg_lt_zero.mpr (sq_pos_of_pos (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT))
  have hw_eq : Real.sqrt (-(-(2 * tanCothRoot / T) ^ 2)) * T = 2 * tanCothRoot := by
    rw [neg_neg, Real.sqrt_sq (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT).le,
      div_mul_cancel₀ _ hT.ne']
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  rw [greensGm_eq_triNeg_fold hm0]
  exact (greensGmTriNeg_fundamental_sign hT hm0 hw_eq.le hfund.1 hfund.2.1 hfund.2.2.1
    hfund.2.2.2).1

/-- Theorem `\ref{signog}` item 4 (boundary zeros, `L458`): at `m = -(2 \overline{c} / T)²`,
`G_m(t, s) = 0` on `[-T, T] × [-T, T]` if and only if `(t, s) ∈ {(T/2, -T/2), (-T/2, T/2)}`. -/
theorem greensGm_boundary_neg_c_zero {T m : ℝ} (hT : 0 < T)
    (hm : m = -(2 * tanCothRoot / T) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensGm T m t s = 0 ↔ (t = T / 2 ∧ s = -T / 2) ∨ (t = -T / 2 ∧ s = T / 2) := by
  subst hm
  have hm0 : -(2 * tanCothRoot / T) ^ 2 < 0 :=
    neg_lt_zero.mpr (sq_pos_of_pos (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT))
  have hw_eq : Real.sqrt (-(-(2 * tanCothRoot / T) ^ 2)) * T = 2 * tanCothRoot := by
    rw [neg_neg, Real.sqrt_sq (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT).le,
      div_mul_cancel₀ _ hT.ne']
  intro t ht s hs
  have hfund := foldTriangle_mem_fundamental ht hs
  rw [greensGm_eq_triNeg_fold hm0, (greensGmTriNeg_fundamental_sign hT hm0 hw_eq.le hfund.1
    hfund.2.1 hfund.2.2.1 hfund.2.2.2).2.2 hw_eq]
  have hp_pair : (foldTriangle t s).1 = T / 2 ∧ (foldTriangle t s).2 = -T / 2 ↔
      foldTriangle t s = (T / 2, -T / 2) := by
    cases foldTriangle t s; simp [Prod.mk.injEq]
  rw [hp_pair]
  exact foldTriangle_eq_half_iff hT

private lemma exists_mem_Ioo_ne_of_continuous_pos {T a : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) {s₀ : ℝ} (hs₀ : s₀ ∈ symInterval T) (hpos : 0 < f s₀) :
    ∃ s ∈ Ioo (-T) T, s ≠ a ∧ 0 < f s := by
  rw [mem_symInterval_iff] at hs₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (Ioi_mem_nhds hpos))
  let δ : ℝ := min ε T / 2
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by dsimp only [δ]; linarith [min_le_left ε T]
  have hδT : δ < T := by dsimp only [δ]; linarith [min_le_right ε T]
  rcases le_or_gt s₀ 0 with hs0 | hs0
  · refine if h : s₀ + δ / 2 = a then ⟨s₀ + δ, ⟨by linarith, by linarith⟩, by linarith,
      hball (by rw [Real.dist_eq, show s₀ + δ - s₀ = δ by ring, abs_of_pos hδ0]; exact hδε)⟩
    else ⟨s₀ + δ / 2, ⟨by linarith, by linarith⟩, h,
      hball (by rw [Real.dist_eq, show s₀ + δ / 2 - s₀ = δ / 2 by ring,
        abs_of_pos (half_pos hδ0)]; linarith)⟩
  · refine if h : s₀ - δ / 2 = a then ⟨s₀ - δ, ⟨by linarith, by linarith⟩, by linarith,
      hball (by rw [Real.dist_eq, show s₀ - δ - s₀ = -δ by ring, abs_neg,
        abs_of_pos hδ0]; exact hδε)⟩
    else ⟨s₀ - δ / 2, ⟨by linarith, by linarith⟩, h,
      hball (by rw [Real.dist_eq, show s₀ - δ / 2 - s₀ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ0)]; linarith)⟩

/-- Theorem `\ref{signog}` item 5 (`L460`): for every non-resonant `m` outside
`[-(2 \overline{c} / T)², (π / (2 T))²]`, `G_m` changes sign on `[-T, T] × [-T, T]`. -/
theorem greensGm_sign_change_outside {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm_out : m < -(2 * tanCothRoot / T) ^ 2 ∨ (Real.pi / (2 * T)) ^ 2 < m) :
    (∃ t₁ ∈ symInterval T, ∃ s₁ ∈ symInterval T, 0 < greensGm T m t₁ s₁) ∧
      (∃ t₂ ∈ symInterval T, ∃ s₂ ∈ symInterval T, greensGm T m t₂ s₂ < 0) := by
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  rcases hm_out with hm_neg | hm_pos
  · have hm_lt0 : m < 0 := lt_trans hm_neg
      (neg_lt_zero.mpr (sq_pos_of_pos (div_pos two_mul_tanCothRoot_mem_Ioo.1 hT)))
    have hh_mem : T / 2 ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
    have hnh_mem : -T / 2 ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
    have hex_neg : ∃ s₂ ∈ symInterval T, greensGm T m (T / 2) s₂ < 0 := by
      by_contra hno
      push Not at hno
      have hint_nn : 0 ≤ ∫ s in (-T)..T, greensGm T m (T / 2) s :=
        intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ hno r (mem_symInterval_iff.mpr hr)
      rw [integral_greensGm_eq_inv hT hm (T / 2) hh_mem] at hint_nn
      linarith [one_div_neg.mpr hm_lt0]
    obtain ⟨s₂, hs₂, hlt2⟩ := hex_neg
    refine ⟨?_, ⟨T / 2, hh_mem, s₂, hs₂, hlt2⟩⟩
    by_contra hno
    push Not at hno
    set m₁ := -(2 * tanCothRoot / T) ^ 2
    have hres := greensGm_resolvent_eq hT hm (isNonResonantSimp_neg_two_mul_tanCothRoot_div_sq hT)
      (T / 2) hh_mem (-T / 2) hnh_mem
    have hm₁_zero : greensGm T m₁ (T / 2) (-T / 2) = 0 :=
      (greensGm_boundary_neg_c_zero hT rfl (T / 2) hh_mem (-T / 2) hnh_mem).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨r₀, hr₀_Ioo, hr₀_ne, hr₀_neg⟩ := exists_mem_Ioo_ne_of_continuous_pos (a := -T / 2) hT
      (((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).neg) hs₂
      (neg_pos.mpr hlt2)
    have hr₀_mem : r₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨hr₀_Ioo.1.le, hr₀_Ioo.2.le⟩
    have hm₁_r₀_neg : greensGm T m₁ (T / 2) r₀ < 0 := by
      refine lt_of_le_of_ne (greensGm_nonpos_of_eq_neg_c hT rfl (T / 2) hh_mem r₀ hr₀_mem) ?_
      intro h0
      rcases (greensGm_boundary_neg_c_zero hT rfl (T / 2) hh_mem r₀ hr₀_mem).mp h0 with
        ⟨_, hr0⟩ | ⟨_, _⟩
      · exact hr₀_ne hr0
      · linarith
    let g : ℝ → ℝ := fun r ↦ greensGm T m₁ (T / 2) r * greensGm T m (-r) (-T / 2)
    have hg_cont : Continuous g :=
      ((greensGm_continuous T m₁).comp (continuous_const.prodMk continuous_id)).mul
        ((greensGm_continuous T m).comp (continuous_neg.prodMk continuous_const))
    have hg_nn : ∀ r ∈ Ioc (-T) T, (0 : ℝ) ≤ g r := fun r hr ↦
      mul_nonneg_of_nonpos_of_nonpos
        (greensGm_nonpos_of_eq_neg_c hT rfl (T / 2) hh_mem r
          (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩))
        (hno (-r) (mem_symInterval_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (-T / 2) hnh_mem)
    have hg_r₀_pos : (0 : ℝ) < g r₀ := by
      have hneg : greensGm T m (-r₀) (-T / 2) = greensGm T m r₀ (T / 2) := by
        simpa [show -(T / 2) = -T / 2 by ring] using greensGm_neg_neg T m r₀ (T / 2)
      have heq : g r₀ = greensGm T m₁ (T / 2) r₀ * greensGm T m (T / 2) r₀ := by
        dsimp only [g]; rw [hneg, greensGm_symm T m r₀ (T / 2)]
      rw [heq]; exact mul_pos_of_neg_of_neg hm₁_r₀_neg (neg_pos.mp hr₀_neg)
    have hint_pos : 0 < ∫ r in (-T)..T, g r := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : -T < T) continuousOn_const hg_cont.continuousOn hg_nn
        ⟨r₀, ⟨hr₀_Ioo.1.le, hr₀_Ioo.2.le⟩, hg_r₀_pos⟩
    have hmul_pos : 0 < (m₁ - m) * ∫ r in (-T)..T, g r :=
      mul_pos (sub_pos.mpr hm_neg) hint_pos
    have hlhs_np : greensGm T m (T / 2) (-T / 2) ≤ 0 := hno (T / 2) hh_mem (-T / 2) hnh_mem
    have hg_int_eq : (∫ r in (-T)..T, greensGm T m₁ (T / 2) r * greensGm T m (-r) (-T / 2)) =
        ∫ r in (-T)..T, g r := rfl
    rw [hm₁_zero, hg_int_eq] at hres
    linarith
  · have hm_gt0 : 0 < m := lt_of_le_of_lt (sq_nonneg _) hm_pos
    have hex_pos : ∃ s₁ ∈ symInterval T, 0 < greensGm T m 0 s₁ := by
      by_contra hno
      push Not at hno
      have hint_nn : 0 ≤ ∫ s in (-T)..T, -greensGm T m 0 s :=
        intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
          neg_nonneg.mpr (hno r (mem_symInterval_iff.mpr hr))
      rw [intervalIntegral.integral_neg, integral_greensGm_eq_inv hT hm 0 h0_mem] at hint_nn
      linarith [one_div_pos.mpr hm_gt0]
    obtain ⟨s₁, hs₁, hgt1⟩ := hex_pos
    refine ⟨⟨0, h0_mem, s₁, hs₁, hgt1⟩, ?_⟩
    by_contra hno
    push Not at hno
    set m₀ := (Real.pi / (2 * T)) ^ 2
    have hres := greensGm_resolvent_eq hT (isNonResonantSimp_pi_div_two_sq hT) hm 0 h0_mem 0 h0_mem
    have hm₀_zero : greensGm T m₀ 0 0 = 0 :=
      (greensGm_eq_zero_iff_of_pi_div_two_sq hT rfl 0 h0_mem 0 h0_mem).mpr (by simp)
    obtain ⟨r₀, hr₀_Ioo, hr₀_ne, hr₀_pos⟩ := exists_mem_Ioo_ne_of_continuous_pos (a := 0) hT
      ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)) hs₁ hgt1
    have hnr₀_mem : -r₀ ∈ symInterval T :=
      mem_symInterval_iff.mpr ⟨by linarith [hr₀_Ioo.2], by linarith [hr₀_Ioo.1]⟩
    have hm₀_nr₀_pos : 0 < greensGm T m₀ (-r₀) 0 := by
      refine greensGm_pos_of_eq_pi_div_two_sq_of_not_mem hT rfl hnr₀_mem h0_mem ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
        exact hr₀_ne (by linarith)
    let g : ℝ → ℝ := fun r ↦ greensGm T m 0 r * greensGm T m₀ (-r) 0
    have hg_cont : Continuous g :=
      ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).mul
        ((greensGm_continuous T m₀).comp (continuous_neg.prodMk continuous_const))
    have hg_nn : ∀ r ∈ Ioc (-T) T, (0 : ℝ) ≤ g r := fun r hr ↦
      mul_nonneg (hno 0 h0_mem r (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩))
        (greensGm_nonneg_of_eq_pi_div_two_sq hT rfl (-r)
          (mem_symInterval_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩) 0 h0_mem)
    have hint_pos : 0 < ∫ r in (-T)..T, g r := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : -T < T) continuousOn_const hg_cont.continuousOn hg_nn
        ⟨r₀, ⟨hr₀_Ioo.1.le, hr₀_Ioo.2.le⟩, mul_pos hr₀_pos hm₀_nr₀_pos⟩
    have hmul_pos : 0 < (m - m₀) * ∫ r in (-T)..T, g r :=
      mul_pos (sub_pos.mpr hm_pos) hint_pos
    have h00_nn : 0 ≤ greensGm T m 0 0 := hno 0 h0_mem 0 h0_mem
    have hg_int_eq : (∫ r in (-T)..T, greensGm T m 0 r * greensGm T m₀ (-r) 0) =
        ∫ r in (-T)..T, g r := rfl
    rw [hm₀_zero, hg_int_eq] at hres
    linarith

end Papers.arxiv_2601_13291
