module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omatharv Bharat Vaidya, Ashwin Vinod,
   Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho, "ExpertMuon-Compass:
   Alignment-Guided Step Sizes for Mixture-of-Experts Training", arXiv:2610.04140 (v1),
   https://arxiv.org/abs/2610.04140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04140.Defs
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spectral and Lipschitz Properties of the Five-Step Newton-Schulz Map

This module establishes scalar polynomial bounds, SVD spectral representation, rank
preservation, spectral and Frobenius norm bounds, Compass direction preservation, and
Jordan-Wielandt block-dilation Frobenius Lipschitz continuity for `nsMap`.

## Main declarations

* `nsPolyReal_pos_of_pos`, `nsPolyReal_nonneg_of_nonneg`, `nsPolyReal_le_of_mem_Icc`,
  `nsPoly5_mem_Icc`, `nsPoly5_pos_of_pos`, `nsPoly5_zero`, `nsPoly5_one_bounds`,
  `abs_deriv_nsPolyReal_le`, `abs_nsPolyReal_sub_le`: scalar bounds and Lipschitz continuity.
* `nsStep_svd`, `nsMap_svd`, `rank_nsMap_eq`, `spectralNorm_nsMap_le`, `frobenius_norm_nsMap_le`,
  `compassUpdate_svd_eq`, `compassUpdate_div_norm_eq`: SVD action, norm/rank bounds, and scaling.
* `frobenius_norm_aeval_nsPoly_sub_le`, `blockDilation_nsStep_eq`, `frobenius_norm_nsStep_sub_le`,
  `frobenius_norm_nsMap_sub_le`, `prop_cth_polynomial`: Frobenius Lipschitz bounds.

## Source correspondence

Formalizes `arXiv:2610.04140v1`:
* `theory_supplement.tex`: Section `sec:cth-polynomial`, Proposition `prop:cth-polynomial`,
  Equations `eq:cth-spectral`, `eq:cth-nslip`, `eq:cth-oneiter`, `eq:cth-pmax`, `eq:cth-plip`,
  `eq:cth-symlip`, `eq:cth-rectlip`.
* `Main_Chapters/06-supplementary.tex`: Equation `eq:direction-property`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04140

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Scalar Quintic Polynomial Bounds -/

section ScalarPolynomial

/-- The quintic Newton-Schulz polynomial vanishes at `0`. -/
theorem nsPolyReal_zero : nsPolyReal 0 = 0 := by rw [nsPolyReal_def]; norm_num

/-- Positivity of `nsPolyReal x` for `x > 0`, via positive quadratic factorization. -/
theorem nsPolyReal_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < nsPolyReal x := by
  rw [nsPolyReal_def]
  have hfac : 3.4445 * x - 4.7750 * x ^ 3 + 2.0315 * x ^ 5 =
      x * (2.0315 * (x ^ 2 - 4775 / 4063) ^ 2 + 5189382 / 8126000) := by ring
  exact hfac ▸ mul_pos hx (by positivity)

/-- Nonnegativity of `nsPolyReal x` for `x ≥ 0`. -/
theorem nsPolyReal_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ nsPolyReal x :=
  hx.eq_or_lt.elim (fun h ↦ h ▸ nsPolyReal_zero.ge) fun h ↦ (nsPolyReal_pos_of_pos h).le

private lemma hasDerivAt_nsPolyReal (x : ℝ) :
    HasDerivAt nsPolyReal (10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445) x := by
  rw [show nsPolyReal = fun t : ℝ ↦ 3.4445 * t - 4.7750 * t ^ 3 + 2.0315 * t ^ 5 from
    funext nsPolyReal_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ (3.4445 : ℝ) * t) (3.4445 * 1) x :=
    HasDerivAt.const_mul (3.4445 : ℝ) (hasDerivAt_id x)
  have h3 : HasDerivAt (fun t : ℝ ↦ (4.7750 : ℝ) * t ^ 3) (4.7750 * ((3 : ℕ) * x ^ 2)) x :=
    HasDerivAt.const_mul (4.7750 : ℝ) (by simpa using hasDerivAt_pow 3 x)
  have h5 : HasDerivAt (fun t : ℝ ↦ (2.0315 : ℝ) * t ^ 5) (2.0315 * ((5 : ℕ) * x ^ 4)) x :=
    HasDerivAt.const_mul (2.0315 : ℝ) (by simpa using hasDerivAt_pow 5 x)
  convert (h1.sub h3).add h5 using 1; ring

private lemma deriv_nsPolyReal (x : ℝ) :
    deriv nsPolyReal x = 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 :=
  (hasDerivAt_nsPolyReal x).deriv

private lemma differentiable_nsPolyReal : Differentiable ℝ nsPolyReal :=
  fun x ↦ (hasDerivAt_nsPolyReal x).differentiableAt

private lemma deriv_nsPolyReal_nonneg_of_le_05545 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.5545) :
    0 ≤ deriv nsPolyReal x := by
  rw [deriv_nsPolyReal]
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ (0.5545 : ℝ) ^ 2 := by nlinarith
  have hid : 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 =
      (10.1575 * (0.5545 ^ 2) ^ 2 - 14.325 * 0.5545 ^ 2 + 3.4445) +
        (0.5545 ^ 2 - x ^ 2) * (14.325 - 10.1575 * (0.5545 ^ 2 + x ^ 2)) := by ring
  have hval : 0 ≤ 10.1575 * (0.5545 : ℝ) ^ 2 ^ 2 - 14.325 * 0.5545 ^ 2 + 3.4445 := by norm_num
  have hfac : 0 ≤ 14.325 - 10.1575 * (0.5545 ^ 2 + x ^ 2) := by linarith
  rw [hid]; nlinarith

private lemma deriv_nsPolyReal_nonpos_of_mem_05546_105 {x : ℝ}
    (hx0 : 0.5546 ≤ x) (hx1 : x ≤ 1.05) : deriv nsPolyReal x ≤ 0 := by
  rw [deriv_nsPolyReal]
  let a : ℝ := (0.5546 : ℝ) ^ 2; let b : ℝ := (1.05 : ℝ) ^ 2
  have hya : a ≤ x ^ 2 := by dsimp [a]; nlinarith
  have hyb : x ^ 2 ≤ b := by dsimp [b]; nlinarith
  have hid : 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 =
      (10.1575 * a ^ 2 - 14.325 * a + 3.4445) + (x ^ 2 - a) * (10.1575 * (a + b) - 14.325) -
        10.1575 * (x ^ 2 - a) * (b - x ^ 2) := by ring
  have hga : 10.1575 * a ^ 2 - 14.325 * a + 3.4445 ≤ 0 := by dsimp [a]; norm_num
  have hs : 10.1575 * (a + b) - 14.325 ≤ 0 := by dsimp [a, b]; norm_num
  have h1 : (x ^ 2 - a) * (10.1575 * (a + b) - 14.325) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hya) hs
  have h2 : 0 ≤ 10.1575 * (x ^ 2 - a) * (b - x ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hya)) (sub_nonneg.mpr hyb)
  linarith

private lemma deriv_nsPolyReal_nonneg_of_ge_10502 {x : ℝ} (hx0 : 1.0502 ≤ x) :
    0 ≤ deriv nsPolyReal x := by
  rw [deriv_nsPolyReal]
  have hy0 : (1.0502 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hid : 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 =
      (10.1575 * (1.0502 ^ 2) ^ 2 - 14.325 * 1.0502 ^ 2 + 3.4445) +
        (x ^ 2 - 1.0502 ^ 2) * (10.1575 * (x ^ 2 + 1.0502 ^ 2) - 14.325) := by ring
  have hval : 0 ≤ 10.1575 * (1.0502 : ℝ) ^ 2 ^ 2 - 14.325 * 1.0502 ^ 2 + 3.4445 := by norm_num
  have hfac : 0 ≤ 10.1575 * (x ^ 2 + 1.0502 ^ 2) - 14.325 := by linarith
  rw [hid]; nlinarith

private lemma antitoneOn_nsPolyReal_05546_105 :
    AntitoneOn nsPolyReal (Set.Icc (0.5546 : ℝ) 1.05) :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) differentiable_nsPolyReal.continuous.continuousOn
    differentiable_nsPolyReal.differentiableOn fun _ hx ↦
      deriv_nsPolyReal_nonpos_of_mem_05546_105 (interior_subset hx).1 (interior_subset hx).2

private lemma monotoneOn_nsPolyReal_10502_121 :
    MonotoneOn nsPolyReal (Set.Icc (1.0502 : ℝ) 1.21) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) differentiable_nsPolyReal.continuous.continuousOn
    differentiable_nsPolyReal.differentiableOn fun _ hx ↦
      deriv_nsPolyReal_nonneg_of_ge_10502 (interior_subset hx).1

/-- Upper bound `nsPolyReal x ≤ 1.21` on `[0, 1.21]` (`eq:cth-pmax`). -/
theorem nsPolyReal_le_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1.21) :
    nsPolyReal x ≤ 1.21 := by
  by_cases h1 : x ≤ 0.5545
  · have hm : MonotoneOn nsPolyReal (Set.Icc (0 : ℝ) 0.5545) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) differentiable_nsPolyReal.continuous.continuousOn
        differentiable_nsPolyReal.differentiableOn fun _ hx ↦
          deriv_nsPolyReal_nonneg_of_le_05545 (interior_subset hx).1 (interior_subset hx).2
    exact (hm ⟨hx0, h1⟩ ⟨by norm_num, by norm_num⟩ h1).trans (by rw [nsPolyReal_def]; norm_num)
  · push Not at h1
    by_cases h2 : x ≤ 0.5546
    · rw [nsPolyReal_def]
      have hx3 : (0.5545 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
      have hx5 : x ^ 5 ≤ (0.5546 : ℝ) ^ 5 := pow_le_pow_left₀ hx0 h2 5
      nlinarith
    · push Not at h2
      by_cases h3 : x ≤ 1.05
      · exact (antitoneOn_nsPolyReal_05546_105 ⟨by norm_num, by norm_num⟩ ⟨h2.le, h3⟩
          h2.le).trans (by rw [nsPolyReal_def]; norm_num)
      · push Not at h3
        by_cases h4 : x ≤ 1.0502
        · rw [nsPolyReal_def]
          have hx3 : (1.05 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h3.le 3
          have hx5 : x ^ 5 ≤ (1.0502 : ℝ) ^ 5 := pow_le_pow_left₀ hx0 h4 5
          nlinarith
        · push Not at h4
          exact (monotoneOn_nsPolyReal_10502_121 ⟨h4.le, hx1⟩ ⟨by norm_num, by norm_num⟩
            hx1).trans (by rw [nsPolyReal_def]; norm_num)

private lemma iter_nsPolyReal_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1.21) (k : ℕ) :
    0 ≤ nsPolyReal^[k] x ∧ nsPolyReal^[k] x ≤ 1.21 := by
  induction k with
  | zero => exact ⟨hx0, hx1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨nsPolyReal_nonneg_of_nonneg ih.1, nsPolyReal_le_of_mem_Icc ih.1 ih.2⟩

/-- `[0, 1.21]` invariance of the fivefold iterate `nsPoly5` (`prop:cth-polynomial`). -/
theorem nsPoly5_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1.21) :
    0 ≤ nsPoly5 x ∧ nsPoly5 x ≤ 1.21 :=
  (nsPoly5_def x).symm ▸ iter_nsPolyReal_mem_Icc hx0 hx1 5

/-- Strict positivity of `nsPoly5 x` for `x > 0`. -/
theorem nsPoly5_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < nsPoly5 x := by
  rw [nsPoly5_def]
  exact nsPolyReal_pos_of_pos (nsPolyReal_pos_of_pos (nsPolyReal_pos_of_pos
    (nsPolyReal_pos_of_pos (nsPolyReal_pos_of_pos hx))))

/-- Vanishing of `nsPoly5` at `0`. -/
theorem nsPoly5_zero : nsPoly5 0 = 0 := by
  rw [nsPoly5_def]
  change nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal 0)))) = 0
  simp only [nsPolyReal_zero]

/-- Numerical enclosure `0.69 < nsPoly5 1 < 0.70` (`theory_supplement.tex:359`). -/
theorem nsPoly5_one_bounds : 0.69 < nsPoly5 1 ∧ nsPoly5 1 < 0.70 := by
  rw [nsPoly5_def]
  change (0.69 : ℝ) < nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal 1)))) ∧
    nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal (nsPolyReal 1)))) < 0.70
  have hmono : ∀ {a b : ℝ}, 1.0502 ≤ a → a ≤ b → b ≤ 1.21 → nsPolyReal a ≤ nsPolyReal b :=
    fun ha hab hb ↦ monotoneOn_nsPolyReal_10502_121 ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  have hanti : ∀ {a b : ℝ}, 0.5546 ≤ a → a ≤ b → b ≤ 1.05 → nsPolyReal b ≤ nsPolyReal a :=
    fun ha hab hb ↦ antitoneOn_nsPolyReal_05546_105 ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  have hp1 : nsPolyReal 1 = 0.701 := by rw [nsPolyReal_def]; norm_num
  have hp2 : (1.1136 : ℝ) ≤ nsPolyReal 0.701 ∧ nsPolyReal 0.701 ≤ 1.1137 := by
    rw [nsPolyReal_def]; norm_num
  have hp3 : (0.7206 : ℝ) ≤ nsPolyReal (nsPolyReal 0.701) ∧
      nsPolyReal (nsPolyReal 0.701) ≤ 0.7209 :=
    ⟨(by rw [nsPolyReal_def]; norm_num : (0.7206 : ℝ) ≤ nsPolyReal 1.1136).trans
        (hmono (by norm_num) hp2.1 (hp2.2.trans (by norm_num))),
      (hmono (by linarith [hp2.1]) hp2.2 (by norm_num)).trans (by rw [nsPolyReal_def]; norm_num)⟩
  have hp4 : (1.0896 : ℝ) ≤ nsPolyReal (nsPolyReal (nsPolyReal 0.701)) ∧
      nsPolyReal (nsPolyReal (nsPolyReal 0.701)) ≤ 1.0902 :=
    ⟨(by rw [nsPolyReal_def]; norm_num : (1.0896 : ℝ) ≤ nsPolyReal 0.7209).trans
        (hanti (by linarith [hp3.1]) hp3.2 (by norm_num)),
      (hanti (by norm_num) hp3.1 (by linarith [hp3.2])).trans (by rw [nsPolyReal_def]; norm_num)⟩
  rw [hp1]
  exact ⟨(by rw [nsPolyReal_def]; norm_num : (0.69 : ℝ) < nsPolyReal 1.0896).trans_le
      (hmono (by norm_num) hp4.1 (by linarith [hp4.2])),
    (hmono (by linarith [hp4.1]) hp4.2 (by norm_num)).trans_lt (by rw [nsPolyReal_def]; norm_num)⟩

/-- Derivative bound `|p'(x)| ≤ 4.25` on `[-1.21, 1.21]`. -/
theorem abs_deriv_nsPolyReal_le {x : ℝ} (hx : x ∈ Set.Icc (-1.21 : ℝ) 1.21) :
    |deriv nsPolyReal x| ≤ 4.25 := by
  rw [deriv_nsPolyReal]
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ (1.21 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
  have hlow : -(4.25 : ℝ) ≤ 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 := by
    have hcomp : 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 + 4.25 =
        10.1575 * (x ^ 2 - 14325 / 20315) ^ 2 + (7.6945 - 14.325 ^ 2 / 40.63) := by ring
    have hsq : 0 ≤ 10.1575 * (x ^ 2 - 14325 / 20315 : ℝ) ^ 2 := by positivity
    have hconst : 0 ≤ (7.6945 - 14.325 ^ 2 / 40.63 : ℝ) := by norm_num
    linarith
  have hup : 10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445 ≤ 4.25 := by
    let b : ℝ := (1.21 : ℝ) ^ 2
    have hid : (10.1575 * b ^ 2 - 14.325 * b + 3.4445) -
          (10.1575 * (x ^ 2) ^ 2 - 14.325 * x ^ 2 + 3.4445) =
        (b - x ^ 2) * (10.1575 * (b + x ^ 2) - 14.325) := by ring
    have hgb : 10.1575 * b ^ 2 - 14.325 * b + 3.4445 ≤ 4.25 := by dsimp [b]; norm_num
    have hs : 0 ≤ 10.1575 * b - 14.325 := by dsimp [b]; norm_num
    nlinarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-- Lipschitz bound `|p(x) - p(y)| ≤ 4.25 |x - y|` on `[-1.21, 1.21]` (`eq:cth-plip`). -/
theorem abs_nsPolyReal_sub_le {x y : ℝ}
    (hx : x ∈ Set.Icc (-1.21 : ℝ) 1.21) (hy : y ∈ Set.Icc (-1.21 : ℝ) 1.21) :
    |nsPolyReal x - nsPolyReal y| ≤ 4.25 * |x - y| := by
  have h := (convex_Icc (-1.21 : ℝ) 1.21).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ differentiable_nsPolyReal z)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_nsPolyReal_le hz) hy hx
  simpa only [Real.norm_eq_abs] using h

end ScalarPolynomial

/-! ### 2. Full SVD Spectral Representation and Norm/Rank Bounds -/

section SVDSpectral

private lemma sigmaMatrix_mulVec_apply {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin (min m n) → ℝ) (v : Fin n → ℝ) (i : Fin m) :
    ((⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix *ᵥ v) i =
      if hi : i.1 < n then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ * v ⟨i.1, hi⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [Matrix.FullSVD.sigmaMatrix_apply]
    · intro j _ hj
      simp [Matrix.FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 from fun h ↦ hi (h ▸ j.2)]

/-- One quintic Newton-Schulz step acts entrywise on singular values (`eq:cth-oneiter`). -/
theorem nsStep_svd {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (min m n) → ℝ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hX : X = U * (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix * Vᵀ) :
    nsStep X = U * (⟨U, nsPolyReal ∘ σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix * Vᵀ := by
  let S : Matrix (Fin m) (Fin n) ℝ := (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  let d : Fin m → ℝ := fun i ↦ if hi : i.1 < n then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0
  have hSS : S * Sᵀ = Matrix.diagonal d := by
    ext i₁ i₂; change (S *ᵥ S i₂) i₁ = Matrix.diagonal d i₁ i₂
    rw [sigmaMatrix_mulVec_apply, Matrix.diagonal_apply]
    by_cases h12 : i₁ = i₂
    · subst h12; by_cases hi : i₁.1 < n <;> simp [S, d, Matrix.FullSVD.sigmaMatrix_apply, hi, sq]
    · by_cases hi : i₁.1 < n
      · simp [S, Matrix.FullSVD.sigmaMatrix_apply, hi, h12,
          show i₂.1 ≠ i₁.1 from fun h ↦ h12 (Fin.ext h).symm]
      · simp [hi, h12]
  have hXXt : X * Xᵀ = U * Matrix.diagonal d * Uᵀ := by
    rw [hX]
    calc (U * S * Vᵀ) * (U * S * Vᵀ)ᵀ
        = U * S * (Vᵀ * V) * Sᵀ * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by
          rw [hVtV, Matrix.mul_one, show U * S * Sᵀ * Uᵀ = U * (S * Sᵀ) * Uᵀ by
            simp only [Matrix.mul_assoc], hSS]
  have hXXt2 : (X * Xᵀ) * (X * Xᵀ) = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
    rw [hXXt]
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
        = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; funext i; exact (sq (d i)).symm
  let w : Fin m → ℝ := fun i ↦ -4.7750 * d i + 2.0315 * d i ^ 2
  have hcomb : (-4.7750 : ℝ) • (X * Xᵀ) + (2.0315 : ℝ) • ((X * Xᵀ) * (X * Xᵀ)) =
      U * Matrix.diagonal w * Uᵀ := by
    rw [hXXt2, hXXt, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, w]
    split_ifs <;> ring
  have hterm2 : ((-4.7750 : ℝ) • (X * Xᵀ) + (2.0315 : ℝ) • ((X * Xᵀ) * (X * Xᵀ))) * X =
      U * (Matrix.diagonal w * S) * Vᵀ := by
    rw [hcomb, hX]
    calc (U * Matrix.diagonal w * Uᵀ) * (U * S * Vᵀ)
        = U * Matrix.diagonal w * (Uᵀ * U) * S * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal w * S) * Vᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [nsStep_def, hterm2]
  conv_lhs => lhs; rw [hX, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, S,
    Matrix.FullSVD.sigmaMatrix_apply, Function.comp_apply, w, d]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp only [hij, j.2, ↓reduceDIte, nsPolyReal_def]; ring
  · simp [hij]

private lemma iterate_nsStep_svd {m n : ℕ} {εNS : ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (k : ℕ) :
    nsStep^[k] (nsInit εNS A) =
      D.U * (⟨D.U, fun i ↦ nsPolyReal^[k] (D.s i / (‖A‖ + εNS)), D.V⟩ :
        Matrix.FullSVD m n).sigmaMatrix * D.Vᵀ := by
  let σ₀ : Fin (min m n) → ℝ := fun i ↦ D.s i / (‖A‖ + εNS)
  have hinit : nsInit εNS A =
      D.U * (⟨D.U, σ₀, D.V⟩ : Matrix.FullSVD m n).sigmaMatrix * D.Vᵀ := by
    rw [nsInit_def]; conv_lhs => rhs; rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.FullSVD.sigmaMatrix_apply, σ₀]
    by_cases h : (i : ℕ) = (j : ℕ)
    · simp only [h, ↓reduceDIte]; ring
    · simp [h]
  induction k with
  | zero => exact hinit
  | succ k ih =>
    have hs : (nsPolyReal ∘ fun i ↦ nsPolyReal^[k] (σ₀ i)) =
        fun i ↦ nsPolyReal^[k + 1] (σ₀ i) :=
      funext fun i ↦ (Function.iterate_succ_apply' nsPolyReal k (σ₀ i)).symm
    rw [Function.iterate_succ_apply', nsStep_svd hD.1 hD.2.1 ih, hs]

/-- Exact SVD spectral action of `nsMap` (`eq:cth-spectral`). -/
theorem nsMap_svd {m n : ℕ} (εNS : ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    nsMap εNS A =
      D.U * (⟨D.U, fun i ↦ nsPoly5 (D.s i / (‖A‖ + εNS)), D.V⟩ :
        Matrix.FullSVD m n).sigmaMatrix * D.Vᵀ := by
  rw [nsMap_eq_iterate]
  simpa only [nsPoly5_def] using iterate_nsStep_svd (εNS := εNS) hD 5

private lemma frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ r : ι, ∑ c : κ, A r c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq (A r c)).symm

private lemma singularValue_div_mem_Icc {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (i : Fin (min m n)) :
    0 ≤ D.s i / (‖A‖ + εNS) ∧ D.s i / (‖A‖ + εNS) ≤ 1 := by
  have hden : 0 < ‖A‖ + εNS := add_pos_of_nonneg_of_pos (norm_nonneg A) hε
  have hsum : ∑ k : Fin (min m n), D.s k ^ 2 = ‖A‖ ^ 2 :=
    (frobenius_norm_sq_eq_sum_sq A).symm ▸ hD.toOrderedThinSVD.1.sum_sq_eq_sum_sq_entries
  have hle_sq : D.s i ^ 2 ≤ ‖A‖ ^ 2 :=
    hsum ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg (D.s k)) (Finset.mem_univ i)
  have hle : D.s i ≤ ‖A‖ := (sq_le_sq₀ (hD.2.2.1 i) (norm_nonneg A)).mp hle_sq
  exact ⟨div_nonneg (hD.2.2.1 i) hden.le, (div_le_one hden).mpr (hle.trans (by linarith))⟩

private lemma isOrthonormalCols_of_mem_orthogonalGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : U.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU)

private lemma spectralNorm_sigmaMatrix_le {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) {σ : Fin (min m n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hσ : ∀ i, |σ i| ≤ c) :
    Matrix.spectralNorm (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix ≤ c := by
  let S : Matrix (Fin m) (Fin n) ℝ := (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin m, ‖(S.toEuclideanLin x).ofLp i‖ ^ 2 ≤
      if hi : i.1 < n then c ^ 2 * ‖x.ofLp ⟨i.1, hi⟩‖ ^ 2 else 0 := fun i ↦ by
    change ‖(S *ᵥ x.ofLp) i‖ ^ 2 ≤ _; rw [sigmaMatrix_mulVec_apply]
    split_ifs with hi
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ _) 2) (sq_nonneg _)
    · simp
  calc ∑ i : Fin m, ‖(S.toEuclideanLin x).ofLp i‖ ^ 2
      ≤ ∑ i : Fin m, if hi : i.1 < n then c ^ 2 * ‖x.ofLp ⟨i.1, hi⟩‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < n),
          if hi : i.1 < n then c ^ 2 * ‖x.ofLp ⟨i.1, hi⟩‖ ^ 2 else 0 :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp [show ¬ i.1 < n by simpa using hi]).symm
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c ^ 2 * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    _ ≤ ∑ j : Fin n, c ^ 2 * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
    _ = c ^ 2 * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by rw [Finset.mul_sum]

private lemma spectralNorm_iter_nsStep_nsInit_le {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (nsStep^[k] (nsInit εNS A)) ≤ 1.21 := by
  let D := Matrix.canonicalFullSVD A
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  rw [iterate_nsStep_svd hD k, Matrix.mul_assoc,
    (isOrthonormalCols_of_mem_orthogonalGroup hD.1).spectralNorm_mul_left,
    (isOrthonormalCols_of_mem_orthogonalGroup hD.2.1).spectralNorm_mul_transpose_right]
  refine spectralNorm_sigmaMatrix_le D.U D.V (by norm_num) fun i ↦ ?_
  have hs := singularValue_div_mem_Icc hε hD i
  have hm := iter_nsPolyReal_mem_Icc hs.1 (hs.2.trans (by norm_num)) k
  exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩

private lemma rank_sigmaMatrix {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin (min m n) → ℝ) :
    (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix.rank =
      (Finset.univ.filter fun i : Fin (min m n) ↦ σ i ≠ 0).card := by
  let S : Matrix (Fin m) (Fin n) ℝ := (⟨U, σ, V⟩ : Matrix.FullSVD m n).sigmaMatrix
  let g : Fin m → ℝ := fun i ↦ if hi : i.1 < n then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0
  have hrange :
      LinearMap.range S.toEuclideanLin = LinearMap.range (Matrix.diagonal g).toEuclideanLin := by
    ext y; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      let zf : Fin m → ℝ := fun i ↦ if hi : i.1 < n then x.ofLp ⟨i.1, hi⟩ else 0
      refine ⟨WithLp.toLp 2 zf, ?_⟩; ext i
      change ((Matrix.diagonal g) *ᵥ zf) i = (S *ᵥ x.ofLp) i
      rw [Matrix.mulVec_diagonal, sigmaMatrix_mulVec_apply]
      by_cases hi : i.1 < n <;> simp [g, zf, hi]
    · rintro ⟨z, rfl⟩
      let xf : Fin n → ℝ := fun j ↦ if hj : j.1 < m then z.ofLp ⟨j.1, hj⟩ else 0
      refine ⟨WithLp.toLp 2 xf, ?_⟩; ext i
      change (S *ᵥ xf) i = ((Matrix.diagonal g) *ᵥ z.ofLp) i
      rw [Matrix.mulVec_diagonal, sigmaMatrix_mulVec_apply]
      by_cases hi : i.1 < n <;> simp [g, xf, hi, i.2]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_diagonal, Fintype.card_subtype]
  refine Finset.card_bij
    (fun (i : Fin m) hi ↦ ⟨i.1, Nat.lt_min.2 ⟨i.2, by
      by_contra h; exact (Finset.mem_filter.mp hi).2 (by simp [g, h])⟩⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hi_n : i.1 < n := by by_contra h; exact (Finset.mem_filter.mp hi).2 (by simp [g, h])
      simpa [g, hi_n] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
    (fun k hk ↦ ⟨Fin.castLE (min_le_left m n) k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [g, lt_of_lt_of_le k.2 (min_le_right m n)] using (Finset.mem_filter.mp hk).2⟩,
      Fin.ext rfl⟩)

/-- Rank preservation under `nsMap` (`prop:cth-polynomial`). -/
theorem rank_nsMap_eq {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS) (A : Matrix (Fin m) (Fin n) ℝ) :
    (nsMap εNS A).rank = A.rank := by
  let D := Matrix.canonicalFullSVD A
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  let S₅ := (⟨D.U, fun i ↦ nsPoly5 (D.s i / (‖A‖ + εNS)), D.V⟩ :
    Matrix.FullSVD m n).sigmaMatrix
  rw [nsMap_svd εNS hD, Matrix.mul_assoc,
    (isOrthonormalCols_of_mem_orthogonalGroup hD.1).rank_mul_left,
    ← Matrix.rank_transpose (S₅ * D.Vᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    (isOrthonormalCols_of_mem_orthogonalGroup hD.2.1).rank_mul_left, Matrix.rank_transpose,
    rank_sigmaMatrix, ← hD.toOrderedThinSVD.card_pos_eq_rank]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hden : 0 < ‖A‖ + εNS := add_pos_of_nonneg_of_pos (norm_nonneg A) hε
  constructor
  · intro hne; by_contra hle
    have hs0 : D.s i = 0 := le_antisymm (not_lt.mp hle) (hD.2.2.1 i)
    rw [hs0, zero_div, nsPoly5_zero] at hne; exact hne rfl
  · exact fun hpos ↦ (nsPoly5_pos_of_pos (div_pos hpos hden)).ne'

/-- Spectral norm bound `‖nsMap εNS A‖_op ≤ 1.21` (`prop:cth-polynomial`). -/
theorem spectralNorm_nsMap_le {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm (nsMap εNS A) ≤ 1.21 :=
  (nsMap_eq_iterate εNS A).symm ▸ spectralNorm_iter_nsStep_nsInit_le hε A 5

/-- Frobenius norm bound `‖nsMap εNS A‖_F ≤ 1.21 * √(rank A)` (`prop:cth-polynomial`). -/
theorem frobenius_norm_nsMap_le {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖nsMap εNS A‖ ≤ 1.21 * Real.sqrt (A.rank : ℝ) := by
  let D := Matrix.canonicalFullSVD A
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  let t : Fin (min m n) → ℝ := fun i ↦ nsPoly5 (D.s i / (‖A‖ + εNS))
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1.21 := fun i ↦
    let hs := singularValue_div_mem_Icc hε hD i; nsPoly5_mem_Icc hs.1 (hs.2.trans (by norm_num))
  have hcompact : (⟨D.U, t, D.V⟩ : Matrix.FullSVD m n).toThin.IsCompactSVD (nsMap εNS A) := by
    refine ⟨hD.toOrderedThinSVD.1.1, hD.toOrderedThinSVD.1.2.1, fun i ↦ (ht i).1, ?_⟩
    rw [Matrix.FullSVD.toThin_eval, Matrix.FullSVD.eval_def]; exact nsMap_svd εNS hD
  have hsum : ∑ i : Fin (min m n), t i ^ 2 = ‖nsMap εNS A‖ ^ 2 :=
    (frobenius_norm_sq_eq_sum_sq (nsMap εNS A)).symm ▸ hcompact.sum_sq_eq_sum_sq_entries
  have hfilt : ∑ i : Fin (min m n), t i ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ 0 < D.s i), t i ^ 2 := by
    symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · simp [t, le_antisymm (not_lt.mp hi) (hD.2.2.1 i), nsPoly5_zero]
  have hcard : (Finset.univ.filter (fun i : Fin (min m n) ↦ 0 < D.s i)).card = A.rank := by
    rw [← hD.toOrderedThinSVD.card_pos_eq_rank]
    congr 1
  have hbound : ‖nsMap εNS A‖ ^ 2 ≤ (A.rank : ℝ) * 1.21 ^ 2 := by
    rw [← hsum, hfilt, ← hcard]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (ht i).1 (ht i).2 2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  calc ‖nsMap εNS A‖ = Real.sqrt (‖nsMap εNS A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((A.rank : ℝ) * 1.21 ^ 2) := Real.sqrt_le_sqrt hbound
    _ = 1.21 * Real.sqrt (A.rank : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num), mul_comm]

/-- SVD scaling identity for the Compass expert update (`eq:direction-property`). -/
theorem compassUpdate_svd_eq {ι : Type*} [Fintype ι] {m n : ℕ}
    (εCos εScore τ lam s : ℝ) (O G : ι → Matrix (Fin m) (Fin n) ℝ) (e : ι)
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD (O e)) :
    compassUpdate εCos εScore τ lam s O G e =
      s • (D.U *
        ((familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e *
          scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e)) •
          D.sigmaMatrix) *
        D.Vᵀ) := by
  rw [compassUpdate_def]; conv_lhs => rhs; rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
  rw [mul_assoc s, mul_smul]; congr 1; rw [← Matrix.smul_mul, ← Matrix.mul_smul]

/-- Normalized direction preservation for the Compass expert update (`eq:direction-property`). -/
theorem compassUpdate_div_norm_eq {ι : Type*} [Fintype ι] {m n : ℕ}
    (εCos εScore τ lam s : ℝ) (O G : ι → Matrix (Fin m) (Fin n) ℝ) (e : ι)
    (hs : 0 < s)
    (hκ : 0 < familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e *
      scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e)) :
    (1 / ‖compassUpdate εCos εScore τ lam s O G e‖) • compassUpdate εCos εScore τ lam s O G e =
      (1 / ‖O e‖) • O e := by
  rw [compassUpdate_def, mul_assoc s]
  set r := s * (familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e *
    scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e))
  have hr : 0 < r := mul_pos hs hκ
  by_cases hO : O e = 0
  · simp [hO]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
    congr 1; field_simp [hr.ne', norm_ne_zero_iff.mpr hO]

end SVDSpectral

/-! ### 3. Block-Dilation Frobenius Lipschitz Continuity -/

section BlockDilationLipschitz

private lemma aeval_diagonal_nsPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    Polynomial.aeval (Matrix.diagonal d) nsPoly =
      Matrix.diagonal (fun i ↦ nsPolyReal (d i)) := by
  simp only [nsPoly_def, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [nsPolyReal_def]
  · simp [hij]

private lemma isHermitian_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : Matrix.IsHermitian K) :
    K = (Matrix.IsHermitian.eigenvectorUnitary hK : Matrix ι ι ℝ) *
      Matrix.diagonal (Matrix.IsHermitian.eigenvalues hK) *
      (Matrix.IsHermitian.eigenvectorUnitary hK : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.spectral_theorem

private lemma aeval_isHermitian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : Matrix.IsHermitian K) :
    Polynomial.aeval K nsPoly =
      (Matrix.IsHermitian.eigenvectorUnitary hK : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ nsPolyReal (Matrix.IsHermitian.eigenvalues hK i)) *
        (Matrix.IsHermitian.eigenvectorUnitary hK : Matrix ι ι ℝ)ᵀ := by
  let U := Matrix.IsHermitian.eigenvectorUnitary hK
  have hspec : K = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
      (Matrix.diagonal (Matrix.IsHermitian.eigenvalues hK)) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hK.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Polynomial.aeval_algHom_apply (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U),
    aeval_diagonal_nsPoly, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma unitary_isOrthonormalCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    (U : Matrix ι ι ℝ).IsOrthonormalCols ∧ ((U : Matrix ι ι ℝ)ᵀ).IsOrthonormalCols := by
  have h1 : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff).mp U.prop
  have h2 : (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff').mp U.prop
  exact ⟨Matrix.isOrthonormalCols_iff.mpr h2,
    Matrix.isOrthonormalCols_iff.mpr (by simpa [Matrix.transpose_transpose] using h1)⟩

/-- Frobenius Lipschitz bound for `nsPoly` on Hermitian matrices with eigenvalues in
`[-1.21, 1.21]` (`eq:cth-symlip`). -/
theorem frobenius_norm_aeval_nsPoly_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K₁ K₂ : Matrix ι ι ℝ} (hK₁ : Matrix.IsHermitian K₁) (hK₂ : Matrix.IsHermitian K₂)
    (h₁ : ∀ i : ι, Matrix.IsHermitian.eigenvalues hK₁ i ∈ Set.Icc (-1.21 : ℝ) 1.21)
    (h₂ : ∀ j : ι, Matrix.IsHermitian.eigenvalues hK₂ j ∈ Set.Icc (-1.21 : ℝ) 1.21) :
    ‖Polynomial.aeval K₁ nsPoly - Polynomial.aeval K₂ nsPoly‖ ≤ 4.25 * ‖K₁ - K₂‖ := by
  let Q₁ : Matrix ι ι ℝ := (Matrix.IsHermitian.eigenvectorUnitary hK₁ : Matrix ι ι ℝ)
  let Q₂ : Matrix ι ι ℝ := (Matrix.IsHermitian.eigenvectorUnitary hK₂ : Matrix ι ι ℝ)
  let θ₁ := Matrix.IsHermitian.eigenvalues hK₁; let θ₂ := Matrix.IsHermitian.eigenvalues hK₂
  let C : Matrix ι ι ℝ := Q₁ᵀ * Q₂
  have hQ₁ := unitary_isOrthonormalCols (Matrix.IsHermitian.eigenvectorUnitary hK₁)
  have hQ₂ := unitary_isOrthonormalCols (Matrix.IsHermitian.eigenvectorUnitary hK₂)
  have hL : ∀ M : Matrix ι ι ℝ, Q₁ᵀ * (Q₁ * M * Q₁ᵀ) * Q₂ = M * C := fun M ↦
    calc Q₁ᵀ * (Q₁ * M * Q₁ᵀ) * Q₂ = (Q₁ᵀ * Q₁) * M * (Q₁ᵀ * Q₂) := by simp only [Matrix.mul_assoc]
      _ = M * C := by rw [Matrix.isOrthonormalCols_iff.mp hQ₁.1, Matrix.one_mul]
  have hR : ∀ N : Matrix ι ι ℝ, Q₁ᵀ * (Q₂ * N * Q₂ᵀ) * Q₂ = C * N := fun N ↦
    calc Q₁ᵀ * (Q₂ * N * Q₂ᵀ) * Q₂ = (Q₁ᵀ * Q₂) * N * (Q₂ᵀ * Q₂) := by simp only [Matrix.mul_assoc]
      _ = C * N := by rw [Matrix.isOrthonormalCols_iff.mp hQ₂.1, Matrix.mul_one]
  have hdiffK : Q₁ᵀ * (K₁ - K₂) * Q₂ = Matrix.diagonal θ₁ * C - C * Matrix.diagonal θ₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => lhs; rw [isHermitian_spectral_eq hK₁]
    conv_lhs => rhs; rw [isHermitian_spectral_eq hK₂]
    rw [hL, hR]
  have hdiffP : Q₁ᵀ * (Polynomial.aeval K₁ nsPoly - Polynomial.aeval K₂ nsPoly) * Q₂ =
      Matrix.diagonal (fun i ↦ nsPolyReal (θ₁ i)) * C -
        C * Matrix.diagonal (fun j ↦ nsPolyReal (θ₂ j)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, aeval_isHermitian_eq hK₁, aeval_isHermitian_eq hK₂,
      hL, hR]
  have hconj : ∀ M : Matrix ι ι ℝ, ‖Q₁ᵀ * M * Q₂‖ = ‖M‖ := fun M ↦ by
    conv_lhs => rw [show Q₂ = (Q₂ᵀ)ᵀ from (Matrix.transpose_transpose Q₂).symm]
    rw [hQ₂.2.frobenius_norm_mul_transpose_right, hQ₁.2.frobenius_norm_mul_left_eq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← hconj (Polynomial.aeval K₁ nsPoly - Polynomial.aeval K₂ nsPoly),
    ← hconj (K₁ - K₂), hdiffP, hdiffK, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [show nsPolyReal (θ₁ i) * C i j - C i j * nsPolyReal (θ₂ j) =
      (nsPolyReal (θ₁ i) - nsPolyReal (θ₂ j)) * C i j by ring,
    show θ₁ i * C i j - C i j * θ₂ j = (θ₁ i - θ₂ j) * C i j by ring, mul_pow, mul_pow,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_nsPolyReal_sub_le (h₁ i) (h₂ j)) 2

/-- Jordan-Wielandt block dilation intertwines `nsStep` and `nsPoly`. -/
theorem blockDilation_nsStep_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Polynomial.aeval (Matrix.blockDilation X) nsPoly = Matrix.blockDilation (nsStep X) := by
  let D := Matrix.blockDilation X
  have hD2 : D ^ 2 = Matrix.fromBlocks (X * Xᵀ) 0 0 (Xᵀ * X) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.blockDilation_sq X
  have hD3 : D ^ 3 = Matrix.blockDilation ((X * Xᵀ) * X) := by
    rw [pow_succ, hD2]
    simp only [D, Matrix.blockDilation_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD4 : D ^ 4 = Matrix.fromBlocks ((X * Xᵀ) * (X * Xᵀ)) 0 0 ((Xᵀ * X) * (Xᵀ * X)) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hD2, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hD5 : D ^ 5 = Matrix.blockDilation (((X * Xᵀ) * (X * Xᵀ)) * X) := by
    rw [pow_succ, hD4]
    simp only [D, Matrix.blockDilation_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [nsPoly_def, map_add, map_sub, map_mul, map_mul, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X_pow,
    Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, hD3, hD5, sub_eq_add_neg, ← neg_smul,
    ← Matrix.blockDilation_smul, ← Matrix.blockDilation_smul, ← Matrix.blockDilation_smul,
    ← Matrix.blockDilation_add, ← Matrix.blockDilation_add, nsStep_def]
  congr 1; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, add_assoc]

private lemma abs_eigenvalue_le_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Matrix.IsHermitian B) (i : ι) :
    |Matrix.IsHermitian.eigenvalues hB i| ≤ Matrix.spectralNorm B := by
  have hlin : B.toEuclideanLin (Matrix.IsHermitian.eigenvectorBasis hB i) =
      (Matrix.IsHermitian.eigenvalues hB i) • (Matrix.IsHermitian.eigenvectorBasis hB i) := by
    ext j; exact congrFun (Matrix.IsHermitian.mulVec_eigenvectorBasis hB i) j
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm B
    (Matrix.IsHermitian.eigenvectorBasis hB i)
  rw [hlin, norm_smul, Real.norm_eq_abs] at hle
  simpa only [(Matrix.IsHermitian.eigenvectorBasis hB).orthonormal.1 i, mul_one] using hle

private lemma blockDilation_sub {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.blockDilation U - Matrix.blockDilation V = Matrix.blockDilation (U - V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ V,
    ← neg_one_smul ℝ (Matrix.blockDilation V), ← Matrix.blockDilation_smul,
    ← Matrix.blockDilation_add]

/-- Frobenius Lipschitz continuity of one Newton-Schulz step on `{‖X‖_op ≤ 1.21}`
(`eq:cth-rectlip`). -/
theorem frobenius_norm_nsStep_sub_le {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ}
    (hX : Matrix.spectralNorm X ≤ 1.21) (hY : Matrix.spectralNorm Y ≤ 1.21) :
    ‖nsStep X - nsStep Y‖ ≤ 4.25 * ‖X - Y‖ := by
  have heig : ∀ {Z : Matrix (Fin m) (Fin n) ℝ}, Matrix.spectralNorm Z ≤ 1.21 → ∀ i,
      Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_blockDilation Z) i ∈
        Set.Icc (-1.21 : ℝ) 1.21 := fun {Z} hZ i ↦ by
    have h2 : Matrix.spectralNorm (Matrix.blockDilation Z) = Matrix.spectralNorm Z := by
      rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
      exact Matrix.l2_opNorm_blockDilation Z
    exact abs_le.mp ((abs_eigenvalue_le_spectralNorm _ i).trans (h2 ▸ hZ))
  have hlip := frobenius_norm_aeval_nsPoly_sub_le (Matrix.isHermitian_blockDilation X)
    (Matrix.isHermitian_blockDilation Y) (heig hX) (heig hY)
  rw [blockDilation_nsStep_eq X, blockDilation_nsStep_eq Y, blockDilation_sub,
    blockDilation_sub] at hlip
  have hsq : 2 * ‖nsStep X - nsStep Y‖ ^ 2 ≤ 2 * (4.25 * ‖X - Y‖) ^ 2 := by
    calc 2 * ‖nsStep X - nsStep Y‖ ^ 2
        = ‖Matrix.blockDilation (nsStep X - nsStep Y)‖ ^ 2 :=
          (Matrix.frobenius_norm_sq_blockDilation _).symm
      _ ≤ (4.25 * ‖Matrix.blockDilation (X - Y)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = 2 * (4.25 * ‖X - Y‖) ^ 2 := by
          rw [mul_pow, Matrix.frobenius_norm_sq_blockDilation]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp (by linarith)

/-- Global Frobenius Lipschitz bound for `nsMap` (`eq:cth-nslip`). -/
theorem frobenius_norm_nsMap_sub_le {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖nsMap εNS A - nsMap εNS B‖ ≤
      2 * (4.25 : ℝ) ^ 5 * ‖A - B‖ / (min ‖A‖ ‖B‖ + εNS) := by
  rw [nsMap_eq_iterate, nsMap_eq_iterate]
  have hiter : ∀ k : ℕ, ‖nsStep^[k] (nsInit εNS A) - nsStep^[k] (nsInit εNS B)‖ ≤
      (4.25 : ℝ) ^ k * ‖nsInit εNS A - nsInit εNS B‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (frobenius_norm_nsStep_sub_le (spectralNorm_iter_nsStep_nsInit_le hε A k)
        (spectralNorm_iter_nsStep_nsInit_le hε B k)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  let ρA := ‖A‖; let ρB := ‖B‖
  have hρA : 0 < ρA + εNS := add_pos_of_nonneg_of_pos (norm_nonneg A) hε
  have hρB : 0 < ρB + εNS := add_pos_of_nonneg_of_pos (norm_nonneg B) hε
  have hid : nsInit εNS A - nsInit εNS B =
      (1 / (ρA + εNS)) • (A - B) + ((ρB - ρA) / ((ρA + εNS) * (ρB + εNS))) • B := by
    ext i j; simp only [nsInit_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; field_simp [hρA.ne', hρB.ne']; ring
  have hinit_le : ‖nsInit εNS A - nsInit εNS B‖ ≤ 2 * ‖A - B‖ / (min ρA ρB + εNS) := by
    have htri := hid ▸ norm_add_le ((1 / (ρA + εNS)) • (A - B))
      (((ρB - ρA) / ((ρA + εNS) * (ρB + εNS))) • B)
    have ht1 : ‖(1 / (ρA + εNS)) • (A - B)‖ = ‖A - B‖ / (ρA + εNS) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hρA), one_div_mul_eq_div]
    have ht2 : ‖((ρB - ρA) / ((ρA + εNS) * (ρB + εNS))) • B‖ ≤ ‖A - B‖ / (ρA + εNS) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hρA hρB)]
      have hrev : |ρB - ρA| ≤ ‖A - B‖ := by
        simpa only [ρA, ρB, norm_sub_rev] using abs_norm_sub_norm_le B A
      have hB_le : ρB / (ρB + εNS) ≤ 1 := (div_le_one hρB).mpr (by linarith)
      calc |ρB - ρA| / ((ρA + εNS) * (ρB + εNS)) * ρB
          = (|ρB - ρA| / (ρA + εNS)) * (ρB / (ρB + εNS)) := by field_simp [hρA.ne', hρB.ne']
        _ ≤ (‖A - B‖ / (ρA + εNS)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hrev hρA.le)
            hB_le (div_nonneg (norm_nonneg B) hρB.le) (div_nonneg (norm_nonneg _) hρA.le)
        _ = ‖A - B‖ / (ρA + εNS) := mul_one _
    have hmin_pos : 0 < min ρA ρB + εNS :=
      add_pos_of_nonneg_of_pos (le_min (norm_nonneg A) (norm_nonneg B)) hε
    calc ‖nsInit εNS A - nsInit εNS B‖
        ≤ ‖A - B‖ / (ρA + εNS) + ‖A - B‖ / (ρA + εNS) := by linarith [htri, ht1, ht2]
      _ = 2 * ‖A - B‖ / (ρA + εNS) := by ring
      _ ≤ 2 * ‖A - B‖ / (min ρA ρB + εNS) :=
          div_le_div_of_nonneg_left (by positivity) hmin_pos (by linarith [min_le_left ρA ρB])
  calc ‖nsStep^[5] (nsInit εNS A) - nsStep^[5] (nsInit εNS B)‖
      ≤ (4.25 : ℝ) ^ 5 * ‖nsInit εNS A - nsInit εNS B‖ := hiter 5
    _ ≤ (4.25 : ℝ) ^ 5 * (2 * ‖A - B‖ / (min ρA ρB + εNS)) :=
        mul_le_mul_of_nonneg_left hinit_le (by positivity)
    _ = 2 * (4.25 : ℝ) ^ 5 * ‖A - B‖ / (min ‖A‖ ‖B‖ + εNS) := by ring

/-- Combined statement of Proposition `prop:cth-polynomial` (`theory_supplement.tex:242-255`). -/
theorem prop_cth_polynomial {m n : ℕ} {εNS : ℝ} (hε : 0 < εNS)
    (A : Matrix (Fin m) (Fin n) ℝ) {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    nsMap εNS A =
      D.U * (⟨D.U, fun i ↦ nsPoly5 (D.s i / (‖A‖ + εNS)), D.V⟩ :
        Matrix.FullSVD m n).sigmaMatrix * D.Vᵀ ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1.21 → 0 ≤ nsPoly5 x ∧ nsPoly5 x ≤ 1.21) ∧
    (∀ x : ℝ, 0 < x → 0 < nsPoly5 x) ∧
    (nsMap εNS A).rank = A.rank ∧
    Matrix.spectralNorm (nsMap εNS A) ≤ 1.21 ∧
    ‖nsMap εNS A‖ ≤ 1.21 * Real.sqrt (A.rank : ℝ) ∧
    (∀ B : Matrix (Fin m) (Fin n) ℝ,
      ‖nsMap εNS A - nsMap εNS B‖ ≤ 2 * (4.25 : ℝ) ^ 5 * ‖A - B‖ / (min ‖A‖ ‖B‖ + εNS)) :=
  ⟨nsMap_svd εNS hD, fun _ hx0 hx1 ↦ nsPoly5_mem_Icc hx0 hx1, fun _ hx ↦ nsPoly5_pos_of_pos hx,
    rank_nsMap_eq hε A, spectralNorm_nsMap_le hε A, frobenius_norm_nsMap_le hε A,
    fun B ↦ frobenius_norm_nsMap_sub_le hε A B⟩

end BlockDilationLipschitz

end Papers.arxiv_2610_04140
