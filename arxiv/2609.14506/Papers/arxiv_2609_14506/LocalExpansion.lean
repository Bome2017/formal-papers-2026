module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehmet Siddik Cadirci and Martin Singull, "Bootstrap-Calibrated Spectral Divergence Tests for
Online Detection of Covariance Matrix Changes", arXiv:2609.14506 (v1),
https://arxiv.org/abs/2609.14506. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_14506.SpectralDivergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Spectral Expansions (`arXiv:2609.14506v1`)

This module formalizes the local quadratic expansions of Section 2.4 (`\label{sec:local}`) and
Appendix A (`\label{app:proofs}`) of Mehmet Sıddık Çadırcı and Martin Singull,
*Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes*
(`arXiv:2609.14506v1`, `main.tex` lines 310–325 and 888–912):

1. **Scalar cubic remainder bounds (`\label{app:proofs}`)**: for $|u| \le 1/2$, explicit bounds
   showing $\frac{1}{2}\{(1+u) - \log(1+u) - 1\} = \frac{u^2}{4} + O(u^3)$,
   $\frac{1}{2}\{(1+u)^{-1} + \log(1+u) - 1\} = \frac{u^2}{4} + O(u^3)$,
   $\frac{1}{2}\{(1+u) + (1+u)^{-1} - 2\} = \frac{u^2}{2} + O(u^3)$, and
   $\frac{1}{2}\log\!\left(\frac{2+u}{2\sqrt{1+u}}\right) = \frac{u^2}{16} + O(u^3)$.
2. **Local spectral expansions (`\label{eq:loc-klr}`–`\label{eq:loc-b}`)**: for local alternatives
   with eigenvalues $\lambda_j = 1 + h_j / \sqrt{k}$ ($h_j = O(1)$), and for matrix perturbations
   $\Psi_k = I_p + k^{-1/2} H_k$ ($H_k$ symmetric and bounded), explicit $O(k^{-1/2})$ bounds and
   `Asymptotics.IsBigO` expansions with leading coefficients $1/4$, $1/4$, $1/2$, and $1/16$.

Local scaling ratios and the Section 2.4 prose ratio counterexamples are formalized in
`Papers/arxiv-2609.14506/LocalScaling.lean`.

## Main declarations

* `Papers.«arxiv-2609.14506».localScaleCoeff`: local quadratic leading coefficient
  $c_D \in \{1/4, 1/4, 1/2, 1/16\}$ for `DivergenceKind`.
* `Papers.«arxiv-2609.14506».abs_klDiv10_scalar_sub_le`,
  `Papers.«arxiv-2609.14506».abs_klDiv01_scalar_sub_le`,
  `Papers.«arxiv-2609.14506».abs_jeffreysDiv_scalar_sub_le`,
  `Papers.«arxiv-2609.14506».abs_bhattacharyyaDiv_scalar_sub_le`: explicit cubic remainder bounds
  on $|u| \le 1/2$.
* `Papers.«arxiv-2609.14506».abs_monitoringStat_sub_local_le`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_local`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_kl10_local`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_kl01_local`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_jeffreys_local`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_bhattacharyya_local`,
  `Papers.«arxiv-2609.14506».isBigO_monitoringStat_matrixPerturb_local`: Equations (14)–(17).

## Source correspondence

* Appendix A (`\label{app:proofs}`): `abs_*_scalar_sub_le`.
* Section 2.4 (`\label{eq:loc-klr}`–`\label{eq:loc-b}`): `localScaleCoeff`,
  `abs_monitoringStat_sub_local_le`, `isBigO_monitoringStat_*_local`,
  `isBigO_monitoringStat_matrixPerturb_local`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Real Set
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2609_14506

/-! ### 1. Local Quadratic Scale Coefficients and Scalar Remainder Bounds -/

section ScalarTaylorBounds

/-- Local quadratic scaling coefficient $c_D$ in $k D(\Psi) = c_D \sum_j h_j^2 + O(k^{-1/2})$:
$1/4$ for `kl10` and `kl01`, $1/2$ for `jeffreys`, and $1/16$ for `bhattacharyya`. -/
def localScaleCoeff (d : DivergenceKind) : ℝ :=
  match d with
  | .kl10 => 1 / 4
  | .kl01 => 1 / 4
  | .jeffreys => 1 / 2
  | .bhattacharyya => 1 / 16

/-- Leading local quadratic coefficient for `kl10` (`1 / 4`). -/
@[simp, grind =]
theorem localScaleCoeff_kl10 : localScaleCoeff .kl10 = 1 / 4 := rfl

/-- Leading local quadratic coefficient for `kl01` (`1 / 4`). -/
@[simp, grind =]
theorem localScaleCoeff_kl01 : localScaleCoeff .kl01 = 1 / 4 := rfl

/-- Leading local quadratic coefficient for `jeffreys` (`1 / 2`). -/
@[simp, grind =]
theorem localScaleCoeff_jeffreys : localScaleCoeff .jeffreys = 1 / 2 := rfl

/-- Leading local quadratic coefficient for `bhattacharyya` (`1 / 16`). -/
@[simp, grind =]
theorem localScaleCoeff_bhattacharyya : localScaleCoeff .bhattacharyya = 1 / 16 := rfl

private lemma abs_sub_le_mul_cube_of_deriv {f f' : ℝ → ℝ} {C u : ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (-|u|) |u|, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc (-|u|) |u|, |f' t| ≤ C * t ^ 2) :
    |f u| ≤ C * |u| ^ 3 := by
  by_cases hu0 : u = 0
  · simp [hu0, hf0]
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hconv : Convex ℝ (Set.Icc (-|u|) |u|) := convex_Icc (-|u|) |u|
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-|u|) |u| := ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
  have hu_mem : u ∈ Set.Icc (-|u|) |u| := abs_le.mp le_rfl
  have hC : 0 ≤ C := by
    have hbu := hbound u hu_mem
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
    nlinarith [abs_nonneg (f' u)]
  have hd_on : ∀ t ∈ Set.Icc (-|u|) |u|, DifferentiableWithinAt ℝ f (Set.Icc (-|u|) |u|) t :=
    fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have huniq : UniqueDiffOn ℝ (Set.Icc (-|u|) |u|) := uniqueDiffOn_Icc (by linarith : -|u| < |u|)
  have hnorm_bound :
      ∀ t ∈ Set.Icc (-|u|) |u|, ‖derivWithin f (Set.Icc (-|u|) |u|) t‖ ≤ C * u ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, (hderiv t ht).hasDerivWithinAt.derivWithin (huniq t ht)]
    have htsq : t ^ 2 ≤ u ^ 2 := (sq_le_sq' (by linarith [ht.1]) ht.2).trans (sq_abs u).le
    exact (hbound t ht).trans (mul_le_mul_of_nonneg_left htsq hC)
  have hmvt := hconv.norm_image_sub_le_of_norm_derivWithin_le hd_on hnorm_bound h0_mem hu_mem
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs u] at hmvt
  calc |f u| ≤ C * |u| ^ 2 * |u| := hmvt
    _ = C * |u| ^ 3 := by ring

private lemma abs_sub_le_mul_cube_of_half {f f' : ℝ → ℝ} {C u : ℝ} (hu : |u| ≤ 1 / 2)
    (hf0 : f 0 = 0)
    (hderiv : ∀ t, |t| ≤ 1 / 2 → HasDerivAt f (f' t) t)
    (hbound : ∀ t, |t| ≤ 1 / 2 → |f' t| ≤ C * t ^ 2) :
    |f u| ≤ C * |u| ^ 3 :=
  abs_sub_le_mul_cube_of_deriv hf0
    (fun t ht ↦ hderiv t ((abs_le.mpr ht).trans hu))
    (fun t ht ↦ hbound t ((abs_le.mpr ht).trans hu))

private lemma one_add_pos_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : 0 < 1 + t := by
  linarith [(abs_le.mp ht).1]

private lemma two_add_pos_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : 0 < 2 + t := by
  linarith [(abs_le.mp ht).1]

/-- Scalar cubic remainder bound for forward KL divergence (`\label{app:proofs}`):
for $|u| \le 1/2$,
$\left|\frac{1}{2}\{(1+u) - \log(1+u) - 1\} - \frac{u^2}{4}\right| \le |u|^3$. -/
theorem abs_klDiv10_scalar_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 / 2 : ℝ) * ((1 + u) - Real.log (1 + u) - 1) - u ^ 2 / 4| ≤ |u| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ((1 + t) - Real.log (1 + t) - 1) - t ^ 2 / 4
  let f' : ℝ → ℝ := fun t ↦ -t ^ 2 / (2 * (1 + t))
  have hderiv : ∀ t, |t| ≤ 1 / 2 → HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := one_add_pos_of_abs_le_half ht
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 * (1 + t)⁻¹) t :=
      hd_lin.log h1t.ne'
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (2 * t / 4) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 4
    have hcomb := ((hd_lin.sub hd_log).sub_const 1).const_mul (1 / 2 : ℝ) |>.sub hd_sq
    convert hcomb using 1
    dsimp only [f']
    field_simp [h1t.ne']
    ring
  have hbound : ∀ t, |t| ≤ 1 / 2 → |f' t| ≤ 1 * t ^ 2 := fun t ht ↦ by
    have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
    have h1t_pos : 0 < 1 + t := by linarith
    rw [one_mul]
    simp only [f']
    rw [abs_div, abs_neg, abs_sq, abs_of_pos (by positivity : 0 < 2 * (1 + t))]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  simpa [f] using abs_sub_le_mul_cube_of_half hu (by norm_num [f]) hderiv hbound

/-- Scalar cubic remainder bound for reverse KL divergence (`\label{app:proofs}`):
for $|u| \le 1/2$,
$\left|\frac{1}{2}\{(1+u)^{-1} + \log(1+u) - 1\} - \frac{u^2}{4}\right| \le 5 |u|^3$. -/
theorem abs_klDiv01_scalar_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 / 2 : ℝ) * ((1 + u)⁻¹ + Real.log (1 + u) - 1) - u ^ 2 / 4| ≤ 5 * |u| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ((1 + t)⁻¹ + Real.log (1 + t) - 1) - t ^ 2 / 4
  let f' : ℝ → ℝ := fun t ↦ -t ^ 2 * (2 + t) / (2 * (1 + t) ^ 2)
  have hderiv : ∀ t, |t| ≤ 1 / 2 → HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := one_add_pos_of_abs_le_half ht
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
      hd_lin.inv h1t.ne'
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 * (1 + t)⁻¹) t :=
      hd_lin.log h1t.ne'
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (2 * t / 4) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 4
    have hcomb := ((hd_inv.add hd_log).sub_const 1).const_mul (1 / 2 : ℝ) |>.sub hd_sq
    convert hcomb using 1
    dsimp only [f']
    field_simp [h1t.ne']
    ring
  have hbound : ∀ t, |t| ≤ 1 / 2 → |f' t| ≤ 5 * t ^ 2 := fun t ht ↦ by
    have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
    have h2t_pos : 0 < 2 + t := by linarith
    have h2t_le : 2 + t ≤ 5 / 2 := by linarith [(abs_le.mp ht).2]
    have hden_ge : 1 / 2 ≤ 2 * (1 + t) ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * (1 + t) ^ 2 := by positivity
    simp only [f']
    rw [abs_div, abs_mul, abs_neg, abs_sq, abs_of_pos h2t_pos, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg t]
  simpa [f] using abs_sub_le_mul_cube_of_half hu (by norm_num [f]) hderiv hbound

/-- Scalar cubic remainder bound for Jeffreys divergence (`\label{app:proofs}`):
for $|u| \le 1/2$,
$\left|\frac{1}{2}\{(1+u) + (1+u)^{-1} - 2\} - \frac{u^2}{2}\right| \le |u|^3$. -/
theorem abs_jeffreysDiv_scalar_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 / 2 : ℝ) * ((1 + u) + (1 + u)⁻¹ - 2) - u ^ 2 / 2| ≤ |u| ^ 3 := by
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hid : (1 / 2 : ℝ) * ((1 + u) + (1 + u)⁻¹ - 2) - u ^ 2 / 2 = -u ^ 3 / (2 * (1 + u)) := by
    field_simp [h1u_pos.ne']
    ring
  rw [hid, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < 2 * (1 + u)),
    div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg (abs_nonneg u) 3]

/-- Scalar cubic remainder bound for Bhattacharyya distance (`\label{app:proofs}`):
for $|u| \le 1/2$,
$\left|\frac{1}{2}\log\!\left(\frac{2+u}{2\sqrt{1+u}}\right) - \frac{u^2}{16}\right| \le |u|^3$. -/
theorem abs_bhattacharyyaDiv_scalar_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 / 2 : ℝ) * Real.log ((2 + u) / (2 * Real.sqrt (1 + u))) - u ^ 2 / 16| ≤ |u| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log (2 + t) - (1 / 2 : ℝ) * Real.log 2 -
      (1 / 4 : ℝ) * Real.log (1 + t) - t ^ 2 / 16
  let f' : ℝ → ℝ := fun t ↦ -t ^ 2 * (3 + t) / (8 * (2 + t) * (1 + t))
  have hderiv : ∀ t, |t| ≤ 1 / 2 → HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := one_add_pos_of_abs_le_half ht
    have h2t : 0 < 2 + t := two_add_pos_of_abs_le_half ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 + s))
        ((1 / 2 : ℝ) * (1 * (2 + t)⁻¹)) t :=
      ((hasDerivAt_id t).const_add 2).log h2t.ne' |>.const_mul (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.log (1 + s))
        ((1 / 4 : ℝ) * (1 * (1 + t)⁻¹)) t :=
      ((hasDerivAt_id t).const_add 1).log h1t.ne' |>.const_mul (1 / 4 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 16) (2 * t / 16) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 16
    have hcomb := ((hd1.sub_const ((1 / 2 : ℝ) * Real.log 2)).sub hd2).sub hd3
    convert hcomb using 1
    dsimp only [f']
    field_simp [h1t.ne', h2t.ne']
    ring
  have hbound : ∀ t, |t| ≤ 1 / 2 → |f' t| ≤ 1 * t ^ 2 := fun t ht ↦ by
    have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
    have h2t : 3 / 2 ≤ 2 + t := by linarith [(abs_le.mp ht).1]
    have h3t_pos : 0 < 3 + t := by linarith
    have h3t_le : 3 + t ≤ 7 / 2 := by linarith [(abs_le.mp ht).2]
    have hden_ge : 6 ≤ 8 * (2 + t) * (1 + t) := by nlinarith
    have hden_pos : 0 < 8 * (2 + t) * (1 + t) := by positivity
    rw [one_mul]
    simp only [f']
    rw [abs_div, abs_mul, abs_neg, abs_sq, abs_of_pos h3t_pos, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg t]
  have h1u : 0 < 1 + u := one_add_pos_of_abs_le_half hu
  have h2u : 0 < 2 + u := two_add_pos_of_abs_le_half hu
  have hlog_eq :
      (1 / 2 : ℝ) * Real.log ((2 + u) / (2 * Real.sqrt (1 + u))) - u ^ 2 / 16 = f u := by
    have hsq_pos : 0 < 2 * Real.sqrt (1 + u) := by positivity
    rw [Real.log_div h2u.ne' hsq_pos.ne', Real.log_mul (by norm_num) (Real.sqrt_pos.mpr h1u).ne',
      Real.log_sqrt h1u.le]
    dsimp only [f]
    ring
  rw [hlog_eq]
  simpa using abs_sub_le_mul_cube_of_half hu (by norm_num [f]) hderiv hbound

private def scalarTerm (d : DivergenceKind) (u : ℝ) : ℝ :=
  match d with
  | .kl10 => (1 / 2 : ℝ) * ((1 + u) - Real.log (1 + u) - 1)
  | .kl01 => (1 / 2 : ℝ) * ((1 + u)⁻¹ + Real.log (1 + u) - 1)
  | .jeffreys => (1 / 2 : ℝ) * ((1 + u) + (1 + u)⁻¹ - 2)
  | .bhattacharyya => (1 / 2 : ℝ) * Real.log ((2 + u) / (2 * Real.sqrt (1 + u)))

private lemma abs_scalarTerm_sub_le (d : DivergenceKind) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |scalarTerm d u - localScaleCoeff d * u ^ 2| ≤ 5 * |u| ^ 3 := by
  have hu3 : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
  cases d with
  | kl10 =>
      simpa only [scalarTerm, localScaleCoeff_kl10, one_div_mul_eq_div] using
        (abs_klDiv10_scalar_sub_le hu).trans (by linarith)
  | kl01 =>
      simpa only [scalarTerm, localScaleCoeff_kl01, one_div_mul_eq_div] using
        abs_klDiv01_scalar_sub_le hu
  | jeffreys =>
      simpa only [scalarTerm, localScaleCoeff_jeffreys, one_div_mul_eq_div] using
        (abs_jeffreysDiv_scalar_sub_le hu).trans (by linarith)
  | bhattacharyya =>
      simpa only [scalarTerm, localScaleCoeff_bhattacharyya, one_div_mul_eq_div] using
        (abs_bhattacharyyaDiv_scalar_sub_le hu).trans (by linarith)

end ScalarTaylorBounds

/-! ### 2. Local Spectral Expansions for Eigenvalue and Matrix Perturbations -/

section MatrixLocalExpansions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectralDivergence_diagonal_one_add {u : ι → ℝ} (hu : ∀ j, 0 < 1 + u j)
    (d : DivergenceKind) :
    spectralDivergence d (Matrix.diagonal fun j ↦ 1 + u j) = ∑ j, scalarTerm d (u j) := by
  set lam : ι → ℝ := fun j ↦ 1 + u j
  have htr : (Matrix.diagonal lam).trace = ∑ j, lam j := Matrix.trace_diagonal lam
  have hdet : (Matrix.diagonal lam).det = ∏ j, lam j := Matrix.det_diagonal
  have hlog : Real.log (Matrix.diagonal lam).det = ∑ j, Real.log (lam j) := by
    rw [hdet, Real.log_prod fun j _ ↦ (hu j).ne']
  have hinv_diag : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun j ↦ (lam j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hu i).ne'
    · simp [hij]
  have hinv_tr : (Matrix.diagonal lam)⁻¹.trace = ∑ j, (lam j)⁻¹ := by
    rw [hinv_diag, Matrix.trace_diagonal]
  have hmid : (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + Matrix.diagonal lam) =
      Matrix.diagonal (fun j ↦ (2 + u j) / 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [lam, div_eq_inv_mul]; ring
    · simp [hij]
  have hmid_det : ((1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + Matrix.diagonal lam)).det =
      ∏ j, (2 + u j) / 2 := by
    rw [hmid, Matrix.det_diagonal]
  have hsqrt_det : Real.sqrt (Matrix.diagonal lam).det = ∏ j, Real.sqrt (lam j) := by
    rw [hdet, Real.sqrt_prod Finset.univ fun j _ ↦ (hu j).le]
  cases d with
  | kl10 =>
      rw [spectralDivergence_kl10, klDiv10_def, htr, hlog]
      simp only [scalarTerm, lam, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  | kl01 =>
      rw [spectralDivergence_kl01, klDiv01_def, hinv_tr, hlog]
      simp only [scalarTerm, lam, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  | jeffreys =>
      rw [spectralDivergence_jeffreys, jeffreysDiv_eq_trace, htr, hinv_tr]
      simp only [scalarTerm, lam, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
  | bhattacharyya =>
      have hpos_q : ∀ j ∈ Finset.univ, ((2 + u j) / 2 / Real.sqrt (lam j)) ≠ 0 := by
        intro j _
        have h1 : 0 < 1 + u j := hu j
        have h2 : 0 < 2 + u j := by linarith
        positivity
      rw [spectralDivergence_bhattacharyya, bhattacharyyaDiv_def, hmid_det, hsqrt_det,
        ← Finset.prod_div_distrib, Real.log_prod hpos_q, Finset.mul_sum]
      congr 1
      funext j
      simp only [scalarTerm, lam]
      rw [show (2 + u j) / 2 / Real.sqrt (1 + u j) =
        (2 + u j) / (2 * Real.sqrt (1 + u j)) by ring]

private lemma abs_monitoringStat_diagonal_sub_le (d : DivergenceKind) {k : ℕ} (hk : 0 < k)
    {h : ι → ℝ} {M : ℝ} (hM : ∀ j, |h j| ≤ M) (hkM : 4 * M ^ 2 ≤ (k : ℝ)) :
    |monitoringStat d k (Matrix.diagonal fun j ↦ 1 + h j / Real.sqrt k) -
      localScaleCoeff d * ∑ j, (h j) ^ 2| ≤
      5 * (Fintype.card ι : ℝ) * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hu_le : ∀ j, |h j / Real.sqrt k| ≤ 1 / 2 := fun j ↦ by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    have hsq : (2 * |h j|) ^ 2 ≤ Real.sqrt k ^ 2 := by
      rw [Real.sq_sqrt hk_pos.le]
      have habs : |h j| ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg (h j), hM j]) (hM j)
      nlinarith
    have h2 : 0 ≤ 2 * |h j| := by positivity
    nlinarith [sq_nonneg (Real.sqrt k - 2 * |h j|)]
  have hlam_pos : ∀ j, 0 < 1 + h j / Real.sqrt k := fun j ↦
    one_add_pos_of_abs_le_half (hu_le j)
  rw [monitoringStat_def, spectralDivergence_diagonal_one_add hlam_pos d]
  have hsum_eq : (k : ℝ) * (∑ j, scalarTerm d (h j / Real.sqrt k)) -
      localScaleCoeff d * ∑ j, (h j) ^ 2 =
      ∑ j, ((k : ℝ) * scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrpow : (k : ℝ) * (Real.sqrt k)⁻¹ ^ 3 = (k : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hk_pos.le, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hk_pos.le]
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk_pos]
    norm_num
  have hterm : ∀ j ∈ Finset.univ,
      |(k : ℝ) * scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j) ^ 2| ≤
      5 * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    intro j _
    have hk_sq : (k : ℝ) * (h j / Real.sqrt k) ^ 2 = (h j) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hk_pos.le]
      field_simp [hk_pos.ne']
    have hfac : (k : ℝ) * scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j) ^ 2 =
        (k : ℝ) * (scalarTerm d (h j / Real.sqrt k) -
          localScaleCoeff d * (h j / Real.sqrt k) ^ 2) := by
      rw [mul_sub, ← mul_assoc, mul_comm (k : ℝ) (localScaleCoeff d), mul_assoc, hk_sq]
    rw [hfac, abs_mul, abs_of_pos hk_pos]
    have hsc : |scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j / Real.sqrt k) ^ 2| ≤
        5 * (M ^ 3 * (Real.sqrt k)⁻¹ ^ 3) := by
      refine (abs_scalarTerm_sub_le d (hu_le j)).trans ?_
      rw [abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv, mul_pow]
      have hcube : |h j| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hM j) 3
      gcongr
    calc (k : ℝ) * |scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j / Real.sqrt k) ^ 2|
        ≤ (k : ℝ) * (5 * (M ^ 3 * (Real.sqrt k)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hsc hk_pos.le
      _ = 5 * M ^ 3 * ((k : ℝ) * (Real.sqrt k)⁻¹ ^ 3) := by ring
      _ = 5 * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := by rw [hrpow]
  calc ∑ j : ι, |(k : ℝ) * scalarTerm d (h j / Real.sqrt k) - localScaleCoeff d * (h j) ^ 2|
      ≤ ∑ _j : ι, 5 * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := Finset.sum_le_sum hterm
    _ = 5 * (Fintype.card ι : ℝ) * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Quantitative local spectral expansion bound (`\label{eq:loc-klr}`–`\label{eq:loc-b}`):
for symmetric matrices $\Psi_k$ whose eigenvalues satisfy $\lambda_{k,j} = 1 + h_{k,j} / \sqrt{k}$
with $|h_{k,j}| \le M$, whenever $k > 0$ and $4 M^2 \le k$,
$\left|T_t(D; k)(\Psi_k) - c_D \sum_{j=1}^p h_{k,j}^2\right| \le 5 p M^3 k^{-1/2}$. -/
theorem abs_monitoringStat_sub_local_le (d : DivergenceKind) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k)
    {k : ℕ} (hk : 0 < k) (hkM : 4 * M ^ 2 ≤ (k : ℝ)) :
    |monitoringStat d k (Ψ k) - localScaleCoeff d * ∑ j, (h k j) ^ 2| ≤
      5 * (Fintype.card ι : ℝ) * M ^ 3 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  set hh := (Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)
  set U : Matrix ι ι ℝ := (hh.eigenvectorUnitary : Matrix ι ι ℝ)
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues) =
      Matrix.diagonal (fun j ↦ 1 + h k j / Real.sqrt k) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.diagonal_apply_eq]
      exact heig k i
    · simp [hij]
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : Ψ k = U * Matrix.diagonal (fun j ↦ 1 + h k j / Real.sqrt k) * Uᵀ := by
    calc Ψ k
        = (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hh.eigenvectorUnitary)
            (Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues)) := hh.spectral_theorem
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues) * star U :=
          Unitary.conjStarAlgAut_apply _ _
      _ = U * Matrix.diagonal (fun j ↦ 1 + h k j / Real.sqrt k) * Uᵀ := by
          rw [hdiag, hstar]
  have hU : U * Uᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
    simpa [U, hstar] using h1
  rw [hspec, monitoringStat_def, spectralDivergence_orthogonal_conj d hU, ← monitoringStat_def]
  exact abs_monitoringStat_diagonal_sub_le d hk (hM k) hkM

/-- Unified local spectral expansion (`\label{eq:loc-klr}`–`\label{eq:loc-b}`):
for symmetric $\Psi_k$ with eigenvalues $\lambda_{k,j} = 1 + h_{k,j} / \sqrt{k}$ ($h_{k,j} = O(1)$),
$k D(\Psi_k) = c_D \sum_{j=1}^p h_{k,j}^2 + O(k^{-1/2})$ as $k \to \infty$. -/
theorem isBigO_monitoringStat_local (d : DivergenceKind) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k) :
    (fun k : ℕ ↦ monitoringStat d k (Ψ k) - localScaleCoeff d * ∑ j, (h k j) ^ 2) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨5 * (Fintype.card ι : ℝ) * M ^ 3, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * M ^ 2) (0 : ℝ))
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have hk_gt : max (4 * M ^ 2) (0 : ℝ) < k := hN.trans_le (Nat.cast_le.mpr hk)
  have hk_pos : 0 < k := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hk_gt)
  have hkM : 4 * M ^ 2 ≤ (k : ℝ) := (le_max_left _ _).trans hk_gt.le
  have hrpow_pos : 0 < (k : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk_pos) _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow_pos.le]
  exact abs_monitoringStat_sub_local_le d hΨ hM heig hk_pos hkM

/-- Equation (14) (`\label{eq:loc-klr}`): local spectral expansion for
$T_{\mathrm{KL}}^{1\to 0}(k)$. -/
theorem isBigO_monitoringStat_kl10_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k) :
    (fun k : ℕ ↦ (k : ℝ) * klDiv10 (Ψ k) - (1 / 4 : ℝ) * ∑ j, (h k j) ^ 2) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) :=
  isBigO_monitoringStat_local .kl10 hΨ hM heig

/-- Equation (15) (`\label{eq:loc-klf}`): local spectral expansion for
$T_{\mathrm{KL}}^{0\to 1}(k)$. -/
theorem isBigO_monitoringStat_kl01_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k) :
    (fun k : ℕ ↦ (k : ℝ) * klDiv01 (Ψ k) - (1 / 4 : ℝ) * ∑ j, (h k j) ^ 2) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) :=
  isBigO_monitoringStat_local .kl01 hΨ hM heig

/-- Equation (16) (`\label{eq:loc-j}`): local spectral expansion for $T_{\mathrm{J}}(k)$. -/
theorem isBigO_monitoringStat_jeffreys_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k) :
    (fun k : ℕ ↦ (k : ℝ) * jeffreysDiv (Ψ k) - (1 / 2 : ℝ) * ∑ j, (h k j) ^ 2) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) :=
  isBigO_monitoringStat_local .jeffreys hΨ hM heig

/-- Equation (17) (`\label{eq:loc-b}`): local spectral expansion for $T_{\mathrm{B}}(k)$. -/
theorem isBigO_monitoringStat_bhattacharyya_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M : ℝ} (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k) :
    (fun k : ℕ ↦ (k : ℝ) * bhattacharyyaDiv (Ψ k) - (1 / 16 : ℝ) * ∑ j, (h k j) ^ 2) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) :=
  isBigO_monitoringStat_local .bhattacharyya hΨ hM heig

/-- Matrix-perturbation local spectral expansion for $\Psi_k = I_p + (\sqrt{k})^{-1} H_k$, where
$H_k$ is symmetric and entrywise bounded (`|H k i j| ≤ C`):
$T_t(D; k)(I_p + k^{-1/2} H_k) = c_D \mathrm{tr}(H_k^2) + O(k^{-1/2})$ as $k \to \infty$. -/
theorem isBigO_monitoringStat_matrixPerturb_local (d : DivergenceKind)
    {H : ℕ → Matrix ι ι ℝ} (hH : ∀ k, (H k).IsSymm) {C : ℝ}
    (hC : ∀ k i j, |H k i j| ≤ C) :
    (fun k : ℕ ↦ monitoringStat d k (1 + (Real.sqrt k)⁻¹ • H k) -
      localScaleCoeff d * (H k * H k).trace) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hC_nn : 0 ≤ C := (abs_nonneg (H 0 i₀ i₀)).trans (hC 0 i₀ i₀)
    let M : ℝ := (Fintype.card ι : ℝ) * C
    refine Asymptotics.isBigO_iff.mpr ⟨5 * (Fintype.card ι : ℝ) * M ^ 3, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * M ^ 2) (0 : ℝ))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk_gt : max (4 * M ^ 2) (0 : ℝ) < k := hN.trans_le (Nat.cast_le.mpr hk)
    have hk_pos : 0 < k := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hk_gt)
    have hkM : 4 * M ^ 2 ≤ (k : ℝ) := (le_max_left _ _).trans hk_gt.le
    set hh := (Matrix.isHermitian_iff_isSymm (A := H k)).mpr (hH k)
    set U : Matrix ι ι ℝ := (hh.eigenvectorUnitary : Matrix ι ι ℝ)
    set mu : ι → ℝ := hh.eigenvalues
    have hstar : star U = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hUU : U * Uᵀ = 1 := by
      simpa [U, hstar] using Unitary.coe_mul_star_self hh.eigenvectorUnitary
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hspecH : H k = U * Matrix.diagonal mu * Uᵀ := by
      simpa [U, mu, Unitary.conjStarAlgAut_apply, hstar] using hh.spectral_theorem
    have htrH : (H k * H k).trace = ∑ j, (mu j) ^ 2 := by
      have hsqH : H k * H k = U * Matrix.diagonal (fun j ↦ (mu j) ^ 2) * Uᵀ := by
        calc H k * H k
            = U * (Matrix.diagonal mu * ((Uᵀ * U) * Matrix.diagonal mu)) * Uᵀ := by
              rw [hspecH]
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j ↦ (mu j) ^ 2) * Uᵀ := by
              rw [hUtU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              simp only [sq]
      rw [hsqH, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    have hmu_bound : ∀ j, |mu j| ≤ M := fun j ↦ by
      have hsq_le : (mu j) ^ 2 ≤ (H k * H k).trace := by
        rw [htrH]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (mu i)) (Finset.mem_univ j)
      have htr_le : (H k * H k).trace ≤ M ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        calc ∑ i : ι, ∑ l : ι, H k i l * H k l i
            ≤ ∑ _i : ι, ∑ _l : ι, C ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
              have h1 := le_abs_self (H k i l * H k l i)
              rw [abs_mul] at h1
              have h2 : |H k i l| * |H k l i| ≤ C * C :=
                mul_le_mul (hC k i l) (hC k l i) (abs_nonneg _) hC_nn
              nlinarith
          _ = M ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
              dsimp only [M]
              rw [sq ((Fintype.card ι : ℝ) * C), mul_mul_mul_comm, ← sq C, ← mul_assoc]
      have habs_sq : |mu j| ^ 2 ≤ M ^ 2 := (sq_abs (mu j)).symm ▸ hsq_le.trans htr_le
      have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hC_nn
      nlinarith [sq_nonneg (M - |mu j|)]
    have hPsi_eq : 1 + (Real.sqrt k)⁻¹ • H k =
        U * Matrix.diagonal (fun j ↦ 1 + mu j / Real.sqrt k) * Uᵀ := by
      have hdiag : 1 + (Real.sqrt k)⁻¹ • Matrix.diagonal mu =
          Matrix.diagonal (fun j ↦ 1 + mu j / Real.sqrt k) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [div_eq_inv_mul]
        · simp [hij]
      calc 1 + (Real.sqrt k)⁻¹ • H k
          = U * 1 * Uᵀ + (Real.sqrt k)⁻¹ • (U * Matrix.diagonal mu * Uᵀ) := by
            rw [Matrix.mul_one, hUU, hspecH]
        _ = U * (1 + (Real.sqrt k)⁻¹ • Matrix.diagonal mu) * Uᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, smul_mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ 1 + mu j / Real.sqrt k) * Uᵀ := by rw [hdiag]
    have hrpow_pos : 0 < (k : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk_pos) _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow_pos.le, hPsi_eq, htrH, monitoringStat_def,
      spectralDivergence_orthogonal_conj d hUU, ← monitoringStat_def]
    exact abs_monitoringStat_diagonal_sub_le d hk_pos hmu_bound hkM
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : ∀ k, monitoringStat d k (1 + (Real.sqrt k)⁻¹ • H k) -
        localScaleCoeff d * (H k * H k).trace = 0 := by
      intro k
      have h1 : 1 + (Real.sqrt k)⁻¹ • H k = (1 : Matrix ι ι ℝ) := by
        ext i; exact hempty.elim i
      have h2 : H k * H k = 0 := by
        ext i; exact hempty.elim i
      simp [h1, h2]
    simp_rw [h0]
    exact isBigO_zero _ _

end MatrixLocalExpansions

end Papers.arxiv_2609_14506

end
