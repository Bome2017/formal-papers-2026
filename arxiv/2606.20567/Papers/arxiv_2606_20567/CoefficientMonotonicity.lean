module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Padics.LocalField
public import Papers.arxiv_2606_20567.VladimirovTaibleson

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.NumberTheory.LocalField.Padic

/-!
# $\alpha$-Monotonicity of the Vladimirov--Taibleson Constant and Boundary Eigenvalue

This module formalizes the exact $\alpha$-derivatives and strict monotonicity/anti-monotonicity
properties of the one-dimensional Vladimirov--Taibleson normalizing constant
$c_{1,\alpha} = \frac{q^\alpha - 1}{1 - q^{-\alpha - 1}}$ and the Dirichlet boundary eigenvalue
$\lambda_N^{(\alpha)} = \frac{q - 1}{q(1 - q^{-\alpha - 1})} q^{-\alpha N}$ from Section 4 of
Antoniouk--Kochubei (`arXiv:2606.20567v3`).

## Main declarations

* `Papers.«arxiv-2606.20567».hasDerivAt_vtConst_one`,
  `Papers.«arxiv-2606.20567».vtConst_one_deriv_num_pos`,
  `Papers.«arxiv-2606.20567».strictMonoOn_vtConst_one`: exact $\alpha$-derivative of $c_{1,\alpha}$,
  positivity of its numerator via $q^{-1}(q^{\alpha+1} - 2) + q^{-\alpha-1} > 0$, and strict
  monotonicity of $\alpha \mapsto c_{1,\alpha}$ on $(0, \infty)$.
* `Papers.«arxiv-2606.20567».hasDerivAt_dirichletBoundaryEigenvalue`: exact $\alpha$-derivative
  $$\frac{\partial}{\partial \alpha} \lambda_N^{(\alpha)} = \frac{q - 1}{q} q^{-\alpha N}
    \frac{\log q}{1 - q^{-\alpha - 1}} \left(-N - \frac{1}{q^{\alpha + 1} - 1}\right)$$
  for every $N \in \mathbb{Z}$ and $\alpha > 0$.
* `Papers.«arxiv-2606.20567».strictMonoOn_dirichletBoundaryEigenvalue`: strict monotonicity of
  $\alpha \mapsto \lambda_N^{(\alpha)}$ on $(0, \infty)$ for every integer $N \le -1$.
* `Papers.«arxiv-2606.20567».strictAntiOn_dirichletBoundaryEigenvalue_zero`,
  `Papers.«arxiv-2606.20567».dirichletBoundaryEigenvalue_zero_two_gt_three`,
  `Papers.«arxiv-2606.20567».dirichletBoundaryEigenvalue_padicTwo_zero_two`,
  `Papers.«arxiv-2606.20567».dirichletBoundaryEigenvalue_padicTwo_zero_three`: strict
  anti-monotonicity of $\alpha \mapsto \lambda_0^{(\alpha)}$ on $(0, \infty)$ for $N = 0$, together
  with the explicit values $\lambda_0^{(2)} = 4/7 > 8/15 = \lambda_0^{(3)}$ over $\mathbb{Q}_2$.

## Source correspondence

* Section 4 (`monotone-4.tex`, proof of the unnumbered Theorem): `hasDerivAt_vtConst_one`,
  `vtConst_one_deriv_num_pos`, `strictMonoOn_vtConst_one`,
  `hasDerivAt_dirichletBoundaryEigenvalue`, `strictMonoOn_dirichletBoundaryEigenvalue`,
  `strictAntiOn_dirichletBoundaryEigenvalue_zero`.
-/

public section

namespace Papers.arxiv_2606_20567

section CoefficientMonotonicity

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma one_sub_residueCard_rpow_neg_sub_one_pos {α : ℝ} (hα : 0 < α) :
    0 < 1 - (residueCard K : ℝ) ^ (-α - 1) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real K) (by linarith))

private lemma residueCard_rpow_add_one_sub_one_pos {α : ℝ} (hα : 0 < α) :
    0 < (residueCard K : ℝ) ^ (α + 1) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (one_lt_residueCard_real K) (by linarith))

/-! ### Exact Derivative and Strict Monotonicity of $c_{1,\alpha}$ -/

/-- Exact $\alpha$-derivative of the 1D Vladimirov--Taibleson normalizing constant
$c_{1,\alpha} = \frac{q^\alpha - 1}{1 - q^{-\alpha - 1}}$ for $\alpha > 0$ (Section 4):
$$\frac{\partial}{\partial \alpha} c_{1,\alpha} =
  \frac{q^\alpha (1 - q^{-\alpha - 1}) \log q - (q^\alpha - 1) q^{-\alpha - 1} \log q}
    {(1 - q^{-\alpha - 1})^2}.$$ -/
theorem hasDerivAt_vtConst_one {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun a ↦ vtConst K 1 a)
      (((residueCard K : ℝ) ^ α * (1 - (residueCard K : ℝ) ^ (-α - 1)) *
          Real.log (residueCard K) -
        ((residueCard K : ℝ) ^ α - 1) * (residueCard K : ℝ) ^ (-α - 1) *
          Real.log (residueCard K)) /
        (1 - (residueCard K : ℝ) ^ (-α - 1)) ^ 2) α := by
  set q : ℝ := (residueCard K : ℝ)
  have hq_pos : 0 < q := zero_lt_one.trans (one_lt_residueCard_real K)
  have hnum : HasDerivAt (fun a : ℝ ↦ q ^ a - 1) (Real.log q * 1 * q ^ α) α :=
    ((hasDerivAt_id α).const_rpow hq_pos).sub_const 1
  have hden : HasDerivAt (fun a : ℝ ↦ 1 - q ^ (-a - 1))
      (-(Real.log q * (-1) * q ^ (-α - 1))) α :=
    (((hasDerivAt_id α).neg.sub_const 1).const_rpow hq_pos).const_sub 1
  have hden_ne : 1 - q ^ (-α - 1) ≠ 0 :=
    (one_sub_residueCard_rpow_neg_sub_one_pos K hα).ne'
  have hfn : (fun a ↦ vtConst K 1 a) = (fun a ↦ (q ^ a - 1) / (1 - q ^ (-a - 1))) := by
    ext a
    rw [vtConst_def, ← residueCard_def, Nat.cast_one]
  rw [hfn]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  ring

private lemma vtConst_one_deriv_num_eq (α : ℝ) :
    (residueCard K : ℝ) ^ α * (1 - (residueCard K : ℝ) ^ (-α - 1)) -
      ((residueCard K : ℝ) ^ α - 1) * (residueCard K : ℝ) ^ (-α - 1) =
      (residueCard K : ℝ)⁻¹ * ((residueCard K : ℝ) ^ (α + 1) - 2) +
        (residueCard K : ℝ) ^ (-α - 1) := by
  set q : ℝ := (residueCard K : ℝ)
  have hq_pos : 0 < q := zero_lt_one.trans (one_lt_residueCard_real K)
  have h1 : q ^ α * q ^ (-α - 1) = q⁻¹ := by
    rw [← Real.rpow_add hq_pos, show α + (-α - 1) = -1 by ring, Real.rpow_neg_one]
  have h2 : q⁻¹ * q ^ (α + 1) = q ^ α := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos, show -1 + (α + 1) = α by ring]
  calc q ^ α * (1 - q ^ (-α - 1)) - (q ^ α - 1) * q ^ (-α - 1)
      = q ^ α - 2 * (q ^ α * q ^ (-α - 1)) + q ^ (-α - 1) := by ring
    _ = q ^ α - 2 * q⁻¹ + q ^ (-α - 1) := by rw [h1]
    _ = q⁻¹ * q ^ (α + 1) - 2 * q⁻¹ + q ^ (-α - 1) := by rw [h2]
    _ = q⁻¹ * (q ^ (α + 1) - 2) + q ^ (-α - 1) := by ring

/-- Strict positivity of the numerator factor in $\frac{\partial}{\partial \alpha} c_{1,\alpha}$
for all $\alpha > 0$ (Section 4):
$$q^\alpha (1 - q^{-\alpha - 1}) - (q^\alpha - 1) q^{-\alpha - 1}
  = q^{-1}(q^{\alpha + 1} - 2) + q^{-\alpha - 1} > 0.$$ -/
theorem vtConst_one_deriv_num_pos {α : ℝ} (hα : 0 < α) :
    0 < (residueCard K : ℝ) ^ α * (1 - (residueCard K : ℝ) ^ (-α - 1)) -
      ((residueCard K : ℝ) ^ α - 1) * (residueCard K : ℝ) ^ (-α - 1) := by
  rw [vtConst_one_deriv_num_eq]
  set q : ℝ := (residueCard K : ℝ)
  have hq : 1 < q := one_lt_residueCard_real K
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_ge_two : (2 : ℝ) ≤ q := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (two_le_residueCard K)
  have hq_pow : q < q ^ (α + 1) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : (1 : ℝ) < α + 1)
  have hterm1 : 0 < q⁻¹ * (q ^ (α + 1) - 2) :=
    mul_pos (inv_pos.mpr hq_pos) (by linarith)
  have hterm2 : 0 < q ^ (-α - 1) := Real.rpow_pos_of_pos hq_pos _
  exact add_pos hterm1 hterm2

/-- Strict monotonicity of $\alpha \mapsto c_{1,\alpha}$ on $(0, \infty)$ (Section 4). -/
theorem strictMonoOn_vtConst_one :
    StrictMonoOn (fun a ↦ vtConst K 1 a) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro a ha
    exact (hasDerivAt_vtConst_one K ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha
    rw [(hasDerivAt_vtConst_one K ha).deriv]
    have hlog : 0 < Real.log (residueCard K) := Real.log_pos (one_lt_residueCard_real K)
    have hden : 0 < (1 - (residueCard K : ℝ) ^ (-a - 1)) ^ 2 :=
      sq_pos_of_pos (one_sub_residueCard_rpow_neg_sub_one_pos K ha)
    have hnum_eq :
        (residueCard K : ℝ) ^ a * (1 - (residueCard K : ℝ) ^ (-a - 1)) *
            Real.log (residueCard K) -
          ((residueCard K : ℝ) ^ a - 1) * (residueCard K : ℝ) ^ (-a - 1) *
            Real.log (residueCard K) =
          ((residueCard K : ℝ) ^ a * (1 - (residueCard K : ℝ) ^ (-a - 1)) -
            ((residueCard K : ℝ) ^ a - 1) * (residueCard K : ℝ) ^ (-a - 1)) *
            Real.log (residueCard K) := by ring
    rw [hnum_eq]
    exact div_pos (mul_pos (vtConst_one_deriv_num_pos K ha) hlog) hden

/-! ### Exact Derivative and Monotonicity/Anti-Monotonicity of $\lambda_N^{(\alpha)}$ -/

/-- Exact $\alpha$-derivative of the Dirichlet boundary eigenvalue
$\lambda_N^{(\alpha)} = \frac{q - 1}{q(1 - q^{-\alpha - 1})} q^{-\alpha N}$ for any
$N \in \mathbb{Z}$ and $\alpha > 0$:
$$\frac{\partial}{\partial \alpha} \lambda_N^{(\alpha)} =
  \frac{q - 1}{q} q^{-\alpha N} \frac{\log q}{1 - q^{-\alpha - 1}}
  \left(-N - \frac{1}{q^{\alpha + 1} - 1}\right).$$ -/
theorem hasDerivAt_dirichletBoundaryEigenvalue (N : ℤ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun a ↦ dirichletBoundaryEigenvalue K N a)
      (((residueCard K : ℝ) - 1) / (residueCard K : ℝ) *
        (residueCard K : ℝ) ^ (-α * (N : ℝ)) *
        (Real.log (residueCard K) / (1 - (residueCard K : ℝ) ^ (-α - 1))) *
        (-(N : ℝ) - 1 / ((residueCard K : ℝ) ^ (α + 1) - 1))) α := by
  set q : ℝ := (residueCard K : ℝ)
  have hq : 1 < q := one_lt_residueCard_real K
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hu : HasDerivAt (fun a : ℝ ↦ q ^ (-a * (N : ℝ)))
      (Real.log q * (-1 * (N : ℝ)) * q ^ (-α * (N : ℝ))) α :=
    ((hasDerivAt_id α).neg.mul_const (N : ℝ)).const_rpow hq_pos
  have hv : HasDerivAt (fun a : ℝ ↦ 1 - q ^ (-a - 1))
      (-(Real.log q * (-1) * q ^ (-α - 1))) α :=
    (((hasDerivAt_id α).neg.sub_const 1).const_rpow hq_pos).const_sub 1
  have hden_ne : 1 - q ^ (-α - 1) ≠ 0 :=
    (one_sub_residueCard_rpow_neg_sub_one_pos K hα).ne'
  have hq_ap1_ne : q ^ (α + 1) - 1 ≠ 0 :=
    (residueCard_rpow_add_one_sub_one_pos K hα).ne'
  have hrpow_inv : q ^ (-α - 1) = (q ^ (α + 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Real.rpow_add hq_pos, show -α - 1 + (α + 1) = 0 by ring, Real.rpow_zero]
  have hfn : (fun a ↦ dirichletBoundaryEigenvalue K N a) =
      (fun a ↦ ((q - 1) / q) * (q ^ (-a * (N : ℝ)) / (1 - q ^ (-a - 1)))) := by
    ext a
    rw [dirichletBoundaryEigenvalue_def, ← residueCard_def]
    change (q - 1) / (q * (1 - q ^ (-a - 1))) * q ^ (-a * (N : ℝ)) =
      ((q - 1) / q) * (q ^ (-a * (N : ℝ)) / (1 - q ^ (-a - 1)))
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hfn]
  refine ((hu.div hv hden_ne).const_mul ((q - 1) / q)).congr_deriv ?_
  rw [hrpow_inv]
  have hq_ap1_pos : (0 : ℝ) < q ^ (α + 1) := Real.rpow_pos_of_pos hq_pos _
  have hq_ap1_ne0 : q ^ (α + 1) ≠ 0 := hq_ap1_pos.ne'
  have hden_ne' : 1 - (q ^ (α + 1))⁻¹ ≠ 0 := by rwa [← hrpow_inv]
  field_simp [hq_pos.ne', hq_ap1_ne0, hq_ap1_ne, hden_ne']

/-- Strict monotonicity of $\alpha \mapsto \lambda_N^{(\alpha)}$ on $(0, \infty)$ for every
integer $N \le -1$ (Section 4). -/
theorem strictMonoOn_dirichletBoundaryEigenvalue {N : ℤ} (hN : N ≤ -1) :
    StrictMonoOn (fun a ↦ dirichletBoundaryEigenvalue K N a) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro a ha
    exact (hasDerivAt_dirichletBoundaryEigenvalue K N ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha
    rw [(hasDerivAt_dirichletBoundaryEigenvalue K N ha).deriv]
    set q : ℝ := (residueCard K : ℝ)
    have ha_pos : 0 < a := Set.mem_Ioi.mp ha
    have hq : 1 < q := one_lt_residueCard_real K
    have hq_pos : 0 < q := zero_lt_one.trans hq
    have hq_ge_two : (2 : ℝ) ≤ q := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (two_le_residueCard K)
    have hq_pow : q < q ^ (a + 1) := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : (1 : ℝ) < a + 1)
    have hfrac_lt_one : 1 / (q ^ (a + 1) - 1) < 1 := by
      rw [div_lt_one (residueCard_rpow_add_one_sub_one_pos K ha)]
      linarith
    have hN_cast : (N : ℝ) ≤ -1 := by exact_mod_cast hN
    have hlast : 0 < -(N : ℝ) - 1 / (q ^ (a + 1) - 1) := by linarith
    have hf1 : 0 < (q - 1) / q := div_pos (by linarith) hq_pos
    have hf2 : 0 < q ^ (-a * (N : ℝ)) := Real.rpow_pos_of_pos hq_pos _
    have hf3 : 0 < Real.log q / (1 - q ^ (-a - 1)) :=
      div_pos (Real.log_pos hq) (one_sub_residueCard_rpow_neg_sub_one_pos K ha)
    exact mul_pos (mul_pos (mul_pos hf1 hf2) hf3) hlast

/-- Strict anti-monotonicity of $\alpha \mapsto \lambda_0^{(\alpha)}$ on $(0, \infty)$ at
$N = 0$. -/
theorem strictAntiOn_dirichletBoundaryEigenvalue_zero :
    StrictAntiOn (fun a ↦ dirichletBoundaryEigenvalue K 0 a) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro a ha
    exact (hasDerivAt_dirichletBoundaryEigenvalue K 0 ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha
    rw [(hasDerivAt_dirichletBoundaryEigenvalue K 0 ha).deriv]
    set q : ℝ := (residueCard K : ℝ)
    have hq : 1 < q := one_lt_residueCard_real K
    have hq_pos : 0 < q := zero_lt_one.trans hq
    have hf1 : 0 < (q - 1) / q := div_pos (by linarith) hq_pos
    have hf2 : 0 < q ^ (-a * ((0 : ℤ) : ℝ)) := Real.rpow_pos_of_pos hq_pos _
    have hf3 : 0 < Real.log q / (1 - q ^ (-a - 1)) :=
      div_pos (Real.log_pos hq) (one_sub_residueCard_rpow_neg_sub_one_pos K ha)
    have hlast : -((0 : ℤ) : ℝ) - 1 / (q ^ (a + 1) - 1) < 0 := by
      simp only [Int.cast_zero, neg_zero, zero_sub, Left.neg_neg_iff]
      exact div_pos zero_lt_one (residueCard_rpow_add_one_sub_one_pos K ha)
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hf1 hf2) hf3) hlast

/-- For $N = 0$, the boundary eigenvalue satisfies $\lambda_0^{(3)} < \lambda_0^{(2)}$ over every
non-Archimedean local field $K$. -/
theorem dirichletBoundaryEigenvalue_zero_two_gt_three :
    dirichletBoundaryEigenvalue K 0 3 < dirichletBoundaryEigenvalue K 0 2 :=
  strictAntiOn_dirichletBoundaryEigenvalue_zero K
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) (by norm_num : (2 : ℝ) < 3)

/-- Exact rational value $\lambda_0^{(2)} = 4/7$ for $K = \mathbb{Q}_2$ and $N = 0$. -/
theorem dirichletBoundaryEigenvalue_padicTwo_zero_two :
    dirichletBoundaryEigenvalue ℚ_[2] 0 2 = 4 / 7 := by
  rw [dirichletBoundaryEigenvalue_def, Padic.natCard_residueField]
  norm_num

/-- Exact rational value $\lambda_0^{(3)} = 8/15$ for $K = \mathbb{Q}_2$ and $N = 0$. -/
theorem dirichletBoundaryEigenvalue_padicTwo_zero_three :
    dirichletBoundaryEigenvalue ℚ_[2] 0 3 = 8 / 15 := by
  rw [dirichletBoundaryEigenvalue_def, Padic.natCard_residueField]
  norm_num

end CoefficientMonotonicity

end Papers.arxiv_2606_20567
