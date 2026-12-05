module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chord Definitions, Taylor Helpers, and Smooth Frenet Regularity

This module defines the discrete chordal Frenet quantities along a curve $\gamma : \mathbb{R} \to
\mathbb{R}^3$ and establishes uniform Taylor remainder bounds, $C^k$ regularity and higher
Frenet derivatives of unit-speed $C^6$ curves on compact subintervals $J = [a, b] \subset
\mathrm{int}(I)$ with $\kappa \ge \kappa_0 > 0$, and regularity of the asymptotic coefficients.

## Main declarations

- `Papers.«arxiv-2609.00673».chordUnitTangent`,
  `Papers.«arxiv-2609.00673».chordTurningTanHalf`,
  `Papers.«arxiv-2609.00673».chordBinormal`,
  `Papers.«arxiv-2609.00673».chordNormal`,
  `Papers.«arxiv-2609.00673».chordTorsionAngle`: chordal tangent, half-turning tangent,
  binormal, principal normal, and signed torsion angle along uniform step size $h$.
- `Papers.«arxiv-2609.00673».chordHalfTanCoeff3`,
  `Papers.«arxiv-2609.00673».chordBinormalCoeff2`,
  `Papers.«arxiv-2609.00673».chordSinPhiCoeff3`,
  `Papers.«arxiv-2609.00673».chordPhiCoeff3`: explicit $C^1$ / Lipschitz asymptotic coefficients.
- `Papers.«arxiv-2609.00673».frenet_contDiffOn_of_unitSpeed`,
  `Papers.«arxiv-2609.00673».iteratedDeriv_two_curveTangent_unitSpeed`,
  `Papers.«arxiv-2609.00673».iteratedDeriv_three_curveTangent_unitSpeed`,
  `Papers.«arxiv-2609.00673».iteratedDeriv_two_three_curveBinormal_unitSpeed`: higher Frenet
  regularity and derivatives on $J$.
- `Papers.«arxiv-2609.00673».chordHalfTanCoeff3_lipschitzOnWith`,
  `Papers.«arxiv-2609.00673».chordBinormalCoeff2_regularity`,
  `Papers.«arxiv-2609.00673».chordPhiCoeff3_regularity`: coefficient regularity on $J$.

## Source correspondence

- Smooth consistency preliminaries: discrete Frenet chords, $C^6$ Frenet derivative formulas,
  and uniform coefficient regularity used in the second-order smooth consistency proposition.
-/

@[expose] public section

open Set Filter WithLp
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section ChordDefinitions

/-- The unit chord tangent vector
$\|\gamma(s + h) - \gamma(s)\|^{-1}(\gamma(s + h) - \gamma(s))$ for step $h$ at $s$. -/
noncomputable def chordUnitTangent (γ : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  ‖γ (s + h) - γ s‖⁻¹ • (γ (s + h) - γ s)

/-- Definitional unfolding of `chordUnitTangent`. -/
lemma chordUnitTangent_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordUnitTangent γ s h = ‖γ (s + h) - γ s‖⁻¹ • (γ (s + h) - γ s) := rfl

/-- The half-turning-angle tangent $\tan(\theta/2)$ between consecutive unit chord tangents
at $s - h$ and $s$. -/
noncomputable def chordTurningTanHalf (γ : ℝ → ℝ³) (s h : ℝ) : ℝ :=
  Real.tan (Real.arccos ⟪chordUnitTangent γ (s - h) h, chordUnitTangent γ s h⟫ / 2)

/-- Definitional unfolding of `chordTurningTanHalf`. -/
lemma chordTurningTanHalf_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordTurningTanHalf γ s h =
      Real.tan (Real.arccos ⟪chordUnitTangent γ (s - h) h, chordUnitTangent γ s h⟫ / 2) := rfl

/-- The normalized discrete binormal vector from the cross product of consecutive unit chord
tangents at $s - h$ and $s$. -/
noncomputable def chordBinormal (γ : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  ‖InnerProductGeometry.cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h)‖⁻¹ •
    InnerProductGeometry.cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h)

/-- Definitional unfolding of `chordBinormal`. -/
lemma chordBinormal_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordBinormal γ s h =
      ‖InnerProductGeometry.cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h)‖⁻¹ •
        InnerProductGeometry.cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) := rfl

/-- The discrete principal normal vector $B(s, h) \times T(s, h)$. -/
noncomputable def chordNormal (γ : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  InnerProductGeometry.cross3 (chordBinormal γ s h) (chordUnitTangent γ s h)

/-- Definitional unfolding of `chordNormal`. -/
lemma chordNormal_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordNormal γ s h =
      InnerProductGeometry.cross3 (chordBinormal γ s h) (chordUnitTangent γ s h) := rfl

/-- The signed discrete torsion angle $\phi \in (-\pi, \pi]$ between consecutive discrete
binormal frames at $s$ and $s + h$. -/
noncomputable def chordTorsionAngle (γ : ℝ → ℝ³) (s h : ℝ) : ℝ :=
  Complex.arg
    ⟨⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫,
      -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫⟩

/-- Definitional unfolding of `chordTorsionAngle`. -/
lemma chordTorsionAngle_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordTorsionAngle γ s h =
      Complex.arg
        ⟨⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫,
          -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫⟩ := rfl

/-- Explicit $O(h^3)$ coefficient $(\kappa'' + \kappa^3 - \kappa \tau^2) / 24$ in the refined
half-turning-angle tangent expansion. -/
noncomputable def chordHalfTanCoeff3 (γ : ℝ → ℝ³) (s : ℝ) : ℝ :=
  (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) s +
    InnerProductGeometry.frenetCurvature γ s ^ 3 -
    InnerProductGeometry.frenetCurvature γ s *
      InnerProductGeometry.frenetTorsion γ s ^ 2) / 24

/-- Definitional unfolding of `chordHalfTanCoeff3`. -/
lemma chordHalfTanCoeff3_def (γ : ℝ → ℝ³) (s : ℝ) :
    chordHalfTanCoeff3 γ s =
      (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) s +
        InnerProductGeometry.frenetCurvature γ s ^ 3 -
        InnerProductGeometry.frenetCurvature γ s *
          InnerProductGeometry.frenetTorsion γ s ^ 2) / 24 := rfl

/-- Explicit $O(h^2)$ coefficient $C_B$ in the discrete binormal expansion. -/
noncomputable def chordBinormalCoeff2 (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  -((InnerProductGeometry.frenetCurvature γ s *
      InnerProductGeometry.frenetTorsion γ s) / 6) •
      InnerProductGeometry.curveTangent γ s -
    ((2 * deriv (InnerProductGeometry.frenetCurvature γ) s *
        InnerProductGeometry.frenetTorsion γ s +
      InnerProductGeometry.frenetCurvature γ s *
        deriv (InnerProductGeometry.frenetTorsion γ) s) /
      (12 * InnerProductGeometry.frenetCurvature γ s)) •
      InnerProductGeometry.principalNormal γ s

/-- Definitional unfolding of `chordBinormalCoeff2`. -/
lemma chordBinormalCoeff2_def (γ : ℝ → ℝ³) (s : ℝ) :
    chordBinormalCoeff2 γ s =
      -((InnerProductGeometry.frenetCurvature γ s *
          InnerProductGeometry.frenetTorsion γ s) / 6) •
          InnerProductGeometry.curveTangent γ s -
        ((2 * deriv (InnerProductGeometry.frenetCurvature γ) s *
            InnerProductGeometry.frenetTorsion γ s +
          InnerProductGeometry.frenetCurvature γ s *
            deriv (InnerProductGeometry.frenetTorsion γ) s) /
          (12 * InnerProductGeometry.frenetCurvature γ s)) •
          InnerProductGeometry.principalNormal γ s := rfl

/-- Explicit $O(h^3)$ coefficient $E$ in the expansion of $\sin \phi_i^h$. -/
noncomputable def chordSinPhiCoeff3 (γ : ℝ → ℝ³) (m : ℝ) : ℝ :=
  InnerProductGeometry.frenetCurvature γ m ^ 2 * InnerProductGeometry.frenetTorsion γ m / 8 -
    InnerProductGeometry.frenetTorsion γ m ^ 3 / 6 +
    iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) m / 8 +
    deriv (InnerProductGeometry.frenetCurvature γ) m *
      deriv (InnerProductGeometry.frenetTorsion γ) m /
      (6 * InnerProductGeometry.frenetCurvature γ m) +
    iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) m *
      InnerProductGeometry.frenetTorsion γ m /
      (6 * InnerProductGeometry.frenetCurvature γ m) -
    deriv (InnerProductGeometry.frenetCurvature γ) m ^ 2 *
      InnerProductGeometry.frenetTorsion γ m /
      (6 * InnerProductGeometry.frenetCurvature γ m ^ 2)

/-- Definitional unfolding of `chordSinPhiCoeff3`. -/
lemma chordSinPhiCoeff3_def (γ : ℝ → ℝ³) (m : ℝ) :
    chordSinPhiCoeff3 γ m =
      InnerProductGeometry.frenetCurvature γ m ^ 2 *
          InnerProductGeometry.frenetTorsion γ m / 8 -
        InnerProductGeometry.frenetTorsion γ m ^ 3 / 6 +
        iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) m / 8 +
        deriv (InnerProductGeometry.frenetCurvature γ) m *
          deriv (InnerProductGeometry.frenetTorsion γ) m /
          (6 * InnerProductGeometry.frenetCurvature γ m) +
        iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) m *
          InnerProductGeometry.frenetTorsion γ m /
          (6 * InnerProductGeometry.frenetCurvature γ m) -
        deriv (InnerProductGeometry.frenetCurvature γ) m ^ 2 *
          InnerProductGeometry.frenetTorsion γ m /
          (6 * InnerProductGeometry.frenetCurvature γ m ^ 2) := rfl

/-- Explicit $O(h^3)$ coefficient $A_\phi = E + \tau^3 / 6$ in the refined expansion of
$\phi_i^h$. -/
noncomputable def chordPhiCoeff3 (γ : ℝ → ℝ³) (m : ℝ) : ℝ :=
  chordSinPhiCoeff3 γ m + InnerProductGeometry.frenetTorsion γ m ^ 3 / 6

/-- Definitional unfolding of `chordPhiCoeff3`. -/
lemma chordPhiCoeff3_def (γ : ℝ → ℝ³) (m : ℝ) :
    chordPhiCoeff3 γ m =
      chordSinPhiCoeff3 γ m + InnerProductGeometry.frenetTorsion γ m ^ 3 / 6 := rfl

end ChordDefinitions

section AlgebraicAndTrigIdentities

/-- Half-angle tangent identity $\tan(\arccos(c)/2) = \sqrt{(1 - c)/(1 + c)}$ for
$c \in (-1, 1]$. -/
theorem tan_half_arccos_eq_sqrt {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    Real.tan (Real.arccos c / 2) = √((1 - c) / (1 + c)) := by
  have hθ0 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
  have hθpi : Real.arccos c < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi c) ?_
    intro hpi
    have hcos : Real.cos (Real.arccos c) = Real.cos Real.pi := congrArg Real.cos hpi
    rw [Real.cos_arccos (by linarith) hc2, Real.cos_pi] at hcos
    linarith
  have hhalf_pos : 0 < Real.cos (Real.arccos c / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  have h1c_pos : 0 < 1 + c := by linarith
  have h1c_nonneg : 0 ≤ 1 - c := by linarith
  have hsin_sq : Real.sin (Real.arccos c / 2) ^ 2 = (1 - c) / 2 := by
    have h2 := Real.cos_two_mul (Real.arccos c / 2)
    have hmul : 2 * (Real.arccos c / 2) = Real.arccos c := by ring
    rw [hmul, Real.cos_arccos (by linarith) hc2, Real.cos_sq'] at h2
    linarith
  have hcos_sq : Real.cos (Real.arccos c / 2) ^ 2 = (1 + c) / 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.arccos c / 2)
    linarith
  have htan_nonneg : 0 ≤ Real.tan (Real.arccos c / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hhalf_pos.le
  refine (sq_eq_sq₀ htan_nonneg (Real.sqrt_nonneg _)).mp ?_
  rw [Real.tan_eq_sin_div_cos, div_pow, hsin_sq, hcos_sq,
    Real.sq_sqrt (div_nonneg h1c_nonneg h1c_pos.le)]
  field_simp [h1c_pos.ne']

/-- Half-angle tangent identity $\tan(\arccos(c)/2) = \sqrt{1 - c^2} / (1 + c)$ for
$c \in (-1, 1]$. -/
theorem tan_half_arccos_eq_sin_div {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    Real.tan (Real.arccos c / 2) = √(1 - c ^ 2) / (1 + c) := by
  rw [tan_half_arccos_eq_sqrt hc1 hc2]
  have h1c_pos : 0 < 1 + c := by linarith
  have h1c_nonneg : 0 ≤ 1 - c := by linarith
  have hsq : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  rw [hsq, Real.sqrt_mul h1c_nonneg]
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1c_pos.le)).mp ?_
  rw [Real.sq_sqrt (div_nonneg h1c_nonneg h1c_pos.le), div_pow, mul_pow,
    Real.sq_sqrt h1c_nonneg, Real.sq_sqrt h1c_pos.le]
  field_simp [h1c_pos.ne']

/-- For unit vectors $u, v \in \mathbb{R}^3$ with $\langle u, v \rangle > -1$,
$\tan(\arccos\langle u, v \rangle / 2) = \|u \times v\| / (\|u\|\|v\| + \langle u, v \rangle)$. -/
theorem tan_half_arccos_inner_eq_norm_cross3_div {u v : ℝ³}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : -1 < ⟪u, v⟫) :
    Real.tan (Real.arccos ⟪u, v⟫ / 2) =
      ‖InnerProductGeometry.cross3 u v‖ / (‖u‖ * ‖v‖ + ⟪u, v⟫) := by
  have hle : ⟪u, v⟫ ≤ 1 := by
    have hcs := real_inner_le_norm u v
    simpa [hu, hv] using hcs
  rw [tan_half_arccos_eq_sin_div huv hle, hu, hv, one_mul]
  congr 1
  have hcross : ‖InnerProductGeometry.cross3 u v‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [InnerProductGeometry.norm_cross3_sq, hu, hv]; ring
  rw [← hcross, Real.sqrt_sq (norm_nonneg _)]

/-- For unit vectors $u, v \in \mathbb{R}^3$ with $\langle u, v \rangle > -1$,
$\tan(\arccos\langle u, v \rangle / 2) = \|(v - u) / 2\| / \sqrt{1 - \|(v - u) / 2\|^2}$. -/
theorem tan_half_arccos_inner_eq_norm_diff_half {u v : ℝ³}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : -1 < ⟪u, v⟫) :
    Real.tan (Real.arccos ⟪u, v⟫ / 2) =
      ‖(2 : ℝ)⁻¹ • (v - u)‖ / √(1 - ‖(2 : ℝ)⁻¹ • (v - u)‖ ^ 2) := by
  have hle : ⟪u, v⟫ ≤ 1 := by
    have hcs := real_inner_le_norm u v
    simpa [hu, hv] using hcs
  rw [tan_half_arccos_eq_sqrt huv hle]
  have hnorm_sq : ‖(2 : ℝ)⁻¹ • (v - u)‖ ^ 2 = (1 - ⟪u, v⟫) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow,
      norm_sub_sq_real, hu, hv, real_inner_comm v u]
    ring
  have h1_sub : 1 - ‖(2 : ℝ)⁻¹ • (v - u)‖ ^ 2 = (1 + ⟪u, v⟫) / 2 := by linarith
  have hpos : 0 < (1 + ⟪u, v⟫) / 2 := by linarith
  have h1c_pos : 0 < 1 + ⟪u, v⟫ := by linarith
  have h1c_nonneg : 0 ≤ 1 - ⟪u, v⟫ := by linarith
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [Real.sq_sqrt (div_nonneg h1c_nonneg h1c_pos.le), div_pow, hnorm_sq,
    show 1 - (1 - ⟪u, v⟫) / 2 = (1 + ⟪u, v⟫) / 2 by ring, Real.sq_sqrt hpos.le]
  field_simp

/-- When `InnerProductGeometry.cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0`
and the chords are nondegenerate, `(chordUnitTangent, chordNormal, chordBinormal)` is a
right-handed orthonormal frame. -/
theorem isRightHandedFrame3_chordFrame {γ : ℝ → ℝ³} {s h : ℝ}
    (hT : chordUnitTangent γ s h ≠ 0)
    (hB : InnerProductGeometry.cross3
      (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0) :
    InnerProductGeometry.IsRightHandedFrame3
      (chordUnitTangent γ s h) (chordNormal γ s h) (chordBinormal γ s h) := by
  have hnT : ‖chordUnitTangent γ s h‖ = 1 := by
    rw [chordUnitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    have hsub : γ (s + h) - γ s ≠ 0 := by
      intro h0
      apply hT
      simp [chordUnitTangent_def, h0]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub)
  have hnB : ‖chordBinormal γ s h‖ = 1 := by
    rw [chordBinormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB)
  have hBT : ⟪chordBinormal γ s h, chordUnitTangent γ s h⟫ = 0 := by
    rw [chordBinormal_def, real_inner_smul_left,
      InnerProductGeometry.inner_cross3_right_self, mul_zero]
  have hnN : ‖chordNormal γ s h‖ = 1 := by
    rw [chordNormal_def, InnerProductGeometry.norm_cross3_of_inner_eq_zero hBT, hnB, hnT, mul_one]
  have hTN : ⟪chordUnitTangent γ s h, chordNormal γ s h⟫ = 0 := by
    rw [chordNormal_def, InnerProductGeometry.inner_cross3_self]
  have hTB : ⟪chordUnitTangent γ s h, chordBinormal γ s h⟫ = 0 := by
    rw [real_inner_comm, hBT]
  have hcross : chordBinormal γ s h =
      InnerProductGeometry.cross3 (chordUnitTangent γ s h) (chordNormal γ s h) := by
    rw [chordNormal_def, InnerProductGeometry.cross3_cross3_right,
      real_inner_self_eq_norm_sq, hnT, one_pow, one_smul,
      hTB, zero_smul, sub_zero]
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  exact ⟨hnT, hnN, hTN, hcross⟩

/-- When consecutive discrete binormals are nondegenerate, the complex vector defining
`chordTorsionAngle` has unit norm, and its real and imaginary parts are the cosine and sine of
`chordTorsionAngle`. -/
theorem chordTorsionAngle_sin_cos {γ : ℝ → ℝ³} {s h : ℝ}
    (hT : chordUnitTangent γ s h ≠ 0)
    (hB0 : InnerProductGeometry.cross3
      (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0)
    (hB1 : InnerProductGeometry.cross3
      (chordUnitTangent γ s h) (chordUnitTangent γ (s + h) h) ≠ 0) :
    Real.sin (chordTorsionAngle γ s h) =
        -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫ ∧
      Real.cos (chordTorsionAngle γ s h) =
        ⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫ := by
  have hf := isRightHandedFrame3_chordFrame hT hB0
  have hnB1 : ‖chordBinormal γ (s + h) h‖ = 1 := by
    rw [chordBinormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    have hsub : s + h - h = s := by ring
    rw [hsub]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB1)
  have hB1T : ⟪chordUnitTangent γ s h, chordBinormal γ (s + h) h⟫ = 0 := by
    rw [chordBinormal_def]
    have hsub : s + h - h = s := by ring
    rw [hsub, real_inner_smul_right, InnerProductGeometry.inner_self_cross3, mul_zero]
  have hexp := hf.eq_inner_smul_add (chordBinormal γ (s + h) h)
  rw [hB1T, zero_smul, zero_add] at hexp
  have hnorm_sq : ‖chordBinormal γ (s + h) h‖ ^ 2 =
      ⟪chordNormal γ s h, chordBinormal γ (s + h) h⟫ ^ 2 +
        ⟪chordBinormal γ s h, chordBinormal γ (s + h) h⟫ ^ 2 := by
    conv_lhs => rw [hexp]
    rw [norm_add_sq_real, norm_smul, norm_smul, hf.norm_n, hf.norm_b, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hf.inner_n_b]
    simp [Real.norm_eq_abs, sq_abs]
  set z : ℂ := ⟨⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫,
    -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫⟩
  have hz_norm : ‖z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z]
    have h1 := real_inner_comm (chordBinormal γ s h) (chordBinormal γ (s + h) h)
    have h2 := real_inner_comm (chordNormal γ s h) (chordBinormal γ (s + h) h)
    rw [← sq, ← sq, neg_sq, h2, h1, add_comm, ← hnorm_sq, hnB1, one_pow]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    norm_num at hz_norm
  refine ⟨?_, ?_⟩
  · rw [chordTorsionAngle_def]
    change Real.sin (Complex.arg z) = _
    rw [Complex.sin_arg, hz_norm, div_one]
  · rw [chordTorsionAngle_def]
    change Real.cos (Complex.arg z) = _
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]

end AlgebraicAndTrigIdentities

section TaylorAndNormHelpers

/-- If `γ` is `C^m` on `I` and `s ∈ interior I`, then `γ` is `C^m` at `s`. -/
lemma contDiffAt_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {I : Set ℝ} {m : ℕ} {s : ℝ} (hγ : ContDiffOn ℝ m γ I) (hs : s ∈ interior I) :
    ContDiffAt ℝ m γ s :=
  (hγ.contDiffWithinAt (interior_subset hs)).contDiffAt (mem_interior_iff_mem_nhds.mp hs)

/-- Successive derivatives of `γ` are `C^(m - k)` at every point of `interior I`. -/
lemma contDiffAt_iterate_deriv_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {I : Set ℝ} {m k : ℕ} {s : ℝ}
    (hγ : ContDiffOn ℝ m γ I) (hk : k ≤ m) (hs : s ∈ interior I) :
    ContDiffAt ℝ (m - k : ℕ) (deriv^[k] γ) s := by
  induction k generalizing m with
  | zero => simpa using contDiffAt_of_mem_interior hγ hs
  | succ k ih =>
    have hγ' : ContDiffAt ℝ ((m - k : ℕ)) (deriv^[k] γ) s := ih hγ (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ']
    refine hγ'.derivWithin (m := (m - (k + 1) : ℕ)) ?_
    norm_cast
    omega

/-- Continuous `k`-th derivative at `y` when `f` is `C^k` at `y`. -/
private lemma continuousAt_iterate_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : ℝ → E} {y : ℝ} (hf : ContDiffAt ℝ k f y) :
    ContinuousAt (deriv^[k] f) y := by
  induction k generalizing f with
  | zero => simpa using hf.continuousAt
  | succ k ih =>
    have hf1 : ContDiffAt ℝ k (deriv f) y := hf.derivWithin (m := k) (by norm_cast)
    simpa [Function.iterate_succ_apply] using ih hf1

/-- Uniform bound on `‖iteratedDeriv k f y‖` over a compact interval `Icc a b` when `f` is
`C^k` at every point of `Icc a b`. -/
lemma uniform_iteratedDeriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {m k : ℕ} (hab : a ≤ b)
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ m f y) (hk : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b, ‖iteratedDeriv k f y‖ ≤ C := by
  have hcont : ContinuousOn (fun y ↦ ‖iteratedDeriv k f y‖) (Icc a b) := by
    intro y hy
    have hck : ContDiffAt ℝ k f y := (hf y hy).of_le (by exact_mod_cast hk)
    have hcont_at : ContinuousAt (iteratedDeriv k f) y := by
      have heq : iteratedDeriv k f = deriv^[k] f := iteratedDeriv_eq_iterate
      rw [heq]
      exact continuousAt_iterate_deriv_of_contDiffAt hck
    exact hcont_at.norm.continuousWithinAt
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨‖iteratedDeriv k f y₀‖, norm_nonneg _, fun y hy ↦ hy₀ hy⟩

/-- Uniform bound on `‖f y‖` over `Icc a b` when `f` is continuous at every point of `Icc a b`. -/
lemma uniform_norm_bound_on_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ∀ y ∈ Icc a b, ContinuousAt f y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b, ‖f y‖ ≤ C := by
  have hcont : ContinuousOn (fun y ↦ ‖f y‖) (Icc a b) :=
    fun y hy ↦ (hf y hy).norm.continuousWithinAt
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  exact ⟨‖f y₀‖, norm_nonneg _, fun y hy ↦ hy₀ hy⟩

/-- Taylor remainder bound on `[c, x]` or `[x, c]` in terms of a uniform bound `C` on
`‖iteratedDeriv (n + 1) f y‖` over `Icc a b`. -/
lemma uniform_taylor_remainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c x C : ℝ} {n : ℕ}
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (n + 1) f y)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv (n + 1) f y‖ ≤ C) :
    ‖f x - ∑ k ∈ Finset.range (n + 1),
        (((Nat.factorial k : ℝ)⁻¹ * (x - c) ^ k)) • iteratedDeriv k f c‖ ≤
      C * |x - c| ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC c hc)
  rcases eq_or_ne c x with rfl | hcx
  · simp [Finset.sum_range_succ']
  · rcases lt_or_gt_of_ne hcx with hlt | hgt
    · have hsub : Icc c x ⊆ Icc a b := Icc_subset_Icc hc.1 hx.2
      have hcd : ContDiffOn ℝ (n + 1) f (Icc c x) := fun y hy ↦ (hf y (hsub hy)).contDiffWithinAt
      have hC' : ∀ y ∈ Icc c x, ‖iteratedDerivWithin (n + 1) f (Icc c x) y‖ ≤ C := by
        intro y hy
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) (hf y (hsub hy)) hy]
        exact hC y (hsub hy)
      have hrem := taylor_mean_remainder_bound hcd (right_mem_Icc.mpr hlt.le) hC'
      rw [taylor_within_apply] at hrem
      have hsum : ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (x - c) ^ k) • iteratedDerivWithin k f (Icc c x) c =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (x - c) ^ k) • iteratedDeriv k f c := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ n + 1 := by
          rw [Finset.mem_range] at hk
          omega
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
          ((hf c hc).of_le (by exact_mod_cast hkm)) (left_mem_Icc.mpr hlt.le)]
      rw [hsum] at hrem
      rwa [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    · let g : ℝ → E := fun t ↦ f (-t)
      have hsub : Icc (-c) (-x) ⊆ (fun t ↦ -t) ⁻¹' Icc a b := by
        intro y hy
        exact ⟨by linarith [hy.2, hx.1], by linarith [hy.1, hc.2]⟩
      have hlt : -c < -x := neg_lt_neg hgt
      have hg : ∀ y ∈ Icc (-c) (-x), ContDiffAt ℝ (n + 1) g y := by
        intro y hy
        exact (hf (-y) (hsub hy)).comp y contDiff_neg.contDiffAt
      have hcd : ContDiffOn ℝ (n + 1) g (Icc (-c) (-x)) := fun y hy ↦ (hg y hy).contDiffWithinAt
      have hC' : ∀ y ∈ Icc (-c) (-x), ‖iteratedDerivWithin (n + 1) g (Icc (-c) (-x)) y‖ ≤ C := by
        intro y hy
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) (hg y hy) hy]
        change ‖iteratedDeriv (n + 1) (fun t ↦ f (-t)) y‖ ≤ C
        rw [iteratedDeriv_comp_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        exact hC (-y) (hsub hy)
      have hrem := taylor_mean_remainder_bound hcd (right_mem_Icc.mpr hlt.le) hC'
      rw [taylor_within_apply] at hrem
      have hsum : ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (-x - -c) ^ k) •
              iteratedDerivWithin k g (Icc (-c) (-x)) (-c) =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (x - c) ^ k) • iteratedDeriv k f c := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ n + 1 := by
          rw [Finset.mem_range] at hk
          omega
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
          ((hg (-c) (left_mem_Icc.mpr hlt.le)).of_le (by exact_mod_cast hkm))
          (left_mem_Icc.mpr hlt.le)]
        change ((Nat.factorial k : ℝ)⁻¹ * (-x - -c) ^ k) •
          iteratedDeriv k (fun t ↦ f (-t)) (-c) = _
        rw [iteratedDeriv_comp_neg, neg_neg, smul_smul]
        congr 1
        have heq : -x - -c = (-1 : ℝ) * (x - c) := by ring
        have h1 : (-1 : ℝ) ^ k * (x - c) ^ k * (-1 : ℝ) ^ k = (x - c) ^ k := by
          rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        rw [heq, mul_pow, mul_assoc ((Nat.factorial k : ℝ)⁻¹), h1]
      rw [hsum] at hrem
      have habs : -x - -c = |x - c| := by
        rw [abs_of_neg (sub_neg.mpr hgt)]
        ring
      rw [habs] at hrem
      simpa [g] using hrem

/-- Second-order error bound for `(√(1 + u))⁻¹ ≈ 1 - u / 2` when `|u| ≤ 1 / 2`. -/
private lemma abs_inv_sqrt_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(√(1 + u))⁻¹ - (1 - u / 2)| ≤ 2 * u ^ 2 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have hs_gt : (1 / 2 : ℝ) < √(1 + u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hlin_pos : 3 / 4 ≤ 1 - u / 2 := by linarith
  have hfac_gt : 1 < 1 + √(1 + u) * (1 - u / 2) := by nlinarith
  have hden_pos : 1 / 2 < √(1 + u) * (1 + √(1 + u) * (1 - u / 2)) := by nlinarith
  have hs0 : √(1 + u) ≠ 0 := by linarith
  have h1 : 1 + √(1 + u) * (1 - u / 2) ≠ 0 := by linarith
  have hsq : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hdiff : (√(1 + u))⁻¹ - (1 - u / 2) =
      u ^ 2 * (3 / 4 - u / 4) / (√(1 + u) * (1 + √(1 + u) * (1 - u / 2))) := by
    rw [eq_div_iff (mul_ne_zero hs0 h1)]
    calc ((√(1 + u))⁻¹ - (1 - u / 2)) * (√(1 + u) * (1 + √(1 + u) * (1 - u / 2)))
        = (1 + √(1 + u) * (1 - u / 2)) - (1 - u / 2) * √(1 + u) -
            (1 - u / 2) ^ 2 * √(1 + u) ^ 2 := by
          rw [sub_mul, inv_mul_cancel_left₀ hs0]; ring
      _ = 1 - (1 - u / 2) ^ 2 * (1 + u) := by rw [hsq]; ring
      _ = u ^ 2 * (3 / 4 - u / 4) := by ring
  rw [hdiff, abs_div, abs_mul, abs_sq, abs_of_pos (by linarith : 0 < √(1 + u) *
    (1 + √(1 + u) * (1 - u / 2)))]
  have hnum : |3 / 4 - u / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc u ^ 2 * |3 / 4 - u / 4| / (√(1 + u) * (1 + √(1 + u) * (1 - u / 2)))
      ≤ u ^ 2 * 1 / (1 / 2) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (sq_nonneg _))
          (by norm_num) hden_pos.le
    _ = 2 * u ^ 2 := by ring

/-- Scalar inverse-norm expansion helper used in `normInv_smul_add_sq_expansion`. -/
private lemma abs_inv_norm_sub_lin_le {w : ℝ³} {h ev A K : ℝ}
    (hsmall : K * h ^ 2 ≤ 1 / 2)
    (hudiff : |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ev| ≤ A * h ^ 4)
    (hule : |‖w‖ ^ 2 - 1| ≤ K * h ^ 2) :
    |‖w‖⁻¹ - (1 - h ^ 2 * ev)| ≤ (2 * K ^ 2 + A / 2) * h ^ 4 := by
  have heq : ‖w‖ = √(1 + (‖w‖ ^ 2 - 1)) := by
    rw [show 1 + (‖w‖ ^ 2 - 1) = ‖w‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
  have hinv_sqrt : |‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2)| ≤ 2 * (‖w‖ ^ 2 - 1) ^ 2 := by
    have hs := abs_inv_sqrt_one_add_sub_le (hule.trans hsmall)
    rwa [← heq] at hs
  have h1 : (1 - (‖w‖ ^ 2 - 1) / 2) - (1 - h ^ 2 * ev) =
      -((‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ev) / 2 := by ring
  have h2 : ‖w‖⁻¹ - (1 - h ^ 2 * ev) =
      (‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2)) + ((1 - (‖w‖ ^ 2 - 1) / 2) - (1 - h ^ 2 * ev)) := by
    ring
  have h3 := abs_add_le (‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2))
    ((1 - (‖w‖ ^ 2 - 1) / 2) - (1 - h ^ 2 * ev))
  have h4 : |(1 - (‖w‖ ^ 2 - 1) / 2) - (1 - h ^ 2 * ev)| =
      |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ev| / 2 := by
    rw [h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have husq : (‖w‖ ^ 2 - 1) ^ 2 ≤ K ^ 2 * h ^ 4 := by
    have habs := abs_le.mp hule
    exact (sq_le_sq' habs.1 habs.2).trans_eq (by ring)
  calc |‖w‖⁻¹ - (1 - h ^ 2 * ev)|
      ≤ |‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2)| +
          |(1 - (‖w‖ ^ 2 - 1) / 2) - (1 - h ^ 2 * ev)| := by rw [h2]; exact h3
    _ = |‖w‖⁻¹ - (1 - (‖w‖ ^ 2 - 1) / 2)| + |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ev| / 2 := by rw [h4]
    _ ≤ 2 * (‖w‖ ^ 2 - 1) ^ 2 + (A * h ^ 4) / 2 :=
        add_le_add hinv_sqrt (div_le_div_of_nonneg_right hudiff (by norm_num))
    _ ≤ 2 * (K ^ 2 * h ^ 4) + (A * h ^ 4) / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left husq (by norm_num)) le_rfl
    _ = (2 * K ^ 2 + A / 2) * h ^ 4 := by ring

/-- Algebraic vector splitting for quadratic unit-vector normalization. -/
private lemma smul_inv_split {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α h₂ ev : ℝ) (w e v : E) :
    α • w - (e + h₂ • (v - ev • e)) =
      (α - (1 - h₂ * ev)) • w + (1 - h₂ * ev) • (w - (e + h₂ • v)) -
        ((h₂ * ev) * h₂) • v := by
  have hs1 : (α - (1 - h₂ * ev)) • w = α • w - (1 - h₂ * ev) • w := sub_smul _ _ _
  have hs2 : (1 - h₂ * ev) • (w - (e + h₂ • v)) =
      (1 - h₂ * ev) • w - (1 - h₂ * ev) • (e + h₂ • v) := smul_sub _ _ _
  have hs3 : (1 - h₂ * ev) • (e + h₂ • v) =
      (1 - h₂ * ev) • e + (1 - h₂ * ev) • (h₂ • v) := smul_add _ _ _
  have hs4 : (1 - h₂ * ev) • (h₂ • v) = h₂ • v - (h₂ * ev * h₂) • v := by
    rw [smul_smul, sub_mul, one_mul, sub_smul]
  rw [hs1, hs2, hs3, smul_sub, sub_smul, one_smul, sub_smul, one_smul, hs4]
  module

/-- Bounds on `‖w‖^2 - 1 - 2 h^2 ⟪e, v⟫` and `‖w‖^2 - 1` for `w = e + h^2 • v + ρ`. -/
private lemma norm_sq_sub_one_bounds {e v w : ℝ³} {h M R : ℝ}
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hv : ‖v‖ ≤ M) (hw : ‖w - (e + h ^ 2 • v)‖ ≤ R * h ^ 4) :
    ‖w‖ ≤ 1 + M + R ∧
      |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫| ≤ ((M + R) ^ 2 + 2 * R) * h ^ 4 ∧
      |‖w‖ ^ 2 - 1| ≤ (2 * M + (M + R) ^ 2 + 2 * R) * h ^ 2 := by
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith) hh1).trans_eq (one_pow 2)
  have hh4_nn : 0 ≤ h ^ 4 := pow_nonneg hh0.le 4
  have hh4_le : h ^ 4 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hh4_le_h2 : h ^ 4 ≤ h ^ 2 :=
    (show h ^ 4 = h ^ 2 * h ^ 2 by ring) ▸
      (mul_le_mul_of_nonneg_left hh2_le hh2_nn).trans_eq (mul_one _)
  have hh2v : ‖h ^ 2 • v‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh2_nn]
    exact (mul_le_mul hh2_le hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hρ_le : ‖w - (e + h ^ 2 • v)‖ ≤ R :=
    hw.trans ((mul_le_mul_of_nonneg_left hh4_le hR).trans_eq (mul_one _))
  have hev_norm : ‖e + h ^ 2 • v‖ ≤ 1 + M :=
    (norm_add_le e (h ^ 2 • v)).trans (by rw [he]; exact add_le_add le_rfl hh2v)
  have hw_eq : w = (e + h ^ 2 • v) + (w - (e + h ^ 2 • v)) := by abel
  have hw_norm : ‖w‖ ≤ 1 + M + R := by
    calc ‖w‖ = ‖(e + h ^ 2 • v) + (w - (e + h ^ 2 • v))‖ := by rw [← hw_eq]
      _ ≤ ‖e + h ^ 2 • v‖ + ‖w - (e + h ^ 2 • v)‖ := norm_add_le _ _
      _ ≤ 1 + M + R := add_le_add hev_norm hρ_le
  have hinner_ev : |⟪e, v⟫| ≤ M := by
    calc |⟪e, v⟫| ≤ ‖e‖ * ‖v‖ := abs_real_inner_le_norm e v
      _ = ‖v‖ := by rw [he, one_mul]
      _ ≤ M := hv
  have hinner_ρ : |⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫| ≤ (1 + M) * (R * h ^ 4) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hev_norm hw (norm_nonneg _) (by positivity))
  have hv_sq : ‖v‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv
  have hρ_sq : ‖w - (e + h ^ 2 • v)‖ ^ 2 ≤ R ^ 2 * h ^ 4 := by
    have h1 : ‖w - (e + h ^ 2 • v)‖ ^ 2 ≤ (R * h ^ 4) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (w - (e + h ^ 2 • v))]) hw
    have h2 : (R * h ^ 4) ^ 2 ≤ R ^ 2 * h ^ 4 := by
      calc (R * h ^ 4) ^ 2 = R ^ 2 * h ^ 4 * h ^ 4 := by ring
        _ ≤ R ^ 2 * h ^ 4 * 1 := mul_le_mul_of_nonneg_left hh4_le (by positivity)
        _ = R ^ 2 * h ^ 4 := mul_one _
    exact h1.trans h2
  have hdiff_u : (‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫ =
      h ^ 4 * ‖v‖ ^ 2 + 2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫ +
        ‖w - (e + h ^ 2 • v)‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖e + h ^ 2 • v‖ ^ 2 +
        2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫ + ‖w - (e + h ^ 2 • v)‖ ^ 2 := by
      conv_lhs => rw [hw_eq]
      rw [norm_add_sq_real]
    have h2 : ‖e + h ^ 2 • v‖ ^ 2 = 1 + 2 * h ^ 2 * ⟪e, v⟫ + h ^ 4 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, he, one_pow, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hh2_nn]
      ring
    linarith [h1, h2]
  have hudiff : |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫| ≤ ((M + R) ^ 2 + 2 * R) * h ^ 4 := by
    have h1 := abs_add_le
      (h ^ 4 * ‖v‖ ^ 2 + 2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫)
      (‖w - (e + h ^ 2 • v)‖ ^ 2)
    have h2 := abs_add_le (h ^ 4 * ‖v‖ ^ 2) (2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫)
    have ha : |h ^ 4 * ‖v‖ ^ 2| ≤ M ^ 2 * h ^ 4 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hv_sq hh4_nn).trans_eq (by ring)
    have hb : |2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫| ≤ (2 * (1 + M) * R) * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left hinner_ρ (by norm_num)).trans_eq (by ring)
    have hc : |‖w - (e + h ^ 2 • v)‖ ^ 2| ≤ R ^ 2 * h ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hρ_sq
    rw [hdiff_u]
    calc |h ^ 4 * ‖v‖ ^ 2 + 2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫ +
            ‖w - (e + h ^ 2 • v)‖ ^ 2|
        ≤ |h ^ 4 * ‖v‖ ^ 2 + 2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫| +
            |‖w - (e + h ^ 2 • v)‖ ^ 2| := h1
      _ ≤ (|h ^ 4 * ‖v‖ ^ 2| + |2 * ⟪e + h ^ 2 • v, w - (e + h ^ 2 • v)⟫|) +
            |‖w - (e + h ^ 2 • v)‖ ^ 2| := add_le_add h2 le_rfl
      _ ≤ M ^ 2 * h ^ 4 + (2 * (1 + M) * R) * h ^ 4 + R ^ 2 * h ^ 4 :=
          add_le_add (add_le_add ha hb) hc
      _ = ((M + R) ^ 2 + 2 * R) * h ^ 4 := by ring
  have hu0 : |2 * h ^ 2 * ⟪e, v⟫| ≤ 2 * M * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hh2_nn]
    exact (mul_le_mul_of_nonneg_left hinner_ev (by positivity)).trans_eq (by ring)
  have hule : |‖w‖ ^ 2 - 1| ≤ (2 * M + (M + R) ^ 2 + 2 * R) * h ^ 2 := by
    have h1 : ‖w‖ ^ 2 - 1 = ((‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫) + 2 * h ^ 2 * ⟪e, v⟫ := by ring
    have h3 : ((M + R) ^ 2 + 2 * R) * h ^ 4 ≤ ((M + R) ^ 2 + 2 * R) * h ^ 2 :=
      mul_le_mul_of_nonneg_left hh4_le_h2 (by positivity)
    calc |‖w‖ ^ 2 - 1| = |((‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫) + 2 * h ^ 2 * ⟪e, v⟫| := by
          rw [← h1]
      _ ≤ |(‖w‖ ^ 2 - 1) - 2 * h ^ 2 * ⟪e, v⟫| + |2 * h ^ 2 * ⟪e, v⟫| := abs_add_le _ _
      _ ≤ ((M + R) ^ 2 + 2 * R) * h ^ 4 + 2 * M * h ^ 2 := add_le_add hudiff hu0
      _ ≤ ((M + R) ^ 2 + 2 * R) * h ^ 2 + 2 * M * h ^ 2 := add_le_add h3 le_rfl
      _ = (2 * M + (M + R) ^ 2 + 2 * R) * h ^ 2 := by ring
  exact ⟨hw_norm, hudiff, hule⟩

/-- Quadratic normalization expansion: if `w = e + h^2 • v + O(h^4)` with `‖e‖ = 1`, then
`‖w‖⁻¹ • w = e + h^2 • (v - ⟪e, v⟫ • e) + O(h^4)` uniformly. -/
lemma normInv_smul_add_sq_expansion {e v w : ℝ³} {h M R : ℝ}
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hv : ‖v‖ ≤ M) (hw : ‖w - (e + h ^ 2 • v)‖ ≤ R * h ^ 4)
    (hsmall : (2 * M + (M + R) ^ 2 + 2 * R) * h ^ 2 ≤ 1 / 2) :
    ‖‖w‖⁻¹ • w - (e + h ^ 2 • (v - ⟪e, v⟫ • e))‖ ≤
      ((2 * (2 * M + (M + R) ^ 2 + 2 * R) ^ 2 + ((M + R) ^ 2 + 2 * R) / 2) *
          (1 + M + R) +
        R * (1 + M) + M ^ 2) * h ^ 4 := by
  obtain ⟨hw_norm, hudiff, hule⟩ := norm_sq_sub_one_bounds he hh0 hh1 hM hR hv hw
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith) hh1).trans_eq (one_pow 2)
  have hh4_nn : 0 ≤ h ^ 4 := pow_nonneg hh0.le 4
  have hinner_ev : |⟪e, v⟫| ≤ M := by
    calc |⟪e, v⟫| ≤ ‖e‖ * ‖v‖ := abs_real_inner_le_norm e v
      _ = ‖v‖ := by rw [he, one_mul]
      _ ≤ M := hv
  have hinv_approx := abs_inv_norm_sub_lin_le hsmall hudiff hule
  have hcoeff_bd : |1 - h ^ 2 * ⟪e, v⟫| ≤ 1 + M := by
    have h1 : |h ^ 2 * ⟪e, v⟫| ≤ M := by
      rw [abs_mul, abs_of_nonneg hh2_nn]
      exact (mul_le_mul hh2_le hinner_ev (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_sub 1 (h ^ 2 * ⟪e, v⟫)).trans (by rw [abs_one]; exact add_le_add le_rfl h1)
  have ht1 : ‖(‖w‖⁻¹ - (1 - h ^ 2 * ⟪e, v⟫)) • w‖ ≤
      (2 * (2 * M + (M + R) ^ 2 + 2 * R) ^ 2 + ((M + R) ^ 2 + 2 * R) / 2) * h ^ 4 *
        (1 + M + R) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hinv_approx hw_norm (norm_nonneg _) (by positivity)
  have ht2 : ‖(1 - h ^ 2 * ⟪e, v⟫) • (w - (e + h ^ 2 • v))‖ ≤ (1 + M) * (R * h ^ 4) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hcoeff_bd hw (norm_nonneg _) (by positivity)
  have ht3 : ‖((h ^ 2 * ⟪e, v⟫) * h ^ 2) • v‖ ≤ M ^ 2 * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, show (h ^ 2 * ⟪e, v⟫) * h ^ 2 = h ^ 4 * ⟪e, v⟫ by ring,
      abs_mul, abs_of_nonneg hh4_nn]
    calc h ^ 4 * |⟪e, v⟫| * ‖v‖ ≤ h ^ 4 * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner_ev hh4_nn) hv (norm_nonneg _)
            (by positivity)
      _ = M ^ 2 * h ^ 4 := by ring
  rw [smul_inv_split]
  have hn1 := norm_sub_le ((‖w‖⁻¹ - (1 - h ^ 2 * ⟪e, v⟫)) • w +
    (1 - h ^ 2 * ⟪e, v⟫) • (w - (e + h ^ 2 • v))) (((h ^ 2 * ⟪e, v⟫) * h ^ 2) • v)
  have hn2 := norm_add_le ((‖w‖⁻¹ - (1 - h ^ 2 * ⟪e, v⟫)) • w)
    ((1 - h ^ 2 * ⟪e, v⟫) • (w - (e + h ^ 2 • v)))
  calc ‖(‖w‖⁻¹ - (1 - h ^ 2 * ⟪e, v⟫)) • w +
          (1 - h ^ 2 * ⟪e, v⟫) • (w - (e + h ^ 2 • v)) -
          ((h ^ 2 * ⟪e, v⟫) * h ^ 2) • v‖
      ≤ (‖(‖w‖⁻¹ - (1 - h ^ 2 * ⟪e, v⟫)) • w‖ +
          ‖(1 - h ^ 2 * ⟪e, v⟫) • (w - (e + h ^ 2 • v))‖) +
          ‖((h ^ 2 * ⟪e, v⟫) * h ^ 2) • v‖ := hn1.trans (add_le_add hn2 le_rfl)
    _ ≤ ((2 * (2 * M + (M + R) ^ 2 + 2 * R) ^ 2 + ((M + R) ^ 2 + 2 * R) / 2) * h ^ 4 *
          (1 + M + R) + (1 + M) * (R * h ^ 4)) + M ^ 2 * h ^ 4 :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = ((2 * (2 * M + (M + R) ^ 2 + 2 * R) ^ 2 + ((M + R) ^ 2 + 2 * R) / 2) *
          (1 + M + R) +
        R * (1 + M) + M ^ 2) * h ^ 4 := by ring

end TaylorAndNormHelpers

section FrenetRegularityAndHigherDerivatives

/-- Near any point of `interior I` where `γ` is unit-speed, `curveTangent` agrees with
`deriv γ`. -/
lemma curveTangent_eventuallyEq_deriv {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    InnerProductGeometry.curveTangent γ =ᶠ[nhds s] deriv γ := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hs] with t ht
  rw [InnerProductGeometry.curveTangent_def, hunit t ht, inv_one, one_smul]

/-- Near any point of `interior I`, `curveNormalAccel γ` agrees with `deriv (deriv γ)`. -/
lemma curveNormalAccel_eventuallyEq_deriv_deriv {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    InnerProductGeometry.curveNormalAccel γ =ᶠ[nhds s] deriv (deriv γ) := by
  filter_upwards [isOpen_interior.mem_nhds hs] with t ht
  have hγt : ContDiffAt ℝ 2 γ t := (contDiffAt_of_mem_interior hγ ht).of_le (by norm_num)
  have hut : ∀ᶠ r in nhds t, ‖deriv γ r‖ = 1 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) hunit
  exact InnerProductGeometry.curveNormalAccel_of_unitSpeed hγt hut

/-- At every point `s ∈ interior I`, `curveTangent γ` is `C^5`. -/
lemma contDiffAt_curveTangent_of_mem_interior {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    ContDiffAt ℝ 5 (InnerProductGeometry.curveTangent γ) s := by
  have hd1 : ContDiffAt ℝ 5 (deriv γ) s :=
    (contDiffAt_of_mem_interior hγ hs).derivWithin (m := 5) (by norm_num)
  exact hd1.congr_of_eventuallyEq (curveTangent_eventuallyEq_deriv hunit hs)

/-- At every point `s ∈ interior I`, `curveNormalAccel γ` is `C^4`. -/
lemma contDiffAt_curveNormalAccel_of_mem_interior {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    ContDiffAt ℝ 4 (InnerProductGeometry.curveNormalAccel γ) s := by
  have hd1 : ContDiffAt ℝ 5 (deriv γ) s :=
    (contDiffAt_of_mem_interior hγ hs).derivWithin (m := 5) (by norm_num)
  have hd2 : ContDiffAt ℝ 4 (deriv (deriv γ)) s := hd1.derivWithin (m := 4) (by norm_num)
  exact hd2.congr_of_eventuallyEq (curveNormalAccel_eventuallyEq_deriv_deriv hγ hunit hs)

/-- At a point `s ∈ interior I` where `frenetCurvature γ s ≠ 0`, `frenetCurvature γ` is `C^4`. -/
lemma contDiffAt_frenetCurvature {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContDiffAt ℝ 4 (InnerProductGeometry.frenetCurvature γ) s := by
  have hκ_eq : InnerProductGeometry.frenetCurvature γ =ᶠ[nhds s]
      fun t ↦ √(‖deriv (deriv γ) t‖ ^ 2) := by
    filter_upwards [isOpen_interior.mem_nhds hs] with t ht
    have hγt : ContDiffAt ℝ 2 γ t := (contDiffAt_of_mem_interior hγ ht).of_le (by norm_num)
    have hut : ∀ᶠ r in nhds t, ‖deriv γ r‖ = 1 :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) hunit
    rw [InnerProductGeometry.frenetCurvature_of_unitSpeed hγt hut, Real.sqrt_sq (norm_nonneg _)]
  have hd2 : ContDiffAt ℝ 4 (deriv (deriv γ)) s :=
    (contDiffAt_of_mem_interior hγ hs).derivWithin (m := 5) (by norm_num) |>.derivWithin
      (m := 4) (by norm_num)
  have hsq : ContDiffAt ℝ 4 (fun t ↦ ‖deriv (deriv γ) t‖ ^ 2) s :=
    ((contDiff_norm_sq ℝ).contDiffAt (x := deriv (deriv γ) s)).comp s hd2
  have hne : ‖deriv (deriv γ) s‖ ^ 2 ≠ 0 := by
    have hγs : ContDiffAt ℝ 2 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
    have hus : ∀ᶠ r in nhds s, ‖deriv γ r‖ = 1 :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hs) hunit
    rw [← InnerProductGeometry.frenetCurvature_of_unitSpeed hγs hus]
    exact pow_ne_zero 2 hκ
  exact (hsq.sqrt hne).congr_of_eventuallyEq hκ_eq

/-- At a point `s ∈ interior I` where `frenetCurvature γ s ≠ 0`, `principalNormal γ` is `C^4`. -/
lemma contDiffAt_principalNormal {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContDiffAt ℝ 4 (InnerProductGeometry.principalNormal γ) s := by
  have hN_eq : InnerProductGeometry.principalNormal γ =ᶠ[nhds s]
      fun t ↦ (InnerProductGeometry.frenetCurvature γ t)⁻¹ •
        InnerProductGeometry.curveNormalAccel γ t := by
    filter_upwards [isOpen_interior.mem_nhds hs] with t ht
    have hγt : ContDiffAt ℝ 2 γ t := (contDiffAt_of_mem_interior hγ ht).of_le (by norm_num)
    have hut : ∀ᶠ r in nhds t, ‖deriv γ r‖ = 1 :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) hunit
    rw [InnerProductGeometry.principalNormal_def,
      InnerProductGeometry.frenetCurvature_of_unitSpeed hγt hut,
      InnerProductGeometry.curveNormalAccel_of_unitSpeed hγt hut]
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hs hκ
  have hA4 := contDiffAt_curveNormalAccel_of_mem_interior hγ hunit hs
  exact ((hκ4.inv hκ).smul hA4).congr_of_eventuallyEq hN_eq

/-- `ContDiffAt` for `cross3` of two `C^m` curves in `ℝ³`. -/
private lemma contDiffAt_cross3 {m : ℕ} {u v : ℝ → ℝ³} {s : ℝ}
    (hu : ContDiffAt ℝ m u s) (hv : ContDiffAt ℝ m v s) :
    ContDiffAt ℝ m (fun t ↦ InnerProductGeometry.cross3 (u t) (v t)) s := by
  have hui := contDiffAt_euclidean.mp hu
  have hvi := contDiffAt_euclidean.mp hv
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simpa [InnerProductGeometry.cross3_apply_zero] using
      ((hui 1).mul (hvi 2)).sub ((hui 2).mul (hvi 1))
  · simpa [InnerProductGeometry.cross3_apply_one] using
      ((hui 2).mul (hvi 0)).sub ((hui 0).mul (hvi 2))
  · simpa [InnerProductGeometry.cross3_apply_two] using
      ((hui 0).mul (hvi 1)).sub ((hui 1).mul (hvi 0))

/-- At a point `s ∈ interior I` where `frenetCurvature γ s ≠ 0`, `curveBinormal γ` is `C^4`. -/
lemma contDiffAt_curveBinormal {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContDiffAt ℝ 4 (InnerProductGeometry.curveBinormal γ) s := by
  have hT := (contDiffAt_curveTangent_of_mem_interior hγ hunit hs).of_le
    (by norm_num : (4 : WithTop ℕ∞) ≤ 5)
  have hN := contDiffAt_principalNormal hγ hunit hs hκ
  have hB : InnerProductGeometry.curveBinormal γ =
      fun t ↦ InnerProductGeometry.cross3 (InnerProductGeometry.curveTangent γ t)
        (InnerProductGeometry.principalNormal γ t) := by
    funext t; exact InnerProductGeometry.curveBinormal_eq_cross3 γ t
  rw [hB]
  exact contDiffAt_cross3 hT hN

/-- At a point `s ∈ interior I` where `frenetCurvature γ s ≠ 0`, `frenetTorsion γ` is `C^3`. -/
lemma contDiffAt_frenetTorsion {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContDiffAt ℝ 3 (InnerProductGeometry.frenetTorsion γ) s := by
  have hτ_eq : InnerProductGeometry.frenetTorsion γ =ᶠ[nhds s]
      fun t ↦ -⟪deriv (InnerProductGeometry.curveBinormal γ) t,
        InnerProductGeometry.principalNormal γ t⟫ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hs] with t ht
    rw [InnerProductGeometry.frenetTorsion_def, hunit t ht, inv_one, neg_mul, one_mul]
  have hB' : ContDiffAt ℝ 3 (deriv (InnerProductGeometry.curveBinormal γ)) s :=
    (contDiffAt_curveBinormal hγ hunit hs hκ).derivWithin (m := 3) (by norm_num)
  have hN := (contDiffAt_principalNormal hγ hunit hs hκ).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  exact ((hB'.inner ℝ hN).neg).congr_of_eventuallyEq hτ_eq

/-- Regularity `ContDiffOn` of `κ, N, B, τ` on a compact interval `J ⊆ interior I` with
`κ ≥ κ₀ > 0`. -/
theorem frenet_contDiffOn_of_unitSpeed {γ : ℝ → ℝ³} {I J : Set ℝ} {κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : J ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ J, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ContDiffOn ℝ 4 (InnerProductGeometry.frenetCurvature γ) J ∧
      ContDiffOn ℝ 4 (InnerProductGeometry.principalNormal γ) J ∧
      ContDiffOn ℝ 4 (InnerProductGeometry.curveBinormal γ) J ∧
      ContDiffOn ℝ 3 (InnerProductGeometry.frenetTorsion γ) J :=
  ⟨fun s hs ↦ (contDiffAt_frenetCurvature hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).contDiffWithinAt,
    fun s hs ↦ (contDiffAt_principalNormal hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).contDiffWithinAt,
    fun s hs ↦ (contDiffAt_curveBinormal hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).contDiffWithinAt,
    fun s hs ↦ (contDiffAt_frenetTorsion hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).contDiffWithinAt⟩

/-- Helper: `HasDerivAt` for `t ↦ c t • v t` when `c` and `v` are differentiable at `s`. -/
private lemma hasDerivAt_smul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {v : ℝ → E} {c' : ℝ} {v' : E} {s : ℝ}
    (hc : HasDerivAt c c' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ c t • v t) (c' • v s + c s • v') s :=
  (hc.smul hv).congr_deriv (add_comm _ _)

/-- Unit-speed regularity `deriv γ s ≠ 0` at `s ∈ interior I`. -/
private lemma deriv_ne_zero_of_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) : deriv γ s ≠ 0 := by
  intro h0
  have h1 := hunit s (interior_subset hs)
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Unit-speed normal acceleration nonvanishing from `frenetCurvature γ s ≠ 0`. -/
private lemma curveNormalAccel_ne_zero_of_ne {γ : ℝ → ℝ³} {s : ℝ}
    (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    InnerProductGeometry.curveNormalAccel γ s ≠ 0 :=
  (InnerProductGeometry.frenetCurvature_pos_iff.mp
    (lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg γ s) hκ.symm)).2

/-- Unit-speed `HasDerivAt` for `curveTangent γ` at `s ∈ interior I`. -/
private lemma hasDerivAt_curveTangent_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    HasDerivAt (InnerProductGeometry.curveTangent γ)
      (InnerProductGeometry.frenetCurvature γ s • InnerProductGeometry.principalNormal γ s) s := by
  have hγ2 : ContDiffAt ℝ 2 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
  simpa [hunit s (interior_subset hs)] using
    InnerProductGeometry.hasDerivAt_curveTangent hγ2 (deriv_ne_zero_of_unitSpeed hunit hs)

/-- Unit-speed `HasDerivAt` for `principalNormal γ` at `s ∈ interior I` with `κ(s) ≠ 0`. -/
private lemma hasDerivAt_principalNormal_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    HasDerivAt (InnerProductGeometry.principalNormal γ)
      (-InnerProductGeometry.frenetCurvature γ s • InnerProductGeometry.curveTangent γ s +
        InnerProductGeometry.frenetTorsion γ s • InnerProductGeometry.curveBinormal γ s) s := by
  have hγ3 : ContDiffAt ℝ 3 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
  simpa [hunit s (interior_subset hs), neg_smul] using
    InnerProductGeometry.hasDerivAt_principalNormal hγ3 (deriv_ne_zero_of_unitSpeed hunit hs)
      (curveNormalAccel_ne_zero_of_ne hκ)

/-- Unit-speed `HasDerivAt` for `curveBinormal γ` at `s ∈ interior I` with `κ(s) ≠ 0`. -/
private lemma hasDerivAt_curveBinormal_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    HasDerivAt (InnerProductGeometry.curveBinormal γ)
      (-InnerProductGeometry.frenetTorsion γ s • InnerProductGeometry.principalNormal γ s) s := by
  have hγ3 : ContDiffAt ℝ 3 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
  simpa [hunit s (interior_subset hs), neg_smul] using
    InnerProductGeometry.hasDerivAt_curveBinormal hγ3 (deriv_ne_zero_of_unitSpeed hunit hs)
      (curveNormalAccel_ne_zero_of_ne hκ)

/-- Unit-speed first Frenet equation: $T'(s) = \kappa(s) N(s)$ at every $s \in \mathrm{int}(I)$. -/
theorem deriv_curveTangent_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) :
    deriv (InnerProductGeometry.curveTangent γ) s =
      InnerProductGeometry.frenetCurvature γ s • InnerProductGeometry.principalNormal γ s :=
  (hasDerivAt_curveTangent_unitSpeed hγ hunit hs).deriv

/-- Unit-speed second derivative of the tangent vector:
$T''(s) = -\kappa(s)^2 T(s) + \kappa'(s) N(s) + \kappa(s)\tau(s) B(s)$. -/
theorem iteratedDeriv_two_curveTangent_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) s =
      (-InnerProductGeometry.frenetCurvature γ s ^ 2) • InnerProductGeometry.curveTangent γ s +
        deriv (InnerProductGeometry.frenetCurvature γ) s •
          InnerProductGeometry.principalNormal γ s +
        (InnerProductGeometry.frenetCurvature γ s * InnerProductGeometry.frenetTorsion γ s) •
          InnerProductGeometry.curveBinormal γ s := by
  have hev : deriv (InnerProductGeometry.curveTangent γ) =ᶠ[nhds s]
      fun t ↦ InnerProductGeometry.frenetCurvature γ t •
        InnerProductGeometry.principalNormal γ t := by
    filter_upwards [isOpen_interior.mem_nhds hs] with t ht
    exact deriv_curveTangent_unitSpeed hγ hunit ht
  have hκ_d : HasDerivAt (InnerProductGeometry.frenetCurvature γ)
      (deriv (InnerProductGeometry.frenetCurvature γ) s) s :=
    ((contDiffAt_frenetCurvature hγ hunit hs hκ).differentiableAt (by norm_num)).hasDerivAt
  have hN_d := hasDerivAt_principalNormal_unitSpeed hγ hunit hs hκ
  have hprod := (hasDerivAt_smul_fun hκ_d hN_d).congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ, iteratedDeriv_one, hprod.deriv]
  simp only [smul_add, smul_smul]
  module

/-- Unit-speed third derivative of the tangent vector:
$T'''(s) = -3\kappa\kappa' T + (\kappa'' - \kappa^3 - \kappa\tau^2) N +
(2\kappa'\tau + \kappa\tau') B$. -/
theorem iteratedDeriv_three_curveTangent_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    iteratedDeriv 3 (InnerProductGeometry.curveTangent γ) s =
      (-3 * InnerProductGeometry.frenetCurvature γ s *
          deriv (InnerProductGeometry.frenetCurvature γ) s) •
          InnerProductGeometry.curveTangent γ s +
        (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) s -
          InnerProductGeometry.frenetCurvature γ s ^ 3 -
          InnerProductGeometry.frenetCurvature γ s *
            InnerProductGeometry.frenetTorsion γ s ^ 2) •
          InnerProductGeometry.principalNormal γ s +
        (2 * deriv (InnerProductGeometry.frenetCurvature γ) s *
            InnerProductGeometry.frenetTorsion γ s +
          InnerProductGeometry.frenetCurvature γ s *
            deriv (InnerProductGeometry.frenetTorsion γ) s) •
          InnerProductGeometry.curveBinormal γ s := by
  have hκ_cont : ContinuousAt (InnerProductGeometry.frenetCurvature γ) s :=
    (contDiffAt_frenetCurvature hγ hunit hs hκ).continuousAt
  have hev : iteratedDeriv 2 (InnerProductGeometry.curveTangent γ) =ᶠ[nhds s]
      fun t ↦ (-InnerProductGeometry.frenetCurvature γ t ^ 2) •
          InnerProductGeometry.curveTangent γ t +
        deriv (InnerProductGeometry.frenetCurvature γ) t •
          InnerProductGeometry.principalNormal γ t +
        (InnerProductGeometry.frenetCurvature γ t * InnerProductGeometry.frenetTorsion γ t) •
          InnerProductGeometry.curveBinormal γ t := by
    filter_upwards [isOpen_interior.mem_nhds hs, hκ_cont.eventually_ne hκ] with t ht hκt
    exact iteratedDeriv_two_curveTangent_unitSpeed hγ hunit ht hκt
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hs hκ
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hs hκ
  have hκ_d := (hκ4.differentiableAt (by norm_num)).hasDerivAt
  have h2κ : deriv (deriv (InnerProductGeometry.frenetCurvature γ)) s =
      iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hκ'_d : HasDerivAt (deriv (InnerProductGeometry.frenetCurvature γ))
      (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) s) s := by
    rw [← h2κ]
    exact ((hκ4.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hτ_d := (hτ3.differentiableAt (by norm_num)).hasDerivAt
  have hT_d := hasDerivAt_curveTangent_unitSpeed hγ hunit hs
  have hN_d := hasDerivAt_principalNormal_unitSpeed hγ hunit hs hκ
  have hB_d := hasDerivAt_curveBinormal_unitSpeed hγ hunit hs hκ
  have hc1 : HasDerivAt (fun t ↦ -InnerProductGeometry.frenetCurvature γ t ^ 2)
      (-(2 * InnerProductGeometry.frenetCurvature γ s *
        deriv (InnerProductGeometry.frenetCurvature γ) s)) s := by
    simpa [pow_two] using ((hκ_d.fun_pow 2).fun_neg)
  have hc3 : HasDerivAt (fun t ↦ InnerProductGeometry.frenetCurvature γ t *
      InnerProductGeometry.frenetTorsion γ t)
      (deriv (InnerProductGeometry.frenetCurvature γ) s * InnerProductGeometry.frenetTorsion γ s +
        InnerProductGeometry.frenetCurvature γ s *
          deriv (InnerProductGeometry.frenetTorsion γ) s) s := hκ_d.fun_mul hτ_d
  have hsum := (((hasDerivAt_smul_fun hc1 hT_d).fun_add (hasDerivAt_smul_fun hκ'_d hN_d)).fun_add
    (hasDerivAt_smul_fun hc3 hB_d)).congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ (n := 2), hsum.deriv]
  simp only [smul_add, smul_smul, neg_smul]
  module

/-- Unit-speed second and third derivatives of the binormal vector `curveBinormal γ`. -/
theorem iteratedDeriv_two_three_curveBinormal_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    iteratedDeriv 2 (InnerProductGeometry.curveBinormal γ) s =
        (InnerProductGeometry.frenetCurvature γ s * InnerProductGeometry.frenetTorsion γ s) •
            InnerProductGeometry.curveTangent γ s -
          deriv (InnerProductGeometry.frenetTorsion γ) s •
            InnerProductGeometry.principalNormal γ s -
          (InnerProductGeometry.frenetTorsion γ s ^ 2) •
            InnerProductGeometry.curveBinormal γ s ∧
      iteratedDeriv 3 (InnerProductGeometry.curveBinormal γ) s =
        (deriv (InnerProductGeometry.frenetCurvature γ) s *
            InnerProductGeometry.frenetTorsion γ s +
          2 * InnerProductGeometry.frenetCurvature γ s *
            deriv (InnerProductGeometry.frenetTorsion γ) s) •
            InnerProductGeometry.curveTangent γ s +
          (InnerProductGeometry.frenetCurvature γ s ^ 2 *
              InnerProductGeometry.frenetTorsion γ s -
            iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) s +
            InnerProductGeometry.frenetTorsion γ s ^ 3) •
            InnerProductGeometry.principalNormal γ s -
          (3 * InnerProductGeometry.frenetTorsion γ s *
            deriv (InnerProductGeometry.frenetTorsion γ) s) •
            InnerProductGeometry.curveBinormal γ s := by
  have hκ_cont : ContinuousAt (InnerProductGeometry.frenetCurvature γ) s :=
    (contDiffAt_frenetCurvature hγ hunit hs hκ).continuousAt
  have hB''_ev : iteratedDeriv 2 (InnerProductGeometry.curveBinormal γ) =ᶠ[nhds s]
      fun t ↦ (InnerProductGeometry.frenetCurvature γ t * InnerProductGeometry.frenetTorsion γ t) •
          InnerProductGeometry.curveTangent γ t -
        deriv (InnerProductGeometry.frenetTorsion γ) t •
          InnerProductGeometry.principalNormal γ t -
        (InnerProductGeometry.frenetTorsion γ t ^ 2) •
          InnerProductGeometry.curveBinormal γ t := by
    filter_upwards [isOpen_interior.mem_nhds hs, hκ_cont.eventually_ne hκ] with t ht hκt
    have hτ_d := ((contDiffAt_frenetTorsion hγ hunit ht hκt).differentiableAt
      (by norm_num)).hasDerivAt
    have hN_d := hasDerivAt_principalNormal_unitSpeed hγ hunit ht hκt
    have hB'_t : deriv (InnerProductGeometry.curveBinormal γ) =ᶠ[nhds t]
        fun r ↦ -InnerProductGeometry.frenetTorsion γ r •
          InnerProductGeometry.principalNormal γ r := by
      filter_upwards [isOpen_interior.mem_nhds ht,
        ((contDiffAt_frenetCurvature hγ hunit ht hκt).continuousAt).eventually_ne hκt] with r hr hκr
      exact (hasDerivAt_curveBinormal_unitSpeed hγ hunit hr hκr).deriv
    have hsm := (hasDerivAt_smul_fun hτ_d.fun_neg hN_d).congr_of_eventuallyEq hB'_t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hsm.deriv]
    simp only [smul_add, smul_smul, neg_smul]
    module
  refine ⟨hB''_ev.eq_of_nhds, ?_⟩
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hs hκ
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hs hκ
  have hκ_d := (hκ4.differentiableAt (by norm_num)).hasDerivAt
  have hτ_d := (hτ3.differentiableAt (by norm_num)).hasDerivAt
  have h2τ : deriv (deriv (InnerProductGeometry.frenetTorsion γ)) s =
      iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hτ'_d : HasDerivAt (deriv (InnerProductGeometry.frenetTorsion γ))
      (iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) s) s := by
    rw [← h2τ]
    exact ((hτ3.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hT_d := hasDerivAt_curveTangent_unitSpeed hγ hunit hs
  have hN_d := hasDerivAt_principalNormal_unitSpeed hγ hunit hs hκ
  have hB_d := hasDerivAt_curveBinormal_unitSpeed hγ hunit hs hκ
  have hc1 : HasDerivAt (fun t ↦ InnerProductGeometry.frenetCurvature γ t *
      InnerProductGeometry.frenetTorsion γ t)
      (deriv (InnerProductGeometry.frenetCurvature γ) s * InnerProductGeometry.frenetTorsion γ s +
        InnerProductGeometry.frenetCurvature γ s *
          deriv (InnerProductGeometry.frenetTorsion γ) s) s := hκ_d.fun_mul hτ_d
  have hc3 : HasDerivAt (fun t ↦ InnerProductGeometry.frenetTorsion γ t ^ 2)
      (2 * InnerProductGeometry.frenetTorsion γ s *
        deriv (InnerProductGeometry.frenetTorsion γ) s) s := by
    simpa [pow_two] using hτ_d.fun_pow 2
  have hdiff := (((hasDerivAt_smul_fun hc1 hT_d).fun_sub (hasDerivAt_smul_fun hτ'_d hN_d)).fun_sub
    (hasDerivAt_smul_fun hc3 hB_d)).congr_of_eventuallyEq hB''_ev
  rw [iteratedDeriv_succ (n := 2), hdiff.deriv]
  simp only [smul_add, smul_smul, neg_smul]
  module

end FrenetRegularityAndHigherDerivatives

section CoefficientRegularity

/-- Regularity and Lipschitz property of `chordHalfTanCoeff3` on compact `J = Icc a b`. -/
theorem chordHalfTanCoeff3_lipschitzOnWith {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ContDiffOn ℝ 2 (chordHalfTanCoeff3 γ) (Icc a b) ∧
      ∃ L : NNReal, LipschitzOnWith L (chordHalfTanCoeff3 γ) (Icc a b) := by
  have hcd : ContDiffOn ℝ 2 (chordHalfTanCoeff3 γ) (Icc a b) := by
    intro s hs
    have hκ4 := contDiffAt_frenetCurvature hγ hunit (hJ hs) ((hκ₀.trans_le (hκ s hs)).ne')
    have hτ3 := contDiffAt_frenetTorsion hγ hunit (hJ hs) ((hκ₀.trans_le (hκ s hs)).ne')
    have hκ'' : ContDiffAt ℝ 2 (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ)) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hκ4.derivWithin (m := 3) (by norm_num)).derivWithin (m := 2) (by norm_num)
    have hcomb : ContDiffAt ℝ 2 (fun t ↦
        (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) t +
          InnerProductGeometry.frenetCurvature γ t ^ 3 -
          InnerProductGeometry.frenetCurvature γ t *
            InnerProductGeometry.frenetTorsion γ t ^ 2) / 24) s :=
      (((hκ''.add ((hκ4.of_le (by norm_num)).pow 3)).sub
        ((hκ4.of_le (by norm_num)).mul ((hτ3.of_le (by norm_num)).pow 2))).div_const 24)
    exact hcomb.contDiffWithinAt
  exact ⟨hcd, hcd.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc⟩

/-- Pointwise `C^2` regularity of `chordBinormalCoeff2` at any `s ∈ interior I` with `κ(s) ≠ 0`. -/
lemma contDiffAt_chordBinormalCoeff2 {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκne : InnerProductGeometry.frenetCurvature γ s ≠ 0) :
    ContDiffAt ℝ 2 (chordBinormalCoeff2 γ) s := by
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hs hκne
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hs hκne
  have hT5 := contDiffAt_curveTangent_of_mem_interior hγ hunit hs
  have hN4 := contDiffAt_principalNormal hγ hunit hs hκne
  have hκ' : ContDiffAt ℝ 2 (deriv (InnerProductGeometry.frenetCurvature γ)) s :=
    hκ4.derivWithin (m := 2) (by norm_num)
  have hτ' : ContDiffAt ℝ 2 (deriv (InnerProductGeometry.frenetTorsion γ)) s :=
    hτ3.derivWithin (m := 2) (by norm_num)
  have h1 : ContDiffAt ℝ 2 (fun t ↦
      -((InnerProductGeometry.frenetCurvature γ t *
        InnerProductGeometry.frenetTorsion γ t) / 6)) s :=
    (((hκ4.of_le (by norm_num)).mul (hτ3.of_le (by norm_num))).div_const 6).neg
  have h2 : ContDiffAt ℝ 2 (fun t ↦
      (2 * deriv (InnerProductGeometry.frenetCurvature γ) t *
          InnerProductGeometry.frenetTorsion γ t +
        InnerProductGeometry.frenetCurvature γ t *
          deriv (InnerProductGeometry.frenetTorsion γ) t) /
        (12 * InnerProductGeometry.frenetCurvature γ t)) s := by
    refine (((((contDiffAt_const.mul hκ').mul (hτ3.of_le (by norm_num))).add
      ((hκ4.of_le (by norm_num)).mul hτ')).div
      (contDiffAt_const.mul (hκ4.of_le (by norm_num))) ?_))
    exact mul_ne_zero (by norm_num) hκne
  exact (h1.smul (hT5.of_le (by norm_num))).sub (h2.smul (hN4.of_le (by norm_num)))

/-- Regularity (`ContDiffOn ℝ 2`) and Lipschitz bounds for `chordBinormalCoeff2` and its
derivative on `J = Icc a b`. -/
theorem chordBinormalCoeff2_regularity {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ContDiffOn ℝ 2 (chordBinormalCoeff2 γ) (Icc a b) ∧
      (∃ L₁ : NNReal, LipschitzOnWith L₁ (chordBinormalCoeff2 γ) (Icc a b)) ∧
      (∃ L₂ : NNReal, LipschitzOnWith L₂ (deriv (chordBinormalCoeff2 γ)) (Icc a b)) := by
  have hcd : ContDiffOn ℝ 2 (chordBinormalCoeff2 γ) (Icc a b) :=
    fun s hs ↦ (contDiffAt_chordBinormalCoeff2 hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).contDiffWithinAt
  have hcd' : ContDiffOn ℝ 1 (deriv (chordBinormalCoeff2 γ)) (Icc a b) :=
    fun s hs ↦ ((contDiffAt_chordBinormalCoeff2 hγ hunit (hJ hs)
      ((hκ₀.trans_le (hκ s hs)).ne')).derivWithin (m := 1) (by norm_num)).contDiffWithinAt
  exact ⟨hcd, hcd.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc,
    hcd'.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc⟩

/-- Regularity (`ContDiffOn ℝ 1`) and Lipschitz property of `chordSinPhiCoeff3` and
`chordPhiCoeff3` on `J = Icc a b`. -/
theorem chordPhiCoeff3_regularity {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ContDiffOn ℝ 1 (chordSinPhiCoeff3 γ) (Icc a b) ∧
      ContDiffOn ℝ 1 (chordPhiCoeff3 γ) (Icc a b) ∧
      (∃ L₁ : NNReal, LipschitzOnWith L₁ (chordSinPhiCoeff3 γ) (Icc a b)) ∧
      (∃ L₂ : NNReal, LipschitzOnWith L₂ (chordPhiCoeff3 γ) (Icc a b)) := by
  have hcd_sin : ContDiffOn ℝ 1 (chordSinPhiCoeff3 γ) (Icc a b) := by
    intro s hs
    have hκne : InnerProductGeometry.frenetCurvature γ s ≠ 0 := (hκ₀.trans_le (hκ s hs)).ne'
    have hκ4 := contDiffAt_frenetCurvature hγ hunit (hJ hs) hκne
    have hτ3 := contDiffAt_frenetTorsion hγ hunit (hJ hs) hκne
    have hκ' : ContDiffAt ℝ 1 (deriv (InnerProductGeometry.frenetCurvature γ)) s :=
      hκ4.derivWithin (m := 1) (by norm_num)
    have hκ'' : ContDiffAt ℝ 1 (iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ)) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hκ4.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hτ' : ContDiffAt ℝ 1 (deriv (InnerProductGeometry.frenetTorsion γ)) s :=
      hτ3.derivWithin (m := 1) (by norm_num)
    have hτ'' : ContDiffAt ℝ 1 (iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ)) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hτ3.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hκ1 := hκ4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
    have hτ1 := hτ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have ht1 : ContDiffAt ℝ 1 (fun t ↦
        InnerProductGeometry.frenetCurvature γ t ^ 2 *
          InnerProductGeometry.frenetTorsion γ t / 8) s :=
      (((hκ1.pow 2).mul hτ1).div_const 8)
    have ht2 : ContDiffAt ℝ 1 (fun t ↦
        InnerProductGeometry.frenetTorsion γ t ^ 3 / 6) s :=
      ((hτ1.pow 3).div_const 6)
    have ht3 : ContDiffAt ℝ 1 (fun t ↦
        iteratedDeriv 2 (InnerProductGeometry.frenetTorsion γ) t / 8) s :=
      hτ''.div_const 8
    have ht4 : ContDiffAt ℝ 1 (fun t ↦
        deriv (InnerProductGeometry.frenetCurvature γ) t *
          deriv (InnerProductGeometry.frenetTorsion γ) t /
          (6 * InnerProductGeometry.frenetCurvature γ t)) s :=
      ((hκ'.mul hτ').div (contDiffAt_const.mul hκ1) (mul_ne_zero (by norm_num) hκne))
    have ht5 : ContDiffAt ℝ 1 (fun t ↦
        iteratedDeriv 2 (InnerProductGeometry.frenetCurvature γ) t *
          InnerProductGeometry.frenetTorsion γ t /
          (6 * InnerProductGeometry.frenetCurvature γ t)) s :=
      ((hκ''.mul hτ1).div (contDiffAt_const.mul hκ1) (mul_ne_zero (by norm_num) hκne))
    have ht6 : ContDiffAt ℝ 1 (fun t ↦
        deriv (InnerProductGeometry.frenetCurvature γ) t ^ 2 *
          InnerProductGeometry.frenetTorsion γ t /
          (6 * InnerProductGeometry.frenetCurvature γ t ^ 2)) s :=
      (((hκ'.pow 2).mul hτ1).div (contDiffAt_const.mul (hκ1.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκne)))
    exact (((((ht1.sub ht2).add ht3).add ht4).add ht5).sub ht6).contDiffWithinAt
  have hcd_phi : ContDiffOn ℝ 1 (chordPhiCoeff3 γ) (Icc a b) := by
    intro s hs
    have hκne : InnerProductGeometry.frenetCurvature γ s ≠ 0 := (hκ₀.trans_le (hκ s hs)).ne'
    have hτ3 := contDiffAt_frenetTorsion hγ hunit (hJ hs) hκne
    have hτ1 := hτ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    exact ((hcd_sin s hs).add (((hτ1.pow 3).div_const 6).contDiffWithinAt))
  exact ⟨hcd_sin, hcd_phi,
    hcd_sin.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc,
    hcd_phi.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc⟩

end CoefficientRegularity

end Papers.arxiv_2609_00673
