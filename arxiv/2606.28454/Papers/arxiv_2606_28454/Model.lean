module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# System Model, Fresnel Reduction, and Field Integral for Near-Field LoS MIMO

Formalization under standard Lean axioms of Section 2 (`sec:model`), the confocal curvature
representation (`eq:quadform`, `eq:Omega`), the con-focusing depths (`eq:law`), and the
offset-extended continuous field integral (`eq:gABoff`) of Marouan Mizmizi and Sanzhar Yergaliev,
*From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO*
(`arXiv:2606.28454v1`).

## Main declarations

- **3D boresight geometry (`LinearApertureLink`)**: positive aperture lengths $L_{\mathrm{t}},
  L_{\mathrm{r}}$, link distance $D$, wavelength $\lambda$, element coordinates
  `txElementPos` and `rxElementPos` in `EuclideanSpace ℝ (Fin 3)`, Euclidean path length
  `pathLength` (`pathLength_eq_sqrt`), and centered uniform linear array nodes `uniformGridNode`.
- **Dimensionless parameters**: `wavenumber`, `fraunhoferDist`, `apertureRatio`,
  `fresnelNumber`, `txFresnelNumber`, `rxFresnelNumber`, `nuPlus`, `nuMinus`, and `symRatio`,
  with positivity and exact algebraic identities (`fresnelNumber_eq_ratio_mul_fraunhofer`,
  `fresnelNumber_sq_eq_tx_mul_rx`, `nuPlus_sub_nuMinus_eq_fresnelNumber`,
  `nuPlus_add_nuMinus_eq_fresnelNumber_mul_symRatio`, `sqrt_nuPlus_sub_sqrt_nuMinus`).
- **Discrete channel, focused weights, and array gain**: `losChannelMatrix`,
  `losChannelMatrixAmplitude`, `focusedTxWeight`, `focusedRxWeight`, `steeringTxWeight`,
  `steeringRxWeight`, and `arrayGain`, together with `arrayGain_nonneg`, `arrayGain_le_one`,
  and the coherence characterization `arrayGain_eq_one_iff_coherent`.
- **Paraxial Fresnel expansion**: elementary quadratic square-root remainder bound
  `abs_sqrt_sq_add_sq_sub_quad_le`, path-length remainder `abs_pathLength_sub_fresnel_le`,
  exact phase identities `fresnelApproxPhase_eq_psi` and `fresnelApproxPhase_eq_residualPhase`,
  and the total quartic phase remainder `abs_exactPhase_sub_residualPhase_le`.
- **Curvature matrix, field integral, and continuous gain**: `curvatureA`, `curvatureB`,
  `residualPhase`, `residualPhaseWithOffset`, `omegaMatrix`, `omegaDet`, `fieldIntegral`,
  `continuousGain`, matrix properties (`isSymm_omegaMatrix`, `det_omegaMatrix_eq`,
  `quadForm_omegaMatrix_eq`), gain bounds (`continuousGain_nonneg`, `continuousGain_le_one`),
  symmetries (`continuousGain_swap`, `continuousGain_neg`), the confocal locus equivalence
  `omegaDet_curvature_eq_zero_iff`, and named operating-point identities for focusing, steering,
  internal con-focusing (`confocalTxDist`, `confocalRxDist`), external con-focusing
  (`extConfocalTxDist`, `extConfocalRxDist`), and midpoint focusing.
- **30 GHz benchmark**: `benchmarkLink30GHz` at $\lambda = 10\text{ mm}$, $L_{\mathrm{t}} = 0.64$,
  $L_{\mathrm{r}} = 0.32$, $D = 20$.

## Source correspondence

All references correspond to `arXiv:2606.28454v1` (`main.tex`
and `supplementary.tex`):

- `eq:NF-def`: `fresnelNumber`, `apertureRatio`, `fraunhoferDist`,
  `fresnelNumber_eq_ratio_mul_fraunhofer`
- `eq:dist`: `txElementPos`, `rxElementPos`, `pathLength`, `pathLength_eq_sqrt`
- `eq:channel`: `losChannelMatrix`, `losChannelMatrixAmplitude`
- `eq:g`: `arrayGain`, `arrayGain_nonneg`, `arrayGain_le_one`, `arrayGain_eq_one_iff_coherent`
- `eq:weights`: `focusedTxWeight`, `focusedRxWeight`, `steeringTxWeight`, `steeringRxWeight`
- `eq:NF`: `txFresnelNumber`, `rxFresnelNumber`, `nuPlus`, `nuMinus`,
  `nuPlus_sub_nuMinus_eq_fresnelNumber`, `fresnelNumber_sq_eq_tx_mul_rx`
- `eq:fresnel`: `abs_pathLength_sub_fresnel_le`
- `eq:expanded`, `eq:psi`: `fresnelApproxPhase_eq_psi`, `abs_exactPhase_sub_residualPhase_le`
- `eq:Phi`, `eq:AB`: `curvatureA`, `curvatureB`, `residualPhase`,
  `fresnelApproxPhase_eq_residualPhase`
- `eq:gAB`: `fieldIntegral`, `continuousGain` (at offsets `(0, 0)`)
- `eq:quadform`, `eq:Omega`: `omegaMatrix`, `omegaDet`, `isSymm_omegaMatrix`,
  `det_omegaMatrix_eq`, `quadForm_omegaMatrix_eq`
- `eq:law`: `confocalTxDist`, `confocalRxDist`, `curvatureA_confocal`, `curvatureB_confocal`,
  `confocal_equal_subtense`
- `eq:gABoff`: `residualPhaseWithOffset`, `fieldIntegral`, `continuousGain`,
  `continuousGain_swap`, `continuousGain_neg`

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2606_28454

/-! ### 3D Boresight ULA Geometry & Physical Link -/

/-- Physical parameters of a boresight line-of-sight link between two parallel uniform linear
arrays of transmit length $L_{\mathrm{t}}$, receive length $L_{\mathrm{r}}$, axial separation
$D$, and carrier wavelength $\lambda$. -/
@[ext]
structure LinearApertureLink where
  /-- Transmit aperture length $L_{\mathrm{t}} > 0$. -/
  txApertureLen : ℝ
  /-- Receive aperture length $L_{\mathrm{r}} > 0$. -/
  rxApertureLen : ℝ
  /-- Axial link separation $D > 0$. -/
  distance : ℝ
  /-- Carrier wavelength $\lambda > 0$. -/
  wavelength : ℝ
  txApertureLen_pos : 0 < txApertureLen
  rxApertureLen_pos : 0 < rxApertureLen
  distance_pos : 0 < distance
  wavelength_pos : 0 < wavelength

namespace LinearApertureLink

theorem txApertureLen_ne_zero (L : LinearApertureLink) : L.txApertureLen ≠ 0 :=
  L.txApertureLen_pos.ne'
theorem rxApertureLen_ne_zero (L : LinearApertureLink) : L.rxApertureLen ≠ 0 :=
  L.rxApertureLen_pos.ne'
theorem distance_ne_zero (L : LinearApertureLink) : L.distance ≠ 0 := L.distance_pos.ne'
theorem wavelength_ne_zero (L : LinearApertureLink) : L.wavelength ≠ 0 := L.wavelength_pos.ne'
theorem txApertureLen_nonneg (L : LinearApertureLink) : 0 ≤ L.txApertureLen :=
  L.txApertureLen_pos.le
theorem rxApertureLen_nonneg (L : LinearApertureLink) : 0 ≤ L.rxApertureLen :=
  L.rxApertureLen_pos.le
theorem distance_nonneg (L : LinearApertureLink) : 0 ≤ L.distance := L.distance_pos.le
theorem wavelength_nonneg (L : LinearApertureLink) : 0 ≤ L.wavelength := L.wavelength_pos.le

end LinearApertureLink

/-- 3D Euclidean position `(x, 0, 0)` of a transmit element at local coordinate `x` along the
transmit ULA at `z = 0`. -/
def txElementPos (_L : LinearApertureLink) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => x | 1 => 0 | 2 => 0

theorem txElementPos_def (L : LinearApertureLink) (x : ℝ) :
    txElementPos L x = WithLp.toLp 2 fun i ↦ match i with | 0 => x | 1 => 0 | 2 => 0 := rfl

@[simp]
theorem txElementPos_apply (L : LinearApertureLink) (x : ℝ) (i : Fin 3) :
    txElementPos L x i = match i with | 0 => x | 1 => 0 | 2 => 0 := rfl

/-- 3D Euclidean position `(y, 0, D)` of a receive element at local coordinate `y` along the
parallel receive ULA at `z = D`. -/
def rxElementPos (L : LinearApertureLink) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => y | 1 => 0 | 2 => L.distance

theorem rxElementPos_def (L : LinearApertureLink) (y : ℝ) :
    rxElementPos L y =
      WithLp.toLp 2 fun i ↦ match i with | 0 => y | 1 => 0 | 2 => L.distance := rfl

@[simp]
theorem rxElementPos_apply (L : LinearApertureLink) (y : ℝ) (i : Fin 3) :
    rxElementPos L y i = match i with | 0 => y | 1 => 0 | 2 => L.distance := rfl

/-- Exact 3D Euclidean path length `d_{nm}` between transmit coordinate `x` and receive
coordinate `y`. -/
noncomputable def pathLength (L : LinearApertureLink) (x y : ℝ) : ℝ :=
  dist (txElementPos L x) (rxElementPos L y)

theorem pathLength_def (L : LinearApertureLink) (x y : ℝ) :
    pathLength L x y = dist (txElementPos L x) (rxElementPos L y) := rfl

/-- Exact Pythagorean distance formula `d = \sqrt{D^2 + (x - y)^2}` for parallel boresight
ULAs. -/
theorem pathLength_eq_sqrt (L : LinearApertureLink) (x y : ℝ) :
    pathLength L x y = Real.sqrt (L.distance ^ 2 + (x - y) ^ 2) := by
  rw [pathLength_def, PiLp.dist_eq_of_L2, Fin.sum_univ_three]
  simp only [txElementPos_apply, rxElementPos_apply, Real.dist_eq, sub_zero, abs_zero,
    sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero]
  ring_nf

theorem pathLength_pos (L : LinearApertureLink) (x y : ℝ) : 0 < pathLength L x y := by
  rw [pathLength_eq_sqrt]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos L.distance_pos) (sq_nonneg _))

theorem pathLength_nonneg (L : LinearApertureLink) (x y : ℝ) : 0 ≤ pathLength L x y :=
  (pathLength_pos L x y).le

theorem pathLength_ne_zero (L : LinearApertureLink) (x y : ℝ) : pathLength L x y ≠ 0 :=
  (pathLength_pos L x y).ne'

theorem distance_le_pathLength (L : LinearApertureLink) (x y : ℝ) :
    L.distance ≤ pathLength L x y := by
  rw [pathLength_eq_sqrt]; nth_rw 1 [← Real.sqrt_sq L.distance_nonneg]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem pathLength_symm (L : LinearApertureLink) (x y : ℝ) :
    pathLength L x y = pathLength L y x := by
  rw [pathLength_eq_sqrt, pathLength_eq_sqrt]; ring_nf

/-- Centered uniform linear array element coordinate `x_n = (-1/2 + n / (N - 1)) * len` for
`2 ≤ N`, and centered at `0` for `N ≤ 1`. -/
noncomputable def uniformGridNode (len : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  if N ≤ 1 then 0 else (-1 / 2 + (n : ℝ) / ((N : ℝ) - 1)) * len

theorem uniformGridNode_def (len : ℝ) (N : ℕ) (n : Fin N) :
    uniformGridNode len N n =
      if N ≤ 1 then 0 else (-1 / 2 + (n : ℝ) / ((N : ℝ) - 1)) * len := rfl

theorem uniformGridNode_eq_of_two_le {len : ℝ} {N : ℕ} (hN : 2 ≤ N) (n : Fin N) :
    uniformGridNode len N n = (-1 / 2 + (n : ℝ) / ((N : ℝ) - 1)) * len := by
  rw [uniformGridNode_def, ite_eq_right_iff]; intro h; omega

theorem uniformGridNode_mem_Icc {len : ℝ} (hlen : 0 ≤ len) (N : ℕ) (n : Fin N) :
    uniformGridNode len N n ∈ Icc (-len / 2) (len / 2) := by
  rw [uniformGridNode_def]
  split_ifs with hN
  · constructor <;> linarith
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have hden : 0 < (N : ℝ) - 1 := by linarith
    have hn1 : (n : ℝ) ≤ (N : ℝ) - 1 := by
      have : ((n : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt n.isLt)
      rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
    have hfrac0 : (0 : ℝ) ≤ (n : ℝ) / ((N : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hfrac1 : (n : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hden).mpr hn1
    constructor <;> nlinarith

theorem uniformGridNode_div_mem_Icc {len : ℝ} (hlen : 0 < len) (N : ℕ) (n : Fin N) :
    uniformGridNode len N n / len ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hmem := uniformGridNode_mem_Icc hlen.le N n
  exact ⟨(le_div_iff₀ hlen).mpr (by linarith [hmem.1]),
    (div_le_iff₀ hlen).mpr (by linarith [hmem.2])⟩

theorem uniformGridNode_zero_of_two_le (len : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformGridNode len N ⟨0, by omega⟩ = -len / 2 := by
  rw [uniformGridNode_eq_of_two_le hN]; simp only [Nat.cast_zero, zero_div, add_zero]; ring

theorem uniformGridNode_last_of_two_le (len : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformGridNode len N ⟨N - 1, by omega⟩ = len / 2 := by
  rw [uniformGridNode_eq_of_two_le hN]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_self hN1]; ring

theorem uniformGridNode_succ_sub (len : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (hk : k + 1 < N) :
    uniformGridNode len N ⟨k + 1, hk⟩ - uniformGridNode len N ⟨k, Nat.lt_of_succ_lt hk⟩ =
      len / ((N : ℝ) - 1) := by
  rw [uniformGridNode_eq_of_two_le hN, uniformGridNode_eq_of_two_le hN]
  simp only [Nat.cast_add, Nat.cast_one]; ring

/-! ### Dimensionless Parameters -/

/-- Wavenumber $k = 2\pi / \lambda$. -/
noncomputable def wavenumber (L : LinearApertureLink) : ℝ := 2 * Real.pi / L.wavelength

theorem wavenumber_def (L : LinearApertureLink) : wavenumber L = 2 * Real.pi / L.wavelength := rfl
theorem wavenumber_pos (L : LinearApertureLink) : 0 < wavenumber L :=
  div_pos (mul_pos two_pos Real.pi_pos) L.wavelength_pos
theorem wavenumber_nonneg (L : LinearApertureLink) : 0 ≤ wavenumber L := (wavenumber_pos L).le
theorem wavenumber_ne_zero (L : LinearApertureLink) : wavenumber L ≠ 0 := (wavenumber_pos L).ne'

/-- Fraunhofer distance $d_{\mathrm{F}} = 2 L_{\mathrm{t}}^2 / \lambda$ of the TX aperture. -/
noncomputable def fraunhoferDist (L : LinearApertureLink) : ℝ :=
  2 * L.txApertureLen ^ 2 / L.wavelength

theorem fraunhoferDist_def (L : LinearApertureLink) :
    fraunhoferDist L = 2 * L.txApertureLen ^ 2 / L.wavelength := rfl
theorem fraunhoferDist_pos (L : LinearApertureLink) : 0 < fraunhoferDist L :=
  div_pos (mul_pos two_pos (sq_pos_of_pos L.txApertureLen_pos)) L.wavelength_pos

/-- Aperture ratio $\rho = L_{\mathrm{r}} / L_{\mathrm{t}}$. -/
noncomputable def apertureRatio (L : LinearApertureLink) : ℝ := L.rxApertureLen / L.txApertureLen

theorem apertureRatio_def (L : LinearApertureLink) :
    apertureRatio L = L.rxApertureLen / L.txApertureLen := rfl
theorem apertureRatio_pos (L : LinearApertureLink) : 0 < apertureRatio L :=
  div_pos L.rxApertureLen_pos L.txApertureLen_pos
theorem apertureRatio_ne_zero (L : LinearApertureLink) : apertureRatio L ≠ 0 :=
  (apertureRatio_pos L).ne'
theorem apertureRatio_le_one_iff (L : LinearApertureLink) :
    apertureRatio L ≤ 1 ↔ L.rxApertureLen ≤ L.txApertureLen := div_le_one L.txApertureLen_pos

/-- Link Fresnel number $N_{\mathrm{F}} = L_{\mathrm{t}} L_{\mathrm{r}} / (\lambda D)$. -/
noncomputable def fresnelNumber (L : LinearApertureLink) : ℝ :=
  L.txApertureLen * L.rxApertureLen / (L.wavelength * L.distance)

theorem fresnelNumber_def (L : LinearApertureLink) :
    fresnelNumber L = L.txApertureLen * L.rxApertureLen / (L.wavelength * L.distance) := rfl
theorem fresnelNumber_pos (L : LinearApertureLink) : 0 < fresnelNumber L :=
  div_pos (mul_pos L.txApertureLen_pos L.rxApertureLen_pos)
    (mul_pos L.wavelength_pos L.distance_pos)
theorem fresnelNumber_nonneg (L : LinearApertureLink) : 0 ≤ fresnelNumber L :=
  (fresnelNumber_pos L).le
theorem fresnelNumber_ne_zero (L : LinearApertureLink) : fresnelNumber L ≠ 0 :=
  (fresnelNumber_pos L).ne'

/-- Transmit per-aperture Fresnel number $N_{\mathrm{t}} = L_{\mathrm{t}}^2 / (\lambda D)$. -/
noncomputable def txFresnelNumber (L : LinearApertureLink) : ℝ :=
  L.txApertureLen ^ 2 / (L.wavelength * L.distance)

theorem txFresnelNumber_def (L : LinearApertureLink) :
    txFresnelNumber L = L.txApertureLen ^ 2 / (L.wavelength * L.distance) := rfl
theorem txFresnelNumber_pos (L : LinearApertureLink) : 0 < txFresnelNumber L :=
  div_pos (sq_pos_of_pos L.txApertureLen_pos) (mul_pos L.wavelength_pos L.distance_pos)
theorem txFresnelNumber_nonneg (L : LinearApertureLink) : 0 ≤ txFresnelNumber L :=
  (txFresnelNumber_pos L).le

/-- Receive per-aperture Fresnel number $N_{\mathrm{r}} = L_{\mathrm{r}}^2 / (\lambda D)$. -/
noncomputable def rxFresnelNumber (L : LinearApertureLink) : ℝ :=
  L.rxApertureLen ^ 2 / (L.wavelength * L.distance)

theorem rxFresnelNumber_def (L : LinearApertureLink) :
    rxFresnelNumber L = L.rxApertureLen ^ 2 / (L.wavelength * L.distance) := rfl
theorem rxFresnelNumber_pos (L : LinearApertureLink) : 0 < rxFresnelNumber L :=
  div_pos (sq_pos_of_pos L.rxApertureLen_pos) (mul_pos L.wavelength_pos L.distance_pos)
theorem rxFresnelNumber_nonneg (L : LinearApertureLink) : 0 ≤ rxFresnelNumber L :=
  (rxFresnelNumber_pos L).le

/-- Sum-aperture Fresnel number $\nu_+ = (L_{\mathrm{t}} + L_{\mathrm{r}})^2 / (4 \lambda D)$. -/
noncomputable def nuPlus (L : LinearApertureLink) : ℝ :=
  (L.txApertureLen + L.rxApertureLen) ^ 2 / (4 * L.wavelength * L.distance)

theorem nuPlus_def (L : LinearApertureLink) :
    nuPlus L = (L.txApertureLen + L.rxApertureLen) ^ 2 / (4 * L.wavelength * L.distance) := rfl
theorem nuPlus_pos (L : LinearApertureLink) : 0 < nuPlus L := by
  rw [nuPlus_def]
  exact div_pos (sq_pos_of_pos (add_pos L.txApertureLen_pos L.rxApertureLen_pos))
    (mul_pos (mul_pos (by norm_num) L.wavelength_pos) L.distance_pos)

/-- Difference-aperture Fresnel number $\nu_- = (L_{\mathrm{t}} - L_{\mathrm{r}})^2 /
(4 \lambda D)$. -/
noncomputable def nuMinus (L : LinearApertureLink) : ℝ :=
  (L.txApertureLen - L.rxApertureLen) ^ 2 / (4 * L.wavelength * L.distance)

theorem nuMinus_def (L : LinearApertureLink) :
    nuMinus L = (L.txApertureLen - L.rxApertureLen) ^ 2 / (4 * L.wavelength * L.distance) := rfl
theorem nuMinus_nonneg (L : LinearApertureLink) : 0 ≤ nuMinus L := by
  rw [nuMinus_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) L.wavelength_nonneg) L.distance_nonneg)
theorem nuMinus_eq_zero_iff (L : LinearApertureLink) :
    nuMinus L = 0 ↔ L.txApertureLen = L.rxApertureLen := by
  rw [nuMinus_def, div_eq_zero_iff]
  have hden : 4 * L.wavelength * L.distance ≠ 0 := by positivity [L.wavelength_pos, L.distance_pos]
  simp [hden, sub_eq_zero]

/-- Asymmetry ratio parameter $\sigma(\rho) = (1 + \rho^2) / (2 \rho)$. -/
noncomputable def symRatio (ρ : ℝ) : ℝ := (1 + ρ ^ 2) / (2 * ρ)

theorem symRatio_def (ρ : ℝ) : symRatio ρ = (1 + ρ ^ 2) / (2 * ρ) := rfl
theorem symRatio_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < symRatio ρ :=
  div_pos (add_pos one_pos (sq_pos_of_pos hρ)) (mul_pos two_pos hρ)
theorem one_le_symRatio {ρ : ℝ} (hρ : 0 < ρ) : 1 ≤ symRatio ρ := by
  rw [symRatio_def, one_le_div (mul_pos two_pos hρ)]; nlinarith [sq_nonneg (1 - ρ)]

theorem fresnelNumber_eq_ratio_mul_fraunhofer (L : LinearApertureLink) :
    fresnelNumber L = apertureRatio L * fraunhoferDist L / (2 * L.distance) := by
  rw [fresnelNumber_def, apertureRatio_def, fraunhoferDist_def]
  field_simp [L.txApertureLen_ne_zero, L.distance_ne_zero, L.wavelength_ne_zero]

theorem fresnelNumber_sq_eq_tx_mul_rx (L : LinearApertureLink) :
    fresnelNumber L ^ 2 = txFresnelNumber L * rxFresnelNumber L := by
  rw [fresnelNumber_def, txFresnelNumber_def, rxFresnelNumber_def]
  field_simp [L.distance_ne_zero, L.wavelength_ne_zero]

theorem fresnelNumber_eq_sqrt_tx_mul_rx (L : LinearApertureLink) :
    fresnelNumber L = Real.sqrt (txFresnelNumber L * rxFresnelNumber L) := by
  rw [← fresnelNumber_sq_eq_tx_mul_rx, Real.sqrt_sq (fresnelNumber_nonneg L)]

theorem nuPlus_sub_nuMinus_eq_fresnelNumber (L : LinearApertureLink) :
    nuPlus L - nuMinus L = fresnelNumber L := by
  rw [nuPlus_def, nuMinus_def, fresnelNumber_def]
  field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring

theorem nuPlus_add_nuMinus_eq_fresnelNumber_mul_symRatio (L : LinearApertureLink) :
    nuPlus L + nuMinus L = fresnelNumber L * symRatio (apertureRatio L) := by
  rw [nuPlus_def, nuMinus_def, fresnelNumber_def, symRatio_def, apertureRatio_def]
  field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero,
    L.distance_ne_zero, L.wavelength_ne_zero]; ring

theorem nuPlus_eq_fresnelNumber_mul_symRatio_add_one (L : LinearApertureLink) :
    nuPlus L = fresnelNumber L * ((symRatio (apertureRatio L) + 1) / 2) := by
  linarith [nuPlus_sub_nuMinus_eq_fresnelNumber L,
    nuPlus_add_nuMinus_eq_fresnelNumber_mul_symRatio L]

theorem nuMinus_eq_fresnelNumber_mul_symRatio_sub_one (L : LinearApertureLink) :
    nuMinus L = fresnelNumber L * ((symRatio (apertureRatio L) - 1) / 2) := by
  linarith [nuPlus_sub_nuMinus_eq_fresnelNumber L,
    nuPlus_add_nuMinus_eq_fresnelNumber_mul_symRatio L]

theorem nuPlus_eq_fresnelNumber_mul_symRatio_of_eq (L : LinearApertureLink)
    (heq : L.rxApertureLen = L.txApertureLen) :
    nuPlus L = fresnelNumber L * symRatio (apertureRatio L) := by
  have hnm : nuMinus L = 0 := (nuMinus_eq_zero_iff L).mpr heq.symm
  linarith [nuPlus_add_nuMinus_eq_fresnelNumber_mul_symRatio L]

private theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private theorem sqrt_nuPlus_eq (L : LinearApertureLink) :
    Real.sqrt (nuPlus L) =
      (L.txApertureLen + L.rxApertureLen) / (2 * Real.sqrt (L.wavelength * L.distance)) := by
  rw [nuPlus_def, show 4 * L.wavelength * L.distance = 4 * (L.wavelength * L.distance) by ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (add_pos L.txApertureLen_pos L.rxApertureLen_pos).le,
    sqrt_four_mul]

private theorem sqrt_nuMinus_eq (L : LinearApertureLink)
    (hle : L.rxApertureLen ≤ L.txApertureLen) :
    Real.sqrt (nuMinus L) =
      (L.txApertureLen - L.rxApertureLen) / (2 * Real.sqrt (L.wavelength * L.distance)) := by
  rw [nuMinus_def, show 4 * L.wavelength * L.distance = 4 * (L.wavelength * L.distance) by ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hle), sqrt_four_mul]

theorem sqrt_nuPlus_sub_sqrt_nuMinus_eq_rx (L : LinearApertureLink)
    (hle : L.rxApertureLen ≤ L.txApertureLen) :
    Real.sqrt (nuPlus L) - Real.sqrt (nuMinus L) =
      L.rxApertureLen / Real.sqrt (L.wavelength * L.distance) := by
  have hs : Real.sqrt (L.wavelength * L.distance) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos L.wavelength_pos L.distance_pos)).ne'
  rw [sqrt_nuPlus_eq, sqrt_nuMinus_eq L hle]; field_simp; ring

theorem sqrt_nuPlus_sub_sqrt_nuMinus (L : LinearApertureLink)
    (hle : L.rxApertureLen ≤ L.txApertureLen) :
    Real.sqrt (nuPlus L) - Real.sqrt (nuMinus L) =
      Real.sqrt (apertureRatio L * fresnelNumber L) := by
  rw [sqrt_nuPlus_sub_sqrt_nuMinus_eq_rx L hle]
  have hid : apertureRatio L * fresnelNumber L =
      L.rxApertureLen ^ 2 / (L.wavelength * L.distance) := by
    rw [apertureRatio_def, fresnelNumber_def]
    field_simp [L.txApertureLen_ne_zero, L.distance_ne_zero, L.wavelength_ne_zero]
  rw [hid, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq L.rxApertureLen_nonneg]

theorem sqrt_nuPlus_add_sqrt_nuMinus (L : LinearApertureLink)
    (hle : L.rxApertureLen ≤ L.txApertureLen) :
    Real.sqrt (nuPlus L) + Real.sqrt (nuMinus L) = Real.sqrt (txFresnelNumber L) := by
  have hs : Real.sqrt (L.wavelength * L.distance) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos L.wavelength_pos L.distance_pos)).ne'
  rw [sqrt_nuPlus_eq, sqrt_nuMinus_eq L hle, txFresnelNumber_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq L.txApertureLen_nonneg]
  field_simp; ring

theorem txFresnelNumber_eq_div_ratio (L : LinearApertureLink) :
    txFresnelNumber L = fresnelNumber L / apertureRatio L := by
  rw [txFresnelNumber_def, fresnelNumber_def, apertureRatio_def]
  field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero,
    L.distance_ne_zero, L.wavelength_ne_zero]

theorem rxFresnelNumber_eq_mul_ratio (L : LinearApertureLink) :
    rxFresnelNumber L = fresnelNumber L * apertureRatio L := by
  rw [rxFresnelNumber_def, fresnelNumber_def, apertureRatio_def]
  field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero,
    L.distance_ne_zero, L.wavelength_ne_zero]

theorem wavenumber_mul_apertures_div_distance (L : LinearApertureLink) :
    wavenumber L * L.txApertureLen * L.rxApertureLen / L.distance =
      2 * Real.pi * fresnelNumber L := by
  rw [wavenumber_def, fresnelNumber_def]; field_simp [L.distance_ne_zero, L.wavelength_ne_zero]

theorem wavenumber_mul_txSq_div_two_distance (L : LinearApertureLink) :
    wavenumber L * L.txApertureLen ^ 2 / (2 * L.distance) = Real.pi * txFresnelNumber L := by
  rw [wavenumber_def, txFresnelNumber_def]; field_simp [L.distance_ne_zero, L.wavelength_ne_zero]

theorem wavenumber_mul_rxSq_div_two_distance (L : LinearApertureLink) :
    wavenumber L * L.rxApertureLen ^ 2 / (2 * L.distance) = Real.pi * rxFresnelNumber L := by
  rw [wavenumber_def, rxFresnelNumber_def]; field_simp [L.distance_ne_zero, L.wavelength_ne_zero]

/-! ### Channel Matrix, Focused Weights, and Normalized Array Gain -/

/-- Pure-LoS spherical-wave channel matrix with unit-modulus entries
$H_{mn} = e^{-jk d_{nm}}$. -/
noncomputable def losChannelMatrix (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ))

@[simp]
theorem losChannelMatrix_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    losChannelMatrix L x y m n =
      Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ)) := rfl

theorem norm_losChannelMatrix_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    ‖losChannelMatrix L x y m n‖ = 1 := by
  rw [losChannelMatrix_apply,
    show -Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ) =
      Complex.I * ((-(wavenumber L * pathLength L (x n) (y m)) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Free-space LoS channel matrix retaining path-loss amplitude variation
$H_{mn}^{\mathrm{amp}} = (D / d_{nm}) e^{-jk d_{nm}}$. -/
noncomputable def losChannelMatrixAmplitude (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    ((L.distance / pathLength L (x n) (y m) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ))

@[simp]
theorem losChannelMatrixAmplitude_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    losChannelMatrixAmplitude L x y m n =
      ((L.distance / pathLength L (x n) (y m) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ)) := rfl

theorem norm_losChannelMatrixAmplitude_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    ‖losChannelMatrixAmplitude L x y m n‖ = L.distance / pathLength L (x n) (y m) := by
  rw [losChannelMatrixAmplitude_apply, norm_mul,
    show -Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ) =
      Complex.I * ((-(wavenumber L * pathLength L (x n) (y m)) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  exact div_nonneg L.distance_nonneg (pathLength_nonneg L _ _)

theorem norm_losChannelMatrixAmplitude_apply_le_one (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    ‖losChannelMatrixAmplitude L x y m n‖ ≤ 1 := by
  rw [norm_losChannelMatrixAmplitude_apply]
  exact (div_le_one (pathLength_pos L _ _)).mpr (distance_le_pathLength L _ _)

/-- Focused unit-modulus transmit beamforming weight
$w_{\mathrm{t},n} = N^{-1/2} e^{jk \sqrt{r_{\mathrm{t}}^2 + x_n^2}}$. -/
noncomputable def focusedTxWeight (k r N : ℝ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt N : ℝ) : ℂ) * Complex.exp (Complex.I * ((k * Real.sqrt (r ^ 2 + x ^ 2) : ℝ) : ℂ))

theorem focusedTxWeight_def (k r N x : ℝ) :
    focusedTxWeight k r N x =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k * Real.sqrt (r ^ 2 + x ^ 2) : ℝ) : ℂ)) := rfl

theorem norm_focusedTxWeight (k r N x : ℝ) :
    ‖focusedTxWeight k r N x‖ = 1 / Real.sqrt N := by
  rw [focusedTxWeight_def, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg N))]

/-- Uniform broadside far-field steering transmit weight $w_{\mathrm{t},n} = N^{-1/2}$. -/
noncomputable def steeringTxWeight (N : ℝ) : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ)

theorem steeringTxWeight_def (N : ℝ) :
    steeringTxWeight N = ((1 / Real.sqrt N : ℝ) : ℂ) := rfl

theorem norm_steeringTxWeight (N : ℝ) : ‖steeringTxWeight N‖ = 1 / Real.sqrt N := by
  rw [steeringTxWeight_def, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg N))]

/-- Focused unit-modulus receive beamforming weight
$w_{\mathrm{r},m} = M^{-1/2} e^{-jk \sqrt{r_{\mathrm{r}}^2 + y_m^2}}$. -/
noncomputable def focusedRxWeight (k r M : ℝ) (y : ℝ) : ℂ :=
  ((1 / Real.sqrt M : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((k * Real.sqrt (r ^ 2 + y ^ 2) : ℝ) : ℂ))

theorem focusedRxWeight_def (k r M y : ℝ) :
    focusedRxWeight k r M y =
      ((1 / Real.sqrt M : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k * Real.sqrt (r ^ 2 + y ^ 2) : ℝ) : ℂ)) := rfl

theorem norm_focusedRxWeight (k r M y : ℝ) :
    ‖focusedRxWeight k r M y‖ = 1 / Real.sqrt M := by
  rw [focusedRxWeight_def, norm_mul,
    show -Complex.I * ((k * Real.sqrt (r ^ 2 + y ^ 2) : ℝ) : ℂ) =
      Complex.I * ((-(k * Real.sqrt (r ^ 2 + y ^ 2)) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M))]

/-- Uniform broadside far-field steering receive weight $w_{\mathrm{r},m} = M^{-1/2}$. -/
noncomputable def steeringRxWeight (M : ℝ) : ℂ := ((1 / Real.sqrt M : ℝ) : ℂ)

theorem steeringRxWeight_def (M : ℝ) :
    steeringRxWeight M = ((1 / Real.sqrt M : ℝ) : ℂ) := rfl

theorem norm_steeringRxWeight (M : ℝ) : ‖steeringRxWeight M‖ = 1 / Real.sqrt M := by
  rw [steeringRxWeight_def, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M))]

/-- Normalized array power gain $G = \frac{1}{NM} |\mathbf{w}_{\mathrm{r}}^H \mathbf{H}
\mathbf{w}_{\mathrm{t}}|^2$. -/
noncomputable def arrayGain {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) : ℝ :=
  ‖∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n‖ ^ 2 / ((N : ℝ) * (M : ℝ))

theorem arrayGain_def {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) :
    arrayGain H wt wr =
      ‖∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := rfl

theorem arrayGain_eq_dotProduct {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) :
    arrayGain H wt wr = ‖star wr ⬝ᵥ H *ᵥ wt‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := by
  rw [arrayGain_def]; congr 2; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem arrayGain_nonneg {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) : 0 ≤ arrayGain H wt wr :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg M))

theorem arrayGain_le_one {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ)
    (hwt : ∀ n, ‖wt n‖ = 1 / Real.sqrt N)
    (hwr : ∀ m, ‖wr m‖ = 1 / Real.sqrt M)
    (hH : ∀ m n, ‖H m n‖ ≤ 1) :
    arrayGain H wt wr ≤ 1 := by
  rw [arrayGain_def]
  by_cases hNM : (N : ℝ) * (M : ℝ) = 0
  · rw [hNM, div_zero]; exact zero_le_one
  have hN0 : 0 < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exfalso; exact hNM (by simp)
    · exact Nat.cast_pos.mpr hN
  have hM0 : 0 < (M : ℝ) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exfalso; exact hNM (by simp)
    · exact Nat.cast_pos.mpr hM
  have hsum : ‖∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n‖ ≤
      Real.sqrt N * Real.sqrt M := by
    calc
      ‖∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n‖
          ≤ ∑ m : Fin M, ‖∑ n : Fin N, star (wr m) * H m n * wt n‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin M, ∑ n : Fin N, ‖star (wr m) * H m n * wt n‖ :=
            Finset.sum_le_sum fun m _ ↦ norm_sum_le _ _
      _ ≤ ∑ _m : Fin M, ∑ _n : Fin N, (1 / Real.sqrt M) * 1 * (1 / Real.sqrt N) := by
            gcongr with m _ n _
            rw [norm_mul, norm_mul, norm_star, hwr m, hwt n]
            have h1 : 0 ≤ (1 / Real.sqrt M) * ‖H m n‖ :=
              mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M)) (norm_nonneg _)
            have h2 : 0 ≤ 1 / Real.sqrt N := div_nonneg zero_le_one (Real.sqrt_nonneg N)
            gcongr; exact hH m n
      _ = Real.sqrt N * Real.sqrt M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hMsq : (M : ℝ) * (1 / Real.sqrt M) = Real.sqrt M := by
              have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
              calc (M : ℝ) * (1 / Real.sqrt M)
                  = (Real.sqrt M * Real.sqrt M) * (1 / Real.sqrt M) := by
                      rw [Real.mul_self_sqrt hM0.le]
                _ = Real.sqrt M := by field_simp
            have hNsq : (N : ℝ) * (1 / Real.sqrt N) = Real.sqrt N := by
              have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
              calc (N : ℝ) * (1 / Real.sqrt N)
                  = (Real.sqrt N * Real.sqrt N) * (1 / Real.sqrt N) := by
                      rw [Real.mul_self_sqrt hN0.le]
                _ = Real.sqrt N := by field_simp
            calc (M : ℝ) * ((N : ℝ) * (1 / Real.sqrt M * 1 * (1 / Real.sqrt N)))
                = ((M : ℝ) * (1 / Real.sqrt M)) * ((N : ℝ) * (1 / Real.sqrt N)) := by ring
              _ = Real.sqrt M * Real.sqrt N := by rw [hMsq, hNsq]
              _ = Real.sqrt N * Real.sqrt M := mul_comm _ _
  have hsq : ‖∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n‖ ^ 2 ≤
      (N : ℝ) * (M : ℝ) := by
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    rwa [mul_pow, Real.sq_sqrt hN0.le, Real.sq_sqrt hM0.le] at hsq'
  exact (div_le_one (mul_pos hN0 hM0)).mpr hsq

private theorem sum_norm_eq_card_mul_of_norm_const {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → ℂ} {c : ℝ} (hc : 0 < c) (hz : ∀ i, ‖z i‖ = c) :
    ‖∑ i : ι, z i‖ = (Fintype.card ι : ℝ) * c ↔ ∀ i j : ι, z i = z j := by
  constructor
  · intro hnorm
    set S : ℂ := ∑ i : ι, z i
    have hS : ‖S‖ = (Fintype.card ι : ℝ) * c := hnorm
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
    have hSpos : 0 < ‖S‖ := by rw [hS]; exact mul_pos hcard_pos hc
    set u : ℂ := S / (‖S‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSpos.le, div_self hSpos.ne']
    have hre_sum : ∑ i : ι, (star u * z i).re = ∑ _i : ι, c := by
      have huS : (star u * S).re = ‖S‖ := by
        have hmul : star u * S = (‖S‖ : ℂ) := by
          rw [show u = S / (‖S‖ : ℂ) from rfl, star_div₀, Complex.star_def,
            Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
          have hSn : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSpos.ne'
          rw [div_eq_iff hSn]
          ring
        rw [hmul, Complex.ofReal_re]
      calc
        ∑ i : ι, (star u * z i).re = (star u * ∑ i : ι, z i).re := by
          rw [Finset.mul_sum]; symm; exact Complex.re_sum _ _
        _ = ‖S‖ := huS
        _ = ∑ _i : ι, c := by simp [hS, nsmul_eq_mul]
    have hle : ∀ i : ι, (star u * z i).re ≤ c := fun i ↦ by
      calc
        (star u * z i).re ≤ ‖star u * z i‖ := Complex.re_le_norm _
        _ = c := by rw [norm_mul, norm_star, hu_norm, one_mul, hz i]
    have hterm : ∀ i : ι, star u * z i = (c : ℂ) := fun i ↦ by
      have hre := Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j) |>.mp hre_sum i (Finset.mem_univ i)
      have hnorm_w : ‖star u * z i‖ = c := by rw [norm_mul, norm_star, hu_norm, one_mul, hz i]
      have him2 : (star u * z i).im ^ 2 = 0 := by
        have hnsq := Complex.normSq_apply (star u * z i)
        rw [Complex.normSq_eq_norm_sq, hnorm_w, hre] at hnsq
        linarith
      exact Complex.ext hre (sq_eq_zero_iff.mp him2)
    have hu_nz : star u ≠ 0 :=
      star_ne_zero.mpr (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
    intro i j
    exact mul_left_cancel₀ hu_nz ((hterm i).trans (hterm j).symm)
  · intro heq
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum : ∑ i : ι, z i = (Fintype.card ι : ℂ) * z i₀ := by
      calc
        ∑ i : ι, z i = ∑ _i : ι, z i₀ := Finset.sum_congr rfl fun i _ ↦ heq i i₀
        _ = (Fintype.card ι : ℂ) * z i₀ := by simp [nsmul_eq_mul]
    rw [hsum, norm_mul, Complex.norm_natCast, hz i₀]

theorem arrayGain_eq_one_iff_coherent {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H : Matrix (Fin M) (Fin N) ℂ) (wt : Fin N → ℂ) (wr : Fin M → ℂ)
    (hwt : ∀ n, ‖wt n‖ = 1 / Real.sqrt N)
    (hwr : ∀ m, ‖wr m‖ = 1 / Real.sqrt M)
    (hH : ∀ m n, ‖H m n‖ = 1) :
    arrayGain H wt wr = 1 ↔
      ∀ m₁ n₁ m₂ n₂, star (wr m₁) * H m₁ n₁ * wt n₁ = star (wr m₂) * H m₂ n₂ * wt n₂ := by
  have hne : Nonempty (Fin M × Fin N) := ⟨(⟨0, hM⟩, ⟨0, hN⟩)⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hc : 0 < 1 / (Real.sqrt M * Real.sqrt N) := by positivity
  let z : Fin M × Fin N → ℂ := fun p ↦ star (wr p.1) * H p.1 p.2 * wt p.2
  have hz : ∀ p, ‖z p‖ = 1 / (Real.sqrt M * Real.sqrt N) := fun p ↦ by
    simp only [z, norm_mul, norm_star, hwr p.1, hH p.1 p.2, hwt p.2, mul_one]; ring
  have hsum_eq : (∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n) =
      ∑ p : Fin M × Fin N, z p := (Fintype.sum_prod_type z).symm
  have hcard : (Fintype.card (Fin M × Fin N) : ℝ) * (1 / (Real.sqrt M * Real.sqrt N)) =
      Real.sqrt M * Real.sqrt N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    calc ((M : ℝ) * (N : ℝ)) * (1 / (Real.sqrt M * Real.sqrt N))
        = (Real.sqrt M * Real.sqrt M * (Real.sqrt N * Real.sqrt N)) *
            (1 / (Real.sqrt M * Real.sqrt N)) := by
            rw [Real.mul_self_sqrt hMpos.le, Real.mul_self_sqrt hNpos.le]
      _ = Real.sqrt M * Real.sqrt N := by field_simp
  have hgain_iff : arrayGain H wt wr = 1 ↔
      ‖∑ p : Fin M × Fin N, z p‖ = (Fintype.card (Fin M × Fin N) : ℝ) *
        (1 / (Real.sqrt M * Real.sqrt N)) := by
    rw [arrayGain_def, hsum_eq, div_eq_one_iff_eq (mul_pos hNpos hMpos).ne', hcard]
    have hrhs : (N : ℝ) * (M : ℝ) = (Real.sqrt M * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hNpos.le, mul_comm]
    rw [hrhs]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (∑ p : Fin M × Fin N, z p),
      show 0 ≤ Real.sqrt M * Real.sqrt N by positivity], fun h ↦ by rw [h]⟩
  rw [hgain_iff, @sum_norm_eq_card_mul_of_norm_const _ _ hne z _ hc hz]
  exact ⟨fun h m₁ n₁ m₂ n₂ ↦ h (m₁, n₁) (m₂, n₂), fun h p q ↦ h p.1 p.2 q.1 q.2⟩

theorem arrayGain_eq_one_iff_exists_unit {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H : Matrix (Fin M) (Fin N) ℂ) (wt : Fin N → ℂ) (wr : Fin M → ℂ)
    (hwt : ∀ n, ‖wt n‖ = 1 / Real.sqrt N)
    (hwr : ∀ m, ‖wr m‖ = 1 / Real.sqrt M)
    (hH : ∀ m n, ‖H m n‖ = 1) :
    arrayGain H wt wr = 1 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        ∀ m n, star (wr m) * H m n * wt n =
          ((1 / Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) * u := by
  rw [arrayGain_eq_one_iff_coherent hN hM H wt wr hwt hwr hH]
  have hsNM : Real.sqrt ((N : ℝ) * M) = Real.sqrt N * Real.sqrt M :=
    Real.sqrt_mul (Nat.cast_nonneg N) M
  have hs_nz : Real.sqrt ((N : ℝ) * M) ≠ 0 := by positivity
  constructor
  · intro h
    let z0 := star (wr ⟨0, hM⟩) * H ⟨0, hM⟩ ⟨0, hN⟩ * wt ⟨0, hN⟩
    have hz0 : ‖z0‖ = 1 / Real.sqrt ((N : ℝ) * M) := by
      simp only [z0, norm_mul, norm_star, hwr _, hH _ _, hwt _, mul_one, hsNM]; ring
    refine ⟨((Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) * z0, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hz0]
      field_simp
    · intro m n
      rw [h m n ⟨0, hM⟩ ⟨0, hN⟩, ← mul_assoc]
      have h1 : ((1 / Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) *
          ((Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) = 1 := by exact_mod_cast one_div_mul_cancel hs_nz
      change z0 = ((1 / Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) *
        ((Real.sqrt ((N : ℝ) * M) : ℝ) : ℂ) * z0
      rw [h1, one_mul]
  · rintro ⟨u, -, hu⟩ m₁ n₁ m₂ n₂; rw [hu m₁ n₁, hu m₂ n₂]

theorem star_focusedRxWeight_mul_losChannelMatrix_mul_focusedTxWeight
    (L : LinearApertureLink) {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (rt rr : ℝ) (m : Fin M) (n : Fin N) :
    star (focusedRxWeight (wavenumber L) rr M (y m)) * losChannelMatrix L x y m n *
        focusedTxWeight (wavenumber L) rt N (x n) =
      ((1 / (Real.sqrt N * Real.sqrt M) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((wavenumber L * Real.sqrt (rr ^ 2 + (y m) ^ 2) -
          wavenumber L * pathLength L (x n) (y m) +
          wavenumber L * Real.sqrt (rt ^ 2 + (x n) ^ 2) : ℝ) : ℂ)) := by
  rw [focusedRxWeight_def, losChannelMatrix_apply, focusedTxWeight_def, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hmul :
      Complex.exp (Complex.I * ((wavenumber L * Real.sqrt (rr ^ 2 + (y m) ^ 2) : ℝ) : ℂ)) *
          ((1 / Real.sqrt M : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ)) *
        (((1 / Real.sqrt N : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((wavenumber L * Real.sqrt (rt ^ 2 + (x n) ^ 2) : ℝ) : ℂ))) =
      (((1 / Real.sqrt M : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((wavenumber L * Real.sqrt (rr ^ 2 + (y m) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((wavenumber L * pathLength L (x n) (y m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((wavenumber L * Real.sqrt (rt ^ 2 + (x n) ^ 2) : ℝ) : ℂ))) := by
    ring
  rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

/-! ### Paraxial Fresnel Expansion and Remainder Bounds -/

/-- Exact algebraic difference between $\sqrt{a^2 + \xi^2}$ and its quadratic Taylor
approximation $a + \xi^2 / (2a)$. -/
theorem sqrt_sq_add_sq_sub_quad_eq {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    Real.sqrt (a ^ 2 + ξ ^ 2) - (a + ξ ^ 2 / (2 * a)) =
      -(ξ ^ 4) / (4 * a ^ 2 * (Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a))) := by
  let S := Real.sqrt (a ^ 2 + ξ ^ 2)
  let Q := a + ξ ^ 2 / (2 * a)
  have hS : a ≤ S := by
    dsimp [S]
    nth_rw 1 [← Real.sqrt_sq ha.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ξ))
  have hQ : a ≤ Q := le_add_of_nonneg_right (div_nonneg (sq_nonneg ξ) (by positivity))
  have hSQ : 0 < S + Q := by linarith
  have hdiff : S ^ 2 - Q ^ 2 = -(ξ ^ 4) / (4 * a ^ 2) := by
    dsimp [S, Q]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ha.ne']
    ring
  have hlin : (S - Q) * (S + Q) = -(ξ ^ 4) / (4 * a ^ 2) := by
    calc (S - Q) * (S + Q) = S ^ 2 - Q ^ 2 := by ring
      _ = -(ξ ^ 4) / (4 * a ^ 2) := hdiff
  change S - Q = -(ξ ^ 4) / (4 * a ^ 2 * (S + a + ξ ^ 2 / (2 * a)))
  have h' : S - Q = -(ξ ^ 4) / (4 * a ^ 2) / (S + Q) := (eq_div_iff hSQ.ne').mpr hlin
  calc S - Q = -(ξ ^ 4) / (4 * a ^ 2) / (S + Q) := h'
    _ = -(ξ ^ 4) / (4 * a ^ 2 * (S + a + ξ ^ 2 / (2 * a))) := by
        dsimp [Q]; field_simp [ha.ne', hSQ.ne']; ring

theorem sqrt_sq_add_sq_le_quad {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    Real.sqrt (a ^ 2 + ξ ^ 2) ≤ a + ξ ^ 2 / (2 * a) := by
  rw [← sub_nonpos, sqrt_sq_add_sq_sub_quad_eq ha ξ]
  have hS : 0 ≤ Real.sqrt (a ^ 2 + ξ ^ 2) := Real.sqrt_nonneg _
  have hQ : 0 < a + ξ ^ 2 / (2 * a) := by positivity
  have hsum : 0 < Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a) := by linarith
  have hden : 0 < 4 * a ^ 2 * (Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a)) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le

/-- Elementary quartic Taylor remainder bound for the paraxial square root:
$|\sqrt{a^2 + \xi^2} - (a + \xi^2/(2a))| \le \xi^4 / (8 a^3)$ for $a > 0$. -/
theorem abs_sqrt_sq_add_sq_sub_quad_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    |Real.sqrt (a ^ 2 + ξ ^ 2) - (a + ξ ^ 2 / (2 * a))| ≤ ξ ^ 4 / (8 * a ^ 3) := by
  rw [sqrt_sq_add_sq_sub_quad_eq ha ξ, abs_div, abs_neg]
  have hξ4 : 0 ≤ ξ ^ 4 := by positivity
  have hS : a ≤ Real.sqrt (a ^ 2 + ξ ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq ha.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ξ))
  have hquad : 0 ≤ ξ ^ 2 / (2 * a) := div_nonneg (sq_nonneg ξ) (by positivity)
  have hsum_ge : 2 * a ≤ Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a) := by linarith
  have hden_ge : 8 * a ^ 3 ≤
      4 * a ^ 2 * (Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a)) := by
    calc 8 * a ^ 3 = 4 * a ^ 2 * (2 * a) := by ring
      _ ≤ 4 * a ^ 2 * (Real.sqrt (a ^ 2 + ξ ^ 2) + a + ξ ^ 2 / (2 * a)) := by gcongr
  have hden_pos : 0 < 8 * a ^ 3 := by positivity
  rw [abs_of_nonneg hξ4, abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
  exact div_le_div_of_nonneg_left hξ4 hden_pos hden_ge

private theorem pow_four_le_div_sixteen {t L : ℝ} (ht : t ∈ Icc (-L / 2) (L / 2)) :
    t ^ 4 ≤ L ^ 4 / 16 := by
  have hpow : |t| ^ 4 ≤ (L / 2) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) 4
  have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  linarith [show (L / 2) ^ 4 = L ^ 4 / 16 by ring]

/-- Fresnel expansion and quartic remainder bound for the element-to-element path length
(Equation `eq:fresnel`). -/
theorem abs_pathLength_sub_fresnel_le (L : LinearApertureLink) {x y : ℝ}
    (hx : x ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : y ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    |pathLength L x y -
        (L.distance + x ^ 2 / (2 * L.distance) + y ^ 2 / (2 * L.distance) - x * y / L.distance)| ≤
      (L.txApertureLen + L.rxApertureLen) ^ 4 / (128 * L.distance ^ 3) := by
  have hid : L.distance + x ^ 2 / (2 * L.distance) + y ^ 2 / (2 * L.distance) - x * y / L.distance =
      L.distance + (x - y) ^ 2 / (2 * L.distance) := by field_simp [L.distance_ne_zero]; ring
  rw [pathLength_eq_sqrt, hid]
  have hxabs : |x| ≤ L.txApertureLen / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyabs : |y| ≤ L.rxApertureLen / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxy : |x - y| ≤ (L.txApertureLen + L.rxApertureLen) / 2 := by
    calc |x - y| ≤ |x| + |y| := abs_sub x y
      _ ≤ L.txApertureLen / 2 + L.rxApertureLen / 2 := add_le_add hxabs hyabs
      _ = (L.txApertureLen + L.rxApertureLen) / 2 := by ring
  have hxy4 : (x - y) ^ 4 ≤ (L.txApertureLen + L.rxApertureLen) ^ 4 / 16 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hxy 4
    have h4 : |x - y| ^ 4 = (x - y) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linarith [show ((L.txApertureLen + L.rxApertureLen) / 2) ^ 4 =
      (L.txApertureLen + L.rxApertureLen) ^ 4 / 16 by ring]
  calc
    |Real.sqrt (L.distance ^ 2 + (x - y) ^ 2) - (L.distance + (x - y) ^ 2 / (2 * L.distance))|
        ≤ (x - y) ^ 4 / (8 * L.distance ^ 3) :=
          abs_sqrt_sq_add_sq_sub_quad_le L.distance_pos (x - y)
    _ ≤ ((L.txApertureLen + L.rxApertureLen) ^ 4 / 16) / (8 * L.distance ^ 3) :=
          div_le_div_of_nonneg_right hxy4 (by positivity [L.distance_pos])
    _ = (L.txApertureLen + L.rxApertureLen) ^ 4 / (128 * L.distance ^ 3) := by ring

/-- Normalized transmit residual curvature $A = \pi N_{\mathrm{t}} (D / r_{\mathrm{t}} - 1)$. -/
noncomputable def curvatureA (L : LinearApertureLink) (rt : ℝ) : ℝ :=
  Real.pi * txFresnelNumber L * (L.distance / rt - 1)

theorem curvatureA_def (L : LinearApertureLink) (rt : ℝ) :
    curvatureA L rt = Real.pi * txFresnelNumber L * (L.distance / rt - 1) := rfl

/-- Normalized receive residual curvature $B = \pi N_{\mathrm{r}} (D / r_{\mathrm{r}} - 1)$. -/
noncomputable def curvatureB (L : LinearApertureLink) (rr : ℝ) : ℝ :=
  Real.pi * rxFresnelNumber L * (L.distance / rr - 1)

theorem curvatureB_def (L : LinearApertureLink) (rr : ℝ) :
    curvatureB L rr = Real.pi * rxFresnelNumber L * (L.distance / rr - 1) := rfl

/-- Dimensionless quadratic residual phase $\Phi(u, v) = A u^2 + B v^2 + 2\pi N_{\mathrm{F}}
u v$. -/
noncomputable def residualPhase (NF A B u v : ℝ) : ℝ :=
  A * u ^ 2 + B * v ^ 2 + 2 * Real.pi * NF * u * v

theorem residualPhase_def (NF A B u v : ℝ) :
    residualPhase NF A B u v = A * u ^ 2 + B * v ^ 2 + 2 * Real.pi * NF * u * v := rfl

/-- Dimensionless quadratic residual phase with linear transverse offsets $(\alpha, \beta)$:
$\Phi(u, v) = A u^2 + B v^2 + 2\pi N_{\mathrm{F}} u v + \alpha u + \beta v$. -/
noncomputable def residualPhaseWithOffset (NF A B α β u v : ℝ) : ℝ :=
  residualPhase NF A B u v + α * u + β * v

theorem residualPhaseWithOffset_def (NF A B α β u v : ℝ) :
    residualPhaseWithOffset NF A B α β u v = residualPhase NF A B u v + α * u + β * v := rfl

@[simp]
theorem residualPhaseWithOffset_zero (NF A B u v : ℝ) :
    residualPhaseWithOffset NF A B 0 0 u v = residualPhase NF A B u v := by
  simp [residualPhaseWithOffset_def]

/-- Algebraic identity between the Fresnel-expanded phase (`eq:expanded`) and the residual phase
$\Psi_{mn}$ (`eq:psi`). -/
theorem fresnelApproxPhase_eq_psi (L : LinearApertureLink) {rt rr : ℝ}
    (hrt : rt ≠ 0) (hrr : rr ≠ 0) (x y : ℝ) :
    wavenumber L * (rr + y ^ 2 / (2 * rr)) -
        wavenumber L * (L.distance + x ^ 2 / (2 * L.distance) +
          y ^ 2 / (2 * L.distance) - x * y / L.distance) +
        wavenumber L * (rt + x ^ 2 / (2 * rt)) =
      wavenumber L * (rt + rr - L.distance) +
        (wavenumber L * x ^ 2 / 2 * (1 / rt - 1 / L.distance) +
          wavenumber L * y ^ 2 / 2 * (1 / rr - 1 / L.distance) +
          wavenumber L * x * y / L.distance) := by
  have hd := L.distance_ne_zero; field_simp; ring

/-- Exact dimensionless reduction (`eq:Phi`, `eq:AB`) of the quadratic Fresnel phase approximation
in normalized coordinates $u = x / L_{\mathrm{t}}$, $v = y / L_{\mathrm{r}}$. -/
theorem fresnelApproxPhase_eq_residualPhase (L : LinearApertureLink) {rt rr : ℝ}
    (hrt : rt ≠ 0) (hrr : rr ≠ 0) (x y : ℝ) :
    wavenumber L * (rr + y ^ 2 / (2 * rr)) -
        wavenumber L * (L.distance + x ^ 2 / (2 * L.distance) +
          y ^ 2 / (2 * L.distance) - x * y / L.distance) +
        wavenumber L * (rt + x ^ 2 / (2 * rt)) =
      wavenumber L * (rt + rr - L.distance) +
        residualPhase (fresnelNumber L) (curvatureA L rt) (curvatureB L rr)
          (x / L.txApertureLen) (y / L.rxApertureLen) := by
  rw [fresnelApproxPhase_eq_psi L hrt hrr x y, residualPhase_def, curvatureA_def, curvatureB_def,
    txFresnelNumber_def, rxFresnelNumber_def, fresnelNumber_def, wavenumber_def]
  field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero,
    L.distance_ne_zero, L.wavelength_ne_zero]

/-- Total quartic remainder bound between the exact spherical phase
$k \sqrt{r_{\mathrm{r}}^2 + y^2} - k d + k \sqrt{r_{\mathrm{t}}^2 + x^2}$ and its Fresnel
reduction $k(r_{\mathrm{t}} + r_{\mathrm{r}} - D) + \Phi(x/L_{\mathrm{t}}, y/L_{\mathrm{r}})$
for positive focal depths $r_{\mathrm{t}}, r_{\mathrm{r}} > 0$. -/
theorem abs_exactPhase_sub_residualPhase_le (L : LinearApertureLink) {rt rr x y : ℝ}
    (hrt : 0 < rt) (hrr : 0 < rr)
    (hx : x ∈ Icc (-L.txApertureLen / 2) (L.txApertureLen / 2))
    (hy : y ∈ Icc (-L.rxApertureLen / 2) (L.rxApertureLen / 2)) :
    |(wavenumber L * Real.sqrt (rr ^ 2 + y ^ 2) - wavenumber L * pathLength L x y +
        wavenumber L * Real.sqrt (rt ^ 2 + x ^ 2)) -
        (wavenumber L * (rt + rr - L.distance) +
          residualPhase (fresnelNumber L) (curvatureA L rt) (curvatureB L rr)
            (x / L.txApertureLen) (y / L.rxApertureLen))| ≤
      wavenumber L * ((L.txApertureLen + L.rxApertureLen) ^ 4 / (128 * L.distance ^ 3) +
        L.txApertureLen ^ 4 / (128 * rt ^ 3) + L.rxApertureLen ^ 4 / (128 * rr ^ 3)) := by
  rw [← fresnelApproxPhase_eq_residualPhase L hrt.ne' hrr.ne' x y]
  set k := wavenumber L
  have hk : 0 ≤ k := wavenumber_nonneg L
  set dQ := L.distance + x ^ 2 / (2 * L.distance) + y ^ 2 / (2 * L.distance) - x * y / L.distance
  set rtQ := rt + x ^ 2 / (2 * rt)
  set rrQ := rr + y ^ 2 / (2 * rr)
  have hid : (k * Real.sqrt (rr ^ 2 + y ^ 2) - k * pathLength L x y +
        k * Real.sqrt (rt ^ 2 + x ^ 2)) - (k * rrQ - k * dQ + k * rtQ) =
      k * (Real.sqrt (rr ^ 2 + y ^ 2) - rrQ) - k * (pathLength L x y - dQ) +
        k * (Real.sqrt (rt ^ 2 + x ^ 2) - rtQ) := by ring
  rw [hid]
  have hrt_rem : |Real.sqrt (rt ^ 2 + x ^ 2) - rtQ| ≤ L.txApertureLen ^ 4 / (128 * rt ^ 3) := by
    calc |Real.sqrt (rt ^ 2 + x ^ 2) - rtQ| ≤ x ^ 4 / (8 * rt ^ 3) :=
          abs_sqrt_sq_add_sq_sub_quad_le hrt x
      _ ≤ (L.txApertureLen ^ 4 / 16) / (8 * rt ^ 3) :=
          div_le_div_of_nonneg_right (pow_four_le_div_sixteen hx) (by positivity)
      _ = L.txApertureLen ^ 4 / (128 * rt ^ 3) := by ring
  have hrr_rem : |Real.sqrt (rr ^ 2 + y ^ 2) - rrQ| ≤ L.rxApertureLen ^ 4 / (128 * rr ^ 3) := by
    calc |Real.sqrt (rr ^ 2 + y ^ 2) - rrQ| ≤ y ^ 4 / (8 * rr ^ 3) :=
          abs_sqrt_sq_add_sq_sub_quad_le hrr y
      _ ≤ (L.rxApertureLen ^ 4 / 16) / (8 * rr ^ 3) :=
          div_le_div_of_nonneg_right (pow_four_le_div_sixteen hy) (by positivity)
      _ = L.rxApertureLen ^ 4 / (128 * rr ^ 3) := by ring
  calc
    |k * (Real.sqrt (rr ^ 2 + y ^ 2) - rrQ) - k * (pathLength L x y - dQ) +
        k * (Real.sqrt (rt ^ 2 + x ^ 2) - rtQ)|
        ≤ |k * (Real.sqrt (rr ^ 2 + y ^ 2) - rrQ) - k * (pathLength L x y - dQ)| +
            |k * (Real.sqrt (rt ^ 2 + x ^ 2) - rtQ)| := abs_add_le _ _
    _ ≤ (|k * (Real.sqrt (rr ^ 2 + y ^ 2) - rrQ)| + |k * (pathLength L x y - dQ)|) +
          |k * (Real.sqrt (rt ^ 2 + x ^ 2) - rtQ)| := by gcongr; exact abs_sub _ _
    _ = k * |Real.sqrt (rr ^ 2 + y ^ 2) - rrQ| + k * |pathLength L x y - dQ| +
          k * |Real.sqrt (rt ^ 2 + x ^ 2) - rtQ| := by simp only [abs_mul, abs_of_nonneg hk]
    _ ≤ k * (L.rxApertureLen ^ 4 / (128 * rr ^ 3)) +
          k * ((L.txApertureLen + L.rxApertureLen) ^ 4 / (128 * L.distance ^ 3)) +
          k * (L.txApertureLen ^ 4 / (128 * rt ^ 3)) := by
          gcongr; exact abs_pathLength_sub_fresnel_le L hx hy
    _ = k * ((L.txApertureLen + L.rxApertureLen) ^ 4 / (128 * L.distance ^ 3) +
          L.txApertureLen ^ 4 / (128 * rt ^ 3) + L.rxApertureLen ^ 4 / (128 * rr ^ 3)) := by ring

/-! ### Curvature Matrix, Confocal Locus, Field Integral, and Continuous Gain -/

/-- Symmetric 2x2 curvature matrix $\Omega$ representing the quadratic residual phase
$\Phi(u, v) = \mathbf{q}^\top \Omega \mathbf{q}$. -/
noncomputable def omegaMatrix (NF A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => A | 0, 1 => Real.pi * NF | 1, 0 => Real.pi * NF | 1, 1 => B

theorem omegaMatrix_def (NF A B : ℝ) :
    omegaMatrix NF A B = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => A | 0, 1 => Real.pi * NF | 1, 0 => Real.pi * NF | 1, 1 => B := rfl

@[simp]
theorem omegaMatrix_apply (NF A B : ℝ) (i j : Fin 2) :
    omegaMatrix NF A B i j = match i, j with
      | 0, 0 => A | 0, 1 => Real.pi * NF | 1, 0 => Real.pi * NF | 1, 1 => B := rfl

/-- Confocal discriminant $\Delta = A B - \pi^2 N_{\mathrm{F}}^2 = \det \Omega$. -/
noncomputable def omegaDet (NF A B : ℝ) : ℝ := A * B - Real.pi ^ 2 * NF ^ 2

theorem omegaDet_def (NF A B : ℝ) : omegaDet NF A B = A * B - Real.pi ^ 2 * NF ^ 2 := rfl

theorem isSymm_omegaMatrix (NF A B : ℝ) : (omegaMatrix NF A B).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem det_omegaMatrix_eq (NF A B : ℝ) : (omegaMatrix NF A B).det = omegaDet NF A B := by
  rw [Matrix.det_fin_two, omegaMatrix_apply, omegaMatrix_apply, omegaMatrix_apply,
    omegaMatrix_apply, omegaDet_def]
  ring

theorem quadForm_omegaMatrix_eq (NF A B u v : ℝ) :
    ![u, v] ⬝ᵥ omegaMatrix NF A B *ᵥ ![u, v] = residualPhase NF A B u v := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, omegaMatrix_apply, residualPhase_def]
  ring

/-- Continuous-aperture field integral over the normalized square $[-1/2, 1/2]^2$
(Equations `eq:gAB` and `eq:gABoff`). -/
noncomputable def fieldIntegral (NF A B α β : ℝ) : ℂ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
    Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ))

theorem fieldIntegral_def (NF A B α β : ℝ) :
    fieldIntegral NF A B α β =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ)) := rfl

/-- Continuous-aperture normalized power gain $G(A, B, \alpha, \beta) = |I(A, B, \alpha,
\beta)|^2$. -/
noncomputable def continuousGain (NF A B α β : ℝ) : ℝ := ‖fieldIntegral NF A B α β‖ ^ 2

theorem continuousGain_def (NF A B α β : ℝ) :
    continuousGain NF A B α β = ‖fieldIntegral NF A B α β‖ ^ 2 := rfl

theorem continuousGain_nonneg (NF A B α β : ℝ) : 0 ≤ continuousGain NF A B α β := sq_nonneg _

private theorem continuous_phaseIntegrand (NF A B α β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β p.1 p.2 : ℝ) : ℂ))) := by
  unfold residualPhaseWithOffset residualPhase; fun_prop

theorem continuousGain_le_one (NF A B α β : ℝ) : continuousGain NF A B α β ≤ 1 := by
  rw [continuousGain_def, fieldIntegral_def]
  let f : ℝ → ℝ → ℂ := fun u v ↦
    Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ))
  have hf_cont : Continuous f.uncurry := continuous_phaseIntegrand NF A B α β
  have hinner_cont : Continuous fun u ↦ ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont (-1 / 2) (1 / 2)
  have hnorm_int : IntervalIntegrable (fun u ↦ ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖)
      volume (-1 / 2) (1 / 2) :=
    hinner_cont.norm.intervalIntegrable _ _
  have hle_half : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hinner_norm : ∀ u : ℝ, ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖ ≤ 1 := fun u ↦ by
    calc ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖
          ≤ ∫ v in (-1 / 2 : ℝ)..(1 / 2), ‖f u v‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle_half
      _ = ∫ _v in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_congr fun v _ ↦ Complex.norm_exp_I_mul_ofReal _
      _ = 1 := by simp; norm_num
  have houter_norm : ‖∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖ ≤ 1 := by
    calc ‖∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖
          ≤ ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle_half
      _ ≤ ∫ _u in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_mono hle_half hnorm_int intervalIntegrable_const hinner_norm
      _ = 1 := by simp; norm_num
  simpa using pow_le_pow_left₀ (norm_nonneg _) houter_norm 2

theorem fieldIntegral_swap (NF A B α β : ℝ) :
    fieldIntegral NF A B α β = fieldIntegral NF B A β α := by
  let f : ℝ → ℝ → ℂ := fun u v ↦
    Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ))
  let g : ℝ → ℝ → ℂ := fun v u ↦
    Complex.exp (Complex.I * ((residualPhaseWithOffset NF B A β α v u : ℝ) : ℂ))
  have hfg : ∀ u v, f u v = g v u := fun u v ↦ by
    dsimp [f, g, residualPhaseWithOffset, residualPhase]; congr 2; ring_nf
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))).prod
        (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2)))) := by
    have hon : IntegrableOn (Function.uncurry f)
        (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (continuous_phaseIntegrand NF A B α β).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.prod_restrict]
    exact hon.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    fieldIntegral NF A B α β
        = ∫ u in Ioc (-1 / 2 : ℝ) (1 / 2), ∫ v in Ioc (-1 / 2 : ℝ) (1 / 2), f u v := by
            rw [fieldIntegral_def, intervalIntegral.integral_of_le hle]
            exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
              intervalIntegral.integral_of_le hle
    _ = ∫ v in Ioc (-1 / 2 : ℝ) (1 / 2), ∫ u in Ioc (-1 / 2 : ℝ) (1 / 2), f u v :=
          MeasureTheory.integral_integral_swap hf_int
    _ = ∫ v in Ioc (-1 / 2 : ℝ) (1 / 2), ∫ u in Ioc (-1 / 2 : ℝ) (1 / 2), g v u :=
          setIntegral_congr_fun measurableSet_Ioc fun v _ ↦
            setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hfg u v
    _ = fieldIntegral NF B A β α := by
          rw [fieldIntegral_def, intervalIntegral.integral_of_le hle]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
            (intervalIntegral.integral_of_le hle).symm

theorem continuousGain_swap (NF A B α β : ℝ) :
    continuousGain NF A B α β = continuousGain NF B A β α := by
  rw [continuousGain_def, continuousGain_def, fieldIntegral_swap]

theorem star_fieldIntegral (NF A B α β : ℝ) :
    star (fieldIntegral NF A B α β) = fieldIntegral NF (-A) (-B) (-α) β := by
  let f : ℝ → ℝ → ℂ := fun u v ↦
    Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ))
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hconj : star (fieldIntegral NF A B α β) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), star (f u v) := by
    rw [fieldIntegral_def, intervalIntegral.integral_of_le hle, Complex.star_def, ← integral_conj,
      ← intervalIntegral.integral_of_le hle]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [intervalIntegral.integral_of_le hle, ← integral_conj, ← intervalIntegral.integral_of_le hle]
  rw [hconj, fieldIntegral_def]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hflip : (∫ v in (-1 / 2 : ℝ)..(1 / 2), star (f u v)) =
      ∫ v in (-1 / 2 : ℝ)..(1 / 2), star (f u (-v)) := by
    have hneg := intervalIntegral.integral_comp_neg (fun v ↦ star (f u v))
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : -(1 / 2 : ℝ) = -1 / 2 := by ring
    have hb : -(-1 / 2 : ℝ) = 1 / 2 := by ring
    rw [ha, hb] at hneg
    exact hneg.symm
  rw [hflip]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  dsimp [f]; rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  rw [residualPhaseWithOffset_def, residualPhase_def, residualPhaseWithOffset_def,
    residualPhase_def]
  push_cast; ring

theorem continuousGain_neg (NF A B α β : ℝ) :
    continuousGain NF A B α β = continuousGain NF (-A) (-B) (-α) β := by
  rw [continuousGain_def, continuousGain_def, ← norm_star (fieldIntegral NF A B α β),
    star_fieldIntegral]

theorem continuousGain_neg_right (NF A B α β : ℝ) :
    continuousGain NF A B α β = continuousGain NF (-A) (-B) α (-β) := by
  calc continuousGain NF A B α β = continuousGain NF B A β α := continuousGain_swap NF A B α β
    _ = continuousGain NF (-B) (-A) (-β) α := continuousGain_neg NF B A β α
    _ = continuousGain NF (-A) (-B) α (-β) := continuousGain_swap NF (-B) (-A) (-β) α

theorem continuousGain_neg_offset (NF A B α β : ℝ) :
    continuousGain NF A B α β = continuousGain NF A B (-α) (-β) := by
  calc continuousGain NF A B α β = continuousGain NF (-A) (-B) (-α) β :=
        continuousGain_neg NF A B α β
    _ = continuousGain NF (-(-A)) (-(-B)) (-α) (-β) :=
        continuousGain_neg_right NF (-A) (-B) (-α) β
    _ = continuousGain NF A B (-α) (-β) := by simp

/-! ### Operating-Point Identities and Confocal Locus -/

theorem curvatureA_focusing (L : LinearApertureLink) : curvatureA L L.distance = 0 := by
  rw [curvatureA_def, div_self L.distance_ne_zero, sub_self, mul_zero]

theorem curvatureB_focusing (L : LinearApertureLink) : curvatureB L L.distance = 0 := by
  rw [curvatureB_def, div_self L.distance_ne_zero, sub_self, mul_zero]

theorem omegaDet_focusing (NF : ℝ) : omegaDet NF 0 0 = -Real.pi ^ 2 * NF ^ 2 := by
  rw [omegaDet_def]; ring

theorem residualPhase_focusing (NF u v : ℝ) :
    residualPhase NF 0 0 u v = 2 * Real.pi * NF * u * v := by
  rw [residualPhase_def]; ring

theorem tendsto_curvatureA_atTop (L : LinearApertureLink) :
    Tendsto (curvatureA L) atTop (𝓝 (-Real.pi * txFresnelNumber L)) := by
  have hdiv : Tendsto (fun rt : ℝ ↦ L.distance / rt) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun rt : ℝ ↦ Real.pi * txFresnelNumber L * (L.distance / rt - 1))
      atTop (𝓝 (Real.pi * txFresnelNumber L * (0 - 1))) :=
    tendsto_const_nhds.mul (hdiv.sub tendsto_const_nhds)
  have hfun : curvatureA L = fun rt ↦ Real.pi * txFresnelNumber L * (L.distance / rt - 1) := rfl
  rw [hfun]
  simpa using hlim

theorem tendsto_curvatureB_atTop (L : LinearApertureLink) :
    Tendsto (curvatureB L) atTop (𝓝 (-Real.pi * rxFresnelNumber L)) := by
  have hdiv : Tendsto (fun rr : ℝ ↦ L.distance / rr) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun rr : ℝ ↦ Real.pi * rxFresnelNumber L * (L.distance / rr - 1))
      atTop (𝓝 (Real.pi * rxFresnelNumber L * (0 - 1))) :=
    tendsto_const_nhds.mul (hdiv.sub tendsto_const_nhds)
  have hfun : curvatureB L = fun rr ↦ Real.pi * rxFresnelNumber L * (L.distance / rr - 1) := rfl
  rw [hfun]
  simpa using hlim

theorem omegaDet_steering (L : LinearApertureLink) :
    omegaDet (fresnelNumber L)
      (-Real.pi * txFresnelNumber L) (-Real.pi * rxFresnelNumber L) = 0 := by
  rw [omegaDet_def]
  linear_combination Real.pi ^ 2 * (fresnelNumber_sq_eq_tx_mul_rx L).symm

theorem residualPhase_steering (L : LinearApertureLink) (u v : ℝ) :
    residualPhase (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) u v =
      -Real.pi * (Real.sqrt (txFresnelNumber L) * u - Real.sqrt (rxFresnelNumber L) * v) ^ 2 := by
  rw [residualPhase_def]
  have hsqrt : Real.sqrt (txFresnelNumber L) * Real.sqrt (rxFresnelNumber L) = fresnelNumber L := by
    rw [← Real.sqrt_mul (txFresnelNumber_nonneg L), ← fresnelNumber_sq_eq_tx_mul_rx,
      Real.sqrt_sq (fresnelNumber_nonneg L)]
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (txFresnelNumber_nonneg L),
    Real.sq_sqrt (rxFresnelNumber_nonneg L)]
  linear_combination (2 * Real.pi * u * v) * hsqrt.symm

theorem omegaDet_curvature_eq (L : LinearApertureLink) {rt rr : ℝ}
    (hrt : rt ≠ 0) (hrr : rr ≠ 0) :
    omegaDet (fresnelNumber L) (curvatureA L rt) (curvatureB L rr) =
      Real.pi ^ 2 * fresnelNumber L ^ 2 * L.distance * (L.distance - (rt + rr)) / (rt * rr) := by
  rw [omegaDet_def, curvatureA_def, curvatureB_def, fresnelNumber_sq_eq_tx_mul_rx]
  field_simp; ring

/-- Characterization of the confocal locus $\Delta = 0$: for nonzero signed focal depths
$(r_{\mathrm{t}}, r_{\mathrm{r}})$, $AB = \pi^2 N_{\mathrm{F}}^2$ if and only if
$r_{\mathrm{t}} + r_{\mathrm{r}} = D$. -/
theorem omegaDet_curvature_eq_zero_iff (L : LinearApertureLink) {rt rr : ℝ}
    (hrt : rt ≠ 0) (hrr : rr ≠ 0) :
    omegaDet (fresnelNumber L) (curvatureA L rt) (curvatureB L rr) = 0 ↔
      rt + rr = L.distance := by
  rw [omegaDet_curvature_eq L hrt hrr, div_eq_zero_iff]
  have hden : rt * rr ≠ 0 := mul_ne_zero hrt hrr
  have hcoeff : Real.pi ^ 2 * fresnelNumber L ^ 2 * L.distance ≠ 0 := by
    positivity [Real.pi_pos, fresnelNumber_pos L, L.distance_pos]
  simp [hden, hcoeff, sub_eq_zero, eq_comm]

/-- Internal con-focusing transmit focal depth $r_{\mathrm{t}}^\star = D / (1 + \rho)$
(Equation `eq:law`). -/
noncomputable def confocalTxDist (L : LinearApertureLink) : ℝ := L.distance / (1 + apertureRatio L)

theorem confocalTxDist_def (L : LinearApertureLink) :
    confocalTxDist L = L.distance / (1 + apertureRatio L) := rfl

theorem confocalTxDist_pos (L : LinearApertureLink) : 0 < confocalTxDist L :=
  div_pos L.distance_pos (add_pos one_pos (apertureRatio_pos L))

/-- Internal con-focusing receive focal depth $r_{\mathrm{r}}^\star = \rho D / (1 + \rho)$
(Equation `eq:law`). -/
noncomputable def confocalRxDist (L : LinearApertureLink) : ℝ :=
  apertureRatio L * L.distance / (1 + apertureRatio L)

theorem confocalRxDist_def (L : LinearApertureLink) :
    confocalRxDist L = apertureRatio L * L.distance / (1 + apertureRatio L) := rfl

theorem confocalRxDist_pos (L : LinearApertureLink) : 0 < confocalRxDist L :=
  div_pos (mul_pos (apertureRatio_pos L) L.distance_pos) (add_pos one_pos (apertureRatio_pos L))

theorem confocalTxDist_add_confocalRxDist (L : LinearApertureLink) :
    confocalTxDist L + confocalRxDist L = L.distance := by
  rw [confocalTxDist_def, confocalRxDist_def]
  field_simp [(add_pos one_pos (apertureRatio_pos L)).ne']

theorem curvatureA_confocal (L : LinearApertureLink) :
    curvatureA L (confocalTxDist L) = Real.pi * fresnelNumber L := by
  rw [curvatureA_def, confocalTxDist_def, txFresnelNumber_eq_div_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L,
    (add_pos one_pos (apertureRatio_pos L)).ne']
  ring

theorem curvatureB_confocal (L : LinearApertureLink) :
    curvatureB L (confocalRxDist L) = Real.pi * fresnelNumber L := by
  rw [curvatureB_def, confocalRxDist_def, rxFresnelNumber_eq_mul_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L,
    (add_pos one_pos (apertureRatio_pos L)).ne']
  ring

theorem omegaDet_confocal (NF : ℝ) : omegaDet NF (Real.pi * NF) (Real.pi * NF) = 0 := by
  rw [omegaDet_def]; ring

theorem residualPhase_confocal (NF u v : ℝ) :
    residualPhase NF (Real.pi * NF) (Real.pi * NF) u v = Real.pi * NF * (u + v) ^ 2 := by
  rw [residualPhase_def]; ring

/-- Equal-subtense geometric property of the con-focusing pair: both apertures subtend equal
half-angles $(L_{\mathrm{t}} / 2) / r_{\mathrm{t}}^\star = (L_{\mathrm{r}} / 2) /
r_{\mathrm{r}}^\star$. -/
theorem confocal_equal_subtense (L : LinearApertureLink) :
    (L.txApertureLen / 2) / confocalTxDist L = (L.rxApertureLen / 2) / confocalRxDist L := by
  rw [confocalTxDist_def, confocalRxDist_def, apertureRatio_def]
  field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero, L.distance_ne_zero,
    (add_pos L.txApertureLen_pos L.rxApertureLen_pos).ne']

/-- External con-focusing transmit focal depth $r_{\mathrm{t}}^- = D / (1 - \rho)$. -/
noncomputable def extConfocalTxDist (L : LinearApertureLink) : ℝ :=
  L.distance / (1 - apertureRatio L)

theorem extConfocalTxDist_def (L : LinearApertureLink) :
    extConfocalTxDist L = L.distance / (1 - apertureRatio L) := rfl

theorem extConfocalTxDist_ne_zero (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1) :
    extConfocalTxDist L ≠ 0 := by
  rw [extConfocalTxDist_def]
  exact div_ne_zero L.distance_ne_zero (sub_ne_zero.mpr hρ.symm)

/-- External con-focusing receive focal depth $r_{\mathrm{r}}^- = -\rho D / (1 - \rho)$. -/
noncomputable def extConfocalRxDist (L : LinearApertureLink) : ℝ :=
  -apertureRatio L * L.distance / (1 - apertureRatio L)

theorem extConfocalRxDist_def (L : LinearApertureLink) :
    extConfocalRxDist L = -apertureRatio L * L.distance / (1 - apertureRatio L) := rfl

theorem extConfocalRxDist_ne_zero (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1) :
    extConfocalRxDist L ≠ 0 := by
  rw [extConfocalRxDist_def]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (apertureRatio_ne_zero L)) L.distance_ne_zero)
    (sub_ne_zero.mpr hρ.symm)

theorem extConfocalTxDist_add_extConfocalRxDist (L : LinearApertureLink)
    (hρ : apertureRatio L ≠ 1) :
    extConfocalTxDist L + extConfocalRxDist L = L.distance := by
  rw [extConfocalTxDist_def, extConfocalRxDist_def]
  field_simp [sub_ne_zero.mpr hρ.symm]; ring

theorem curvatureA_extConfocal (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1) :
    curvatureA L (extConfocalTxDist L) = -Real.pi * fresnelNumber L := by
  have hratio : L.distance / extConfocalTxDist L = 1 - apertureRatio L := by
    rw [div_eq_iff (extConfocalTxDist_ne_zero L hρ), extConfocalTxDist_def]
    field_simp [sub_ne_zero.mpr hρ.symm]
  rw [curvatureA_def, hratio, txFresnelNumber_eq_div_ratio]
  field_simp [apertureRatio_ne_zero L]; ring

theorem curvatureB_extConfocal (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1) :
    curvatureB L (extConfocalRxDist L) = -Real.pi * fresnelNumber L := by
  have hratio : L.distance / extConfocalRxDist L = -(1 - apertureRatio L) / apertureRatio L := by
    rw [div_eq_iff (extConfocalRxDist_ne_zero L hρ), extConfocalRxDist_def]
    field_simp [apertureRatio_ne_zero L, sub_ne_zero.mpr hρ.symm]
  rw [curvatureB_def, hratio, rxFresnelNumber_eq_mul_ratio]
  field_simp [apertureRatio_ne_zero L]; ring

theorem omegaDet_extConfocal (NF : ℝ) : omegaDet NF (-Real.pi * NF) (-Real.pi * NF) = 0 := by
  rw [omegaDet_def]; ring

theorem residualPhase_extConfocal (NF u v : ℝ) :
    residualPhase NF (-Real.pi * NF) (-Real.pi * NF) u v = -Real.pi * NF * (u - v) ^ 2 := by
  rw [residualPhase_def]; ring

theorem continuousGain_extConfocal_eq_confocal (NF : ℝ) :
    continuousGain NF (-Real.pi * NF) (-Real.pi * NF) 0 0 =
      continuousGain NF (Real.pi * NF) (Real.pi * NF) 0 0 := by
  simpa using (continuousGain_neg NF (Real.pi * NF) (Real.pi * NF) 0 0).symm

theorem curvatureA_midpoint (L : LinearApertureLink) :
    curvatureA L (L.distance / 2) = Real.pi * txFresnelNumber L := by
  rw [curvatureA_def]; field_simp [L.distance_ne_zero]; ring

theorem curvatureB_midpoint (L : LinearApertureLink) :
    curvatureB L (L.distance / 2) = Real.pi * rxFresnelNumber L := by
  rw [curvatureB_def]; field_simp [L.distance_ne_zero]; ring

theorem continuousGain_steering_eq_midpoint (L : LinearApertureLink) :
    continuousGain (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      continuousGain (fresnelNumber L) (curvatureA L (L.distance / 2))
        (curvatureB L (L.distance / 2)) 0 0 := by
  rw [curvatureA_midpoint, curvatureB_midpoint]
  simpa using (continuousGain_neg (fresnelNumber L) (Real.pi * txFresnelNumber L)
    (Real.pi * rxFresnelNumber L) 0 0).symm

/-! ### Non-Vacuity Benchmark at 30 GHz -/

/-- Non-degenerate 30 GHz LoS MIMO benchmark link ($\lambda = 10\text{ mm}$, $L_{\mathrm{t}} =
0.64\text{ m}$, $L_{\mathrm{r}} = 0.32\text{ m}$, $D = 20\text{ m}$). -/
noncomputable def benchmarkLink30GHz : LinearApertureLink where
  txApertureLen := 0.64
  rxApertureLen := 0.32
  distance := 20
  wavelength := 0.01
  txApertureLen_pos := by norm_num
  rxApertureLen_pos := by norm_num
  distance_pos := by norm_num
  wavelength_pos := by norm_num

theorem benchmarkLink30GHz_apertureRatio : apertureRatio benchmarkLink30GHz = 1 / 2 := by
  rw [apertureRatio_def]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_apertureRatio_lt_one : apertureRatio benchmarkLink30GHz < 1 := by
  rw [benchmarkLink30GHz_apertureRatio]; norm_num

theorem benchmarkLink30GHz_fresnelNumber : fresnelNumber benchmarkLink30GHz = 128 / 125 := by
  rw [fresnelNumber_def]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_txFresnelNumber : txFresnelNumber benchmarkLink30GHz = 256 / 125 := by
  rw [txFresnelNumber_def]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_rxFresnelNumber : rxFresnelNumber benchmarkLink30GHz = 64 / 125 := by
  rw [rxFresnelNumber_def]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_fraunhoferDist : fraunhoferDist benchmarkLink30GHz = 2048 / 25 := by
  rw [fraunhoferDist_def]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_confocalTxDist : confocalTxDist benchmarkLink30GHz = 40 / 3 := by
  rw [confocalTxDist_def, benchmarkLink30GHz_apertureRatio]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_confocalRxDist : confocalRxDist benchmarkLink30GHz = 20 / 3 := by
  rw [confocalRxDist_def, benchmarkLink30GHz_apertureRatio]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_extConfocalTxDist : extConfocalTxDist benchmarkLink30GHz = 40 := by
  rw [extConfocalTxDist_def, benchmarkLink30GHz_apertureRatio]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_extConfocalRxDist : extConfocalRxDist benchmarkLink30GHz = -20 := by
  rw [extConfocalRxDist_def, benchmarkLink30GHz_apertureRatio]; dsimp [benchmarkLink30GHz]; norm_num

theorem benchmarkLink30GHz_pathLength_fresnel_bound {x y : ℝ}
    (hx : x ∈ Icc (-benchmarkLink30GHz.txApertureLen / 2)
      (benchmarkLink30GHz.txApertureLen / 2))
    (hy : y ∈ Icc (-benchmarkLink30GHz.rxApertureLen / 2)
      (benchmarkLink30GHz.rxApertureLen / 2)) :
    |pathLength benchmarkLink30GHz x y -
        (benchmarkLink30GHz.distance + x ^ 2 / (2 * benchmarkLink30GHz.distance) +
          y ^ 2 / (2 * benchmarkLink30GHz.distance) - x * y / benchmarkLink30GHz.distance)| ≤
      (1 : ℝ) / 10 ^ 6 := by
  have h := abs_pathLength_sub_fresnel_le benchmarkLink30GHz hx hy
  have hbound : (benchmarkLink30GHz.txApertureLen + benchmarkLink30GHz.rxApertureLen) ^ 4 /
      (128 * benchmarkLink30GHz.distance ^ 3) ≤ (1 : ℝ) / 10 ^ 6 := by
    dsimp [benchmarkLink30GHz]; norm_num
  exact h.trans hbound

end Papers.arxiv_2606_28454
