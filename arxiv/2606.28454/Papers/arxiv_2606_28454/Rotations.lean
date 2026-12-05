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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Landscape
public import Papers.arxiv_2606_28454.Model
public import Papers.arxiv_2606_28454.Oscillatory
public import Papers.arxiv_2606_28454.Regimes

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Off-Boresight 3D Rotations, Roll Thresholds, and Planar-Array Covariance

Formalization under standard Lean axioms of Section 3.A (`ssec:rotations`), Corollary 2
(`cor:rotations`), Proposition 2 (`prop:roll`, with the sharp repaired dominance threshold
$\phi_c \to \pi / 4$), Remark 6 (`rem:planar`), Remark 1 (`rem:geometry`), and Appendix E
(`app:rotations`) of Marouan Mizmizi and Sanzhar Yergaliev, *From Focusing to Con-Focusing:
Optimal Power Transfer in Line-of-Sight Near-Field MIMO* (`arXiv:2606.28454v1`).

## Main declarations
- **3D off-boresight geometry (`eq:lawcos`, `eq:offb-exp`, `eq:angmap`, `eq:twistkernels`)**:
  `broadsideProj`, `TiltedApertureLink`, `TiltedApertureLink.ofAngles`, `tiltedPathLength_sq_eq`,
  `abs_tiltedPathLength_sub_paraxial_le`, `projectedLink`, `rolledFocusingGain`,
  `rolledSteeringGain`, `rolledConfocalGain`.
- **Corollary 2 (`cor:rotations`)**: `corollary_rotations`,
  `corollary_rotations_crossover_equal_projected`.
- **Proposition 2 (`prop:roll`, `eq:twistdisc`)**: `omegaDet_rolled_steering`,
  `tendsto_sq_mul_rolledSteeringGain_atTop`, `rolledSteeringGain_asymptotic_bounds`,
  `rolledSteeringGain_offRidge_le`, `proposition_roll_part_b`, `proposition_roll_part_c`.
- **Remark 6 (`rem:planar`) & Remark 1 (`rem:geometry`)**: `planarRot`, `centeredSquare`,
  `planarFocusingGain_disk_invariant`, `planarFocusingGain_square_invariant_quarter_turn`,
  `remark_geometry_square_crossover`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: 3D Off-Boresight ULA Geometry, Coma Bound, and Projected Link -/

/-- Orthogonal projector $P v = v - \langle \hat{\mathbf{z}}, v \rangle \hat{\mathbf{z}}$ onto the
broadside plane perpendicular to a unit link axis $\hat{\mathbf{z}} \in \mathbb{R}^3$. -/
def broadsideProj (z v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - (inner ℝ z v) • z

theorem inner_broadsideProj_left {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ z (broadsideProj z v) = 0 := by
  rw [broadsideProj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz]; ring

theorem norm_sq_eq_inner_sq_add_norm_broadsideProj_sq {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (inner ℝ z v) ^ 2 + ‖broadsideProj z v‖ ^ 2 := by
  have hv : v = (inner ℝ z v) • z + broadsideProj z v := by rw [broadsideProj]; abel
  conv_lhs => rw [hv]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs, inner_smul_left,
    inner_broadsideProj_left hz]; ring

/-- 3D off-boresight uniform linear array link carrying a physical `LinearApertureLink`, unit link
and array axes $\hat{\mathbf{z}}, \hat{\mathbf{a}}_{\mathrm{t}}, \hat{\mathbf{a}}_{\mathrm{r}} \in
\mathbb{R}^3$, tilt angles $\theta_{\mathrm{t}}, \theta_{\mathrm{r}}$, and roll angle $\phi$. -/
structure TiltedApertureLink where
  /-- Underlying boresight linear aperture link carrying `(wavelength, distance, L_t, L_r)`. -/
  base : LinearApertureLink
  /-- Unit link axis vector $\hat{\mathbf{z}} \in \mathbb{R}^3$. -/
  linkAxis : EuclideanSpace ℝ (Fin 3)
  /-- Unit transmit array axis vector $\hat{\mathbf{a}}_{\mathrm{t}} \in \mathbb{R}^3$. -/
  txAxis : EuclideanSpace ℝ (Fin 3)
  /-- Unit receive array axis vector $\hat{\mathbf{a}}_{\mathrm{r}} \in \mathbb{R}^3$. -/
  rxAxis : EuclideanSpace ℝ (Fin 3)
  /-- Transmit elevation/tilt angle $\theta_{\mathrm{t}}$. -/
  txTilt : ℝ
  /-- Receive elevation/tilt angle $\theta_{\mathrm{r}}$. -/
  rxTilt : ℝ
  /-- Relative roll angle $\phi$ between broadside-projected array axes. -/
  rollAngle : ℝ
  linkAxis_norm : ‖linkAxis‖ = 1
  txAxis_norm : ‖txAxis‖ = 1
  rxAxis_norm : ‖rxAxis‖ = 1
  txTilt_sin : inner ℝ linkAxis txAxis = Real.sin txTilt
  rxTilt_sin : inner ℝ linkAxis rxAxis = Real.sin rxTilt
  txTilt_cos : ‖broadsideProj linkAxis txAxis‖ = Real.cos txTilt
  rxTilt_cos : ‖broadsideProj linkAxis rxAxis‖ = Real.cos rxTilt
  roll_cos : inner ℝ (broadsideProj linkAxis txAxis) (broadsideProj linkAxis rxAxis) =
    Real.cos txTilt * Real.cos rxTilt * Real.cos rollAngle

namespace TiltedApertureLink

/-- Unit broadside-projected transmit axis $\hat{\mathbf{e}}_{\mathrm{t}}$. -/
def txBroadside (T : TiltedApertureLink) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos T.txTilt)⁻¹ • broadsideProj T.linkAxis T.txAxis

/-- Unit broadside-projected receive axis $\hat{\mathbf{e}}_{\mathrm{r}}$. -/
def rxBroadside (T : TiltedApertureLink) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos T.rxTilt)⁻¹ • broadsideProj T.linkAxis T.rxAxis

theorem norm_txBroadside (T : TiltedApertureLink) (ht : 0 < Real.cos T.txTilt) :
    ‖T.txBroadside‖ = 1 := by
  rw [txBroadside, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, T.txTilt_cos,
    inv_mul_cancel₀ ht.ne']

theorem norm_rxBroadside (T : TiltedApertureLink) (hr : 0 < Real.cos T.rxTilt) :
    ‖T.rxBroadside‖ = 1 := by
  rw [rxBroadside, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, T.rxTilt_cos,
    inv_mul_cancel₀ hr.ne']

theorem inner_txBroadside_rxBroadside (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) :
    inner ℝ T.txBroadside T.rxBroadside = Real.cos T.rollAngle := by
  rw [txBroadside, rxBroadside, inner_smul_left, inner_smul_right, T.roll_cos]
  simp only [starRingEnd_apply, star_trivial]; field_simp [ht.ne', hr.ne']

/-- Explicit 3D frame realizing any link `L` and angles `θt, θr, φ` (`0 ≤ cos θt, cos θr`). -/
def ofAngles (L : LinearApertureLink) (θt θr φ : ℝ)
    (ht : 0 ≤ Real.cos θt) (hr : 0 ≤ Real.cos θr) : TiltedApertureLink :=
  let e3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  let atv : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i ↦ match i with | 0 => Real.cos θt | 1 => 0 | 2 => Real.sin θt
  let arv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
    match i with | 0 => Real.cos θr * Real.cos φ | 1 => Real.cos θr * Real.sin φ | 2 => Real.sin θr
  have hint : inner ℝ e3 atv = Real.sin θt := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change Real.cos θt * 0 + 0 * 0 + Real.sin θt * 1 = _; ring
  have hinr : inner ℝ e3 arv = Real.sin θr := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change (Real.cos θr * Real.cos φ) * 0 + (Real.cos θr * Real.sin φ) * 0 + Real.sin θr * 1 = _
    ring
  { base := L, linkAxis := e3, txAxis := atv, rxAxis := arv,
    txTilt := θt, rxTilt := θr, rollAngle := φ,
    linkAxis_norm := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; norm_num,
    txAxis_norm := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      change Real.sqrt (|Real.cos θt| ^ 2 + |0| ^ 2 + |Real.sin θt| ^ 2) = 1
      simp only [sq_abs, zero_pow two_ne_zero, add_zero, Real.cos_sq_add_sin_sq, Real.sqrt_one],
    rxAxis_norm := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      change Real.sqrt (|Real.cos θr * Real.cos φ| ^ 2 + |Real.cos θr * Real.sin φ| ^ 2 +
        |Real.sin θr| ^ 2) = 1
      simp only [sq_abs]
      rw [show (Real.cos θr * Real.cos φ) ^ 2 + (Real.cos θr * Real.sin φ) ^ 2 + Real.sin θr ^ 2 =
          1 by linear_combination Real.cos θr ^ 2 * Real.cos_sq_add_sin_sq φ +
            Real.cos_sq_add_sin_sq θr, Real.sqrt_one],
    txTilt_sin := hint, rxTilt_sin := hinr,
    txTilt_cos := by
      rw [broadsideProj, hint, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      change Real.sqrt (|Real.cos θt - Real.sin θt * 0| ^ 2 + |0 - Real.sin θt * 0| ^ 2 +
        |Real.sin θt - Real.sin θt * 1| ^ 2) = Real.cos θt
      simp [Real.sqrt_sq ht],
    rxTilt_cos := by
      rw [broadsideProj, hinr, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      change Real.sqrt (|Real.cos θr * Real.cos φ - Real.sin θr * 0| ^ 2 +
        |Real.cos θr * Real.sin φ - Real.sin θr * 0| ^ 2 +
        |Real.sin θr - Real.sin θr * 1| ^ 2) = Real.cos θr
      simp only [mul_zero, sub_zero, mul_one, sub_self, sq_abs, zero_pow two_ne_zero, add_zero]
      rw [show (Real.cos θr * Real.cos φ) ^ 2 + (Real.cos θr * Real.sin φ) ^ 2 = Real.cos θr ^ 2
        by linear_combination Real.cos θr ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hr],
    roll_cos := by
      rw [broadsideProj, broadsideProj, hint, hinr, PiLp.inner_apply, Fin.sum_univ_three]
      change (Real.cos θr * Real.cos φ - Real.sin θr * 0) * (Real.cos θt - Real.sin θt * 0) +
        (Real.cos θr * Real.sin φ - Real.sin θr * 0) * (0 - Real.sin θt * 0) +
        (Real.sin θr - Real.sin θr * 1) * (Real.sin θt - Real.sin θt * 1) = _; ring }

@[simp] theorem ofAngles_base (L : LinearApertureLink) (θt θr φ : ℝ) (ht hr) :
    (ofAngles L θt θr φ ht hr).base = L := rfl
@[simp] theorem ofAngles_txTilt (L : LinearApertureLink) (θt θr φ : ℝ) (ht hr) :
    (ofAngles L θt θr φ ht hr).txTilt = θt := rfl
@[simp] theorem ofAngles_rxTilt (L : LinearApertureLink) (θt θr φ : ℝ) (ht hr) :
    (ofAngles L θt θr φ ht hr).rxTilt = θr := rfl
@[simp] theorem ofAngles_rollAngle (L : LinearApertureLink) (θt θr φ : ℝ) (ht hr) :
    (ofAngles L θt θr φ ht hr).rollAngle = φ := rfl

end TiltedApertureLink

/-- 3D Euclidean position $x \hat{\mathbf{a}}_{\mathrm{t}}$ of a transmit element. -/
def tiltedTxPos (T : TiltedApertureLink) (x : ℝ) : EuclideanSpace ℝ (Fin 3) := x • T.txAxis

/-- 3D Euclidean position $D \hat{\mathbf{z}} + y \hat{\mathbf{a}}_{\mathrm{r}}$ of a receive
element. -/
def tiltedRxPos (T : TiltedApertureLink) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  T.base.distance • T.linkAxis + y • T.rxAxis

/-- Exact 3D Euclidean element-to-element path length $d(x, y)$ on a tilted link. -/
def tiltedPathLength (T : TiltedApertureLink) (x y : ℝ) : ℝ :=
  dist (tiltedTxPos T x) (tiltedRxPos T y)

/-- Exact transverse law of cosines (`eq:lawcos`, `main.tex:1251-1255`). -/
theorem norm_tiltedTransverse_sq_eq (T : TiltedApertureLink) (x y : ℝ) :
    ‖x • broadsideProj T.linkAxis T.txAxis - y • broadsideProj T.linkAxis T.rxAxis‖ ^ 2 =
      (x * Real.cos T.txTilt) ^ 2 + (y * Real.cos T.rxTilt) ^ 2 -
        2 * (x * Real.cos T.txTilt) * (y * Real.cos T.rxTilt) * Real.cos T.rollAngle := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, T.txTilt_cos,
    T.rxTilt_cos, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, T.roll_cos]
  simp only [starRingEnd_apply, star_trivial]; ring

/-- Exact 3D element-separation identity (`eq:lawcos`, `main.tex:1248-1255`). -/
theorem tiltedPathLength_sq_eq (T : TiltedApertureLink) (x y : ℝ) :
    tiltedPathLength T x y ^ 2 =
      (T.base.distance + (y * Real.sin T.rxTilt - x * Real.sin T.txTilt)) ^ 2 +
        ((x * Real.cos T.txTilt) ^ 2 + (y * Real.cos T.rxTilt) ^ 2 -
          2 * (x * Real.cos T.txTilt) * (y * Real.cos T.rxTilt) * Real.cos T.rollAngle) := by
  rw [tiltedPathLength, dist_comm, dist_eq_norm, tiltedRxPos, tiltedTxPos]
  set pt := broadsideProj T.linkAxis T.txAxis; set pr := broadsideProj T.linkAxis T.rxAxis
  have htx : T.txAxis = Real.sin T.txTilt • T.linkAxis + pt := by
    rw [show pt = T.txAxis - Real.sin T.txTilt • T.linkAxis by
      dsimp only [pt]; rw [broadsideProj, T.txTilt_sin]]; abel
  have hrx : T.rxAxis = Real.sin T.rxTilt • T.linkAxis + pr := by
    rw [show pr = T.rxAxis - Real.sin T.rxTilt • T.linkAxis by
      dsimp only [pr]; rw [broadsideProj, T.rxTilt_sin]]; abel
  have hdecomp : T.base.distance • T.linkAxis + y • T.rxAxis - x • T.txAxis =
      (T.base.distance + (y * Real.sin T.rxTilt - x * Real.sin T.txTilt)) • T.linkAxis +
        (y • pr - x • pt) := by
    conv_lhs => rw [hrx, htx]
    simp only [smul_add, smul_smul, add_smul, sub_smul]; abel
  have horth : inner ℝ T.linkAxis (y • pr - x • pt) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right,
      inner_broadsideProj_left T.linkAxis_norm, inner_broadsideProj_left T.linkAxis_norm]; ring
  rw [hdecomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, T.linkAxis_norm, mul_one, sq_abs,
    inner_smul_left, horth, mul_zero, mul_zero, add_zero, norm_sub_rev, norm_tiltedTransverse_sq_eq]

/-- Elementary third-order (coma) paraxial remainder bound (`eq:offb-exp`). -/
theorem abs_sqrt_add_sq_add_sq_sub_paraxial_le {D a c aTilde cPlus : ℝ}
    (hD : 0 < D) (ha : |a| ≤ aTilde) (haD : aTilde < D) (hc : |c| ≤ cPlus) :
    |Real.sqrt ((D + a) ^ 2 + c ^ 2) - (D + a + c ^ 2 / (2 * D))| ≤
      cPlus ^ 2 * aTilde / (2 * D * (D - aTilde)) + cPlus ^ 4 / (8 * (D - aTilde) ^ 3) := by
  have ha_ge : D - aTilde ≤ D + a := by linarith [(abs_le.mp ha).1]
  have hDa_pos : 0 < D - aTilde := sub_pos.mpr haD
  have hDadd_pos : 0 < D + a := hDa_pos.trans_le ha_ge
  have haTilde_nn : 0 ≤ aTilde := (abs_nonneg a).trans ha
  have hcPlus_nn : 0 ≤ cPlus := (abs_nonneg c).trans hc
  have hc2_le : c ^ 2 ≤ cPlus ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hc4_le : c ^ 4 ≤ cPlus ^ 4 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, show cPlus ^ 4 = (cPlus ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg c) hc2_le 2
  have h1 : |Real.sqrt ((D + a) ^ 2 + c ^ 2) - (D + a + c ^ 2 / (2 * (D + a)))| ≤
      cPlus ^ 4 / (8 * (D - aTilde) ^ 3) :=
    (abs_sqrt_sq_add_sq_sub_quad_le hDadd_pos c).trans <|
      div_le_div₀ (by positivity) hc4_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDa_pos.le ha_ge 3) (by norm_num))
  have h2 : |c ^ 2 / (2 * (D + a)) - c ^ 2 / (2 * D)| ≤
      cPlus ^ 2 * aTilde / (2 * D * (D - aTilde)) := by
    rw [show c ^ 2 / (2 * (D + a)) - c ^ 2 / (2 * D) = -(c ^ 2 * a) / (2 * D * (D + a)) by
        field_simp [hD.ne', hDadd_pos.ne']; ring,
      abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg c),
      abs_of_pos (mul_pos (mul_pos two_pos hD) hDadd_pos)]
    exact div_le_div₀ (by positivity) (mul_le_mul hc2_le ha (abs_nonneg a) (sq_nonneg cPlus))
      (by positivity) (mul_le_mul_of_nonneg_left ha_ge (by positivity))
  rw [show Real.sqrt ((D + a) ^ 2 + c ^ 2) - (D + a + c ^ 2 / (2 * D)) =
    (Real.sqrt ((D + a) ^ 2 + c ^ 2) - (D + a + c ^ 2 / (2 * (D + a)))) +
      (c ^ 2 / (2 * (D + a)) - c ^ 2 / (2 * D)) by ring]
  linarith [abs_add_le (Real.sqrt ((D + a) ^ 2 + c ^ 2) - (D + a + c ^ 2 / (2 * (D + a))))
    (c ^ 2 / (2 * (D + a)) - c ^ 2 / (2 * D))]

/-- Third-order (coma) paraxial path-length remainder bound on a 3D tilted link (`eq:offb-exp`,
`supplementary.tex:474-486`). -/
theorem abs_tiltedPathLength_sub_paraxial_le (T : TiltedApertureLink) {x y : ℝ}
    (hx : x ∈ Icc (-T.base.txApertureLen / 2) (T.base.txApertureLen / 2))
    (hy : y ∈ Icc (-T.base.rxApertureLen / 2) (T.base.rxApertureLen / 2))
    (hcoma : (T.base.txApertureLen * |Real.sin T.txTilt| +
        T.base.rxApertureLen * |Real.sin T.rxTilt|) / 2 < T.base.distance) :
    let a := y * Real.sin T.rxTilt - x * Real.sin T.txTilt
    let cSq := (x * Real.cos T.txTilt) ^ 2 + (y * Real.cos T.rxTilt) ^ 2 -
      2 * (x * Real.cos T.txTilt) * (y * Real.cos T.rxTilt) * Real.cos T.rollAngle
    let aTilde := (T.base.txApertureLen * |Real.sin T.txTilt| +
      T.base.rxApertureLen * |Real.sin T.rxTilt|) / 2
    let cPlus := (T.base.txApertureLen * Real.cos T.txTilt +
      T.base.rxApertureLen * Real.cos T.rxTilt) / 2
    |tiltedPathLength T x y - (T.base.distance + a + cSq / (2 * T.base.distance))| ≤
      cPlus ^ 2 * aTilde / (2 * T.base.distance * (T.base.distance - aTilde)) +
        cPlus ^ 4 / (8 * (T.base.distance - aTilde) ^ 3) := by
  intro a cSq aTilde cPlus
  set c := ‖x • broadsideProj T.linkAxis T.txAxis - y • broadsideProj T.linkAxis T.rxAxis‖
  have hc_sq : c ^ 2 = cSq := norm_tiltedTransverse_sq_eq T x y
  have hd_eq : tiltedPathLength T x y = Real.sqrt ((T.base.distance + a) ^ 2 + c ^ 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ tiltedPathLength T x y from dist_nonneg),
      tiltedPathLength_sq_eq, hc_sq]
  have hx_abs : |x| ≤ T.base.txApertureLen / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy_abs : |y| ≤ T.base.rxApertureLen / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have ha_le : |a| ≤ aTilde := by
    have h0 : |a| ≤ |y| * |Real.sin T.rxTilt| + |x| * |Real.sin T.txTilt| := by
      dsimp only [a]; rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    exact (h0.trans (add_le_add (mul_le_mul_of_nonneg_right hy_abs (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)))).trans_eq (by dsimp only [aTilde]; ring)
  have hc_le : |c| ≤ cPlus := by
    rw [abs_of_nonneg (norm_nonneg _)]
    refine ((norm_sub_le _ _).trans_eq ?_).trans <| (add_le_add
      (mul_le_mul_of_nonneg_right hx_abs (T.txTilt_cos ▸ norm_nonneg _))
      (mul_le_mul_of_nonneg_right hy_abs (T.rxTilt_cos ▸ norm_nonneg _))).trans_eq
        (by dsimp [cPlus]; ring)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, T.txTilt_cos, T.rxTilt_cos]
  rw [hd_eq, ← hc_sq]
  exact abs_sqrt_add_sq_add_sq_sub_paraxial_le T.base.distance_pos ha_le hcoma hc_le

/-- Effective boresight `LinearApertureLink` with projected aperture lengths
`L_t cos θ_t`, `L_r cos θ_r`. -/
def projectedLink (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) : LinearApertureLink where
  txApertureLen := T.base.txApertureLen * Real.cos T.txTilt
  rxApertureLen := T.base.rxApertureLen * Real.cos T.rxTilt
  distance := T.base.distance; wavelength := T.base.wavelength
  txApertureLen_pos := mul_pos T.base.txApertureLen_pos ht
  rxApertureLen_pos := mul_pos T.base.rxApertureLen_pos hr
  distance_pos := T.base.distance_pos; wavelength_pos := T.base.wavelength_pos

theorem fresnelNumber_projectedLink (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) :
    fresnelNumber (projectedLink T ht hr) =
      fresnelNumber T.base * Real.cos T.txTilt * Real.cos T.rxTilt := by
  rw [fresnelNumber_def, fresnelNumber_def]; dsimp only [projectedLink]; ring

theorem apertureRatio_projectedLink (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) :
    apertureRatio (projectedLink T ht hr) =
      apertureRatio T.base * (Real.cos T.rxTilt / Real.cos T.txTilt) := by
  rw [apertureRatio_def, apertureRatio_def]; dsimp only [projectedLink]
  field_simp [T.base.txApertureLen_ne_zero, ht.ne']

/-- Exact projected-coordinate phase reduction of the rolled focusing kernel (`eq:twistkernels`). -/
theorem rolledFocusing_phase_eq (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) (u v : ℝ) :
    let Lp := projectedLink T ht hr
    wavenumber T.base * Real.cos T.rollAngle * (u * Lp.txApertureLen) * (v * Lp.rxApertureLen) /
        T.base.distance =
      residualPhase (fresnelNumber Lp * Real.cos T.rollAngle) 0 0 u v := by
  intro Lp; rw [residualPhase_def, wavenumber_def, fresnelNumber_def]
  dsimp only [Lp, projectedLink]; field_simp [T.base.wavelength_ne_zero, T.base.distance_ne_zero]
  ring

/-- Exact projected-coordinate phase reduction of the rolled steering kernel (`eq:twistkernels`). -/
theorem rolledSteering_phase_eq (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) (u v : ℝ) :
    let Lp := projectedLink T ht hr; let xT := u * Lp.txApertureLen; let yT := v * Lp.rxApertureLen;
    -(wavenumber T.base * (xT ^ 2 + yT ^ 2 - 2 * Real.cos T.rollAngle * xT * yT) /
        (2 * T.base.distance)) =
      residualPhase (fresnelNumber Lp * Real.cos T.rollAngle)
        (-Real.pi * txFresnelNumber Lp) (-Real.pi * rxFresnelNumber Lp) u v := by
  intro Lp xT yT
  rw [residualPhase_def, wavenumber_def, fresnelNumber_def, txFresnelNumber_def,
    rxFresnelNumber_def]
  dsimp only [xT, yT, Lp, projectedLink]
  field_simp [T.base.wavelength_ne_zero, T.base.distance_ne_zero]; ring

/-- Continuous-aperture rolled focusing gain (`eq:twistkernels`). -/
def rolledFocusingGain (NFe φ : ℝ) : ℝ := continuousGain (NFe * Real.cos φ) 0 0 0 0

theorem rolledFocusingGain_eq_focusingGain (NFe φ : ℝ) :
    rolledFocusingGain NFe φ = focusingGain (NFe * Real.cos φ) :=
  continuousGain_focusing_eq (NFe * Real.cos φ)

/-- Continuous-aperture rolled steering gain (`eq:twistkernels`). -/
def rolledSteeringGain (NtEff NrEff NFe φ : ℝ) : ℝ :=
  continuousGain (NFe * Real.cos φ) (-Real.pi * NtEff) (-Real.pi * NrEff) 0 0

/-- Continuous-aperture rolled gain at curvatures `(A, B)` (`prop:roll`(c)). -/
def rolledConfocalGain (NFe A B φ : ℝ) : ℝ := continuousGain (NFe * Real.cos φ) A B 0 0

/-! ### Part 2: Corollary 2 — Covariance Under Coplanar Tilt (`cor:rotations`) -/

@[simp] theorem rolledFocusingGain_zero (NFe : ℝ) :
    rolledFocusingGain NFe 0 = focusingGain NFe := by
  rw [rolledFocusingGain_eq_focusingGain, Real.cos_zero, mul_one]

theorem rolledSteeringGain_projected_zero (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) :
    let Lp := projectedLink T ht hr
    rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) (fresnelNumber Lp) 0 =
      steeringGain (fresnelNumber Lp) (apertureRatio Lp) := by
  intro Lp; rw [rolledSteeringGain, Real.cos_zero, mul_one]; exact continuousGain_steering_eq Lp

/-- Corollary 2 (`cor:rotations`, `eq:angmap`, `main.tex:1277-1293`): at zero roll (`φ = 0`),
tilt rescales `(NF, ρ) ↦ (NF cos θt cos θr, ρ cos θr / cos θt)` and Theorems 1–4 and Corollary 1
transfer verbatim to `projectedLink T`. -/
theorem corollary_rotations (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt) (hφ : T.rollAngle = 0) :
    let Lp := projectedLink T ht hr; let NFe := fresnelNumber Lp; let ρEff := apertureRatio Lp
    NFe = fresnelNumber T.base * Real.cos T.txTilt * Real.cos T.rxTilt ∧
    ρEff = apertureRatio T.base * (Real.cos T.rxTilt / Real.cos T.txTilt) ∧
    rolledFocusingGain NFe T.rollAngle = focusingGain NFe ∧
    rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe T.rollAngle =
      steeringGain NFe ρEff ∧
    rolledConfocalGain NFe (curvatureA Lp (confocalTxDist Lp))
      (curvatureB Lp (confocalRxDist Lp)) T.rollAngle = confocusingGain NFe ∧
    rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe T.rollAngle =
      rolledConfocalGain NFe (curvatureA Lp (Lp.distance / 2))
        (curvatureB Lp (Lp.distance / 2)) T.rollAngle ∧
    (ρEff ≤ 1 →
      (crossoverNF ρEff / (Real.cos T.txTilt * Real.cos T.rxTilt) < fresnelNumber T.base →
        rolledFocusingGain NFe T.rollAngle <
          rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe T.rollAngle) ∧
      (fresnelNumber T.base = crossoverNF ρEff / (Real.cos T.txTilt * Real.cos T.rxTilt) →
        rolledFocusingGain NFe T.rollAngle =
          rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe T.rollAngle)) := by
  intro Lp NFe ρEff
  have hNFe := fresnelNumber_projectedLink T ht hr
  have hfoc : rolledFocusingGain NFe T.rollAngle = focusingGain NFe := by
    rw [hφ, rolledFocusingGain_zero]
  have hst : rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe T.rollAngle =
      steeringGain NFe ρEff := by rw [hφ]; exact rolledSteeringGain_projected_zero T ht hr
  refine ⟨hNFe, apertureRatio_projectedLink T ht hr, hfoc, hst,
    by rw [hφ, rolledConfocalGain, Real.cos_zero, mul_one]; exact confocusingGain_confocal Lp,
    by rw [hφ, rolledSteeringGain, rolledConfocalGain, Real.cos_zero, mul_one]
       exact theorem_landscape_part_d Lp, fun hρ1 ↦ ?_⟩
  have hc_pos : 0 < Real.cos T.txTilt * Real.cos T.rxTilt := mul_pos ht hr
  refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · rw [hfoc, hst]
    exact (corollary_map_part_a (apertureRatio_pos Lp) hρ1).2.2.2 NFe
      (by rw [show NFe = _ from hNFe, mul_assoc]; exact (div_lt_iff₀ hc_pos).mp hgt)
  · rw [hfoc, hst, show NFe = crossoverNF ρEff by
      rw [show NFe = _ from hNFe, heq, mul_assoc, div_mul_cancel₀ _ hc_pos.ne']]
    exact focusingGain_crossoverNF_eq (apertureRatio_pos Lp) hρ1

/-- Equal projected-aperture crossover rescaling (`cor:rotations`, `main.tex:1289-1290`). -/
theorem corollary_rotations_crossover_equal_projected (T : TiltedApertureLink)
    (ht : 0 < Real.cos T.txTilt) (hr : 0 < Real.cos T.rxTilt)
    (heq : T.base.txApertureLen * Real.cos T.txTilt = T.base.rxApertureLen * Real.cos T.rxTilt) :
    let Lp := projectedLink T ht hr; let NFe := fresnelNumber Lp
    apertureRatio Lp = 1 ∧
    (fresnelNumber T.base = crossoverNF 1 / (Real.cos T.txTilt * Real.cos T.rxTilt) ↔
      NFe = crossoverNF 1) ∧
    (crossoverNF 1 / (Real.cos T.txTilt * Real.cos T.rxTilt) < fresnelNumber T.base →
      rolledFocusingGain NFe 0 <
        rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe 0) ∧
    (fresnelNumber T.base = crossoverNF 1 / (Real.cos T.txTilt * Real.cos T.rxTilt) →
      rolledFocusingGain NFe 0 =
        rolledSteeringGain (txFresnelNumber Lp) (rxFresnelNumber Lp) NFe 0) := by
  intro Lp NFe
  have hρ1 : apertureRatio Lp = 1 := by
    rw [apertureRatio_def]; dsimp only [Lp, projectedLink]
    rw [← heq, div_self (mul_pos T.base.txApertureLen_pos ht).ne']
  have hc_pos : 0 < Real.cos T.txTilt * Real.cos T.rxTilt := mul_pos ht hr
  have hNFe : NFe = fresnelNumber T.base * (Real.cos T.txTilt * Real.cos T.rxTilt) := by
    dsimp only [NFe, Lp]; rw [fresnelNumber_projectedLink T ht hr, mul_assoc]
  have hiff : fresnelNumber T.base = crossoverNF 1 / (Real.cos T.txTilt * Real.cos T.rxTilt) ↔
      NFe = crossoverNF 1 := by rw [hNFe, eq_div_iff hc_pos.ne']
  refine ⟨hρ1, hiff, fun hgt ↦ ?_, fun hEq ↦ ?_⟩
  · rw [rolledFocusingGain_zero, rolledSteeringGain_projected_zero T ht hr, hρ1]
    exact (corollary_map_part_a zero_lt_one le_rfl).2.2.2 NFe
      (by rw [hNFe]; exact (div_lt_iff₀ hc_pos).mp hgt)
  · rw [rolledFocusingGain_zero, rolledSteeringGain_projected_zero T ht hr, hρ1]
    change focusingGain NFe = steeringGain NFe 1
    rw [hiff.mp hEq]; exact focusingGain_crossoverNF_eq zero_lt_one le_rfl

/-! ### Part 3: Proposition 2 — Roll (`prop:roll`) -/

/-- Proposition 2(a) discriminant (`eq:twistdisc`, `supplementary.tex:528-534`). -/
theorem omegaDet_rolled_steering {NtEff NrEff NFe : ℝ} (hNF : NFe ^ 2 = NtEff * NrEff) (φ : ℝ) :
    omegaDet (NFe * Real.cos φ) (-Real.pi * NtEff) (-Real.pi * NrEff) =
      Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2 := by
  rw [omegaDet_def]
  linear_combination -Real.pi ^ 2 * hNF - Real.pi ^ 2 * NFe ^ 2 * Real.sin_sq_add_cos_sq φ

theorem omegaDet_rolled_steering_param {ρ : ℝ} (hρ : ρ ≠ 0) (NFe φ : ℝ) :
    omegaDet (NFe * Real.cos φ) (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) =
      Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2 :=
  omegaDet_rolled_steering (by field_simp [hρ]) φ

private lemma exists_rolledSteering_eigs {ρ φ : ℝ} (hρ : 0 < ρ) (hsin : 0 < Real.sin φ) :
    ∃ μ₁ μ₂ : ℝ, 0 < min |μ₁| |μ₂| ∧ -Real.pi * (1 / ρ) + -Real.pi * ρ = μ₁ + μ₂ ∧
      Real.pi ^ 2 * Real.sin φ ^ 2 = μ₁ * μ₂ := by
  set tr₀ : ℝ := -Real.pi * (1 / ρ + ρ); set det₀ : ℝ := Real.pi ^ 2 * Real.sin φ ^ 2
  have hdisc_nn : 0 ≤ tr₀ ^ 2 - 4 * det₀ := by
    rw [show tr₀ ^ 2 - 4 * det₀ = Real.pi ^ 2 * ((1 / ρ - ρ) ^ 2 + 4 * Real.cos φ ^ 2) by
      dsimp only [tr₀, det₀]
      rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
      field_simp [hρ.ne']; ring]; positivity
  set s := Real.sqrt (tr₀ ^ 2 - 4 * det₀); set μ₁ := (tr₀ - s) / 2; set μ₂ := (tr₀ + s) / 2
  have hprod : μ₁ * μ₂ = det₀ := by
    dsimp only [μ₁, μ₂, s]; linear_combination -(Real.sq_sqrt hdisc_nn) / 4
  have hdet_pos : 0 < det₀ := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hsin)
  exact ⟨μ₁, μ₂, lt_min (abs_pos.mpr fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith)
      (abs_pos.mpr fun h0 ↦ by rw [h0, mul_zero] at hprod; linarith),
    by dsimp only [μ₁, μ₂, tr₀]; ring, hprod.symm⟩

/-- Exact inverse-square asymptotic of rolled steering gain (Proposition 2(a), via Lemma 1(i)):
`NFe ^ 2 * rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ → (sin φ ^ 2)⁻¹` as `NFe → ∞`. -/
theorem tendsto_sq_mul_rolledSteeringGain_atTop {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioc 0 (Real.pi / 2)) :
    Tendsto (fun NFe : ℝ ↦ NFe ^ 2 * rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ)
      atTop (𝓝 ((Real.sin φ ^ 2)⁻¹)) := by
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans_lt (half_lt_self Real.pi_pos))
  obtain ⟨μ₁, μ₂, hm₀, htr₀, hdet₀⟩ := exists_rolledSteering_eigs hρ hsin_pos
  set m₀ := min |μ₁| |μ₂|; set c := Real.pi ^ 2 * Real.sin φ ^ 2
  have hc_pos : 0 < c := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hsin_pos)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, _, hM⟩ :=
    exists_threshold_abs_omegaDet_mul_continuousGain_sub_pi_sq_lt (ε * c) (mul_pos hε hc_pos)
  refine ⟨max 1 (M / m₀), fun NFe hNFe ↦ ?_⟩
  have hNFe_pos : 0 < NFe := zero_lt_one.trans_le ((le_max_left _ _).trans hNFe)
  have hbd := hM (NFe * Real.cos φ) (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ))
    (NFe * μ₁) (NFe * μ₂) (by linear_combination NFe * htr₀)
    (by rw [omegaDet_rolled_steering_param hρ.ne']; linear_combination NFe ^ 2 * hdet₀)
    (by rw [abs_mul, abs_mul, abs_of_pos hNFe_pos, ← mul_min_of_nonneg _ _ hNFe_pos.le]
        exact (div_le_iff₀ hm₀).mp ((le_max_right _ _).trans hNFe))
  rw [omegaDet_rolled_steering_param hρ.ne', abs_of_pos (by positivity : 0 <
    Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2)] at hbd
  rw [Real.dist_eq, rolledSteeringGain,
    show NFe ^ 2 * continuousGain (NFe * Real.cos φ) (-Real.pi * (NFe / ρ))
          (-Real.pi * (NFe * ρ)) 0 0 - (Real.sin φ ^ 2)⁻¹ =
        (Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2 * continuousGain (NFe * Real.cos φ)
          (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) 0 0 - Real.pi ^ 2) / c by
      dsimp only [c]; field_simp [Real.pi_pos.ne', hsin_pos.ne'],
    abs_div, abs_of_pos hc_pos, div_lt_iff₀ hc_pos]
  exact hbd

/-- Proposition 2(a) asymptotic `Θ(NFe⁻²)` bounds for rolled steering gain. -/
theorem rolledSteeringGain_asymptotic_bounds {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioc 0 (Real.pi / 2)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ NFe : ℝ in atTop,
      c₁ / NFe ^ 2 ≤ rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ ∧
        rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ ≤ c₂ / NFe ^ 2 := by
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans_lt (half_lt_self Real.pi_pos))
  set L := (Real.sin φ ^ 2)⁻¹; have hL : 0 < L := inv_pos.mpr (sq_pos_of_pos hsin_pos)
  refine ⟨L / 2, half_pos hL, 2 * L, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_sq_mul_rolledSteeringGain_atTop hρ hφ).eventually
      (Ioo_mem_nhds (half_lt_self hL) (lt_two_mul_self hL))] with NFe hNFe hmem
  exact ⟨(div_le_iff₀ (sq_pos_of_pos hNFe)).mpr (by linarith [hmem.1]),
    (le_div_iff₀ (sq_pos_of_pos hNFe)).mpr (by linarith [hmem.2])⟩

/-- Explicit off-ridge `softO(NFe⁻²)` upper bound for rolled steering gain
(`supplementary.tex:535-544`). -/
theorem rolledSteeringGain_offRidge_le {ρ φ NFe : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) (hNFe : 0 < NFe) :
    rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ ≤
      (4 / (Real.sqrt Real.pi * NFe * Real.sin φ) +
        (4 / (Real.pi * NFe * Real.cos φ)) *
          (1 + max 0 (Real.log (3 * Real.pi * (NFe * Real.cos φ) /
            (2 * Real.sqrt (Real.pi * (NFe / ρ))))))) ^ 2 := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_trans hφ.2 (half_lt_self Real.pi_pos))
  have hdet_eq := omegaDet_rolled_steering_param hρ.ne' NFe φ
  have hbd := continuousGain_offRidge_le_of_A_ne_zero (mul_pos hNFe hcos)
    (mul_ne_zero (neg_ne_zero.mpr Real.pi_pos.ne') (div_pos hNFe hρ).ne')
    (by rw [hdet_eq]; positivity) 0 0
  rw [rolledSteeringGain]; refine hbd.trans_eq ?_
  rw [show |-Real.pi * (NFe / ρ)| = Real.pi * (NFe / ρ) by
        rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (div_pos hNFe hρ)],
      show Real.sqrt |omegaDet (NFe * Real.cos φ) (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ))| =
          Real.pi * NFe * Real.sin φ by
        rw [hdet_eq, abs_of_pos (by positivity : 0 < Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2),
          show Real.pi ^ 2 * NFe ^ 2 * Real.sin φ ^ 2 = (Real.pi * NFe * Real.sin φ) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]]
  congr 1; congr 1
  · nth_rw 2 [← Real.mul_self_sqrt Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hNFe.ne', hsin.ne']
  · ring

/-- Proposition 2(b) monotonicity: `φ ↦ rolledFocusingGain NFe φ` is strictly increasing on
`[0, π / 2]`. -/
theorem strictMonoOn_rolledFocusingGain {NFe : ℝ} (hNFe : 0 < NFe) :
    StrictMonoOn (rolledFocusingGain NFe) (Icc 0 (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rw [rolledFocusingGain_eq_focusingGain, rolledFocusingGain_eq_focusingGain]
  have hcos_lt : Real.cos φ₂ < Real.cos φ₁ :=
    Real.strictAntiOn_cos ⟨hφ₁.1, hφ₁.2.trans (half_le_self Real.pi_pos.le)⟩
      ⟨hφ₂.1, hφ₂.2.trans (half_le_self Real.pi_pos.le)⟩ hlt
  have hcos2_nn : 0 ≤ Real.cos φ₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ₂.1, Real.pi_pos], hφ₂.2⟩
  exact strictAntiOn_focusingGain (mul_nonneg hNFe.le hcos2_nn)
    (mul_nonneg hNFe.le (hcos2_nn.trans hcos_lt.le)) (mul_lt_mul_of_pos_left hcos_lt hNFe)

@[simp] theorem rolledFocusingGain_pi_div_two (NFe : ℝ) :
    rolledFocusingGain NFe (Real.pi / 2) = 1 := by
  rw [rolledFocusingGain_eq_focusingGain, Real.cos_pi_div_two, mul_zero, focusingGain_zero]

theorem tendsto_rolledFocusingGain_pi_div_two (NFe : ℝ) :
    Tendsto (rolledFocusingGain NFe) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hmul : Tendsto (fun φ : ℝ ↦ NFe * Real.cos φ) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    simpa [Real.cos_pi_div_two] using
      ((Real.continuous_cos.tendsto (Real.pi / 2)).const_mul NFe).mono_left nhdsWithin_le_nhds
  exact (tendsto_focusingGain_zero.comp hmul).congr fun φ ↦
    (rolledFocusingGain_eq_focusingGain NFe φ).symm

theorem tendsto_sq_mul_rolledFocusingGain_atTop {φ : ℝ} (hφ : φ ∈ Ico 0 (Real.pi / 2)) :
    Tendsto (fun NFe : ℝ ↦ NFe ^ 2 * rolledFocusingGain NFe φ)
      atTop (𝓝 ((Real.cos φ ^ 2)⁻¹)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 * focusingGain x) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        Real.norm_eq_abs _ ▸ abs_focusingGain_mul_sq_sub_one_le hx)
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hcomp := (hlim.comp (tendsto_id.atTop_mul_const hcos)).div_const (Real.cos φ ^ 2)
  rw [one_div] at hcomp
  refine hcomp.congr fun NFe ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [rolledFocusingGain_eq_focusingGain, mul_pow]; field_simp [hcos.ne']

/-- Exact asymptotic ratio of rolled focusing gain to rolled steering gain (Proposition 2(b),
repaired): `rolledFocusingGain / rolledSteeringGain → tan² φ` as `NFe → ∞`. -/
theorem tendsto_rolledFocusing_div_rolledSteering {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    Tendsto (fun NFe : ℝ ↦
        rolledFocusingGain NFe φ / rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ)
      atTop (𝓝 (Real.tan φ ^ 2)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_trans hφ.2 (half_lt_self Real.pi_pos))
  have hdiv := (tendsto_sq_mul_rolledFocusingGain_atTop ⟨hφ.1.le, hφ.2⟩).div
    (tendsto_sq_mul_rolledSteeringGain_atTop hρ ⟨hφ.1, hφ.2.le⟩)
    (inv_ne_zero (sq_pos_of_pos hsin).ne')
  rw [show (Real.cos φ ^ 2)⁻¹ / (Real.sin φ ^ 2)⁻¹ = Real.tan φ ^ 2 by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos.ne', hsin.ne']] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun NFe (hNFe : 0 < NFe) ↦ ?_)
  change (NFe ^ 2 * rolledFocusingGain NFe φ) /
      (NFe ^ 2 * rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ) = _
  exact mul_div_mul_left _ _ (sq_pos_of_pos hNFe).ne'

/-- Sharp repaired dominance threshold of Proposition 2(b) above `π / 4`. -/
theorem rolledSteeringGain_lt_rolledFocusingGain_eventually {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo (Real.pi / 4) (Real.pi / 2)) :
    ∀ᶠ NFe : ℝ in atTop,
      rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ < rolledFocusingGain NFe φ := by
  have hφ0 : φ ∈ Ioo 0 (Real.pi / 2) := ⟨(by positivity : (0 : ℝ) < Real.pi / 4).trans hφ.1, hφ.2⟩
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0.1 (lt_trans hφ0.2 (half_lt_self Real.pi_pos))
  have htan_gt : 1 < Real.tan φ := Real.tan_pi_div_four ▸ Real.strictMonoOn_tan
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [hφ0.1, Real.pi_pos], hφ.2⟩ hφ.1
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_sq_mul_rolledSteeringGain_atTop hρ ⟨hφ0.1, hφ0.2.le⟩).eventually
      (lt_mem_nhds (inv_pos.mpr (sq_pos_of_pos hsin))),
    (tendsto_rolledFocusing_div_rolledSteering hρ hφ0).eventually
      (lt_mem_nhds (by nlinarith : 1 < Real.tan φ ^ 2))]
    with NFe _ hst_pos hratio
  exact (one_lt_div (pos_of_mul_pos_right hst_pos (sq_nonneg NFe))).mp hratio

/-- Sharp repaired converse of Proposition 2(b) below `π / 4`. -/
theorem rolledFocusingGain_lt_rolledSteeringGain_eventually {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (Real.pi / 4)) :
    ∀ᶠ NFe : ℝ in atTop,
      rolledFocusingGain NFe φ < rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ := by
  have hφ0 : φ ∈ Ioo 0 (Real.pi / 2) := ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0.1 (lt_trans hφ0.2 (half_lt_self Real.pi_pos))
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ0.1, Real.pi_pos], hφ0.2⟩
  have htan_pos : 0 < Real.tan φ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have htan_lt : Real.tan φ < 1 := Real.tan_pi_div_four ▸ Real.strictMonoOn_tan
    ⟨by linarith [hφ0.1, Real.pi_pos], hφ0.2⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ.2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_sq_mul_rolledSteeringGain_atTop hρ ⟨hφ0.1, hφ0.2.le⟩).eventually
      (lt_mem_nhds (inv_pos.mpr (sq_pos_of_pos hsin))),
    (tendsto_rolledFocusing_div_rolledSteering hρ hφ0).eventually
      (gt_mem_nhds (by nlinarith : Real.tan φ ^ 2 < 1))]
    with NFe _ hst_pos hratio
  exact (div_lt_one (pos_of_mul_pos_right hst_pos (sq_nonneg NFe))).mp hratio

private lemma norm_integral_exp_neg_pi_mul_sq_lt_one {a : ℝ} (ha : 0 < a) :
    ‖∫ u in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * ((-Real.pi * a * u ^ 2 : ℝ) : ℂ))‖ <
      1 := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((-Real.pi * a * u ^ 2 : ℝ) : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  set z : ℂ := ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u
  have hle : ‖z‖ ≤ 1 := (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq <|
    by rw [intervalIntegral.integral_congr fun _ _ ↦ Complex.norm_exp_I_mul_ofReal _]; norm_num
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set w : ℂ := star z; have hw_norm : ‖w‖ = 1 := by simp [w, heq]
  have hwz_re : (w * z).re = 1 := by
    rw [show w * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      dsimp only [w]; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow], heq]; simp
  have hre_int : (w * z).re = ∫ u in (-1 / 2 : ℝ)..(1 / 2), (w * f u).re := by
    dsimp only [z]; rw [← intervalIntegral.integral_const_mul, ← Complex.reCLM_apply]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_const.mul hf_cont).intervalIntegrable (-1 / 2) (1 / 2))).symm
  have hex : ∃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), (w * f u).re < 1 := by
    by_cases h0 : (w * f 0).re < 1
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, h0⟩
    · have hw1 : w = 1 := by
        rw [show f 0 = 1 by simp [f], mul_one] at h0
        have hwre : w.re = 1 := le_antisymm ((Complex.re_le_norm w).trans_eq hw_norm) (not_lt.mp h0)
        have hnsq := Complex.normSq_apply w
        rw [Complex.normSq_eq_norm_sq, hw_norm, hwre] at hnsq
        exact Complex.ext hwre (sq_eq_zero_iff.mp (by linarith))
      set u₁ := min (1 / 2 : ℝ) (1 / Real.sqrt (2 * a))
      have hu₁_pos : 0 < u₁ := lt_min (by norm_num) (by positivity)
      have hu₁_sq : a * u₁ ^ 2 ≤ 1 / 2 := by
        have h1 := pow_le_pow_left₀ hu₁_pos.le (min_le_right (1 / 2 : ℝ) _) 2
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
        exact (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq (by field_simp [ha.ne'])
      refine ⟨u₁, ⟨by linarith, min_le_left _ _⟩, ?_⟩
      rw [hw1, one_mul, show (f u₁).re = Real.cos (Real.pi * a * u₁ ^ 2) by
        dsimp only [f]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
          show -Real.pi * a * u₁ ^ 2 = -(Real.pi * a * u₁ ^ 2) by ring, Real.cos_neg],
        ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (Complex.continuous_re.comp (continuous_const.mul hf_cont)).continuousOn continuousOn_const
    (fun u _ ↦ (Complex.re_le_norm _).trans_eq <| by
      change ‖w * f u‖ = 1; rw [norm_mul, hw_norm, one_mul]; exact Complex.norm_exp_I_mul_ofReal _)
    hex
  change (∫ u in (-1 / 2 : ℝ)..(1 / 2), (w * f u).re) < _ at hlt
  rw [← hre_int, hwz_re, intervalIntegral.integral_const, smul_eq_mul] at hlt; norm_num at hlt

/-- At orthogonal roll `φ = π / 2`, focusing strictly dominates steering for ALL `NFe > 0` and ALL
`ρ > 0` (`rolledSteeringGain < 1 = rolledFocusingGain`, no crossover zero). -/
theorem rolledSteeringGain_lt_rolledFocusingGain_pi_div_two {ρ NFe : ℝ} (hρ : 0 < ρ)
    (hNFe : 0 < NFe) :
    rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe (Real.pi / 2) <
      rolledFocusingGain NFe (Real.pi / 2) := by
  rw [rolledFocusingGain_pi_div_two, rolledSteeringGain, Real.cos_pi_div_two, mul_zero,
    continuousGain_def, fieldIntegral_def]
  simp_rw [show ∀ u : ℝ, (∫ v in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((residualPhaseWithOffset 0 (-Real.pi * (NFe / ρ))
          (-Real.pi * (NFe * ρ)) 0 0 u v : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((-Real.pi * (NFe / ρ) * u ^ 2 : ℝ) : ℂ)) *
        ∫ v in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * ((-Real.pi * (NFe * ρ) * v ^ 2 : ℝ) : ℂ)) from fun u ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← Complex.exp_add, residualPhaseWithOffset_zero, residualPhase_def]
    congr 1; push_cast; ring, intervalIntegral.integral_mul_const]
  rw [norm_mul, mul_pow]
  have hs : ∀ {a : ℝ}, 0 < a → ‖∫ u in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((-Real.pi * a * u ^ 2 : ℝ) : ℂ))‖ ^ 2 < 1 := fun ha ↦
    (sq_lt_one_iff_abs_lt_one _).mpr <| by
      rw [abs_of_nonneg (norm_nonneg _)]; exact norm_integral_exp_neg_pi_mul_sq_lt_one ha
  nlinarith [hs (div_pos hNFe hρ), hs (mul_pos hNFe hρ), sq_nonneg ‖∫ v in (-1 / 2 : ℝ)..(1 / 2),
    Complex.exp (Complex.I * ((-Real.pi * (NFe * ρ) * v ^ 2 : ℝ) : ℂ))‖]

private def sqInt (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v

private lemma sqInt_mono_on {f g : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (h : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), f u v ≤ g u v) :
    sqInt f ≤ sqInt g :=
  intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _)
      |>.intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _)
      |>.intervalIntegrable _ _)
    fun u hu ↦ intervalIntegral.integral_mono_on (by norm_num)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) (h u hu)

private lemma abs_sqInt_le {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) {C : ℝ}
    (h : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), |f u v| ≤ C) :
    |sqInt f| ≤ C :=
  (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
    (intervalIntegral.integral_mono_on (by norm_num)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _)
        |>.abs.intervalIntegrable _ _)
      (intervalIntegrable_const (c := C)) fun u hu ↦
        (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
          (intervalIntegral.integral_mono_on (by norm_num)
            ((hf.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable _ _)
            (intervalIntegrable_const (c := C)) (h u hu)).trans_eq (by simp; norm_num)).trans_eq
      (by simp; norm_num)

private lemma abs_sin_sub_self_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx))]
    linarith [Real.sin_ge_sub_cube hx]
  · rw [abs_of_nonpos hx, show Real.sin x - x = (-x) - Real.sin (-x) by rw [Real.sin_neg]; ring,
      abs_of_nonneg (sub_nonneg.mpr (Real.sin_le (neg_nonneg.mpr hx)))]
    linarith [Real.sin_ge_sub_cube (neg_nonneg.mpr hx)]

private lemma cos_le_one_sub_sq_add_pow_four_all (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have hm := h (-x) (neg_nonneg.mpr hx); rw [Real.cos_neg, neg_sq] at hm
      linarith [show (-x) ^ 4 = x ^ 4 by ring]
  intro y hy
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have h0 : f 0 ≤ f y := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop)
    (fun t _ ↦ (by dsimp [f]; fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t :=
        (((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t))).congr_deriv
          (by ring)
      rw [hd.deriv]; linarith [Real.sin_ge_sub_cube ht.le]) self_mem_Ici hy hy
  dsimp only [f] at h0; linarith [Real.cos_zero]

private lemma int_unit_poly (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4) =
      c₀ + c₂ / 12 + c₄ / 80 := by
  have hi : ∀ (c : ℝ) (n : ℕ), IntervalIntegrable (fun u : ℝ ↦ c * u ^ n) volume (-1 / 2) (1 / 2) :=
    fun _ _ ↦ (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun u : ℝ ↦ c₁ * u) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h01 := intervalIntegrable_const (c := c₀).add h1
  rw [intervalIntegral.integral_add ((h01.add (hi c₂ 2)).add (hi c₃ 3)) (hi c₄ 4),
    intervalIntegral.integral_add (h01.add (hi c₂ 2)) (hi c₃ 3),
    intervalIntegral.integral_add h01 (hi c₂ 2),
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, integral_pow]
  norm_num; ring

private lemma rolled_phase_moments (A B C : ℝ) :
    sqInt (fun u v ↦ A * u ^ 2 + B * v ^ 2 + C * u * v) = (A + B) / 12 ∧
    sqInt (fun u v ↦ (A * u ^ 2 + B * v ^ 2 + C * u * v) ^ 2) =
      (A ^ 2 + B ^ 2) / 80 + (2 * A * B + C ^ 2) / 144 := by
  dsimp only [sqInt]; constructor
  · simp_rw [show ∀ u : ℝ, ∫ v in (-1 / 2 : ℝ)..(1 / 2), (A * u ^ 2 + B * v ^ 2 + C * u * v) =
        A * u ^ 2 + B / 12 from fun u ↦ by
      simpa only [zero_mul, add_zero, zero_div] using
        (intervalIntegral.integral_congr fun v _ ↦ by ring : _ = ∫ v in (-1 / 2 : ℝ)..(1 / 2),
          (A * u ^ 2 + C * u * v + B * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4)).trans
          (int_unit_poly (A * u ^ 2) (C * u) B 0 0)]
    simpa only [zero_mul, add_zero, zero_div] using
      (intervalIntegral.integral_congr fun u _ ↦ by ring : _ = ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        (B / 12 + 0 * u + A * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4)).trans
        ((int_unit_poly (B / 12) 0 A 0 0).trans (by ring))
  · simp_rw [show ∀ u : ℝ, ∫ v in (-1 / 2 : ℝ)..(1 / 2), (A * u ^ 2 + B * v ^ 2 + C * u * v) ^ 2 =
        A ^ 2 * u ^ 4 + (2 * A * B + C ^ 2) / 12 * u ^ 2 + B ^ 2 / 80 from fun u ↦
      (intervalIntegral.integral_congr fun v _ ↦ by ring).trans
        ((int_unit_poly (A ^ 2 * u ^ 4) (2 * A * C * u ^ 3) ((2 * A * B + C ^ 2) * u ^ 2)
          (2 * B * C * u) (B ^ 2)).trans (by ring))]
    exact (intervalIntegral.integral_congr fun u _ ↦ by ring).trans
      ((int_unit_poly (B ^ 2 / 80) 0 ((2 * A * B + C ^ 2) / 12) 0 (A ^ 2)).trans (by ring))

private lemma rolled_fieldIntegral_re_im (NF A B : ℝ) :
    (fieldIntegral NF A B 0 0).re = sqInt (fun u v ↦ Real.cos (residualPhase NF A B u v)) ∧
    (fieldIntegral NF A B 0 0).im = sqInt (fun u v ↦ Real.sin (residualPhase NF A B u v)) := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((residualPhase NF A B p.1 p.2 : ℝ) : ℂ)) := by
    simp_rw [residualPhase_def]; fun_prop
  have hin : Continuous fun u ↦ ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((residualPhase NF A B u v : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _
  have hrew : fieldIntegral NF A B 0 0 = ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((residualPhase NF A B u v : ℝ) : ℂ)) := by
    rw [fieldIntegral_def]; simp_rw [residualPhaseWithOffset_zero]
  have hmap : ∀ (L : ℂ →L[ℝ] ℝ) (g : ℝ → ℝ),
      (∀ t : ℝ, L (Complex.exp (Complex.I * (t : ℂ))) = g t) →
      L (fieldIntegral NF A B 0 0) = sqInt (fun u v ↦ g (residualPhase NF A B u v)) :=
    fun L g hg ↦ by
      rw [hrew, ← L.intervalIntegral_comp_comm (hin.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hc : Continuous fun v ↦ Complex.exp (Complex.I * ((residualPhase NF A B u v : ℝ) : ℂ)) :=
        hcont.comp (continuous_const.prodMk continuous_id)
      rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun v _ ↦ hg _
  exact ⟨hmap Complex.reCLM Real.cos fun t ↦ by
      rw [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re],
    hmap Complex.imCLM Real.sin fun t ↦ by
      rw [Complex.imCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]⟩

/-- Small-`NFe` strict dominance of rolled focusing over rolled steering for ALL `ρ > 0` and ALL
roll angles `φ : ℝ` (`Var(Φ_steer) - Var(Φ_foc) = π² NFe² (ρ⁻² + ρ²) / 180 > 0`). -/
theorem rolledSteeringGain_lt_rolledFocusingGain_of_small {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ∃ δ > 0, ∀ NFe ∈ Ioo 0 δ,
      rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ < rolledFocusingGain NFe φ := by
  set S : ℝ := ρ⁻¹ + ρ; set K : ℝ := Real.pi * (S + 2) / 4
  set α : ℝ := Real.pi ^ 2 * (ρ⁻¹ ^ 2 + ρ ^ 2) / 180
  set Q : ℝ := Real.pi ^ 2 * (S ^ 2 / 144 + (ρ⁻¹ ^ 2 + ρ ^ 2) / 180 + Real.cos φ ^ 2 / 36)
  set M : ℝ := K ^ 4 / 10 + Q ^ 2 / 4 + (Real.pi * S / 36) * K ^ 3 + K ^ 6 / 36
  have hS : 0 < S := by positivity
  have hK : 0 < K := by positivity
  have hα : 0 < α := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hM : 0 < M := by positivity
  refine ⟨min (1 / K) (min 1 (Real.sqrt (α / (2 * M)))),
    lt_min (by positivity) (lt_min one_pos (Real.sqrt_pos.mpr (by positivity))), fun NFe hNFe ↦ ?_⟩
  have hNFe_pos : 0 < NFe := hNFe.1
  have hNFe_le1 : NFe ≤ 1 := (hNFe.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hKN_le1 : K * NFe ≤ 1 := (mul_le_mul_of_nonneg_left
    (hNFe.2.le.trans (min_le_left _ _)) hK.le).trans_eq (mul_one_div_cancel hK.ne')
  have hM_lt : M * NFe ^ 4 < α * NFe ^ 2 := by
    have hsq := pow_lt_pow_left₀
      (hNFe.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hNFe_pos.le two_ne_zero
    rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity : 0 < 2 * M)] at hsq
    nlinarith [sq_pos_of_pos hNFe_pos]
  let Φ : ℝ → ℝ → ℝ := fun u v ↦
    residualPhase (NFe * Real.cos φ) (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) u v
  have hΦ_cont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2 := by
    dsimp [Φ]; simp_rw [residualPhase_def]; fun_prop
  have hΦ_bound : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |Φ u v| ≤ K * NFe := fun u hu v hv ↦ by
    have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
    have hu2 : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
    have hv2 : v ^ 2 ≤ 1 / 4 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
    have huv : |u * v| ≤ 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
    dsimp only [Φ]; rw [residualPhase_def]
    have htri := (abs_add_le (-Real.pi * (NFe / ρ) * u ^ 2 + -Real.pi * (NFe * ρ) * v ^ 2)
      (2 * Real.pi * (NFe * Real.cos φ) * u * v)).trans (add_le_add_left (abs_add_le _ _) _)
    have ht1 : |-Real.pi * (NFe / ρ) * u ^ 2| ≤ Real.pi * NFe * ρ⁻¹ / 4 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (div_pos hNFe_pos hρ),
        abs_of_nonneg (sq_nonneg u), div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hu2 (by positivity)).trans_eq (by ring)
    have ht2 : |-Real.pi * (NFe * ρ) * v ^ 2| ≤ Real.pi * NFe * ρ / 4 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hNFe_pos hρ),
        abs_of_nonneg (sq_nonneg v)]
      exact (mul_le_mul_of_nonneg_left hv2 (by positivity)).trans_eq (by ring)
    have ht3 : |2 * Real.pi * (NFe * Real.cos φ) * u * v| ≤ 2 * Real.pi * NFe / 4 := by
      rw [show 2 * Real.pi * (NFe * Real.cos φ) * u * v =
          (2 * Real.pi * NFe) * (Real.cos φ * (u * v)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * NFe), abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (Real.abs_cos_le_one φ) huv (abs_nonneg _)
        zero_le_one) (by positivity)).trans_eq (by ring)
    dsimp only [K, S]; linarith
  obtain ⟨hm1, hm2⟩ := rolled_phase_moments (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ))
    (2 * Real.pi * (NFe * Real.cos φ))
  have hΦ_mean : sqInt Φ = -(Real.pi * S / 12) * NFe := by
    dsimp only [Φ]; simp_rw [residualPhase_def]; rw [hm1]; dsimp only [S]; rw [div_eq_mul_inv]; ring
  have hΦ_sq : sqInt (fun u v ↦ Φ u v ^ 2) = Q * NFe ^ 2 := by
    dsimp only [Φ]; simp_rw [residualPhase_def]; rw [hm2]; dsimp only [Q, S]
    rw [div_eq_mul_inv]; ring
  set I : ℂ := fieldIntegral (NFe * Real.cos φ) (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ)) 0 0
  obtain ⟨hI_re, hI_im⟩ := rolled_fieldIntegral_re_im (NFe * Real.cos φ)
    (-Real.pi * (NFe / ρ)) (-Real.pi * (NFe * ρ))
  have hre_nn : 0 ≤ I.re := by
    rw [hI_re, show (0 : ℝ) = sqInt (fun _ _ ↦ 0) by simp [sqInt]]
    exact sqInt_mono_on continuous_const (Real.continuous_cos.comp hΦ_cont) fun u hu v hv ↦
      Real.cos_nonneg_of_mem_Icc <| by
        have hb := abs_le.mp ((hΦ_bound u hu v hv).trans hKN_le1)
        exact ⟨by linarith [hb.1, Real.pi_gt_three], by linarith [hb.2, Real.pi_gt_three]⟩
  have hre_hi : I.re ≤ 1 - Q / 2 * NFe ^ 2 + K ^ 4 / 24 * NFe ^ 4 := by
    have hle := sqInt_mono_on (f := fun u v ↦ Real.cos (Φ u v))
      (g := fun u v ↦ (1 + K ^ 4 * NFe ^ 4 / 24) - (1 / 2) * Φ u v ^ 2)
      (Real.continuous_cos.comp hΦ_cont) (by fun_prop) fun u hu v hv ↦ by
        have h4 : Φ u v ^ 4 ≤ (K * NFe) ^ 4 := by
          rw [show Φ u v ^ 4 = (|Φ u v| ^ 2) ^ 2 by rw [sq_abs]; ring,
            show (K * NFe) ^ 4 = ((K * NFe) ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _)
            (pow_le_pow_left₀ (abs_nonneg _) (hΦ_bound u hu v hv) 2) 2
        linarith [cos_le_one_sub_sq_add_pow_four_all (Φ u v),
          show (K * NFe) ^ 4 = K ^ 4 * NFe ^ 4 by ring]
    rw [← hI_re] at hle; refine hle.trans_eq ?_; dsimp only [sqInt]
    have hΦ2 : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2 ^ 2 := hΦ_cont.pow 2
    simp_rw [show ∀ u : ℝ, ∫ v in (-1 / 2 : ℝ)..(1 / 2),
          ((1 + K ^ 4 * NFe ^ 4 / 24) - (1 / 2) * Φ u v ^ 2) =
        (1 + K ^ 4 * NFe ^ 4 / 24) - (1 / 2) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), Φ u v ^ 2 from
      fun u ↦ by
        have hc : Continuous fun v ↦ (1 / 2 : ℝ) * Φ u v ^ 2 :=
          continuous_const.mul (hΦ2.comp (continuous_const.prodMk continuous_id))
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]; norm_num]
    have houter : Continuous fun u ↦ (1 / 2 : ℝ) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), Φ u v ^ 2 :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦ2 _ _)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (houter.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      show (∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), Φ u v ^ 2) =
        Q * NFe ^ 2 from hΦ_sq]; norm_num; ring
  have him_abs : |I.im| ≤ (Real.pi * S / 12) * NFe + K ^ 3 / 6 * NFe ^ 3 := by
    have hdiff : I.im - (-(Real.pi * S / 12) * NFe) =
        sqInt (fun u v ↦ Real.sin (Φ u v) - Φ u v) := by
      rw [hI_im, ← hΦ_mean]; dsimp only [sqInt]
      have hs : Continuous fun p : ℝ × ℝ ↦ Real.sin (Φ p.1 p.2) := Real.continuous_sin.comp hΦ_cont
      rw [← intervalIntegral.integral_sub
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hs _ _)
          |>.intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦ_cont _ _)
          |>.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u _ ↦ (intervalIntegral.integral_sub
        ((hs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
    have hrem : |I.im - (-(Real.pi * S / 12) * NFe)| ≤ K ^ 3 / 6 * NFe ^ 3 :=
      hdiff ▸ abs_sqInt_le ((Real.continuous_sin.comp hΦ_cont).sub hΦ_cont) fun u hu v hv ↦
        (abs_sin_sub_self_le_cube (Φ u v)).trans <| (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hΦ_bound u hu v hv) 3) (by norm_num)).trans_eq (by ring)
    have htri := abs_add_le (I.im - (-(Real.pi * S / 12) * NFe)) (-(Real.pi * S / 12) * NFe)
    rw [sub_add_cancel, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi * S / 12),
      abs_of_pos hNFe_pos] at htri; linarith
  have hre_sq : I.re * I.re ≤ 1 - Q * NFe ^ 2 + (K ^ 4 / 10 + Q ^ 2 / 4) * NFe ^ 4 := by
    have h1 := pow_le_pow_left₀ hre_nn hre_hi 2
    have hK4 : K ^ 4 * NFe ^ 4 ≤ 1 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ K * NFe) hKN_le1 4
    have h2 : (K ^ 4 / 24) ^ 2 * NFe ^ 8 ≤ K ^ 4 / 576 * NFe ^ 4 := by
      rw [show (K ^ 4 / 24) ^ 2 * NFe ^ 8 = (K ^ 4 * NFe ^ 4) * (K ^ 4 / 576 * NFe ^ 4) by ring]
      exact mul_le_of_le_one_left (by positivity) hK4
    have h5 : (K ^ 4 / 12 + K ^ 4 / 576) * NFe ^ 4 ≤ K ^ 4 / 10 * NFe ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ K ^ 4 by positivity]) (by positivity)
    rw [sq] at h1
    linarith [show (1 - Q / 2 * NFe ^ 2 + K ^ 4 / 24 * NFe ^ 4) ^ 2 =
      1 - Q * NFe ^ 2 + (K ^ 4 / 12 + Q ^ 2 / 4) * NFe ^ 4 -
        Q * (K ^ 4 / 24) * NFe ^ 6 + (K ^ 4 / 24) ^ 2 * NFe ^ 8 by ring,
      show 0 ≤ Q * (K ^ 4 / 24) * NFe ^ 6 by positivity]
  have him_sq : I.im * I.im ≤ (Real.pi * S / 12) ^ 2 * NFe ^ 2 +
      ((Real.pi * S / 36) * K ^ 3 + K ^ 6 / 36) * NFe ^ 4 := by
    have h1 : I.im * I.im ≤ ((Real.pi * S / 12) * NFe + K ^ 3 / 6 * NFe ^ 3) ^ 2 := by
      rw [← sq, ← sq_abs I.im]; exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have h3 : K ^ 6 / 36 * NFe ^ 6 ≤ K ^ 6 / 36 * NFe ^ 4 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show NFe ^ 6 = NFe ^ 2 * NFe ^ 4 by ring]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hNFe_pos.le hNFe_le1)
    linarith [show ((Real.pi * S / 12) * NFe + K ^ 3 / 6 * NFe ^ 3) ^ 2 =
      (Real.pi * S / 12) ^ 2 * NFe ^ 2 + (Real.pi * S / 36) * K ^ 3 * NFe ^ 4 +
        K ^ 6 / 36 * NFe ^ 6 by ring]
  have hst_eq : rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ = I.re * I.re + I.im * I.im := by
    rw [rolledSteeringGain, continuousGain_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hfoc_ge : 1 - Real.pi ^ 2 / 36 * (NFe * Real.cos φ) ^ 2 ≤ rolledFocusingGain NFe φ := by
    rw [rolledFocusingGain_eq_focusingGain]
    linarith [(abs_le.mp (abs_focusingGain_sub_one_le (NFe * Real.cos φ))).1]
  linarith [show Q * NFe ^ 2 - (Real.pi * S / 12) ^ 2 * NFe ^ 2 =
      Real.pi ^ 2 / 36 * (NFe * Real.cos φ) ^ 2 + α * NFe ^ 2 by dsimp only [Q, α]; ring,
    show (K ^ 4 / 10 + Q ^ 2 / 4) * NFe ^ 4 +
      ((Real.pi * S / 36) * K ^ 3 + K ^ 6 / 36) * NFe ^ 4 = M * NFe ^ 4 by dsimp only [M]; ring]

/-- Continuity of `NFe ↦ rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ`. -/
theorem continuous_rolledSteeringGain (ρ φ : ℝ) :
    Continuous (fun NFe : ℝ ↦ rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ) := by
  have h1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (Complex.I * ((residualPhaseWithOffset (p.1.1 * Real.cos φ)
        (-Real.pi * (p.1.1 / ρ)) (-Real.pi * (p.1.1 * ρ)) 0 0 p.1.2 p.2 : ℝ) : ℂ)) := by
    simp_rw [residualPhaseWithOffset_zero, residualPhase_def]; fun_prop
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ v in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((residualPhaseWithOffset (p.1 * Real.cos φ)
        (-Real.pi * (p.1 / ρ)) (-Real.pi * (p.1 * ρ)) 0 0 p.2 v : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1 / 2) (1 / 2)
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2
    (-1 / 2) (1 / 2)).norm.pow 2).congr fun _ ↦ rfl

/-- Exact existence of a focusing–steering crossover zero for every `φ ∈ (0, π / 4)` and `ρ > 0`
(directly witnessing the scope correction to the unqualified "no zero" clause of
Proposition 2(b)). -/
theorem exists_zero_rolledFocusing_sub_rolledSteering {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (Real.pi / 4)) :
    ∃ NFe > 0, rolledFocusingGain NFe φ = rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ := by
  obtain ⟨δ, hδ, hsmall⟩ := rolledSteeringGain_lt_rolledFocusingGain_of_small hρ φ
  set a := δ / 2; have ha_pos : 0 < a := half_pos hδ
  have ha_gt := hsmall a ⟨ha_pos, half_lt_self hδ⟩
  obtain ⟨b, hb_ge, hb_lt⟩ := ((eventually_ge_atTop a).and
    (rolledFocusingGain_lt_rolledSteeringGain_eventually hρ hφ)).exists
  let g : ℝ → ℝ := fun NFe ↦ rolledFocusingGain NFe φ - rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ
  have hg_cont : Continuous g :=
    (((continuous_focusingAmp.comp (continuous_id.mul continuous_const)).pow 2).congr fun NFe ↦ by
        rw [rolledFocusingGain_eq_focusingGain, focusingGain_def]; rfl).sub
      (continuous_rolledSteeringGain ρ φ)
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hb_ge hg_cont.continuousOn
    (⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩ : (0 : ℝ) ∈ Icc (g b) (g a))
  exact ⟨c, ha_pos.trans_le hc_mem.1, sub_eq_zero.mp hc_eq⟩

/-- Proposition 2(b) (repaired with sharp threshold `φ_c → π / 4`). -/
theorem proposition_roll_part_b {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ {NFe : ℝ}, 0 < NFe → StrictMonoOn (rolledFocusingGain NFe) (Icc 0 (Real.pi / 2))) ∧
    (∀ NFe : ℝ, Tendsto (rolledFocusingGain NFe) (𝓝[<] (Real.pi / 2)) (𝓝 1)) ∧
    (∀ {φ : ℝ}, φ ∈ Ioo 0 (Real.pi / 2) →
      Tendsto (fun NFe : ℝ ↦
          rolledFocusingGain NFe φ / rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ)
        atTop (𝓝 (Real.tan φ ^ 2))) ∧
    (∀ {φ : ℝ}, φ ∈ Ioo (Real.pi / 4) (Real.pi / 2) →
      ∀ᶠ NFe : ℝ in atTop,
        rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ < rolledFocusingGain NFe φ) ∧
    (∀ {NFe : ℝ}, 0 < NFe →
      rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe (Real.pi / 2) <
        rolledFocusingGain NFe (Real.pi / 2)) ∧
    (∀ {φ : ℝ}, φ ∈ Ioo 0 (Real.pi / 4) →
      (∀ᶠ NFe : ℝ in atTop,
        rolledFocusingGain NFe φ < rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ) ∧
      ∃ NFe > 0, rolledFocusingGain NFe φ = rolledSteeringGain (NFe / ρ) (NFe * ρ) NFe φ) :=
  ⟨fun hNFe ↦ strictMonoOn_rolledFocusingGain hNFe, tendsto_rolledFocusingGain_pi_div_two,
    fun hφ ↦ tendsto_rolledFocusing_div_rolledSteering hρ hφ,
    fun hφ ↦ rolledSteeringGain_lt_rolledFocusingGain_eventually hρ hφ,
    fun hNFe ↦ rolledSteeringGain_lt_rolledFocusingGain_pi_div_two hρ hNFe,
    fun hφ ↦ ⟨rolledFocusingGain_lt_rolledSteeringGain_eventually hρ hφ,
      exists_zero_rolledFocusing_sub_rolledSteering hρ hφ⟩⟩

/-- Roll-corrected equal-curvature transmit focal depth $r_{\mathrm{t}}^\star(\phi) =
D / (1 + \rho_{\mathrm{eff}} \cos \phi)$ (`prop:roll`(c)). -/
def rolledConfocalTxDist (D ρEff φ : ℝ) : ℝ := D / (1 + ρEff * Real.cos φ)

/-- Roll-corrected equal-curvature receive focal depth $r_{\mathrm{r}}^\star(\phi) =
\rho_{\mathrm{eff}} D / (\rho_{\mathrm{eff}} + \cos \phi)$ (`prop:roll`(c)). -/
def rolledConfocalRxDist (D ρEff φ : ℝ) : ℝ := ρEff * D / (ρEff + Real.cos φ)

theorem rolledConfocalTxDist_pos {D ρEff φ : ℝ} (hD : 0 < D) (hρ : 0 < ρEff)
    (hφ : φ ∈ Icc 0 (Real.pi / 2)) : 0 < rolledConfocalTxDist D ρEff φ :=
  div_pos hD (by nlinarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩])

theorem rolledConfocalRxDist_pos {D ρEff φ : ℝ} (hD : 0 < D) (hρ : 0 < ρEff)
    (hφ : φ ∈ Icc 0 (Real.pi / 2)) : 0 < rolledConfocalRxDist D ρEff φ :=
  div_pos (mul_pos hρ hD)
    (by linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩])

theorem curvatureA_rolledConfocal (Lp : LinearApertureLink) (φ : ℝ) :
    curvatureA Lp (rolledConfocalTxDist Lp.distance (apertureRatio Lp) φ) =
      Real.pi * fresnelNumber Lp * Real.cos φ := by
  rw [curvatureA_def, rolledConfocalTxDist, txFresnelNumber_eq_div_ratio]
  field_simp [Lp.distance_ne_zero, apertureRatio_ne_zero Lp]; ring

theorem curvatureB_rolledConfocal (Lp : LinearApertureLink) (φ : ℝ) :
    curvatureB Lp (rolledConfocalRxDist Lp.distance (apertureRatio Lp) φ) =
      Real.pi * fresnelNumber Lp * Real.cos φ := by
  rw [curvatureB_def, rolledConfocalRxDist, rxFresnelNumber_eq_mul_ratio]
  field_simp [Lp.distance_ne_zero, apertureRatio_ne_zero Lp]; ring

theorem omegaDet_rolledConfocal_ridge (NFe φ : ℝ) :
    omegaDet (NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) = 0 := by
  rw [omegaDet_def]; ring

theorem rolledConfocalGain_equal_curvature (NFe φ : ℝ) :
    rolledConfocalGain NFe (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) φ =
      confocusingGain (NFe * Real.cos φ) := by
  rw [rolledConfocalGain, confocusingGain_def, mul_assoc]

theorem tendsto_mul_rolledConfocalGain_atTop {φ : ℝ} (hφ : φ ∈ Ico 0 (Real.pi / 2)) :
    Tendsto (fun NFe : ℝ ↦ (NFe * Real.cos φ) *
        rolledConfocalGain NFe (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) φ)
      atTop (𝓝 1) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  exact (tendsto_mul_confocusingGain_atTop.comp (tendsto_id.atTop_mul_const hcos)).congr fun NFe ↦
    by dsimp only [Function.comp_apply, id_eq]; rw [rolledConfocalGain_equal_curvature]

theorem tendsto_rolledConfocalGain_pi_div_two {NFe : ℝ} (hNFe : 0 ≤ NFe) :
    Tendsto (fun φ : ℝ ↦
        rolledConfocalGain NFe (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) φ)
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hcos_nhds : Tendsto (fun φ : ℝ ↦ NFe * Real.cos φ) (𝓝[<] (Real.pi / 2)) (𝓝[≥] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Real.cos_pi_div_two] using
        ((Real.continuous_cos.tendsto (Real.pi / 2)).const_mul NFe).mono_left nhdsWithin_le_nhds,
      eventually_of_mem (Ioo_mem_nhdsLT (half_pos Real.pi_pos)) fun φ hφ ↦ mul_nonneg hNFe
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩)⟩
  refine ((by simpa using (tendsto_steeringPhi_zero.norm.pow 2) :
      Tendsto (fun x : ℝ ↦ ‖steeringPhi x‖ ^ 2) (𝓝[≥] 0) (𝓝 1)).comp hcos_nhds).congr' <|
    eventually_of_mem (Ioo_mem_nhdsLT (half_pos Real.pi_pos)) fun φ hφ ↦ by
      dsimp only [Function.comp_apply]
      rw [rolledConfocalGain_equal_curvature, confocusingGain_eq_norm_steeringPhi_sq
        (mul_nonneg hNFe (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩))]

/-- Proposition 2(c) (`prop:roll`(c), `main.tex:1318-1324`, `supplementary.tex:561-574`). -/
theorem proposition_roll_part_c :
    (∀ (NFe φ : ℝ), ∃ A B : ℝ, omegaDet (NFe * Real.cos φ) A B = 0) ∧
    (∀ (D φ : ℝ), rolledConfocalTxDist D 1 φ = D / (1 + Real.cos φ) ∧
      rolledConfocalRxDist D 1 φ = D / (1 + Real.cos φ)) ∧
    (∀ (Lp : LinearApertureLink) (φ : ℝ), φ ∈ Icc 0 (Real.pi / 2) →
      0 < rolledConfocalTxDist Lp.distance (apertureRatio Lp) φ ∧
      0 < rolledConfocalRxDist Lp.distance (apertureRatio Lp) φ ∧
      curvatureA Lp (rolledConfocalTxDist Lp.distance (apertureRatio Lp) φ) =
        Real.pi * fresnelNumber Lp * Real.cos φ ∧
      curvatureB Lp (rolledConfocalRxDist Lp.distance (apertureRatio Lp) φ) =
        Real.pi * fresnelNumber Lp * Real.cos φ) ∧
    (∀ {φ : ℝ}, φ ∈ Ico 0 (Real.pi / 2) →
      Tendsto (fun NFe : ℝ ↦ (NFe * Real.cos φ) *
          rolledConfocalGain NFe (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) φ)
        atTop (𝓝 1)) ∧
    (∀ {NFe : ℝ}, 0 ≤ NFe →
      Tendsto (fun φ : ℝ ↦
          rolledConfocalGain NFe (Real.pi * NFe * Real.cos φ) (Real.pi * NFe * Real.cos φ) φ)
        (𝓝[<] (Real.pi / 2)) (𝓝 1)) :=
  ⟨fun NFe φ ↦ ⟨_, _, omegaDet_rolledConfocal_ridge NFe φ⟩,
    fun D φ ↦ ⟨by rw [rolledConfocalTxDist, one_mul], by rw [rolledConfocalRxDist, one_mul]⟩,
    fun Lp φ hφ ↦ ⟨rolledConfocalTxDist_pos Lp.distance_pos (apertureRatio_pos Lp) hφ,
      rolledConfocalRxDist_pos Lp.distance_pos (apertureRatio_pos Lp) hφ,
      curvatureA_rolledConfocal Lp φ, curvatureB_rolledConfocal Lp φ⟩,
    fun hφ ↦ tendsto_mul_rolledConfocalGain_atTop hφ,
    fun hNFe ↦ tendsto_rolledConfocalGain_pi_div_two hNFe⟩

/-! ### Part 4: Remark 6 (`rem:planar`) and Remark 1 (`rem:geometry`) on Planar Arrays -/

/-- In-plane 2D counterclockwise rotation $R_\phi$ on canonical `EuclideanSpace ℝ (Fin 2)`. -/
def planarRot (φ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.cos φ * v 0 - Real.sin φ * v 1 | 1 => Real.sin φ * v 0 + Real.cos φ * v 1
  invFun v := WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.cos φ * v 0 + Real.sin φ * v 1 | 1 => -Real.sin φ * v 0 + Real.cos φ * v 1
  map_add' u v := by ext i; fin_cases i <;> simp only [PiLp.add_apply] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv v := by
    ext i; fin_cases i
    · change Real.cos φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
        Real.sin φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
      linear_combination v 0 * Real.cos_sq_add_sin_sq φ
    · change -Real.sin φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
        Real.cos φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
      linear_combination v 1 * Real.cos_sq_add_sin_sq φ
  right_inv v := by
    ext i; fin_cases i
    · change Real.cos φ * (Real.cos φ * v 0 + Real.sin φ * v 1) -
        Real.sin φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
      linear_combination v 0 * Real.cos_sq_add_sin_sq φ
    · change Real.sin φ * (Real.cos φ * v 0 + Real.sin φ * v 1) +
        Real.cos φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
      linear_combination v 1 * Real.cos_sq_add_sin_sq φ
  norm_map' v := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; congr 1
    change (Real.cos φ * v 0 - Real.sin φ * v 1) ^ 2 +
      (Real.sin φ * v 0 + Real.cos φ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ

@[simp] theorem planarRot_apply_zero (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 := rfl
@[simp] theorem planarRot_apply_one (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 := rfl
@[simp] theorem planarRot_zero (v : EuclideanSpace ℝ (Fin 2)) : planarRot 0 v = v := by
  ext i; fin_cases i <;> simp [planarRot]
theorem planarRot_add (φ ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (φ + ψ) v = planarRot φ (planarRot ψ v) := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, planarRot_apply_zero,
    planarRot_apply_one, Real.cos_add, Real.sin_add] <;> ring

/-- Centered 2D square aperture `[-L / 2, L / 2]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def centeredSquare (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2}

/-- Normalized 2D planar focusing field integral under in-plane roll `φ` (`rem:planar`). -/
def planarFocusingIntegral (At Ar : Set (EuclideanSpace ℝ (Fin 2))) (k D φ : ℝ) : ℂ :=
  ((volume.real At * volume.real Ar)⁻¹ : ℝ) •
    ∫ p in At, ∫ q in Ar, Complex.exp (Complex.I * ((k * inner ℝ p (planarRot φ q) / D : ℝ) : ℂ))

/-- Normalized 2D planar focusing power gain `|⟨e^{ik ⟨p, R_φ q⟩ / D}⟩|²` (`rem:planar`). -/
def planarFocusingGain (At Ar : Set (EuclideanSpace ℝ (Fin 2))) (k D φ : ℝ) : ℝ :=
  ‖planarFocusingIntegral At Ar k D φ‖ ^ 2

/-- Normalized 2D planar steering field integral at `φ = 0` (`rem:geometry`). -/
def planarSteeringIntegral (At Ar : Set (EuclideanSpace ℝ (Fin 2))) (k D : ℝ) : ℂ :=
  ((volume.real At * volume.real Ar)⁻¹ : ℝ) •
    ∫ p in At, ∫ q in Ar, Complex.exp (-Complex.I * ((k * ‖p - q‖ ^ 2 / (2 * D) : ℝ) : ℂ))

/-- Normalized 2D planar steering power gain at `φ = 0` (`rem:geometry`). -/
def planarSteeringGain (At Ar : Set (EuclideanSpace ℝ (Fin 2))) (k D : ℝ) : ℝ :=
  ‖planarSteeringIntegral At Ar k D‖ ^ 2

private lemma planarFocusingIntegral_preimage_eq (At Ar : Set (EuclideanSpace ℝ (Fin 2)))
    (k D φ ψ : ℝ) (hinv : planarRot ψ ⁻¹' Ar = Ar) :
    planarFocusingIntegral At Ar k D (φ + ψ) = planarFocusingIntegral At Ar k D φ := by
  dsimp only [planarFocusingIntegral]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have hchg := (planarRot ψ).measurePreserving.setIntegral_preimage_emb
    (planarRot ψ).toHomeomorph.measurableEmbedding
    (fun q' : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((k * inner ℝ p (planarRot φ q') / D : ℝ) : ℂ))) Ar
  rw [hinv] at hchg; simpa only [planarRot_add] using hchg

/-- Remark 6 (`rem:planar`, `main.tex:1382-1387`): circular disk apertures have roll-invariant
2D focusing gain. -/
theorem planarFocusingGain_disk_invariant (At : Set (EuclideanSpace ℝ (Fin 2))) (Rr k D φ : ℝ) :
    planarFocusingGain At (Metric.closedBall 0 Rr) k D φ =
      planarFocusingGain At (Metric.closedBall 0 Rr) k D 0 := by
  have hinv : planarRot φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rr =
      Metric.closedBall 0 Rr := by
    ext q
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  rw [planarFocusingGain, planarFocusingGain, show φ = 0 + φ by ring,
    planarFocusingIntegral_preimage_eq At _ k D 0 φ hinv]

private lemma planarRot_preimage_centeredSquare_quarter (L : ℝ) (n : ℤ) :
    planarRot ((n : ℝ) * (Real.pi / 2)) ⁻¹' centeredSquare L = centeredSquare L := by
  have hstep : planarRot (Real.pi / 2) ⁻¹' centeredSquare L = centeredSquare L := by
    ext q; simp only [mem_preimage, centeredSquare, mem_ofPred_eq, planarRot_apply_zero,
      planarRot_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_sub, add_zero, abs_neg, and_comm]
  have hstep_neg : planarRot (-(Real.pi / 2)) ⁻¹' centeredSquare L = centeredSquare L := by
    ext q; simp only [mem_preimage, centeredSquare, mem_ofPred_eq, planarRot_apply_zero,
      planarRot_apply_one, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, neg_mul, one_mul, zero_sub, neg_neg, add_zero, abs_neg, and_comm]
  induction n using Int.induction_on with
  | zero => ext q; simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul]; ext q
    simp only [mem_preimage, planarRot_add]
    exact (Set.ext_iff.mp ih _).trans (Set.ext_iff.mp hstep q)
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg]; ext q
    simp only [mem_preimage, planarRot_add]
    exact (Set.ext_iff.mp ih _).trans (Set.ext_iff.mp hstep_neg q)

/-- Remark 6 (`rem:planar`, `main.tex:1387-1389`): centered square apertures are invariant under
quarter-turn rotations `φ ↦ φ + n * (π / 2)` (`n : ℤ`). -/
theorem planarFocusingGain_square_invariant_quarter_turn (At : Set (EuclideanSpace ℝ (Fin 2)))
    (Lr k D φ : ℝ) (n : ℤ) :
    planarFocusingGain At (centeredSquare Lr) k D (φ + (n : ℝ) * (Real.pi / 2)) =
      planarFocusingGain At (centeredSquare Lr) k D φ := by
  rw [planarFocusingGain, planarFocusingGain, planarFocusingIntegral_preimage_eq At _ k D φ _
    (planarRot_preimage_centeredSquare_quarter Lr n)]

private def euclidFin2ToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma centeredSquare_factor_norm_sq {Lt Lr : ℝ} (hLt : 0 < Lt) (hLr : 0 < Lr)
    (g : ℝ → ℝ → ℂ) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    {K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hK : ∀ p q, K p q = g (p 0) (q 0) * g (p 1) (q 1)) :
    ‖((volume.real (centeredSquare Lt) * volume.real (centeredSquare Lr))⁻¹ : ℝ) •
        ∫ p in centeredSquare Lt, ∫ q in centeredSquare Lr, K p q‖ ^ 2 =
      (‖∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2),
          g (Lt * u) (Lr * v)‖ ^ 2) ^ 2 := by
  have hmp : MeasurePreserving euclidFin2ToProd volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : ∀ L, euclidFin2ToProd ⁻¹' (Icc (-L / 2) (L / 2) ×ˢ Icc (-L / 2) (L / 2)) =
      centeredSquare L := fun L ↦ by
    ext p; change (p 0 ∈ Icc (-L / 2) (L / 2) ∧ p 1 ∈ Icc (-L / 2) (L / 2)) ↔ _
    simp only [mem_Icc, centeredSquare, mem_ofPred_eq, abs_le, neg_div]
  have hvol : ∀ {L : ℝ}, 0 ≤ L → volume.real (centeredSquare L) = L ^ 2 := fun {L} hL ↦ by
    rw [← hpre L, Measure.real,
      hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show L / 2 - -L / 2 = L by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, sq]
  have hm : ∀ a, MeasurableSet (centeredSquare a) := fun a ↦
    hpre a ▸ euclidFin2ToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hset : ∀ (a : ℝ) (f : ℝ × ℝ → ℂ), (∫ p in centeredSquare a, f (p 0, p 1)) =
      ∫ x in Icc (-a / 2) (a / 2) ×ˢ Icc (-a / 2) (a / 2), f x := fun a f ↦
    hpre a ▸ hmp.setIntegral_preimage_emb euclidFin2ToProd.measurableEmbedding f _
  have hprod : ∀ (a : ℝ) (ha : 0 ≤ a) (h₁ h₂ : ℝ → ℂ), Continuous h₁ → Continuous h₂ →
      (∫ x in Icc (-a / 2) (a / 2) ×ˢ Icc (-a / 2) (a / 2), h₁ x.1 * h₂ x.2) =
        (∫ s in (-a / 2)..(a / 2), h₁ s) * (∫ t in (-a / 2)..(a / 2), h₂ t) :=
    fun a ha h₁ h₂ hh₁ hh₂ ↦ by
      have hint : IntegrableOn (fun x : ℝ × ℝ ↦ h₁ x.1 * h₂ x.2)
          (Icc (-a / 2) (a / 2) ×ˢ Icc (-a / 2) (a / 2)) (volume.prod volume) :=
        ((hh₁.comp continuous_fst).mul (hh₂.comp continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
      simp_rw [integral_const_mul, integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a / 2 ≤ a / 2)]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin 2),
      (∫ q in centeredSquare Lr, g (p 0) (q 0) * g (p 1) (q 1)) =
        (∫ y in (-Lr / 2)..(Lr / 2), g (p 0) y) * (∫ y in (-Lr / 2)..(Lr / 2), g (p 1) y) :=
    fun p ↦ (hset Lr fun x ↦ g (p 0) x.1 * g (p 1) x.2).trans <|
      hprod Lr hLr.le _ _ (hg.comp (continuous_const.prodMk continuous_id))
        (hg.comp (continuous_const.prodMk continuous_id))
  have hrescale : ∀ {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ),
      ∫ x in (-L / 2)..(L / 2), f x = (L : ℂ) * ∫ u in (-1 / 2 : ℝ)..(1 / 2), f (L * u) :=
    fun {L} hL f ↦ by
      have h := intervalIntegral.integral_comp_mul_left f (a := (-1 / 2 : ℝ)) (b := 1 / 2) hL.ne'
      rw [show L * (-1 / 2 : ℝ) = -L / 2 by ring, show L * (1 / 2 : ℝ) = L / 2 by ring,
        Complex.real_smul] at h
      rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne', Complex.ofReal_one, one_mul]
  have hint_eq : (∫ p in centeredSquare Lt, ∫ q in centeredSquare Lr, K p q) =
      ((Lt * Lr : ℝ) : ℂ) ^ 2 *
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), g (Lt * u) (Lr * v)) ^ 2 := by
    have houter : Continuous fun x ↦ ∫ y in (-Lr / 2)..(Lr / 2), g x y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
    rw [setIntegral_congr_fun (hm _) fun p _ ↦ setIntegral_congr_fun (hm _) fun q _ ↦ hK p q,
      setIntegral_congr_fun (hm _) fun p _ ↦ hinner p,
      hset Lt (fun x ↦ (∫ y in (-Lr / 2)..(Lr / 2), g x.1 y) *
        (∫ y in (-Lr / 2)..(Lr / 2), g x.2 y)),
      hprod Lt hLt.le _ _ houter houter, hrescale hLt]
    simp_rw [hrescale hLr, intervalIntegral.integral_const_mul]; push_cast; ring
  rw [hvol hLt.le, hvol hLr.le, hint_eq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_pow,
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hLt.ne') (pow_ne_zero 2 hLr.ne')),
    Complex.ofReal_one, one_mul, norm_pow, ← pow_mul, mul_comm 2 2, pow_mul]

/-- Remark 1 (`rem:geometry`, `main.tex:838-840`), focusing factorization. -/
theorem planarFocusingGain_centeredSquare_zero_eq (L : LinearApertureLink) :
    planarFocusingGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
        (wavenumber L) L.distance 0 =
      focusingGain (fresnelNumber L) ^ 2 := by
  let g : ℝ → ℝ → ℂ := fun x y ↦
    Complex.exp (Complex.I * ((wavenumber L * (x * y) / L.distance : ℝ) : ℂ))
  rw [planarFocusingGain, planarFocusingIntegral,
    centeredSquare_factor_norm_sq L.txApertureLen_pos L.rxApertureLen_pos g
      (by dsimp [g]; fun_prop) fun p q ↦ by
        dsimp only [g]; rw [planarRot_zero, PiLp.inner_apply, Fin.sum_univ_two, ← Complex.exp_add]
        simp only [RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring,
    ← continuousGain_focusing_eq, continuousGain_def, fieldIntegral_def]
  congr 3
  refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
  dsimp only [g]; rw [residualPhaseWithOffset_zero, residualPhase_focusing, wavenumber_def,
    fresnelNumber_def]; congr 2; field_simp [L.wavelength_ne_zero, L.distance_ne_zero]

/-- Remark 1 (`rem:geometry`, `main.tex:838-840`), steering factorization. -/
theorem planarSteeringGain_centeredSquare_eq (L : LinearApertureLink) :
    planarSteeringGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
        (wavenumber L) L.distance =
      steeringGain (fresnelNumber L) (apertureRatio L) ^ 2 := by
  let g : ℝ → ℝ → ℂ := fun x y ↦
    Complex.exp (-Complex.I * ((wavenumber L * (x - y) ^ 2 / (2 * L.distance) : ℝ) : ℂ))
  rw [planarSteeringGain, planarSteeringIntegral,
    centeredSquare_factor_norm_sq L.txApertureLen_pos L.rxApertureLen_pos g
      (by dsimp [g]; fun_prop) fun p q ↦ by
        dsimp only [g]
        have hnorm : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hnorm, ← Complex.exp_add]; congr 1; push_cast; ring,
    ← continuousGain_steering_eq, continuousGain_def, fieldIntegral_def]
  congr 3
  refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
  dsimp only [g]; rw [residualPhaseWithOffset_zero, residualPhase_def, wavenumber_def,
    fresnelNumber_def, txFresnelNumber_def, rxFresnelNumber_def]
  congr 1; push_cast; field_simp [L.wavelength_ne_zero, L.distance_ne_zero]; ring

/-- Remark 1 (`rem:geometry`, `main.tex:838-840`): square uniform planar arrays at `φ = 0` factor
as squares of 1D gains, preserving the exact per-axis crossover `crossoverNF 1`. -/
theorem remark_geometry_square_crossover :
    (∀ L : LinearApertureLink,
      planarFocusingGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
          (wavenumber L) L.distance 0 = focusingGain (fresnelNumber L) ^ 2 ∧
      planarSteeringGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
          (wavenumber L) L.distance = steeringGain (fresnelNumber L) (apertureRatio L) ^ 2) ∧
    (∀ L : LinearApertureLink, L.rxApertureLen = L.txApertureLen →
      (planarSteeringGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
          (wavenumber L) L.distance ≤
        planarFocusingGain (centeredSquare L.txApertureLen) (centeredSquare L.rxApertureLen)
          (wavenumber L) L.distance 0 ↔
        steeringGain (fresnelNumber L) 1 ≤ focusingGain (fresnelNumber L))) ∧
    sSup {NF : ℝ | 0 < NF ∧ steeringGain NF 1 ^ 2 ≤ focusingGain NF ^ 2} = crossoverNF 1 := by
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ^ 2 ≤ b ^ 2 ↔ a ≤ b) := fun _ _ ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨fun L ↦ ⟨planarFocusingGain_centeredSquare_zero_eq L,
      planarSteeringGain_centeredSquare_eq L⟩, fun L heq ↦ ?_, ?_⟩
  · rw [planarSteeringGain_centeredSquare_eq L, planarFocusingGain_centeredSquare_zero_eq L,
      show apertureRatio L = 1 by rw [apertureRatio_def, heq, div_self L.txApertureLen_ne_zero]]
    exact hsq (steeringGain_nonneg _ _) (focusingGain_nonneg _)
  · rw [crossoverNF_def]; congr 1; ext NF
    exact and_congr_right fun _ ↦ hsq (steeringGain_nonneg _ _) (focusingGain_nonneg _)

/-! ### Part 5: Non-Vacuity 3D Tilted Benchmark Witness -/

/-- Non-degenerate 3D tilted and rolled link built from `benchmarkLink30GHz` at `θ_t = π / 6`,
`θ_r = π / 4`, and `φ = π / 3`. -/
def benchmarkTiltedLink30GHz : TiltedApertureLink :=
  TiltedApertureLink.ofAngles benchmarkLink30GHz (Real.pi / 6) (Real.pi / 4) (Real.pi / 3)
    (by rw [Real.cos_pi_div_six]; positivity) (by rw [Real.cos_pi_div_four]; positivity)

theorem benchmarkTiltedLink30GHz_witness :
    0 < Real.cos benchmarkTiltedLink30GHz.txTilt ∧
    0 < Real.cos benchmarkTiltedLink30GHz.rxTilt ∧
    benchmarkTiltedLink30GHz.rollAngle ∈ Ioo (Real.pi / 4) (Real.pi / 2) ∧
    (∀ ht hr, fresnelNumber (projectedLink benchmarkTiltedLink30GHz ht hr) =
      (128 / 125) * (Real.sqrt 3 / 2) * (Real.sqrt 2 / 2)) :=
  ⟨by change 0 < Real.cos (Real.pi / 6); rw [Real.cos_pi_div_six]; positivity,
    by change 0 < Real.cos (Real.pi / 4); rw [Real.cos_pi_div_four]; positivity,
    by change Real.pi / 3 ∈ Ioo (Real.pi / 4) (Real.pi / 2)
       exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    fun ht hr ↦ by
      rw [fresnelNumber_projectedLink]
      change fresnelNumber benchmarkLink30GHz * Real.cos (Real.pi / 6) * Real.cos (Real.pi / 4) = _
      rw [benchmarkLink30GHz_fresnelNumber, Real.cos_pi_div_six, Real.cos_pi_div_four]⟩

end Papers.arxiv_2606_28454
end
