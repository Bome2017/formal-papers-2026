module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20332.BenchmarksAndIntegration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete Joint Intended-Domain Witnesses (1D)

Concrete non-vacuity and joint intended-domain witnesses instantiating the adaptive Shepard
smearing-belt hypotheses and error guarantees in 1D on the piecewise-smooth benchmark `jumpSin1D`
of José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and Dionisio F. Yáñez, *Data dependent Shepard
approximation through an adaptive modification of the shape parameter* (`arXiv:2606.20332`,
`main_arxiv.tex`):

* `AdaptiveShepard.joint_witness_1D_jumpSin1D`: jointly verifies all hypotheses of
  `AdaptiveShepard.adaptiveShepard_error_le_of_continuous_sep` and Section 4's uniform-stencil
  indicator `indicatorGrid1D` on `jumpSin1D` (`\eqref{funciong}`) with `gaussianRBF`, Section 5's
  parameters `c = 10⁻¹⁶`, `C = 1`, `t = 1`, nonconstant plus-side nodes, and nonempty near and
  far wrong-side sets.
* `AdaptiveShepard.joint_witness_1D_stencil_indicators`: directly instantiates all hypotheses of
  the full end-to-end theorem `AdaptiveShepard.adaptiveShepard_error_le_of_stencil_indicators`
  (including Section 4's P2 stencil-partition bounds) on `jumpSin1D` (`\eqref{funciong}`) with
  `gaussianRBF` and Section 5's parameters `c = 10⁻¹⁶`, `C = 1`, `t = 1`.

## Main declarations

* `AdaptiveShepard.joint_witness_1D_jumpSin1D`
* `AdaptiveShepard.joint_witness_1D_stencil_indicators`

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`):
* Section 3 (`\label{thm:thinning-local}`), Section 4 (`\eqref{ud1}`), and Section 5
  (`\eqref{funciong}`):
  `AdaptiveShepard.joint_witness_1D_jumpSin1D`,
  `AdaptiveShepard.joint_witness_1D_stencil_indicators`.

-/

@[expose] public section

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

private lemma sin_pi_mul_nonneg_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ Real.sin (Real.pi * z) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz0)
    (mul_le_of_le_one_right Real.pi_pos.le hz1)

private lemma abs_sin_pi_sub_le (a b : ℝ) :
    |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| ≤ Real.pi * |a - b| := by
  have hlip := Real.lipschitzWith_sin.dist_le_mul (Real.pi * a) (Real.pi * b)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos Real.pi_pos] at hlip
  exact hlip

private lemma rpow27_le_exp_nat (n : ℕ) : (27 / 10 : ℝ) ^ n ≤ Real.exp n := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (27 / 10 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
    _ = Real.exp n := by rw [← Real.exp_nat_mul]; ring_nf

private noncomputable def w1Dc : ℝ := 10 ^ (-16 : ℝ)

private lemma w1Dc_pos : 0 < w1Dc := by dsimp only [w1Dc]; positivity

private lemma w1Dc_lt_hundredth : w1Dc < 1 / 100 := by
  have hpow : (10 : ℝ) ^ (-16 : ℝ) < (10 : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by norm_num
  dsimp only [w1Dc]; linarith

private lemma log_two_inv_sub_ten16_le_one : Real.log (1 / ((2 : ℝ)⁻¹ - w1Dc)) ≤ 1 := by
  have hden : 0 < (2 : ℝ)⁻¹ - w1Dc := by linarith [w1Dc_pos, w1Dc_lt_hundredth]
  have hlt_exp : 1 / ((2 : ℝ)⁻¹ - w1Dc) < Real.exp 1 := by
    have h1 : 1 / ((2 : ℝ)⁻¹ - w1Dc) ≤ 5 / 2 := by
      rw [div_le_iff₀ hden]; linarith [w1Dc_lt_hundredth]
    linarith [Real.exp_one_gt_d9]
  exact ((Real.log_lt_log (div_pos zero_lt_one hden) hlt_exp).trans_eq (Real.log_exp 1)).le

private lemma log_three_halves_sub_ten16_le_half :
    Real.log (1 / ((3 / 2 : ℝ)⁻¹ - w1Dc)) ≤ 1 / 2 := by
  have hden : 0 < (3 / 2 : ℝ)⁻¹ - w1Dc := by linarith [w1Dc_pos, w1Dc_lt_hundredth]
  have hlt : 1 / ((3 / 2 : ℝ)⁻¹ - w1Dc) ≤ 16 / 10 := by
    rw [div_le_iff₀ hden]; linarith [w1Dc_lt_hundredth]
  have hsq : (16 / 10 : ℝ) ^ 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpos_val : 0 < 1 / ((3 / 2 : ℝ)⁻¹ - w1Dc) := div_pos zero_lt_one hden
  have hlog2 : 2 * Real.log (1 / ((3 / 2 : ℝ)⁻¹ - w1Dc)) ≤ 1 := by
    have hpow_le : (1 / ((3 / 2 : ℝ)⁻¹ - w1Dc)) ^ 2 ≤ Real.exp 1 :=
      (pow_le_pow_left₀ hpos_val.le hlt 2).trans hsq
    calc 2 * Real.log (1 / ((3 / 2 : ℝ)⁻¹ - w1Dc))
        = Real.log ((1 / ((3 / 2 : ℝ)⁻¹ - w1Dc)) ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (Real.exp 1) := Real.log_le_log (pow_pos hpos_val 2) hpow_le
      _ = 1 := Real.log_exp 1
  linarith

private lemma interfaceDist_sub_two_thirds (z : ℝ) :
    interfaceDist {z' : ℝ | z' - 2 / 3 = 0} z = |z - 2 / 3| := by
  have hSigma : {z' : ℝ | z' - 2 / 3 = 0} = {2 / 3} := by ext w; simp [sub_eq_zero]
  rw [hSigma, interfaceDist_def, Metric.infDist_singleton, dist_eq_norm, Real.norm_eq_abs]

private lemma jumpSin1D_abs_sub_le_right {a b : ℝ} (ha : 2 / 3 < a) (hb : 2 / 3 < b) :
    |jumpSin1D a - jumpSin1D b| ≤ Real.pi * |a - b| := by
  rw [jumpSin1D_def, jumpSin1D_def, ite_eq_right ha.not_ge, ite_eq_right hb.not_ge]
  have hsub : (1 - Real.sin (Real.pi * a)) - (1 - Real.sin (Real.pi * b)) =
      Real.sin (Real.pi * b) - Real.sin (Real.pi * a) := by ring
  rw [hsub, abs_sub_comm a b]
  exact abs_sin_pi_sub_le b a

private lemma localPlusDist_fin4_pair {node : Fin 4 → ℝ} {x : ℝ}
    (hle : |x - node 0| ≤ |x - node 3|) :
    ‖x - node 0‖ = localPlusDist ({0, 3} : Finset (Fin 4)) node x := by
  have hup : localPlusDist ({0, 3} : Finset (Fin 4)) node x ≤ ‖x - node 0‖ :=
    localPlusDist_le_norm_sub (Finset.mem_insert_self 0 {3})
  have hdn : ‖x - node 0‖ ≤ localPlusDist ({0, 3} : Finset (Fin 4)) node x := by
    obtain ⟨j, hj, hdj⟩ := exists_eq_localPlusDist ⟨0, Finset.mem_insert_self 0 {3}⟩ node x
    rw [← hdj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact le_rfl
    · simpa only [Real.norm_eq_abs] using hle
  exact le_antisymm hdn hup

private lemma nearWrongNodes_fin4_one {node : Fin 4 → ℝ} {R : ℝ}
    (h1 : |node 1 - 2 / 3| ≤ R) (h2 : R < |node 2 - 2 / 3|) :
    nearWrongNodes ({1, 2} : Finset (Fin 4)) node {z : ℝ | z - 2 / 3 = 0} R = {1} := by
  ext i
  simp only [mem_nearWrongNodes, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · rfl
    · rw [interfaceDist_sub_two_thirds] at hle; linarith
  · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rwa [interfaceDist_sub_two_thirds]

private lemma farWrongNodes_fin4_two {node : Fin 4 → ℝ} {R : ℝ}
    (h1 : |node 1 - 2 / 3| ≤ R) (h2 : R < |node 2 - 2 / 3|) :
    farWrongNodes ({1, 2} : Finset (Fin 4)) node {z : ℝ | z - 2 / 3 = 0} R = {2} := by
  ext i
  simp only [mem_farWrongNodes, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hgt⟩
    · rw [interfaceDist_sub_two_thirds] at hgt; linarith
    · rfl
  · rintro rfl; refine ⟨Or.inr rfl, ?_⟩; rwa [interfaceDist_sub_two_thirds]

private lemma farFloorWeight_singleton_two_le {Iminus : Finset (Fin 4)} {node : Fin 4 → ℝ}
    {R ε c : ℝ}
    (hfar : farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R = {2})
    (hprod : 2 ≤ (ε / (1 + c)) * R) :
    farFloorWeight (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) 1 1 2 ε c R ≤ 1 / 50 := by
  rw [farFloorWeight_def, hfar, Finset.card_singleton, Nat.cast_one, one_mul, one_mul, neg_one_mul]
  have hpow4 : (4 : ℝ) ≤ ((ε / (1 + c)) * R) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hexp_ge50 : (50 : ℝ) ≤ Real.exp 4 :=
    (by norm_num : (50 : ℝ) ≤ (27 / 10 : ℝ) ^ 4).trans (by simpa using rpow27_le_exp_nat 4)
  calc Real.exp (-(((ε / (1 + c)) * R) ^ (2 : ℝ))) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
    _ ≤ 1 / 50 := by simpa [one_div] using inv_anti₀ (by norm_num) hexp_ge50

private lemma jumpSin1D_smooth_term_le {Iplus Iminus : Finset (Fin 4)} {node : Fin 4 → ℝ}
    {ε c C t δ_smooth x : ℝ} {I_val : Fin 4 → ℝ}
    (hI0 : (0 : Fin 4) ∈ Iplus) (hδs : 0 ≤ δ_smooth)
    (hdiff_plus : ∀ i ∈ Iplus, |jumpSin1D (node i) - jumpSin1D x| ≤ δ_smooth) :
    |∑ i ∈ Iplus,
          gaussianRBF (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) *
            (jumpSin1D (node i) - jumpSin1D x)| /
        (sideWeightSum Iplus node gaussianRBF (fun i ↦ adaptiveShape ε c C t (I_val i)) x +
          sideWeightSum Iminus node gaussianRBF (fun i ↦ adaptiveShape ε c C t (I_val i)) x) ≤
      δ_smooth := by
  have hWp_pos : 0 < sideWeightSum Iplus node gaussianRBF
      (fun i ↦ adaptiveShape ε c C t (I_val i)) x :=
    Finset.sum_pos (fun _ _ ↦ gaussianRBF_pos _) ⟨0, hI0⟩
  have hWm_nn : 0 ≤ sideWeightSum Iminus node gaussianRBF
      (fun i ↦ adaptiveShape ε c C t (I_val i)) x :=
    sideWeightSum_nonneg fun _ _ ↦ (gaussianRBF_pos _).le
  have htot_pos : 0 < sideWeightSum Iplus node gaussianRBF
        (fun i ↦ adaptiveShape ε c C t (I_val i)) x +
      sideWeightSum Iminus node gaussianRBF (fun i ↦ adaptiveShape ε c C t (I_val i)) x :=
    add_pos_of_pos_of_nonneg hWp_pos hWm_nn
  rw [div_le_iff₀ htot_pos]
  calc |∑ i ∈ Iplus, gaussianRBF (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) *
          (jumpSin1D (node i) - jumpSin1D x)|
      ≤ ∑ i ∈ Iplus, gaussianRBF (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) *
          |jumpSin1D (node i) - jumpSin1D x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [abs_mul, abs_of_pos (gaussianRBF_pos _)]
    _ ≤ ∑ i ∈ Iplus, gaussianRBF (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) * δ_smooth :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hdiff_plus i hi) (gaussianRBF_pos _).le
    _ = δ_smooth * sideWeightSum Iplus node gaussianRBF
          (fun i ↦ adaptiveShape ε c C t (I_val i)) x := by
        rw [← Finset.sum_mul, sideWeightSum_def, mul_comm]
    _ ≤ δ_smooth * (sideWeightSum Iplus node gaussianRBF
          (fun i ↦ adaptiveShape ε c C t (I_val i)) x +
        sideWeightSum Iminus node gaussianRBF (fun i ↦ adaptiveShape ε c C t (I_val i)) x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hWm_nn) hδs

private lemma smearingThreshold_singleton_gaussian_le {Iminus : Finset (Fin 4)} {node : Fin 4 → ℝ}
    {R κ ε φ_den B_far : ℝ}
    (hnear : nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R = {1})
    (hden_ge : (1 / 5 : ℝ) ≤ (3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far)
    (hκε : 0 < κ * ε) :
    smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) 1)
        1 (3 / 4 - 2 / 5) φ_den B_far 1 2 (κ * ε) ≤
      (1 / (κ * ε)) * 2 := by
  rw [smearingThreshold_def, hnear, nearBoundCoeff_def, Finset.card_singleton, Nat.cast_one,
    one_mul]
  have hden_pos : 0 < (3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far :=
    lt_of_lt_of_le (by norm_num) hden_ge
  have harg_le : 1 * 1 / ((3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far) ≤ 5 := by
    rw [one_mul, div_le_iff₀ hden_pos]
    calc (1 : ℝ) = 5 * (1 / 5 : ℝ) := by norm_num
      _ ≤ 5 * ((3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far) :=
        mul_le_mul_of_nonneg_left hden_ge (by norm_num)
  have hexp2_le : (5 : ℝ) ≤ Real.exp 2 :=
    (by norm_num : (5 : ℝ) ≤ (27 / 10 : ℝ) ^ 2).trans (by simpa using rpow27_le_exp_nat 2)
  have hlog_lt : Real.log (1 * 1 / ((3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far)) ≤ 2 := by
    have hpos : 0 < 1 * 1 / ((3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far) :=
      div_pos (by norm_num) hden_pos
    exact ((Real.log_le_log hpos harg_le).trans
      (Real.log_le_log (by norm_num) hexp2_le)).trans_eq (Real.log_exp 2)
  have hrad : (1 / 1 : ℝ) * max 0 (Real.log (1 * 1 / ((3 / 4 - 2 / 5 : ℝ) * φ_den - 1 * B_far))) ≤
      4 := by
    simpa only [div_one, one_mul] using max_le (by norm_num) (hlog_lt.trans (by norm_num))
  have hrpow := Real.rpow_le_rpow (by positivity) hrad (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 by norm_num [← Real.sqrt_eq_rpow]] at hrpow
  exact mul_le_mul_of_nonneg_left hrpow (div_pos one_pos hκε).le

private lemma jumpSin1D_jump_le_one_of_Iminus {node : Fin 4 → ℝ}
    (hn1_0 : 0 ≤ node 1) (hn1_le : node 1 ≤ 2 / 3)
    (hn2_0 : 0 ≤ node 2) (hn2_le : node 2 ≤ 2 / 3) :
    ∀ i ∈ ({1, 2} : Finset (Fin 4)), |jumpSin1D (node i) - jumpSin1D (9 / 10)| ≤ 1 := by
  have hx0 : 0 ≤ jumpSin1D (9 / 10) := by
    rw [jumpSin1D_def, ite_eq_right (by norm_num)]
    linarith [Real.sin_le_one (Real.pi * (9 / 10))]
  have hx1 : jumpSin1D (9 / 10) ≤ 1 := by
    rw [jumpSin1D_def, ite_eq_right (by norm_num)]
    linarith [sin_pi_mul_nonneg_of_mem_Icc (z := (9 / 10 : ℝ)) (by norm_num) (by norm_num)]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h0 : 0 ≤ jumpSin1D (node 1) := by
      rw [jumpSin1D_def, ite_eq_left hn1_le]
      exact sin_pi_mul_nonneg_of_mem_Icc hn1_0 (hn1_le.trans (by norm_num))
    have h1 : jumpSin1D (node 1) ≤ 1 := by
      rw [jumpSin1D_def, ite_eq_left hn1_le]; exact Real.sin_le_one _
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · have h0 : 0 ≤ jumpSin1D (node 2) := by
      rw [jumpSin1D_def, ite_eq_left hn2_le]
      exact sin_pi_mul_nonneg_of_mem_Icc hn2_0 (hn2_le.trans (by norm_num))
    have h1 : jumpSin1D (node 2) ≤ 1 := by
      rw [jumpSin1D_def, ite_eq_left hn2_le]; exact Real.sin_le_one _
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma jumpSin1D_I0_le_of_bound {node0 h0 B : ℝ}
    (h0_pos : 0 < h0) (hleft : 2 / 3 < node0 - h0) (hmid : 2 / 3 < node0)
    (hright : 2 / 3 < node0 + h0) (hpi : 2 * (Real.pi * h0) ≤ B) :
    scatteredIndicator (uniformStencil1D node0 h0) (uniformWeights1D h0) jumpSin1D ≤ B ^ 2 := by
  rw [scatteredIndicator_uniformStencil1D jumpSin1D node0 h0_pos.ne',
    indicatorGrid1D_def, undividedSecondDiff1D_def, ← sq_abs]
  have hd1 : |jumpSin1D (node0 + h0) - jumpSin1D node0| ≤ Real.pi * h0 := by
    simpa [abs_of_pos h0_pos] using jumpSin1D_abs_sub_le_right hright hmid
  have hd2 : |jumpSin1D (node0 - h0) - jumpSin1D node0| ≤ Real.pi * h0 := by
    simpa [abs_of_neg (neg_lt_zero.mpr h0_pos)] using jumpSin1D_abs_sub_le_right hleft hmid
  have hsum_abs : |jumpSin1D (node0 + h0) - 2 * jumpSin1D node0 + jumpSin1D (node0 - h0)| ≤ B := by
    have hre : jumpSin1D (node0 + h0) - 2 * jumpSin1D node0 + jumpSin1D (node0 - h0) =
        (jumpSin1D (node0 + h0) - jumpSin1D node0) +
          (jumpSin1D (node0 - h0) - jumpSin1D node0) := by ring
    rw [hre]
    calc |(_ : ℝ) + _| ≤ |jumpSin1D (node0 + h0) - jumpSin1D node0| +
          |jumpSin1D (node0 - h0) - jumpSin1D node0| := abs_add_le _ _
      _ ≤ Real.pi * h0 + Real.pi * h0 := add_le_add hd1 hd2
      _ ≤ B := by linarith
  exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2

private noncomputable def w1DNode : Fin 4 → ℝ := ![17 / 20, 1 / 2, 1 / 4, 1]

private noncomputable def w1DHStep : Fin 4 → ℝ := ![1 / 20, 1 / 4, 1 / 10, 1 / 20]

private noncomputable def w1DInd (i : Fin 4) : ℝ :=
  scatteredIndicator (uniformStencil1D (w1DNode i) (w1DHStep i))
    (uniformWeights1D (w1DHStep i)) jumpSin1D

private lemma w1D_near :
    nearWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 4) = {1} :=
  nearWrongNodes_fin4_one (by norm_num [w1DNode]) (by norm_num [w1DNode])

private lemma w1D_far :
    farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 4) = {2} :=
  farWrongNodes_fin4_two (by norm_num [w1DNode]) (by norm_num [w1DNode])

private lemma w1D_localPlus :
    ‖(9 / 10 : ℝ) - w1DNode 0‖ = localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10) :=
  localPlusDist_fin4_pair (by norm_num [w1DNode])

private lemma w1D_I1_eq : w1DInd 1 = 1 := by
  dsimp only [w1DInd]
  rw [scatteredIndicator_uniformStencil1D jumpSin1D (w1DNode 1) (by norm_num [w1DHStep]),
    indicatorGrid1D_def, undividedSecondDiff1D_def]
  change (jumpSin1D (1 / 2 + 1 / 4) - 2 * jumpSin1D (1 / 2) + jumpSin1D (1 / 2 - 1 / 4)) ^ 2 = 1
  have h1 : jumpSin1D (1 / 2 + 1 / 4) = 1 - Real.sin (Real.pi * (3 / 4)) := by
    rw [jumpSin1D_def]; split_ifs <;> linarith
  have h2 : jumpSin1D (1 / 2) = Real.sin (Real.pi / 2) := by
    rw [jumpSin1D_def]; split_ifs <;> [ring_nf; linarith]
  have h3 : jumpSin1D (1 / 2 - 1 / 4) = Real.sin (Real.pi * (1 / 4)) := by
    rw [jumpSin1D_def]; split_ifs <;> [ring_nf; linarith]
  have hsin34 : Real.sin (Real.pi * (3 / 4)) = Real.sin (Real.pi * (1 / 4)) := by
    rw [show Real.pi * (3 / 4) = Real.pi - Real.pi * (1 / 4) by ring, Real.sin_pi_sub]
  rw [h1, h2, h3, hsin34, Real.sin_pi_div_two]
  ring_nf

private lemma w1D_phiDen_ge :
    (16 / 25 : ℝ) ≤
      gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
        localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10)) := by
  have hI0 : w1DInd 0 ≤ 4 / 25 := by
    have hpi : 2 * (Real.pi * (1 / 20 : ℝ)) ≤ 2 / 5 := by linarith [Real.pi_lt_four]
    exact (jumpSin1D_I0_le_of_bound (by norm_num) (by norm_num [w1DNode])
      (by norm_num [w1DNode]) (by norm_num [w1DNode]) hpi).trans_eq (by norm_num)
  have hε0_le : adaptiveShape 10 w1Dc 1 1 (w1DInd 0) ≤ 12 := by
    rw [adaptiveShape_def, decayWeight_def, show ((1 : ℝ) * w1DInd 0) ^ (1 : ℝ) = w1DInd 0 by simp]
    have hexp_ge : (21 / 25 : ℝ) ≤ Real.exp (-w1DInd 0) :=
      (by linarith : (21 / 25 : ℝ) ≤ -w1DInd 0 + 1).trans (Real.add_one_le_exp _)
    have hden_ge : (5 / 6 : ℝ) ≤ w1Dc + Real.exp (-w1DInd 0) := by linarith [w1Dc_pos]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by norm_num)
  have hlocal : localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10) = 1 / 20 := by
    rw [← w1D_localPlus]; norm_num [w1DNode]
  have harg_nn : 0 ≤ adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10) := by
    rw [adaptiveShape_def]
    exact mul_nonneg (div_nonneg (by norm_num) (add_pos w1Dc_pos (decayWeight_pos _ _ _)).le)
      (localPlusDist_nonneg _ _ _)
  have harg_le : adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10) ≤ 3 / 5 := by
    rw [hlocal]; exact (mul_le_mul_of_nonneg_right hε0_le (by norm_num)).trans (by norm_num)
  calc (16 / 25 : ℝ) = -(3 / 5 : ℝ) ^ 2 + 1 := by norm_num
    _ ≤ gaussianRBF (3 / 5) := Real.add_one_le_exp _
    _ ≤ gaussianRBF _ := antitoneOn_gaussianRBF harg_nn (by norm_num) harg_le

private lemma w1D_Bfar_le :
    farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0}
        (1 / 4)) 1 1 2 10 w1Dc (1 / 4) ≤ 1 / 50 := by
  refine farFloorWeight_singleton_two_le w1D_far ?_
  rw [div_mul_div_comm, le_div_iff₀ (by linarith [w1Dc_pos])]
  linarith [w1Dc_lt_hundredth]

private lemma w1D_floor_lt :
    farErrorFloor 1
        (farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 4)) 1 1 2 10 w1Dc (1 / 4))
        (gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10))) +
      (2 / 5 : ℝ) < 3 / 4 := by
  rw [farErrorFloor_def]
  have h1 : (1 / gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10))) *
        farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 4)) 1 1 2 10 w1Dc (1 / 4) ≤ (1 / (16 / 25)) * (1 / 50) :=
    mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) w1D_phiDen_ge)
      w1D_Bfar_le (farFloorWeight_nonneg _ zero_le_one) (by norm_num)
  linarith

private lemma w1D_hsmooth_le :
    |∑ i ∈ ({0, 3} : Finset (Fin 4)),
          gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd i) * ‖(9 / 10 : ℝ) - w1DNode i‖) *
            (jumpSin1D (w1DNode i) - jumpSin1D (9 / 10))| /
        (sideWeightSum ({0, 3} : Finset (Fin 4)) w1DNode gaussianRBF
            (fun i ↦ adaptiveShape 10 w1Dc 1 1 (w1DInd i)) (9 / 10) +
          sideWeightSum ({1, 2} : Finset (Fin 4)) w1DNode gaussianRBF
            (fun i ↦ adaptiveShape 10 w1Dc 1 1 (w1DInd i)) (9 / 10)) ≤
      (2 / 5 : ℝ) := by
  refine jumpSin1D_smooth_term_le (Finset.mem_insert_self 0 {3}) (by norm_num) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h0 := jumpSin1D_abs_sub_le_right (a := w1DNode 0) (b := 9 / 10)
      (by norm_num [w1DNode]) (by norm_num)
    rw [show |w1DNode 0 - 9 / 10| = 1 / 20 by norm_num [w1DNode]] at h0
    linarith [Real.pi_lt_four]
  · have h3 := jumpSin1D_abs_sub_le_right (a := w1DNode 3) (b := 9 / 10)
      (by norm_num [w1DNode]) (by norm_num)
    rw [show |w1DNode 3 - 9 / 10| = 1 / 10 by norm_num [w1DNode]] at h3
    linarith [Real.pi_lt_four]

private lemma w1D_hthresh_le :
    smearingThreshold
        (nearBoundCoeff (nearWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode
          {z : ℝ | z - 2 / 3 = 0} (1 / 4)) 1)
        1 (3 / 4 - 2 / 5)
        (gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10)))
        (farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 4)) 1 1 2 10 w1Dc (1 / 4))
        1 2 (2 * 10) ≤
      interfaceDist {z : ℝ | z - 2 / 3 = 0} (9 / 10) := by
  have h := smearingThreshold_singleton_gaussian_le (κ := 2) (ε := 10)
    (φ_den := gaussianRBF (adaptiveShape 10 w1Dc 1 1 (w1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) w1DNode (9 / 10)))
    (B_far := farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode
      {z : ℝ | z - 2 / 3 = 0} (1 / 4)) 1 1 2 10 w1Dc (1 / 4))
    w1D_near (by linarith [w1D_phiDen_ge, w1D_Bfar_le]) (by norm_num)
  rw [interfaceDist_sub_two_thirds]
  exact h.trans (by norm_num)

/-- Concrete joint intended-domain witness in 1D on `jumpSin1D`: instantiates all hypotheses of
`adaptiveShepard_error_le_of_continuous_sep` simultaneously with `gaussianRBF`, adaptive parameters
`c = 10 ^ (-16 : ℝ), C = 1, t = 1`, uniform-stencil indicators, at least two nonconstant plus-side
nodes, and nonempty near and far wrong-side sets. -/
theorem joint_witness_1D_jumpSin1D :
    ∃ (Iplus Iminus : Finset (Fin 4)) (node : Fin 4 → ℝ) (h_step : Fin 4 → ℝ)
      (x R C₁ C₂ p ε c C t κ M_jump δ δ_smooth : ℝ) (j_star : Fin 4),
      Disjoint Iplus Iminus ∧
      (∀ i ∈ Iplus, 0 < node i - 2 / 3) ∧
      (∀ i ∈ Iminus, node i - 2 / 3 < 0) ∧
      0 ≤ x - 2 / 3 ∧
      (nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R).Nonempty ∧
      (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R).Nonempty ∧
      (∃ i₁ ∈ Iplus, ∃ i₂ ∈ Iplus, i₁ ≠ i₂ ∧ jumpSin1D (node i₁) ≠ jumpSin1D (node i₂)) ∧
      j_star ∈ Iplus ∧
      ‖x - node j_star‖ = localPlusDist Iplus node x ∧
      ExpDecayBound gaussianRBF C₁ C₂ p ∧
      0 < c ∧ c < κ⁻¹ ∧ 0 < ε ∧ 0 ≤ C ∧ 0 ≤ R ∧ 0 ≤ M_jump ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        Real.log (1 / (κ⁻¹ - c)) ≤
          (C * scatteredIndicator (uniformStencil1D (node i) (h_step i))
            (uniformWeights1D (h_step i)) jumpSin1D) ^ t) ∧
      (∀ i ∈ Iminus, |jumpSin1D (node i) - jumpSin1D x| ≤ M_jump) ∧
      farErrorFloor M_jump
          (farFloorWeight (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁ C₂ p ε c R)
          (gaussianRBF (adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node j_star)
            (h_step j_star)) (uniformWeights1D (h_step j_star)) jumpSin1D) *
            localPlusDist Iplus node x)) + δ_smooth < δ ∧
      |∑ i ∈ Iplus,
            gaussianRBF (adaptiveShape ε c C t (scatteredIndicator
              (uniformStencil1D (node i) (h_step i)) (uniformWeights1D (h_step i)) jumpSin1D) *
              ‖x - node i‖) * (jumpSin1D (node i) - jumpSin1D x)| /
          (sideWeightSum Iplus node gaussianRBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil1D (node i) (h_step i))
                (uniformWeights1D (h_step i)) jumpSin1D)) x +
            sideWeightSum Iminus node gaussianRBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil1D (node i) (h_step i))
                (uniformWeights1D (h_step i)) jumpSin1D)) x) ≤ δ_smooth ∧
      smearingThreshold
          (nearBoundCoeff (nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁)
          M_jump (δ - δ_smooth)
          (gaussianRBF (adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node j_star)
            (h_step j_star)) (uniformWeights1D (h_step j_star)) jumpSin1D) *
            localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁ C₂ p ε c R)
          C₂ p (κ * ε) ≤
        interfaceDist {z : ℝ | z - 2 / 3 = 0} x ∧
      pointwiseError jumpSin1D
        (adaptiveShepardInterp (Iplus ∪ Iminus) node (jumpSin1D ∘ node) gaussianRBF
          (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node i) (h_step i))
            (uniformWeights1D (h_step i)) jumpSin1D))) x ≤ δ := by
  have hF : Continuous (fun z : ℝ ↦ z - 2 / 3) := continuous_id.sub continuous_const
  have htrig : ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) w1DNode {z : ℝ | z - 2 / 3 = 0}
      (1 / 4), Real.log (1 / ((2 : ℝ)⁻¹ - w1Dc)) ≤ (1 * w1DInd i) ^ (1 : ℝ) := fun i hi ↦ by
    rw [w1D_near, Finset.mem_singleton] at hi; subst hi; rw [w1D_I1_eq]
    simpa using log_two_inv_sub_ten16_le_one
  have hjump : ∀ i ∈ ({1, 2} : Finset (Fin 4)), |jumpSin1D (w1DNode i) - jumpSin1D (9 / 10)| ≤ 1 :=
    jumpSin1D_jump_le_one_of_Iminus (by norm_num [w1DNode]) (by norm_num [w1DNode])
      (by norm_num [w1DNode]) (by norm_num [w1DNode])
  have herr : pointwiseError jumpSin1D
      (adaptiveShepardInterp ({0, 3} ∪ {1, 2}) w1DNode (jumpSin1D ∘ w1DNode) gaussianRBF
        (fun i ↦ adaptiveShape 10 w1Dc 1 1 (w1DInd i))) (9 / 10) ≤ 3 / 4 := by
    rw [pointwiseError_def, abs_sub_comm]
    refine adaptiveShepard_error_le_of_continuous_sep (j_star := 0) (by decide) hF
      (Finset.mem_insert_self 0 {3}) w1D_localPlus expDecayBound_gaussianRBF_p2
      (fun _ _ ↦ (gaussianRBF_pos _).le) w1Dc_pos (by linarith [w1Dc_lt_hundredth])
      (by norm_num) zero_le_one (by norm_num) (by norm_num) ?_
      (fun _ _ ↦ scatteredIndicator_nonneg _ _ _) htrig zero_le_one hjump
      (gaussianRBF_pos _) w1D_floor_lt w1D_hsmooth_le w1D_hthresh_le
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [w1DNode]
  refine ⟨{0, 3}, {1, 2}, w1DNode, w1DHStep, 9 / 10, 1 / 4, 1, 1, 2, 10, w1Dc, 1, 1, 2, 1,
    3 / 4, 2 / 5, 0, by decide, ?_, ?_, by norm_num, ?_, ?_, ?_,
    Finset.mem_insert_self 0 {3}, w1D_localPlus, expDecayBound_gaussianRBF_p2, w1Dc_pos,
    by linarith [w1Dc_lt_hundredth], by norm_num, zero_le_one, by norm_num, zero_le_one,
    htrig, hjump, w1D_floor_lt, w1D_hsmooth_le, w1D_hthresh_le, herr⟩
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [w1DNode]
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [w1DNode]
  · rw [w1D_near]; exact Finset.singleton_nonempty 1
  · rw [w1D_far]; exact Finset.singleton_nonempty 2
  · refine ⟨0, Finset.mem_insert_self 0 {3}, 3, by simp, by decide, ?_⟩
    change jumpSin1D (17 / 20) ≠ jumpSin1D 1
    rw [jumpSin1D_def, ite_eq_right (by norm_num), jumpSin1D_def, ite_eq_right (by norm_num)]
    have hsin_pos : 0 < Real.sin (Real.pi * (17 / 20)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    simp only [mul_one, Real.sin_pi, sub_zero]
    linarith

private noncomputable def s1DNode : Fin 4 → ℝ := ![88 / 100, 6666 / 10000, 1 / 4, 1]

private noncomputable def s1DHStep : Fin 4 → ℝ := ![1 / 40, 1 / 10000, 1 / 10, 1 / 40]

private noncomputable def s1DInd (i : Fin 4) : ℝ :=
  scatteredIndicator (uniformStencil1D (s1DNode i) (s1DHStep i))
    (uniformWeights1D (s1DHStep i)) jumpSin1D

private lemma s1D_near :
    nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10) = {1} :=
  nearWrongNodes_fin4_one (by norm_num [s1DNode]) (by norm_num [s1DNode])

private lemma s1D_far :
    farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10) = {2} :=
  farWrongNodes_fin4_two (by norm_num [s1DNode]) (by norm_num [s1DNode])

private lemma s1D_localPlus :
    ‖(9 / 10 : ℝ) - s1DNode 0‖ = localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10) :=
  localPlusDist_fin4_pair (by norm_num [s1DNode])

private lemma s1D_phiDen_ge :
    (3 / 4 : ℝ) ≤
      gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
        localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10)) := by
  have hI0 : s1DInd 0 ≤ 1 / 25 := by
    have hpi : 2 * (Real.pi * (1 / 40 : ℝ)) ≤ 1 / 5 := by linarith [Real.pi_lt_four]
    exact (jumpSin1D_I0_le_of_bound (by norm_num) (by norm_num [s1DNode])
      (by norm_num [s1DNode]) (by norm_num [s1DNode]) hpi).trans_eq (by norm_num)
  have hε0_le : adaptiveShape 22 w1Dc 1 1 (s1DInd 0) ≤ 23 := by
    rw [adaptiveShape_def, decayWeight_def, show ((1 : ℝ) * s1DInd 0) ^ (1 : ℝ) = s1DInd 0 by simp]
    have hexp_ge : (24 / 25 : ℝ) ≤ Real.exp (-s1DInd 0) :=
      (by linarith : (24 / 25 : ℝ) ≤ -s1DInd 0 + 1).trans (Real.add_one_le_exp _)
    have hden_ge : (24 / 25 : ℝ) ≤ w1Dc + Real.exp (-s1DInd 0) := by linarith [w1Dc_pos]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans (by norm_num)
  have hlocal : localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10) = 1 / 50 := by
    rw [← s1D_localPlus]; norm_num [s1DNode]
  have harg_nn : 0 ≤ adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10) := by
    rw [adaptiveShape_def]
    exact mul_nonneg (div_nonneg (by norm_num) (add_pos w1Dc_pos (decayWeight_pos _ _ _)).le)
      (localPlusDist_nonneg _ _ _)
  have harg_le : adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10) ≤ 1 / 2 := by
    rw [hlocal]; exact (mul_le_mul_of_nonneg_right hε0_le (by norm_num)).trans (by norm_num)
  calc (3 / 4 : ℝ) = -(1 / 2 : ℝ) ^ 2 + 1 := by norm_num
    _ ≤ gaussianRBF (1 / 2) := Real.add_one_le_exp _
    _ ≤ gaussianRBF _ := antitoneOn_gaussianRBF harg_nn (by norm_num) harg_le

private lemma s1D_Bfar_le :
    farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0}
        (1 / 10)) 1 1 2 22 w1Dc (1 / 10) ≤ 1 / 50 := by
  refine farFloorWeight_singleton_two_le s1D_far ?_
  rw [div_mul_div_comm, le_div_iff₀ (by linarith [w1Dc_pos])]
  linarith [w1Dc_lt_hundredth]

private lemma s1D_floor_lt :
    farErrorFloor 1
        (farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 10)) 1 1 2 22 w1Dc (1 / 10))
        (gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10))) +
      (2 / 5 : ℝ) < 3 / 4 := by
  rw [farErrorFloor_def]
  have h1 : (1 / gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10))) *
        farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 10)) 1 1 2 22 w1Dc (1 / 10) ≤ (1 / (3 / 4)) * (1 / 50) :=
    mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) s1D_phiDen_ge)
      s1D_Bfar_le (farFloorWeight_nonneg _ zero_le_one) (by norm_num)
  linarith

private lemma s1D_hsmooth_le :
    |∑ i ∈ ({0, 3} : Finset (Fin 4)),
          gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd i) * ‖(9 / 10 : ℝ) - s1DNode i‖) *
            (jumpSin1D (s1DNode i) - jumpSin1D (9 / 10))| /
        (sideWeightSum ({0, 3} : Finset (Fin 4)) s1DNode gaussianRBF
            (fun i ↦ adaptiveShape 22 w1Dc 1 1 (s1DInd i)) (9 / 10) +
          sideWeightSum ({1, 2} : Finset (Fin 4)) s1DNode gaussianRBF
            (fun i ↦ adaptiveShape 22 w1Dc 1 1 (s1DInd i)) (9 / 10)) ≤
      (2 / 5 : ℝ) := by
  refine jumpSin1D_smooth_term_le (Finset.mem_insert_self 0 {3}) (by norm_num) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h0 := jumpSin1D_abs_sub_le_right (a := s1DNode 0) (b := 9 / 10)
      (by norm_num [s1DNode]) (by norm_num)
    rw [show |s1DNode 0 - 9 / 10| = 1 / 50 by norm_num [s1DNode]] at h0
    linarith [Real.pi_lt_four]
  · have h3 := jumpSin1D_abs_sub_le_right (a := s1DNode 3) (b := 9 / 10)
      (by norm_num [s1DNode]) (by norm_num)
    rw [show |s1DNode 3 - 9 / 10| = 1 / 10 by norm_num [s1DNode]] at h3
    linarith [Real.pi_lt_four]

private lemma s1D_hthresh_le :
    smearingThreshold
        (nearBoundCoeff (nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode
          {z : ℝ | z - 2 / 3 = 0} (1 / 10)) 1)
        1 (3 / 4 - 2 / 5)
        (gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
          localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10)))
        (farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0}
          (1 / 10)) 1 1 2 22 w1Dc (1 / 10))
        1 2 (3 / 2 * 22) ≤
      interfaceDist {z : ℝ | z - 2 / 3 = 0} (9 / 10) := by
  have h := smearingThreshold_singleton_gaussian_le (κ := 3 / 2) (ε := 22)
    (φ_den := gaussianRBF (adaptiveShape 22 w1Dc 1 1 (s1DInd 0) *
      localPlusDist ({0, 3} : Finset (Fin 4)) s1DNode (9 / 10)))
    (B_far := farFloorWeight (farWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode
      {z : ℝ | z - 2 / 3 = 0} (1 / 10)) 1 1 2 22 w1Dc (1 / 10))
    s1D_near (by linarith [s1D_phiDen_ge, s1D_Bfar_le]) (by norm_num)
  rw [interfaceDist_sub_two_thirds]
  exact h.trans (by norm_num)

private lemma sin_pi_two_thirds : Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 := by
  rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma s1D_part_pos :
    ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10),
      ∀ j ∈ ({2} : Finset (Fin 3)),
        |jumpSin1D (uniformStencil1D (s1DNode i) (s1DHStep i) j) - (1 - Real.sqrt 3 / 2)| ≤
          1 / 1000 := by
  intro i hi j hj
  rw [s1D_near, Finset.mem_singleton] at hi; subst hi
  rw [Finset.mem_singleton] at hj; subst hj
  simp only [uniformStencil1D_def, s1DNode, s1DHStep, Matrix.cons_val]
  rw [jumpSin1D_def, ite_eq_right (by norm_num)]
  have hsub : (1 - Real.sin (Real.pi * (6666 / 10000 + 1 / 10000))) - (1 - Real.sqrt 3 / 2) =
      -(Real.sin (Real.pi * (6666 / 10000 + 1 / 10000)) - Real.sin (Real.pi * (2 / 3))) := by
    rw [sin_pi_two_thirds]; ring
  rw [hsub, abs_neg]
  calc |Real.sin (Real.pi * (6666 / 10000 + 1 / 10000)) - Real.sin (Real.pi * (2 / 3))|
      ≤ Real.pi * |(6666 / 10000 + 1 / 10000 : ℝ) - 2 / 3| := abs_sin_pi_sub_le _ _
    _ ≤ 1 / 1000 := by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_lt_four]

private lemma s1D_part_neg :
    ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10),
      ∀ j ∉ ({2} : Finset (Fin 3)),
        |jumpSin1D (uniformStencil1D (s1DNode i) (s1DHStep i) j) - Real.sqrt 3 / 2| ≤ 1 / 1000 := by
  intro i hi j hj
  rw [s1D_near, Finset.mem_singleton] at hi; subst hi
  fin_cases j
  · rw [show uniformStencil1D (s1DNode 1) (s1DHStep 1) ⟨0, by decide⟩ = 6666 / 10000 by
      simp [uniformStencil1D_def, s1DNode]]
    rw [jumpSin1D_def, ite_eq_left (by norm_num), ← sin_pi_two_thirds]
    exact (abs_sin_pi_sub_le _ _).trans
      (by rw [abs_of_neg (by norm_num)]; linarith [Real.pi_lt_four])
  · rw [show uniformStencil1D (s1DNode 1) (s1DHStep 1) ⟨1, by decide⟩ =
        6666 / 10000 - 1 / 10000 by simp [uniformStencil1D_def, s1DNode, s1DHStep]]
    rw [jumpSin1D_def, ite_eq_left (by norm_num), ← sin_pi_two_thirds]
    exact (abs_sin_pi_sub_le _ _).trans
      (by rw [abs_of_neg (by norm_num)]; linarith [Real.pi_lt_four])
  · exact absurd (Finset.mem_singleton_self 2) hj

private lemma s1D_sum_abs_w : ∑ j : Fin 3, |uniformWeights1D (s1DHStep 1) j| = 4 * 10 ^ 8 := by
  simp [uniformWeights1D_def, s1DHStep, Fin.sum_univ_three]; norm_num

private lemma s1D_sum_A :
    |∑ j ∈ ({2} : Finset (Fin 3)), uniformWeights1D (s1DHStep 1) j| = 10 ^ 8 := by
  simp [uniformWeights1D_def, s1DHStep]; norm_num

private lemma s1D_diff_c : 73 / 100 < |(1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2| := by
  have hsqrt3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h1 : (1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2 = 1 - Real.sqrt 3 := by ring
  rw [h1, abs_of_neg (by linarith)]; linarith

private lemma s1D_part_gap :
    ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10),
      (∑ j : Fin 3, |uniformWeights1D (s1DHStep i) j|) * (1 / 1000 : ℝ) ≤
        |∑ j ∈ ({2} : Finset (Fin 3)), uniformWeights1D (s1DHStep i) j| *
          |(1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2| := by
  intro i hi; rw [s1D_near, Finset.mem_singleton] at hi; subst hi
  rw [s1D_sum_abs_w, s1D_sum_A]; nlinarith [s1D_diff_c]

private lemma s1D_part_trig :
    ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0} (1 / 10),
      Real.log (1 / ((3 / 2 : ℝ)⁻¹ - w1Dc)) ≤
        ((1 : ℝ) * ((localFillScale (uniformStencil1D (s1DNode i) (s1DHStep i)) ^ 2 *
          (|∑ j ∈ ({2} : Finset (Fin 3)), uniformWeights1D (s1DHStep i) j| *
              |(1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2| -
            (∑ j : Fin 3, |uniformWeights1D (s1DHStep i) j|) * (1 / 1000 : ℝ))) ^ 2)) ^
          (1 : ℝ) := by
  intro i hi; rw [s1D_near, Finset.mem_singleton] at hi; subst hi
  have hfill : localFillScale (uniformStencil1D (s1DNode 1) (s1DHStep 1)) = 1 / 10000 := by
    rw [localFillScale_uniformStencil1D, show s1DHStep 1 = 1 / 10000 by rfl,
      abs_of_pos (by norm_num)]
  have hval_ge : 72 / 100 ≤ localFillScale (uniformStencil1D (s1DNode 1) (s1DHStep 1)) ^ 2 *
      (|∑ j ∈ ({2} : Finset (Fin 3)), uniformWeights1D (s1DHStep 1) j| *
          |(1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2| -
        (∑ j : Fin 3, |uniformWeights1D (s1DHStep 1) j|) * (1 / 1000 : ℝ)) := by
    rw [hfill, s1D_sum_A, s1D_sum_abs_w]; nlinarith [s1D_diff_c]
  have hsq_ge : 1 / 2 ≤ (localFillScale (uniformStencil1D (s1DNode 1) (s1DHStep 1)) ^ 2 *
      (|∑ j ∈ ({2} : Finset (Fin 3)), uniformWeights1D (s1DHStep 1) j| *
          |(1 - Real.sqrt 3 / 2) - Real.sqrt 3 / 2| -
        (∑ j : Fin 3, |uniformWeights1D (s1DHStep 1) j|) * (1 / 1000 : ℝ))) ^ 2 := by
    nlinarith
  simpa using log_three_halves_sub_ten16_le_half.trans hsq_ge

/-- Concrete joint intended-domain witness in 1D on `jumpSin1D` directly instantiating every
hypothesis of `adaptiveShepard_error_le_of_stencil_indicators` simultaneously with `gaussianRBF`,
adaptive parameters `c = 10 ^ (-16 : ℝ), C = 1, t = 1`, uniform-stencil weights `uniformWeights1D`,
nonconstant plus-side nodes, and nonempty near and far wrong-side sets. -/
theorem joint_witness_1D_stencil_indicators :
    ∃ (Iplus Iminus : Finset (Fin 4)) (node : Fin 4 → ℝ) (h_step : Fin 4 → ℝ)
      (x R C₁ C₂ p ε c C t κ M_jump δ δ_smooth : ℝ) (j_star : Fin 4)
      (A_part : Fin 4 → Finset (Fin 3)) (cPos cNeg η_osc : Fin 4 → ℝ),
      Disjoint Iplus Iminus ∧
      (∀ i ∈ Iplus, 0 < node i - 2 / 3) ∧
      (∀ i ∈ Iminus, node i - 2 / 3 < 0) ∧
      0 ≤ x - 2 / 3 ∧
      (nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R).Nonempty ∧
      (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R).Nonempty ∧
      (∃ i₁ ∈ Iplus, ∃ i₂ ∈ Iplus, i₁ ≠ i₂ ∧ jumpSin1D (node i₁) ≠ jumpSin1D (node i₂)) ∧
      j_star ∈ Iplus ∧
      ‖x - node j_star‖ = localPlusDist Iplus node x ∧
      ExpDecayBound gaussianRBF C₁ C₂ p ∧
      0 < c ∧ c < κ⁻¹ ∧ 0 < ε ∧ 0 ≤ C ∧ 0 ≤ t ∧ 0 ≤ R ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        ∑ j : Fin 3, uniformWeights1D (h_step i) j = 0) ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        ∀ j ∈ A_part i, |jumpSin1D (uniformStencil1D (node i) (h_step i) j) - cPos i| ≤ η_osc i) ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        ∀ j ∉ A_part i, |jumpSin1D (uniformStencil1D (node i) (h_step i) j) - cNeg i| ≤ η_osc i) ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        (∑ j : Fin 3, |uniformWeights1D (h_step i) j|) * η_osc i ≤
          |∑ j ∈ A_part i, uniformWeights1D (h_step i) j| * |cPos i - cNeg i|) ∧
      (∀ i ∈ nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R,
        Real.log (1 / (κ⁻¹ - c)) ≤
          (C * ((localFillScale (uniformStencil1D (node i) (h_step i)) ^ 2 *
            (|∑ j ∈ A_part i, uniformWeights1D (h_step i) j| * |cPos i - cNeg i| -
              (∑ j : Fin 3, |uniformWeights1D (h_step i) j|) * η_osc i)) ^ 2)) ^ t) ∧
      0 ≤ M_jump ∧
      (∀ i ∈ Iminus, |jumpSin1D (node i) - jumpSin1D x| ≤ M_jump) ∧
      farErrorFloor M_jump
          (farFloorWeight (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁ C₂ p ε c R)
          (gaussianRBF (adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node j_star)
            (h_step j_star)) (uniformWeights1D (h_step j_star)) jumpSin1D) *
            localPlusDist Iplus node x)) + δ_smooth < δ ∧
      |∑ i ∈ Iplus,
            gaussianRBF (adaptiveShape ε c C t (scatteredIndicator
              (uniformStencil1D (node i) (h_step i)) (uniformWeights1D (h_step i)) jumpSin1D) *
              ‖x - node i‖) * (jumpSin1D (node i) - jumpSin1D x)| /
          (sideWeightSum Iplus node gaussianRBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil1D (node i) (h_step i))
                (uniformWeights1D (h_step i)) jumpSin1D)) x +
            sideWeightSum Iminus node gaussianRBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil1D (node i) (h_step i))
                (uniformWeights1D (h_step i)) jumpSin1D)) x) ≤ δ_smooth ∧
      smearingThreshold
          (nearBoundCoeff (nearWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁)
          M_jump (δ - δ_smooth)
          (gaussianRBF (adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node j_star)
            (h_step j_star)) (uniformWeights1D (h_step j_star)) jumpSin1D) *
            localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node {z : ℝ | z - 2 / 3 = 0} R) C₁ C₂ p ε c R)
          C₂ p (κ * ε) ≤
        interfaceDist {z : ℝ | z - 2 / 3 = 0} x ∧
      pointwiseError (fun _ ↦ jumpSin1D x)
        (adaptiveShepardInterp (Iplus ∪ Iminus) node (jumpSin1D ∘ node) gaussianRBF
          (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (uniformStencil1D (node i) (h_step i))
            (uniformWeights1D (h_step i)) jumpSin1D))) x ≤ δ := by
  have hF : Continuous (fun z : ℝ ↦ z - 2 / 3) := continuous_id.sub continuous_const
  have hw0 : ∀ i ∈ nearWrongNodes ({1, 2} : Finset (Fin 4)) s1DNode {z : ℝ | z - 2 / 3 = 0}
      (1 / 10), ∑ j : Fin 3, uniformWeights1D (s1DHStep i) j = 0 := fun i hi ↦ by
    rw [s1D_near, Finset.mem_singleton] at hi; subst hi
    simp [uniformWeights1D_def, s1DHStep, Fin.sum_univ_three]; norm_num
  have hjump : ∀ i ∈ ({1, 2} : Finset (Fin 4)), |jumpSin1D (s1DNode i) - jumpSin1D (9 / 10)| ≤ 1 :=
    jumpSin1D_jump_le_one_of_Iminus (by norm_num [s1DNode]) (by norm_num [s1DNode])
      (by norm_num [s1DNode]) (by norm_num [s1DNode])
  have herr : pointwiseError (fun _ ↦ jumpSin1D (9 / 10))
      (adaptiveShepardInterp ({0, 3} ∪ {1, 2}) s1DNode (jumpSin1D ∘ s1DNode) gaussianRBF
        (fun i ↦ adaptiveShape 22 w1Dc 1 1 (s1DInd i))) (9 / 10) ≤ 3 / 4 := by
    refine adaptiveShepard_error_le_of_stencil_indicators (j_star := 0) (by decide) hF
      (Finset.mem_insert_self 0 {3}) s1D_localPlus expDecayBound_gaussianRBF_p2
      (fun _ _ ↦ (gaussianRBF_pos _).le) w1Dc_pos (by linarith [w1Dc_lt_hundredth])
      (by norm_num) zero_le_one zero_le_one (by norm_num) (by norm_num) ?_
      (fun _ ↦ {2}) hw0 s1D_part_pos s1D_part_neg s1D_part_gap s1D_part_trig zero_le_one hjump
      (gaussianRBF_pos _) s1D_floor_lt s1D_hsmooth_le s1D_hthresh_le
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [s1DNode]
  refine ⟨{0, 3}, {1, 2}, s1DNode, s1DHStep, 9 / 10, 1 / 10, 1, 1, 2, 22, w1Dc, 1, 1, 3 / 2, 1,
    3 / 4, 2 / 5, 0, fun _ ↦ {2}, fun _ ↦ 1 - Real.sqrt 3 / 2, fun _ ↦ Real.sqrt 3 / 2,
    fun _ ↦ 1 / 1000, by decide, ?_, ?_, by norm_num, ?_, ?_, ?_,
    Finset.mem_insert_self 0 {3}, s1D_localPlus, expDecayBound_gaussianRBF_p2, w1Dc_pos,
    by linarith [w1Dc_lt_hundredth], by norm_num, zero_le_one, zero_le_one, by norm_num, hw0,
    s1D_part_pos, s1D_part_neg, s1D_part_gap, s1D_part_trig, zero_le_one, hjump, s1D_floor_lt,
    s1D_hsmooth_le, s1D_hthresh_le, herr⟩
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [s1DNode]
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [s1DNode]
  · rw [s1D_near]; exact Finset.singleton_nonempty 1
  · rw [s1D_far]; exact Finset.singleton_nonempty 2
  · refine ⟨0, Finset.mem_insert_self 0 {3}, 3, by simp, by decide, ?_⟩
    change jumpSin1D (88 / 100) ≠ jumpSin1D 1
    rw [jumpSin1D_def, ite_eq_right (by norm_num), jumpSin1D_def, ite_eq_right (by norm_num)]
    have hsin_pos : 0 < Real.sin (Real.pi * (88 / 100)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    simp only [mul_one, Real.sin_pi, sub_zero]
    linarith

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
