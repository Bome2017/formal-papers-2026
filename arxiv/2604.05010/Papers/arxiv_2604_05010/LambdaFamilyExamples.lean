module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2604_05010.LambdaFamily

/-!
# Selected Values, Limits, Extremality, Rectangle Tile, and Tame Twindragon

This module formalizes the remaining Section 3 benchmarks, asymptotics, and explicit attractors of
`arXiv:2604.05010`:
evaluates all five table entries $(N, \ell) \in \{(2, 0), (2, 1), (2, 2), (5, 2), (5, 4)\}$ and
their quadratic-subfield memberships, proves $\mathrm{AR}_{N, \ell} \le 1/\sqrt{N}$
(attained iff $\ell = 0$) and $\mathrm{AR}_{N, \ell} \to 0$ as $N \to \infty$ or
$\ell \to 2\sqrt{N}$, proves the tame twindragon formulas, and identifies the Hutchinson
attractor of $\{(-i/\sqrt{2})(z \pm 1)\}$ with
$[-1, 1] \times_{\mathbb{C}} [-\sqrt{2}, \sqrt{2}]$.

## Main declarations

- `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure_le_one_div_sqrt`,
  `Papers.arxiv_2604_05010.tendsto_quadTileAspectRatio_atTop`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_tameTwindragon`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_tameTwindragon`,
  `Papers.arxiv_2604_05010.ifsAttractor_neg_I_div_sqrt_two_pm_one`,
  `Papers.arxiv_2604_05010.iUnion_translate_rect_two_zero_eq_univ`: extremality, limits,
  selected table values, tame twindragon, and explicit rectangle attractor/tiling.

## Source correspondence

- Selected values table, limits, rectangle attractor, tame twindragon, and closing remark:
  `Papers.arxiv_2604_05010.quadTileRoot_two_zero`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTile_two_zero`,
  `Papers.arxiv_2604_05010.quadTileRoot_two_one`,
  `Papers.arxiv_2604_05010.inv_quadTileRoot_two_one`,
  `Papers.arxiv_2604_05010.one_sub_inv_quadTileRoot_two_one_sq`,
  `Papers.arxiv_2604_05010.norm_one_sub_inv_quadTileRoot_two_one_sq`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_tameTwindragon`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_tameTwindragon`,
  `Papers.arxiv_2604_05010.quadTileRoot_two_two`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTile_two_two`,
  `Papers.arxiv_2604_05010.quadTileRoot_five_two`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTile_five_two`,
  `Papers.arxiv_2604_05010.quadTileRoot_five_four`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTile_five_four`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure_zero`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure_le_one_div_sqrt`,
  `Papers.arxiv_2604_05010.tendsto_quadTileAspectRatio_atTop`,
  `Papers.arxiv_2604_05010.ifsAttractor_neg_I_div_sqrt_two_pm_one`,
  `Papers.arxiv_2604_05010.iUnion_translate_rect_two_zero_eq_univ`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05010

section SelectedValuesLimitsAndSpecialTiles

open Set Filter Topology TopologicalSpace
open scoped Real

/-- Purely imaginary root $\lambda_{N, 0} = i\sqrt{N}$ at $\ell = 0$. -/
theorem quadTileRoot_zero (N : ℕ) : quadTileRoot N 0 = Complex.I * √(N : ℝ) := by
  have hrad : √(4 * (N : ℝ) - ((0 : ℤ) : ℝ) ^ 2) = 2 * √(N : ℝ) := by
    rw [show 4 * (N : ℝ) - ((0 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ 2 * (N : ℝ) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [quadTileRoot_def, hrad]
  push_cast
  ring

/-- At $\ell = 0$ ($N \ge 2$), the aspect ratio equals $1 / \sqrt{N}$. -/
theorem measureAspectRatio_quadTileMeasure_zero {N : ℕ} (hN : 2 ≤ N) :
    measureAspectRatio (quadTileMeasure (ℓ := 0) hN (by omega)) = 1 / √(N : ℝ) := by
  rw [measureAspectRatio_quadTileMeasure (ℓ := 0) hN (by omega)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hS : √(((N : ℝ) + 1) ^ 2 - ((0 : ℤ) : ℝ) ^ 2) = (N : ℝ) + 1 := by
    rw [Int.cast_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by positivity)]
  have hfrac : ((N : ℝ) + 1 - ((N : ℝ) - 1)) / ((N : ℝ) + 1 + ((N : ℝ) - 1)) = 1 / (N : ℝ) := by
    rw [div_eq_div_iff (by linarith) hN_pos.ne']
    ring
  rw [hS, hfrac, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- **Extremality of $\ell = 0$ for fixed $N \ge 2$**: for every $\ell \in \mathbb{Z}$
with $\ell^2 < 4 N$, $\mathrm{AR}_{N, \ell} \le 1 / \sqrt{N}$, with equality if and only if
$\ell = 0$. -/
theorem measureAspectRatio_quadTileMeasure_le_one_div_sqrt {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    measureAspectRatio (quadTileMeasure hN hdisc) ≤ 1 / √(N : ℝ) ∧
      (measureAspectRatio (quadTileMeasure hN hdisc) = 1 / √(N : ℝ) ↔ ℓ = 0) := by
  have : NeZero N := ⟨by omega⟩
  have hnorm_a : ‖(quadTileRoot N ℓ)⁻¹‖ = 1 / √(N : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (quadTileRoot N ℓ)⁻¹), norm_inv_quadTileRoot_sq hdisc,
      one_div, Real.sqrt_inv]
  rw [quadTileMeasure_eq_ifsSelfSimilarMeasure, ← hnorm_a]
  refine ⟨measureAspectRatio_le_norm_of_rot_one_of_digitAnisotropy_eq_one
      (norm_inv_quadTileRoot_pos hN hdisc) (norm_inv_quadTileRoot_lt_one hN hdisc)
      (fun _ ↦ norm_one) (fun _ ↦ rfl) (sum_quadTileCenteredDigits hN)
      (exists_quadTileCenteredDigits_ne_zero hN) (fun _ ↦ rfl)
      (digitAnisotropy_quadTileCenteredDigits hN), ?_⟩
  rw [measureAspectRatio_eq_norm_iff_re_eq_zero
      (norm_inv_quadTileRoot_pos hN hdisc) (norm_inv_quadTileRoot_lt_one hN hdisc)
      (fun _ ↦ norm_one) (fun _ ↦ rfl) (sum_quadTileCenteredDigits hN)
      (exists_quadTileCenteredDigits_ne_zero hN) (fun _ ↦ rfl)
      (digitAnisotropy_quadTileCenteredDigits hN),
    Complex.inv_re, (quadTileRoot_properties hdisc).1, Complex.normSq_eq_norm_sq,
    (quadTileRoot_properties hdisc).2.2.2.2]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp [div_eq_zero_iff, hN0]

/-- **Asymptotic elongation as $N \to \infty$ for fixed $\ell$**:
$\mathrm{AR}_{N, \ell} \to 0$ as $N \to \infty$. -/
theorem tendsto_quadTileAspectRatio_atTop (ℓ : ℤ) :
    Tendsto
      (fun N : ℕ ↦
        √((√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) - ((N : ℝ) - 1)) /
          (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) + ((N : ℝ) - 1))))
      atTop (𝓝 0) := by
  have hup : ∀ᶠ N : ℕ in atTop,
      √((√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) - ((N : ℝ) - 1)) /
          (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) + ((N : ℝ) - 1))) ≤
        1 / √(N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set S : ℝ := √(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_le : S ≤ (N : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ℓ : ℝ)])
    have hden : 0 < S + ((N : ℝ) - 1) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hq_le : (S - ((N : ℝ) - 1)) / (S + ((N : ℝ) - 1)) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ hden hN_pos]
      have hid : 1 * (S + ((N : ℝ) - 1)) - (S - ((N : ℝ) - 1)) * (N : ℝ) =
          ((N : ℝ) - 1) * ((N : ℝ) + 1 - S) := by ring
      nlinarith
    conv_rhs => rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt hq_le
  have htend_inv : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ (one_div _).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hup

/-- **Degenerate horizontal limit as $x \to 2\sqrt{N}$ for fixed $N \ge 2$**: along real trace
parameter $x \to 2\sqrt{N}$ from below, both the aspect ratio formula and
$-\frac{1}{2}\arg(\lambda^2 - 1)$ tend to $0$. -/
theorem tendsto_quadTileAspectRatio_and_angle_two_sqrt {N : ℕ} (hN : 2 ≤ N) :
    let z : ℝ → ℂ := fun x ↦
      (((x ^ 2 - 2 * (N : ℝ) - 2 : ℝ) : ℂ) +
        Complex.I * (((x * √(4 * (N : ℝ) - x ^ 2) : ℝ) : ℂ))) / 2
    Tendsto
        (fun x : ℝ ↦
          √((√(((N : ℝ) + 1) ^ 2 - x ^ 2) - ((N : ℝ) - 1)) /
            (√(((N : ℝ) + 1) ^ 2 - x ^ 2) + ((N : ℝ) - 1))))
        (𝓝[<] (2 * √(N : ℝ))) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ -Complex.arg (z x) / 2) (𝓝[<] (2 * √(N : ℝ))) (𝓝 0) := by
  intro z
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set x₀ : ℝ := 2 * √(N : ℝ)
  have hx₀_sq : x₀ ^ 2 = 4 * (N : ℝ) := by
    dsimp [x₀]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hS₀ : √(((N : ℝ) + 1) ^ 2 - x₀ ^ 2) = (N : ℝ) - 1 := by
    rw [hx₀_sq, show ((N : ℝ) + 1) ^ 2 - 4 * (N : ℝ) = ((N : ℝ) - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  constructor
  · have hS_cont : Continuous (fun x : ℝ ↦ √(((N : ℝ) + 1) ^ 2 - x ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    have hq_cont : ContinuousAt
        (fun x : ℝ ↦
          (√(((N : ℝ) + 1) ^ 2 - x ^ 2) - ((N : ℝ) - 1)) /
            (√(((N : ℝ) + 1) ^ 2 - x ^ 2) + ((N : ℝ) - 1))) x₀ :=
      (hS_cont.continuousAt.sub continuousAt_const).div
        (hS_cont.continuousAt.add continuousAt_const) (by rw [hS₀]; linarith)
    have hf_cont : ContinuousAt
        (fun x : ℝ ↦
          √((√(((N : ℝ) + 1) ^ 2 - x ^ 2) - ((N : ℝ) - 1)) /
            (√(((N : ℝ) + 1) ^ 2 - x ^ 2) + ((N : ℝ) - 1)))) x₀ :=
      Real.continuous_sqrt.continuousAt.comp hq_cont
    have hf₀ :
        √((√(((N : ℝ) + 1) ^ 2 - x₀ ^ 2) - ((N : ℝ) - 1)) /
          (√(((N : ℝ) + 1) ^ 2 - x₀ ^ 2) + ((N : ℝ) - 1))) = 0 := by
      rw [hS₀, sub_self, zero_div, Real.sqrt_zero]
    exact hf₀ ▸ hf_cont.tendsto.mono_left nhdsWithin_le_nhds
  · have hz_cont : Continuous z := by
      dsimp [z]
      fun_prop
    have hz₀ : z x₀ = (((N : ℝ) - 1 : ℝ) : ℂ) := by
      dsimp [z]
      rw [hx₀_sq, sub_self, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, mul_zero, add_zero]
      push_cast
      ring
    have hz₀_slit : z x₀ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hz₀]; simp; linarith))
    have harg_cont : ContinuousAt (fun x : ℝ ↦ -Complex.arg (z x) / 2) x₀ :=
      (((Complex.continuousAt_arg hz₀_slit).comp hz_cont.continuousAt).neg).div_const 2
    have harg₀ : -Complex.arg (z x₀) / 2 = 0 := by
      rw [hz₀, Complex.arg_ofReal_of_nonneg (by linarith)]
      ring
    exact harg₀ ▸ harg_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Specialization at $(N, \ell) = (2, 0)$**: $\lambda_{2, 0} = i\sqrt{2}$ and contraction
$\lambda_{2, 0}^{-1} = -i/\sqrt{2}$. -/
theorem quadTileRoot_two_zero :
    quadTileRoot 2 0 = Complex.I * √2 ∧
      (quadTileRoot 2 0)⁻¹ = -Complex.I / √2 := by
  have hr : quadTileRoot 2 0 = Complex.I * √2 := by simpa using quadTileRoot_zero 2
  refine ⟨hr, ?_⟩
  rw [hr]
  apply inv_eq_of_mul_eq_one_right
  have hs2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  calc (Complex.I * (√2 : ℂ)) * (-Complex.I / (√2 : ℂ))
      = -(Complex.I ^ 2) * ((√2 : ℂ) / (√2 : ℂ)) := by ring
    _ = 1 := by rw [Complex.I_sq, div_self hs2]; ring

/-- Aspect ratio $\mathrm{AR}_{2, 0} = 1 / \sqrt{2}$ for $(N, \ell) = (2, 0)$. -/
theorem measureAspectRatio_quadTile_two_zero :
    measureAspectRatio (quadTileMeasure (le_rfl : 2 ≤ 2) (by decide : (0 : ℤ) ^ 2 < 4 * 2)) =
      1 / √2 := by
  simpa using measureAspectRatio_quadTileMeasure_zero (le_rfl : 2 ≤ 2)

/-- **Tame twindragon root $(N, \ell) = (2, 1)$**: $\lambda_{2, 1} = \frac{1 + i\sqrt{7}}{2}$. -/
theorem quadTileRoot_two_one : quadTileRoot 2 1 = (1 + Complex.I * √7) / 2 := by
  rw [quadTileRoot_def]
  norm_num
  ring

/-- **Tame twindragon contraction**: $\lambda_{2, 1}^{-1} = \frac{1 - i\sqrt{7}}{4}$. -/
theorem inv_quadTileRoot_two_one : (quadTileRoot 2 1)⁻¹ = (1 - Complex.I * √7) / 4 := by
  rw [quadTileRoot_two_one]
  apply inv_eq_of_mul_eq_one_right
  have hs7 : (√7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  calc ((1 + Complex.I * (√7 : ℂ)) / 2) * ((1 - Complex.I * (√7 : ℂ)) / 4)
      = (1 - Complex.I ^ 2 * (√7 : ℂ) ^ 2) / 8 := by ring
    _ = 1 := by rw [Complex.I_sq, hs7]; norm_num

/-- **Tame twindragon denominator**: $1 - \lambda_{2, 1}^{-2} = \frac{11 + i\sqrt{7}}{8}$. -/
theorem one_sub_inv_quadTileRoot_two_one_sq :
    1 - ((quadTileRoot 2 1)⁻¹) ^ 2 = (11 + Complex.I * √7) / 8 := by
  rw [inv_quadTileRoot_two_one]
  have hs7 : (√7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  calc (1 : ℂ) - ((1 - Complex.I * (√7 : ℂ)) / 4) ^ 2
      = (16 - (1 - 2 * Complex.I * (√7 : ℂ) + Complex.I ^ 2 * (√7 : ℂ) ^ 2)) / 16 := by ring
    _ = (11 + Complex.I * (√7 : ℂ)) / 8 := by rw [Complex.I_sq, hs7]; ring

/-- **Tame twindragon denominator norm**: $\|1 - \lambda_{2, 1}^{-2}\| = \sqrt{2}$. -/
theorem norm_one_sub_inv_quadTileRoot_two_one_sq :
    ‖1 - ((quadTileRoot 2 1)⁻¹) ^ 2‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    one_sub_inv_quadTileRoot_two_one_sq]
  have hre : ((11 + Complex.I * (√7 : ℂ)) / 8).re = 11 / 8 := by simp
  have him : ((11 + Complex.I * (√7 : ℂ)) / 8).im = √7 / 8 := by simp
  rw [Complex.normSq_apply, hre, him]
  congr 1
  calc (11 : ℝ) / 8 * (11 / 8) + √7 / 8 * (√7 / 8)
      = (121 + (√7) ^ 2) / 64 := by ring
    _ = 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num

/-- **Tame twindragon squared aspect ratio**:
$\mathrm{AR}_{2, 1}^2 = \frac{2\sqrt{2} - 1}{2\sqrt{2} + 1} = \frac{9 - 4\sqrt{2}}{7}$. -/
theorem sq_measureAspectRatio_tameTwindragon :
    let μ := quadTileMeasure (le_rfl : 2 ≤ 2) (by decide : (1 : ℤ) ^ 2 < 4 * 2)
    (measureAspectRatio μ) ^ 2 = (2 * √2 - 1) / (2 * √2 + 1) ∧
      (measureAspectRatio μ) ^ 2 = (9 - 4 * √2) / 7 := by
  intro μ
  have h1 : (measureAspectRatio μ) ^ 2 = (2 * √2 - 1) / (2 * √2 + 1) := by
    rw [sq_measureAspectRatio_quadTileMeasure]
    have hrad : √((((2 : ℕ) : ℝ) + 1) ^ 2 - ((1 : ℤ) : ℝ) ^ 2) = 2 * √2 := by
      rw [show (((2 : ℕ) : ℝ) + 1) ^ 2 - ((1 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hrad]
    norm_num
  refine ⟨h1, h1.trans ?_⟩
  have hden : 2 * √2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]
  calc (2 * √2 - 1) * 7
      = 14 * √2 - 7 := by ring
    _ = 9 - 4 * √2 + 18 * √2 - 8 * (√2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    _ = (9 - 4 * √2) * (2 * √2 + 1) := by ring

/-- **Tame twindragon quadratic subfield membership**:
$\mathrm{AR}_{2, 1}^2 \in \mathbb{Q}(\sqrt{2})$. -/
theorem isRatSqrt_sq_measureAspectRatio_tameTwindragon :
    Real.IsRatSqrt 2
      ((measureAspectRatio
        (quadTileMeasure (le_rfl : 2 ≤ 2) (by decide : (1 : ℤ) ^ 2 < 4 * 2))) ^ 2) := by
  rw [sq_measureAspectRatio_tameTwindragon.2, Real.isRatSqrt_iff]
  exact ⟨9 / 7, -4 / 7, by push_cast; ring⟩

/-- Scale-invariance bridge for Bandt's $\pm 1$-digit tame twindragon IFS
$\{a(z \pm 1)\}$ ($a = (1 - i\sqrt{7})/4$): its invariant self-similar measure has the
same aspect ratio as `Papers.arxiv_2604_05010.quadTileMeasure` at $(2, 1)$. -/
theorem measureAspectRatio_tameTwindragon_pm_one :
    let hN : 2 ≤ 2 := le_rfl
    let hdisc : (1 : ℤ) ^ 2 < 4 * (2 : ℤ) := by decide
    measureAspectRatio
        (ifsSelfSimilarMeasure (s := fun _ : Fin 2 ↦ (1 : ℂ))
          (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one) ![(-1 : ℂ), 1]
          (fun _ ↦ true)) =
      measureAspectRatio (quadTileMeasure hN hdisc) := by
  intro hN hdisc
  set t_pm : Fin 2 → ℂ := ![(-1 : ℂ), 1]
  have hsum : ∑ k : Fin 2, t_pm k = 0 := by simp [t_pm, Fin.sum_univ_two]
  have hne : ∃ k : Fin 2, t_pm k ≠ 0 := ⟨0, by simp [t_pm]⟩
  have hκ : digitAnisotropy t_pm = 1 := by
    rw [digitAnisotropy_eq_div_sum]
    have hnum : (∑ k : Fin 2, (t_pm k) ^ 2) = 2 := by
      simp only [t_pm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hden : (∑ k : Fin 2, ‖t_pm k‖ ^ 2) = 2 := by
      simp only [t_pm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg,
        norm_one]
      norm_num
    rw [hnum, hden]
    norm_num
  rw [quadTileMeasure_eq_ifsSelfSimilarMeasure,
    measureAspectRatio_of_rot_one (norm_inv_quadTileRoot_pos hN hdisc)
      (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one) (fun _ ↦ rfl) hsum hne
      (fun _ ↦ rfl),
    measureAspectRatio_of_rot_one (norm_inv_quadTileRoot_pos hN hdisc)
      (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one) (fun _ ↦ rfl)
      (sum_quadTileCenteredDigits hN) (exists_quadTileCenteredDigits_ne_zero hN) (fun _ ↦ rfl),
    hκ, digitAnisotropy_quadTileCenteredDigits hN]

/-- **Specialization at $(N, \ell) = (2, 2)$ (Twin Dragon)**: $\lambda_{2, 2} = 1 + i$. -/
theorem quadTileRoot_two_two : quadTileRoot 2 2 = 1 + Complex.I := by
  rw [quadTileRoot_two 2]
  norm_num

/-- **Specialization at $(N, \ell) = (2, 2)$ (Twin Dragon)**: $\mathrm{AR}_{2, 2} = 1/\varphi \in
\mathbb{Q}(\sqrt{5})$. -/
theorem measureAspectRatio_quadTile_two_two :
    let μ := quadTileMeasure (le_rfl : 2 ≤ 2) (by decide : (2 : ℤ) ^ 2 < 4 * 2)
    measureAspectRatio μ = 1 / Real.goldenRatio ∧ Real.IsRatSqrt 5 (measureAspectRatio μ) := by
  intro μ
  have har : measureAspectRatio μ = (Real.metallicRatio 1)⁻¹ :=
    measureAspectRatio_quadTileMeasure_sq_add_one_two (le_rfl : 1 ≤ 1)
  refine ⟨?_, ?_⟩
  · rw [har, Real.metallicRatio_one, one_div]
  · rw [har]
    simpa using Real.isRatSqrt_inv_metallicRatio 1

/-- **Specialization at $(N, \ell) = (5, 2)$**: $\lambda_{5, 2} = 1 + 2 i$. -/
theorem quadTileRoot_five_two : quadTileRoot 5 2 = 1 + 2 * Complex.I := by
  rw [quadTileRoot_two 5,
    show ((5 : ℕ) : ℝ) - 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  push_cast
  ring

/-- **Specialization at $(N, \ell) = (5, 2)$**: $\mathrm{AR}_{5, 2} = \sqrt{2} - 1 \in
\mathbb{Q}(\sqrt{2})$. -/
theorem measureAspectRatio_quadTile_five_two :
    let μ := quadTileMeasure (by decide : 2 ≤ 5) (by decide : (2 : ℤ) ^ 2 < 4 * 5)
    measureAspectRatio μ = √2 - 1 ∧ Real.IsRatSqrt 2 (measureAspectRatio μ) := by
  intro μ
  have har : measureAspectRatio μ = √2 - 1 :=
    (measureAspectRatio_quadTileMeasure_sq_add_one_two (by decide : 1 ≤ 2)).trans
      Real.inv_metallicRatio_two
  exact ⟨har, har ▸ Real.isRatSqrt_iff.mpr ⟨-1, 1, by push_cast; ring⟩⟩

/-- **Specialization at $(N, \ell) = (5, 4)$**: $\lambda_{5, 4} = 2 + i$. -/
theorem quadTileRoot_five_four : quadTileRoot 5 4 = 2 + Complex.I := by
  rw [quadTileRoot_def, show 4 * ((5 : ℕ) : ℝ) - ((4 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]
  push_cast
  ring

/-- **Specialization at $(N, \ell) = (5, 4)$**: $\mathrm{AR}_{5, 4} = 1 / \varphi^3 \in
\mathbb{Q}(\sqrt{5})$. -/
theorem measureAspectRatio_quadTile_five_four :
    let μ := quadTileMeasure (by decide : 2 ≤ 5) (by decide : (4 : ℤ) ^ 2 < 4 * 5)
    measureAspectRatio μ = 1 / Real.goldenRatio ^ 3 ∧
      Real.IsRatSqrt 5 (measureAspectRatio μ) := by
  intro μ
  have hsq : (measureAspectRatio μ) ^ 2 = ((Real.metallicRatio 4)⁻¹) ^ 2 := by
    rw [sq_measureAspectRatio_quadTileMeasure, Real.inv_metallicRatio_sq_eq_div]
    have h1 : (((5 : ℕ) : ℝ) + 1) ^ 2 - ((4 : ℤ) : ℝ) ^ 2 = ((4 : ℕ) : ℝ) ^ 2 + 4 := by norm_num
    have h2 : ((5 : ℕ) : ℝ) - 1 = ((4 : ℕ) : ℝ) := by norm_num
    rw [h1, h2]
  have har : measureAspectRatio μ = (Real.metallicRatio 4)⁻¹ := by
    rw [← Real.sqrt_sq (measureAspectRatio_nonneg μ), hsq,
      Real.sqrt_sq (Real.inv_metallicRatio_pos 4).le]
  refine ⟨?_, ?_⟩
  · rw [har, Real.inv_metallicRatio_four_eq_inv_goldenRatio_cube, one_div]
  · rw [har, Real.inv_metallicRatio_four, Real.isRatSqrt_iff]
    exact ⟨-2, 1, by push_cast; ring⟩

/-- Strict contraction $\|-i / \sqrt{2}\| < 1$ for the $(N, \ell) = (2, 0)$ rectangle IFS. -/
theorem norm_neg_I_div_sqrt_two_lt_one : ‖(-Complex.I / (√2 : ℂ))‖ < 1 := by
  rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr two_pos), div_lt_one (Real.sqrt_pos.mpr two_pos)]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- **Explicit Rectangle Attractor Theorem at $(N, \ell) = (2, 0)$**: for the
two-branch similarity IFS $f_{0, 1}(z) = \frac{-i}{\sqrt{2}}(z \mp 1)$, the unique compact
Hutchinson attractor equals the axis-aligned rectangle $[-1, 1] \times_{\mathbb{C}}
[-\sqrt{2}, \sqrt{2}]$. -/
theorem ifsAttractor_neg_I_div_sqrt_two_pm_one :
    (ifsAttractor (s := fun _ : Fin 2 ↦ (1 : ℂ)) norm_neg_I_div_sqrt_two_lt_one (fun _ ↦ norm_one)
        ![(-1 : ℂ), 1] (fun _ ↦ true) : Set ℂ) =
      Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-√2) √2 := by
  set R : Set ℂ := Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-√2) √2
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  let B : NonemptyCompacts ℂ :=
    ⟨⟨R, isCompact_Icc.reProdIm isCompact_Icc⟩,
      ⟨0, Complex.mem_reProdIm.mpr
        ⟨⟨by norm_num, by norm_num⟩, ⟨by simp, by simp⟩⟩⟩⟩
  have hmul_eq : ∀ u : ℂ, (-Complex.I / (√2 : ℂ)) * u =
      ((u.im / √2 : ℝ) : ℂ) + ((-u.re / √2 : ℝ) : ℂ) * Complex.I := fun u ↦ by
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
  have hmul_re : ∀ u : ℂ, ((-Complex.I / (√2 : ℂ)) * u).re = u.im / √2 := fun u ↦ by
    rw [hmul_eq]; simp
  have hmul_im : ∀ u : ℂ, ((-Complex.I / (√2 : ℂ)) * u).im = -u.re / √2 := fun u ↦ by
    rw [hmul_eq]; simp
  have hunion :
      (⋃ k : Fin 2,
        simIFS (-Complex.I / (√2 : ℂ)) (fun _ ↦ 1) ![(-1 : ℂ), 1] (fun _ ↦ true) k '' R) = R := by
    ext w
    simp only [R, mem_iUnion, mem_image, simIFS_apply, simBranch_true, one_mul,
      Complex.mem_reProdIm]
    constructor
    · rintro ⟨k, z, ⟨⟨hz_re1, hz_re2⟩, ⟨hz_im1, hz_im2⟩⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hmul_re]
        have him_eq : (z + ![(-1 : ℂ), 1] k).im = z.im := by fin_cases k <;> simp
        rw [him_eq, mem_Icc, le_div_iff₀ hs2_pos, div_le_iff₀ hs2_pos]
        exact ⟨by linarith, by linarith⟩
      · rw [hmul_im]
        fin_cases k
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re, Complex.neg_re,
            Complex.one_re, mem_Icc, le_div_iff₀ hs2_pos, div_le_iff₀ hs2_pos]
          exact ⟨by nlinarith, by nlinarith⟩
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.add_re,
            Complex.one_re, mem_Icc, le_div_iff₀ hs2_pos, div_le_iff₀ hs2_pos]
          exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨hw_re1, hw_re2⟩, ⟨hw_im1, hw_im2⟩⟩
      by_cases hw0 : 0 ≤ w.im
      · refine ⟨0, ((1 - √2 * w.im : ℝ) : ℂ) + ((√2 * w.re : ℝ) : ℂ) * Complex.I,
          ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, ⟨by simp; nlinarith, by simp; nlinarith⟩⟩, ?_⟩
        apply Complex.ext
        · rw [hmul_re]
          simp [mul_div_cancel_left₀ _ hs2_pos.ne']
        · rw [hmul_im]
          simp [mul_div_cancel_left₀ _ hs2_pos.ne']
      · push Not at hw0
        refine ⟨1, ((-1 - √2 * w.im : ℝ) : ℂ) + ((√2 * w.re : ℝ) : ℂ) * Complex.I,
          ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, ⟨by simp; nlinarith, by simp; nlinarith⟩⟩, ?_⟩
        apply Complex.ext
        · rw [hmul_re]
          simp [mul_div_cancel_left₀ _ hs2_pos.ne']
        · rw [hmul_im]
          simp [mul_div_cancel_left₀ _ hs2_pos.ne']
  exact (congrArg SetLike.coe (eq_ifsAttractor_of_iUnion_image_eq
    norm_neg_I_div_sqrt_two_lt_one (fun _ ↦ norm_one) ![(-1 : ℂ), 1] (fun _ ↦ true) (B := B)
    hunion)).symm

/-- The rectangle attractor $[-1, 1] \times_{\mathbb{C}} [-\sqrt{2}, \sqrt{2}]$ tiles
$\mathbb{C}$ by translations along $(2\mathbb{Z}) \times (2\sqrt{2}\,i\,\mathbb{Z})$. -/
theorem iUnion_translate_rect_two_zero_eq_univ :
    (⋃ m : ℤ × ℤ,
      (fun w : ℂ ↦
        w + (((2 * m.1 : ℤ) : ℝ) : ℂ) +
          ((((2 * m.2 : ℤ) : ℝ) * √2) : ℂ) * Complex.I) ''
        (Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-√2) √2)) = Set.univ := by
  ext z
  simp only [mem_iUnion, mem_image, Complex.mem_reProdIm, mem_Icc, mem_univ, iff_true]
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  let m₁ : ℤ := ⌊(z.re + 1) / 2⌋
  let m₂ : ℤ := ⌊(z.im / √2 + 1) / 2⌋
  have hm₁_le : (m₁ : ℝ) ≤ (z.re + 1) / 2 := Int.floor_le _
  have hm₁_lt : (z.re + 1) / 2 < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm₂_le : (m₂ : ℝ) ≤ (z.im / √2 + 1) / 2 := Int.floor_le _
  have hm₂_lt : (z.im / √2 + 1) / 2 < (m₂ : ℝ) + 1 := Int.lt_floor_add_one _
  let w : ℂ :=
    ((z.re - 2 * (m₁ : ℝ) : ℝ) : ℂ) + ((z.im - 2 * (m₂ : ℝ) * √2 : ℝ) : ℂ) * Complex.I
  refine ⟨(m₁, m₂), w, ⟨⟨by simp [w]; linarith, by simp [w]; linarith⟩, ?_⟩, ?_⟩
  · have him_lo : -√2 ≤ z.im - 2 * (m₂ : ℝ) * √2 := by
      have h := (le_div_iff₀ hs2_pos).mp (show (2 * (m₂ : ℝ) - 1) ≤ z.im / √2 by linarith)
      linarith
    have him_hi : z.im - 2 * (m₂ : ℝ) * √2 ≤ √2 := by
      have h := (div_le_iff₀ hs2_pos).mp (show z.im / √2 ≤ 2 * (m₂ : ℝ) + 1 by linarith)
      linarith
    exact ⟨by simpa [w] using him_lo, by simpa [w] using him_hi⟩
  · apply Complex.ext <;> simp [w, Int.cast_mul, Int.cast_ofNat]

end SelectedValuesLimitsAndSpecialTiles

end Papers.arxiv_2604_05010

