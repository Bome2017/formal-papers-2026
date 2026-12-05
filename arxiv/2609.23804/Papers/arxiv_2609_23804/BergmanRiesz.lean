module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2609_23804.CircleHarmonic
public import Papers.arxiv_2609_23804.HyperbolicDisk
public import Papers.arxiv_2609_23804.MeasureModel

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases

/-!
# Bergman Reproducing-Kernel Space, Riesz Sequences, and Boundary Nets

Formalization of Section 4 (first half: `lem:4-1`, `lem:4-2`, `prop:4-3`) of James Tian,
*Normalized Orbit Frames and Essential Spectrum* (`arXiv:2609.23804`):

1. **Weighted Bergman-type RKHS `BergmanSpace`** (`eq:4-1`): the weighted power-series Hilbert
   space on the open unit disk with reproducing kernel `B(z, w) = (1 - z * conj w)⁻¹ ^ 3` and
   unit-norm normalized kernel vectors `bergmanNormKernel w`.
2. **Kernel inner-product identity** (`lem:4-1`, `eq:4-2`):
   `‖⟪bergmanNormKernel z, bergmanNormKernel w⟫_ℂ‖ = 1 / Real.cosh (poincareDist z w / 2) ^ 3`.
3. **Riesz sequence from hyperbolic separation** (`lem:4-2`, `eq:4-3`): there exists `M > 2`
   such that every `M`-separated family in `Metric.ball (0 : ℂ) 1` induces a
   `(1 / 2, 3 / 2)`-Riesz sequence of normalized Bergman kernels.
4. **Maximal `M`-separated nets in boundary sectors** (`prop:4-3`, `eq:4-4`): for every `M > 0`
   and closed `E ⊆ Metric.sphere (0 : ℂ) 1` of positive Haar measure, existence of a countable
   `M`-separated subset `Λ ⊆ gammaSector E` with no interior accumulation points, boundary
   accumulation set `E`, and two-sided `t ^ 2` mass-accumulation bounds.

## Main declarations

- `bergmanWeight`, `bergmanSpaceWeight`, `bergmanSpaceWeight_pos`, `bergmanSpaceWeight_summable`,
  `BergmanSpace`, `bergmanNormKernel`, `inner_bergmanNormKernel_eq`, `norm_bergmanNormKernel_eq_one`
- `norm_inner_bergmanNormKernel`
- `exists_poincareSep_isRieszSequence_bergman`
- `gammaSector`, `massAccum`, `exists_maximal_poincareSep_gammaSector`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`, Section 4, lines 906–1292):

- `\label{eq:4-1}`: `bergmanWeight`, `bergmanSpaceWeight`, `BergmanSpace`, `bergmanNormKernel`,
  `inner_bergmanNormKernel_eq`, `norm_bergmanNormKernel_eq_one`.
- `\label{lem:4-1}` & `\label{eq:4-2}`: `norm_inner_bergmanNormKernel`.
- `\label{lem:4-2}` & `\label{eq:4-3}`: `exists_poincareSep_isRieszSequence_bergman`.
- `\label{prop:4-3}` & `\label{eq:4-4}`: `gammaSector`, `massAccum`,
  `exists_maximal_poincareSep_gammaSector`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_23804

/-! ### 1. Bergman reproducing-kernel Hilbert space (`eq:4-1`) -/

section BergmanSpace

/-- Taylor coefficients `b_n = (n + 1)(n + 2) / 2` of `(1 - u)⁻³` (`eq:4-1`). -/
@[expose] noncomputable def bergmanWeight (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) * (n + 2 : ℝ)) / 2

/-- Definitional equation for `bergmanWeight`. -/
theorem bergmanWeight_def (n : ℕ) :
    bergmanWeight n = ((n + 1 : ℝ) * (n + 2 : ℝ)) / 2 := rfl

/-- Positivity of `bergmanWeight n`. -/
theorem bergmanWeight_pos (n : ℕ) : 0 < bergmanWeight n := by
  rw [bergmanWeight_def]
  positivity

/-- Power-series space weight `w_n = b_n⁻¹ = 2 / ((n + 1)(n + 2))` for `BergmanSpace`. -/
@[expose] noncomputable def bergmanSpaceWeight (n : ℕ) : ℝ :=
  2 / ((n + 1 : ℝ) * (n + 2 : ℝ))

/-- Definitional equation for `bergmanSpaceWeight`. -/
theorem bergmanSpaceWeight_def (n : ℕ) :
    bergmanSpaceWeight n = 2 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := rfl

/-- Positivity of `bergmanSpaceWeight n`. -/
theorem bergmanSpaceWeight_pos (n : ℕ) : 0 < bergmanSpaceWeight n := by
  rw [bergmanSpaceWeight_def]
  positivity

/-- Reciprocal relation `1 / bergmanSpaceWeight n = bergmanWeight n`. -/
theorem one_div_bergmanSpaceWeight_eq (n : ℕ) :
    1 / bergmanSpaceWeight n = bergmanWeight n := by
  rw [bergmanSpaceWeight_def, bergmanWeight_def, one_div_div]

private lemma bergmanWeight_succ_sub (n : ℕ) :
    bergmanWeight (n + 1) - bergmanWeight n = (n + 2 : ℝ) := by
  rw [bergmanWeight_def, bergmanWeight_def]
  push_cast
  ring

private lemma summable_bergmanWeight_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ bergmanWeight n * r ^ n) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [hn0]
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hrq : r < q := by dsimp [q]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ (((n + 3 : ℝ) / (n + 1 : ℝ)) * r)) atTop (𝓝 r) := by
    have hrat : Tendsto (fun n : ℕ ↦ ((n + 3 : ℝ) / (n + 1 : ℝ))) atTop (𝓝 1) := by
      have h1 : (fun n : ℕ ↦ ((n + 3 : ℝ) / (n + 1 : ℝ))) =
          fun n : ℕ ↦ 1 + 2 / ((n : ℝ) + 1) := by
        ext n
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [h1]
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h2
    simpa using hrat.mul tendsto_const_nhds
  refine summable_of_ratio_norm_eventually_le hq1 ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hrq)] with n hlt
  have hb0 : 0 < bergmanWeight n := bergmanWeight_pos n
  have hb1 : 0 < bergmanWeight (n + 1) := bergmanWeight_pos (n + 1)
  rw [Real.norm_of_nonneg (mul_nonneg hb1.le (pow_nonneg hr0 _)),
    Real.norm_of_nonneg (mul_nonneg hb0.le (pow_nonneg hr0 _))]
  have hratio_eq : bergmanWeight (n + 1) * r ^ (n + 1) =
      (((n + 3 : ℝ) / (n + 1 : ℝ)) * r) * (bergmanWeight n * r ^ n) := by
    rw [bergmanWeight_def, bergmanWeight_def, pow_succ]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    ring
  rw [hratio_eq]
  exact mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hb0.le (pow_nonneg hr0 n))

private lemma summable_bergmanWeight_mul_complex_pow {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun n : ℕ ↦ (bergmanWeight n : ℂ) * u ^ n) := by
  refine Summable.of_norm ?_
  have hs := summable_bergmanWeight_mul_pow_real (norm_nonneg u) hu
  refine hs.congr fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bergmanWeight_pos n).le, norm_pow]

private lemma summable_nat_add_two_mul_pow {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) : ℂ) * u ^ n) := by
  have hs1 := summable_bergmanWeight_mul_complex_pow hu
  have hs2 := (summable_nat_add_iff 1).mpr hs1
  have hs_shift : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) : ℂ) * u ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ ((n + 2 : ℝ) : ℂ) * u ^ (n + 1)) =
        fun n : ℕ ↦ ((bergmanWeight (n + 1) : ℂ) * u ^ (n + 1) -
          (bergmanWeight n : ℂ) * u ^ n * u) := by
      ext n
      have hd : (bergmanWeight (n + 1) : ℂ) - (bergmanWeight n : ℂ) = ((n + 2 : ℝ) : ℂ) := by
        exact_mod_cast bergmanWeight_succ_sub n
      rw [pow_succ, ← hd]
      ring
    rw [heq]
    exact hs2.sub (hs1.mul_right u)
  have hs_n1 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * u ^ n) := by
    refine (summable_nat_add_iff 1).mp (hs_shift.congr fun n ↦ ?_)
    push_cast
    ring
  refine (hs_n1.add (summable_geometric_of_norm_lt_one hu)).congr fun n ↦ ?_
  push_cast
  ring

private lemma tsum_nat_add_two_mul_pow {u : ℂ} (hu : ‖u‖ < 1) :
    (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) = (2 - u) * (1 - u)⁻¹ ^ 2 := by
  have hs := summable_nat_add_two_mul_pow hu
  have h1u_ne : 1 - u ≠ 0 := by
    intro h0
    have heq : u = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hu
    exact lt_irrefl 1 hu
  have hshift : (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) =
      2 + ∑' n : ℕ, ((n + 3 : ℝ) : ℂ) * u ^ (n + 1) := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.ofReal_ofNat, pow_zero, mul_one,
      Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    ring
  have hmul : u * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) =
      ∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hsub : (1 - u) * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) = 2 + u * (1 - u)⁻¹ := by
    have hs_shift : Summable (fun n : ℕ ↦ ((n + 3 : ℝ) : ℂ) * u ^ (n + 1)) := by
      have := (summable_nat_add_iff 1).mpr hs
      refine this.congr fun n ↦ ?_
      push_cast
      ring
    have hs_mul : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) : ℂ) * u ^ (n + 1)) := by
      refine (hs.mul_left u).congr fun n ↦ ?_
      rw [pow_succ]
      ring
    calc (1 - u) * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n)
        = (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) -
            u * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) := by ring
      _ = (2 + ∑' n : ℕ, ((n + 3 : ℝ) : ℂ) * u ^ (n + 1)) -
            ∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ (n + 1) := by rw [hmul, hshift]
      _ = 2 + ((∑' n : ℕ, ((n + 3 : ℝ) : ℂ) * u ^ (n + 1)) -
            ∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ (n + 1)) := by ring
      _ = 2 + ∑' n : ℕ, (((n + 3 : ℝ) : ℂ) * u ^ (n + 1) -
            ((n + 2 : ℝ) : ℂ) * u ^ (n + 1)) := by rw [← hs_shift.tsum_sub hs_mul]
      _ = 2 + u * (∑' n : ℕ, u ^ n) := by
          congr 1
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [pow_succ]
          push_cast
          ring
      _ = 2 + u * (1 - u)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hu]
  have hsq : (1 - u) ^ 2 * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n) = 2 - u := by
    calc (1 - u) ^ 2 * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n)
        = (1 - u) * ((1 - u) * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n)) := by ring
      _ = (1 - u) * (2 + u * (1 - u)⁻¹) := by rw [hsub]
      _ = 2 - u := by field_simp [h1u_ne]; ring
  have h1u_sq_ne : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 h1u_ne
  calc (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n)
      = ((1 - u) ^ 2)⁻¹ * ((1 - u) ^ 2 * (∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n)) := by
          rw [inv_mul_cancel_left₀ h1u_sq_ne]
    _ = ((1 - u) ^ 2)⁻¹ * (2 - u) := by rw [hsq]
    _ = (2 - u) * (1 - u)⁻¹ ^ 2 := by rw [inv_pow, mul_comm]

private lemma tsum_bergmanWeight_mul_pow {u : ℂ} (hu : ‖u‖ < 1) :
    (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) = (1 - u)⁻¹ ^ 3 := by
  have hs := summable_bergmanWeight_mul_complex_pow hu
  have h1u_ne : 1 - u ≠ 0 := by
    intro h0
    have heq : u = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hu
    exact lt_irrefl 1 hu
  have hshift : (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) =
      1 + ∑' n : ℕ, (bergmanWeight (n + 1) : ℂ) * u ^ (n + 1) := by
    rw [hs.tsum_eq_zero_add]
    have hb0 : (bergmanWeight 0 : ℂ) = 1 := by
      rw [bergmanWeight_def]
      norm_num
    simp [hb0]
  have hmul : u * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) =
      ∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hs_shift : Summable (fun n : ℕ ↦ (bergmanWeight (n + 1) : ℂ) * u ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hs_mul : Summable (fun n : ℕ ↦ (bergmanWeight n : ℂ) * u ^ (n + 1)) := by
    refine (hs.mul_left u).congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hsub : (1 - u) * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) =
      1 + u * ((2 - u) * (1 - u)⁻¹ ^ 2) := by
    calc (1 - u) * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n)
        = (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) -
            u * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) := by ring
      _ = (1 + ∑' n : ℕ, (bergmanWeight (n + 1) : ℂ) * u ^ (n + 1)) -
            ∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ (n + 1) := by rw [hmul, hshift]
      _ = 1 + ((∑' n : ℕ, (bergmanWeight (n + 1) : ℂ) * u ^ (n + 1)) -
            ∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ (n + 1)) := by ring
      _ = 1 + ∑' n : ℕ, ((bergmanWeight (n + 1) : ℂ) * u ^ (n + 1) -
            (bergmanWeight n : ℂ) * u ^ (n + 1)) := by rw [← hs_shift.tsum_sub hs_mul]
      _ = 1 + u * ∑' n : ℕ, ((n + 2 : ℝ) : ℂ) * u ^ n := by
          congr 1
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          have hd : (bergmanWeight (n + 1) : ℂ) - (bergmanWeight n : ℂ) = ((n + 2 : ℝ) : ℂ) := by
            exact_mod_cast bergmanWeight_succ_sub n
          rw [pow_succ, ← sub_mul, hd]
          ring
      _ = 1 + u * ((2 - u) * (1 - u)⁻¹ ^ 2) := by rw [tsum_nat_add_two_mul_pow hu]
  have hcube : (1 - u) ^ 3 * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n) = 1 := by
    calc (1 - u) ^ 3 * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n)
        = (1 - u) ^ 2 * ((1 - u) * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n)) := by ring
      _ = (1 - u) ^ 2 * (1 + u * ((2 - u) * (1 - u)⁻¹ ^ 2)) := by rw [hsub]
      _ = 1 := by field_simp [h1u_ne]; ring
  have h1u_cube_ne : (1 - u) ^ 3 ≠ 0 := pow_ne_zero 3 h1u_ne
  calc (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n)
      = ((1 - u) ^ 3)⁻¹ * ((1 - u) ^ 3 * (∑' n : ℕ, (bergmanWeight n : ℂ) * u ^ n)) := by
          rw [inv_mul_cancel_left₀ h1u_cube_ne]
    _ = ((1 - u) ^ 3)⁻¹ * 1 := by rw [hcube]
    _ = (1 - u)⁻¹ ^ 3 := by rw [mul_one, inv_pow]

/-- For `0 ≤ r < 1`, `∑ r ^ (2 * n) / bergmanSpaceWeight n < ∞`. -/
theorem bergmanSpaceWeight_summable (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ r ^ (2 * n) / bergmanSpaceWeight n) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 (by norm_num)
  have hs := summable_bergmanWeight_mul_pow_real hr2_0 hr2_1
  refine hs.congr fun n ↦ ?_
  rw [div_eq_mul_one_div, one_div_bergmanSpaceWeight_eq, pow_mul, mul_comm]

/-- Weighted Bergman-type RKHS `\mathcal{B}` with kernel `B(z, w) = (1 - z \bar{w})⁻³`
(`eq:4-1`). -/
abbrev BergmanSpace : Type :=
  WeightedPowerSeriesSpace bergmanSpaceWeight bergmanSpaceWeight_pos

/-- Normalized reproducing kernel `e_w = (1 - |w|²) ^ (3 / 2) B_w` in `BergmanSpace` (`eq:4-1`). -/
@[expose] noncomputable def bergmanNormKernel (w : ℂ) : BergmanSpace :=
  (((diskDelta w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) •
    kernelVec bergmanSpaceWeight bergmanSpaceWeight_pos bergmanSpaceWeight_summable w

/-- Definitional equation for `bergmanNormKernel`. -/
theorem bergmanNormKernel_def (w : ℂ) :
    bergmanNormKernel w =
      (((diskDelta w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) •
        kernelVec bergmanSpaceWeight bergmanSpaceWeight_pos bergmanSpaceWeight_summable w :=
  rfl

/-- Exact inner product of two normalized Bergman kernels on `Metric.ball (0 : ℂ) 1` (`eq:4-1`). -/
theorem inner_bergmanNormKernel_eq {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ⟪bergmanNormKernel z, bergmanNormKernel w⟫_ℂ =
      (((diskDelta z) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (((diskDelta w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (1 - z * starRingEnd ℂ w)⁻¹ ^ 3 := by
  rw [bergmanNormKernel_def, bergmanNormKernel_def, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, inner_kernelVec_kernelVec _ hz hw]
  congr 1
  have hu : ‖z * starRingEnd ℂ w‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz hw
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have heq : (fun n : ℕ ↦ (z * starRingEnd ℂ w) ^ n / (bergmanSpaceWeight n : ℂ)) =
      fun n : ℕ ↦ (bergmanWeight n : ℂ) * (z * starRingEnd ℂ w) ^ n := by
    ext n
    rw [div_eq_mul_one_div, mul_comm]
    congr 1
    exact_mod_cast one_div_bergmanSpaceWeight_eq n
  rw [heq, tsum_bergmanWeight_mul_pow hu]

/-- Every normalized Bergman kernel `bergmanNormKernel w` (`w ∈ Metric.ball 0 1`) has unit norm. -/
theorem norm_bergmanNormKernel_eq_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖bergmanNormKernel w‖ = 1 := by
  have hdw : 0 < diskDelta w := diskDelta_pos hw
  have hsq : ‖bergmanNormKernel w‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_bergmanNormKernel_eq hw hw]
    have hpow : (((diskDelta w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (((diskDelta w) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) = ((diskDelta w : ℂ)) ^ 3 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hdw]
      have h3 : (3 : ℝ) / 2 + (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast, Complex.ofReal_pow]
    have hconj : 1 - w * starRingEnd ℂ w = (diskDelta w : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, diskDelta_def, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow]
    have hdw_ne : (diskDelta w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdw.ne'
    rw [hpow, hconj, ← mul_pow, mul_inv_cancel₀ hdw_ne, one_pow, RCLike.one_re]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (bergmanNormKernel w)])

end BergmanSpace

/-! ### 2. Kernel inner-product identity (`lem:4-1`) and Riesz sequence (`lem:4-2`) -/

section BergmanRiesz

private lemma measurable_artanh : Measurable Real.artanh := by
  have heq : Real.artanh =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun x ↦ 1 / 2 * Real.log ((1 + x) / (1 - x))) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)]
    · rw [Set.indicator_of_notMem hx, Real.artanh_eq_zero_iff.mpr]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
  rw [heq]
  have hnum : Measurable fun x : ℝ ↦ (1 : ℝ) + x :=
    Measurable.add (M := ℝ) measurable_const measurable_id
  have hden : Measurable fun x : ℝ ↦ (1 : ℝ) - x :=
    Measurable.sub (G := ℝ) measurable_const measurable_id
  exact (measurable_const.mul (Real.measurable_log.comp (hnum.div hden))).indicator
    measurableSet_Ioo

private lemma measurable_poincareDist_left (z : ℂ) :
    Measurable (fun w : ℂ ↦ poincareDist z w) := by
  have heq : (fun w : ℂ ↦ poincareDist z w) =
      fun w : ℂ ↦ 2 * Real.artanh ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ := by
    ext w
    rw [poincareDist_def, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  rw [heq]
  have hnum : Measurable (fun w : ℂ ↦ z - w) :=
    Measurable.sub (G := ℂ) measurable_const measurable_id
  have hden : Measurable (fun w : ℂ ↦ 1 - starRingEnd ℂ w * z) :=
    Measurable.sub (G := ℂ) measurable_const
      (Complex.continuous_conj.measurable.mul measurable_const)
  exact measurable_const.mul (measurable_artanh.comp (hnum.div hden).norm)

private lemma continuousAt_artanh_zero : ContinuousAt Real.artanh 0 := by
  have hev : (fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x))) =ᶠ[𝓝 (0 : ℝ)] Real.artanh := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)).symm
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x))) 0 := by
    have hden : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have harg : ((1 : ℝ) + 0) / (1 - 0) ≠ 0 := by norm_num
    let g : ℝ → ℝ := fun x ↦ ((1 : ℝ) + x) / (1 - x)
    have hlog : ContinuousAt Real.log (g 0) := Real.continuousAt_log harg
    have hrat : ContinuousAt g 0 :=
      ContinuousAt.div (continuousAt_const.add continuousAt_id)
        (continuousAt_const.sub continuousAt_id) hden
    exact ContinuousAt.mul continuousAt_const (hlog.comp hrat)
  have h0 : (1 : ℝ) / 2 * Real.log (((1 : ℝ) + 0) / (1 - 0)) = Real.artanh 0 := by
    simp [Real.artanh_zero]
  rw [ContinuousAt, ← h0]
  exact hcont.tendsto.congr' hev

private lemma continuousAt_poincareDist_left {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousAt (fun w : ℂ ↦ poincareDist z w) z := by
  have hz1 : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hden : 1 - starRingEnd ℂ z * z ≠ 0 := by
    intro h0
    have heq : starRingEnd ℂ z * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖starRingEnd ℂ z * z‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg z]
  have heq : (fun w : ℂ ↦ poincareDist z w) =
      fun w : ℂ ↦ 2 * Real.artanh ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ := by
    ext w
    rw [poincareDist_def, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  rw [heq]
  have hat0 : ‖(z - z) / (1 - starRingEnd ℂ z * z)‖ = 0 := by simp
  have hcont_at : ContinuousAt Real.artanh ‖(z - z) / (1 - starRingEnd ℂ z * z)‖ := by
    rw [hat0]
    exact continuousAt_artanh_zero
  have hcont_den : Continuous (fun w : ℂ ↦ 1 - starRingEnd ℂ w * z) := by fun_prop
  refine ContinuousAt.mul continuousAt_const
    (ContinuousAt.comp (g := Real.artanh)
      (f := fun w : ℂ ↦ ‖(z - w) / (1 - starRingEnd ℂ w * z)‖) hcont_at ?_)
  refine ContinuousAt.norm (ContinuousAt.div (f := fun w : ℂ ↦ z - w)
    (g := fun w : ℂ ↦ 1 - starRingEnd ℂ w * z)
    (continuousAt_const.sub continuousAt_id) (hcont_den.continuousAt) hden)

/-- **Lemma 4.1 (`lem:4-1`, `eq:4-2`)**: for `z, w ∈ Metric.ball (0 : ℂ) 1`,
`‖⟪bergmanNormKernel z, bergmanNormKernel w⟫_ℂ‖ = 1 / Real.cosh (poincareDist z w / 2) ^ 3`. -/
theorem norm_inner_bergmanNormKernel {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖⟪bergmanNormKernel z, bergmanNormKernel w⟫_ℂ‖ =
      1 / Real.cosh (poincareDist z w / 2) ^ 3 := by
  have hdz : 0 < diskDelta z := diskDelta_pos hz
  have hdw : 0 < diskDelta w := diskDelta_pos hw
  rw [inner_bergmanNormKernel_eq hz hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hdz.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hdw.le _),
    norm_pow, norm_inv, ← Real.mul_rpow hdz.le hdw.le]
  have hsqrt_cube : (diskDelta z * diskDelta w) ^ ((3 : ℝ) / 2) =
      (Real.sqrt (diskDelta z * diskDelta w)) ^ 3 := by
    have h3 : (3 : ℝ) / 2 = ((1 : ℝ) / 2) * (3 : ℝ) := by ring
    rw [h3, Real.rpow_mul (mul_nonneg hdz.le hdw.le), ← Real.sqrt_eq_rpow]
    norm_num
  rw [hsqrt_cube, cosh_poincareDist_half hz hw, ← diskDelta_def z, ← diskDelta_def w,
    mul_comm z (starRingEnd ℂ w), div_pow, one_div_div, inv_pow, div_eq_mul_inv]

private lemma bergmanNormKernel_row_sum_le :
    ∃ C₀ > 0, ∀ {M : ℝ}, 2 < M → ∀ {ι : Type*} {lam : ι → ℂ},
      Function.Injective lam →
      (∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) →
      (∀ i j, i ≠ j → M ≤ poincareDist (lam i) (lam j)) →
      ∀ i : ι,
        Summable (fun j : {j : ι // j ≠ i} ↦
          ‖⟪bergmanNormKernel (lam i), bergmanNormKernel (lam j.1)⟫_ℂ‖) ∧
        (∑' j : {j : ι // j ≠ i},
          ‖⟪bergmanNormKernel (lam i), bergmanNormKernel (lam j.1)⟫_ℂ‖) ≤
            C₀ / Real.cosh ((M - 1) / 2) := by
  let A₁ : ℝ := (hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < 1}).toReal
  have hA₁_pos : 0 < A₁ := hyperbolicArea_poincareBall_zero_toReal_pos zero_lt_one
  have hA₁_ne_top : hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < 1} ≠ ⊤ := by
    rw [hyperbolicArea_poincareBall_zero zero_lt_one]
    exact ENNReal.ofReal_ne_top
  refine ⟨(Real.exp (1 / 2) ^ 3 / A₁) * (8 * Real.pi), by positivity, ?_⟩
  intro M hM2 ι lam _ hball hsep i
  let z : ℂ := lam i
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := hball i
  let D : ℂ → Set ℂ := fun w ↦ {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist w ζ < 1}
  have hD_meas : ∀ w : ℂ, MeasurableSet (D w) := fun w ↦
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt (measurable_poincareDist_left w) measurable_const)
  have hD_area : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      hyperbolicArea (D w) = hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < 1} :=
    fun w hw ↦ hyperbolicArea_poincareBall hw 1
  have hD_disj :
      Pairwise (fun j₁ j₂ : {j : ι // j ≠ i} ↦ Disjoint (D (lam j₁.1)) (D (lam j₂.1))) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro ζ hζ₁ hζ₂
    have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsep12 : M ≤ poincareDist (lam j₁.1) (lam j₂.1) := hsep j₁.1 j₂.1 hjne
    have htri : poincareDist (lam j₁.1) (lam j₂.1) ≤
        poincareDist (lam j₁.1) ζ + poincareDist ζ (lam j₂.1) :=
      poincareDist_triangle (hball j₁.1) (hball j₂.1) hζ₁.1
    rw [poincareDist_comm ζ (lam j₂.1)] at htri
    linarith [hζ₁.2, hζ₂.2]
  let Sz : Set ℂ := {ζ ∈ Metric.ball (0 : ℂ) 1 | M - 1 < poincareDist z ζ}
  have hSz_meas : MeasurableSet Sz :=
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_poincareDist_left z))
  have hD_sub_Sz : ∀ j : {j : ι // j ≠ i}, D (lam j.1) ⊆ Sz := by
    intro j ζ hζ
    refine ⟨hζ.1, ?_⟩
    have hsep_ij : M ≤ poincareDist z (lam j.1) := hsep i j.1 j.2.symm
    have htri : poincareDist z (lam j.1) ≤ poincareDist z ζ + poincareDist ζ (lam j.1) :=
      poincareDist_triangle hz (hball j.1) hζ.1
    rw [poincareDist_comm ζ (lam j.1)] at htri
    linarith [hζ.2]
  have h_int_Sz :
      IntegrableOn (fun ζ : ℂ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3) Sz hyperbolicArea := by
    have hmeas : AEStronglyMeasurable (fun ζ : ℂ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3)
        (hyperbolicArea.restrict Sz) :=
      (measurable_const.div (Measurable.pow_const
        (Real.measurable_cosh.comp
          ((measurable_poincareDist_left z).div_const 2)) 3)).aestronglyMeasurable
    have hlint : (∫⁻ ζ in Sz, ENNReal.ofReal (1 / Real.cosh (poincareDist z ζ / 2) ^ 3)
        ∂hyperbolicArea) < ⊤ := by
      have hnn : 0 ≤ᵐ[hyperbolicArea.restrict Sz]
          fun ζ : ℂ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3 :=
        Eventually.of_forall fun _ ↦ by positivity
      have heq := integral_eq_lintegral_of_nonneg_ae hnn hmeas
      have hval := integral_cosh_cubed_tail hz hM2
      rw [hval] at heq
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.toReal_top] at heq
      have hpos : 0 < 8 * Real.pi / Real.cosh ((M - 1) / 2) := by positivity
      linarith
    exact ⟨hmeas, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
      exact hlint⟩
  have h_term_le : ∀ j : {j : ι // j ≠ i},
      ‖⟪bergmanNormKernel z, bergmanNormKernel (lam j.1)⟫_ℂ‖ ≤
        (Real.exp (1 / 2) ^ 3 / A₁) *
          ∫ ζ in D (lam j.1), 1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea := by
    intro j
    have hw : lam j.1 ∈ Metric.ball (0 : ℂ) 1 := hball j.1
    rw [norm_inner_bergmanNormKernel hz hw]
    have hpt : ∀ ζ ∈ D (lam j.1),
        1 / Real.cosh (poincareDist z (lam j.1) / 2) ^ 3 ≤
          Real.exp (1 / 2) ^ 3 * (1 / Real.cosh (poincareDist z ζ / 2) ^ 3) := by
      intro ζ hζ
      have htri : poincareDist z ζ ≤ poincareDist z (lam j.1) + 1 := by
        have ht := poincareDist_triangle hz hζ.1 hw
        linarith [hζ.2]
      have hcosh1 : Real.cosh (poincareDist z ζ / 2) ≤
          Real.cosh ((poincareDist z (lam j.1) + 1) / 2) := by
        rw [Real.cosh_le_cosh]
        rw [abs_of_nonneg (by positivity [poincareDist_nonneg z ζ]),
          abs_of_nonneg (by positivity [poincareDist_nonneg z (lam j.1)])]
        linarith
      have hcosh2 : Real.cosh ((poincareDist z (lam j.1) + 1) / 2) ≤
          Real.exp (1 / 2) * Real.cosh (poincareDist z (lam j.1) / 2) :=
        cosh_half_add_one_le (poincareDist_nonneg z (lam j.1))
      have hcosh3 : Real.cosh (poincareDist z ζ / 2) ^ 3 ≤
          (Real.exp (1 / 2) * Real.cosh (poincareDist z (lam j.1) / 2)) ^ 3 :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (hcosh1.trans hcosh2) 3
      have hpos1 : 0 < Real.cosh (poincareDist z ζ / 2) ^ 3 := by positivity
      have hcosh3' : Real.cosh (poincareDist z ζ / 2) ^ 3 ≤
          Real.exp (1 / 2) ^ 3 * Real.cosh (poincareDist z (lam j.1) / 2) ^ 3 := by
        simpa [mul_pow] using hcosh3
      calc 1 / Real.cosh (poincareDist z (lam j.1) / 2) ^ 3
          = (Real.exp (1 / 2) ^ 3) /
              (Real.exp (1 / 2) ^ 3 * Real.cosh (poincareDist z (lam j.1) / 2) ^ 3) := by
            field_simp
        _ ≤ (Real.exp (1 / 2) ^ 3) / Real.cosh (poincareDist z ζ / 2) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) hpos1 hcosh3'
        _ = Real.exp (1 / 2) ^ 3 * (1 / Real.cosh (poincareDist z ζ / 2) ^ 3) := by
            ring
    have hD_ne_top : hyperbolicArea (D (lam j.1)) ≠ ⊤ := by
      rw [hD_area _ hw]
      exact hA₁_ne_top
    have hint_D : IntegrableOn (fun ζ : ℂ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3)
        (D (lam j.1)) hyperbolicArea :=
      h_int_Sz.mono_set (hD_sub_Sz j)
    have hint_mono := setIntegral_mono_on (integrableOn_const hD_ne_top)
      (hint_D.const_mul (Real.exp (1 / 2) ^ 3)) (hD_meas (lam j.1)) hpt
    rw [setIntegral_const, Measure.real, hD_area _ hw, smul_eq_mul,
      integral_const_mul] at hint_mono
    rw [div_mul_eq_mul_div, le_div_iff₀' hA₁_pos]
    exact hint_mono
  have hfin_bound : ∀ F : Finset {j : ι // j ≠ i},
      (∑ j ∈ F, ‖⟪bergmanNormKernel z, bergmanNormKernel (lam j.1)⟫_ℂ‖) ≤
        ((Real.exp (1 / 2) ^ 3 / A₁) * (8 * Real.pi)) / Real.cosh ((M - 1) / 2) := by
    intro F
    calc ∑ j ∈ F, ‖⟪bergmanNormKernel z, bergmanNormKernel (lam j.1)⟫_ℂ‖
        ≤ ∑ j ∈ F, (Real.exp (1 / 2) ^ 3 / A₁) *
            ∫ ζ in D (lam j.1), 1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea :=
          Finset.sum_le_sum fun j _ ↦ h_term_le j
      _ = (Real.exp (1 / 2) ^ 3 / A₁) *
            ∑ j ∈ F, ∫ ζ in D (lam j.1),
              1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea := by
          rw [← Finset.mul_sum]
      _ = (Real.exp (1 / 2) ^ 3 / A₁) *
            ∫ ζ in (⋃ j ∈ F, D (lam j.1)),
              1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea := by
          congr 1
          rw [← integral_biUnion_finset F (fun j _ ↦ hD_meas (lam j.1))
            (fun j₁ _ j₂ _ hne ↦ hD_disj hne)
            (fun j _ ↦ h_int_Sz.mono_set (hD_sub_Sz j))]
      _ ≤ (Real.exp (1 / 2) ^ 3 / A₁) *
            ∫ ζ in Sz, 1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set h_int_Sz (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun ζ hζ ↦ ?_)
          simp only [mem_iUnion, exists_prop] at hζ
          obtain ⟨j, _, hζD⟩ := hζ
          exact hD_sub_Sz j hζD
      _ = ((Real.exp (1 / 2) ^ 3 / A₁) * (8 * Real.pi)) / Real.cosh ((M - 1) / 2) := by
          rw [integral_cosh_cubed_tail hz hM2]
          ring
  have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-- **Lemma 4.2 (`lem:4-2`, `eq:4-3`)**: there exists `M > 2` such that every `M`-separated
family `lam : ι → Metric.ball (0 : ℂ) 1` yields a `(1 / 2, 3 / 2)`-Riesz sequence of normalized
Bergman kernels `bergmanNormKernel (lam j)`. -/
theorem exists_poincareSep_isRieszSequence_bergman :
    ∃ M > 2, ∀ {ι : Type*} {lam : ι → ℂ},
      Function.Injective lam →
      (∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) →
      (∀ i j, i ≠ j → M ≤ poincareDist (lam i) (lam j)) →
      InnerProductSpace.IsRieszSequence ℂ
        (fun j ↦ bergmanNormKernel (lam j)) (1 / 2) (3 / 2) := by
  obtain ⟨C₀, hC₀_pos, hrow⟩ := bergmanNormKernel_row_sum_le
  set M : ℝ := max 3 (1 + 2 * Real.log (4 * C₀ + 1))
  have hM2 : 2 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨M, hM2, ?_⟩
  intro ι lam hinj hball hsep
  have hM_log : 1 + 2 * Real.log (4 * C₀ + 1) ≤ M := le_max_right _ _
  have hcosh_ge : 2 * C₀ ≤ Real.cosh ((M - 1) / 2) := by
    have hexp_ge : 4 * C₀ + 1 ≤ Real.exp ((M - 1) / 2) := by
      rw [← Real.exp_log (by linarith : 0 < 4 * C₀ + 1)]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.cosh_eq]
    have hpos_neg : 0 < Real.exp (-((M - 1) / 2)) := Real.exp_pos _
    linarith
  have hC₀_le : C₀ / Real.cosh ((M - 1) / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Real.cosh_pos _)]
    linarith
  have hunit : ∀ j : ι, ‖bergmanNormKernel (lam j)‖ = 1 :=
    fun j ↦ norm_bergmanNormKernel_eq_one (hball j)
  have hriesz := InnerProductSpace.isRieszSequence_of_schur
    (H := BergmanSpace) (v := fun j ↦ bergmanNormKernel (lam j)) (θ := 1 / 2)
    hunit (by norm_num) (by norm_num)
    fun i ↦ ⟨(hrow hM2 hinj hball hsep i).1, (hrow hM2 hinj hball hsep i).2.trans hC₀_le⟩
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rwa [h1, h2] at hriesz

end BergmanRiesz

/-! ### 3. Boundary sectors and maximal `M`-separated nets (`prop:4-3`) -/

section BoundarySectors

/-- Sector `Γ_E = {r * ζ : 1 / 2 < r < 1, ζ ∈ E}` over a subset `E` of the unit circle. -/
def gammaSector (E : Set ℂ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ ζ ∈ E, z = (r : ℂ) * ζ}

/-- Definitional equation for `gammaSector`. -/
theorem gammaSector_def (E : Set ℂ) :
    gammaSector E = {z : ℂ | ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ ζ ∈ E, z = (r : ℂ) * ζ} := by
  ext z
  exact Iff.rfl

/-- Membership characterization for `gammaSector`. -/
@[simp] theorem mem_gammaSector_iff {E : Set ℂ} {z : ℂ} :
    z ∈ gammaSector E ↔ ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ ζ ∈ E, z = (r : ℂ) * ζ :=
  Iff.rfl

/-- Boundary mass accumulation function `F_Λ(t) = ∑_{λ ∈ Λ, δ(λ) ≤ t} δ(λ)³` (`prop:4-3`). -/
noncomputable def massAccum (Λ : Set ℂ) (t : ℝ) : ℝ := by
  classical
  exact ∑' x : Λ, if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0

/-- Definitional equation for `massAccum`. -/
theorem massAccum_def (Λ : Set ℂ) (t : ℝ) :
    massAccum Λ t = ∑' x : Λ, if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0 := by
  classical
  simp only [massAccum]

private lemma mem_ball_of_mem_gammaSector {E : Set ℂ} (hE : E ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ gammaSector E) : z ∈ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨r, ⟨hr0, hr1⟩, ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζ
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), hζ1, mul_one]
  exact hr1

private lemma half_lt_norm_of_mem_gammaSector {E : Set ℂ} (hE : E ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ gammaSector E) : 1 / 2 < ‖z‖ := by
  obtain ⟨r, ⟨hr0, _⟩, ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ1, mul_one]
  exact hr0

private lemma div_norm_mem_of_mem_gammaSector {E : Set ℂ} (hE : E ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ gammaSector E) : z / (‖z‖ : ℂ) ∈ E := by
  obtain ⟨r, ⟨hr0, _⟩, ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζ
  have hrpos : 0 < r := by linarith
  have hnorm : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hζ1, mul_one]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  rw [hnorm, mul_div_cancel_left₀ _ hrne]
  exact hζ

private def IsPoincareSeparated (M : ℝ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, z ≠ w → M ≤ poincareDist z w

private lemma exists_maximal_poincareSeparated_gammaSector {M : ℝ} (hM : 0 < M) (E : Set ℂ) :
    ∃ Λ : Set ℂ, Λ ⊆ gammaSector E ∧ IsPoincareSeparated M Λ ∧
      ∀ z ∈ gammaSector E, ∃ w ∈ Λ, poincareDist z w < M := by
  let ℱ : Set (Set ℂ) := {S : Set ℂ | S ⊆ gammaSector E ∧ IsPoincareSeparated M S}
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := zorn_subset ℱ fun C hC_sub hC_chain ↦ by
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · rintro z ⟨S, hSC, hzS⟩
      exact (hC_sub hSC).1 hzS
    · rintro z ⟨S₁, hS₁C, hz₁⟩ w ⟨S₂, hS₂C, hw₂⟩ hne
      rcases hC_chain.total hS₁C hS₂C with h12 | h21
      · exact (hC_sub hS₂C).2 z (h12 hz₁) w hw₂ hne
      · exact (hC_sub hS₁C).2 z hz₁ w (h21 hw₂) hne
  refine ⟨Λ, hΛ_mem.1, hΛ_mem.2, fun z hz ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  have hins_mem : insert z Λ ∈ ℱ := by
    refine ⟨Set.insert_subset hz hΛ_mem.1, ?_⟩
    rintro u (rfl | hu) v (rfl | hv) huv
    · exact (huv rfl).elim
    · exact hfar v hv
    · rw [poincareDist_comm]
      exact hfar u hu
    · exact hΛ_mem.2 u hu v hv huv
  have hz_in : z ∈ Λ := hΛ_max hins_mem (Set.subset_insert z Λ) (Set.mem_insert z Λ)
  exact not_lt_of_ge (hfar z hz_in) (by rw [poincareDist_self]; exact hM)

private lemma not_accPt_of_poincareSeparated {M : ℝ} (hM : 0 < M) {Λ : Set ℂ}
    (hΛ_ball : Λ ⊆ Metric.ball (0 : ℂ) 1) (hsep : IsPoincareSeparated M Λ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ¬ AccPt z (Filter.principal Λ) := by
  intro hacc
  have hcont := continuousAt_poincareDist_left hz
  have hlt0 : poincareDist z z < M / 2 := by
    rw [poincareDist_self]
    exact half_pos hM
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | poincareDist z w < M / 2}
  have hU_nhds : U ∈ 𝓝 z :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) (hcont.preimage_mem_nhds (gt_mem_nhds hlt0))
  rw [accPt_iff_nhds] at hacc
  obtain ⟨w₁, ⟨hw₁U, hw₁Λ⟩, hw₁_ne⟩ := hacc U hU_nhds
  have hU'_nhds : U ∩ {w₁}ᶜ ∈ 𝓝 z :=
    Filter.inter_mem hU_nhds (isOpen_ne.mem_nhds hw₁_ne.symm)
  obtain ⟨w₂, ⟨⟨hw₂U, hw₂_ne_w₁⟩, hw₂Λ⟩, _⟩ := hacc (U ∩ {w₁}ᶜ) hU'_nhds
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hw₂_ne_w₁ (h ▸ Set.mem_singleton w₁)
  have hsep12 : M ≤ poincareDist w₁ w₂ := hsep w₁ hw₁Λ w₂ hw₂Λ hw₁₂
  have htri : poincareDist w₁ w₂ ≤ poincareDist w₁ z + poincareDist z w₂ :=
    poincareDist_triangle (hΛ_ball hw₁Λ) (hΛ_ball hw₂Λ) hz
  rw [poincareDist_comm w₁ z] at htri
  have hlt1 : poincareDist z w₁ < M / 2 := hw₁U.2
  have hlt2 : poincareDist z w₂ < M / 2 := hw₂U.2
  linarith

private lemma countable_of_no_accPt_in_self {Λ : Set ℂ}
    (hno : ∀ z ∈ Λ, ¬ AccPt z (Filter.principal Λ)) : Λ.Countable := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  have h_iso : ∀ z : Λ, ∃ U ∈ B, z.1 ∈ U ∧ ∀ w ∈ U, w ∈ Λ → w = z.1 := by
    intro z
    have hnot := hno z.1 z.2
    rw [accPt_iff_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV_nhds, hV_iso⟩ := hnot
    obtain ⟨U, hUB, hzU, hUV⟩ := hB_basis.mem_nhds_iff.mp hV_nhds
    exact ⟨U, hUB, hzU, fun w hwU hwΛ ↦ hV_iso w ⟨hUV hwU, hwΛ⟩⟩
  choose f hfB hfz hf_uniq using h_iso
  have hinj : Function.Injective (fun z : Λ ↦ (⟨f z, hfB z⟩ : B)) := by
    intro z₁ z₂ heq
    have hf_eq : f z₁ = f z₂ := congrArg Subtype.val heq
    apply Subtype.ext
    exact (hf_uniq z₁ z₂.1 (hf_eq ▸ hfz z₂) z₂.2).symm
  have : Countable B := hB_count.to_subtype
  exact Function.Injective.countable hinj

private lemma closure_inter_sphere_eq_of_maximal {M : ℝ} (hM : 0 < M)
    {E : Set ℂ} (hE_closed : IsClosed E) (hE_sub : E ⊆ Metric.sphere (0 : ℂ) 1)
    {Λ : Set ℂ} (hΛ_sub : Λ ⊆ gammaSector E)
    (hΛ_max : ∀ z ∈ gammaSector E, ∃ w ∈ Λ, poincareDist z w < M) :
    closure Λ ∩ Metric.sphere (0 : ℂ) 1 = E := by
  ext ζ
  simp only [mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hclos, hsph⟩
    rw [mem_closure_iff_seq_limit] at hclos
    obtain ⟨u, huΛ, hulim⟩ := hclos
    have hunorm_lim : Tendsto (fun n : ℕ ↦ (‖u n‖ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (‖u n‖ : ℂ)) atTop (𝓝 ((‖ζ‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hulim.norm
      have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hsph
      simpa [hζ1] using h1
    have hdiv_lim : Tendsto (fun n : ℕ ↦ u n / (‖u n‖ : ℂ)) atTop (𝓝 ζ) := by
      have h1 : Tendsto (fun n : ℕ ↦ u n / (‖u n‖ : ℂ)) atTop (𝓝 (ζ / (1 : ℂ))) :=
        hulim.div hunorm_lim (one_ne_zero (α := ℂ))
      simpa using h1
    exact hE_closed.mem_of_tendsto hdiv_lim
      (Eventually.of_forall fun n ↦ div_norm_mem_of_mem_gammaSector hE_sub (hΛ_sub (huΛ n)))
  · intro hζE
    have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1 := hE_sub hζE
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
    refine ⟨?_, hζ_sph⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b_M, hb_M, hang⟩ := hyperbolicDist_angular_bound hM
    let K : ℝ := b_M + 4 * Real.exp M + 1
    have hK : 0 < K := by positivity
    let r : ℝ := max (3 / 4) (1 - ε / (3 * K))
    have hr_half : 1 / 2 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_lt1 : r < 1 := by
      rw [max_lt_iff]
      refine ⟨by norm_num, ?_⟩
      have hpos : 0 < ε / (3 * K) := div_pos hε (by positivity)
      linarith
    have hr_pos : 0 < r := by linarith
    let z : ℂ := (r : ℂ) * ζ
    have hz_sec : z ∈ gammaSector E := ⟨r, ⟨hr_half, hr_lt1⟩, ζ, hζE, rfl⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_mem_gammaSector hE_sub hz_sec
    have hz_norm : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ1, mul_one]
    have hz_div : z / (‖z‖ : ℂ) = ζ := by
      rw [hz_norm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    obtain ⟨w, hwΛ, hzw⟩ := hΛ_max z hz_sec
    have hw_sec : w ∈ gammaSector E := hΛ_sub hwΛ
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_mem_gammaSector hE_sub hw_sec
    have hw_half : 1 / 2 < ‖w‖ := half_lt_norm_of_mem_gammaSector hE_sub hw_sec
    have hw1 : ‖w‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw_ball
    have hw_pos : 0 < ‖w‖ := by linarith
    have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hδz : diskDelta z = 1 - r ^ 2 := by rw [diskDelta_def, hz_norm]
    have hδw_le : diskDelta w ≤ 4 * Real.exp M * (1 - r ^ 2) := by
      rw [← hδz]
      exact (hyperbolicDist_delta_ratio hz_ball hw_ball hM hzw).2
    have h1_sub_w : 1 - ‖w‖ ≤ 4 * Real.exp M * (1 - r ^ 2) := by
      have hfact : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith
      rw [diskDelta_def] at hδw_le
      linarith
    have hchord_le : ‖ζ - w / (‖w‖ : ℂ)‖ ≤ b_M * (1 - r ^ 2) := by
      rw [← hz_div, ← hδz]
      exact (hang hz_ball hw_ball (hz_norm ▸ hr_half) hw_half hzw).1
    have hdecomp : ζ - w = (ζ - w / (‖w‖ : ℂ)) +
        (((1 - ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ))) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [hw_ne]
      ring
    have hunit_w : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    have hdist_le : dist ζ w ≤ K * (1 - r ^ 2) := by
      rw [dist_eq_norm, hdecomp]
      calc ‖(ζ - w / (‖w‖ : ℂ)) + (((1 - ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)))‖
          ≤ ‖ζ - w / (‖w‖ : ℂ)‖ + ‖(((1 - ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)))‖ :=
            norm_add_le _ _
        _ = ‖ζ - w / (‖w‖ : ℂ)‖ + |1 - ‖w‖| * 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hunit_w]
        _ = ‖ζ - w / (‖w‖ : ℂ)‖ + (1 - ‖w‖) := by
            rw [abs_of_nonneg (by linarith), mul_one]
        _ ≤ b_M * (1 - r ^ 2) + 4 * Real.exp M * (1 - r ^ 2) :=
            add_le_add hchord_le h1_sub_w
        _ ≤ K * (1 - r ^ 2) := by
            have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
            dsimp [K]
            nlinarith
    have h1r2_lt : 1 - r ^ 2 < ε / K := by
      have h1r : 1 - r ≤ ε / (3 * K) := by
        have hle : 1 - ε / (3 * K) ≤ r := le_max_right _ _
        linarith
      have hprod : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
      have hpos_ek : 0 < ε / K := div_pos hε hK
      have h2le : 2 * (1 - r) ≤ (2 / 3) * (ε / K) := by
        calc 2 * (1 - r) ≤ 2 * (ε / (3 * K)) := by linarith
          _ = (2 / 3) * (ε / K) := by field_simp [hK.ne']
      linarith
    refine ⟨w, hwΛ, ?_⟩
    calc dist ζ w ≤ K * (1 - r ^ 2) := hdist_le
      _ < K * (ε / K) := mul_lt_mul_of_pos_left h1r2_lt hK
      _ = ε := mul_div_cancel₀ ε hK.ne'

private noncomputable def shellCardConst (M : ℝ) : ℝ :=
  4 * Real.pi / ((Real.exp (-M / 3) / 8) *
    (hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < M / 3}).toReal)

private lemma shellCardConst_pos {M : ℝ} (hM : 0 < M) : 0 < shellCardConst M := by
  have hA₃_pos :
      0 < (hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < M / 3}).toReal :=
    hyperbolicArea_poincareBall_zero_toReal_pos (by positivity)
  dsimp [shellCardConst]
  positivity

private lemma finset_shell_card_le {M : ℝ} (hM : 0 < M) {Λ : Set ℂ}
    (hΛ_ball : Λ ⊆ Metric.ball (0 : ℂ) 1) (hsep : IsPoincareSeparated M Λ) :
    ∀ (s : ℝ) (F : Finset ℂ),
      0 < s → (∀ w ∈ F, w ∈ Λ ∧ s / 2 < diskDelta w ∧ diskDelta w ≤ s) →
      (F.card : ℝ) ≤ shellCardConst M / s := by
  let A₃ : ℝ := (hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < M / 3}).toReal
  have hA₃_pos : 0 < A₃ := hyperbolicArea_poincareBall_zero_toReal_pos (by positivity)
  have hA₃_ne_top : hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < M / 3} ≠ ⊤ := by
    rw [hyperbolicArea_poincareBall_zero (by positivity)]
    exact ENNReal.ofReal_ne_top
  let c : ℝ := Real.exp (-M / 3) / 8
  let C : ℝ := 5 * Real.exp (M / 3)
  have hc_pos : 0 < c := by positivity
  have hcC : c ≤ C := by
    dsimp [c, C]
    have hexp_le : Real.exp (-M / 3) ≤ Real.exp (M / 3) := Real.exp_le_exp.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-M / 3) := Real.exp_pos _
    linarith
  change ∀ (s : ℝ) (F : Finset ℂ),
    0 < s → (∀ w ∈ F, w ∈ Λ ∧ s / 2 < diskDelta w ∧ diskDelta w ≤ s) →
    (F.card : ℝ) ≤ (4 * Real.pi / (c * A₃)) / s
  intro s F hs hF
  let B : ℂ → Set ℂ := fun w ↦ {z ∈ Metric.ball (0 : ℂ) 1 | poincareDist w z < M / 3}
  have hB_meas : ∀ w : ℂ, MeasurableSet (B w) := fun w ↦
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt (measurable_poincareDist_left w) measurable_const)
  have hB_disj : (F : Set ℂ).PairwiseDisjoint B := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hsep12 : M ≤ poincareDist w₁ w₂ := hsep w₁ (hF w₁ hw₁).1 w₂ (hF w₂ hw₂).1 hne
    have htri : poincareDist w₁ w₂ ≤ poincareDist w₁ z + poincareDist z w₂ :=
      poincareDist_triangle (hΛ_ball (hF w₁ hw₁).1) (hΛ_ball (hF w₂ hw₂).1) hz₁.1
    rw [poincareDist_comm z w₂] at htri
    linarith [hz₁.2, hz₂.2]
  let strip : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 |
    c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s}
  have hstrip_meas : MeasurableSet strip :=
    Metric.isOpen_ball.measurableSet.inter
      ((isOpen_lt continuous_const
        (continuous_const.sub (continuous_norm.pow 2))).measurableSet.inter
        (isOpen_lt (continuous_const.sub (continuous_norm.pow 2)) continuous_const).measurableSet)
  have hB_sub_strip : ∀ w ∈ F, B w ⊆ strip := by
    intro w hw z hz
    obtain ⟨hwΛ, hws_low, hws_high⟩ := hF w hw
    have hrat := hyperbolicDist_delta_ratio (hΛ_ball hwΛ) hz.1 (by positivity) hz.2
    have hneg_eq : Real.exp (-(M / 3)) = Real.exp (-M / 3) := by congr 1; ring
    rw [hneg_eq] at hrat
    refine ⟨hz.1, ?_, ?_⟩
    · rw [← diskDelta_def z]
      have h1 : c * s < (Real.exp (-M / 3) / 4) * diskDelta w := by
        dsimp [c]
        rw [diskDelta_def] at hws_low
        have hexp_pos : 0 < Real.exp (-M / 3) := Real.exp_pos _
        have hmul : Real.exp (-M / 3) * (s / 2) < Real.exp (-M / 3) * (1 - ‖w‖ ^ 2) :=
          mul_lt_mul_of_pos_left hws_low hexp_pos
        linarith
      exact lt_of_lt_of_le h1 hrat.1
    · rw [← diskDelta_def z]
      have h2 : 4 * Real.exp (M / 3) * diskDelta w < C * s := by
        dsimp [C]
        rw [diskDelta_def] at hws_high
        have hexp_pos : 0 < Real.exp (M / 3) := Real.exp_pos _
        have hmul : 4 * Real.exp (M / 3) * (1 - ‖w‖ ^ 2) ≤ 4 * Real.exp (M / 3) * s :=
          mul_le_mul_of_nonneg_left hws_high (by positivity)
        have hsexp : 0 < Real.exp (M / 3) * s := mul_pos hexp_pos hs
        linarith
      exact lt_of_le_of_lt hrat.2 h2
  have hstrip_ne_top : hyperbolicArea strip ≠ ⊤ := by
    by_cases hcs1 : 1 ≤ c * s
    · have hempty : strip = ∅ := by
        ext z
        simp only [strip, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _ hlow
        have : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
        linarith
      rw [hempty, measure_empty]
      exact ENNReal.zero_ne_top
    · push Not at hcs1
      have hcs_pos : 0 < c * s := mul_pos hc_pos hs
      let D₀ : ℝ := 4 / (c * s) ^ 2
      have hD₀_nonneg : 0 ≤ D₀ := by positivity
      have hle_dens : hyperbolicArea strip ≤
          ENNReal.ofReal D₀ * volume (Metric.ball (0 : ℂ) 1) := by
        rw [hyperbolicArea_def, withDensity_apply _ hstrip_meas,
          Measure.restrict_restrict hstrip_meas]
        have hsub_ball : strip ∩ Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 :=
          Set.inter_subset_right
        calc (∫⁻ z in strip ∩ Metric.ball (0 : ℂ) 1,
                ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2))
            ≤ ∫⁻ _ in strip ∩ Metric.ball (0 : ℂ) 1, ENNReal.ofReal D₀ := by
                refine setLIntegral_mono' (hstrip_meas.inter Metric.isOpen_ball.measurableSet)
                  fun z hz ↦ ?_
                apply ENNReal.ofReal_le_ofReal
                have hlow : c * s < 1 - ‖z‖ ^ 2 := hz.1.2.1
                dsimp [D₀]
                gcongr
          _ ≤ ∫⁻ _ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal D₀ :=
                lintegral_mono_set hsub_ball
          _ = ENNReal.ofReal D₀ * volume (Metric.ball (0 : ℂ) 1) := by
                rw [setLIntegral_const]
      refine ne_top_of_le_ne_top ?_ hle_dens
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
  have hsum_le : ∑ w ∈ F, hyperbolicArea (B w) ≤ hyperbolicArea strip := by
    rw [← measure_biUnion_finset hB_disj (fun w _ ↦ hB_meas w)]
    refine measure_mono ?_
    rintro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨w, hwF, hzw⟩ := hz
    exact hB_sub_strip w hwF hzw
  have hsum_eq : ∑ w ∈ F, hyperbolicArea (B w) = ENNReal.ofReal ((F.card : ℝ) * A₃) := by
    have hterm : ∀ w ∈ F, hyperbolicArea (B w) = ENNReal.ofReal A₃ := by
      intro w hw
      rw [hyperbolicArea_poincareBall (hΛ_ball (hF w hw).1) (M / 3),
        hyperbolicArea_poincareBall_zero (by positivity)]
      dsimp [A₃]
      rw [hyperbolicArea_poincareBall_zero (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum_eq] at hsum_le
  have hreal_le : (F.card : ℝ) * A₃ ≤ (hyperbolicArea strip).toReal := by
    have h := ENNReal.toReal_mono hstrip_ne_top hsum_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hA₃_pos.le)] at h
  have hstrip_bound := hyperbolicArea_delta_strip_le hc_pos hcC hs
  have hprod_le : (F.card : ℝ) * A₃ ≤ 4 * Real.pi / (c * s) := hreal_le.trans hstrip_bound
  have h1 : (F.card : ℝ) * A₃ * (c * s) ≤ 4 * Real.pi :=
    (le_div_iff₀ (mul_pos hc_pos hs)).mp hprod_le
  rw [le_div_iff₀ hs, le_div_iff₀ (by positivity)]
  linarith

private noncomputable def upperMassConst (M : ℝ) : ℝ := (4 / 3) * shellCardConst M

private lemma upperMassConst_pos {M : ℝ} (hM : 0 < M) : 0 < upperMassConst M :=
  mul_pos (by norm_num) (shellCardConst_pos hM)

private lemma summable_and_massAccum_le {M : ℝ} (hM : 0 < M) {Λ : Set ℂ}
    (hΛ_ball : Λ ⊆ Metric.ball (0 : ℂ) 1) (hsep : IsPoincareSeparated M Λ) :
    ∀ t : ℝ, 0 < t →
      Summable (fun x : Λ ↦ if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0) ∧
        massAccum Λ t ≤ upperMassConst M * t ^ 2 := by
  let K₁ : ℝ := shellCardConst M
  have hK₁_pos : 0 < K₁ := shellCardConst_pos hM
  have hshell := finset_shell_card_le hM hΛ_ball hsep
  change ∀ t : ℝ, 0 < t →
    Summable (fun x : Λ ↦ if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0) ∧
      massAccum Λ t ≤ ((4 / 3) * K₁) * t ^ 2
  intro t ht
  let f : Λ → ℝ := fun x ↦ if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0
  have hf_nonneg : ∀ x : Λ, 0 ≤ f x := fun x ↦ by
    change 0 ≤ if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0
    by_cases hx : diskDelta x.1 ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      exact pow_nonneg (diskDelta_pos (hΛ_ball x.2)).le 3
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
  have hfin : ∀ F : Finset Λ, ∑ x ∈ F, f x ≤ ((4 / 3) * K₁) * t ^ 2 := by
    intro F
    classical
    let F_le : Finset Λ := F.filter (fun x ↦ diskDelta x.1 ≤ t)
    have hsum_filter : ∑ x ∈ F, f x = ∑ x ∈ F_le, (diskDelta x.1) ^ 3 := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    have hex_N : ∃ N : ℕ, ∀ x ∈ F_le, t / 2 ^ (N + 1) < diskDelta x.1 := by
      induction F_le using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        have ha_pos : 0 < diskDelta a.1 := diskDelta_pos (hΛ_ball a.2)
        have ht_lim : Tendsto (fun n : ℕ ↦ t * ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          simpa using tendsto_const_nhds.mul h1
        obtain ⟨N₂, hN₂⟩ := (ht_lim.eventually (gt_mem_nhds ha_pos)).exists
        refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · have hpow_le : (1 / 2 : ℝ) ^ (max N₁ N₂ + 1) ≤ (1 / 2 : ℝ) ^ (N₂ + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hmul := mul_le_mul_of_nonneg_left hpow_le ht.le
          have heq : t / 2 ^ (max N₁ N₂ + 1) = t * (1 / 2 : ℝ) ^ (max N₁ N₂ + 1) := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          rw [heq]
          exact hmul.trans_lt hN₂
        · have hpow_ge : (2 : ℝ) ^ (N₁ + 1) ≤ (2 : ℝ) ^ (max N₁ N₂ + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact (div_le_div_of_nonneg_left ht.le (by positivity) hpow_ge).trans_lt (hN₁ x hxs)
    obtain ⟨N, hN⟩ := hex_N
    let level : ℕ → Finset Λ := fun k ↦
      F_le.filter (fun x ↦ (t / 2 ^ k) / 2 < diskDelta x.1 ∧ diskDelta x.1 ≤ t / 2 ^ k)
    have hdisj_level : ((Finset.range (N + 1) : Set ℕ)).PairwiseDisjoint level := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [level, Finset.mem_filter] at hx₁ hx₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
          pow_le_pow_right₀ (by norm_num) hlt
        have hdiv : t / 2 ^ k₂ ≤ (t / 2 ^ k₁) / 2 := by
          rw [div_div, ← pow_succ]
          exact div_le_div_of_nonneg_left ht.le (by positivity) hpow
        linarith [hx₁.2.1, hx₂.2.2]
      · exact hne rfl
      · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
          pow_le_pow_right₀ (by norm_num) hgt
        have hdiv : t / 2 ^ k₁ ≤ (t / 2 ^ k₂) / 2 := by
          rw [div_div, ← pow_succ]
          exact div_le_div_of_nonneg_left ht.le (by positivity) hpow
        linarith [hx₂.2.1, hx₁.2.2]
    have hunion_eq : (Finset.range (N + 1)).biUnion level = F_le := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, level, Finset.mem_filter]
      refine ⟨fun ⟨k, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
      have hex_k : ∃ k : ℕ, t / 2 ^ (k + 1) < diskDelta x.1 := ⟨N, hN x hx⟩
      classical
      let k := Nat.find hex_k
      have hk_le : k ≤ N := Nat.find_min' hex_k (hN x hx)
      have hk_low : (t / 2 ^ k) / 2 < diskDelta x.1 := by
        rw [div_div, ← pow_succ]
        exact Nat.find_spec hex_k
      have hk_high : diskDelta x.1 ≤ t / 2 ^ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, pow_zero, div_one]
          exact (Finset.mem_filter.mp hx).2
        · obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          have hnot : ¬ (t / 2 ^ (m + 1) < diskDelta x.1) :=
            Nat.find_min hex_k (by omega)
          rw [hkm]
          exact not_lt.mp hnot
      exact ⟨k, Nat.lt_succ_of_le hk_le, hx, hk_low, hk_high⟩
    have hlevel_bound : ∀ k ∈ Finset.range (N + 1),
        ∑ x ∈ level k, (diskDelta x.1) ^ 3 ≤ K₁ * t ^ 2 * (1 / 4 : ℝ) ^ k := by
      intro k _
      let G_k : Finset ℂ := (level k).image Subtype.val
      have hcard_eq : (G_k.card : ℝ) = ((level k).card : ℝ) := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hGk_mem : ∀ w ∈ G_k,
          w ∈ Λ ∧ (t / 2 ^ k) / 2 < diskDelta w ∧ diskDelta w ≤ t / 2 ^ k := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        have hx' := (Finset.mem_filter.mp hx).2
        exact ⟨x.2, hx'.1, hx'.2⟩
      have hcard_le : ((level k).card : ℝ) ≤ K₁ / (t / 2 ^ k) := by
        rw [← hcard_eq]
        exact hshell (t / 2 ^ k) G_k (by positivity) hGk_mem
      have hterm_le : ∀ x ∈ level k, (diskDelta x.1) ^ 3 ≤ (t / 2 ^ k) ^ 3 := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact pow_le_pow_left₀ (diskDelta_pos (hΛ_ball x.2)).le hx'.2 3
      calc ∑ x ∈ level k, (diskDelta x.1) ^ 3
          ≤ ∑ _ ∈ level k, (t / 2 ^ k) ^ 3 := Finset.sum_le_sum hterm_le
        _ = ((level k).card : ℝ) * (t / 2 ^ k) ^ 3 := by simp
        _ ≤ (K₁ / (t / 2 ^ k)) * (t / 2 ^ k) ^ 3 :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = K₁ * t ^ 2 * (1 / 4 : ℝ) ^ k := by
            have htk_ne : t / 2 ^ k ≠ 0 := by positivity
            calc (K₁ / (t / 2 ^ k)) * (t / 2 ^ k) ^ 3
                = K₁ * ((t / 2 ^ k) ^ 2 * ((t / 2 ^ k) / (t / 2 ^ k))) := by ring
              _ = K₁ * ((t / 2 ^ k) ^ 2 * 1) := by rw [div_self htk_ne]
              _ = K₁ * t ^ 2 * (((2 : ℝ) ^ k)⁻¹ ^ 2) := by ring
              _ = K₁ * t ^ 2 * (1 / 4 : ℝ) ^ k := by
                  congr 1
                  rw [← inv_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div, inv_pow]
                  norm_num
    calc ∑ x ∈ F_le, (diskDelta x.1) ^ 3
        = ∑ x ∈ (Finset.range (N + 1)).biUnion level, (diskDelta x.1) ^ 3 := by rw [hunion_eq]
      _ = ∑ k ∈ Finset.range (N + 1), ∑ x ∈ level k, (diskDelta x.1) ^ 3 :=
          Finset.sum_biUnion hdisj_level
      _ ≤ ∑ k ∈ Finset.range (N + 1), K₁ * t ^ 2 * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum hlevel_bound
      _ = K₁ * t ^ 2 * ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ K₁ * t ^ 2 * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
            _ (fun _ _ ↦ by positivity)
      _ = K₁ * t ^ 2 * (1 - (1 / 4 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = ((4 / 3) * K₁) * t ^ 2 := by norm_num; ring
  have hsum := summable_of_sum_le hf_nonneg hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private noncomputable def lowerMassConst {M : ℝ} (hM : 0 < M) : ℝ :=
  let b_M := (hyperbolicDist_angular_bound hM).choose
  let a_M : ℝ := Real.exp (-M) / 4
  let d_M : ℝ := 4 * Real.exp M
  let α : ℝ := min (1 / 2) (1 / (2 * d_M))
  let R_M : ℝ := (Real.pi / 2) * b_M * α
  (Real.pi / R_M) * (a_M * α) ^ 3

private lemma lowerMassConst_pos {M : ℝ} (hM : 0 < M) : 0 < lowerMassConst hM := by
  have hb_M : 0 < (hyperbolicDist_angular_bound hM).choose :=
    (hyperbolicDist_angular_bound hM).choose_spec.1
  have hα : 0 < min (1 / 2) (1 / (2 * (4 * Real.exp M))) := lt_min (by norm_num) (by positivity)
  have hR : 0 < (Real.pi / 2) * (hyperbolicDist_angular_bound hM).choose *
      min (1 / 2) (1 / (2 * (4 * Real.exp M))) :=
    mul_pos (mul_pos (by positivity) hb_M) hα
  dsimp [lowerMassConst]
  exact mul_pos (div_pos Real.pi_pos hR) (pow_pos (mul_pos (by positivity) hα) 3)

private lemma lower_bound_massAccum {M : ℝ} (hM : 0 < M)
    {E : Set ℂ} (hE_sub : E ⊆ Metric.sphere (0 : ℂ) 1)
    {Λ : Set ℂ} (hΛ_sub : Λ ⊆ gammaSector E) (hsep : IsPoincareSeparated M Λ)
    (hΛ_max : ∀ z ∈ gammaSector E, ∃ w ∈ Λ, poincareDist z w < M) :
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      lowerMassConst hM * haarCircle.real E * t ^ 2 ≤ massAccum Λ t := by
  have hΛ_ball : Λ ⊆ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ mem_ball_of_mem_gammaSector hE_sub (hΛ_sub hz)
  let K₁ : ℝ := shellCardConst M
  have hK₁_pos : 0 < K₁ := shellCardConst_pos hM
  have hshell := finset_shell_card_le hM hΛ_ball hsep
  have hupper := summable_and_massAccum_le hM hΛ_ball hsep
  let b_M := (hyperbolicDist_angular_bound hM).choose
  have hb_M : 0 < b_M := (hyperbolicDist_angular_bound hM).choose_spec.1
  have hang := @(hyperbolicDist_angular_bound hM).choose_spec.2
  let a_M : ℝ := Real.exp (-M) / 4
  let d_M : ℝ := 4 * Real.exp M
  have ha_M : 0 < a_M := by positivity
  have hd_M : 0 < d_M := by positivity
  let α : ℝ := min (1 / 2) (1 / (2 * d_M))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hdα_le : d_M * α ≤ 1 := by
    have h1 : α ≤ 1 / (2 * d_M) := min_le_right _ _
    have h2 : d_M * α ≤ d_M * (1 / (2 * d_M)) := mul_le_mul_of_nonneg_left h1 hd_M.le
    have h3 : d_M * (1 / (2 * d_M)) = 1 / 2 := by field_simp [hd_M.ne']
    linarith
  let R_M : ℝ := (Real.pi / 2) * b_M * α
  have hR_M : 0 < R_M := by positivity
  let c_M : ℝ := (Real.pi / R_M) * (a_M * α) ^ 3
  change ∀ t : ℝ, 0 < t → t ≤ 1 →
    c_M * haarCircle.real E * t ^ 2 ≤ massAccum Λ t
  intro t ht0 ht1
  let Λ_t : Set Λ := {x : Λ | (a_M * α) * t ≤ diskDelta x.1 ∧ diskDelta x.1 ≤ t}
  have hΛ_t_fin : Λ_t.Finite := by
    obtain ⟨K₀, hK₀⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
        (eventually_gt_atTop (a_M * α)⁻¹)).exists
    have hlow_t : t / 2 ^ (K₀ + 1) < (a_M * α) * t := by
      have h1 : 1 < (2 : ℝ) ^ (K₀ + 1) * (a_M * α) := by
        have hpow_le : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ (K₀ + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ K₀)
        have hlt : (a_M * α)⁻¹ < (2 : ℝ) ^ (K₀ + 1) := lt_of_lt_of_le hK₀ hpow_le
        rwa [inv_lt_comm₀ (by positivity) (by positivity), inv_eq_one_div,
          div_lt_iff₀ (by positivity), mul_comm] at hlt
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hsub_union : Λ_t ⊆ ⋃ k ∈ Finset.range (K₀ + 1),
        {x : Λ | (t / 2 ^ k) / 2 < diskDelta x.1 ∧ diskDelta x.1 ≤ t / 2 ^ k} := by
      intro x hx
      simp only [Λ_t, mem_ofPred_eq] at hx
      have hex_k : ∃ k : ℕ, t / 2 ^ (k + 1) < diskDelta x.1 :=
        ⟨K₀, lt_of_lt_of_le hlow_t hx.1⟩
      classical
      let k := Nat.find hex_k
      have hk_le : k ≤ K₀ := Nat.find_min' hex_k (lt_of_lt_of_le hlow_t hx.1)
      have hk_low : (t / 2 ^ k) / 2 < diskDelta x.1 := by
        rw [div_div, ← pow_succ]
        exact Nat.find_spec hex_k
      have hk_high : diskDelta x.1 ≤ t / 2 ^ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, pow_zero, div_one]
          exact hx.2
        · obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          have hnot : ¬ (t / 2 ^ (m + 1) < diskDelta x.1) :=
            Nat.find_min hex_k (by omega)
          rw [hkm]
          exact not_lt.mp hnot
      rw [mem_iUnion]
      refine ⟨k, ?_⟩
      rw [mem_iUnion]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hk_low, hk_high⟩
    refine Set.Finite.subset
      ((Finset.range (K₀ + 1)).finite_toSet.biUnion fun k _ ↦ ?_) hsub_union
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      hinf.exists_subset_card_eq (Nat.floor (K₁ / (t / 2 ^ k)) + 1)
    let G : Finset ℂ := F.image Subtype.val
    have hG_card : (G.card : ℝ) = (F.card : ℝ) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hG_mem : ∀ w ∈ G,
        w ∈ Λ ∧ (t / 2 ^ k) / 2 < diskDelta w ∧ diskDelta w ≤ t / 2 ^ k := by
      intro w hw
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hw
      have hxk := hF_sub hxF
      exact ⟨x.2, hxk.1, hxk.2⟩
    have hle := hshell (t / 2 ^ k) G (by positivity) hG_mem
    rw [hG_card, hF_card, Nat.cast_add, Nat.cast_one] at hle
    have hgt : K₁ / (t / 2 ^ k) < (Nat.floor (K₁ / (t / 2 ^ k)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  let F_t : Finset Λ := hΛ_t_fin.toFinset
  have hE_cover : E ⊆ ⋃ x ∈ F_t,
      {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist (x.1 / (‖x.1‖ : ℂ)) w ≤ R_M * t} := by
    intro ζ hζE
    have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1 := hE_sub hζE
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
    have hαt_pos : 0 < α * t := mul_pos hα_pos ht0
    have hαt_half : α * t ≤ 1 / 2 := by nlinarith
    let r : ℝ := Real.sqrt (1 - α * t)
    have hr_sq : r ^ 2 = 1 - α * t := Real.sq_sqrt (by linarith)
    have hr_half : 1 / 2 < r := by
      have hpos_r : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith
    have hr_lt1 : r < 1 := by
      have hpos_r : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith
    have hr_pos : 0 < r := by linarith
    let z : ℂ := (r : ℂ) * ζ
    have hz_sec : z ∈ gammaSector E := ⟨r, ⟨hr_half, hr_lt1⟩, ζ, hζE, rfl⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_mem_gammaSector hE_sub hz_sec
    have hz_norm : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ1, mul_one]
    have hz_div : z / (‖z‖ : ℂ) = ζ := by
      rw [hz_norm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    have hδz : diskDelta z = α * t := by
      rw [diskDelta_def, hz_norm, hr_sq]
      ring
    obtain ⟨w, hwΛ, hzw⟩ := hΛ_max z hz_sec
    have hw_sec : w ∈ gammaSector E := hΛ_sub hwΛ
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_mem_gammaSector hE_sub hw_sec
    have hw_half : 1 / 2 < ‖w‖ := half_lt_norm_of_mem_gammaSector hE_sub hw_sec
    have hrat := hyperbolicDist_delta_ratio hz_ball hw_ball hM hzw
    rw [hδz] at hrat
    have hδw_low : (a_M * α) * t ≤ diskDelta w := by
      dsimp [a_M]
      have hassoc : (Real.exp (-M) / 4 * α) * t = Real.exp (-M) / 4 * (α * t) := by ring
      rw [hassoc]
      exact hrat.1
    have hδw_high : diskDelta w ≤ t := by
      have h1 : d_M * (α * t) ≤ t := by
        calc d_M * (α * t) = (d_M * α) * t := by ring
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right hdα_le ht0.le
          _ = t := one_mul t
      dsimp [d_M] at h1
      linarith [hrat.2]
    have hx_mem : (⟨w, hwΛ⟩ : Λ) ∈ F_t := by
      rw [hΛ_t_fin.mem_toFinset]
      exact ⟨hδw_low, hδw_high⟩
    have harc_le : arcDist (w / (‖w‖ : ℂ)) ζ ≤ R_M * t := by
      rw [arcDist_comm, ← hz_div, arcDist_def]
      have h2 := (hang hz_ball hw_ball (hz_norm ▸ hr_half) hw_half hzw).2
      rw [hδz] at h2
      calc 2 * Real.arcsin (‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ / 2)
          ≤ Real.pi / 2 * b_M * (α * t) := h2
        _ = R_M * t := by dsimp [R_M]; ring
    rw [mem_iUnion]
    refine ⟨⟨w, hwΛ⟩, ?_⟩
    rw [mem_iUnion]
    exact ⟨hx_mem, hζ_sph, harc_le⟩
  have hhaar_le : haarCircle E ≤
      ENNReal.ofReal ((F_t.card : ℝ) * ((R_M * t) / Real.pi)) := by
    calc haarCircle E
        ≤ haarCircle (⋃ x ∈ F_t,
            {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist (x.1 / (‖x.1‖ : ℂ)) w ≤ R_M * t}) :=
          measure_mono hE_cover
      _ ≤ ∑ x ∈ F_t, haarCircle
            {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist (x.1 / (‖x.1‖ : ℂ)) w ≤ R_M * t} :=
          measure_biUnion_finset_le F_t _
      _ ≤ ∑ _ ∈ F_t, ENNReal.ofReal ((R_M * t) / Real.pi) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hx_half : 1 / 2 < ‖x.1‖ := half_lt_norm_of_mem_gammaSector hE_sub (hΛ_sub x.2)
          have hx_pos : 0 < ‖x.1‖ := by linarith
          have hx_sph : x.1 / (‖x.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hx_pos.le, div_self hx_pos.ne']
          exact haarCircle_arcBall_le hx_sph (by positivity)
      _ = ENNReal.ofReal ((F_t.card : ℝ) * ((R_M * t) / Real.pi)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hhaar_real : haarCircle.real E ≤ (F_t.card : ℝ) * ((R_M * t) / Real.pi) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhaar_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by positivity))] at h
  have hcard_ge : (Real.pi / R_M) * haarCircle.real E / t ≤ (F_t.card : ℝ) := by
    have h1 : haarCircle.real E * Real.pi ≤ (F_t.card : ℝ) * (R_M * t) := by
      have := mul_le_mul_of_nonneg_right hhaar_real Real.pi_pos.le
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcancel : (F_t.card : ℝ) * ((R_M * t) / Real.pi) * Real.pi =
          (F_t.card : ℝ) * (R_M * t) := by field_simp [hpi_ne]
      linarith
    rw [div_le_iff₀ ht0]
    have h2 : (Real.pi / R_M) * haarCircle.real E ≤ (F_t.card : ℝ) * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR_M]
      linarith
    exact h2
  have hsum_pos := (hupper t ht0).1
  have hsum_ge : ((a_M * α) * t) ^ 3 * (F_t.card : ℝ) ≤ massAccum Λ t := by
    rw [massAccum_def]
    have hfin_ge : ((a_M * α) * t) ^ 3 * (F_t.card : ℝ) ≤
        ∑ x ∈ F_t, (if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0) := by
      calc ((a_M * α) * t) ^ 3 * (F_t.card : ℝ)
          = ∑ _ ∈ F_t, ((a_M * α) * t) ^ 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ F_t, (if diskDelta x.1 ≤ t then (diskDelta x.1) ^ 3 else 0) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [hΛ_t_fin.mem_toFinset] at hx
            rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx.2).elim]
            exact pow_le_pow_left₀ (by positivity) hx.1 3
    refine hfin_ge.trans (hsum_pos.sum_le_tsum F_t fun x _ ↦ ?_)
    split_ifs
    · exact pow_nonneg (diskDelta_pos (hΛ_ball x.2)).le 3
    · exact le_rfl
  calc c_M * haarCircle.real E * t ^ 2
      = ((a_M * α) * t) ^ 3 * ((Real.pi / R_M) * haarCircle.real E / t) := by
          have ht_ne : t ≠ 0 := ht0.ne'
          dsimp [c_M]
          field_simp [ht_ne]
    _ ≤ ((a_M * α) * t) ^ 3 * (F_t.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_ge (by positivity)
    _ ≤ massAccum Λ t := hsum_ge

/-- **Proposition 4.3 (`prop:4-3`, `eq:4-4`)**: for `M > 0`, there exist constants `c_M, C_M > 0`
depending only on `M` such that for every closed subset `E ⊆ Metric.sphere (0 : ℂ) 1`, there exists
a countable `M`-separated subset `Λ ⊆ gammaSector E` with no interior accumulation points in
`Metric.ball (0 : ℂ) 1`, boundary accumulation set `closure Λ ∩ Metric.sphere (0 : ℂ) 1 = E`, and
two-sided `t ^ 2` mass-accumulation bounds on `(0, 1]`. -/
theorem exists_maximal_poincareSep_gammaSector {M : ℝ} (hM : 0 < M) :
    ∃ (c_M C_M : ℝ), 0 < c_M ∧ 0 < C_M ∧
      ∀ {E : Set ℂ}, IsClosed E → E ⊆ Metric.sphere (0 : ℂ) 1 →
        ∃ (Λ : Set ℂ),
          Λ.Countable ∧ Λ ⊆ gammaSector E ∧
          (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → M ≤ poincareDist z w) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal Λ)) ∧
          closure Λ ∩ Metric.sphere (0 : ℂ) 1 = E ∧
          (∀ t : ℝ, 0 < t → t ≤ 1 →
            c_M * haarCircle.real E * t ^ 2 ≤ massAccum Λ t ∧ massAccum Λ t ≤ C_M * t ^ 2) := by
  refine ⟨lowerMassConst hM, upperMassConst M,
    lowerMassConst_pos hM, upperMassConst_pos hM, fun {E} hE_closed hE_sub ↦ ?_⟩
  obtain ⟨Λ, hΛ_sub, hsep, hΛ_max⟩ := exists_maximal_poincareSeparated_gammaSector hM E
  have hΛ_ball : Λ ⊆ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ mem_ball_of_mem_gammaSector hE_sub (hΛ_sub hz)
  have hno_acc : ∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal Λ) :=
    fun z hz ↦ not_accPt_of_poincareSeparated hM hΛ_ball hsep hz
  have hΛ_count : Λ.Countable :=
    countable_of_no_accPt_in_self fun z hz ↦ hno_acc z (hΛ_ball hz)
  have hclos : closure Λ ∩ Metric.sphere (0 : ℂ) 1 = E :=
    closure_inter_sphere_eq_of_maximal hM hE_closed hE_sub hΛ_sub hΛ_max
  have hupper := summable_and_massAccum_le hM hΛ_ball hsep
  have hlower := lower_bound_massAccum hM hE_sub hΛ_sub hsep hΛ_max
  exact ⟨Λ, hΛ_count, hΛ_sub, hsep, hno_acc, hclos,
    fun t ht0 ht1 ↦ ⟨hlower t ht0 ht1, (hupper t ht0).2⟩⟩

end BoundarySectors

end Papers.arxiv_2609_23804
