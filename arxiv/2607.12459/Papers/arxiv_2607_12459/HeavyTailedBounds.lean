module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2607_12459.EntropyBounds
public import Papers.arxiv_2607_12459.StableCoupling

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Cdf

/-!
# Analytical Three-Region Convergence Bounds for Heavy-Tailed Renormalisation

Formalizes the three-region `L¹` convergence engine for `arXiv:2607.12459v1`
(`RIHRG-final-14072026.tex`, Section 3.4 `ss.thmheavy`, Lemmas `lem:approx1` L1203–1319 and
`lem:approx2` L1360–1368), proved under standard Lean axioms (using the repaired `entrbd2Kernel`
from `EntropyBounds`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

open TauCeti.Probability (uniformMeasure)

/-! ### Monotonic quantile positivity and upper-tail lower bound -/

section UpperTailQuantiles

private lemma quantile_nonneg_of_Iio_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ ν.quantile u :=
  ordConnected_Ici.quantile_mem (by rw [ae_iff]; simpa [Set.Iio] using hν0) hu.1 hu.2

private lemma quantile_pos_of_Iic_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) (h0 : ν {0} = 0) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ν.quantile u :=
  (Measure.lt_quantile_iff ν hu.1 hu.2).mpr (by
    simpa [cdf_eq_real, measureReal_def, (show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by
      ext; simp [le_iff_lt_or_eq]) ▸ measure_union_null hν0 h0] using hu.1)

/-- For `A > 0`, `γ ∈ (0, 1)`, and `u ∈ (0, 1)`, `(scaledPosStableMeasure A γ).quantile u > 0`. -/
lemma quantile_pos_scaledPosStableMeasure {A γ u : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < (scaledPosStableMeasure A γ).quantile u :=
  let _ := isProbabilityMeasure_scaledPosStableMeasure (A := A) hγ0 hγ1
  let _ := nullSingletonClass_scaledPosStableMeasure hA hγ0 hγ1
  quantile_pos_of_Iic_zero (scaledPosStableMeasure_Iio_zero hA hγ0 hγ1) (measure_singleton 0) hu

/-- Under `μ ≪ volume` supported on `[0, ∞)` with `β > 0`, `m > 0`, and `u ∈ (0, 1)`,
`(rescaledBlockPowerLaw μ β γ m ℓ).quantile u > 0` for every `ℓ : ℕ`. -/
lemma quantile_pos_rescaledBlockPowerLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) (γ : ℝ) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (rescaledBlockPowerLaw μ β γ m ℓ).quantile u :=
  let _ := nullSingletonClass_rescaledBlockPowerLaw hac hμ0 hβ γ hm ℓ
  quantile_pos_of_Iic_zero (rescaledBlockPowerLaw_Iio_zero hμ0 β γ m ℓ) (measure_singleton 0) hu

/-- **Uniform upper-tail quantile lower bound**: there exist `κ₁ > 0` and `y₀ > 0` such that for
all `ℓ : ℕ` and `u ∈ (0, 1)`, `y₀ ≤ F.quantile u` implies `κ₁ * F.quantile u < F_ℓ.quantile u`. -/
theorem exists_linear_lower_bound_quantile_rescaledBlockPowerLaw {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ κ₁ > 0, ∃ y₀ > 0, ∀ ℓ : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      y₀ ≤ (scaledPosStableMeasure A (α / β)).quantile u →
      κ₁ * (scaledPosStableMeasure A (α / β)).quantile u <
        (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile u := by
  have hβ := hα.trans hαβ; set γ : ℝ := α / β
  have hγ0 : 0 < γ := div_pos hα hβ; have hγ1 : γ < 1 := (div_lt_one hβ).mpr hαβ
  let F := scaledPosStableMeasure A γ; let F_ℓ := rescaledBlockPowerLaw μ β γ m
  let _ := isProbabilityMeasure_scaledPosStableMeasure (A := A) hγ0 hγ1
  let _ := nullSingletonClass_scaledPosStableMeasure hA hγ0 hγ1
  rcases exists_lower_bound_tail_rescaledBlockPowerLaw hμ0 hA hα hαβ htail hm with
    ⟨x₁, hx₁_pos, c₁, hc₁_pos, hbd⟩
  rcases Filter.eventually_atTop.mp (((hasPowerLawTail_def F A γ).mp
    (hasPowerLawTail_scaledPosStableMeasure hA hγ0 hγ1)).eventually
      (eventually_lt_nhds (by linarith : A < 2 * A))) with ⟨y₁', hy₁'⟩
  let κ₁ := min (1 / 2) ((c₁ / (4 * A)) ^ (1 / γ))
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hκ₁_bd : 4 * A ≤ c₁ * κ₁ ^ (-γ) := by
    have hr := Real.rpow_le_rpow_of_nonpos hκ₁_pos (min_le_right _ _) (neg_nonpos.mpr hγ0.le)
    rw [← Real.rpow_mul (by positivity), mul_neg, one_div_mul_cancel hγ0.ne',
      Real.rpow_neg_one, inv_div] at hr
    exact (by field_simp [hc₁_pos.ne'] : 4 * A = c₁ * (4 * A / c₁)).trans_le (by gcongr)
  let y₀ := max y₁' (x₁ / κ₁)
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨κ₁, hκ₁_pos, y₀, hy₀_pos, fun ℓ u hu hy₀_le ↦ ?_⟩
  set y := F.quantile u; have hy_pos : 0 < y := hy₀_pos.trans_le hy₀_le
  have hstrict : F.real (Set.Ioi y) < (F_ℓ ℓ).real (Set.Ioi (κ₁ * y)) := by
    have hF := mul_le_mul_of_nonneg_right (hy₁' y ((le_max_left _ _).trans hy₀_le)).le
      (Real.rpow_nonneg hy_pos.le (-γ))
    rw [mul_right_comm, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hF
    exact hF.trans_lt ((mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) hκ₁_bd)
      (Real.rpow_pos_of_pos hy_pos _)).trans_le (by
        simpa [Real.mul_rpow hκ₁_pos.le hy_pos.le, mul_assoc] using
          hbd ℓ (κ₁ * y) ((div_le_iff₀' hκ₁_pos).mp ((le_max_right _ _).trans hy₀_le))))
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf F y, Measure.cdf_quantile_of_noAtoms F hu.1 hu.2,
    Measure.measureReal_Ioi_eq_one_sub_cdf (F_ℓ ℓ) (κ₁ * y)] at hstrict
  exact (Measure.lt_quantile_iff (F_ℓ ℓ) hu.1 hu.2).mpr (by linarith)

end UpperTailQuantiles

/-! ### Uniform pointwise envelope for `entrbd2Kernel` and `entrbd1Kernel` bounds -/

section PointwiseEnvelopes

/-- Deterministic pointwise envelope dominating `entrbd2Kernel a v w` when `|a - v| ≤ ρ`. -/
def entrbd2Pointwise (ρ v w : ℝ) : ℝ :=
  (1 / w) * Real.exp ρ * (Real.exp (-min v w) * (min 1 ρ + min 1 |v - w|)) +
    Real.exp ρ * Real.exp (-v) * (min 1 ρ + ρ + 2 * |v - w|)

/-- Definitional unfolding of `entrbd2Pointwise`. -/
lemma entrbd2Pointwise_def (ρ v w : ℝ) : entrbd2Pointwise ρ v w =
    (1 / w) * Real.exp ρ * (Real.exp (-min v w) * (min 1 ρ + min 1 |v - w|)) +
      Real.exp ρ * Real.exp (-v) * (min 1 ρ + ρ + 2 * |v - w|) := (rfl)

/-- `entrbd2Pointwise 0 w w` vanishes along the diagonal. -/
@[simp, grind =] lemma entrbd2Pointwise_zero_diag (w : ℝ) : entrbd2Pointwise 0 w w = 0 := by
  simp [entrbd2Pointwise_def]

/-- Nonnegativity of `entrbd2Pointwise ρ v w` when `0 ≤ ρ` and `0 ≤ w`. -/
lemma entrbd2Pointwise_nonneg {ρ v w : ℝ} (hρ : 0 ≤ ρ) (hw : 0 ≤ w) :
    0 ≤ entrbd2Pointwise ρ v w := by
  rw [entrbd2Pointwise_def]
  have := le_min zero_le_one hρ; have := le_min zero_le_one (abs_nonneg (v - w)); positivity

/-- Continuity of `entrbd2Pointwise` at every `(ρ, v, w)` with `w ≠ 0`. -/
lemma continuousAt_entrbd2Pointwise {p : ℝ × ℝ × ℝ} (hw : p.2.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ entrbd2Pointwise q.1 q.2.1 q.2.2) p := by
  simp only [entrbd2Pointwise_def]; fun_prop (disch := exact hw)

/-- Joint measurability of `entrbd2Pointwise` on `ℝ × ℝ × ℝ`. -/
lemma measurable_entrbd2Pointwise :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ entrbd2Pointwise q.1 q.2.1 q.2.2) := by
  simp only [entrbd2Pointwise_def]; fun_prop

private lemma min_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (1 : ℝ) (x + y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with hx1 | hx1
  · exact (min_le_left 1 _).trans (by linarith [min_eq_left hx1, le_min zero_le_one hy])
  · rcases le_total 1 y with hy1 | hy1
    · exact (min_le_left 1 _).trans (by linarith [min_eq_left hy1, le_min zero_le_one hx])
    · exact (min_le_right 1 _).trans (by rw [min_eq_right hx1, min_eq_right hy1])

/-- Deterministic uniform domination `entrbd2Kernel a v w ≤ entrbd2Pointwise ρ v w` whenever
`|a - v| ≤ ρ`, `0 ≤ ρ`, and `0 ≤ w`. -/
theorem entrbd2Kernel_le_entrbd2Pointwise {a v w ρ : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hav : |a - v| ≤ ρ) : entrbd2Kernel a v w ≤ entrbd2Pointwise ρ v w := by
  rw [entrbd2Kernel_def, entrbd2Pointwise_def, mul_assoc (1 / w)]
  have hva : v - ρ ≤ a := by linarith [(abs_le.mp hav).1]
  have hmin_vw : min v w - ρ ≤ min a w :=
    le_min (by linarith [min_le_left v w]) (by linarith [min_le_right v w])
  have hexp_vw : Real.exp (-min a w) ≤ Real.exp ρ * Real.exp (-min v w) :=
    Real.exp_add ρ (-min v w) ▸ Real.exp_le_exp.mpr (by linarith)
  have hmin_aw : min (1 : ℝ) |a - w| ≤ min 1 ρ + min 1 |v - w| := (min_le_min_left 1
    ((abs_sub_le a v w).trans (by linarith))).trans (min_one_add_le hρ (abs_nonneg _))
  have h1 := mul_le_mul hexp_vw hmin_aw (le_min zero_le_one (abs_nonneg _)) (by positivity)
  have h2 := mul_le_mul (le_mul_of_one_le_left (Real.exp_pos (-min v w)).le (Real.one_le_exp hρ))
    (le_add_of_nonneg_left (le_min zero_le_one hρ)) (le_min zero_le_one (abs_nonneg (v - w)))
    (by positivity)
  have hexp_av : Real.exp (-min a v) ≤ Real.exp ρ * Real.exp (-v) :=
    Real.exp_add ρ (-v) ▸ Real.exp_le_exp.mpr (by linarith [le_min hva (by linarith : v - ρ ≤ v)])
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le (h1.trans_eq (by ring))
    (h2.trans_eq (by ring))) (one_div_nonneg.mpr hw)) (mul_le_mul hexp_av (by
      linarith [min_le_min_left (1 : ℝ) hav, abs_sub_le a v w]) (by positivity) (by positivity))

private lemma exp_neg_mul_self_le_one (x : ℝ) : Real.exp (-x) * x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith [Real.exp_pos (-x)]

private lemma one_add_mul_exp_neg_half_antitone {M w : ℝ} (hM : 1 ≤ M) (hMw : M ≤ w) :
    (1 + w) * Real.exp (-(w / 2)) ≤ (1 + M) * Real.exp (-(M / 2)) := by
  have hmul := mul_le_mul ((by nlinarith : 1 + w ≤ (1 + M) * (1 + (w - M) / 2)).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((w - M) / 2)] :
      1 + (w - M) / 2 ≤ Real.exp ((w - M) / 2)) (by positivity)))
    (by rw [← Real.exp_add]; ring_nf :
      Real.exp (-(w / 2)) = Real.exp (-(M / 2)) * Real.exp (-((w - M) / 2))).le
    (Real.exp_pos _).le (by positivity)
  rwa [mul_assoc, mul_left_comm (Real.exp ((w - M) / 2)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at hmul

private lemma entrbd2Pointwise_first_le {ρ v w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hw : 0 ≤ w)
    (hmin : 0 ≤ min v w) : (1 / w) * Real.exp ρ *
      (Real.exp (-min v w) * (min 1 ρ + min 1 |v - w|)) ≤ 2 * Real.exp 1 * w⁻¹ := by
  have hprod : Real.exp (-min v w) * (min 1 ρ + min 1 |v - w|) ≤ 2 := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hmin)
    have := add_nonneg (le_min zero_le_one hρ0) (le_min zero_le_one (abs_nonneg (v - w)))
    nlinarith [min_le_left (1 : ℝ) ρ, min_le_left (1 : ℝ) |v - w|]
  rw [one_div]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρ1)
    (inv_nonneg.mpr hw)) hprod (by positivity) (by positivity)).trans_eq (by ring)

private lemma entrbd2Pointwise_second_le {ρ v w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hv : 0 ≤ v)
    (hw : 0 ≤ w) : Real.exp ρ * Real.exp (-v) * (min 1 ρ + ρ + 2 * |v - w|) ≤
      4 * Real.exp 1 + 2 * Real.exp 1 * (Real.exp (-v) * w) := by
  have habs : |v - w| ≤ v + w := abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner : Real.exp (-v) * (min 1 ρ + ρ + 2 * |v - w|) ≤ 4 + 2 * (Real.exp (-v) * w) := by
    have := mul_le_mul_of_nonneg_left (by linarith [min_le_left (1 : ℝ) ρ] :
      min 1 ρ + ρ + 2 * |v - w| ≤ 2 + 2 * v + 2 * w) (Real.exp_pos (-v)).le
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv), exp_neg_mul_self_le_one v]
  rw [mul_assoc (Real.exp ρ)]; exact (mul_le_mul (Real.exp_le_exp.mpr hρ1) hinner (by positivity)
    (Real.exp_pos _).le).trans_eq (by ring)

/-- Uniform domination on `(0, ∞)` for `0 ≤ ρ ≤ 1` and `0 ≤ v`. -/
lemma entrbd2Pointwise_le_inv_add_linear {ρ v w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hv : 0 ≤ v)
    (hw : 0 < w) : entrbd2Pointwise ρ v w ≤ 2 * Real.exp 1 * w⁻¹ + 4 * Real.exp 1 * (1 + w) := by
  rw [entrbd2Pointwise_def]
  nlinarith [entrbd2Pointwise_first_le hρ0 hρ1 hw.le (le_min hv hw.le),
    entrbd2Pointwise_second_le hρ0 hρ1 hv hw.le,
    mul_le_of_le_one_left hw.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)), Real.exp_pos 1]

/-- Exponential decay bound on `entrbd2Pointwise ρ v w` on `{M ≤ w}` when `|v - w| ≤ w / 4`,
`2 ≤ M`, and `0 ≤ ρ ≤ 1`. -/
lemma entrbd2Pointwise_le_of_close {ρ v w M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hM : 2 ≤ M)
    (hMw : M ≤ w) (hclose : |v - w| ≤ w / 4) :
    entrbd2Pointwise ρ v w ≤ 3 * Real.exp 1 * ((1 + M) * Real.exp (-(M / 2))) := by
  have hv_low : 3 * w / 4 ≤ v := by linarith [(abs_le.mp hclose).1]
  have h1 : (1 / w) * Real.exp ρ * (Real.exp (-min v w) * (min 1 ρ + min 1 |v - w|)) ≤
      Real.exp 1 * ((1 + w) * Real.exp (-(w / 2))) := (mul_le_mul (mul_le_mul
    (one_div_le_one_div_of_le two_pos (hM.trans hMw)) (Real.exp_le_exp.mpr hρ1)
    (Real.exp_pos _).le (by positivity)) (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg
    (le_min (by linarith) (by linarith) : w / 2 ≤ min v w))) (by
      linarith [min_le_left (1 : ℝ) ρ, min_le_left (1 : ℝ) |v - w|] :
      min 1 ρ + min 1 |v - w| ≤ 2) (add_nonneg (le_min zero_le_one hρ0)
    (le_min zero_le_one (abs_nonneg _))) (Real.exp_pos _).le) (by positivity)
    (by positivity)).trans ((by ring : (1 / 2 : ℝ) * Real.exp 1 * (Real.exp (-(w / 2)) * 2) =
      Real.exp 1 * (1 * Real.exp (-(w / 2)))).le.trans (by gcongr; linarith))
  have h2 : Real.exp ρ * Real.exp (-v) * (min 1 ρ + ρ + 2 * |v - w|) ≤
      2 * Real.exp 1 * ((1 + w) * Real.exp (-(w / 2))) := (mul_le_mul (mul_le_mul
    (Real.exp_le_exp.mpr hρ1) (Real.exp_le_exp.mpr (by linarith : -v ≤ -(w / 2)))
    (Real.exp_pos _).le (Real.exp_pos _).le) (by linarith [min_le_left (1 : ℝ) ρ, hclose] :
      min 1 ρ + ρ + 2 * |v - w| ≤ 2 * (1 + w)) (by positivity) (by positivity)).trans_eq (by ring)
  rw [entrbd2Pointwise_def]; exact (by linarith : _ ≤ 3 * Real.exp 1 *
    ((1 + w) * Real.exp (-(w / 2)))).trans (mul_le_mul_of_nonneg_left
    (one_add_mul_exp_neg_half_antitone (by linarith) hMw) (by positivity))

/-- Large-`w` bound on `entrbd2Pointwise ρ v w` without closeness (`0 ≤ ρ ≤ 1`, `0 ≤ v`,
`2 ≤ w`). -/
lemma entrbd2Pointwise_le_const_add_exp_mul {ρ v w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hv : 0 ≤ v)
    (hw : 2 ≤ w) :
    entrbd2Pointwise ρ v w ≤ 5 * Real.exp 1 + 2 * Real.exp 1 * (Real.exp (-v) * w) := by
  rw [entrbd2Pointwise_def]
  have := entrbd2Pointwise_first_le hρ0 hρ1 (by linarith) (le_min hv (by linarith))
  nlinarith [inv_anti₀ two_pos hw, Real.exp_pos 1,
    entrbd2Pointwise_second_le hρ0 hρ1 hv (by linarith : 0 ≤ w)]

/-- Sharp small-`b` bound `entrbd1Kernel a b ≤ 1 / b + b` for `0 ≤ a` and `0 ≤ b`. -/
theorem entrbd1Kernel_le_inv_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entrbd1Kernel a b ≤ 1 / b + b := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [entrbd1Kernel_of_lt hba]; exact (div_le_div_of_nonneg_right (by
      nlinarith [min_le_left (1 : ℝ) (a - b), le_min zero_le_one (sub_pos.mpr hba).le] :
      (min (1 : ℝ) (a - b)) ^ 2 ≤ 1) hb).trans (le_add_of_nonneg_right hb)
  · rw [entrbd1Kernel_self]; positivity
  · rw [entrbd1Kernel_of_gt hab]; nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha),
      (Real.exp_pos (-a)).le, one_div_nonneg.mpr hb]

/-- Tail decay bound on `entrbd1Kernel v w` on `{M ≤ w}` when `|v - w| ≤ w / 4` and `2 ≤ M`. -/
lemma entrbd1Kernel_le_of_close_ge {v w M : ℝ} (hM : 2 ≤ M) (hMw : M ≤ w)
    (hclose : |v - w| ≤ w / 4) : entrbd1Kernel v w ≤ 1 / M + (1 + M) * Real.exp (-(M / 2)) := by
  have hexp : Real.exp (-(3 * w / 4)) * (w / 4) ≤ (1 + w) * Real.exp (-(w / 2)) := by
    nlinarith [Real.exp_le_exp.mpr (by linarith : -(3 * w / 4) ≤ -(w / 2)),
      Real.exp_pos (-(w / 2)), hM.trans hMw]
  exact (entrbd1Kernel_le_of_abs_sub_le_quarter (by linarith) hclose).trans (add_le_add
    (one_div_le_one_div_of_le (by linarith) hMw)
    (hexp.trans (one_add_mul_exp_neg_half_antitone (by linarith) hMw)))

/-- Large-`w` bound on `entrbd1Kernel v w` without closeness (`0 ≤ v`, `2 ≤ w`). -/
lemma entrbd1Kernel_le_inv_add_exp_mul {v w : ℝ} (hv : 0 ≤ v) (hw : 2 ≤ w) :
    entrbd1Kernel v w ≤ 1 / 2 + Real.exp (-v) * w := by
  rcases lt_trichotomy w v with hwv | rfl | hvw
  · rw [entrbd1Kernel_of_lt hwv]; linarith [(div_le_div_of_nonneg_right (by
      nlinarith [min_le_left (1 : ℝ) (v - w), le_min zero_le_one (sub_pos.mpr hwv).le] :
      (min (1 : ℝ) (v - w)) ^ 2 ≤ 1) (by linarith)).trans (one_div_le_one_div_of_le two_pos hw),
      mul_nonneg (Real.exp_pos (-v)).le (by linarith : 0 ≤ w)]
  · rw [entrbd1Kernel_self]; positivity
  · rw [entrbd1Kernel_of_gt hvw]; nlinarith [(Real.exp_pos (-v)).le]

end PointwiseEnvelopes

/-! ### Three-region `L¹` convergence on `uniformMeasure 0 1` and its product -/

section ThreeRegionConvergence

private lemma inv_sq_eq_rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : (x⁻¹) ^ 2 = x ^ (-2 : ℝ) := by
  rcases hx.eq_or_lt with rfl | _
  · simp
  · rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast, inv_pow]

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} {φ : α → β} (hmp : MeasurePreserving φ ν₁ ν₂)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν₂) : ∫ x, g (φ x) ∂ν₁ = ∫ y, g y ∂ν₂ := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)]

private lemma exp_neg_mul_le_inv {c w v : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hv : c * w ≤ v) :
    Real.exp (-v) * w ≤ c⁻¹ := by
  have h1 : Real.exp (-v) * w ≤ c⁻¹ * (Real.exp (-(c * w)) * (c * w)) := (mul_le_mul
    (Real.exp_le_exp.mpr (neg_le_neg hv)) (by field_simp [hc.ne'] : w = (c * w) / c).le
    hw (Real.exp_pos _).le).trans_eq (by ring)
  simpa using h1.trans ((mul_le_mul_of_nonneg_left (exp_neg_mul_self_le_one (c * w))
    (inv_pos.mpr hc).le).trans_eq (mul_one _))

private lemma edge_exp_mul_le_of_one_large {B κ₁ y₀ y₁ y₂ x₁ x₂ : ℝ} (hB : 0 < B) (hκ₁ : 0 < κ₁)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 < x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hy₂_le : y₂ ≤ y₀)
    (hx₁_bd : κ₁ * y₁ ≤ x₁) : Real.exp (-(B * x₁ * x₂)) * (B * y₁ * y₂) ≤
      max (1 / κ₁ ^ 2) (y₀ / κ₁) * (1 + x₁⁻¹ + x₂⁻¹) := by
  have hy₀ : 0 ≤ y₀ := hy₂.trans hy₂_le; let z : ℝ := B * κ₁ * y₁ * x₂
  have hv_ge : z ≤ B * x₁ * x₂ := (by dsimp only [z]; ring : z = B * (κ₁ * y₁) * x₂) ▸
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₁_bd hB.le) hx₂.le
  have hw_le : B * y₁ * y₂ ≤ (y₀ / κ₁) * x₂⁻¹ * z := by
    have : (y₀ / κ₁) * x₂⁻¹ * z = B * y₁ * y₀ := by
      dsimp only [z]; field_simp [hκ₁.ne', hx₂.ne']
    linarith [mul_le_mul_of_nonneg_left hy₂_le (mul_nonneg hB.le hy₁)]
  have h1 : Real.exp (-(B * x₁ * x₂)) * (B * y₁ * y₂) ≤ (y₀ / κ₁) * x₂⁻¹ :=
    ((mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hv_ge)) hw_le (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
        (exp_neg_mul_self_le_one z) (by positivity : 0 ≤ (y₀ / κ₁) * x₂⁻¹)).trans_eq (mul_one _))
  exact h1.trans (mul_le_mul (le_max_right _ _) (by linarith [inv_nonneg.mpr hx₁])
    (by positivity) (by positivity))

/-- **Uniform `L²` edge domination**: for `g_ℓ(p) = 1 + (F_ℓ.quantile p.1)⁻¹ +
(F_ℓ.quantile p.2)⁻¹`, eventually `MemLp g_ℓ 2 (U.prod U)` with uniformly bounded `L²` norm,
and on `{M < B * F.quantile p.1 * F.quantile p.2}`, the exponential product is `≤ C_e * g_ℓ p`. -/
theorem invSq_edge_memLp2_and_integral_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hκ : 0 < κ) (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ M C₂ C_e : ℝ, 2 ≤ M ∧ 0 ≤ C₂ ∧ 0 ≤ C_e ∧ ∀ᶠ ℓ : ℕ in atTop,
      let F := scaledPosStableMeasure A (α / β)
      let F_ℓ := rescaledBlockPowerLaw μ β (α / β) m ℓ
      let g : ℝ × ℝ → ℝ := fun p ↦ 1 + (F_ℓ.quantile p.1)⁻¹ + (F_ℓ.quantile p.2)⁻¹
      MemLp g 2 ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) ∧
      (∫ p, g p ^ 2 ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1))) ≤ C₂ ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo 0 1 → p.2 ∈ Set.Ioo 0 1 →
        M < B * F.quantile p.1 * F.quantile p.2 →
        Real.exp (-(B * F_ℓ.quantile p.1 * F_ℓ.quantile p.2)) *
          (B * F.quantile p.1 * F.quantile p.2) ≤ C_e * g p := by
  rcases exists_linear_lower_bound_quantile_rescaledBlockPowerLaw hμ0 hA hα hαβ htail
    (m := m) (by omega) with ⟨κ₁, hκ₁_pos, y₀, _, hq_bd⟩
  rcases eventually_integrable_and_integral_rpow_neg_rescaledBlockPowerLaw hμ0 hA hα hαβ hκ
    two_pos htail hlow hm with ⟨C_neg, _, hev⟩
  let U : Measure ℝ := uniformMeasure 0 1; let U2 := U.prod U; let M := max 2 (B * y₀ ^ 2)
  let C₂ := 3 * (1 + 2 * C_neg); let C_e := max (1 / κ₁ ^ 2) (y₀ / κ₁)
  refine ⟨M, C₂, C_e, le_max_left _ _, by positivity, by positivity, hev.mono fun ℓ
    ⟨hzero, hint_rpow, hint_le⟩ ↦ ?_⟩
  let F := scaledPosStableMeasure A (α / β); let F_ℓ := rescaledBlockPowerLaw μ β (α / β) m ℓ
  let h : ℝ → ℝ := fun u ↦ (F_ℓ.quantile u)⁻¹; let g : ℝ × ℝ → ℝ := fun p ↦ 1 + h p.1 + h p.2
  have hae_nn : ∀ᵐ x ∂F_ℓ, 0 ≤ x :=
    ae_iff.mpr (by simpa [Set.Iio] using rescaledBlockPowerLaw_Iio_zero hμ0 β (α / β) m ℓ)
  have hq_mp : MeasurePreserving F_ℓ.quantile U F_ℓ :=
    ⟨Measure.measurable_quantile F_ℓ, map_quantile_uniformMeasure F_ℓ⟩
  have hint_sq_U : Integrable (fun u : ℝ ↦ h u ^ 2) U := hq_mp.integrable_comp_of_integrable
    (hint_rpow.congr (hae_nn.mono fun _ hx ↦ (inv_sq_eq_rpow_neg_two hx).symm))
  have hint_sq_U_le : ∫ u, h u ^ 2 ∂U ≤ C_neg := by
    rw [integral_comp_mp hq_mp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ (x⁻¹) ^ 2) F_ℓ),
      integral_congr_ae (hae_nn.mono fun _ hx ↦ inv_sq_eq_rpow_neg_two hx)]; exact hint_le
  have hmp1 := measurePreserving_fst (μ := U) (ν := U)
  have hmp2 := measurePreserving_snd (μ := U) (ν := U)
  have hmem_h : MemLp h 2 U := (memLp_two_iff_integrable_sq
    (Measure.measurable_quantile F_ℓ).inv.aestronglyMeasurable).mpr hint_sq_U
  have hmem_g : MemLp g 2 U2 := ((memLp_const (1 : ℝ)).add
    (hmem_h.comp_measurePreserving hmp1)).add (hmem_h.comp_measurePreserving hmp2)
  refine ⟨hmem_g, ?_, fun p hp1 hp2 hM_lt ↦ ?_⟩
  · have h1 : Integrable (fun p ↦ h p.1 ^ 2) U2 := hmp1.integrable_comp_of_integrable hint_sq_U
    have h2 : Integrable (fun p ↦ h p.2 ^ 2) U2 := hmp2.integrable_comp_of_integrable hint_sq_U
    have h11 : Integrable (fun p ↦ 1 + h p.1 ^ 2) U2 := (integrable_const (1 : ℝ)).add h1
    have hg_sq : ∫ p, g p ^ 2 ∂U2 ≤ ∫ p, 3 * (1 + h p.1 ^ 2 + h p.2 ^ 2) ∂U2 := integral_mono
      ((memLp_two_iff_integrable_sq hmem_g.aestronglyMeasurable).mp hmem_g)
      ((h11.add h2).const_mul 3) fun p ↦ by
        dsimp only [g]
        nlinarith [sq_nonneg (h p.1 - 1), sq_nonneg (h p.2 - 1), sq_nonneg (h p.1 - h p.2)]
    rw [integral_const_mul, integral_add h11 h2, integral_add (integrable_const 1) h1,
      integral_const, probReal_univ, one_smul, integral_comp_mp hmp1 hint_sq_U.1,
      integral_comp_mp hmp2 hint_sq_U.1] at hg_sq; dsimp only [C₂]; linarith
  set y₁ := F.quantile p.1; set y₂ := F.quantile p.2
  set x₁ := F_ℓ.quantile p.1; set x₂ := F_ℓ.quantile p.2
  have hxpos : ∀ {u}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 < F_ℓ.quantile u := fun hu ↦
    quantile_pos_of_Iic_zero (rescaledBlockPowerLaw_Iio_zero hμ0 β (α / β) m ℓ) hzero hu
  have hx₁_pos := hxpos hp1; have hx₂_pos := hxpos hp2
  have hγ0 := div_pos hα (hα.trans hαβ); have hγ1 := (div_lt_one (hα.trans hαβ)).mpr hαβ
  have hy₁_nn := (quantile_pos_scaledPosStableMeasure hA hγ0 hγ1 hp1).le
  have hy₂_nn := (quantile_pos_scaledPosStableMeasure hA hγ0 hγ1 hp2).le
  rcases le_or_gt y₀ y₁ with hy1 | hy1 <;> rcases le_or_gt y₀ y₂ with hy2 | hy2
  · refine (exp_neg_mul_le_inv (sq_pos_of_pos hκ₁_pos) (by positivity) ((by ring :
        κ₁ ^ 2 * (B * y₁ * y₂) = B * (κ₁ * y₁) * (κ₁ * y₂)) ▸ mul_le_mul
        (mul_le_mul_of_nonneg_left (hq_bd ℓ p.1 hp1 hy1).le hB.le) (hq_bd ℓ p.2 hp2 hy2).le
        (by positivity) (by positivity))).trans ?_
    rw [← one_div]; exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
      (by dsimp only [g, h]; linarith [inv_pos.mpr hx₁_pos, inv_pos.mpr hx₂_pos]))
  · exact edge_exp_mul_le_of_one_large hB hκ₁_pos hx₁_pos.le hx₂_pos hy₁_nn hy₂_nn hy2.le
      (hq_bd ℓ p.1 hp1 hy1).le
  · rw [mul_right_comm B x₁ x₂, mul_right_comm B y₁ y₂]
    exact (edge_exp_mul_le_of_one_large hB hκ₁_pos hx₂_pos.le hx₁_pos hy₂_nn hy₁_nn hy1.le
      (hq_bd ℓ p.2 hp2 hy2).le).trans_eq (by dsimp only [g, h]; ring)
  · linarith [mul_lt_mul_of_pos_left (by nlinarith : y₁ * y₂ < y₀ ^ 2) hB,
      (le_max_right 2 (B * y₀ ^ 2)).trans_lt hM_lt]

/-- **Uniform loop exponential domination**: for `B > 0` and `C ≥ 0`, on `{M < (B y^2 + C y)/2}`,
`exp (-((B x^2 + C x)/2)) * ((B y^2 + C y)/2) ≤ C_l` for a constant `C_l` independent of `ℓ`. -/
theorem exists_loop_exp_mul_le_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B C : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hC : 0 ≤ C) (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ M C_l : ℝ, 2 ≤ M ∧ 0 ≤ C_l ∧ ∀ ℓ : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      let F := scaledPosStableMeasure A (α / β)
      let F_ℓ := rescaledBlockPowerLaw μ β (α / β) m ℓ
      M < (B * F.quantile u ^ 2 + C * F.quantile u) / 2 →
      Real.exp (-((B * F_ℓ.quantile u ^ 2 + C * F_ℓ.quantile u) / 2)) *
        ((B * F.quantile u ^ 2 + C * F.quantile u) / 2) ≤ C_l := by
  rcases exists_linear_lower_bound_quantile_rescaledBlockPowerLaw hμ0 hA hα hαβ htail hm with
    ⟨κ₁, hκ₁_pos, y₀, _, hq_bd⟩
  let M : ℝ := max 2 ((B * y₀ ^ 2 + C * y₀) / 2); let c : ℝ := min κ₁ (κ₁ ^ 2)
  have hc_pos : 0 < c := lt_min hκ₁_pos (sq_pos_of_pos hκ₁_pos)
  refine ⟨M, c⁻¹, le_max_left _ _, (inv_pos.mpr hc_pos).le, fun ℓ u hu hM_lt ↦ ?_⟩
  set y := (scaledPosStableMeasure A (α / β)).quantile u
  set x := (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile u
  have hy_nn := (quantile_pos_scaledPosStableMeasure hA
    (div_pos hα (hα.trans hαβ)) ((div_lt_one (hα.trans hαβ)).mpr hαβ) hu).le
  have hy₀_le : y₀ ≤ y := by_contra fun hnot ↦ by
    push Not at hnot
    nlinarith [mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hnot) hB,
      mul_le_mul_of_nonneg_left hnot.le hC, le_max_right (2 : ℝ) ((B * y₀ ^ 2 + C * y₀) / 2)]
  have hx_bd := (hq_bd ℓ u hu hy₀_le).le
  have hsq := (mul_pow κ₁ y 2).symm.le.trans (pow_le_pow_left₀ (by positivity) hx_bd 2)
  exact exp_neg_mul_le_inv hc_pos (by positivity) (by
    linarith [mul_le_mul_of_nonneg_right (min_le_right κ₁ (κ₁ ^ 2))
        (mul_nonneg hB.le (sq_nonneg y)), mul_le_mul_of_nonneg_left hsq hB.le,
      mul_le_mul_of_nonneg_right (min_le_left κ₁ (κ₁ ^ 2)) (mul_nonneg hC hy_nn),
      mul_le_mul_of_nonneg_left hx_bd hC])

private abbrev ThreeRegionKernel (K : ℕ → ℝ → ℝ → ℝ) (A₁ A₂ : ℝ) (tailBound : ℝ → ℝ)
    (B₁ B₂ : ℝ) : Prop :=
  (∀ ℓ, Measurable (fun q : ℝ × ℝ ↦ K ℓ q.1 q.2)) ∧ (∀ ℓ a b, 0 ≤ b → 0 ≤ K ℓ a b) ∧
  (∀ {s : ℕ → ℝ} {b : ℝ}, 0 < b → Tendsto s atTop (𝓝 b) →
    Tendsto (fun ℓ ↦ K ℓ (s ℓ) b) atTop (𝓝 0)) ∧
  (0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ᶠ ℓ in atTop, ∀ a b, 0 ≤ a → 0 < b → K ℓ a b ≤ A₁ * b⁻¹ + A₂ * (1 + b)) ∧
  (Tendsto tailBound atTop (𝓝 0) ∧ ∀ M : ℝ, 2 ≤ M → ∀ᶠ ℓ in atTop, ∀ a b,
    M ≤ b → |a - b| ≤ b / 4 → K ℓ a b ≤ tailBound M) ∧
  (0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ᶠ ℓ in atTop, ∀ a b, 0 ≤ a → 2 ≤ b →
    K ℓ a b ≤ B₁ + B₂ * (Real.exp (-a) * b))

private lemma tendsto_integral_zero_of_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (bound : Ω → ℝ) (hF_meas : ∀ ℓ, AEStronglyMeasurable (F ℓ) P)
    (hbound : ∀ᶠ ℓ in atTop, ∀ᵐ x ∂P, ‖F ℓ x‖ ≤ bound x) (hbi : Integrable bound P)
    (htend : ∀ᵐ x ∂P, Tendsto (fun ℓ ↦ F ℓ x) atTop (𝓝 0)) :
    Tendsto (fun ℓ ↦ ∫ x, F ℓ x ∂P) atTop (𝓝 0) :=
  (tendsto_integral_filter_of_dominated_convergence (f := fun _ : Ω ↦ (0 : ℝ)) (F := F) bound
    (Filter.Eventually.of_forall hF_meas) hbound hbi htend).trans_eq (by simp)

private lemma tendsto_integral_threeRegion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℕ → Ω → ℝ) (w : Ω → ℝ) (g : ℕ → Ω → ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (hv_meas : ∀ ℓ, Measurable (v ℓ)) (hw_meas : Measurable w) (hw_pos : ∀ᵐ x ∂P, 0 < w x)
    (hvw_tend : ∀ᵐ x ∂P, Tendsto (fun ℓ ↦ v ℓ x) atTop (𝓝 (w x)))
    (hw_inv_int : Integrable (fun x ↦ (w x)⁻¹) P) (hv_nn : ∀ ℓ, ∀ᵐ x ∂P, 0 ≤ v ℓ x)
    {A₁ A₂ : ℝ} {tailBound : ℝ → ℝ} {B₁ B₂ : ℝ} (hK : ThreeRegionKernel K A₁ A₂ tailBound B₁ B₂)
    (M₀ C_bd C₂ : ℝ) (hM₀ : 2 ≤ M₀) (hCbd : 0 ≤ C_bd)
    (hg_L2 : ∀ᶠ ℓ in atTop, MemLp (g ℓ) 2 P ∧ ∫ x, g ℓ x ^ 2 ∂P ≤ C₂)
    (hlarge : ∀ᶠ ℓ in atTop, ∀ᵐ x ∂P,
      M₀ < w x → Real.exp (-v ℓ x) * w x ≤ C_bd * g ℓ x ∧ 1 ≤ g ℓ x) :
    (∀ᶠ ℓ in atTop, Integrable (fun x ↦ K ℓ (v ℓ x) (w x)) P) ∧
      Tendsto (fun ℓ ↦ ∫ x, K ℓ (v ℓ x) (w x) ∂P) atTop (𝓝 0) := by
  rcases hK with ⟨hKm, hK0, hKt, ⟨hA₁, hA₂, hK_gen⟩, ⟨htail_t, hK_good⟩, ⟨hB₁, hB₂, hK_lg⟩⟩
  let f : ℕ → Ω → ℝ := fun ℓ x ↦ K ℓ (v ℓ x) (w x); let A₃ : ℝ := B₁ + B₂ * C_bd
  have hA₃ : 0 ≤ A₃ := by positivity
  have hf_meas : ∀ ℓ, Measurable (f ℓ) := fun ℓ ↦ (hKm ℓ).comp ((hv_meas ℓ).prodMk hw_meas)
  have hf_nn : ∀ᶠ ℓ in atTop, ∀ᵐ x ∂P, 0 ≤ f ℓ x :=
    Filter.Eventually.of_forall fun ℓ ↦ hw_pos.mono fun _ h ↦ hK0 ℓ _ _ h.le
  have hf_gen : ∀ᶠ ℓ in atTop, ∀ᵐ x ∂P, 0 < w x → f ℓ x ≤ A₁ * (w x)⁻¹ + A₂ * (1 + w x) :=
    hK_gen.mono fun ℓ hK ↦ (hv_nn ℓ).mono fun _ hvx hwx ↦ hK _ _ hvx hwx
  have hf_lg : ∀ᶠ ℓ in atTop, ∀ᵐ x ∂P, M₀ < w x → f ℓ x ≤ A₃ * g ℓ x :=
    (hK_lg.and hlarge).mono fun ℓ ⟨hK, hlg⟩ ↦ (hv_nn ℓ).mp (hlg.mono fun _ hx hvx hwM ↦
      (hK _ _ hvx (hM₀.trans hwM.le)).trans (by have := hx hwM; dsimp only [A₃]; nlinarith))
  have hint : ∀ᶠ ℓ in atTop, Integrable (f ℓ) P := by
    filter_upwards [hf_nn, hf_gen, hf_lg, hg_L2] with ℓ hnn hgen hlg ⟨hg_lp, _⟩
    refine (((hw_inv_int.const_mul A₁).add (integrable_const (A₂ * (1 + M₀)))).add
      ((hg_lp.integrable one_le_two).abs.const_mul A₃)).mono' (hf_meas ℓ).aestronglyMeasurable ?_
    filter_upwards [hw_pos, hnn, hgen, hlg] with x hwx hfx0 hfgen hflg
    rw [Real.norm_of_nonneg hfx0]; dsimp only [Pi.add_apply]
    rcases le_or_gt (w x) M₀ with hwM | hwM
    · exact ((hfgen hwx).trans (by gcongr)).trans (le_add_of_nonneg_right (by positivity))
    · linarith [(hflg hwM).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA₃),
        show 0 ≤ A₁ * (w x)⁻¹ + A₂ * (1 + M₀) by positivity]
  refine ⟨hint, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  let φ : ℕ → Ω → ℝ := fun n x ↦
    {y | w y ≤ ((n : ℝ) + 1)⁻¹}.indicator (fun y ↦ A₁ * |(w y)⁻¹| + 2 * A₂) x
  have hφ_int : Integrable (fun x ↦ A₁ * |(w x)⁻¹| + 2 * A₂) P :=
    (hw_inv_int.abs.const_mul A₁).add (integrable_const (2 * A₂))
  have hφ_ind : ∀ n, Integrable (φ n) P :=
    fun n ↦ hφ_int.indicator (measurableSet_le hw_meas measurable_const)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hφ_tend : Tendsto (fun n : ℕ ↦ ∫ x, φ n x ∂P) atTop (𝓝 0) :=
    tendsto_integral_zero_of_bound P φ _ (fun n ↦ (hφ_ind n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (by positivity)))
      hφ_int (hw_pos.mono fun x hx ↦ tendsto_const_nhds.congr'
        ((hinv.eventually (eventually_lt_nhds hx)).mono fun _ hn ↦ by simp [φ, hn.not_ge]))
  rcases (hφ_tend.eventually (eventually_lt_nhds (by linarith : 0 < δ / 4))).exists with ⟨n₀, hn₀⟩
  let ε : ℝ := ((n₀ : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
  rcases ((htail_t.eventually (eventually_lt_nhds (by linarith : 0 < δ / 4))).and
    (eventually_ge_atTop (max M₀ 2))).exists with ⟨M, hM_tail, hM_ge⟩
  have hM_ge_M₀ : M₀ ≤ M := (le_max_left M₀ 2).trans hM_ge
  have hM_nn : 0 ≤ 1 + M := by linarith [(le_max_right M₀ 2).trans hM_ge]
  let A_mid : Set Ω := {x | ε < w x ∧ w x ≤ M}
  let S_bad : ℕ → Set Ω := fun ℓ ↦ {x | w x / 4 < |v ℓ x - w x|}
  have hA_mid_m : MeasurableSet A_mid :=
    (measurableSet_lt measurable_const hw_meas).inter (measurableSet_le hw_meas measurable_const)
  have hS_bad_m : ∀ ℓ, MeasurableSet (S_bad ℓ) := fun ℓ ↦ measurableSet_lt
    (hw_meas.div_const 4) (continuous_abs.measurable.comp ((hv_meas ℓ).sub hw_meas))
  have hmid_tend : Tendsto (fun ℓ ↦ ∫ x, A_mid.indicator (f ℓ) x ∂P) atTop (𝓝 0) :=
    tendsto_integral_zero_of_bound P _ (fun _ ↦ A₁ * ε⁻¹ + A₂ * (1 + M))
      (fun ℓ ↦ ((hf_meas ℓ).indicator hA_mid_m).aestronglyMeasurable)
      ((hf_nn.and hf_gen).mono fun ℓ ⟨hnn, hgen⟩ ↦ hnn.mp (hgen.mono fun x hfgen hfx0 ↦ by
        by_cases hx : x ∈ A_mid
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hfx0]
          exact (hfgen (hε_pos.trans hx.1)).trans (add_le_add (mul_le_mul_of_nonneg_left
            (inv_anti₀ hε_pos hx.1.le) hA₁) (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hA₂))
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity)) (integrable_const _)
      ((hw_pos.mp (hvw_tend.mono fun _ hvx hwx ↦ hKt hwx hvx)).mono fun x hx ↦ by
        by_cases h : x ∈ A_mid <;> simp [f, h, hx])
  have hbad_tend : Tendsto (fun ℓ ↦ A₃ * √(P.real (S_bad ℓ) * C₂)) atTop (𝓝 0) := by
    have hS_ind : Tendsto (fun ℓ ↦ P.real (S_bad ℓ)) atTop (𝓝 0) := by
      simp_rw [← integral_indicator_one (hS_bad_m _)]
      refine tendsto_integral_zero_of_bound P _ (fun _ ↦ 1) (fun ℓ ↦
        (measurable_const.indicator (hS_bad_m ℓ)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ℓ ↦ Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S_bad ℓ <;> simp [hx]) (integrable_const _)
        (hw_pos.mp (hvw_tend.mono fun x hvx hwx ↦ tendsto_const_nhds.congr'
          (((by simpa [sub_self] using (hvx.sub_const (w x)).abs :
            Tendsto (fun ℓ ↦ |v ℓ x - w x|) atTop (𝓝 0)).eventually
            (eventually_lt_nhds (by linarith : 0 < w x / 4))).mono
            fun _ hle ↦ by simp [S_bad, hle.not_gt])))
    simpa using ((hS_ind.mul_const C₂).sqrt).const_mul A₃
  refine eventually_atTop.mp ?_
  filter_upwards [hint, hf_nn, hf_gen, hK_good M (hM₀.trans hM_ge_M₀), hf_lg, hg_L2,
    hmid_tend.eventually (eventually_lt_nhds (by linarith : 0 < δ / 4)),
    hbad_tend.eventually (eventually_lt_nhds (by linarith : 0 < δ / 4))]
    with ℓ hℓ_int hnn hgen hgood hlg ⟨hg_lp, hg_sq_le⟩ hmid_lt hbad_lt
  let ind : Ω → ℝ := (S_bad ℓ).indicator (fun _ ↦ (1 : ℝ))
  have hind_mem : MemLp ind 2 P := (memLp_const (1 : ℝ)).indicator (hS_bad_m ℓ).nullMeasurableSet
  have hI12 : Integrable (fun x ↦ φ n₀ x + A_mid.indicator (f ℓ) x) P :=
    (hφ_ind n₀).add (hℓ_int.indicator hA_mid_m)
  have hI123 : Integrable (fun x ↦ φ n₀ x + A_mid.indicator (f ℓ) x + max (tailBound M) 0) P :=
    hI12.add (integrable_const _)
  have hI4 : Integrable (fun x ↦ A₃ * (ind x * |g ℓ x|)) P :=
    (hind_mem.integrable_mul hg_lp.abs).const_mul A₃
  have hmono := integral_mono_ae hℓ_int (hI123.add hI4) (by
    filter_upwards [hw_pos, hnn, hgen, hlg] with x hwx hfx0 hfgen hflg
    dsimp only [Pi.add_apply]
    have hs0 : 0 ≤ φ n₀ x := Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have hm0 : 0 ≤ A_mid.indicator (f ℓ) x := Set.indicator_nonneg (fun _ _ ↦ hfx0) _
    have hg0 : 0 ≤ max (tailBound M) 0 := le_max_right _ _
    have hb0 : 0 ≤ A₃ * (ind x * |g ℓ x|) := mul_nonneg hA₃ (mul_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
    rcases le_or_gt (w x) ε with h1 | h1
    · have : φ n₀ x = A₁ * (w x)⁻¹ + 2 * A₂ := by simp [φ, ε, h1, abs_of_pos hwx]
      linarith [hfgen hwx, mul_le_mul_of_nonneg_left (by linarith : 1 + w x ≤ 2) hA₂]
    · rcases le_or_gt (w x) M with h2 | h2
      · rw [Set.indicator_of_mem (show x ∈ A_mid from ⟨h1, h2⟩)]; linarith
      · rcases le_or_gt |v ℓ x - w x| (w x / 4) with h3 | h3
        · linarith [hgood _ _ h2.le h3, le_max_left (tailBound M) 0]
        · rw [show ind x = 1 by simp [ind, S_bad, h3], one_mul]
          linarith [(hflg (hM_ge_M₀.trans_lt h2)).trans
            (mul_le_mul_of_nonneg_left (le_abs_self _) hA₃)])
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hI123 hI4, integral_add hI12 (integrable_const _),
    integral_add (hφ_ind n₀) (hℓ_int.indicator hA_mid_m), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hmono
  have hprod_sq : (∫ x, ind x * |g ℓ x| ∂P) ^ 2 ≤ P.real (S_bad ℓ) * C₂ := by
    refine (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hind_mem hg_lp.abs).trans ?_
    rw [(by funext x; by_cases hx : x ∈ S_bad ℓ <;> simp [ind, hx] :
        (fun x ↦ ind x ^ 2) = (S_bad ℓ).indicator 1), integral_indicator_one (hS_bad_m ℓ),
      show (fun x ↦ |g ℓ| x ^ 2) = fun x ↦ g ℓ x ^ 2 by funext x; exact sq_abs _]
    exact mul_le_mul_of_nonneg_left hg_sq_le measureReal_nonneg
  have := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hprod_sq) hA₃).trans_lt hbad_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hnn)]
  linarith [max_lt hM_tail (by linarith : 0 < δ / 4)]

private lemma tendsto_one_add_mul_exp_neg_half :
    Tendsto (fun M : ℝ ↦ (1 + M) * Real.exp (-(M / 2))) atTop (𝓝 0) := by
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
    (tendsto_id.atTop_div_const two_pos))
  simpa [add_mul, neg_mul, div_eq_inv_mul] using h1.add
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2 : ℝ) (by norm_num))

private lemma ae_mem_Ioo_prod_uniform :
    ∀ᵐ p : ℝ × ℝ ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  (measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure).and
    (measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure)

private lemma tendsto_edge_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hκ : 0 < κ) (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    {m : ℕ} (hm : 2 ≤ m) {K : ℕ → ℝ → ℝ → ℝ} {A₁ A₂ : ℝ} {tailBound : ℝ → ℝ} {B₁ B₂ : ℝ}
    (hK : ThreeRegionKernel K A₁ A₂ tailBound B₁ B₂) :
    let F := scaledPosStableMeasure A (α / β); let F_ℓ := rescaledBlockPowerLaw μ β (α / β) m
    let f : ℕ → ℝ × ℝ → ℝ := fun ℓ p ↦ K ℓ
      (B * (F_ℓ ℓ).quantile p.1 * (F_ℓ ℓ).quantile p.2) (B * F.quantile p.1 * F.quantile p.2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) ((uniformMeasure 0 1).prod (uniformMeasure 0 1))) ∧
    Tendsto (fun ℓ ↦ ∫ p, f ℓ p ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)))
      atTop (𝓝 0) := by
  have hγ0 := div_pos hα (hα.trans hαβ); have hγ1 := (div_lt_one (hα.trans hαβ)).mpr hαβ
  rcases invSq_edge_memLp2_and_integral_sq_le hμ0 hA hα hαβ hB hκ htail hlow hm with
    ⟨M₀, C₂, C_e, hM₀, _, hCe, hev_L2⟩
  have hq := lem_ht_coupling_iii hμ0 hA hα hαβ htail hm
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hmp : MeasurePreserving (stdPosStableMeasure (α / β)).quantile (uniformMeasure 0 1) _ :=
    ⟨Measure.measurable_quantile _, map_quantile_uniformMeasure _⟩
  let qℓ := fun ℓ u ↦ (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile u
  let q := (scaledPosStableMeasure A (α / β)).quantile
  have hq_nn : ∀ ℓ {u}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ qℓ ℓ u := fun ℓ {_} hu ↦
    quantile_nonneg_of_Iio_zero (rescaledBlockPowerLaw_Iio_zero hμ0 β (α / β) m ℓ) hu
  have hqm (ν : Measure ℝ) : Measurable (fun p : ℝ × ℝ ↦ B * ν.quantile p.1 * ν.quantile p.2) :=
    by have := Measure.measurable_quantile ν; fun_prop
  refine tendsto_integral_threeRegion _ (fun ℓ p ↦ B * qℓ ℓ p.1 * qℓ ℓ p.2)
    (fun p ↦ B * q p.1 * q p.2) (fun ℓ p ↦ 1 + (qℓ ℓ p.1)⁻¹ + (qℓ ℓ p.2)⁻¹) K
    (fun _ ↦ hqm _) (hqm _) (ae_mem_Ioo_prod_uniform.mono fun _ ⟨h1, h2⟩ ↦ mul_pos
      (mul_pos hB (quantile_pos_scaledPosStableMeasure hA hγ0 hγ1 h1))
      (quantile_pos_scaledPosStableMeasure hA hγ0 hγ1 h2))
    ((measurePreserving_fst.quasiMeasurePreserving.ae hq).mp
      ((measurePreserving_snd.quasiMeasurePreserving.ae hq).mono
        fun _ h2 h1 ↦ (h1.const_mul B).mul h2))
    (((hmp.prod hmp).integrable_comp_of_integrable (integrable_inv_edge_stdPosStableMeasure
      hγ0 hγ1 (δ := B * stableAttractorScale A (α / β) ^ 2))).congr
      (ae_mem_Ioo_prod_uniform.mono fun _ ⟨h1, h2⟩ ↦ by
        dsimp only [Function.comp_apply, Prod.map, q]
        rw [scaledPosStableMeasure_quantile_eq hA hγ0 hγ1 h1,
          scaledPosStableMeasure_quantile_eq hA hγ0 hγ1 h2]; congr 1; ring))
    (fun ℓ ↦ ae_mem_Ioo_prod_uniform.mono fun _ ⟨h1, h2⟩ ↦
      mul_nonneg (mul_nonneg hB.le (hq_nn ℓ h1)) (hq_nn ℓ h2))
    hK M₀ C_e C₂ hM₀ hCe (hev_L2.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
    (hev_L2.mono fun ℓ ⟨_, _, hbd⟩ ↦ ae_mem_Ioo_prod_uniform.mono fun p ⟨h1, h2⟩ hwM ↦
      ⟨hbd p h1 h2 hwM, by linarith [inv_nonneg.mpr (hq_nn ℓ h1), inv_nonneg.mpr (hq_nn ℓ h2)]⟩)

private lemma tendsto_loop_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B C : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hC : 0 ≤ C) (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m)
    {K : ℕ → ℝ → ℝ → ℝ} {A₁ A₂ : ℝ} {tailBound : ℝ → ℝ} {B₁ B₂ : ℝ}
    (hK : ThreeRegionKernel K A₁ A₂ tailBound B₁ B₂) :
    let F := scaledPosStableMeasure A (α / β); let F_ℓ := rescaledBlockPowerLaw μ β (α / β) m
    let f : ℕ → ℝ → ℝ := fun ℓ u ↦ K ℓ ((B * (F_ℓ ℓ).quantile u ^ 2 + C * (F_ℓ ℓ).quantile u) / 2)
      ((B * F.quantile u ^ 2 + C * F.quantile u) / 2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) (uniformMeasure 0 1)) ∧
    Tendsto (fun ℓ ↦ ∫ u, f ℓ u ∂uniformMeasure 0 1) atTop (𝓝 0) := by
  have hγ0 := div_pos hα (hα.trans hαβ); have hγ1 := (div_lt_one (hα.trans hαβ)).mpr hαβ
  rcases exists_loop_exp_mul_le_const hμ0 hA hα hαβ hB hC htail (m := m) (by omega) with
    ⟨M₀, C_l, hM₀, hCl, hbd⟩
  have hσ_pos := stableAttractorScale_pos hA hγ1
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  have hmp : MeasurePreserving (stdPosStableMeasure (α / β)).quantile (uniformMeasure 0 1) _ :=
    ⟨Measure.measurable_quantile _, map_quantile_uniformMeasure _⟩
  let qℓ := fun ℓ u ↦ (rescaledBlockPowerLaw μ β (α / β) m ℓ).quantile u
  let q := (scaledPosStableMeasure A (α / β)).quantile
  have hqm (ν : Measure ℝ) : Measurable fun u ↦ (B * ν.quantile u ^ 2 + C * ν.quantile u) / 2 :=
    by have := Measure.measurable_quantile ν; fun_prop
  refine tendsto_integral_threeRegion _ (fun ℓ u ↦ (B * qℓ ℓ u ^ 2 + C * qℓ ℓ u) / 2)
    (fun u ↦ (B * q u ^ 2 + C * q u) / 2) (fun _ _ ↦ 1) K (fun _ ↦ hqm _) (hqm _)
    (ae_mem_Ioo_uniformMeasure.mono fun _ hu ↦ by
      have := quantile_pos_scaledPosStableMeasure hA hγ0 hγ1 hu; positivity)
    ((lem_ht_coupling_iii hμ0 hA hα hαβ htail hm).mono fun _ hu ↦
      (((hu.pow 2).const_mul B).add (hu.const_mul C)).div_const 2)
    ((hmp.integrable_comp_of_integrable (integrable_inv_loop_stdPosStableMeasure
      (δ := B * stableAttractorScale A (α / β) ^ 2) (η := C * stableAttractorScale A (α / β))
      hγ0 hγ1 (by positivity) (by positivity))).congr
      (ae_mem_Ioo_uniformMeasure.mono fun _ hu ↦ by
        dsimp only [Function.comp_apply, q]
        rw [scaledPosStableMeasure_quantile_eq hA hγ0 hγ1 hu]; congr 1; ring))
    (fun ℓ ↦ ae_mem_Ioo_uniformMeasure.mono fun _ hu ↦ by
      have := quantile_nonneg_of_Iio_zero (rescaledBlockPowerLaw_Iio_zero hμ0 β (α / β) m ℓ) hu
      positivity) hK M₀ C_l 1 hM₀ hCl
    (Filter.Eventually.of_forall fun _ ↦ ⟨memLp_const 1, by simp [measureReal_def]⟩)
    (Filter.Eventually.of_forall fun ℓ ↦ ae_mem_Ioo_uniformMeasure.mono fun u hu hwM ↦
      ⟨by simpa using hbd ℓ u hu hwM, le_rfl⟩)

private lemma entrbd2Pointwise_kernel {ρ : ℕ → ℝ} (hρ_nn : ∀ ℓ, 0 ≤ ρ ℓ)
    (hρ_tend : Tendsto ρ atTop (𝓝 0)) :
    ThreeRegionKernel (fun ℓ ↦ entrbd2Pointwise (ρ ℓ)) (2 * Real.exp 1) (4 * Real.exp 1)
      (fun M ↦ 3 * Real.exp 1 * ((1 + M) * Real.exp (-(M / 2))))
      (5 * Real.exp 1) (2 * Real.exp 1) := by
  have hev : ∀ᶠ ℓ in atTop, ρ ℓ ≤ 1 := hρ_tend.eventually (eventually_le_nhds zero_lt_one)
  refine ⟨fun _ ↦ measurable_entrbd2Pointwise.comp (measurable_const.prodMk measurable_id),
    fun ℓ _ _ hb ↦ entrbd2Pointwise_nonneg (hρ_nn ℓ) hb, fun {_} {b} hb hs ↦
      (entrbd2Pointwise_zero_diag b ▸ (continuousAt_entrbd2Pointwise (p := (0, b, b))
        hb.ne').tendsto).comp (hρ_tend.prodMk_nhds (hs.prodMk_nhds tendsto_const_nhds)),
    ⟨by positivity, by positivity, hev.mono fun ℓ hρ1 _ _ ha hb ↦
      entrbd2Pointwise_le_inv_add_linear (hρ_nn ℓ) hρ1 ha hb⟩,
    ⟨by simpa using tendsto_one_add_mul_exp_neg_half.const_mul (3 * Real.exp 1), fun M hM ↦
      hev.mono fun ℓ hρ1 _ _ hwM hcl ↦ entrbd2Pointwise_le_of_close (hρ_nn ℓ) hρ1 hM hwM hcl⟩,
    ⟨by positivity, by positivity, hev.mono fun ℓ hρ1 _ _ ha hw ↦
      entrbd2Pointwise_le_const_add_exp_mul (hρ_nn ℓ) hρ1 ha hw⟩⟩

private lemma entrbd1Kernel_kernel :
    ThreeRegionKernel (fun _ ↦ entrbd1Kernel) 1 1
      (fun M : ℝ ↦ 1 / M + (1 + M) * Real.exp (-(M / 2))) (1 / 2) 1 :=
  ⟨fun _ ↦ measurable_entrbd1Kernel, fun _ _ _ hb ↦ entrbd1Kernel_nonneg hb,
    fun {_} {b} hb hs ↦ (entrbd1Kernel_self b ▸ (continuousAt_entrbd1Kernel (p := (b, b))
      hb.ne').tendsto).comp (hs.prodMk_nhds tendsto_const_nhds),
    ⟨zero_le_one, zero_le_one, Filter.Eventually.of_forall fun _ _ _ ha hb ↦
      (entrbd1Kernel_le_inv_add ha hb.le).trans (by rw [one_div]; linarith)⟩,
    ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add tendsto_one_add_mul_exp_neg_half,
      fun M hM ↦ Filter.Eventually.of_forall fun _ _ _ ↦ entrbd1Kernel_le_of_close_ge hM⟩,
    ⟨by norm_num, zero_le_one, Filter.Eventually.of_forall fun _ _ _ ha hw ↦
      (entrbd1Kernel_le_inv_add_exp_mul ha hw).trans_eq (by ring)⟩⟩

/-- **Three-region `L¹` convergence of `entrbd2Pointwise` for edges (`lem:approx1`,
off-diagonal)**. -/
theorem tendsto_integral_entrbd2Pointwise_edge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hκ : 0 < κ) (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    {m : ℕ} (hm : 2 ≤ m) {ρ : ℕ → ℝ} (hρ_nn : ∀ ℓ, 0 ≤ ρ ℓ)
    (hρ_tend : Tendsto ρ atTop (𝓝 0)) :
    let F := scaledPosStableMeasure A (α / β)
    let F_ℓ := fun ℓ ↦ rescaledBlockPowerLaw μ β (α / β) m ℓ
    let f : ℕ → ℝ × ℝ → ℝ := fun ℓ p ↦ entrbd2Pointwise (ρ ℓ)
      (B * (F_ℓ ℓ).quantile p.1 * (F_ℓ ℓ).quantile p.2) (B * F.quantile p.1 * F.quantile p.2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) ((uniformMeasure 0 1).prod (uniformMeasure 0 1))) ∧
    Tendsto (fun ℓ ↦ ∫ p, f ℓ p ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)))
      atTop (𝓝 0) :=
  tendsto_edge_kernel hμ0 hA hα hαβ hB hκ htail hlow hm (entrbd2Pointwise_kernel hρ_nn hρ_tend)

/-- **Three-region `L¹` convergence of `entrbd2Pointwise` for self-loops (`lem:approx1`,
diagonal)**. -/
theorem tendsto_integral_entrbd2Pointwise_loop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B C : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hC : 0 ≤ C) (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m)
    {ρ : ℕ → ℝ} (hρ_nn : ∀ ℓ, 0 ≤ ρ ℓ) (hρ_tend : Tendsto ρ atTop (𝓝 0)) :
    let F := scaledPosStableMeasure A (α / β)
    let F_ℓ := fun ℓ ↦ rescaledBlockPowerLaw μ β (α / β) m ℓ
    let f : ℕ → ℝ → ℝ := fun ℓ u ↦ entrbd2Pointwise (ρ ℓ)
      ((B * (F_ℓ ℓ).quantile u ^ 2 + C * (F_ℓ ℓ).quantile u) / 2)
      ((B * F.quantile u ^ 2 + C * F.quantile u) / 2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) (uniformMeasure 0 1)) ∧
    Tendsto (fun ℓ ↦ ∫ u, f ℓ u ∂uniformMeasure 0 1) atTop (𝓝 0) :=
  tendsto_loop_kernel hμ0 hA hα hαβ hB hC htail hm (entrbd2Pointwise_kernel hρ_nn hρ_tend)

/-- **Three-region `L¹` convergence of `entrbd1Kernel` for edges (`lem:approx2`, off-diag)**. -/
theorem tendsto_integral_entrbd1Kernel_edge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hκ : 0 < κ) (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    {m : ℕ} (hm : 2 ≤ m) :
    let F := scaledPosStableMeasure A (α / β)
    let F_ℓ := fun ℓ ↦ rescaledBlockPowerLaw μ β (α / β) m ℓ
    let f : ℕ → ℝ × ℝ → ℝ := fun ℓ p ↦ entrbd1Kernel
      (B * (F_ℓ ℓ).quantile p.1 * (F_ℓ ℓ).quantile p.2) (B * F.quantile p.1 * F.quantile p.2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) ((uniformMeasure 0 1).prod (uniformMeasure 0 1))) ∧
    Tendsto (fun ℓ ↦ ∫ p, f ℓ p ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)))
      atTop (𝓝 0) :=
  tendsto_edge_kernel hμ0 hA hα hαβ hB hκ htail hlow hm entrbd1Kernel_kernel

/-- **Three-region `L¹` convergence of `entrbd1Kernel` for self-loops (`lem:approx2`,
diagonal)**. -/
theorem tendsto_integral_entrbd1Kernel_loop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B C : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (hB : 0 < B) (hC : 0 ≤ C) (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m) :
    let F := scaledPosStableMeasure A (α / β)
    let F_ℓ := fun ℓ ↦ rescaledBlockPowerLaw μ β (α / β) m ℓ
    let f : ℕ → ℝ → ℝ := fun ℓ u ↦ entrbd1Kernel
      ((B * (F_ℓ ℓ).quantile u ^ 2 + C * (F_ℓ ℓ).quantile u) / 2)
      ((B * F.quantile u ^ 2 + C * F.quantile u) / 2)
    (∀ᶠ ℓ in atTop, Integrable (f ℓ) (uniformMeasure 0 1)) ∧
    Tendsto (fun ℓ ↦ ∫ u, f ℓ u ∂uniformMeasure 0 1) atTop (𝓝 0) :=
  tendsto_loop_kernel hμ0 hA hα hαβ hB hC htail hm entrbd1Kernel_kernel

end ThreeRegionConvergence

end Papers.arxiv_2607_12459
