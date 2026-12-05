module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15974.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multivariate Lipschitz Smoothing Kernels and Nadaraya–Watson Estimators

Defines Lipschitz smoothing kernels (`IsLipschitzSmoothingKernel`), the product tent witness
(`tentProdKernel`), the Median-of-Means Nadaraya–Watson estimator (`momNadarayaWatson`), and
Doob–Dynkin conditional-expectation regression versions (`IsRegressionVersion`) for
`arXiv:2610.15974v1` (Section 3).

## Main declarations

* `Papers.«arxiv-2610.15974».IsLipschitzSmoothingKernel`,
  `Papers.«arxiv-2610.15974».tentProdKernel`, `Papers.«arxiv-2610.15974».rescaledKernel`
* `Papers.«arxiv-2610.15974».momNadarayaWatson`, `Papers.«arxiv-2610.15974».nwSmoothedTarget`
* `Papers.«arxiv-2610.15974».IsRegressionVersion`,
  `Papers.«arxiv-2610.15974».exists_isRegressionVersion`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 3
(`\label{sec:regression}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section SmoothingKernels

/-- A multivariate function `Ker : (Fin d → ℝ) → ℝ` is a Lipschitz probability smoothing kernel
with supremum bound `K_sup` and $\ell^\infty$-Lipschitz constant `L_Ker` if `Ker ≥ 0`, `Ker` is
Lebesgue integrable with unit integral, `Ker u ≤ K_sup` everywhere, and
`|Ker u - Ker v| ≤ L_Ker * ‖u - v‖` for all `u, v`. -/
def IsLipschitzSmoothingKernel {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (K_sup L_Ker : ℝ) : Prop :=
  (∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧
    (∀ u, Ker u ≤ K_sup) ∧ (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖)

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsLipschitzSmoothingKernel`. -/
lemma isLipschitzSmoothingKernel_def {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (K_sup L_Ker : ℝ) :
    IsLipschitzSmoothingKernel Ker K_sup L_Ker =
      ((∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧
        (∀ u, Ker u ≤ K_sup) ∧ (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖)) := rfl

@[simp, grind =]
lemma isLipschitzSmoothingKernel_iff {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ} :
    IsLipschitzSmoothingKernel Ker K_sup L_Ker ↔
      (∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧
        (∀ u, Ker u ≤ K_sup) ∧ (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖) := Iff.rfl

/-- Pointwise nonnegativity of a kernel satisfying `IsLipschitzSmoothingKernel`. -/
lemma IsLipschitzSmoothingKernel.nonneg {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) (u : Fin d → ℝ) : 0 ≤ Ker u := hKer.1 u
/-- Lebesgue integrability of a kernel satisfying `IsLipschitzSmoothingKernel`. -/
lemma IsLipschitzSmoothingKernel.integrable {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : Integrable Ker volume := hKer.2.1
/-- Unit total Lebesgue integral of a kernel satisfying `IsLipschitzSmoothingKernel`. -/
lemma IsLipschitzSmoothingKernel.integral_eq_one {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : ∫ u, Ker u = 1 := hKer.2.2.1
/-- Pointwise supremum bound of a kernel satisfying `IsLipschitzSmoothingKernel`. -/
lemma IsLipschitzSmoothingKernel.le_sup {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) (u : Fin d → ℝ) : Ker u ≤ K_sup :=
  hKer.2.2.2.1 u
/-- Pointwise $\ell^\infty$-Lipschitz bound of a kernel satisfying `IsLipschitzSmoothingKernel`. -/
lemma IsLipschitzSmoothingKernel.abs_sub_le {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) (u v : Fin d → ℝ) :
    |Ker u - Ker v| ≤ L_Ker * ‖u - v‖ := hKer.2.2.2.2 u v

/-- Any kernel satisfying `IsLipschitzSmoothingKernel Ker K_sup L_Ker` has `0 < K_sup`. -/
theorem IsLipschitzSmoothingKernel.sup_pos {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : 0 < K_sup := by
  by_contra hle; push Not at hle
  have hzero : Ker = 0 := funext fun u ↦ le_antisymm ((hKer.le_sup u).trans hle) (hKer.nonneg u)
  have hint : ∫ u, Ker u = 0 := by rw [hzero]; simp
  linarith [hKer.integral_eq_one]

/-- On `Fin d → ℝ` with `[NeZero d]`, `IsLipschitzSmoothingKernel Ker K_sup L_Ker` implies
`0 < L_Ker`. -/
theorem IsLipschitzSmoothingKernel.lip_pos {d : ℕ} [NeZero d] {Ker : (Fin d → ℝ) → ℝ}
    {K_sup L_Ker : ℝ} (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : 0 < L_Ker := by
  by_contra hle; push Not at hle; let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hKer_eq : Ker = fun _ ↦ Ker 0 := funext fun u ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    (hKer.abs_sub_le u 0).trans (mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _))
  rcases eq_or_lt_of_le (hKer.nonneg 0) with hc0 | hc_pos
  · have hint : ∫ u, Ker u = 0 := by rw [hKer_eq, ← hc0]; simp
    linarith [hKer.integral_eq_one]
  · have : Nontrivial (Fin d → ℝ) := ⟨0, Function.update 0 i₀ 1,
      fun h ↦ zero_ne_one ((congrFun h i₀).trans (Function.update_self i₀ 1 0))⟩
    have huniv : (volume : Measure (Fin d → ℝ)) Set.univ = ⊤ :=
      MeasureTheory.measure_univ_of_isAddLeftInvariant volume
    have hint_const := hKer.integrable; rw [hKer_eq, integrable_const_iff] at hint_const
    exact hint_const.elim hc_pos.ne' fun hlt ↦ hlt.measure_univ_lt_top.ne huniv

/-- Continuity of any kernel satisfying `IsLipschitzSmoothingKernel`. -/
theorem IsLipschitzSmoothingKernel.continuous {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : Continuous Ker := by
  refine (LipschitzWith.of_dist_le_mul (K := (max 0 L_Ker).toNNReal) fun u v ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (le_max_left 0 L_Ker), Real.dist_eq, dist_eq_norm]
  exact (hKer.abs_sub_le u v).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 L_Ker) (norm_nonneg _))

/-- Borel measurability of any kernel satisfying `IsLipschitzSmoothingKernel`. -/
theorem IsLipschitzSmoothingKernel.measurable {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker) : Measurable Ker :=
  hKer.continuous.measurable

/-- Multivariate tent (triangular) product kernel
`tentProdKernel d u = ∏ i : Fin d, max 0 (1 - |u i|)` on `Fin d → ℝ`. -/
def tentProdKernel (d : ℕ) (u : Fin d → ℝ) : ℝ := ∏ i : Fin d, max (0 : ℝ) (1 - |u i|)

/-- Definitional equality for `Papers.«arxiv-2610.15974».tentProdKernel`. -/
lemma tentProdKernel_def (d : ℕ) :
    tentProdKernel d = fun u : Fin d → ℝ ↦ ∏ i : Fin d, max (0 : ℝ) (1 - |u i|) := rfl

@[simp, grind =]
lemma tentProdKernel_apply (d : ℕ) (u : Fin d → ℝ) :
    tentProdKernel d u = ∏ i : Fin d, max (0 : ℝ) (1 - |u i|) := rfl

/-- `tentProdKernel d` vanishes outside the unit $\ell^\infty$ closed ball `{u | ‖u‖ ≤ 1}`. -/
theorem tentProdKernel_eq_zero_of_one_lt_norm {d : ℕ} {u : Fin d → ℝ} (hu : 1 < ‖u‖) :
    tentProdKernel d u = 0 := by
  have hnot : ¬ ∀ i : Fin d, ‖u i‖ ≤ 1 :=
    fun hall ↦ hu.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hall)
  push Not at hnot; obtain ⟨i, hi⟩ := hnot; rw [Real.norm_eq_abs] at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left (by linarith))

private lemma abs_prod_sub_prod_le {n : ℕ} (a b : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    |∏ i, a i - ∏ i, b i| ≤ ∑ i, |a i - b i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    set PA : ℝ := ∏ i : Fin n, a i.succ; set PB : ℝ := ∏ i : Fin n, b i.succ
    have hPA1 : |PA| ≤ 1 :=
      (abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ ha0 i.succ)).trans_le
        (Finset.prod_le_one₀ (fun i _ ↦ ha0 i.succ) fun i _ ↦ ha1 i.succ)
    have hb0_abs : |b 0| ≤ 1 := (abs_of_nonneg (hb0 0)).trans_le (hb1 0)
    have hsplit : a 0 * PA - b 0 * PB = (a 0 - b 0) * PA + b 0 * (PA - PB) := by ring
    calc
      |a 0 * PA - b 0 * PB|
        ≤ |a 0 - b 0| * |PA| + |b 0| * |PA - PB| := by
          rw [← abs_mul, ← abs_mul]; exact hsplit ▸ abs_add_le _ _
      _ ≤ |a 0 - b 0| * 1 + 1 * ∑ i : Fin n, |a i.succ - b i.succ| :=
          add_le_add (mul_le_mul_of_nonneg_left hPA1 (abs_nonneg _))
            (mul_le_mul hb0_abs (ih _ _ (fun i ↦ ha0 i.succ) (fun i ↦ ha1 i.succ)
              (fun i ↦ hb0 i.succ) (fun i ↦ hb1 i.succ)) (abs_nonneg _) zero_le_one)
      _ = |a 0 - b 0| + ∑ i : Fin n, |a i.succ - b i.succ| := by ring

private lemma integrable_and_integral_tent_1d :
    Integrable (fun t : ℝ ↦ max (0 : ℝ) (1 - |t|)) volume ∧
      ∫ t : ℝ, max (0 : ℝ) (1 - |t|) = 1 := by
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - |t|)
  have heq : (fun t : ℝ ↦ max (0 : ℝ) (1 - |t|)) = g := funext fun t ↦ by
    dsimp only [g]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; exact max_eq_right (by linarith [abs_le.mpr ht])
    · rw [Set.indicator_of_notMem ht]
      exact max_eq_left (by linarith [not_le.mp (fun h ↦ ht (abs_le.mp h))])
  rw [heq]
  have hcont : Continuous (fun t : ℝ ↦ 1 - |t|) := continuous_const.sub continuous_abs
  refine ⟨hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := -1) (b := 0) (c := 1) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : ∫ t in (-1 : ℝ)..0, (1 - |t|) = ∫ t in (-1 : ℝ)..0, (1 + t ^ 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht; rw [abs_of_nonpos ht.2]; ring
  have hright : ∫ t in (0 : ℝ)..1, (1 - |t|) = ∫ t in (0 : ℝ)..1, (1 - t ^ 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1]; ring
  rw [hleft, hright,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 1).intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 1).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_pow, integral_pow]
  norm_num

/-- Concrete non-degenerate instantiation: `tentProdKernel d` satisfies
`IsLipschitzSmoothingKernel (tentProdKernel d) 1 d` on `Fin d → ℝ`. -/
theorem isLipschitzSmoothingKernel_tentProdKernel (d : ℕ) :
    IsLipschitzSmoothingKernel (tentProdKernel d) 1 (d : ℝ) := by
  obtain ⟨hint1, hval1⟩ := integrable_and_integral_tent_1d
  have h0 : ∀ t : ℝ, 0 ≤ max (0 : ℝ) (1 - |t|) := fun _ ↦ le_max_left 0 _
  have h1 : ∀ t : ℝ, max (0 : ℝ) (1 - |t|) ≤ 1 :=
    fun t ↦ max_le zero_le_one (sub_le_self 1 (abs_nonneg t))
  refine ⟨fun u ↦ Finset.prod_nonneg fun i _ ↦ h0 (u i), ?_, ?_,
    fun u ↦ Finset.prod_le_one₀ (fun i _ ↦ h0 (u i)) fun i _ ↦ h1 (u i), fun u v ↦ ?_⟩
  · rw [tentProdKernel_def, volume_pi]
    exact Integrable.fintype_prod (ι := Fin d) (f := fun _ t ↦ max (0 : ℝ) (1 - |t|))
      (μ := fun _ ↦ (volume : Measure ℝ)) fun _ ↦ hint1
  · simp_rw [tentProdKernel_apply]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin d)
      (fun t : ℝ ↦ max (0 : ℝ) (1 - |t|)), hval1, one_pow]
  · rw [tentProdKernel_apply, tentProdKernel_apply]
    refine (abs_prod_sub_prod_le _ _ (fun i ↦ h0 (u i)) (fun i ↦ h1 (u i))
      (fun i ↦ h0 (v i)) (fun i ↦ h1 (v i))).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ ‖u - v‖) fun i _ ↦ ?_).trans_eq (by simp)
    have hm : |max (0 : ℝ) (1 - |u i|) - max (0 : ℝ) (1 - |v i|)| ≤
        |(1 - |u i|) - (1 - |v i|)| := by
      simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (1 - |u i|) (1 - |v i|) 0
    have htri : |(1 - |u i|) - (1 - |v i|)| ≤ |u i - v i| := by
      rw [show (1 - |u i|) - (1 - |v i|) = |v i| - |u i| by ring, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub (u i) (v i)
    exact (hm.trans htri).trans
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - v) i)

/-- Bandwidth-rescaled multivariate kernel `rescaledKernel Ker h u = (h ^ d)⁻¹ * Ker (h⁻¹ • u)`
on `Fin d → ℝ`. -/
noncomputable def rescaledKernel {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (h : ℝ) (u : Fin d → ℝ) : ℝ :=
  (h ^ d)⁻¹ * Ker (h⁻¹ • u)
/-- Definitional equality for `Papers.«arxiv-2610.15974».rescaledKernel`. -/
lemma rescaledKernel_def {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (h : ℝ) :
    rescaledKernel Ker h = fun u : Fin d → ℝ ↦ (h ^ d)⁻¹ * Ker (h⁻¹ • u) := rfl
@[simp, grind =]
lemma rescaledKernel_apply {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (h : ℝ) (u : Fin d → ℝ) :
    rescaledKernel Ker h u = (h ^ d)⁻¹ * Ker (h⁻¹ • u) := rfl

/-- Nonnegativity of `rescaledKernel Ker h` when `Ker ≥ 0` and `0 ≤ h`. -/
theorem rescaledKernel_nonneg {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} (hKer : ∀ u, 0 ≤ Ker u)
    {h : ℝ} (hh : 0 ≤ h) (u : Fin d → ℝ) : 0 ≤ rescaledKernel Ker h u :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hh d)) (hKer _)
/-- Supremum bound `rescaledKernel Ker h u ≤ (h ^ d)⁻¹ * K_sup` for `Ker ≤ K_sup` and `0 ≤ h`. -/
theorem rescaledKernel_le {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup : ℝ}
    (hKer : ∀ u, Ker u ≤ K_sup) {h : ℝ} (hh : 0 ≤ h) (u : Fin d → ℝ) :
    rescaledKernel Ker h u ≤ (h ^ d)⁻¹ * K_sup :=
  mul_le_mul_of_nonneg_left (hKer _) (inv_nonneg.mpr (pow_nonneg hh d))
/-- Borel measurability of `rescaledKernel Ker h` for measurable `Ker`. -/
theorem measurable_rescaledKernel {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker) (h : ℝ) :
    Measurable (rescaledKernel Ker h) :=
  measurable_const.mul (hKer.comp (measurable_const_smul h⁻¹))

/-- Pointwise $\ell^\infty$-Lipschitz bound for `rescaledKernel Ker h` when `0 < h`:
`|rescaledKernel Ker h u - rescaledKernel Ker h v| ≤ (L_Ker / h ^ (d + 1)) * ‖u - v‖`. -/
theorem abs_rescaledKernel_sub_le {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {L_Ker h : ℝ}
    (hlip : ∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖) (hh : 0 < h) (u v : Fin d → ℝ) :
    |rescaledKernel Ker h u - rescaledKernel Ker h v| ≤ (L_Ker / h ^ (d + 1)) * ‖u - v‖ := by
  rw [rescaledKernel_apply, rescaledKernel_apply, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hh d))]
  refine (mul_le_mul_of_nonneg_left (hlip _ _) (by positivity)).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), pow_succ]
  field_simp [hh.ne']

/-- Affine Lebesgue change of variables for `rescaledKernel` on `Fin d → ℝ`: for `0 < h`,
`∫ y, rescaledKernel Ker h (x - y) * g y = ∫ u, Ker u * g (x - h • u)`. -/
theorem integral_rescaledKernel_sub_mul {d : ℕ} (Ker g : (Fin d → ℝ) → ℝ)
    {h : ℝ} (hh : 0 < h) (x : Fin d → ℝ) :
    ∫ y, rescaledKernel Ker h (x - y) * g y = ∫ u, Ker u * g (x - h • u) := by
  have hneg : ∀ φ : (Fin d → ℝ) → ℝ, ∫ y, φ (-y) = ∫ y, φ y := fun φ ↦ by
    have hsmul := Measure.integral_comp_smul (volume : Measure (Fin d → ℝ)) φ (-1 : ℝ)
    simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow,
      inv_one, one_smul] at hsmul
    exact hsmul
  have h1 : ∫ y, rescaledKernel Ker h (x - y) * g y = ∫ v, rescaledKernel Ker h v * g (x - v) := by
    let ψ : (Fin d → ℝ) → ℝ := fun v ↦ rescaledKernel Ker h v * g (x - v)
    have htr := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun z : Fin d → ℝ ↦ ψ (-z)) (-x)
    have heq1 : (fun y : Fin d → ℝ ↦ rescaledKernel Ker h (x - y) * g y) =
        fun y ↦ ψ (-(y + -x)) := funext fun y ↦ by
      dsimp [ψ]
      rw [show -(y + -x) = x - y by ext i; simp; ring, sub_sub_cancel]
    rw [heq1, htr, hneg ψ]
  have h2 : (fun v : Fin d → ℝ ↦ rescaledKernel Ker h v * g (x - v)) =
      fun v ↦ (h ^ d)⁻¹ * (fun u ↦ Ker u * g (x - h • u)) (h⁻¹ • v) := by
    ext v; dsimp only; rw [rescaledKernel_apply, smul_inv_smul₀ hh.ne']; ring
  rw [h1, h2, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin d → ℝ))
      (fun u ↦ Ker u * g (x - h • u)) hh.le,
    Module.finrank_fin_fun, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero d hh.ne')]

/-- Integrability of `rescaledKernel Ker h` on `Fin d → ℝ` when `Integrable Ker volume` and
`0 < h`, together with preservation of the integral `∫ rescaledKernel Ker h = ∫ Ker`. -/
theorem integrable_and_integral_rescaledKernel {d : ℕ} {Ker : (Fin d → ℝ) → ℝ}
    (hKer : Integrable Ker volume) {h : ℝ} (hh : 0 < h) :
    Integrable (rescaledKernel Ker h) volume ∧ ∫ u, rescaledKernel Ker h u = ∫ u, Ker u := by
  refine ⟨(hKer.comp_smul (inv_ne_zero hh.ne')).const_mul (h ^ d)⁻¹, ?_⟩
  have hneg := Measure.integral_comp_smul (volume : Measure (Fin d → ℝ))
    (rescaledKernel Ker h) (-1 : ℝ)
  simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow,
    inv_one, one_smul] at hneg
  simpa only [zero_sub, mul_one, hneg] using
    integral_rescaledKernel_sub_mul Ker (fun _ ↦ (1 : ℝ)) hh 0

end SmoothingKernels

/-! ### 2. MoM Nadaraya–Watson Estimator, Smoothed Targets, and Regression Versions -/

section EstimatorsAndTargets

/-- Numerator block statistic
`ĝ_l(x)(ω) = B⁻¹ ∑_{j=1}^B ψ(Y_{lB+j}(ω)) Ker_h(x - X_{lB+j}(ω))` for block `l` of size `B`. -/
noncomputable def nwBlockNum {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (l : ℕ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B,
    ψ (Z (l * B + j) ω).2 * rescaledKernel Ker h (x - (Z (l * B + j) ω).1)
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwBlockNum`. -/
lemma nwBlockNum_def {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) :
    nwBlockNum B h Ker ψ Z = fun l x ω ↦ (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B,
      ψ (Z (l * B + j) ω).2 * rescaledKernel Ker h (x - (Z (l * B + j) ω).1) := rfl
@[simp, grind =]
lemma nwBlockNum_apply {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (l : ℕ) (x : Fin d → ℝ) (ω : Ω) :
    nwBlockNum B h Ker ψ Z l x ω = (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B,
      ψ (Z (l * B + j) ω).2 * rescaledKernel Ker h (x - (Z (l * B + j) ω).1) := rfl

/-- Denominator block statistic `f̂_l(x)(ω) = B⁻¹ ∑_{j=1}^B Ker_h(x - X_{lB+j}(ω))`. -/
noncomputable def nwBlockDenom {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (l : ℕ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, rescaledKernel Ker h (x - (Z (l * B + j) ω).1)
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwBlockDenom`. -/
lemma nwBlockDenom_def {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) :
    nwBlockDenom B h Ker Z = fun l x ω ↦
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, rescaledKernel Ker h (x - (Z (l * B + j) ω).1) := rfl
@[simp, grind =]
lemma nwBlockDenom_apply {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (l : ℕ) (x : Fin d → ℝ) (ω : Ω) :
    nwBlockDenom B h Ker Z l x ω =
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, rescaledKernel Ker h (x - (Z (l * B + j) ω).1) := rfl

/-- Median-of-Means numerator `ĝ(x)(ω) = lowerSampleMedian (ĝ_0(x)(ω), ..., ĝ_{K-1}(x)(ω))`. -/
noncomputable def momNWNum {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  lowerSampleMedian (fun l : Fin K ↦ nwBlockNum B h Ker ψ Z l.1 x ω)
/-- Definitional equality for `Papers.«arxiv-2610.15974».momNWNum`. -/
lemma momNWNum_def {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) :
    momNWNum K B h Ker ψ Z = fun x ω ↦
      lowerSampleMedian (fun l : Fin K ↦ nwBlockNum B h Ker ψ Z l.1 x ω) := rfl
@[simp, grind =]
lemma momNWNum_apply {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) :
    momNWNum K B h Ker ψ Z x ω =
      lowerSampleMedian (fun l : Fin K ↦ nwBlockNum B h Ker ψ Z l.1 x ω) := rfl

/-- Median-of-Means denominator `f̂(x)(ω) = lowerSampleMedian (f̂_0(x)(ω), ..., f̂_{K-1}(x)(ω))`. -/
noncomputable def momNWDenom {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  lowerSampleMedian (fun l : Fin K ↦ nwBlockDenom B h Ker Z l.1 x ω)
/-- Definitional equality for `Papers.«arxiv-2610.15974».momNWDenom`. -/
lemma momNWDenom_def {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) :
    momNWDenom K B h Ker Z = fun x ω ↦
      lowerSampleMedian (fun l : Fin K ↦ nwBlockDenom B h Ker Z l.1 x ω) := rfl
@[simp, grind =]
lemma momNWDenom_apply {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) :
    momNWDenom K B h Ker Z x ω =
      lowerSampleMedian (fun l : Fin K ↦ nwBlockDenom B h Ker Z l.1 x ω) := rfl

/-- The Median-of-Means Nadaraya–Watson regression estimator
`m̂(x)(ω) = momNWNum K B h Ker ψ Z x ω / momNWDenom K B h Ker Z x ω`, which evaluates to `0`
whenever `momNWDenom K B h Ker Z x ω = 0`. -/
noncomputable def momNadarayaWatson {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  momNWNum K B h Ker ψ Z x ω / momNWDenom K B h Ker Z x ω
/-- Definitional equality for `Papers.«arxiv-2610.15974».momNadarayaWatson`. -/
lemma momNadarayaWatson_def {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) :
    momNadarayaWatson K B h Ker ψ Z = fun x ω ↦
      momNWNum K B h Ker ψ Z x ω / momNWDenom K B h Ker Z x ω := rfl
@[simp, grind =]
lemma momNadarayaWatson_apply {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (ω : Ω) :
    momNadarayaWatson K B h Ker ψ Z x ω =
      momNWNum K B h Ker ψ Z x ω / momNWDenom K B h Ker Z x ω := rfl

/-- When `momNWDenom K B h Ker Z x ω = 0`, `momNadarayaWatson K B h Ker ψ Z x ω = 0`. -/
theorem momNadarayaWatson_of_denom_eq_zero {Ω : Type*} {d : ℕ} {K : ℕ} [NeZero K]
    {B : ℕ} {h : ℝ} {Ker : (Fin d → ℝ) → ℝ} {ψ : ℝ → ℝ} {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    {x : Fin d → ℝ} {ω : Ω} (h0 : momNWDenom K B h Ker Z x ω = 0) :
    momNadarayaWatson K B h Ker ψ Z x ω = 0 := by rw [momNadarayaWatson_apply, h0, div_zero]

/-- Smoothed numerator target `g_h(x) = ∫ ψ(Y_1(ω)) Ker_h(x - X_1(ω)) dμ(ω)`. -/
noncomputable def nwTargetNum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (μ : Measure Ω) (x : Fin d → ℝ) : ℝ :=
  ∫ ω, ψ (Z 1 ω).2 * rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwTargetNum`. -/
lemma nwTargetNum_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) :
    nwTargetNum h Ker ψ Z μ = fun x ↦
      ∫ ω, ψ (Z 1 ω).2 * rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ := rfl
@[simp, grind =]
lemma nwTargetNum_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (μ : Measure Ω) (x : Fin d → ℝ) :
    nwTargetNum h Ker ψ Z μ x = ∫ ω, ψ (Z 1 ω).2 * rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ := rfl

/-- Smoothed denominator target `f_h(x) = ∫ Ker_h(x - X_1(ω)) dμ(ω)`. -/
noncomputable def nwTargetDenom {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (x : Fin d → ℝ) : ℝ :=
  ∫ ω, rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwTargetDenom`. -/
lemma nwTargetDenom_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) :
    nwTargetDenom h Ker Z μ = fun x ↦ ∫ ω, rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ := rfl
@[simp, grind =]
lemma nwTargetDenom_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (x : Fin d → ℝ) :
    nwTargetDenom h Ker Z μ x = ∫ ω, rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ := rfl

/-- Smoothed regression target `m_h(x) = g_h(x) / f_h(x)`. -/
noncomputable def nwSmoothedTarget {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (μ : Measure Ω) (x : Fin d → ℝ) : ℝ :=
  nwTargetNum h Ker ψ Z μ x / nwTargetDenom h Ker Z μ x
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwSmoothedTarget`. -/
lemma nwSmoothedTarget_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) :
    nwSmoothedTarget h Ker ψ Z μ = fun x ↦
      nwTargetNum h Ker ψ Z μ x / nwTargetDenom h Ker Z μ x := rfl
@[simp, grind =]
lemma nwSmoothedTarget_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (ψ : ℝ → ℝ) (Z : ℕ → Ω → (Fin d → ℝ) × ℝ)
    (μ : Measure Ω) (x : Fin d → ℝ) :
    nwSmoothedTarget h Ker ψ Z μ x = nwTargetNum h Ker ψ Z μ x / nwTargetDenom h Ker Z μ x := rfl

/-- Under `IdentDistrib (Z 1) (Z 0) μ μ`, `nwTargetNum` coincides with the expectation at index
`0`. -/
theorem nwTargetNum_eq_index_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} {μ : Measure Ω}
    (hZ : IdentDistrib (Z 1) (Z 0) μ μ) (x : Fin d → ℝ) :
    nwTargetNum h Ker ψ Z μ x =
      ∫ ω, ψ (Z 0 ω).2 * rescaledKernel Ker h (x - (Z 0 ω).1) ∂μ :=
  (hZ.comp ((hψ.comp measurable_snd).mul
    ((measurable_rescaledKernel hKer h).comp (measurable_const.sub measurable_fst)))).integral_eq

/-- Under `IdentDistrib (Z 1) (Z 0) μ μ`, `nwTargetDenom` coincides with the expectation at index
`0`. -/
theorem nwTargetDenom_eq_index_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} {μ : Measure Ω}
    (hZ : IdentDistrib (Z 1) (Z 0) μ μ) (x : Fin d → ℝ) :
    nwTargetDenom h Ker Z μ x = ∫ ω, rescaledKernel Ker h (x - (Z 0 ω).1) ∂μ :=
  (hZ.comp ((measurable_rescaledKernel hKer h).comp
    (measurable_const.sub measurable_fst))).integral_eq

/-- Under `IdentDistrib (Z 1) (Z 0) μ μ`, `nwSmoothedTarget` coincides with the ratio of index-`0`
expectations. -/
theorem nwSmoothedTarget_eq_index_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} {μ : Measure Ω}
    (hZ : IdentDistrib (Z 1) (Z 0) μ μ) (x : Fin d → ℝ) :
    nwSmoothedTarget h Ker ψ Z μ x =
      (∫ ω, ψ (Z 0 ω).2 * rescaledKernel Ker h (x - (Z 0 ω).1) ∂μ) /
        (∫ ω, rescaledKernel Ker h (x - (Z 0 ω).1) ∂μ) := by
  rw [nwSmoothedTarget_apply, nwTargetNum_eq_index_zero hKer hψ hZ,
    nwTargetDenom_eq_index_zero hKer hZ]

/-- A Borel-measurable function `m : E → ℝ` is a conditional-expectation regression version of a
real-valued response `W : Ω → ℝ` given covariate `X₁ : Ω → E` under `μ` if `m ∘ X₁` agrees `μ`-a.e.
with the conditional expectation `μ[W | MeasurableSpace.comap X₁ inferInstance]`. -/
def IsRegressionVersion {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X₁ : Ω → E) (W : Ω → ℝ) (μ : Measure Ω) (m : E → ℝ) : Prop :=
  Measurable m ∧ (fun ω ↦ m (X₁ ω)) =ᵐ[μ] μ[W | MeasurableSpace.comap X₁ inferInstance]

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsRegressionVersion`. -/
lemma isRegressionVersion_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X₁ : Ω → E) (W : Ω → ℝ) (μ : Measure Ω) (m : E → ℝ) :
    IsRegressionVersion X₁ W μ m =
      (Measurable m ∧ (fun ω ↦ m (X₁ ω)) =ᵐ[μ] μ[W | MeasurableSpace.comap X₁ inferInstance]) :=
  rfl

@[simp, grind =]
lemma isRegressionVersion_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X₁ : Ω → E} {W : Ω → ℝ} {μ : Measure Ω} {m : E → ℝ} :
    IsRegressionVersion X₁ W μ m ↔
      Measurable m ∧ (fun ω ↦ m (X₁ ω)) =ᵐ[μ] μ[W | MeasurableSpace.comap X₁ inferInstance] :=
  Iff.rfl

/-- Unconditional existence of a Borel-measurable conditional-expectation regression version
`m : E → ℝ` via the Doob–Dynkin factorization theorem. -/
theorem exists_isRegressionVersion {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X₁ : Ω → E) (W : Ω → ℝ) (μ : Measure Ω) : ∃ m : E → ℝ, IsRegressionVersion X₁ W μ m := by
  obtain ⟨m, hm_sm, heq⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[MeasurableSpace.comap X₁ inferInstance]
      (μ[W | MeasurableSpace.comap X₁ inferInstance])).exists_eq_measurable_comp
  exact ⟨m, hm_sm.measurable, Filter.EventuallyEq.of_eq heq.symm⟩

/-- Integrability of `ω ↦ ψ (Z₁ ω).2 * rescaledKernel Ker h (x - (Z₁ ω).1)` under `μ`. -/
lemma integrable_psi_mul_rescaledKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {h K_sup : ℝ} (hh : 0 ≤ h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_meas : Measurable Ker)
    (hKer_sup : ∀ u, Ker u ≤ K_sup) {ψ : ℝ → ℝ}
    {Z₁ : Ω → (Fin d → ℝ) × ℝ} (hZ₁ : Measurable Z₁)
    (hψ_int : Integrable (fun ω ↦ ψ (Z₁ ω).2) μ) (x : Fin d → ℝ) :
    Integrable (fun ω ↦ ψ (Z₁ ω).2 * rescaledKernel Ker h (x - (Z₁ ω).1)) μ := by
  have hmeas : Measurable (fun ω ↦ rescaledKernel Ker h (x - (Z₁ ω).1)) :=
    (measurable_rescaledKernel hKer_meas h).comp (measurable_const.sub (measurable_fst.comp hZ₁))
  refine (hψ_int.norm.const_mul ((h ^ d)⁻¹ * max 0 K_sup)).mono'
    (hψ_int.1.mul hmeas.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (rescaledKernel_nonneg hKer_nn hh (x - (Z₁ ω).1)), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (rescaledKernel_le (fun u ↦ (hKer_sup u).trans (le_max_right 0 K_sup)) hh _) (abs_nonneg _)

/-- Tower-projection identity for the smoothed regression numerator: if `m` is a conditional-
expectation regression version of `ψ(Y_1)` given `X_1` on a finite measure space, `Ker` is bounded
and nonnegative, and `ψ(Y_1)` is `μ`-integrable, then
`nwTargetNum h Ker ψ Z μ x = ∫ ω, m ((Z 1 ω).1) * rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ`. -/
theorem nwTargetNum_eq_integral_regression {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {h K_sup : ℝ} (hh : 0 ≤ h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_meas : Measurable Ker) (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {ψ : ℝ → ℝ} {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} (hZ1 : Measurable (Z 1))
    (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    {m : (Fin d → ℝ) → ℝ}
    (hm : IsRegressionVersion (fun ω ↦ (Z 1 ω).1) (fun ω ↦ ψ (Z 1 ω).2) μ m) (x : Fin d → ℝ) :
    Integrable (fun ω ↦ m ((Z 1 ω).1) * rescaledKernel Ker h (x - (Z 1 ω).1)) μ ∧
      nwTargetNum h Ker ψ Z μ x =
        ∫ ω, m ((Z 1 ω).1) * rescaledKernel Ker h (x - (Z 1 ω).1) ∂μ := by
  let X₁ : Ω → Fin d → ℝ := fun ω ↦ (Z 1 ω).1
  let W : Ω → ℝ := fun ω ↦ ψ (Z 1 ω).2
  let mX : MeasurableSpace Ω := MeasurableSpace.comap X₁ inferInstance
  let w : Ω → ℝ := fun ω ↦ rescaledKernel Ker h (x - X₁ ω)
  have hw_mX : Measurable[mX] w := by
    change Measurable[mX] ((fun u ↦ rescaledKernel Ker h (x - u)) ∘ X₁)
    exact ((measurable_rescaledKernel hKer_meas h).comp
      (measurable_const.sub measurable_id)).comp (Measurable.of_comap_le le_rfl)
  have hWw_int : @Integrable ℝ _ _ Ω mΩ (W * w) μ :=
    @integrable_psi_mul_rescaledKernel Ω mΩ d μ h K_sup hh Ker hKer_nn hKer_meas hKer_sup
      ψ (Z 1) hZ1 hψ_int x
  have hpull : μ[W * w | mX] =ᵐ[μ] μ[W | mX] * w :=
    @condExp_mul_of_stronglyMeasurable_right Ω mX mΩ μ W w hw_mX.stronglyMeasurable hWw_int hψ_int
  have hae_eq : (fun ω ↦ m (X₁ ω) * w ω) =ᵐ[μ] μ[W * w | mX] :=
    (Filter.EventuallyEq.mul hm.2 (Filter.EventuallyEq.refl _ _)).trans hpull.symm
  have hm_int : @Integrable ℝ _ _ Ω mΩ (fun ω ↦ m (X₁ ω) * w ω) μ :=
    (@integrable_condExp Ω ℝ mX mΩ μ (W * w) _ _ _).congr hae_eq.symm
  refine ⟨hm_int, ?_⟩
  rw [@nwTargetNum_apply Ω mΩ]
  have hmX_le : mX ≤ mΩ := (measurable_fst.comp hZ1).comap_le
  have htrim_sf : SigmaFinite (μ.trim hmX_le) := (isFiniteMeasure_trim hmX_le).toSigmaFinite
  exact (@integral_condExp Ω ℝ mX mΩ μ (W * w) _ _ _ hmX_le htrim_sf).symm.trans
    (integral_congr_ae hae_eq.symm)

end EstimatorsAndTargets

end Papers.arxiv_2610_15974
