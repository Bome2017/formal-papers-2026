module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_02115.CosineIntegrals
public import Papers.arxiv_2604_02115.Preliminaries
public import Papers.arxiv_2604_02115.Transfer

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Explicit Negative Second-Variation Direction

This module formalizes Section 4 of Gang Yang and Yaping Mao,
*Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic Constellations*
(`arXiv:2604.02115`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02115.quadFormT2_fourierModeU_eq_zero`: the `D`-frequency mode
  `u(x) = cos(2πDx)` is a zero direction for `T_2`.
* `Papers.arxiv_2604_02115.mixedSumLambda`, `Papers.arxiv_2604_02115.mixedSumLambda_def`,
  `Papers.arxiv_2604_02115.mixedSumLambda_eq_sum_corrU_corrV`,
  `Papers.arxiv_2604_02115.mixedSumLambda_pos`: the mixed correlation sum `Λ_Q` between `u`
  and `v(x) = cos(2π(D + 1)x)` and its positivity for `2 ≤ k`.
* `Papers.arxiv_2604_02115.bilinearB2`, `Papers.arxiv_2604_02115.bilinearB2_def`,
  `Papers.arxiv_2604_02115.bilinearB2_self`,
  `Papers.arxiv_2604_02115.two_mul_bilinearB2_fourierModeU_fourierModeV`,
  `Papers.arxiv_2604_02115.quadFormT2_sub_smul`: the symmetric bilinear form `B_2` associated
  with `T_2` and its polarization expansion.
* `Papers.arxiv_2604_02115.exists_smooth_lipschitz_neg_quadFormT2`,
  `Papers.arxiv_2604_02115.exists_smooth_neg_quadFormT2`: construction of a smooth,
  globally Lipschitz direction `g : ℝ → [-1, 1]` with `T_2(g) < 0`.

## Source correspondence

* `Ramsey_Minimal_Graphs.tex` (`arXiv:2604.02115`, Section 4):
  * `\label{lem:T2u-zero}` — `quadFormT2_fourierModeU_eq_zero`.
  * `\label{eq:Lambda}` — `mixedSumLambda`, `mixedSumLambda_eq_sum_corrU_corrV`.
  * `\label{cor:Lambda-positive}` — `mixedSumLambda_pos`.
  * `B_2` — `bilinearB2`, `bilinearB2_self`, `two_mul_bilinearB2_fourierModeU_fourierModeV`,
    `quadFormT2_sub_smul`.
  * `\label{prop:negative-direction}` — `exists_smooth_neg_quadFormT2`,
    `exists_smooth_lipschitz_neg_quadFormT2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

open MeasureTheory

/-! ### Integration and Lipschitz Helpers -/

private lemma intervalIntegrable_double_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∀ x : ℝ, IntervalIntegrable (fun y ↦ F (x, y)) volume 0 1) ∧
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) volume 0 1 := by
  refine ⟨fun x ↦ (hF.comp (Continuous.prodMk_right x)).intervalIntegrable 0 1, ?_⟩
  have hne : ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨(0, 0), ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨p₀, _, hp₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hF.abs.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have houter_eq : (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) =
      fun x ↦ ∫ y, F (x, y) ∂(volume.restrict (Set.Ioc 0 1)) :=
    funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hsm : StronglyMeasurable (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) := by
    rw [houter_eq]
    exact hF.stronglyMeasurable.integral_prod_right'
  have hconst : IntegrableOn (fun _ : ℝ ↦ |F p₀|) (Set.Icc 0 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hi : IntervalIntegrable (fun y ↦ F (x, y)) volume 0 1 :=
    (hF.comp (Continuous.prodMk_right x)).intervalIntegrable 0 1
  have hbd : |∫ y in (0 : ℝ)..1, F (x, y)| ≤ |F p₀| := by
    calc
      |∫ y in (0 : ℝ)..1, F (x, y)| ≤ ∫ y in (0 : ℝ)..1, |F (x, y)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _y in (0 : ℝ)..1, |F p₀| :=
        intervalIntegral.integral_mono_on zero_le_one hi.abs intervalIntegrable_const
          fun y hy ↦ hp₀ (Set.mk_mem_prod hx hy)
      _ = |F p₀| := by simp
  simpa only [Real.norm_eq_abs] using hbd

private lemma intervalIntegral_add_double {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F (x, y) + G (x, y))) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G (x, y)) := by
  have hFi := intervalIntegrable_double_of_continuous hF
  have hGi := intervalIntegrable_double_of_continuous hG
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (F (x, y) + G (x, y))) =
        (∫ y in (0 : ℝ)..1, F (x, y)) + (∫ y in (0 : ℝ)..1, G (x, y)) := fun x ↦
    intervalIntegral.integral_add (hFi.1 x) (hGi.1 x)
  simp_rw [hinner]
  exact intervalIntegral.integral_add hFi.2 hGi.2

private lemma intervalIntegral_sub_double {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F (x, y) - G (x, y))) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G (x, y)) := by
  have hFi := intervalIntegrable_double_of_continuous hF
  have hGi := intervalIntegrable_double_of_continuous hG
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (F (x, y) - G (x, y))) =
        (∫ y in (0 : ℝ)..1, F (x, y)) - (∫ y in (0 : ℝ)..1, G (x, y)) := fun x ↦
    intervalIntegral.integral_sub (hFi.1 x) (hGi.1 x)
  simp_rw [hinner]
  exact intervalIntegral.integral_sub hFi.2 hGi.2

private lemma lipschitzWith_fourierModeU (D : ℕ) :
    LipschitzWith ‖2 * Real.pi * (D : ℝ)‖₊ (fourierModeU D) := by
  have hcomp :
      LipschitzWith (1 * ‖2 * Real.pi * (D : ℝ)‖₊)
        (Real.cos ∘ fun x : ℝ ↦ (2 * Real.pi * (D : ℝ)) • x) :=
    Real.lipschitzWith_cos.comp (lipschitzWith_smul (2 * Real.pi * (D : ℝ)))
  simpa only [one_mul, Function.comp_def, smul_eq_mul, ← fourierModeU_def] using hcomp

private lemma lipschitzWith_fourierModeV (D : ℕ) :
    LipschitzWith ‖2 * Real.pi * ((D : ℝ) + 1)‖₊ (fourierModeV D) := by
  have hcomp :
      LipschitzWith (1 * ‖2 * Real.pi * ((D : ℝ) + 1)‖₊)
        (Real.cos ∘ fun x : ℝ ↦ (2 * Real.pi * ((D : ℝ) + 1)) • x) :=
    Real.lipschitzWith_cos.comp (lipschitzWith_smul (2 * Real.pi * ((D : ℝ) + 1)))
  simpa only [one_mul, Function.comp_def, smul_eq_mul, ← fourierModeV_def] using hcomp

/-! ### Vanishing of `T_2(u)` and Positivity of `Λ_Q` -/

/-- The `D`-frequency Fourier mode `u(x) = cos(2πDx)` satisfies `T_2(u) = 0`. -/
theorem quadFormT2_fourierModeU_eq_zero {k : ℕ} (Q : ConstellationPattern k) :
    quadFormT2 Q (fourierModeU Q.lcd) = 0 := by
  rw [quadFormT2_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  simp_rw [affineForm_eq_affineBlend]
  exact integral_fourierModeU_affineBlend_mul_eq_zero Q.lcd_pos
    (Q.coeff_strictMono (Finset.mem_Ioi.mp hj))

/-- The mixed correlation sum `Λ_Q` of `u(x) = cos(2πDx)` and `v(x) = cos(2π(D + 1)x)` over
all ordered coordinate pairs `0 ≤ i < j ≤ k`. -/
@[expose] noncomputable def mixedSumLambda {k : ℕ} (Q : ConstellationPattern k) : ℝ :=
  ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
    ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fourierModeU Q.lcd (affineForm Q i x y) *
          fourierModeV Q.lcd (affineForm Q j x y)) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fourierModeV Q.lcd (affineForm Q i x y) *
          fourierModeU Q.lcd (affineForm Q j x y)))

theorem mixedSumLambda_def {k : ℕ} (Q : ConstellationPattern k) :
    mixedSumLambda Q =
      ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
        ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            fourierModeU Q.lcd (affineForm Q i x y) *
              fourierModeV Q.lcd (affineForm Q j x y)) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            fourierModeV Q.lcd (affineForm Q i x y) *
              fourierModeU Q.lcd (affineForm Q j x y))) := rfl

/-- Rewrites `mixedSumLambda Q` in terms of the mixed correlation integrals `corrU` and
`corrV`. -/
theorem mixedSumLambda_eq_sum_corrU_corrV {k : ℕ} (Q : ConstellationPattern k) :
    mixedSumLambda Q =
      ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
        (corrU Q.lcd (Q.coeff i) (Q.coeff j) + corrV Q.lcd (Q.coeff i) (Q.coeff j)) := by
  rw [mixedSumLambda_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [affineForm_eq_affineBlend, corrU_def, corrV_def]

/-- Strict positivity `0 < Λ_Q` whenever `Q` has length `k + 1` with `2 ≤ k`. -/
theorem mixedSumLambda_pos {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    0 < mixedSumLambda Q := by
  rw [mixedSumLambda_eq_sum_corrU_corrV]
  have hnonneg : ∀ i : Fin (k + 1), ∀ j ∈ Finset.Ioi i,
      0 ≤ corrU Q.lcd (Q.coeff i) (Q.coeff j) + corrV Q.lcd (Q.coeff i) (Q.coeff j) := by
    intro i j hj
    have hij : Q.coeff i < Q.coeff j := Q.coeff_strictMono (Finset.mem_Ioi.mp hj)
    have hjD : Q.coeff j ≤ Q.lcd := Q.coeff_le_lcd j
    exact add_nonneg (corrU_nonneg Q.lcd_pos hij hjD) (corrV_nonneg Q.lcd_pos hij hjD)
  let j₀ : Fin (k + 1) := ⟨1, by omega⟩
  have h0j₀ : (0 : Fin (k + 1)) < j₀ := Fin.lt_def.mpr (by simp [j₀])
  have hj₀_last : j₀ < Fin.last k := Fin.lt_def.mpr (by simp [j₀]; omega)
  have hst : Q.coeff 0 < Q.coeff j₀ := Q.coeff_strictMono h0j₀
  have ht : Q.coeff j₀ < Q.lcd := by
    rw [← Q.coeff_last]
    exact Q.coeff_strictMono hj₀_last
  have hterm_pos :
      0 < corrU Q.lcd (Q.coeff 0) (Q.coeff j₀) + corrV Q.lcd (Q.coeff 0) (Q.coeff j₀) :=
    add_pos_of_pos_of_nonneg (corrU_pos Q.lcd_pos hst ht)
      (corrV_nonneg Q.lcd_pos hst ht.le)
  have hinner_le :
      corrU Q.lcd (Q.coeff 0) (Q.coeff j₀) + corrV Q.lcd (Q.coeff 0) (Q.coeff j₀) ≤
        ∑ j ∈ Finset.Ioi (0 : Fin (k + 1)),
          (corrU Q.lcd (Q.coeff 0) (Q.coeff j) + corrV Q.lcd (Q.coeff 0) (Q.coeff j)) :=
    Finset.single_le_sum (fun j hj ↦ hnonneg 0 j hj) (Finset.mem_Ioi.mpr h0j₀)
  have houter_le :
      (∑ j ∈ Finset.Ioi (0 : Fin (k + 1)),
          (corrU Q.lcd (Q.coeff 0) (Q.coeff j) + corrV Q.lcd (Q.coeff 0) (Q.coeff j))) ≤
        ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          (corrU Q.lcd (Q.coeff i) (Q.coeff j) + corrV Q.lcd (Q.coeff i) (Q.coeff j)) :=
    Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j hj ↦ hnonneg i j hj) (Finset.mem_univ 0)
  exact lt_of_lt_of_le hterm_pos (hinner_le.trans houter_le)

/-! ### Bilinear Form `B_2` and Negative Direction -/

/-- The symmetric bilinear form `B_2(f, h)` associated with the quadratic form `T_2`. -/
@[expose] noncomputable def bilinearB2 {k : ℕ} (Q : ConstellationPattern k)
    (f h : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (f (affineForm Q i x y) * h (affineForm Q j x y) +
        h (affineForm Q i x y) * f (affineForm Q j x y))

theorem bilinearB2_def {k : ℕ} (Q : ConstellationPattern k) (f h : ℝ → ℝ) :
    bilinearB2 Q f h =
      (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (f (affineForm Q i x y) * h (affineForm Q j x y) +
            h (affineForm Q i x y) * f (affineForm Q j x y)) := rfl

/-- Diagonal identity `B_2(f, f) = T_2(f)`. -/
theorem bilinearB2_self {k : ℕ} (Q : ConstellationPattern k) (f : ℝ → ℝ) :
    bilinearB2 Q f f = quadFormT2 Q f := by
  rw [bilinearB2_def, quadFormT2_def]
  have hterm : ∀ i j : Fin (k + 1),
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (f (affineForm Q i x y) * f (affineForm Q j x y) +
            f (affineForm Q i x y) * f (affineForm Q j x y))) =
        2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          f (affineForm Q i x y) * f (affineForm Q j x y) := by
    intro i j
    have h2 : ∀ x y : ℝ,
        f (affineForm Q i x y) * f (affineForm Q j x y) +
            f (affineForm Q i x y) * f (affineForm Q j x y) =
          2 * (f (affineForm Q i x y) * f (affineForm Q j x y)) := fun x y ↦ by ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
  have hsum :
      (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (f (affineForm Q i x y) * f (affineForm Q j x y) +
              f (affineForm Q i x y) * f (affineForm Q j x y))) =
        2 * ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            f (affineForm Q i x y) * f (affineForm Q j x y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum]
  ring

/-- Identity `2 * B_2(u, v) = Λ_Q` relating `bilinearB2` on the Fourier modes `u, v` to
`mixedSumLambda Q`. -/
theorem two_mul_bilinearB2_fourierModeU_fourierModeV {k : ℕ} (Q : ConstellationPattern k) :
    2 * bilinearB2 Q (fourierModeU Q.lcd) (fourierModeV Q.lcd) = mixedSumLambda Q := by
  rw [bilinearB2_def, mixedSumLambda_def]
  have hhalf :
      2 * ((1 / 2 : ℝ) * ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (fourierModeU Q.lcd (affineForm Q i x y) *
                fourierModeV Q.lcd (affineForm Q j x y) +
              fourierModeV Q.lcd (affineForm Q i x y) *
                fourierModeU Q.lcd (affineForm Q j x y))) =
        ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (fourierModeU Q.lcd (affineForm Q i x y) *
                fourierModeV Q.lcd (affineForm Q j x y) +
              fourierModeV Q.lcd (affineForm Q i x y) *
                fourierModeU Q.lcd (affineForm Q j x y)) := by
    ring
  rw [hhalf]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hu : Continuous (fourierModeU Q.lcd) := (contDiff_fourierModeU Q.lcd (n := ⊤)).continuous
  have hv : Continuous (fourierModeV Q.lcd) := (contDiff_fourierModeV Q.lcd (n := ⊤)).continuous
  have hF : Continuous (fun p : ℝ × ℝ ↦
      fourierModeU Q.lcd (affineForm Q i p.1 p.2) *
        fourierModeV Q.lcd (affineForm Q j p.1 p.2)) :=
    (hu.comp (continuous_affineForm Q i)).mul (hv.comp (continuous_affineForm Q j))
  have hG : Continuous (fun p : ℝ × ℝ ↦
      fourierModeV Q.lcd (affineForm Q i p.1 p.2) *
        fourierModeU Q.lcd (affineForm Q j p.1 p.2)) :=
    (hv.comp (continuous_affineForm Q i)).mul (hu.comp (continuous_affineForm Q j))
  exact intervalIntegral_add_double hF hG

/-- Polarization expansion `T_2(f - τ h) = T_2(f) - 2 τ B_2(f, h) + τ^2 T_2(h)` for
continuous functions `f, h : ℝ → ℝ`. -/
theorem quadFormT2_sub_smul {k : ℕ} (Q : ConstellationPattern k) {f h : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) (tau : ℝ) :
    quadFormT2 Q (fun x ↦ f x - tau * h x) =
      quadFormT2 Q f - 2 * tau * bilinearB2 Q f h + tau ^ 2 * quadFormT2 Q h := by
  rw [quadFormT2_def, quadFormT2_def, bilinearB2_def, quadFormT2_def]
  have hterm : ∀ i j : Fin (k + 1),
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (f (affineForm Q i x y) - tau * h (affineForm Q i x y)) *
            (f (affineForm Q j x y) - tau * h (affineForm Q j x y))) =
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            f (affineForm Q i x y) * f (affineForm Q j x y)) -
          tau * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (f (affineForm Q i x y) * h (affineForm Q j x y) +
              h (affineForm Q i x y) * f (affineForm Q j x y))) +
          tau ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            h (affineForm Q i x y) * h (affineForm Q j x y)) := by
    intro i j
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ f (affineForm Q i p.1 p.2) * f (affineForm Q j p.1 p.2)
    let F₂ : ℝ × ℝ → ℝ := fun p ↦
      f (affineForm Q i p.1 p.2) * h (affineForm Q j p.1 p.2) +
        h (affineForm Q i p.1 p.2) * f (affineForm Q j p.1 p.2)
    let F₃ : ℝ × ℝ → ℝ := fun p ↦ h (affineForm Q i p.1 p.2) * h (affineForm Q j p.1 p.2)
    have hF₁ : Continuous F₁ :=
      (hf.comp (continuous_affineForm Q i)).mul (hf.comp (continuous_affineForm Q j))
    have hF₂ : Continuous F₂ :=
      ((hf.comp (continuous_affineForm Q i)).mul (hh.comp (continuous_affineForm Q j))).add
        ((hh.comp (continuous_affineForm Q i)).mul (hf.comp (continuous_affineForm Q j)))
    have hF₃ : Continuous F₃ :=
      (hh.comp (continuous_affineForm Q i)).mul (hh.comp (continuous_affineForm Q j))
    have halg : ∀ x y : ℝ,
        (f (affineForm Q i x y) - tau * h (affineForm Q i x y)) *
            (f (affineForm Q j x y) - tau * h (affineForm Q j x y)) =
          (F₁ (x, y) - tau * F₂ (x, y)) + tau ^ 2 * F₃ (x, y) := fun x y ↦ by
      dsimp [F₁, F₂, F₃]
      ring
    simp_rw [halg]
    rw [intervalIntegral_add_double
        (F := fun p : ℝ × ℝ ↦ F₁ p - tau * F₂ p) (G := fun p : ℝ × ℝ ↦ tau ^ 2 * F₃ p)
        (hF₁.sub (continuous_const.mul hF₂)) (continuous_const.mul hF₃),
      intervalIntegral_sub_double (F := F₁) (G := fun p : ℝ × ℝ ↦ tau * F₂ p)
        hF₁ (continuous_const.mul hF₂)]
    simp_rw [intervalIntegral.integral_const_mul]
    rfl
  have hsum :
      (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (f (affineForm Q i x y) - tau * h (affineForm Q i x y)) *
              (f (affineForm Q j x y) - tau * h (affineForm Q j x y))) =
        (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              f (affineForm Q i x y) * f (affineForm Q j x y)) -
          tau * (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              (f (affineForm Q i x y) * h (affineForm Q j x y) +
                h (affineForm Q i x y) * f (affineForm Q j x y))) +
          tau ^ 2 * (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              h (affineForm Q i x y) * h (affineForm Q j x y)) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- Existence of a smooth, globally Lipschitz direction `g : ℝ → ℝ` satisfying `|g x| ≤ 1` for
all `x : ℝ` and `T_2(g) < 0` when `2 ≤ k`. -/
theorem exists_smooth_lipschitz_neg_quadFormT2 {k : ℕ} (hk : 2 ≤ k)
    (Q : ConstellationPattern k) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ (∃ L : NNReal, LipschitzWith L g) ∧
      (∀ x : ℝ, |g x| ≤ 1) ∧ quadFormT2 Q g < 0 := by
  let u : ℝ → ℝ := fourierModeU Q.lcd
  let v : ℝ → ℝ := fourierModeV Q.lcd
  let C : ℝ := ((k + 1).choose 2 : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k + 1)
  have hLam_pos : 0 < mixedSumLambda Q := mixedSumLambda_pos hk Q
  let tau : ℝ := mixedSumLambda Q / (4 * C)
  have htau_pos : 0 < tau := by
    dsimp [tau]
    positivity
  have h1tau_pos : 0 < 1 + tau := by linarith
  let g : ℝ → ℝ := fun x ↦ (u x - tau * v x) / (1 + tau)
  have hg_smooth : ContDiff ℝ ⊤ g :=
    ((contDiff_fourierModeU Q.lcd).sub
      (contDiff_const.mul (contDiff_fourierModeV Q.lcd))).div_const (1 + tau)
  have hg_lip : ∃ L : NNReal, LipschitzWith L g := by
    have hu_lip := lipschitzWith_fourierModeU Q.lcd
    have hv_lip : LipschitzWith (‖tau‖₊ * ‖2 * Real.pi * ((Q.lcd : ℝ) + 1)‖₊)
        (fun x ↦ tau * v x) := by
      have hcomp := (lipschitzWith_smul tau).comp (lipschitzWith_fourierModeV Q.lcd)
      simpa only [Function.comp_def, smul_eq_mul] using hcomp
    have hsub_lip := hu_lip.sub hv_lip
    have hdiv_lip := (lipschitzWith_smul (1 + tau)⁻¹).comp hsub_lip
    refine ⟨‖(1 + tau)⁻¹‖₊ *
      (‖2 * Real.pi * (Q.lcd : ℝ)‖₊ + ‖tau‖₊ * ‖2 * Real.pi * ((Q.lcd : ℝ) + 1)‖₊), ?_⟩
    simpa only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] using hdiv_lip
  have hg_abs : ∀ x : ℝ, |g x| ≤ 1 := by
    intro x
    have hu_bd : |u x| ≤ 1 := abs_fourierModeU_le_one Q.lcd x
    have hv_bd : |v x| ≤ 1 := abs_fourierModeV_le_one Q.lcd x
    have hnum_bd : |u x - tau * v x| ≤ 1 + tau := by
      calc
        |u x - tau * v x| ≤ |u x| + |tau * v x| := abs_sub _ _
        _ = |u x| + tau * |v x| := by rw [abs_mul, abs_of_pos htau_pos]
        _ ≤ 1 + tau * 1 := add_le_add hu_bd (mul_le_mul_of_nonneg_left hv_bd htau_pos.le)
        _ = 1 + tau := by ring
    dsimp [g]
    rw [abs_div, abs_of_pos h1tau_pos]
    exact (div_le_one h1tau_pos).mpr hnum_bd
  have hT2_neg : quadFormT2 Q g < 0 := by
    have hu_cont : Continuous u := (contDiff_fourierModeU Q.lcd (n := ⊤)).continuous
    have hv_cont : Continuous v := (contDiff_fourierModeV Q.lcd (n := ⊤)).continuous
    have hT2_u : quadFormT2 Q u = 0 := quadFormT2_fourierModeU_eq_zero Q
    have hB2_uv : 2 * bilinearB2 Q u v = mixedSumLambda Q :=
      two_mul_bilinearB2_fourierModeU_fourierModeV Q
    have hT2_v : quadFormT2 Q v ≤ C :=
      (abs_le.mp (abs_quadFormT2_le Q fun x _ ↦ abs_fourierModeV_le_one Q.lcd x)).2
    have hT2_diff : quadFormT2 Q (fun x ↦ u x - tau * v x) < 0 := by
      rw [quadFormT2_sub_smul Q hu_cont hv_cont tau, hT2_u]
      have hmul_b : 2 * tau * bilinearB2 Q u v = tau * mixedSumLambda Q := by
        calc
          2 * tau * bilinearB2 Q u v = tau * (2 * bilinearB2 Q u v) := by ring
          _ = tau * mixedSumLambda Q := by rw [hB2_uv]
      rw [hmul_b, zero_sub]
      have htauC : tau * C = mixedSumLambda Q / 4 := by
        dsimp [tau]
        field_simp [hC_pos.ne']
      have hquad_le :
          -tau * mixedSumLambda Q + tau ^ 2 * quadFormT2 Q v ≤
            -(3 / 4 : ℝ) * tau * mixedSumLambda Q := by
        calc
          -tau * mixedSumLambda Q + tau ^ 2 * quadFormT2 Q v
            ≤ -tau * mixedSumLambda Q + tau ^ 2 * C := by
              nlinarith [sq_nonneg tau, hT2_v]
          _ = -tau * mixedSumLambda Q + tau * (tau * C) := by ring
          _ = -tau * mixedSumLambda Q + tau * (mixedSumLambda Q / 4) := by rw [htauC]
          _ = -(3 / 4 : ℝ) * tau * mixedSumLambda Q := by ring
      have hneg : -(3 / 4 : ℝ) * tau * mixedSumLambda Q < 0 := by nlinarith
      linarith
    have hg_eq : g = fun x ↦ (1 + tau)⁻¹ * (u x - tau * v x) := by
      funext x
      dsimp [g]
      ring
    rw [hg_eq, quadFormT2_smul]
    exact mul_neg_of_pos_of_neg (by positivity) hT2_diff
  exact ⟨g, hg_smooth, hg_lip, hg_abs, hT2_neg⟩

/-- Existence of a smooth direction `g : ℝ → ℝ` mapping `[0, 1]` into `[-1, 1]` with
`T_2(g) < 0` when `2 ≤ k`. -/
theorem exists_smooth_neg_quadFormT2 {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (-1 : ℝ) 1) ∧
      quadFormT2 Q g < 0 := by
  obtain ⟨g, hg_smooth, _, hg_abs, hg_neg⟩ := exists_smooth_lipschitz_neg_quadFormT2 hk Q
  exact ⟨g, hg_smooth, fun x _ ↦ abs_le.mp (hg_abs x), hg_neg⟩

end Papers.arxiv_2604_02115
