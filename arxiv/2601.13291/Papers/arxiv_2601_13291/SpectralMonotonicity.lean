/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.KreinRutman.Sawashima
public import PaperLib.Analysis.Normed.KreinRutman.SemiNonSupporting
public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import Papers.arxiv_2601_13291.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Spectral Monotonicity of the First Piecewise Dirichlet Eigenvalue

Formalizes Section 6 (`L1165–L1261`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`), proving
that the first positive Dirichlet eigenvalue `λ^T` of Problem `(zsinxelo)` is strictly
decreasing in `T > 0`, while documenting and repairing the misstatements in Theorem `\ref{sawa}`
and the proof of the monotonicity proposition:

1. **Dirichlet Green kernel `dirichletGreenKernel`**: positivity on `(-T, T)²`, nonnegativity on
   `[-T, T]²`, strict monotonicity in `T`, and equivalence between `IsDirichletEigenPiecewise`
   and the integral equation `u(t) = M ∫_{-T}^T gd_T(t, s) u([s]) ds`.
2. **Sawashima & Marek bridges + `L1188–1199` / `L1252` refutations**: counterexamples to the
   literal backward and forward claims of Theorem `\ref{sawa}`, repaired Sawashima bridge
   `sawashima_char_repaired`, Marek bridge `marek_spectralRadius_lt`, and
   `KT_not_semiNonSupporting_C` refuting the claim at `L1252` via `u(t) = |sin(π t)|`.
3. **Finite-dimensional reduction & strict monotonicity**: `dirichletIntCLM T` on
   `interiorJumpIndices T → ℝ` is compact and strongly positive, its Krein–Rutman spectral radius
   gives `firstPiecewiseEigen T = (gelfandRadius (dirichletIntCLM T))⁻¹`, and zero-padding
   `K₁_ext ≤ dirichletIntCLM T₂` yields `firstPiecewiseEigen T₂ < firstPiecewiseEigen T₁` for
   `0 < T₁ < T₂` under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval ENNReal

namespace Papers.arxiv_2601_13291

/-! ### Part 1: Piecewise argument helpers and Dirichlet Green kernel `gd_T` -/

private lemma piecewiseArgInt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : piecewiseArgInt t = ⌊t⌋ := by
  rw [piecewiseArgInt_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma piecewiseArgInt_of_nonpos {t : ℝ} (ht : t ≤ 0) : piecewiseArgInt t = -⌊-t⌋ := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · rw [piecewiseArgInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

private lemma piecewiseArgInt_Ico {n : ℕ} {t : ℝ} (ht1 : (n : ℝ) ≤ t)
    (ht2 : t < (n : ℝ) + 1) : piecewiseArgInt t = (n : ℤ) := by
  rw [piecewiseArgInt_of_nonneg (le_trans (Nat.cast_nonneg n) ht1), Int.floor_eq_iff]
  exact ⟨by simpa using ht1, by simpa using ht2⟩

private lemma piecewiseArgInt_Ioc {n : ℕ} {t : ℝ} (ht1 : -(n : ℝ) - 1 < t)
    (ht2 : t ≤ -(n : ℝ)) : piecewiseArgInt t = -(n : ℤ) := by
  rw [piecewiseArgInt_of_nonpos (le_trans ht2 (neg_nonpos.mpr (Nat.cast_nonneg n)))]
  congr 1; rw [Int.floor_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma piecewiseArgInt_mem_jumpIndices {T t : ℝ} (ht : t ∈ symInterval T) :
    piecewiseArgInt t ∈ jumpIndices T := by
  rw [mem_symInterval_iff] at ht; rw [mem_jumpIndices_iff]
  rcases le_total 0 t with h0 | h0
  · rw [piecewiseArgInt_of_nonneg h0]
    exact ⟨by linarith [Int.floor_nonneg.mpr h0, Int.floor_nonneg.mpr (by linarith : 0 ≤ T)],
      Int.floor_mono ht.2⟩
  · rw [piecewiseArgInt_of_nonpos h0]
    have hflT : ⌊-t⌋ ≤ ⌊T⌋ := Int.floor_mono (by linarith)
    exact ⟨by linarith, by linarith [Int.floor_nonneg.mpr (neg_nonneg.mpr h0)]⟩

private lemma piecewiseArg_mem_symInterval {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ symInterval T) :
    piecewiseArg t ∈ symInterval T := by
  rw [mem_symInterval_iff] at ht ⊢; rw [piecewiseArg_def]
  rcases le_total 0 t with h0 | h0
  · have _ : (0 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr h0
    rw [piecewiseArgInt_of_nonneg h0]; exact ⟨by linarith, le_trans (Int.floor_le t) ht.2⟩
  · have _ : (0 : ℝ) ≤ ⌊-t⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -t)
    rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (-t)], by linarith⟩

private lemma measurable_piecewiseArgInt : Measurable piecewiseArgInt := by
  rw [show piecewiseArgInt = fun t ↦ if 0 ≤ t then ⌊t⌋ else -⌊-t⌋ from
    funext piecewiseArgInt_def]
  exact Measurable.ite measurableSet_Ici Int.measurable_floor
    ((Int.measurable_floor (R := ℝ)).comp measurable_neg).neg

/-- Explicit Green's function `gd_T(t, s)` for `-u'' = σ` with `u(-T) = u(T) = 0`. -/
def dirichletGreenKernel (T t s : ℝ) : ℝ :=
  (if s ≤ t then (T - t) * (s + T) else (T - s) * (t + T)) / (2 * T)

/-- Definitional unfolding of `dirichletGreenKernel`. -/
theorem dirichletGreenKernel_def (T t s : ℝ) :
    dirichletGreenKernel T t s =
      (if s ≤ t then (T - t) * (s + T) else (T - s) * (t + T)) / (2 * T) := by
  rw [dirichletGreenKernel]

/-- Strict positivity of `dirichletGreenKernel T t s` for `t, s ∈ (-T, T)`. -/
theorem dirichletGreenKernel_pos {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Ioo (-T) T)
    (hs : s ∈ Ioo (-T) T) : 0 < dirichletGreenKernel T t s := by
  rw [dirichletGreenKernel_def]; refine div_pos ?_ (by positivity)
  split_ifs; exacts [mul_pos (by linarith [ht.2]) (by linarith [hs.1]),
    mul_pos (by linarith [hs.2]) (by linarith [ht.1])]

/-- Nonnegativity of `dirichletGreenKernel T t s` on `[-T, T] × [-T, T]`. -/
theorem dirichletGreenKernel_nonneg {T t s : ℝ} (hT : 0 < T) (ht : t ∈ symInterval T)
    (hs : s ∈ symInterval T) : 0 ≤ dirichletGreenKernel T t s := by
  rw [dirichletGreenKernel_def]; rw [mem_symInterval_iff] at ht hs
  refine div_nonneg ?_ (by positivity)
  split_ifs; exacts [mul_nonneg (by linarith [ht.2]) (by linarith [hs.1]),
    mul_nonneg (by linarith [hs.2]) (by linarith [ht.1])]

/-- Strict monotonicity of `dirichletGreenKernel T t s` in `T` for `t, s ∈ (-T₁, T₁)`. -/
theorem dirichletGreenKernel_strictMono_T {T₁ T₂ t s : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂)
    (ht : t ∈ Ioo (-T₁) T₁) (hs : s ∈ Ioo (-T₁) T₁) :
    dirichletGreenKernel T₁ t s < dirichletGreenKernel T₂ t s := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hdiff_pos : 0 < (T₂ - T₁) * (T₁ * T₂ + t * s) := mul_pos (sub_pos.mpr hT) <| by
    nlinarith [mul_pos (by linarith [ht.1] : 0 < T₁ + t) (by linarith [hs.1] : 0 < T₁ + s),
      mul_pos (by linarith [ht.2] : 0 < T₁ - t) (by linarith [hs.2] : 0 < T₁ - s),
      show T₁ ^ 2 < T₁ * T₂ by nlinarith]
  rw [dirichletGreenKernel_def, dirichletGreenKernel_def, ← sub_pos]
  split_ifs
  · rw [show (T₂ - t) * (s + T₂) / (2 * T₂) - (T₁ - t) * (s + T₁) / (2 * T₁) =
      (T₂ - T₁) * (T₁ * T₂ + t * s) / (2 * T₁ * T₂) by field_simp [hT₁.ne', hT₂.ne']; ring]
    exact div_pos hdiff_pos (by positivity)
  · rw [show (T₂ - s) * (t + T₂) / (2 * T₂) - (T₁ - s) * (t + T₁) / (2 * T₁) =
      (T₂ - T₁) * (T₁ * T₂ + t * s) / (2 * T₁ * T₂) by field_simp [hT₁.ne', hT₂.ne']; ring]
    exact div_pos hdiff_pos (by positivity)

private lemma dirichletGreenKernel_continuous (T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dirichletGreenKernel T p.1 p.2) := by
  have hrew : (fun p : ℝ × ℝ ↦ dirichletGreenKernel T p.1 p.2) =
      fun p ↦ ((T - max p.1 p.2) * (min p.1 p.2 + T)) / (2 * T) := by
    ext p; rw [dirichletGreenKernel_def]; rcases le_total p.2 p.1 with h | h
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', max_eq_left h, min_eq_right h]
    · rcases eq_or_lt_of_le h with h' | h'
      · simp [h']
      · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h'),
          max_eq_right h'.le, min_eq_left h'.le]
  rw [hrew]; exact (((continuous_const.sub (continuous_fst.max continuous_snd)).mul
    ((continuous_fst.min continuous_snd).add continuous_const)).div_const (2 * T))

private lemma dirichletGreenKernel_lipschitz_fst {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : s ∈ symInterval T) (t₁ t₂ : ℝ) :
    |dirichletGreenKernel T t₁ s - dirichletGreenKernel T t₂ s| ≤ |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (dirichletGreenKernel T t₁ s), abs_sub_comm t₁ t₂]
    exact this t₂ t₁ (le_of_not_ge hle)
  rw [mem_symInterval_iff] at hs; rw [dirichletGreenKernel_def, dirichletGreenKernel_def]
  have h2T : (0 : ℝ) < 2 * T := by positivity
  rw [← sub_div, abs_div, abs_of_pos h2T, div_le_iff₀ h2T,
    abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
  split_ifs with h1 h2
  · rw [show (T - t₁) * (s + T) - (T - t₂) * (s + T) = (t₂ - t₁) * (s + T) by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) (by linarith [hs.1]))]; nlinarith [hs.2]
  · exact absurd (h1.trans hle) h2
  · rw [show (T - s) * (t₁ + T) - (T - t₂) * (s + T) =
      (T - s) * (t₁ - s) + (t₂ - s) * (s + T) by ring]
    calc |(T - s) * (t₁ - s) + (t₂ - s) * (s + T)|
        ≤ |(T - s) * (t₁ - s)| + |(t₂ - s) * (s + T)| := abs_add_le _ _
      _ = (T - s) * (s - t₁) + (t₂ - s) * (s + T) := by
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2])
            (by linarith [not_le.mp h1])),
            abs_of_nonneg (mul_nonneg (by linarith) (by linarith [hs.1]))]; ring
      _ ≤ (2 * T) * (s - t₁) + (t₂ - s) * (2 * T) := by
          gcongr <;> linarith [hs.1, hs.2, not_le.mp h1]
      _ = (t₂ - t₁) * (2 * T) := by ring
  · rw [show (T - s) * (t₁ + T) - (T - s) * (t₂ + T) = (-(T - s)) * (t₂ - t₁) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [hs.1]

private lemma dirichletGreenKernel_le_two_mul {T t s : ℝ} (hT : 0 < T) (ht : t ∈ symInterval T)
    (hs : s ∈ symInterval T) : dirichletGreenKernel T t s ≤ 2 * T := by
  rw [dirichletGreenKernel_def]; rw [mem_symInterval_iff] at ht hs
  rw [div_le_iff₀ (by positivity)]; split_ifs <;> nlinarith [ht.1, ht.2, hs.1, hs.2]

private lemma intervalIntegrable_greenKernel_mul {T C : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_bd : ∀ s ∈ symInterval T, |g s| ≤ C) (t : ℝ) :
    IntervalIntegrable (fun s ↦ dirichletGreenKernel T t s * g s) volume (-T) T := by
  have hcont : Continuous fun s : ℝ ↦ dirichletGreenKernel T t s :=
    (dirichletGreenKernel_continuous T).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hcont.continuousOn
  refine (IntegrableOn.of_bound measure_Icc_lt_top
    (hcont.aestronglyMeasurable.mul hg_m.aestronglyMeasurable) (max M 0 * max C 0)
    ?_).intervalIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at hs
  change ‖dirichletGreenKernel T t s * g s‖ ≤ max M 0 * max C 0
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul ((hM s hs).trans (le_max_left M 0))
    ((hg_bd s (mem_symInterval_iff.mpr hs)).trans (le_max_left C 0))
    (abs_nonneg _) (le_max_right M 0)

private lemma continuous_integral_greenKernel_mul {T C : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_bd : ∀ s ∈ symInterval T, |g s| ≤ C) :
    Continuous fun t : ℝ ↦ ∫ s in (-T)..T, dirichletGreenKernel T t s * g s := by
  let C' : ℝ := max C 0
  refine LipschitzWith.continuous (K := Real.toNNReal (2 * T * C'))
    (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (intervalIntegrable_greenKernel_mul hT hg_m hg_bd t₁)
    (intervalIntegrable_greenKernel_mul hT hg_m hg_bd t₂)]
  have hbd : ∀ s ∈ Ι (-T) T, ‖dirichletGreenKernel T t₁ s * g s -
      dirichletGreenKernel T t₂ s * g s‖ ≤ C' * |t₁ - t₂| := fun s hs ↦ by
    rw [uIoc_of_le (by linarith)] at hs
    have hsI : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm C']
    exact mul_le_mul (dirichletGreenKernel_lipschitz_fst hT hsI t₁ t₂)
      ((hg_bd s hsI).trans (le_max_left C 0)) (abs_nonneg _) (abs_nonneg _)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, show |T - -T| = 2 * T by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hnorm
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]; linarith

private lemma continuous_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_symIndicator_piecewise (T M : ℝ) (u : ℝ → ℝ) :
    Measurable ((symInterval T).indicator fun s ↦ M * u (piecewiseArg s)) := by
  rw [show (symInterval T).indicator (fun s ↦ M * u (piecewiseArg s)) =
      (symInterval T).indicator (fun s ↦ M * u (piecewiseArgInt s : ℝ)) from
    funext fun s ↦ (by simp only [piecewiseArg_def])]
  exact (measurable_const.mul ((measurable_of_countable fun j : ℤ ↦
    u (j : ℝ)).comp measurable_piecewiseArgInt)).indicator (symInterval_def T ▸ measurableSet_Icc)

private lemma abs_symIndicator_piecewise_le (T M : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    |(symInterval T).indicator (fun s ↦ M * u (piecewiseArg s)) s| ≤
      |M| * ∑ j ∈ jumpIndices T, |u (j : ℝ)| := by
  by_cases hs : s ∈ symInterval T
  · rw [Set.indicator_of_mem hs, abs_mul, piecewiseArg_def]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : ℤ ↦ |u (j : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (piecewiseArgInt_mem_jumpIndices hs)) (abs_nonneg M)
  · rw [Set.indicator_of_notMem hs, abs_zero]
    exact mul_nonneg (abs_nonneg M) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private def greenKernelAntideriv (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (-T)..t, s * f s) - t * (∫ s in (-T)..t, f s) +
    (t + T) * ((T * (∫ s in (-T)..T, f s) - ∫ s in (-T)..T, s * f s) / (2 * T))

private lemma dirichletSmooth_props {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bd : ∀ s : ℝ, |f s| ≤ C) :
    ContDiff ℝ 1 (greenKernelAntideriv T f) ∧
      AbsolutelyContinuousOnInterval (deriv (greenKernelAntideriv T f)) (-T) T ∧
      greenKernelAntideriv T f (-T) = 0 ∧ greenKernelAntideriv T f T = 0 ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv (greenKernelAntideriv T f)) (-f t) t) ∧
      (∀ t ∈ symInterval T,
        greenKernelAntideriv T f t = ∫ s in (-T)..T, dirichletGreenKernel T t s * f s) := by
  let F₁ := fun t ↦ ∫ s in (-T)..t, f s; let F₂ := fun t ↦ ∫ s in (-T)..t, s * f s
  let c₀ : ℝ := (T * F₁ T - F₂ T) / (2 * T)
  have hv₀ : greenKernelAntideriv T f = fun t ↦ F₂ t - t * F₁ t + (t + T) * c₀ := rfl
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hf_bd 0)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (IntegrableOn.of_bound (s := uIcc a b) measure_Icc_lt_top hf_meas.aestronglyMeasurable C
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf_bd s)).intervalIntegrable
  have hsf_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ s * f s) volume a b := fun a b ↦
    (hf_int a b).continuousOn_mul continuousOn_id
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ F₂ x - x * F₁ x) (-F₁ t) t := fun t ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    let δ : ℝ := ε / (C + 1)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ)] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    have hF₂ : F₂ (t + h) - F₂ t = ∫ s in t..(t + h), s * f s := sub_eq_of_eq_add'
      (intervalIntegral.integral_add_adjacent_intervals (hsf_int (-T) t) (hsf_int t (t + h))).symm
    have hF₁ : F₁ (t + h) - F₁ t = ∫ s in t..(t + h), f s := sub_eq_of_eq_add'
      (intervalIntegral.integral_add_adjacent_intervals (hf_int (-T) t) (hf_int t (t + h))).symm
    rw [show (F₂ (t + h) - (t + h) * F₁ (t + h)) - (F₂ t - t * F₁ t) - h • (-F₁ t) =
        ∫ s in t..(t + h), (s - (t + h)) * f s by
      rw [show (F₂ (t + h) - (t + h) * F₁ (t + h)) - (F₂ t - t * F₁ t) - h • (-F₁ t) =
          (F₂ (t + h) - F₂ t) - (t + h) * (F₁ (t + h) - F₁ t) by rw [smul_eq_mul]; ring,
        hF₂, hF₁, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hsf_int t (t + h)) ((hf_int t (t + h)).const_mul _)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C * |h|) fun s hs ↦ by
      have hsIcc := uIoc_subset_uIcc hs
      have hs_dist : |s - (t + h)| ≤ |h| := by
        rcases le_total t (t + h) with hle | hle <;>
          [rw [uIcc_of_le hle] at hsIcc; rw [uIcc_of_ge hle] at hsIcc] <;>
          exact abs_le.mpr ⟨by linarith [hsIcc.1, le_abs_self h, neg_abs_le h],
            by linarith [hsIcc.2, abs_nonneg h, neg_abs_le h]⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm C]
      exact mul_le_mul hs_dist (hf_bd s) (abs_nonneg _) (abs_nonneg _)
    rw [show |t + h - t| = |h| by simp] at hnorm
    have hCδ : C * δ < ε := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hε]
    rw [Real.norm_eq_abs]
    exact hnorm.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le hC0)
      (abs_nonneg h)).trans (mul_le_mul_of_nonneg_right hCδ.le (abs_nonneg h)))
  have hv₀_deriv : ∀ t : ℝ, HasDerivAt (greenKernelAntideriv T f) (-F₁ t + c₀) t := fun t ↦ by
    rw [hv₀]; convert (hg_deriv t).add (((hasDerivAt_id t).add_const T).mul_const c₀) using 1 <;>
      [rfl; ring]
  have hderiv_eq : deriv (greenKernelAntideriv T f) = fun t ↦ -F₁ t + c₀ :=
    funext fun t ↦ (hv₀_deriv t).deriv
  have hv₀_cd : ContDiff ℝ 1 (greenKernelAntideriv T f) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv₀_deriv t).differentiableAt,
      hderiv_eq ▸ (intervalIntegral.continuous_primitive hf_int (-T)).neg.add continuous_const⟩
  have hv₀_ac : AbsolutelyContinuousOnInterval (deriv (greenKernelAntideriv T f)) (-T) T := by
    rw [show deriv (greenKernelAntideriv T f) = (-F₁) + fun _ ↦ c₀ from hderiv_eq]
    exact ((hf_int (-T) T).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg.add
      contDiffOn_const.absolutelyContinuousOnInterval
  have hv₀_negT : greenKernelAntideriv T f (-T) = 0 := by simp [hv₀, F₁, F₂]
  have hv₀_T : greenKernelAntideriv T f T = 0 := by
    rw [hv₀]; dsimp only [c₀]; field_simp [hT.ne']; ring
  have hae_deriv2 : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv (greenKernelAntideriv T f)) (-f t) t := by
    rw [hderiv_eq, symInterval_def, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(hf_int (-T) T).ae_hasDerivAt_integral] with t ht htIcc
    simpa using (ht (by rwa [uIcc_of_le (by linarith)]) (-T) left_mem_uIcc).neg.add_const c₀
  have hv₀_int : ∀ t ∈ symInterval T,
      greenKernelAntideriv T f t = ∫ s in (-T)..T, dirichletGreenKernel T t s * f s := fun t ht ↦ by
    rw [mem_symInterval_iff] at ht
    have hG_int : ∀ a b, IntervalIntegrable (fun s ↦ dirichletGreenKernel T t s * f s) volume
        a b := fun a b ↦ (hf_int a b).continuousOn_mul ((dirichletGreenKernel_continuous T).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    have hleft : ∫ s in (-T)..t, dirichletGreenKernel T t s * f s =
        ((T - t) / (2 * T)) * (T * F₁ t + F₂ t) := by
      rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_fun measurableSet_Ioc
        (g := fun s ↦ ((T - t) / (2 * T)) * (T * f s + s * f s)) (fun s hs ↦ by
          dsimp only; rw [dirichletGreenKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
          ring), ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hf_int (-T) t).const_mul T) (hsf_int (-T) t),
        intervalIntegral.integral_const_mul]
    have hright : ∫ s in t..T, dirichletGreenKernel T t s * f s =
        ((t + T) / (2 * T)) * (T * (F₁ T - F₁ t) - (F₂ T - F₂ t)) := by
      rw [intervalIntegral.integral_of_le ht.2, setIntegral_congr_fun measurableSet_Ioc
        (g := fun s ↦ ((t + T) / (2 * T)) * (T * f s - s * f s)) (fun s hs ↦ by
          dsimp only; rw [dirichletGreenKernel_def, ite_eq_right_iff.mpr fun h ↦
            absurd h (not_le.mpr hs.1)]; ring), ← intervalIntegral.integral_of_le ht.2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((hf_int t T).const_mul T) (hsf_int t T), intervalIntegral.integral_const_mul,
        eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hf_int (-T) t)
          (hf_int t T)), eq_sub_of_add_eq'
        (intervalIntegral.integral_add_adjacent_intervals (hsf_int (-T) t) (hsf_int t T))]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int (-T) t) (hG_int t T),
      hleft, hright, hv₀]; dsimp only [c₀]; field_simp [hT.ne']; ring
  exact ⟨hv₀_cd, hv₀_ac, hv₀_negT, hv₀_T, hae_deriv2, hv₀_int⟩

private lemma integral_greenKernel_indicator {T M : ℝ} (hT : 0 < T) (u : ℝ → ℝ) (t : ℝ) :
    (∫ s in (-T)..T, dirichletGreenKernel T t s *
        ((symInterval T).indicator fun s ↦ M * u (piecewiseArg s)) s) =
      M * ∫ s in (-T)..T, dirichletGreenKernel T t s * u (piecewiseArg s) := by
  have hle : -T ≤ T := by linarith
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [Set.indicator_of_mem (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)]; ring

/-- Equivalence between `IsDirichletEigenPiecewise T M` and the integral eigenvalue equation
`u(t) = M * ∫_{-T}^T gd_T(t, s) u([s]) ds` for continuous `u` on `[-T, T]`. -/
theorem isDirichletEigenPiecewise_iff_integral_eq {T M : ℝ} (hT : 0 < T) :
    IsDirichletEigenPiecewise T M ↔
      ∃ u : ℝ → ℝ, ContinuousOn u (symInterval T) ∧ (∃ t ∈ symInterval T, u t ≠ 0) ∧
        ∀ t ∈ symInterval T,
          u t = M * ∫ s in (-T)..T, dirichletGreenKernel T t s * u (piecewiseArg s) := by
  rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def]
  constructor
  · rintro ⟨z, hzW21, ⟨t₀, ht₀, hzt₀⟩, hznegT, hzT, hae⟩
    rcases isW21On_iff.mp hzW21 with ⟨hz_cd, hz_ac⟩
    let f : ℝ → ℝ := (symInterval T).indicator fun s ↦ M * z (piecewiseArg s)
    let v₀ : ℝ → ℝ := greenKernelAntideriv T f
    obtain ⟨hv₀_cd, hv₀_ac, hv₀_negT, hv₀_T, hv₀_ae, hv₀_int⟩ := dirichletSmooth_props hT
      (measurable_symIndicator_piecewise T M z) (abs_symIndicator_piecewise_le T M z)
    have hae_diff : ∀ᵐ t, t ∈ uIcc (-T) T → HasDerivAt (deriv z - deriv v₀) 0 t := by
      have hae_z : ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt (deriv z) (-f t) t := by
        filter_upwards [hae, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
          with t ht hts; simpa [f, Set.indicator_of_mem hts] using ht
      have hboth := hae_z.and hv₀_ae
      have hres : volume.restrict (symInterval T) = volume.restrict (Icc (-T) T) := by
        rw [symInterval_def]
      rw [hres, ae_restrict_iff' measurableSet_Icc] at hboth
      filter_upwards [hboth] with t ht ht_uIcc
      have htIcc : t ∈ Icc (-T) T := by rwa [← uIcc_of_le (by linarith)]
      exact (show -f t - -(symInterval T).indicator (fun s ↦ M * z (piecewiseArg s)) t = 0
        by simp [f]) ▸ (ht htIcc).1.sub (ht htIcc).2
    obtain ⟨c, hc⟩ := (hz_ac.sub hv₀_ac).const_of_ae_hasDerivAt_zero hae_diff
    let w : ℝ → ℝ := fun t ↦ z t - v₀ t - c * t
    have hw_cont : ContinuousOn w (Icc (-T) T) := (symInterval_def T).symm ▸
      ((hz_cd.continuousOn.sub hv₀_cd.continuous.continuousOn).sub
        (continuousOn_const.mul continuousOn_id))
    have hz_d : ∀ t ∈ Ioo (-T) T, DifferentiableAt ℝ z t := fun t ht ↦
      ((hz_cd.differentiableOn one_ne_zero) t (mem_symInterval_iff.mpr
        (Ioo_subset_Icc_self ht))).differentiableAt
        ((symInterval_def T).symm ▸ Icc_mem_nhds ht.1 ht.2)
    have hw_diff : DifferentiableOn ℝ w (Ioo (-T) T) := fun t ht ↦
      (((hz_d t ht).sub (hv₀_cd.differentiable one_ne_zero t)).sub
        ((differentiableAt_const c).mul differentiableAt_id)).differentiableWithinAt
    have hw_deriv : (Ioo (-T) T).EqOn (deriv w) 0 := fun t ht ↦ by
      have hdw : HasDerivAt w (deriv z t - deriv v₀ t - c) t :=
        ((hz_d t ht).hasDerivAt.sub (hv₀_cd.differentiable one_ne_zero t).hasDerivAt).sub
          (by simpa using (hasDerivAt_id t).const_mul c)
      have hct : deriv z t - deriv v₀ t = c :=
        hc t (by rw [uIcc_of_le (by linarith)]; exact Ioo_subset_Icc_self ht)
      rw [hdw.deriv, hct, sub_self]; rfl
    obtain ⟨d, hd⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hw_diff hw_deriv
    have hw_const_Icc : ∀ t ∈ Icc (-T) T, w t = d := fun t ht ↦ by
      have : (𝓝[Ioo (-T) T] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith)]; exact ht)
      exact tendsto_nhds_unique ((hw_cont t ht).mono Ioo_subset_Icc_self).tendsto
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hd s hs).symm))
    have hnegT_eq := hw_const_Icc (-T) ⟨le_rfl, by linarith⟩
    have hT_eq := hw_const_Icc T ⟨by linarith, le_rfl⟩
    dsimp only [w, v₀] at hnegT_eq hT_eq
    rw [hznegT, hv₀_negT] at hnegT_eq; rw [hzT, hv₀_T] at hT_eq
    have hc0 : c = 0 := by nlinarith
    refine ⟨z, hz_cd.continuousOn, ⟨t₀, ht₀, hzt₀⟩, fun t ht ↦ ?_⟩
    have hwt := hw_const_Icc t (symInterval_def T ▸ ht); dsimp only [w] at hwt
    rw [hc0, zero_mul, sub_zero] at hT_eq hwt
    have hzt_eq : z t = v₀ t := by linarith [hT_eq, hwt]
    dsimp only [v₀, f] at hzt_eq; rw [hzt_eq, hv₀_int t ht, integral_greenKernel_indicator hT]
  · rintro ⟨u, -, ⟨t₀, ht₀, hut₀⟩, hu_eq⟩
    let f : ℝ → ℝ := (symInterval T).indicator fun s ↦ M * u (piecewiseArg s)
    let v₀ : ℝ → ℝ := greenKernelAntideriv T f
    obtain ⟨hv₀_cd, hv₀_ac, hv₀_negT, hv₀_T, hv₀_ae, hv₀_int⟩ := dirichletSmooth_props hT
      (measurable_symIndicator_piecewise T M u) (abs_symIndicator_piecewise_le T M u)
    have hv₀_eq_u : ∀ t ∈ symInterval T, v₀ t = u t := fun t ht ↦ by
      dsimp only [v₀, f]; rw [hv₀_int t ht, hu_eq t ht, integral_greenKernel_indicator hT]
    refine ⟨v₀, isW21On_iff.mpr ⟨hv₀_cd.contDiffOn, hv₀_ac⟩,
      ⟨t₀, ht₀, by rwa [hv₀_eq_u t₀ ht₀]⟩, hv₀_negT, hv₀_T, ?_⟩
    filter_upwards [hv₀_ae, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
      with t ht hts
    rwa [← show -f t = -0 * v₀ (-t) - M * v₀ (piecewiseArg t) by
      dsimp only [f]
      rw [Set.indicator_of_mem hts,
        hv₀_eq_u (piecewiseArg t) (piecewiseArg_mem_symInterval hT.le hts)]; ring]

/-! ### Part 2: Sawashima & Marek bridges and `L1188–1199` / `L1252` refutations -/

/-- Refutation of the literal backward clause (`←`) of Theorem `\ref{sawa}` (`L1188–1199`):
without positivity (`MapsTo T K K`), even a `2 × 2` matrix on the solid nonnegative orthant of
`ℝ²` having simple positive spectral radius, an interior primal eigenvector spanning the
eigenspace, a strictly positive dual eigenfunctional spanning the adjoint eigenspace, and a simple
resolvent pole fails to preserve `K` and is not semi-non-supporting. -/
theorem sawashima_backward_refutation :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    IsSolidCone K ∧
      ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        0 < gelfandRadius T ∧
        LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
          (gelfandRadius T : ℂ) ∧
        (∃ u ∈ interior K, T u = gelfandRadius T • u ∧
          Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
        (∃ φ : StrongDual ℝ (Fin 2 → ℝ), IsStrictlyPositiveFunctional K φ ∧
          Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap
            (gelfandRadius T) = Submodule.span ℝ {φ}) ∧
        ¬ MapsTo T K K ∧ ¬ IsSemiNonSupportingOp K T := by
  intro K
  obtain ⟨T, hr_pos, hsp, ⟨u, hu_ns, heig_u⟩, hφ, hnot_maps, hnot_sns⟩ :=
    ContinuousLinearMap.sawashima_not_mapsTo_finTwo_witness
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i ↦
    hu_ns.dual_pos (φ := ContinuousLinearMap.proj (R := ℝ) i) (fun _ hx ↦ hx i) fun h0 ↦ by
      simpa [ContinuousLinearMap.proj_apply] using DFunLike.congr_fun h0 (Pi.single i 1)
  have hu_int : u ∈ interior K := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨min (u 0) (u 1), lt_min (hu_pos 0) (hu_pos 1), fun y hy i ↦ ?_⟩
    have hlt : |y i - u i| < min (u 0) (u 1) := ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (y - u) i)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    linarith [(abs_lt.mp hlt).1, show min (u 0) (u 1) ≤ u i by fin_cases i <;> simp]
  exact ⟨nonnegCone_finTwo_isSolidCone, T, hr_pos, hsp,
    ⟨u, hu_int, Module.End.mem_eigenspace_iff.mp (heig_u ▸ Submodule.subset_span (mem_singleton u)),
      heig_u⟩, hφ, hnot_maps, hnot_sns⟩

/-- Refutation of the literal forward clause (`→`) of Theorem `\ref{sawa}` (`L1188–1199`):
on `E = ℓ²(ℕ)` with the standard nonnegative cone `K`, `K` is total with empty interior, and a
rank-1 compact operator `T x = (φ x) • u` (built from the non-support point `u` and a strictly
positive functional `φ`) is semi-non-supporting with simple positive spectral radius and simple
resolvent pole, yet admits no eigenvector in `interior K`. -/
theorem sawashima_forward_refutation :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let K : Set E := {x | ∀ n, 0 ≤ x n}
    IsTotalCone K ∧ interior K = ∅ ∧
      ∃ T : E →L[ℝ] E,
        IsCompactOperator T ∧
        IsSemiNonSupportingOp K T ∧
        0 < gelfandRadius T ∧
        LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
          (gelfandRadius T : ℂ) ∧
        (∃ u : E, IsNonSupportPoint K u ∧ T u = gelfandRadius T • u ∧
          Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
        (∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
          Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap
            (gelfandRadius T) = Submodule.span ℝ {φ}) ∧
        ¬ (∃ u ∈ interior K, T u = gelfandRadius T • u) := by
  intro E K
  obtain ⟨hK_total, hint_empty, u, hu_ns⟩ := ContinuousLinearMap.nonSupport_emptyInterior_l2_witness
  have hbd : ∀ (x : E) (n : ℕ), ‖(1 / 2 : ℝ) ^ n * x n‖ ≤ ‖x‖ * (1 / 2 : ℝ) ^ n := fun x n ↦ by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) x n) (by positivity)
  have hsumm : ∀ x : E, Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * x n := fun x ↦
    Summable.of_norm_bounded (summable_geometric_two.mul_left ‖x‖) (hbd x)
  let φ : StrongDual ℝ E := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * x n
      map_add' := fun x y ↦ by
        simpa [lp.coeFn_add, Pi.add_apply, mul_add] using (hsumm x).tsum_add (hsumm y)
      map_smul' := fun r x ↦ by
        rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (r • x) n) =
            fun n ↦ r * ((1 / 2 : ℝ) ^ n * x n) from funext fun n ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring, tsum_mul_left]; rfl }
    2 fun x ↦ (norm_tsum_le_tsum_norm (hsumm x).norm).trans <|
      ((hsumm x).norm.tsum_le_tsum (hbd x) (summable_geometric_two.mul_left ‖x‖)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_two, mul_comm])
  have hφ_sp : IsStrictlyPositiveFunctional K φ := by
    rw [isStrictlyPositiveFunctional_iff]
    refine ⟨fun x hx ↦ tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hx n), fun x hx hx0 ↦ ?_⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, x N ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (lp.ext (funext h))
    exact (mul_pos (by positivity) (lt_of_le_of_ne (hx N) hN.symm)).trans_le
      ((hsumm x).le_tsum N fun n _ ↦ mul_nonneg (by positivity) (hx n))
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hpos := hφ_sp.apply_pos (x := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) (fun n ↦ by
      change 0 ≤ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) n
      rw [lp.single_apply, Pi.single_apply]; split_ifs <;> norm_num) fun h ↦ by
      simpa [lp.single_apply] using congrArg (fun z : E ↦ z 0) h
    simp [h0] at hpos
  have hφu_pos : 0 < φ u := hu_ns.dual_pos hφ_sp.mem_dualCone hφ_ne
  let T : E →L[ℝ] E := φ.smulRight u
  have hT_cpt : IsCompactOperator T := by
    change IsCompactOperator (T : E →ₗ[ℝ] E)
    rw [isCompactOperator_iff_image_closedBall_subset_compact (T : E →ₗ[ℝ] E) zero_lt_one]
    refine ⟨(fun c : ℝ ↦ c • u) '' Icc (-‖φ‖) ‖φ‖,
      isCompact_Icc.image (continuous_id.smul continuous_const), fun _ ⟨x, hx, hfx⟩ ↦
      ⟨φ x, abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((φ.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
          (norm_nonneg φ)).trans_eq (mul_one _)))), hfx⟩⟩
  have hT_sns : IsSemiNonSupportingOp K T := by
    rw [isSemiNonSupportingOp_iff]
    refine ⟨fun x hx ↦ hK_total.1.smul_mem (hφ_sp.mem_dualCone x hx) hu_ns.mem_cone,
      fun x hx hx0 ψ hψ hψ0 ↦ ⟨1, Nat.one_pos, ?_⟩⟩
    rw [pow_one, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]
    exact mul_pos (hφ_sp.apply_pos hx hx0) (hu_ns.dual_pos hψ hψ0)
  have hr_pos : 0 < gelfandRadius T := by
    have huC_ne : TauCeti.Complexification.ofReal u ≠ 0 := fun h0 ↦
      (fun hu0 ↦ by simp [hu0] at hφu_pos) (by simpa using congrArg TauCeti.Complexification.re h0)
    have hTuC : T.complexify (TauCeti.Complexification.ofReal u) =
        (φ u : ℂ) • TauCeti.Complexification.ofReal u := by
      rw [ContinuousLinearMap.complexify_ofReal, show T u = φ u • u from rfl]
      ext n <;> simp [(show (φ u • u : E) n = φ u * u n from by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul])]
    have hle := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify huC_ne hTuC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφu_pos] at hle; exact hφu_pos.trans_le hle
  obtain ⟨hsp, _, _, ⟨u₁, hu₁_ns, hTu₁, heig_u₁⟩, ⟨φ₁, hφ₁_sp, _, heig_φ₁⟩⟩ :=
    ContinuousLinearMap.spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact
      hK_total hT_cpt hT_sns hr_pos
  exact ⟨hK_total, hint_empty, T, hT_cpt, hT_sns, hr_pos, hsp, ⟨u₁, hu₁_ns, hTu₁, heig_u₁⟩,
    ⟨φ₁, hφ₁_sp, heig_φ₁⟩, fun ⟨v, hv_int, _⟩ ↦ by rw [hint_empty] at hv_int; exact hv_int⟩

/-- Repaired Sawashima characterization (`\ref{sawa}`, `L1188–1199`) for compact operators with
positive spectral radius: includes `MapsTo T K K`, `IsNonSupportPoint`, and 1-dimensionality of
both primal and adjoint eigenspaces (`Sawashima.lean`). -/
theorem sawashima_char_repaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hpos : MapsTo T K K) (hr : 0 < gelfandRadius T) :
    (IsSemiNonSupportingOp K T ↔
      LinearPMap.IsSimpleSpectralPole (T.complexify.toLinearMap.toPMap ⊤)
        (gelfandRadius T : ℂ) ∧
        (∃ u : E, IsNonSupportPoint K u ∧
          Module.End.eigenspace T.toLinearMap (gelfandRadius T) = Submodule.span ℝ {u}) ∧
        (∃ φ : StrongDual ℝ E, IsStrictlyPositiveFunctional K φ ∧
          Module.End.eigenspace (ContinuousLinearMap.precomp ℝ T).toLinearMap
            (gelfandRadius T) = Submodule.span ℝ {φ})) ∧
    (IsSemiNonSupportingOp K T →
      T.complexify.HasAscent (gelfandRadius T : ℂ) 1 ∧
        Module.End.genEigenspace T.toLinearMap (gelfandRadius T) 2 =
          Module.End.eigenspace T.toLinearMap (gelfandRadius T)) :=
  ⟨ContinuousLinearMap.isSemiNonSupportingOp_iff_of_isCompactOperator hK hT hpos hr,
    fun hSNS ↦ by
      obtain ⟨_, hAsc, hGen, -⟩ :=
        ContinuousLinearMap.spectral_simplicity_of_isSemiNonSupportingOp_of_isCompact hK hT hSNS hr
      exact ⟨hAsc, hGen⟩⟩

/-- Marek's strict spectral-radius comparison theorem (`\ref{marek}`, `L1202–1212`) on a total
cone `K` for compact operators (`SemiNonSupporting.lean`). -/
theorem marek_spectralRadius_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T₁ T₂ : E →L[ℝ] E}
    (hT₁ : IsCompactOperator T₁) (hT₂ : IsCompactOperator T₂) (hT₁_pos : MapsTo T₁ K K)
    (hT₂_sns : IsSemiNonSupportingOp K T₂) (hle : MapsTo (T₂ - T₁) K K) (hne : T₂ ≠ T₁)
    (hr₁ : 0 < gelfandRadius T₁) : gelfandRadius T₁ < gelfandRadius T₂ :=
  ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact
    hK hT₁ hT₂ hT₁_pos hT₂_sns hle hne hr₁

private lemma measurable_comp_projIcc_piecewise {T : ℝ} (hT : 0 < T) (f : C(Icc (-T) T, ℝ)) :
    Measurable fun s : ℝ ↦ f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s)) := by
  rw [show (fun s : ℝ ↦ f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s))) =
      fun s ↦ f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArgInt s : ℝ)) from
    funext fun s ↦ (by simp only [piecewiseArg_def])]
  exact (measurable_of_countable fun j : ℤ ↦
    f (Set.projIcc (-T) T (neg_le_self hT.le) (j : ℝ))).comp measurable_piecewiseArgInt

/-- The integral operator `K_T = Gd_T ∘ B` on `C([-T, T], ℝ)` (`L1232–1238`). -/
def dirichletContinuousOp (T : ℝ) (hT : 0 < T) :
    C(Icc (-T) T, ℝ) →L[ℝ] C(Icc (-T) T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun t ↦ ∫ s in (-T)..T, dirichletGreenKernel T t.1 s *
            f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s))
          continuous_toFun :=
            (continuous_integral_greenKernel_mul hT (measurable_comp_projIcc_piecewise hT f)
              (fun s _ ↦ f.norm_coe_le_norm _)).comp continuous_subtype_val }
      map_add' := fun f g ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        have hint : ∀ h : C(Icc (-T) T, ℝ), IntervalIntegrable (fun s ↦
            dirichletGreenKernel T t.1 s *
              h (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s))) volume (-T) T :=
          fun h ↦ intervalIntegrable_greenKernel_mul hT
            (measurable_comp_projIcc_piecewise hT h) (fun s _ ↦ h.norm_coe_le_norm _) t.1
        exact intervalIntegral.integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm (dirichletGreenKernel T t.1 _),
          intervalIntegral.integral_const_mul] }
    (4 * T ^ 2)
    fun f ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]; intro t
      have hbd : ∀ s ∈ Ι (-T) T, ‖dirichletGreenKernel T t.1 s *
          f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s))‖ ≤ 2 * T * ‖f‖ :=
        fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        have hsI : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩
        have hG : |dirichletGreenKernel T t.1 s| ≤ 2 * T :=
          (abs_of_nonneg (dirichletGreenKernel_nonneg hT (mem_symInterval_iff.mpr t.2)
            hsI)).trans_le (dirichletGreenKernel_le_two_mul hT (mem_symInterval_iff.mpr t.2) hsI)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hG (f.norm_coe_le_norm _) (abs_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hnorm
      exact hnorm.trans_eq (by ring)

/-- Pointwise evaluation of `dirichletContinuousOp T hT f` at `t ∈ [-T, T]`. -/
@[simp]
theorem dirichletContinuousOp_apply (T : ℝ) (hT : 0 < T) (f : C(Icc (-T) T, ℝ))
    (t : Icc (-T) T) :
    (dirichletContinuousOp T hT f) t =
      ∫ s in (-T)..T, dirichletGreenKernel T t.1 s *
        f (Set.projIcc (-T) T (neg_le_self hT.le) (piecewiseArg s)) := by
  rw [dirichletContinuousOp, LinearMap.mkContinuous_apply]; rfl

/-- Refutation of the claim at `L1252`: for every `T > 0`, the integral operator `K_T` on
`C([-T, T], ℝ)` preserves the solid nonnegative cone `K_C`, yet `u(t) = |sin(π t)|` lies in
`K_C \ {0}` and satisfies `K_T u = 0`, so `K_T` is NOT semi-non-supporting on `C([-T, T], ℝ)`. -/
theorem KT_not_semiNonSupporting_C {T : ℝ} (hT : 0 < T) :
    let K_C : Set C(Icc (-T) T, ℝ) := {f | ∀ x, 0 ≤ f x}
    let K_T := dirichletContinuousOp T hT
    IsSolidCone K_C ∧ MapsTo K_T K_C K_C ∧
      (∃ u ∈ K_C, u ≠ 0 ∧ K_T u = 0 ∧
        ∀ (s : ℝ) (hs : s ∈ Icc (-T) T), u ⟨s, hs⟩ = |Real.sin (Real.pi * s)|) ∧
      ¬ IsSemiNonSupportingOp K_C K_T := by
  intro K_C K_T
  have hmaps : MapsTo K_T K_C K_C := fun f hf t ↦ by
    rw [dirichletContinuousOp_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ mul_nonneg
      (dirichletGreenKernel_nonneg hT (mem_symInterval_iff.mpr t.2) (mem_symInterval_iff.mpr hs))
      (hf _)
  let u : C(Icc (-T) T, ℝ) :=
    ⟨fun t ↦ |Real.sin (Real.pi * t.1)|,
      continuous_abs.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))⟩
  have huK : u ∈ K_C := fun _ ↦ abs_nonneg _
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hsin : 0 < Real.sin (Real.pi * min (T / 2) (1 / 2)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_min (by linarith) (by norm_num)))
      (by nlinarith [Real.pi_pos, min_le_right (T / 2) (1 / 2)])
    have hu_val := DFunLike.congr_fun hu0 ⟨min (T / 2) (1 / 2),
      by linarith [le_min (by linarith : 0 ≤ T / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)],
      (min_le_left _ _).trans (by linarith)⟩
    simp only [u, ContinuousMap.coe_mk, ContinuousMap.zero_apply, abs_of_pos hsin] at hu_val
    linarith
  have hKT_u : K_T u = 0 := by
    ext t; rw [dirichletContinuousOp_apply, ContinuousMap.zero_apply,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hs
    rw [Set.projIcc_of_mem _ (mem_symInterval_iff.mp
      (piecewiseArg_mem_symInterval hT.le (mem_symInterval_iff.mpr hs)))]
    simp only [u, ContinuousMap.coe_mk, piecewiseArg_def, mul_comm Real.pi,
      Real.sin_int_mul_pi, abs_zero, mul_zero]
  have hnot_sns : ¬ IsSemiNonSupportingOp K_C K_T := fun hSNS ↦ by
    let φ : StrongDual ℝ C(Icc (-T) T, ℝ) := ContinuousMap.evalCLM ℝ ⟨0, by linarith, hT.le⟩
    obtain ⟨n, _, hn_val⟩ := hSNS.exists_pow_pos (φ := φ) huK hu_ne (fun _ hf ↦ hf _)
      fun h0 ↦ by simpa [φ] using DFunLike.congr_fun h0 (1 : C(Icc (-T) T, ℝ))
    rw [show (K_T ^ n) u = 0 by rw [show n = (n - 1) + 1 by omega, pow_succ,
      mul_apply_eq_comp, hKT_u, map_zero], map_zero] at hn_val; exact lt_irrefl 0 hn_val
  exact ⟨nonnegCone_continuousMap_isSolidCone (Icc (-T) T), hmaps,
    ⟨u, huK, hu_ne, hKT_u, fun _ _ ↦ rfl⟩, hnot_sns⟩

/-! ### Part 3: Finite-dimensional reduction and strict monotonicity `λ^{T₂} < λ^{T₁}` -/

/-- Interior integer jump indices `D^∘_T = {j ∈ D_T | -T < j < T}` (`L1215–1260`). -/
def interiorJumpIndices (T : ℝ) : Finset ℤ :=
  (jumpIndices T).filter (fun j : ℤ ↦ -T < (j : ℝ) ∧ (j : ℝ) < T)

theorem interiorJumpIndices_def (T : ℝ) : interiorJumpIndices T =
    (jumpIndices T).filter (fun j : ℤ ↦ -T < (j : ℝ) ∧ (j : ℝ) < T) := by rw [interiorJumpIndices]

@[simp]
theorem mem_interiorJumpIndices_iff {T : ℝ} {j : ℤ} :
    j ∈ interiorJumpIndices T ↔ -T < (j : ℝ) ∧ (j : ℝ) < T := by
  rw [interiorJumpIndices_def, Finset.mem_filter, mem_jumpIndices_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, Int.le_floor.mpr h.2.le⟩, h⟩⟩
  have h2 : -j ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith)
  linarith

theorem zero_mem_interiorJumpIndices {T : ℝ} (hT : 0 < T) : (0 : ℤ) ∈ interiorJumpIndices T :=
  mem_interiorJumpIndices_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hT⟩

theorem interiorJumpIndices_subset_jumpIndices (T : ℝ) :
    interiorJumpIndices T ⊆ jumpIndices T := Finset.filter_subset _ _

theorem interiorJumpIndices_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    interiorJumpIndices T₁ ⊆ interiorJumpIndices T₂ := fun _ hj ↦ by
  rw [mem_interiorJumpIndices_iff] at hj ⊢; exact ⟨by linarith, by linarith⟩

private lemma piecewiseArgInt_mem_interiorJumpIndices {T s : ℝ} (hs : s ∈ Ioo (-T) T) :
    piecewiseArgInt s ∈ interiorJumpIndices T := by
  rw [mem_interiorJumpIndices_iff]
  rcases le_total 0 s with h0 | h0
  · have hfl : (0 : ℝ) ≤ ⌊s⌋ := by exact_mod_cast Int.floor_nonneg.mpr h0
    rw [piecewiseArgInt_of_nonneg h0]
    exact ⟨by linarith [hs.1, hs.2], lt_of_le_of_lt (Int.floor_le s) hs.2⟩
  · have hfl : (0 : ℝ) ≤ ⌊-s⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -s)
    rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg]
    exact ⟨by linarith [hs.1, Int.floor_le (-s)], by linarith [hs.1, hs.2]⟩

/-- Standard nonnegative orthant cone on `interiorJumpIndices T → ℝ`. -/
def intNonnegCone (T : ℝ) : Set (interiorJumpIndices T → ℝ) := {w | ∀ i, 0 ≤ w i}

theorem intNonnegCone_def (T : ℝ) :
    intNonnegCone T = {w : interiorJumpIndices T → ℝ | ∀ i, 0 ≤ w i} := by rw [intNonnegCone]

@[simp]
theorem mem_intNonnegCone_iff {T : ℝ} {w : interiorJumpIndices T → ℝ} :
    w ∈ intNonnegCone T ↔ ∀ i, 0 ≤ w i := Iff.rfl

private lemma mem_interior_intNonnegCone_of_pos {T : ℝ} (hT : 0 < T)
    {w : interiorJumpIndices T → ℝ} (hw : ∀ i, 0 < w i) : w ∈ interior (intNonnegCone T) := by
  let δ := Finset.univ.inf' ⟨⟨0, zero_mem_interiorJumpIndices hT⟩, Finset.mem_univ _⟩ w
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw i, fun y hy i ↦ ?_⟩
  have hlt : |y i - w i| < δ := ((Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (y - w) i)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  linarith [(abs_lt.mp hlt).1, Finset.inf'_le w (Finset.mem_univ i)]

theorem intNonnegCone_isSolidCone {T : ℝ} (hT : 0 < T) : IsSolidCone (intNonnegCone T) := by
  refine ⟨⟨?_, fun _ hu _ hv _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hu i))
    (mul_nonneg hb (hv i)), fun _ ↦ le_rfl, fun _ hc _ hx i ↦ mul_nonneg hc (hx i),
    fun _ hw hnw ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (hnw i)) (hw i)⟩,
    ⟨fun _ ↦ 1, mem_interior_intNonnegCone_of_pos hT fun _ ↦ zero_lt_one⟩⟩
  rw [show intNonnegCone T = ⋂ i : interiorJumpIndices T, {w | 0 ≤ w i} by ext w; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

private lemma intervalIntegrable_ite_piecewiseArgInt {f : ℝ → ℝ} (hf : Continuous f) (j : ℤ)
    (a b : ℝ) :
    IntervalIntegrable (fun s ↦ if piecewiseArgInt s = j then f s else 0) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine (IntegrableOn.of_bound measure_Icc_lt_top
    (Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton j))
      hf.measurable measurable_const).aestronglyMeasurable (max C 0) ?_).intervalIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  split_ifs; exacts [(hC s hs).trans (le_max_left C 0), (by simp [le_max_right C 0])]

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
        funext fun x ↦ (Finset.sum_apply x s f).symm]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_piecewiseCell_pos {T : ℝ} {j : ℤ}
    (hj : j ∈ interiorJumpIndices T) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ s ∈ symInterval T, 0 ≤ f s) (hf_pos : ∀ s ∈ Ioo (-T) T, 0 < f s) :
    0 < ∫ s in (-T)..T, if piecewiseArgInt s = j then f s else 0 := by
  rw [mem_interiorJumpIndices_iff] at hj
  obtain ⟨a, b, ha_gt, hab, hb_lt, hcell⟩ :
      ∃ a b : ℝ, -T < a ∧ a < b ∧ b < T ∧ ∀ s ∈ Icc a b, piecewiseArgInt s = j := by
    rcases le_total 0 j with hj0 | hj0
    · have hn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      have hjn : (j.toNat : ℝ) = j := by exact_mod_cast hn
      have hb₀ : (j : ℝ) < min T ((j : ℝ) + 1) := lt_min hj.2 (by linarith)
      exact ⟨j, (j + min T (j + 1)) / 2, hj.1, by linarith,
        by linarith [min_le_left T ((j : ℝ) + 1)], fun s hs ↦ (piecewiseArgInt_Ico
          (by linarith [hs.1]) (by linarith [hs.2, min_le_right T ((j : ℝ) + 1)])).trans hn⟩
    · have hn : -((-j).toNat : ℤ) = j := by
        have h1 : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (neg_nonneg.mpr hj0); linarith
      have hjn : -((-j).toNat : ℝ) = j := by exact_mod_cast hn
      have ha₀ : max (-T) ((j : ℝ) - 1) < (j : ℝ) := max_lt hj.1 (by linarith)
      exact ⟨(max (-T) (j - 1) + j) / 2, j, by linarith [le_max_left (-T) ((j : ℝ) - 1)],
        by linarith, hj.2, fun s hs ↦ (piecewiseArgInt_Ioc
          (by linarith [hs.1, le_max_right (-T) ((j : ℝ) - 1)]) (by linarith [hs.2])).trans hn⟩
  let g : ℝ → ℝ := fun s ↦ if piecewiseArgInt s = j then f s else 0
  have hg_int := intervalIntegrable_ite_piecewiseArgInt hf_cont j
  have hg_nn : ∀ s ∈ Icc (-T) T, 0 ≤ g s := fun s hs ↦ by
    dsimp only [g]; split_ifs; exacts [hf_nn s (mem_symInterval_iff.mpr hs), le_rfl]
  have h1 : 0 ≤ ∫ s in (-T)..a, g s :=
    intervalIntegral.integral_nonneg ha_gt.le fun s hs ↦ hg_nn s ⟨hs.1, by linarith [hs.2]⟩
  have h3 : 0 ≤ ∫ s in b..T, g s :=
    intervalIntegral.integral_nonneg hb_lt.le fun s hs ↦ hg_nn s ⟨by linarith [hs.1], hs.2⟩
  have h2_eq : ∫ s in a..b, g s = ∫ s in a..b, f s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hab.le] at hs; simp [g, hcell s hs]
  have h2_pos : 0 < ∫ s in a..b, f s := intervalIntegral.integral_pos hab hf_cont.continuousOn
    (fun s hs ↦ hf_nn s (mem_symInterval_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    ⟨a, left_mem_Icc.mpr hab.le, hf_pos a ⟨ha_gt, hab.trans hb_lt⟩⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-T) b) (hg_int b T),
    ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-T) a) (hg_int a b)]; linarith

/-- Matrix representation `(M_T^\circ)_{i, j}` of `dirichletIntCLM T` on `interiorJumpIndices T`. -/
def dirichletIntMatrix (T : ℝ) (i j : interiorJumpIndices T) : ℝ :=
  ∫ s in (-T)..T, if piecewiseArgInt s = j.1 then dirichletGreenKernel T (i.1 : ℝ) s else 0

theorem dirichletIntMatrix_def (T : ℝ) (i j : interiorJumpIndices T) :
    dirichletIntMatrix T i j = ∫ s in (-T)..T,
      if piecewiseArgInt s = j.1 then dirichletGreenKernel T (i.1 : ℝ) s else 0 := by
  rw [dirichletIntMatrix]

theorem dirichletIntMatrix_pos {T : ℝ} (hT : 0 < T) (i j : interiorJumpIndices T) :
    0 < dirichletIntMatrix T i j := by
  rw [dirichletIntMatrix_def]
  have hiI : (i.1 : ℝ) ∈ Ioo (-T) T := mem_interiorJumpIndices_iff.mp i.2
  exact integral_piecewiseCell_pos j.2
    ((dirichletGreenKernel_continuous T).comp (continuous_const.prodMk continuous_id))
    (fun s hs ↦ dirichletGreenKernel_nonneg hT (mem_symInterval_iff.mpr ⟨hiI.1.le, hiI.2.le⟩) hs)
    (fun s hs ↦ dirichletGreenKernel_pos hT hiI hs)

private lemma dirichletGreenKernel_boundary_zero {T t : ℝ} (ht : t ∈ symInterval T) :
    dirichletGreenKernel T t (-T) = 0 ∧ dirichletGreenKernel T t T = 0 := by
  rw [mem_symInterval_iff] at ht; rw [dirichletGreenKernel_def, dirichletGreenKernel_def]
  refine ⟨by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]; ring, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]; ring

theorem dirichletIntMatrix_strictMono_T {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂)
    (i j : interiorJumpIndices T₁) :
    dirichletIntMatrix T₁ i j <
      dirichletIntMatrix T₂ ⟨i.1, interiorJumpIndices_mono hT.le i.2⟩
        ⟨j.1, interiorJumpIndices_mono hT.le j.2⟩ := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hiI₁ : (i.1 : ℝ) ∈ Ioo (-T₁) T₁ := mem_interiorJumpIndices_iff.mp i.2
  have hiS₁ : (i.1 : ℝ) ∈ symInterval T₁ := mem_symInterval_iff.mpr ⟨hiI₁.1.le, hiI₁.2.le⟩
  have hiS₂ : (i.1 : ℝ) ∈ symInterval T₂ :=
    mem_symInterval_iff.mpr ⟨by linarith [hiI₁.1], by linarith [hiI₁.2]⟩
  let fdiff : ℝ → ℝ :=
    fun s ↦ dirichletGreenKernel T₂ (i.1 : ℝ) s - dirichletGreenKernel T₁ (i.1 : ℝ) s
  have hf_nn : ∀ s ∈ symInterval T₁, 0 ≤ fdiff s := fun s hs ↦ by
    have hs₂ : s ∈ symInterval T₂ := by
      rw [mem_symInterval_iff] at hs ⊢; exact ⟨by linarith, by linarith⟩
    rw [mem_symInterval_iff] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs1
    · simpa [fdiff, (dirichletGreenKernel_boundary_zero hiS₁).1] using
        dirichletGreenKernel_nonneg hT₂ hiS₂ hs₂
    · rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · simpa [fdiff, (dirichletGreenKernel_boundary_zero hiS₁).2] using
          dirichletGreenKernel_nonneg hT₂ hiS₂ hs₂
      · exact sub_nonneg.mpr (dirichletGreenKernel_strictMono_T hT₁ hT hiI₁ ⟨hs1, hs2⟩).le
  have hdiff_pos : 0 < ∫ s in (-T₁)..T₁, if piecewiseArgInt s = j.1 then fdiff s else 0 :=
    integral_piecewiseCell_pos j.2
      (((dirichletGreenKernel_continuous T₂).comp (continuous_const.prodMk continuous_id)).sub
        ((dirichletGreenKernel_continuous T₁).comp (continuous_const.prodMk continuous_id)))
      hf_nn fun s hs ↦ sub_pos.mpr (dirichletGreenKernel_strictMono_T hT₁ hT hiI₁ hs)
  have hint : ∀ T' a b : ℝ, IntervalIntegrable (fun s ↦
      if piecewiseArgInt s = j.1 then dirichletGreenKernel T' (i.1 : ℝ) s else 0) volume a b :=
    fun T' ↦ intervalIntegrable_ite_piecewiseArgInt
      ((dirichletGreenKernel_continuous T').comp (continuous_const.prodMk continuous_id)) j.1
  rw [show (fun s ↦ if piecewiseArgInt s = j.1 then fdiff s else 0) = fun s ↦
      (if piecewiseArgInt s = j.1 then dirichletGreenKernel T₂ (i.1 : ℝ) s else 0) -
        (if piecewiseArgInt s = j.1 then dirichletGreenKernel T₁ (i.1 : ℝ) s else 0) from
      funext fun s ↦ by split_ifs <;> simp [fdiff],
    intervalIntegral.integral_sub (hint T₂ (-T₁) T₁) (hint T₁ (-T₁) T₁), sub_pos] at hdiff_pos
  have hnn : ∀ a b : ℝ, -T₂ ≤ a → b ≤ T₂ → a ≤ b → 0 ≤ ∫ s in a..b,
      if piecewiseArgInt s = j.1 then dirichletGreenKernel T₂ (i.1 : ℝ) s else 0 :=
    fun a b ha hb hab ↦ intervalIntegral.integral_nonneg hab fun s hs ↦ by
      split_ifs; exacts [dirichletGreenKernel_nonneg hT₂ hiS₂
        (mem_symInterval_iff.mpr ⟨ha.trans hs.1, hs.2.trans hb⟩), le_rfl]
  rw [dirichletIntMatrix_def, dirichletIntMatrix_def]; dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint T₂ (-T₂) T₁) (hint T₂ T₁ T₂),
    ← intervalIntegral.integral_add_adjacent_intervals (hint T₂ (-T₂) (-T₁)) (hint T₂ (-T₁) T₁)]
  linarith [hnn (-T₂) (-T₁) le_rfl (by linarith) (by linarith),
    hnn T₁ T₂ (by linarith) le_rfl hT.le]

/-- Finite-dimensional integral matrix operator `M_T^\circ` on `interiorJumpIndices T → ℝ`. -/
def dirichletIntCLM (T : ℝ) : (interiorJumpIndices T → ℝ) →L[ℝ] (interiorJumpIndices T → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦ ∑ j : interiorJumpIndices T, dirichletIntMatrix T i j * w j
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }

@[simp]
theorem dirichletIntCLM_apply (T : ℝ) (w : interiorJumpIndices T → ℝ)
    (i : interiorJumpIndices T) :
    dirichletIntCLM T w i = ∑ j : interiorJumpIndices T, dirichletIntMatrix T i j * w j := by
  rw [dirichletIntCLM, LinearMap.coe_toContinuousLinearMap']; rfl

theorem dirichletIntCLM_isCompact (T : ℝ) : IsCompactOperator (dirichletIntCLM T) :=
  isCompactOperator_of_locallyCompactSpace_dom (dirichletIntCLM T)

theorem dirichletIntCLM_isStronglyPositive {T : ℝ} (hT : 0 < T) :
    IsStronglyPositiveOp (intNonnegCone T) (dirichletIntCLM T) := fun w hw hw0 ↦ by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : interiorJumpIndices T, w j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  refine mem_interior_intNonnegCone_of_pos hT fun i ↦ ?_
  rw [dirichletIntCLM_apply]
  exact (mul_pos (dirichletIntMatrix_pos hT i j₀) (lt_of_le_of_ne (hw j₀) hj₀.symm)).trans_le
    (Finset.single_le_sum (f := fun j : interiorJumpIndices T ↦ dirichletIntMatrix T i j * w j)
      (fun j _ ↦ mul_nonneg (dirichletIntMatrix_pos hT i j).le (hw j)) (Finset.mem_univ j₀))

private lemma integral_green_piecewise_eq {T : ℝ} (hT : 0 < T) (u : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ symInterval T) :
    ∫ s in (-T)..T, dirichletGreenKernel T t s * u (piecewiseArg s) =
      ∑ j : interiorJumpIndices T,
        (∫ s in (-T)..T, if piecewiseArgInt s = j.1 then dirichletGreenKernel T t s else 0) *
          u (j.1 : ℝ) := by
  have hcongr : ∫ s in (-T)..T, dirichletGreenKernel T t s * u (piecewiseArg s) =
      ∫ s in (-T)..T, ∑ j : interiorJumpIndices T,
        (if piecewiseArgInt s = j.1 then dirichletGreenKernel T t s else 0) * u (j.1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs1
    · simp [(dirichletGreenKernel_boundary_zero ht).1]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · simp [(dirichletGreenKernel_boundary_zero ht).2]
      · let j₀ : interiorJumpIndices T :=
          ⟨piecewiseArgInt s, piecewiseArgInt_mem_interiorJumpIndices ⟨hs1, hs2⟩⟩
        rw [Finset.sum_eq_single j₀ (fun j _ hij ↦ by
            simp [show piecewiseArgInt s ≠ j.1 from fun h ↦ hij (Subtype.ext h.symm)])
            fun hnot ↦ absurd (Finset.mem_univ j₀) hnot]
        simp [j₀, piecewiseArg_def]
  rw [hcongr, intervalIntegral_sum Finset.univ _ fun j _ ↦ (intervalIntegrable_ite_piecewiseArgInt
    ((dirichletGreenKernel_continuous T).comp (continuous_const.prodMk continuous_id))
    j.1 (-T) T).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const (u (j.1 : ℝ)) _

/-- Finite-dimensional reduction: for `T > 0` and `M ≠ 0`, `M` is a Dirichlet eigenvalue of
`(zsinxelo)` iff `M⁻¹` is an eigenvalue of `dirichletIntCLM T`. -/
theorem isDirichletEigenPiecewise_iff_intCLM_eigen {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0) :
    IsDirichletEigenPiecewise T M ↔
      ∃ w : interiorJumpIndices T → ℝ, w ≠ 0 ∧ dirichletIntCLM T w = M⁻¹ • w := by
  rw [isDirichletEigenPiecewise_iff_integral_eq hT]
  constructor
  · rintro ⟨u, -, ⟨t₀, ht₀, hut₀⟩, hu_eq⟩
    refine ⟨fun j ↦ u (j.1 : ℝ), fun hw0 ↦ hut₀ (by
      have hu0 := hu_eq t₀ ht₀
      rwa [integral_green_piecewise_eq hT u ht₀, Finset.sum_eq_zero fun j _ ↦ by
        simp [congrFun hw0 j], mul_zero] at hu0), funext fun i ↦ ?_⟩
    have hiI := mem_interiorJumpIndices_iff.mp i.2
    have hui := hu_eq (i.1 : ℝ) (mem_symInterval_iff.mpr ⟨hiI.1.le, hiI.2.le⟩)
    rw [integral_green_piecewise_eq hT u (mem_symInterval_iff.mpr ⟨hiI.1.le, hiI.2.le⟩)] at hui
    have hmul : u (i.1 : ℝ) = M * dirichletIntCLM T (fun j ↦ u (j.1 : ℝ)) i := by
      simpa only [dirichletIntCLM_apply, dirichletIntMatrix_def] using hui
    change dirichletIntCLM T (fun j ↦ u (j.1 : ℝ)) i = M⁻¹ * u (i.1 : ℝ)
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]
  · rintro ⟨w, hw_ne, hMw⟩
    let u : ℝ → ℝ := fun t ↦ M * ∑ j : interiorJumpIndices T,
      (∫ s in (-T)..T, dirichletGreenKernel T t s *
        (if piecewiseArgInt s = j.1 then (1 : ℝ) else 0)) * w j
    have hu_cont : Continuous u := continuous_const.mul (continuous_finset_sum _ fun j _ ↦
      (continuous_integral_greenKernel_mul hT (C := 1)
        (Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton j.1))
          measurable_const measurable_const) fun s _ ↦ by split_ifs <;> norm_num).mul
        continuous_const)
    have hu_at : ∀ i : interiorJumpIndices T, u (i.1 : ℝ) = w i := fun i ↦ by
      have hrow := congrFun hMw i
      change dirichletIntCLM T w i = M⁻¹ * w i at hrow; rw [dirichletIntCLM_apply] at hrow
      have hu' : u (i.1 : ℝ) = M * ∑ j : interiorJumpIndices T, dirichletIntMatrix T i j * w j :=
        by simp only [u, dirichletIntMatrix_def, mul_ite, mul_one, mul_zero]
      rw [hu', hrow, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : interiorJumpIndices T, w i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    have hiI := mem_interiorJumpIndices_iff.mp i₀.2
    refine ⟨u, hu_cont.continuousOn,
      ⟨(i₀.1 : ℝ), mem_symInterval_iff.mpr ⟨hiI.1.le, hiI.2.le⟩, by rwa [hu_at i₀]⟩, fun t ht ↦ ?_⟩
    rw [integral_green_piecewise_eq hT u ht]
    refine congrArg (M * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [hu_at j, mul_ite, mul_one, mul_zero]

/-- The first positive Dirichlet eigenvalue `λ^T = 1 / ρ(M_T^\circ)` of `(zsinxelo)`. -/
def firstPiecewiseEigen (T : ℝ) : ℝ := (gelfandRadius (dirichletIntCLM T))⁻¹

theorem firstPiecewiseEigen_def (T : ℝ) :
    firstPiecewiseEigen T = (gelfandRadius (dirichletIntCLM T))⁻¹ := by rw [firstPiecewiseEigen]

theorem firstPiecewiseEigen_pos {T : ℝ} (hT : 0 < T) : 0 < firstPiecewiseEigen T := by
  have _ : Nonempty (interiorJumpIndices T) := ⟨⟨0, zero_mem_interiorJumpIndices hT⟩⟩
  have _ : Nontrivial (interiorJumpIndices T → ℝ) := Function.nontrivial
  rw [firstPiecewiseEigen_def]
  exact inv_pos.mpr (ContinuousLinearMap.gelfandRadius_pos_of_isStronglyPositiveOp
    (intNonnegCone_isSolidCone hT) (dirichletIntCLM_isStronglyPositive hT))

theorem isDirichletEigenPiecewise_firstPiecewiseEigen {T : ℝ} (hT : 0 < T) :
    IsDirichletEigenPiecewise T (firstPiecewiseEigen T) := by
  have _ : Nonempty (interiorJumpIndices T) := ⟨⟨0, zero_mem_interiorJumpIndices hT⟩⟩
  have _ : Nontrivial (interiorJumpIndices T → ℝ) := Function.nontrivial
  obtain ⟨_, ⟨w, hw_int, hTw, -⟩, -⟩ := ContinuousLinearMap.kreinRutman_stronglyPositive
    (intNonnegCone_isSolidCone hT) (dirichletIntCLM_isCompact T)
    (dirichletIntCLM_isStronglyPositive hT)
  rw [isDirichletEigenPiecewise_iff_intCLM_eigen hT (firstPiecewiseEigen_pos hT).ne']
  exact ⟨w, fun hw0 ↦ (intNonnegCone_isSolidCone hT).isProperConvexCone.zero_notMem_interior
    (hw0 ▸ hw_int), by rwa [firstPiecewiseEigen_def, inv_inv]⟩

theorem firstPiecewiseEigen_le_of_isDirichletEigenPiecewise {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (heig : IsDirichletEigenPiecewise T M) : firstPiecewiseEigen T ≤ M := by
  obtain ⟨w, hw_ne, hTw⟩ := (isDirichletEigenPiecewise_iff_intCLM_eigen hT hM.ne').mp heig
  have hnorm_le := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify
    (fun h0 ↦ hw_ne (by simpa using congrArg TauCeti.Complexification.re h0))
    (show (dirichletIntCLM T).complexify (TauCeti.Complexification.ofReal w) =
      ((M⁻¹ : ℝ) : ℂ) • TauCeti.Complexification.ofReal w by
        rw [ContinuousLinearMap.complexify_ofReal, hTw]; ext <;> simp)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)] at hnorm_le
  rw [firstPiecewiseEigen_def]; simpa using inv_anti₀ (inv_pos.mpr hM) hnorm_le

/-- Strict monotonicity proposition (`L1215–1224`): for `0 < T₁ < T₂`, the first positive
Dirichlet eigenvalue satisfies `λ^{T₂} < λ^{T₁}`. -/
theorem firstPiecewiseEigen_strictAnti {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    firstPiecewiseEigen T₂ < firstPiecewiseEigen T₁ := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hsub : interiorJumpIndices T₁ ⊆ interiorJumpIndices T₂ := interiorJumpIndices_mono hT.le
  let E₁ := interiorJumpIndices T₁ → ℝ; let E₂ := interiorJumpIndices T₂ → ℝ
  let rest : E₂ →L[ℝ] E₁ := LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ w ⟨j.1, hsub j.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pad : E₁ →L[ℝ] E₂ := LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if hi : i.1 ∈ interiorJumpIndices T₁ then v ⟨i.1, hi⟩ else 0
      map_add' := fun u v ↦ by
        ext i; rw [Pi.add_apply]; split_ifs with hi
        exacts [Pi.add_apply u v ⟨i.1, hi⟩, (add_zero 0).symm]
      map_smul' := fun c v ↦ by
        ext i; rw [Pi.smul_apply]; split_ifs with hi
        exacts [Pi.smul_apply c v ⟨i.1, hi⟩, (smul_zero c).symm] }
  let K₁_ext : E₂ →L[ℝ] E₂ := pad.comp ((dirichletIntCLM T₁).comp rest)
  have hrest_pad : ∀ v : E₁, rest (pad v) = v := fun v ↦ by
    ext j; change (if hi : j.1 ∈ interiorJumpIndices T₁ then v ⟨j.1, hi⟩ else 0) = v j
    exact dite_eq_left j.2
  have hpad_le : ∀ v : E₁, ‖pad v‖ ≤ ‖v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ by
      change ‖if hi : i.1 ∈ interiorJumpIndices T₁ then v ⟨i.1, hi⟩ else 0‖ ≤ ‖v‖
      split_ifs; exacts [norm_le_pi_norm v _, (by simp [norm_nonneg v])]
  have hrest_le : ∀ w : E₂, ‖rest w‖ ≤ ‖w‖ := fun w ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ norm_le_pi_norm w ⟨j.1, hsub j.2⟩
  have hpow_ext : ∀ n : ℕ, 1 ≤ n →
      K₁_ext ^ n = pad.comp (((dirichletIntCLM T₁) ^ n).comp rest) :=
    Nat.le_induction (by simp [K₁_ext]) fun k _ ih ↦ by
      ext w; rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, K₁_ext, hrest_pad]
  have hnorm_eq : ∀ n : ℕ, 1 ≤ n → ‖K₁_ext ^ n‖ = ‖(dirichletIntCLM T₁) ^ n‖ := fun n hn ↦
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      rw [hpow_ext n hn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact (hpad_le _).trans (((dirichletIntCLM T₁ ^ n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hrest_le w) (norm_nonneg _))))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        have hrv : (dirichletIntCLM T₁ ^ n) v = rest ((K₁_ext ^ n) (pad v)) := by
          rw [hpow_ext n hn]; simp [hrest_pad]
        rw [hrv]; exact (hrest_le _).trans (((K₁_ext ^ n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hpad_le v) (norm_nonneg _))))
  have hgr_eq : gelfandRadius K₁_ext = gelfandRadius (dirichletIntCLM T₁) :=
    tendsto_nhds_unique (tendsto_gelfandRadius K₁_ext)
      ((tendsto_gelfandRadius (dirichletIntCLM T₁)).congr'
        (by filter_upwards [eventually_ge_atTop 1] with n hn; rw [hnorm_eq n hn]))
  have hr₁_pos : 0 < gelfandRadius K₁_ext := by
    rw [hgr_eq, ← inv_inv (gelfandRadius (dirichletIntCLM T₁)), ← firstPiecewiseEigen_def]
    exact inv_pos.mpr (firstPiecewiseEigen_pos hT₁)
  have hK₁_maps : MapsTo K₁_ext (intNonnegCone T₂) (intNonnegCone T₂) := fun w hw i ↦ by
    change (if hi : i.1 ∈ interiorJumpIndices T₁ then
      dirichletIntCLM T₁ (rest w) ⟨i.1, hi⟩ else 0) ≥ 0
    split_ifs with hi
    · rw [dirichletIntCLM_apply]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (dirichletIntMatrix_pos hT₁ ⟨i.1, hi⟩ j).le (hw ⟨j.1, hsub j.2⟩)
    · exact le_rfl
  have hK_le : MapsTo (dirichletIntCLM T₂ - K₁_ext) (intNonnegCone T₂) (intNonnegCone T₂) :=
    fun w hw i ↦ by
    rw [sub_apply, Pi.sub_apply, sub_nonneg]
    change (if hi : i.1 ∈ interiorJumpIndices T₁ then
      dirichletIntCLM T₁ (rest w) ⟨i.1, hi⟩ else 0) ≤ dirichletIntCLM T₂ w i
    split_ifs with hi
    · rw [dirichletIntCLM_apply, dirichletIntCLM_apply]
      let emb : interiorJumpIndices T₁ ↪ interiorJumpIndices T₂ :=
        ⟨fun j ↦ ⟨j.1, hsub j.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : _ ↦ x.1) h)⟩
      calc ∑ j : interiorJumpIndices T₁,
            dirichletIntMatrix T₁ ⟨i.1, hi⟩ j * w ⟨j.1, hsub j.2⟩
          ≤ ∑ j : interiorJumpIndices T₁, dirichletIntMatrix T₂ i (emb j) * w (emb j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (dirichletIntMatrix_strictMono_T hT₁ hT ⟨i.1, hi⟩ j).le (hw _)
        _ = ∑ j ∈ Finset.univ.map emb, dirichletIntMatrix T₂ i j * w j :=
            (Finset.sum_map Finset.univ emb fun j ↦ dirichletIntMatrix T₂ i j * w j).symm
        _ ≤ ∑ j : interiorJumpIndices T₂, dirichletIntMatrix T₂ i j * w j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun j _ _ ↦ mul_nonneg (dirichletIntMatrix_pos hT₂ i j).le (hw j)
    · rw [dirichletIntCLM_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (dirichletIntMatrix_pos hT₂ i j).le (hw j)
  have hne : dirichletIntCLM T₂ ≠ K₁_ext := fun heq ↦ by
    let i₀₁ : interiorJumpIndices T₁ := ⟨0, zero_mem_interiorJumpIndices hT₁⟩
    let i₀₂ : interiorJumpIndices T₂ := ⟨0, zero_mem_interiorJumpIndices hT₂⟩
    let e₀ : E₂ := fun j ↦ if j.1 = 0 then 1 else 0
    have hval := congrArg (fun L : E₂ →L[ℝ] E₂ ↦ L e₀ i₀₂) heq
    change dirichletIntCLM T₂ e₀ i₀₂ = (if hi : i₀₂.1 ∈ interiorJumpIndices T₁ then
      dirichletIntCLM T₁ (rest e₀) ⟨i₀₂.1, hi⟩ else 0) at hval
    rw [dite_eq_left i₀₁.2, dirichletIntCLM_apply, dirichletIntCLM_apply,
      Finset.sum_eq_single i₀₂ (fun j _ hij ↦ by
        change dirichletIntMatrix T₂ i₀₂ j * (if j.1 = 0 then 1 else 0) = 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hij, mul_zero]) (by simp),
      Finset.sum_eq_single i₀₁ (fun j _ hij ↦ by
        change dirichletIntMatrix T₁ ⟨i₀₂.1, _⟩ j * (if j.1 = 0 then 1 else 0) = 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hij, mul_zero]) (by simp)] at hval
    change dirichletIntMatrix T₂ i₀₂ i₀₂ * 1 = dirichletIntMatrix T₁ i₀₁ i₀₁ * 1 at hval
    rw [mul_one, mul_one] at hval
    exact (dirichletIntMatrix_strictMono_T hT₁ hT i₀₁ i₀₁).ne' hval
  have hgr_lt : gelfandRadius K₁_ext < gelfandRadius (dirichletIntCLM T₂) := by
    have _ : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
    exact ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact
      (intNonnegCone_isSolidCone hT₂).isTotalCone (isCompactOperator_of_locallyCompactSpace_dom _)
      (dirichletIntCLM_isCompact T₂) hK₁_maps
      ((dirichletIntCLM_isStronglyPositive hT₂).isSemiNonSupportingOp
        (intNonnegCone_isSolidCone hT₂)) hK_le hne hr₁_pos
  rw [hgr_eq] at hgr_lt; rw [firstPiecewiseEigen_def, firstPiecewiseEigen_def]
  exact inv_strictAnti₀ (hgr_eq ▸ hr₁_pos) hgr_lt

end Papers.arxiv_2601_13291
