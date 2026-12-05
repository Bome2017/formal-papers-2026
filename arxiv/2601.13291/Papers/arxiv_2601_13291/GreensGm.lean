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

public import Papers.arxiv_2601_13291.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries and Green's Function $G_m$ for the Reflection Problem

Formalizes Sections 3 and 4.1 (up to Proposition `\ref{propg}` and Remarks `\eqref{vint}`) of
Cabada–Cambeses-Franco (`arXiv:2601.13291v1`):

* Reflection involutions on symmetric intervals `[-T, T]` and on `ℝ`.
* Properties of the piecewise-constant truncation `[t]` (`piecewiseArgInt`, `piecewiseArg`),
  measurable partition of `[-T, T]` into cells `piecewiseCell T j`, and `LambdaSpace`/`Omega2Space`
  embeddings.
* Symmetry, explicit formulas, global smooth-plus-kink decomposition, and all 11 properties of
  the Green's function `greensGm` ($G_m$).
* Existence, uniqueness, Green's kernel characterization, integral identity `\eqref{vint}`, and
  `m = 0` non-uniqueness for the reflection problem `(simp1)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Involutions, piecewise-constant argument `[t]`, and function spaces -/

/-- Reflection `t ↦ -t` is an involution on `[-T, T]` for `T > 0`. -/
theorem involution_neg_on_symInterval {T : ℝ} (hT : 0 < T) :
    IsInvolutionOn (symInterval T) (fun t ↦ -t) := by
  rw [isInvolutionOn_iff, symInterval_def]
  refine ⟨⟨-T, ⟨le_of_eq rfl, by linarith⟩, T, ⟨by linarith, le_of_eq rfl⟩, by linarith⟩,
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, fun x _ ↦ neg_neg x⟩
  intro hEq
  have hTmem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have := hEq hTmem
  dsimp only [id_eq] at this
  linarith

/-- Reflection `t ↦ -t` is a strong involution on `ℝ`. -/
theorem strongInvolution_neg : IsStrongInvolution (fun t ↦ -t) := by
  rw [isStrongInvolution_iff, isInvolutionOn_iff]
  refine ⟨⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩, fun _ _ ↦ mem_univ _, ?_,
    fun x _ ↦ neg_neg x⟩
  intro hEq
  have := hEq (mem_univ (1 : ℝ))
  dsimp only [id_eq] at this
  linarith

/-- On `[0, ∞)`, `piecewiseArgInt t` equals `⌊t⌋`. -/
theorem piecewiseArgInt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : piecewiseArgInt t = ⌊t⌋ := by
  rw [piecewiseArgInt_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- On `(-∞, 0]`, `piecewiseArgInt t` equals `-⌊-t⌋`. -/
theorem piecewiseArgInt_of_nonpos {t : ℝ} (ht : t ≤ 0) : piecewiseArgInt t = -⌊-t⌋ := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · rw [piecewiseArgInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

/-- On `[n, n + 1)` for `n : ℕ`, `piecewiseArgInt t = n`. -/
theorem piecewiseArgInt_Ico {n : ℕ} {t : ℝ} (ht1 : (n : ℝ) ≤ t) (ht2 : t < (n : ℝ) + 1) :
    piecewiseArgInt t = (n : ℤ) := by
  have h0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht1
  rw [piecewiseArgInt_of_nonneg h0, Int.floor_eq_iff]
  exact ⟨by simpa using ht1, by simpa using ht2⟩

/-- On `(-n - 1, -n]` for `n : ℕ`, `piecewiseArgInt t = -n`. -/
theorem piecewiseArgInt_Ioc {n : ℕ} {t : ℝ} (ht1 : -(n : ℝ) - 1 < t) (ht2 : t ≤ -(n : ℝ)) :
    piecewiseArgInt t = -(n : ℤ) := by
  have h0 : t ≤ 0 := le_trans ht2 (neg_nonpos.mpr (Nat.cast_nonneg n))
  rw [piecewiseArgInt_of_nonpos h0]
  congr 1
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- On `(-1, 1)`, `piecewiseArgInt t = 0`. -/
theorem piecewiseArgInt_abs_lt_one {t : ℝ} (ht : |t| < 1) : piecewiseArgInt t = 0 := by
  rw [abs_lt] at ht
  rcases le_total 0 t with h0 | h0
  · exact piecewiseArgInt_Ico (n := 0) (by simpa using h0) (by simpa using ht.2)
  · simpa using piecewiseArgInt_Ioc (n := 0) (by linarith) (by simpa using h0)

/-- On `(-1, 1)`, `piecewiseArg t = 0`. -/
theorem piecewiseArg_Ioo_neg_one_one {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    piecewiseArg t = 0 := by
  rw [piecewiseArg_def, piecewiseArgInt_abs_lt_one (abs_lt.mpr ht), Int.cast_zero]

/-- For `T ≥ 0`, `piecewiseArg` maps `[-T, T]` into `[-T, T]`. -/
theorem piecewiseArg_mem_symInterval {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ symInterval T) :
    piecewiseArg t ∈ symInterval T := by
  rw [mem_symInterval_iff] at ht ⊢
  rw [piecewiseArg_def]
  rcases le_total 0 t with h0 | h0
  · rw [piecewiseArgInt_of_nonneg h0]
    have hfl : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
    exact ⟨by linarith, le_trans (Int.floor_le t) ht.2⟩
  · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg]
    have hfl : (0 : ℝ) ≤ (⌊-t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
    have hle : (⌊-t⌋ : ℝ) ≤ -t := Int.floor_le (-t)
    exact ⟨by linarith, by linarith⟩

/-- `piecewiseArgInt` is measurable. -/
theorem measurable_piecewiseArgInt : Measurable piecewiseArgInt := by
  have h : piecewiseArgInt = fun t ↦ if 0 ≤ t then ⌊t⌋ else -⌊-t⌋ := funext piecewiseArgInt_def
  rw [h]
  exact Measurable.ite measurableSet_Ici Int.measurable_floor
    ((Int.measurable_floor (R := ℝ)).comp measurable_neg).neg

/-- `piecewiseArg` is measurable. -/
theorem measurable_piecewiseArg : Measurable piecewiseArg := by
  have h : piecewiseArg = fun t ↦ (piecewiseArgInt t : ℝ) := funext piecewiseArg_def
  rw [h]
  exact (measurable_of_countable (fun j : ℤ ↦ (j : ℝ))).comp measurable_piecewiseArgInt

/-- For `t ∈ [-T, T]`, `piecewiseArgInt t ∈ jumpIndices T`. -/
theorem piecewiseArgInt_mem_jumpIndices {T t : ℝ} (ht : t ∈ symInterval T) :
    piecewiseArgInt t ∈ jumpIndices T := by
  rw [mem_symInterval_iff] at ht
  rw [mem_jumpIndices_iff]
  have hT : 0 ≤ T := by linarith
  rcases le_total 0 t with h0 | h0
  · rw [piecewiseArgInt_of_nonneg h0]
    have hfl0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr h0
    have hflT : ⌊t⌋ ≤ ⌊T⌋ := Int.floor_mono ht.2
    have hflT0 : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT
    exact ⟨by linarith, hflT⟩
  · rw [piecewiseArgInt_of_nonpos h0]
    have hfl0 : 0 ≤ ⌊-t⌋ := Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
    have hflT : ⌊-t⌋ ≤ ⌊T⌋ := Int.floor_mono (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Every `piecewiseCell T j` is measurable. -/
theorem measurableSet_piecewiseCell (T : ℝ) (j : ℤ) : MeasurableSet (piecewiseCell T j) := by
  rw [piecewiseCell_def, symInterval_def]
  exact measurableSet_Icc.inter (measurable_piecewiseArgInt (measurableSet_singleton j))

/-- The cells `piecewiseCell T j` (`j ∈ jumpIndices T`) cover `[-T, T]`. -/
theorem iUnion_piecewiseCell (T : ℝ) :
    (⋃ j ∈ jumpIndices T, piecewiseCell T j) = symInterval T := by
  ext r
  simp only [mem_iUnion, mem_piecewiseCell_iff, exists_prop]
  constructor
  · rintro ⟨j, _, hr, _⟩; exact hr
  · intro hr
    exact ⟨piecewiseArgInt r, piecewiseArgInt_mem_jumpIndices hr, hr, rfl⟩

/-- Distinct cells `piecewiseCell T j` are pairwise disjoint. -/
theorem pairwiseDisjoint_piecewiseCell (T : ℝ) :
    (jumpIndices T : Set ℤ).PairwiseDisjoint (piecewiseCell T) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro r hri hrj
  rw [mem_piecewiseCell_iff] at hri hrj
  exact hij (hri.2.symm.trans hrj.2)

/-- For any function `v : ℝ → ℝ`, `t ↦ v (piecewiseArg t)` is integrable on `[-T, T]`. -/
theorem integrableOn_comp_piecewiseArg (T : ℝ) (v : ℝ → ℝ) :
    IntegrableOn (fun t ↦ v (piecewiseArg t)) (symInterval T) := by
  have hmeas : Measurable (fun t ↦ v (piecewiseArg t)) := by
    have h : (fun t ↦ v (piecewiseArg t)) = fun t ↦ v (piecewiseArgInt t : ℝ) := by
      ext t; rw [piecewiseArg_def]
    rw [h]
    exact (measurable_of_countable (fun j : ℤ ↦ v (j : ℝ))).comp measurable_piecewiseArgInt
  let C : ℝ := ∑ j ∈ jumpIndices T, ‖v (j : ℝ)‖
  rw [symInterval_def]
  refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hmem : piecewiseArgInt t ∈ jumpIndices T :=
    piecewiseArgInt_mem_jumpIndices (by rwa [mem_symInterval_iff])
  rw [piecewiseArg_def]
  exact Finset.single_le_sum (f := fun j : ℤ ↦ ‖v (j : ℝ)‖)
    (fun _ _ ↦ norm_nonneg _) hmem

/-- Every function continuous on `[-T, T]` belongs to `LambdaSpace T`. -/
theorem continuousOn_symInterval_mem_lambdaSpace {T : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (symInterval T)) : v ∈ LambdaSpace T := by
  rw [lambdaSpace_def, Set.mem_ofPred_eq]
  refine ⟨fun t ht _ ↦ hv t ht, ?_, ?_⟩
  · intro k hk _ hTk
    have hkT : (k : ℝ) ≤ T := by
      rw [mem_jumpIndices_iff] at hk
      exact le_trans (Int.cast_le.mpr hk.2) (Int.floor_le T)
    have hmem : (k : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨hTk.le, hkT⟩
    refine ⟨v k, (hv (k : ℝ) hmem).tendsto.mono_left ?_⟩
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    refine ⟨Ioi (-T), isOpen_Ioi, hTk, ?_⟩
    intro x hx
    exact mem_symInterval_iff.mpr ⟨hx.1.le, le_trans hx.2.le hkT⟩
  · intro k hk _ hkT
    have hTk : -T ≤ (k : ℝ) := by
      rw [mem_jumpIndices_iff] at hk
      have h0 : 0 ≤ T := by
        have : 0 ≤ ⌊T⌋ := by linarith [hk.1, hk.2]
        by_contra hlt
        push Not at hlt
        have : ⌊T⌋ < 0 := Int.floor_lt.mpr (by simpa using hlt)
        linarith
      have h1 : -(⌊T⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith [Int.floor_le T]
    have hmem : (k : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨hTk, hkT.le⟩
    refine (hv (k : ℝ) hmem).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, hkT, ?_⟩
    intro x hx
    exact mem_symInterval_iff.mpr ⟨le_trans hTk hx.2.le, hx.1.le⟩

/-- Every function in `Omega2Space T` belongs to `W^{2,1}([-T, T])`. -/
theorem omega2Space_subset_isW21On {T : ℝ} {v : ℝ → ℝ} (hv : v ∈ Omega2Space T) :
    IsW21On T v := by
  rw [omega2Space_def, Set.mem_ofPred_eq] at hv
  exact hv.1

private lemma piecewiseArg_eq_const_near_not_int {t : ℝ} (ht : t ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ u ∈ 𝓝 t, ∀ s ∈ u, piecewiseArg s = piecewiseArg t := by
  have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ ht ⟨⌊t⌋, h⟩
  have hgt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  refine ⟨Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1), Ioo_mem_nhds hlt hgt, fun s hs ↦ ?_⟩
  rw [piecewiseArg_def, piecewiseArg_def]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have ht_le : (⌊t⌋ : ℝ) + 1 ≤ 0 := by
      have : ⌊t⌋ < 0 := Int.floor_lt.mpr (by simpa using ht0)
      have : ⌊t⌋ + 1 ≤ 0 := by omega
      exact_mod_cast this
    have hs_le : s ≤ 0 := le_trans hs.2.le ht_le
    rw [piecewiseArgInt_of_nonpos hs_le, piecewiseArgInt_of_nonpos ht0.le]
    have hfl_s : ⌊-s⌋ = -(⌊t⌋ + 1) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hs.2], by push_cast; linarith [hs.1]⟩
    have hfl_t : ⌊-t⌋ = -(⌊t⌋ + 1) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_s, hfl_t]
  · exact False.elim (ht ⟨0, by simp⟩)
  · have ht_ge : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht0.le
    have hs_ge : 0 ≤ s := le_trans ht_ge hs.1.le
    rw [piecewiseArgInt_of_nonneg hs_ge, piecewiseArgInt_of_nonneg ht0.le]
    have hfl_s : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
    rw [hfl_s]

private lemma mem_jumpPoints_of_mem_symInterval_of_int {T : ℝ} {k : ℤ}
    (hk : (k : ℝ) ∈ symInterval T) : (k : ℝ) ∈ jumpPoints T := by
  rw [jumpPoints_def]
  refine ⟨k, ?_, rfl⟩
  rw [Finset.mem_coe, mem_jumpIndices_iff]
  rw [mem_symInterval_iff] at hk
  have hkT : k ≤ ⌊T⌋ := Int.le_floor.mpr hk.2
  have hnegT : -k ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith [hk.1])
  exact ⟨by omega, hkT⟩

private lemma not_mem_jumpPoints_of_Ioo_int {T : ℝ} {a : ℤ} {r : ℝ}
    (hr : r ∈ Ioo (a : ℝ) ((a : ℝ) + 1)) : r ∉ jumpPoints T := by
  rw [jumpPoints_def]
  rintro ⟨j, _, hjr⟩
  dsimp only at hjr
  have h1 : a < j := by exact_mod_cast hjr ▸ hr.1
  have h2 : j < a + 1 := by exact_mod_cast hjr ▸ hr.2
  omega

private lemma piecewiseArg_eq_of_Ioo_nonneg {a : ℤ} (ha : 0 ≤ a) {r : ℝ}
    (hr : r ∈ Ioo (a : ℝ) ((a : ℝ) + 1)) : piecewiseArg r = (a : ℝ) := by
  rw [piecewiseArg_def]
  let n : ℕ := a.natAbs
  have hn : (n : ℤ) = a := Int.natAbs_of_nonneg ha
  have hnR : (n : ℝ) = (a : ℝ) := by exact_mod_cast hn
  have hpi : piecewiseArgInt r = (n : ℤ) :=
    piecewiseArgInt_Ico (n := n) (by linarith [hr.1, hnR]) (by linarith [hr.2, hnR])
  rw [hpi, hn]

private lemma piecewiseArg_eq_of_Ioo_neg {a : ℤ} (ha : a < 0) {r : ℝ}
    (hr : r ∈ Ioo (a : ℝ) ((a : ℝ) + 1)) : piecewiseArg r = (a : ℝ) + 1 := by
  rw [piecewiseArg_def]
  let n : ℕ := (-(a + 1)).natAbs
  have hn : (n : ℤ) = -(a + 1) := Int.natAbs_of_nonneg (by omega)
  have hnR : (n : ℝ) = -((a : ℝ) + 1) := by exact_mod_cast hn
  have hpi : piecewiseArgInt r = -(n : ℤ) :=
    piecewiseArgInt_Ioc (n := n) (by linarith [hr.1, hnR]) (by linarith [hr.2, hnR])
  rw [hpi, show (-(n : ℤ) : ℤ) = a + 1 by omega]
  push_cast; rfl

/-- Every `W^{2,1}` solution of `(tot1)` with `σ ∈ Λ` is a solution in `Ω²`. -/
theorem isLinearBVP1Sol_of_isLinearSolW21_of_lambdaSpace {T m M : ℝ} {σ v : ℝ → ℝ}
    (hsol : IsLinearSolW21 T m M σ v) (hσ : σ ∈ LambdaSpace T) :
    IsLinearBVP1Sol T m M σ v := by
  classical
  rw [isLinearSolW21_iff] at hsol
  rcases hsol with ⟨hvW21, hae, hbc1, hbc2⟩
  rw [isLinearBVP1Sol_def]
  refine ⟨?_, hae, hbc1, hbc2⟩
  rw [omega2Space_def, Set.mem_ofPred_eq]
  refine ⟨hvW21, ?_⟩
  let argMod : ℝ → ℝ := fun t ↦ if t ∈ jumpPoints T ∧ t < 0 then t + 1 else piecewiseArg t
  let g : ℝ → ℝ := fun t ↦ σ t - m * v (-t) - M * v (argMod t)
  refine ⟨g, ?_, ?_⟩
  · rw [lambdaSpace_def, Set.mem_ofPred_eq]
    have hvCont : ContinuousOn v (symInterval T) := by
      rw [isW21On_iff] at hvW21
      exact hvW21.1.continuousOn
    have hvNegCont : ContinuousOn (fun t ↦ v (-t)) (symInterval T) := by
      refine hvCont.comp continuous_neg.continuousOn ?_
      intro t ht
      rw [mem_symInterval_iff] at ht ⊢
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hnot
      rw [lambdaSpace_def, Set.mem_ofPred_eq] at hσ
      have hσt := hσ.1 t ht hnot
      have hvnt := hvNegCont t ht
      have hargCont : ContinuousWithinAt (fun r ↦ v (argMod r)) (symInterval T) t := by
        rcases eq_or_ne t 0 with rfl | ht0
        · have hcon : (fun r ↦ v (argMod r)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ v 0 := by
            filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < 1)]
              with r hr
            dsimp only [argMod]
            have hnot_jump : ¬ (r ∈ jumpPoints T ∧ r < 0) := by
              rw [jumpPoints_def]
              rintro ⟨⟨k, _, hkr⟩, hk0⟩
              dsimp only at hkr
              have h1 : (-1 : ℤ) < k := by exact_mod_cast hkr ▸ hr.1
              have h2 : k < 0 := by exact_mod_cast hkr ▸ hk0
              omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_jump),
              piecewiseArg_Ioo_neg_one_one hr]
          exact ((continuousAt_const (y := v 0)).congr hcon.symm).continuousWithinAt
        · have ht_not_int : t ∉ Set.range (Int.cast : ℤ → ℝ) := by
            rintro ⟨k, rfl⟩
            exact hnot ⟨mem_jumpPoints_of_mem_symInterval_of_int ht, by simpa using ht0⟩
          obtain ⟨u, hu, hconst⟩ := piecewiseArg_eq_const_near_not_int ht_not_int
          have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ ht_not_int ⟨⌊t⌋, h⟩
          have hgt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
          have hself : ¬ (t ∈ jumpPoints T ∧ t < 0) := by
            rw [jumpPoints_def]
            rintro ⟨⟨k, _, rfl⟩, _⟩
            exact ht_not_int ⟨k, rfl⟩
          have hcon : (fun r ↦ v (argMod r)) =ᶠ[𝓝 t] fun _ ↦ v (argMod t) := by
            filter_upwards [hu, Ioo_mem_nhds hlt hgt] with r hru hrIoo
            dsimp only [argMod]
            have hnot_j : ¬ (r ∈ jumpPoints T ∧ r < 0) :=
              fun h ↦ not_mem_jumpPoints_of_Ioo_int hrIoo h.1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_j),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hself), hconst r hru]
          exact ((continuousAt_const (y := v (argMod t))).congr hcon.symm).continuousWithinAt
      exact ((hσt.sub (continuousWithinAt_const.mul hvnt)).sub
        (continuousWithinAt_const.mul hargCont))
    · intro k hk hk0 hTk
      rw [lambdaSpace_def, Set.mem_ofPred_eq] at hσ
      obtain ⟨lσ, hlσ⟩ := hσ.2.1 k hk hk0 hTk
      have hkT : (k : ℝ) ≤ T := by
        rw [mem_jumpIndices_iff] at hk
        exact le_trans (Int.cast_le.mpr hk.2) (Int.floor_le T)
      have hneg_mem : -(k : ℝ) ∈ symInterval T :=
        mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
      have hvn_lim : Tendsto (fun t ↦ v (-t)) (𝓝[<] (k : ℝ)) (𝓝 (v (-k))) := by
        refine (hvCont (-k) hneg_mem).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨continuous_neg.continuousWithinAt, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hTk] with r hr
        exact mem_symInterval_iff.mpr ⟨by linarith [hr.2, hkT], by linarith [hr.1]⟩
      have harg_lim : ∃ c : ℝ, Tendsto (fun t ↦ v (argMod t)) (𝓝[<] (k : ℝ)) (𝓝 c) := by
        rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
        · refine ⟨v (k : ℝ), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < k)] with r hr
          have hr' : r ∈ Ioo ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) := by
            push_cast; exact ⟨hr.1, by linarith [hr.2]⟩
          dsimp only [argMod]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_mem_jumpPoints_of_Ioo_int hr')),
            piecewiseArg_eq_of_Ioo_neg (by omega) hr']
          push_cast; ring_nf
        · refine ⟨v ((k : ℝ) - 1), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < k)] with r hr
          have hr' : r ∈ Ioo ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) := by
            push_cast; exact ⟨hr.1, by linarith [hr.2]⟩
          dsimp only [argMod]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_mem_jumpPoints_of_Ioo_int hr')),
            piecewiseArg_eq_of_Ioo_nonneg (by omega) hr']
          push_cast; rfl
      obtain ⟨c, hc⟩ := harg_lim
      exact ⟨lσ - m * v (-k) - M * c,
        ((hlσ.sub (tendsto_const_nhds.mul hvn_lim)).sub (tendsto_const_nhds.mul hc))⟩
    · intro k hk hk0 hkT
      rw [lambdaSpace_def, Set.mem_ofPred_eq] at hσ
      have hrσ := hσ.2.2 k hk hk0 hkT
      have hTk : -T ≤ (k : ℝ) := by
        rw [mem_jumpIndices_iff] at hk
        have h0 : 0 ≤ T := by
          have : 0 ≤ ⌊T⌋ := by linarith [hk.1, hk.2]
          by_contra hlt
          push Not at hlt
          have : ⌊T⌋ < 0 := Int.floor_lt.mpr (by simpa using hlt)
          linarith
        have h1 : -(⌊T⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith [Int.floor_le T]
      have hneg_mem : -(k : ℝ) ∈ symInterval T :=
        mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
      have hvn_lim : Tendsto (fun t ↦ v (-t)) (𝓝[>] (k : ℝ)) (𝓝 (v (-k))) := by
        refine (hvCont (-k) hneg_mem).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨continuous_neg.continuousWithinAt, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hkT] with r hr
        exact mem_symInterval_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have harg_lim : Tendsto (fun t ↦ v (argMod t)) (𝓝[>] (k : ℝ)) (𝓝 (v (argMod k))) := by
        rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
        · have hkjump : (k : ℝ) ∈ jumpPoints T := by
            rw [jumpPoints_def]; exact ⟨k, hk, rfl⟩
          have hklt0 : (k : ℝ) < 0 := by exact_mod_cast hkneg
          have hval : argMod k = (k : ℝ) + 1 := by
            dsimp only [argMod]
            exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hkjump, hklt0⟩ h
          rw [hval]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < (k : ℝ) + 1)] with r hr
          dsimp only [argMod]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_mem_jumpPoints_of_Ioo_int hr)),
            piecewiseArg_eq_of_Ioo_neg hkneg hr]
        · have hk_nlt : ¬ ((k : ℝ) ∈ jumpPoints T ∧ (k : ℝ) < 0) := by
            rintro ⟨_, hlt⟩
            have : k < 0 := by exact_mod_cast hlt
            omega
          have hval : argMod k = (k : ℝ) := by
            dsimp only [argMod]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_nlt), piecewiseArg_def]
            let n : ℕ := k.natAbs
            have hn : (n : ℤ) = k := Int.natAbs_of_nonneg (by omega)
            have hnR : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn
            have hpi : piecewiseArgInt (k : ℝ) = (n : ℤ) :=
              piecewiseArgInt_Ico (n := n) (by linarith [hnR]) (by linarith [hnR])
            rw [hpi, hn]
          rw [hval]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < (k : ℝ) + 1)] with r hr
          dsimp only [argMod]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_mem_jumpPoints_of_Ioo_int hr)),
            piecewiseArg_eq_of_Ioo_nonneg (by omega) hr]
      exact ((hrσ.sub (tendsto_const_nhds.mul hvn_lim)).sub (tendsto_const_nhds.mul harg_lim))
  · have hzero : (volume.restrict (symInterval T)) (jumpPoints T) = 0 := by
      rw [jumpPoints_def]
      exact ((Finset.finite_toSet (jumpIndices T)).image _).measure_zero
        (volume.restrict (symInterval T))
    have hnotmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∉ jumpPoints T := by
      rw [ae_iff]
      have : {a | ¬ a ∉ jumpPoints T} = jumpPoints T := by ext a; simp
      rwa [this]
    filter_upwards [hae, hnotmem] with t ht htj
    have : argMod t = piecewiseArg t := by
      dsimp only [argMod]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 htj
    simpa [g, this] using ht

/-- Every `W^{2,1}` solution of `(tot1)` with continuous `σ` on `[-T, T]` is a solution in `Ω²`. -/
theorem isLinearBVP1Sol_of_isLinearSolW21_of_continuousOn {T m M : ℝ} {σ v : ℝ → ℝ}
    (hsol : IsLinearSolW21 T m M σ v) (hσ : ContinuousOn σ (symInterval T)) :
    IsLinearBVP1Sol T m M σ v :=
  isLinearBVP1Sol_of_isLinearSolW21_of_lambdaSpace hsol
    (continuousOn_symInterval_mem_lambdaSpace hσ)

/-! ### Section 2: Triangle folding, non-resonance, and global structure of `G_m` -/

/-- Exact closed form of `foldTriangle` in terms of `|t + s|` and `|t - s|`. -/
theorem foldTriangle_eq_abs (t s : ℝ) :
    foldTriangle t s = ((|t + s| + |t - s|) / 2, (|t + s| - |t - s|) / 2) := by
  rw [foldTriangle_def]
  split_ifs with h1 h2 h3
  · have ha : 0 ≤ t + s := by linarith [h1.1]
    have hb : 0 ≤ t - s := by linarith [h1.2]
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    ext <;> dsimp <;> ring
  · have ha : 0 ≤ t + s := by linarith [h2.1]
    have hb : t - s ≤ 0 := by linarith [h2.2]
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    ext <;> dsimp <;> ring
  · have ha : t + s ≤ 0 := by linarith [h3.2]
    have hb : t - s ≤ 0 := by linarith [h3.1]
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    ext <;> dsimp <;> ring
  · have ha : t + s ≤ 0 := by
      by_contra hlt
      push Not at hlt
      rcases le_total s t with hst | hts
      · exact h1 ⟨by linarith, hst⟩
      · exact h2 ⟨by linarith, hts⟩
    have hb : 0 ≤ t - s := by
      by_contra hlt
      push Not at hlt
      exact h3 ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos ha, abs_of_nonneg hb]
    ext <;> dsimp <;> ring

/-- For `(u, w) = foldTriangle t s`, we have `-u ≤ w ∧ w ≤ u` (so `|w| ≤ u` and `0 ≤ u`). -/
theorem foldTriangle_fst_ge_abs_snd (t s : ℝ) :
    -(foldTriangle t s).1 ≤ (foldTriangle t s).2 ∧ (foldTriangle t s).2 ≤ (foldTriangle t s).1 := by
  rw [foldTriangle_eq_abs]
  dsimp only
  constructor <;> linarith [abs_nonneg (t + s), abs_nonneg (t - s)]

/-- Reflection symmetry `foldTriangle (-t) (-s) = foldTriangle t s`. -/
theorem foldTriangle_neg_neg (t s : ℝ) : foldTriangle (-t) (-s) = foldTriangle t s := by
  rw [foldTriangle_eq_abs, foldTriangle_eq_abs]
  have h1 : |-t + -s| = |t + s| := by rw [← neg_add, abs_neg]
  have h2 : |-t - -s| = |t - s| := by
    have : -t - -s = -(t - s) := by ring
    rw [this, abs_neg]
  rw [h1, h2]

/-- Variable symmetry `foldTriangle s t = foldTriangle t s`. -/
theorem foldTriangle_symm (t s : ℝ) : foldTriangle s t = foldTriangle t s := by
  rw [foldTriangle_eq_abs, foldTriangle_eq_abs, add_comm s t, abs_sub_comm s t]

/-- `foldTriangle` is continuous on `ℝ × ℝ`. -/
theorem continuous_foldTriangle : Continuous (fun p : ℝ × ℝ ↦ foldTriangle p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ foldTriangle p.1 p.2) =
      fun p ↦ ((|p.1 + p.2| + |p.1 - p.2|) / 2, (|p.1 + p.2| - |p.1 - p.2|) / 2) :=
    funext fun p ↦ foldTriangle_eq_abs p.1 p.2
  rw [h]
  have ha : Continuous (fun p : ℝ × ℝ ↦ |p.1 + p.2|) := (continuous_fst.add continuous_snd).abs
  have hb : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := (continuous_fst.sub continuous_snd).abs
  exact Continuous.prodMk ((ha.add hb).div_const 2) ((ha.sub hb).div_const 2)

/-- Reflection symmetry `G_m(-t, -s) = G_m(t, s)`. -/
theorem greensGm_neg_neg (T m t s : ℝ) : greensGm T m (-t) (-s) = greensGm T m t s := by
  rw [greensGm_def, greensGm_def, foldTriangle_neg_neg]

/-- Variable symmetry `G_m(s, t) = G_m(t, s)`. -/
theorem greensGm_symm (T m t s : ℝ) : greensGm T m s t = greensGm T m t s := by
  rw [greensGm_def, greensGm_def, foldTriangle_symm]

/-- Explicit formula for `G_m(t, s)` on `-t ≤ s ≤ t` when `m > 0`. -/
theorem greensGm_eq_triPos {T m t s : ℝ} (hm : 0 < m) (h1 : -t ≤ s) (h2 : s ≤ t) :
    greensGm T m t s = greensGmTriPos T m t s := by
  have hf : foldTriangle t s = (t, s) := by
    rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
  rw [greensGm_def, hf, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Explicit formula for `G_m(t, s)` on `-t ≤ s ≤ t` when `m < 0`. -/
theorem greensGm_eq_triNeg {T m t s : ℝ} (hm : m < 0) (h1 : -t ≤ s) (h2 : s ≤ t) :
    greensGm T m t s = greensGmTriNeg T m t s := by
  have hf : foldTriangle t s = (t, s) := by
    rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
  rw [greensGm_def, hf, ite_eq_right_iff.mpr fun h ↦ absurd h hm.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Non-resonance implies `m ≠ 0`. -/
theorem IsNonResonantSimp.ne_zero {T m : ℝ} (hm : IsNonResonantSimp T m) : m ≠ 0 := by
  rw [isNonResonantSimp_iff] at hm
  intro h0
  have h := hm 0
  simp [h0] at h

/-- For `T > 0`, `m > 0`, and non-resonant `m`, `sin (√m * T) ≠ 0`. -/
theorem sin_sqrt_mul_ne_zero_of_pos {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : 0 < m) : Real.sin (Real.sqrt m * T) ≠ 0 := by
  rw [isNonResonantSimp_iff] at hm
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpos : 0 < Real.sqrt m * T := mul_pos (Real.sqrt_pos.mpr hm0) hT
  have hkpos : (0 : ℝ) < k * Real.pi := hk.symm ▸ hpos
  have hk_gt : (0 : ℤ) < k := by
    have := mul_pos_iff.mp hkpos
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Int.cast_pos.mp h1
    · exact absurd Real.pi_pos (not_lt.mpr h2.le)
  let n : ℕ := k.natAbs
  have hn : (n : ℤ) = k := Int.natAbs_of_nonneg hk_gt.le
  have hsqrt : Real.sqrt m = (n : ℝ) * Real.pi / T := by
    have h1 : (n : ℝ) * Real.pi = Real.sqrt m * T := by
      have : (k : ℝ) = (n : ℝ) := by exact_mod_cast hn.symm
      rw [← this, hk]
    field_simp [hT.ne']
    linarith
  have hm_sq : |m| = ((n : ℝ) * Real.pi / T) ^ 2 := by
    rw [abs_of_pos hm0, ← Real.sq_sqrt hm0.le, hsqrt]
  exact hm n hm_sq

private lemma sinh_sqrt_mul_ne_zero_of_pos {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m) :
    Real.sinh (Real.sqrt m * T) ≠ 0 :=
  Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hm0) hT).ne'

/-- For `T > 0`, `m < 0`, and non-resonant `m`, `sin (√(-m) * T) ≠ 0`. -/
theorem sin_sqrt_neg_mul_ne_zero_of_neg {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : m < 0) : Real.sin (Real.sqrt (-m) * T) ≠ 0 := by
  rw [isNonResonantSimp_iff] at hm
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hmpos : 0 < -m := neg_pos.mpr hm0
  have hpos : 0 < Real.sqrt (-m) * T := mul_pos (Real.sqrt_pos.mpr hmpos) hT
  have hkpos : (0 : ℝ) < k * Real.pi := hk.symm ▸ hpos
  have hk_gt : (0 : ℤ) < k := by
    have := mul_pos_iff.mp hkpos
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Int.cast_pos.mp h1
    · exact absurd Real.pi_pos (not_lt.mpr h2.le)
  let n : ℕ := k.natAbs
  have hn : (n : ℤ) = k := Int.natAbs_of_nonneg hk_gt.le
  have hsqrt : Real.sqrt (-m) = (n : ℝ) * Real.pi / T := by
    have h1 : (n : ℝ) * Real.pi = Real.sqrt (-m) * T := by
      have : (k : ℝ) = (n : ℝ) := by exact_mod_cast hn.symm
      rw [← this, hk]
    field_simp [hT.ne']
    linarith
  have hm_sq : |m| = ((n : ℝ) * Real.pi / T) ^ 2 := by
    rw [abs_of_neg hm0, ← Real.sq_sqrt hmpos.le, hsqrt]
  exact hm n hm_sq

private lemma sinh_sqrt_neg_mul_ne_zero_of_neg {T m : ℝ} (hT : 0 < T) (hm0 : m < 0) :
    Real.sinh (Real.sqrt (-m) * T) ≠ 0 :=
  Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm0)) hT).ne'

end Papers.arxiv_2601_13291
