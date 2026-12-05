module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Beurling Density, Lacunarity, and Word-Space Foundations

This module formalizes the Beurling density, Beurling dimension, lacunary-set density
vanishing, and digit-word foundations from Sections 1, 3, and 4.1 of Zheng-Yi Lu's
*Prescribed Beurling densities in spectral eigen-subspaces* (`arXiv:2610.26146`), in Lean with
standard axioms.

## Main declarations

- `openIntervalBall`, `maxBallCount`, `maxBallCountReal`, `upperBeurlingDensity`, `beurlingDim`,
  and `beurlingDim_eq_sSup`: open interval balls, maximal interval counts, extended-valued
  upper `s`-Beurling density `D_s^+(\Lambda) \in [0, +\infty]`, and Beurling dimension with
  both its infimum and supremum characterizations.
- `IsLacunary`, `isLacunary_iff_bddBelow_pos`, `maxBallCount_le_of_isLacunary`, and
  `upperBeurlingDensity_eq_zero_of_isLacunary`: `b`-lacunary positive sets, `O(1 + \log h)`
  interval-count bounds, and vanishing of all positive-order upper Beurling densities.
- `DigitWord`, `emptyWord`, `zeroWord`, `appendWord`, `prefixWord`, `suffixWord`, `padZeroWord`,
  `IsNormalizedDigitMap`, `wordEval`, `IsIncreasingWordSeq`, `IsPrefixClosedWordSeq`,
  `wordSpectrum`, `fullDigitFinset`, `fullDigitSet`, `similarityDim`, and `IsDigitTruncClosed`:
  digit words, base-`q` evaluation, increasing and prefix-closed word sequences, and
  digit-truncation closure.

## Source correspondence

- Lines 227–243: `openIntervalBall`, `maxBallCount`, `upperBeurlingDensity`, `beurlingDim`.
- Lines 515–530, 588–602 (`de3.1`), 1222–1224: `DigitWord`, `wordEval`,
  `IsIncreasingWordSeq`, `IsPrefixClosedWordSeq`, `wordSpectrum`, `IsDigitTruncClosed`.
- Lines 732–733, 1009–1036 (`thm3.5`): `IsLacunary`, `upperBeurlingDensity_eq_zero_of_isLacunary`.
  Word-space localization and density comparison (`thm4.1`–`thm4.3`) live in
  `Papers.arxiv-2610.26146.WordCounting`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_26146

open scoped ENNReal Filter NNReal

/-! ### Open Interval Balls, Counting Functions, Upper Density, and Dimension -/

/-- Open radius-`h` interval `(x - h, x + h)` around `x : ℝ`. -/
def openIntervalBall (x h : ℝ) : Set ℝ :=
  Set.Ioo (x - h) (x + h)

lemma openIntervalBall_def (x h : ℝ) :
    openIntervalBall x h = Set.Ioo (x - h) (x + h) := rfl

@[simp, grind =]
theorem mem_openIntervalBall_iff {x h y : ℝ} :
    y ∈ openIntervalBall x h ↔ x - h < y ∧ y < x + h :=
  Iff.rfl

theorem mem_openIntervalBall_iff_abs {x h y : ℝ} :
    y ∈ openIntervalBall x h ↔ |y - x| < h := by
  rw [mem_openIntervalBall_iff, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem openIntervalBall_eq_metricBall (x h : ℝ) :
    openIntervalBall x h = Metric.ball x h := by
  ext y
  rw [mem_openIntervalBall_iff_abs, Metric.mem_ball, Real.dist_eq]

theorem zero_mem_openIntervalBall_self {h : ℝ} (hh : 0 < h) :
    (0 : ℝ) ∈ openIntervalBall 0 h := by
  simp [hh]

/-- Maximal number of elements of `Λ` in an open interval of radius `h`, valued in `ℝ≥0∞`. -/
def maxBallCount (Λ : Set ℝ) (h : ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ((Λ ∩ openIntervalBall x h).encard : ℝ≥0∞)

/-- Real-valued maximal interval count `(maxBallCount Λ h).toReal`, intended when finite. -/
def maxBallCountReal (Λ : Set ℝ) (h : ℝ) : ℝ :=
  (maxBallCount Λ h).toReal

lemma maxBallCountReal_def (Λ : Set ℝ) (h : ℝ) :
    maxBallCountReal Λ h = (maxBallCount Λ h).toReal := rfl

theorem encard_inter_openIntervalBall_le_maxBallCount (Λ : Set ℝ) (x h : ℝ) :
    ((Λ ∩ openIntervalBall x h).encard : ℝ≥0∞) ≤ maxBallCount Λ h :=
  le_iSup (fun y : ℝ ↦ ((Λ ∩ openIntervalBall y h).encard : ℝ≥0∞)) x

theorem maxBallCount_mono {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) (h : ℝ) :
    maxBallCount Λ₁ h ≤ maxBallCount Λ₂ h := by
  refine iSup_mono fun x ↦ ?_
  gcongr

theorem maxBallCount_mono_radius (Λ : Set ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    maxBallCount Λ h₁ ≤ maxBallCount Λ h₂ := by
  refine iSup_mono fun x ↦ ?_
  gcongr
  intro y hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem maxBallCount_union_le (Λ₁ Λ₂ : Set ℝ) (h : ℝ) :
    maxBallCount (Λ₁ ∪ Λ₂) h ≤ maxBallCount Λ₁ h + maxBallCount Λ₂ h := by
  refine iSup_le fun x ↦ ?_
  have hsub : (Λ₁ ∪ Λ₂) ∩ openIntervalBall x h =
      (Λ₁ ∩ openIntervalBall x h) ∪ (Λ₂ ∩ openIntervalBall x h) :=
    Set.union_inter_distrib_right Λ₁ Λ₂ (openIntervalBall x h)
  have hcard : (((Λ₁ ∪ Λ₂) ∩ openIntervalBall x h).encard : ℝ≥0∞) ≤
      ((Λ₁ ∩ openIntervalBall x h).encard : ℝ≥0∞) +
        ((Λ₂ ∩ openIntervalBall x h).encard : ℝ≥0∞) := by
    rw [hsub, ← ENat.toENNReal_add]
    exact ENat.toENNReal_mono (Set.encard_union_le _ _)
  exact hcard.trans (add_le_add
    (encard_inter_openIntervalBall_le_maxBallCount Λ₁ x h)
    (encard_inter_openIntervalBall_le_maxBallCount Λ₂ x h))

theorem maxBallCount_le_coe_ncard {Λ : Set ℝ} (hΛ : Λ.Finite) (h : ℝ) :
    maxBallCount Λ h ≤ (Λ.ncard : ℝ≥0∞) := by
  refine iSup_le fun x ↦ ?_
  have hinter : (Λ ∩ openIntervalBall x h).Finite := hΛ.subset Set.inter_subset_left
  rw [← hinter.cast_ncard_eq, ENat.toENNReal_coe]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hΛ)

theorem maxBallCount_lt_top_of_finite {Λ : Set ℝ} (hΛ : Λ.Finite) (h : ℝ) :
    maxBallCount Λ h < ⊤ :=
  (maxBallCount_le_coe_ncard hΛ h).trans_lt (ENNReal.natCast_lt_top _)

theorem exists_maxBallCount_eq_ncard_of_finite {Λ : Set ℝ} (hΛ : Λ.Finite) (h : ℝ) :
    ∃ x : ℝ, maxBallCount Λ h = ((Λ ∩ openIntervalBall x h).ncard : ℝ≥0∞) := by
  classical
  have hfin : (Set.range fun x : ℝ ↦ (Λ ∩ openIntervalBall x h).ncard).Finite := by
    refine (Set.finite_Iic Λ.ncard).subset ?_
    rintro _ ⟨x, rfl⟩
    exact Set.ncard_le_ncard Set.inter_subset_left hΛ
  obtain ⟨N, hN⟩ := hfin.toFinset.exists_max_image id ⟨_, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨x, hx⟩ := hfin.mem_toFinset.mp hN.1
  dsimp at hx
  refine ⟨x, le_antisymm ?_ ?_⟩
  · refine iSup_le fun y ↦ ?_
    have hyfin : (Λ ∩ openIntervalBall y h).Finite := hΛ.subset Set.inter_subset_left
    rw [← hyfin.cast_ncard_eq, ENat.toENNReal_coe]
    have hle : (Λ ∩ openIntervalBall y h).ncard ≤ N :=
      hN.2 _ (hfin.mem_toFinset.mpr ⟨y, rfl⟩)
    rw [← hx] at hle
    exact Nat.cast_le.mpr hle
  · have hxfin : (Λ ∩ openIntervalBall x h).Finite := hΛ.subset Set.inter_subset_left
    have hle := encard_inter_openIntervalBall_le_maxBallCount Λ x h
    rwa [← hxfin.cast_ncard_eq, ENat.toENNReal_coe] at hle

theorem maxBallCountReal_eq_natCast {Λ : Set ℝ} (hΛ : Λ.Finite) (h : ℝ) :
    ∃ N : ℕ, maxBallCount Λ h = N ∧ maxBallCountReal Λ h = N := by
  obtain ⟨x, hx⟩ := exists_maxBallCount_eq_ncard_of_finite hΛ h
  refine ⟨(Λ ∩ openIntervalBall x h).ncard, hx, ?_⟩
  rw [maxBallCountReal, hx, ENNReal.toReal_natCast]

theorem maxBallCount_eq_sSup_ncard_of_finite {Λ : Set ℝ} (hΛ : Λ.Finite) (h : ℝ) :
    maxBallCount Λ h = ((sSup ((fun x : ℝ ↦ (Λ ∩ openIntervalBall x h).ncard) '' Set.univ) : ℕ) :
      ℝ≥0∞) := by
  obtain ⟨x, hx⟩ := exists_maxBallCount_eq_ncard_of_finite hΛ h
  rw [hx]
  congr 1
  have hbdd : BddAbove ((fun y : ℝ ↦ (Λ ∩ openIntervalBall y h).ncard) '' Set.univ) := by
    refine ⟨Λ.ncard, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    exact Set.ncard_le_ncard Set.inter_subset_left hΛ
  refine le_antisymm (le_csSup hbdd ⟨x, Set.mem_univ x, rfl⟩) ?_
  refine csSup_le ⟨_, ⟨x, Set.mem_univ x, rfl⟩⟩ ?_
  rintro _ ⟨y, -, rfl⟩
  have hyfin : (Λ ∩ openIntervalBall y h).Finite := hΛ.subset Set.inter_subset_left
  have hle := (encard_inter_openIntervalBall_le_maxBallCount Λ y h).trans_eq hx
  rw [← hyfin.cast_ncard_eq, ENat.toENNReal_coe, Nat.cast_le] at hle
  exact hle

theorem ncard_inter_openIntervalBall_le_maxBallCountReal {Λ : Set ℝ} (hΛ : Λ.Finite)
    (x h : ℝ) :
    ((Λ ∩ openIntervalBall x h).ncard : ℝ) ≤ maxBallCountReal Λ h := by
  have hxfin : (Λ ∩ openIntervalBall x h).Finite := hΛ.subset Set.inter_subset_left
  have hle := encard_inter_openIntervalBall_le_maxBallCount Λ x h
  rw [← hxfin.cast_ncard_eq, ENat.toENNReal_coe] at hle
  have hreal := ENNReal.toReal_mono (maxBallCount_lt_top_of_finite hΛ h).ne hle
  simpa [maxBallCountReal] using hreal

theorem maxBallCountReal_le_of_forall_ncard_le {Λ : Set ℝ} (hΛ : Λ.Finite) {h C : ℝ}
    (hC : ∀ x : ℝ, ((Λ ∩ openIntervalBall x h).ncard : ℝ) ≤ C) :
    maxBallCountReal Λ h ≤ C := by
  obtain ⟨x, hx⟩ := exists_maxBallCount_eq_ncard_of_finite hΛ h
  rw [maxBallCountReal, hx, ENNReal.toReal_natCast]
  exact hC x

theorem le_maxBallCountReal_of_exists_le_ncard {Λ : Set ℝ} (hΛ : Λ.Finite) {h C : ℝ}
    (hC : ∃ x : ℝ, C ≤ ((Λ ∩ openIntervalBall x h).ncard : ℝ)) :
    C ≤ maxBallCountReal Λ h := by
  obtain ⟨x, hx⟩ := hC
  exact hx.trans (ncard_inter_openIntervalBall_le_maxBallCountReal hΛ x h)

/-- Upper `s`-Beurling density `D_s^+(Λ) = limsup_{h → ∞} M_Λ(h) / h^s` valued in `ℝ≥0∞`. -/
def upperBeurlingDensity (s : ℝ) (Λ : Set ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun h : ℝ ↦ maxBallCount Λ h / ENNReal.ofReal (h ^ s)) Filter.atTop

lemma upperBeurlingDensity_def (s : ℝ) (Λ : Set ℝ) :
    upperBeurlingDensity s Λ =
      Filter.limsup (fun h : ℝ ↦ maxBallCount Λ h / ENNReal.ofReal (h ^ s)) Filter.atTop := rfl

theorem upperBeurlingDensity_mono (s : ℝ) {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) :
    upperBeurlingDensity s Λ₁ ≤ upperBeurlingDensity s Λ₂ := by
  refine Filter.limsup_le_limsup ?_
  filter_upwards with h
  gcongr
  exact maxBallCount_mono hΛ h

private theorem limsup_add_le_ennreal {α : Type*} (l : Filter α) (u v : α → ℝ≥0∞) :
    Filter.limsup (fun x ↦ u x + v x) l ≤ Filter.limsup u l + Filter.limsup v l := by
  rcases eq_or_ne (Filter.limsup u l) ⊤ with hu | hu
  · simp [hu]
  rcases eq_or_ne (Filter.limsup v l) ⊤ with hv | hv
  · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast half_pos hε
  have hu' : ∀ᶠ x in l, u x < Filter.limsup u l + (ε / 2 : ℝ≥0) :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2.ne')
  have hv' : ∀ᶠ x in l, v x < Filter.limsup v l + (ε / 2 : ℝ≥0) :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2.ne')
  refine Filter.limsup_le_of_le ?_ (hu'.and hv' |>.mono fun x ⟨hux, hvx⟩ ↦ ?_)
  · isBoundedDefault
  · calc
      u x + v x ≤ (Filter.limsup u l + (ε / 2 : ℝ≥0)) + (Filter.limsup v l + (ε / 2 : ℝ≥0)) :=
        add_le_add hux.le hvx.le
      _ = Filter.limsup u l + Filter.limsup v l + ε := by
        have hhalf : ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) = (ε : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, add_halves]
        calc
          Filter.limsup u l + (ε / 2 : ℝ≥0) + (Filter.limsup v l + (ε / 2 : ℝ≥0))
            = (Filter.limsup u l + Filter.limsup v l) +
                ((ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0)) := by ring
          _ = Filter.limsup u l + Filter.limsup v l + ε := by rw [hhalf]

theorem upperBeurlingDensity_union_le (s : ℝ) (Λ₁ Λ₂ : Set ℝ) :
    upperBeurlingDensity s (Λ₁ ∪ Λ₂) ≤
      upperBeurlingDensity s Λ₁ + upperBeurlingDensity s Λ₂ := by
  have hle : Filter.limsup (fun h : ℝ ↦ maxBallCount (Λ₁ ∪ Λ₂) h / ENNReal.ofReal (h ^ s))
      Filter.atTop ≤ Filter.limsup (fun h : ℝ ↦
        maxBallCount Λ₁ h / ENNReal.ofReal (h ^ s) +
          maxBallCount Λ₂ h / ENNReal.ofReal (h ^ s)) Filter.atTop := by
    refine Filter.limsup_le_limsup ?_
    filter_upwards with h
    rw [← ENNReal.add_div]
    gcongr
    exact maxBallCount_union_le Λ₁ Λ₂ h
  exact hle.trans (limsup_add_le_ennreal Filter.atTop _ _)

theorem upperBeurlingDensity_union_eq_of_eq_zero {s : ℝ} {Λ E : Set ℝ}
    (hE : upperBeurlingDensity s E = 0) :
    upperBeurlingDensity s (Λ ∪ E) = upperBeurlingDensity s Λ := by
  refine le_antisymm ?_ (upperBeurlingDensity_mono s Set.subset_union_left)
  have h := upperBeurlingDensity_union_le s Λ E
  rwa [hE, add_zero] at h

theorem upperBeurlingDensity_anti {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (Λ : Set ℝ) :
    upperBeurlingDensity s₂ Λ ≤ upperBeurlingDensity s₁ Λ := by
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with h hh
  gcongr

theorem upperBeurlingDensity_eq_zero_of_lt_ne_top {s₁ s₂ : ℝ} (hs : s₁ < s₂) {Λ : Set ℝ}
    (h1 : upperBeurlingDensity s₁ Λ ≠ ⊤) :
    upperBeurlingDensity s₂ Λ = 0 := by
  rw [← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hB : upperBeurlingDensity s₁ Λ < ((upperBeurlingDensity s₁ Λ).toNNReal + 1 : ℝ≥0) := by
    rw [← ENNReal.coe_toNNReal h1]
    exact_mod_cast lt_add_one (upperBeurlingDensity s₁ Λ).toNNReal
  let B : ℝ≥0 := (upperBeurlingDensity s₁ Λ).toNNReal + 1
  have hBpos : (0 : ℝ≥0) < B := by positivity
  have hu : ∀ᶠ h in Filter.atTop, maxBallCount Λ h / ENNReal.ofReal (h ^ s₁) < B :=
    Filter.eventually_lt_of_limsup_lt hB
  have htend : Filter.Tendsto (fun h : ℝ ↦ h ^ (s₁ - s₂)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).congr (fun x ↦ by rw [neg_sub])
  have hv_real : ∀ᶠ h in Filter.atTop, h ^ (s₁ - s₂) < ((ε / B : ℝ≥0) : ℝ) :=
    htend.eventually (gt_mem_nhds (by positivity))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hu, hv_real] with h hh hux hvx
  have hmul : maxBallCount Λ h / ENNReal.ofReal (h ^ s₂) =
      (maxBallCount Λ h / ENNReal.ofReal (h ^ s₁)) * ENNReal.ofReal (h ^ (s₁ - s₂)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hh _),
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hh _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hh.le _)),
      ← Real.rpow_neg hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    congr 2
    ring
  rw [hmul]
  have hv_enn : ENNReal.ofReal (h ^ (s₁ - s₂)) ≤ ((ε / B : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hvx.le
  calc
    (maxBallCount Λ h / ENNReal.ofReal (h ^ s₁)) * ENNReal.ofReal (h ^ (s₁ - s₂))
      ≤ (B : ℝ≥0∞) * ((ε / B : ℝ≥0) : ℝ≥0∞) := mul_le_mul' hux.le hv_enn
    _ = ε := by
      rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hBpos.ne']

theorem upperBeurlingDensity_eq_top_of_lt_pos {s₁ s₂ : ℝ} (hs : s₁ < s₂) {Λ : Set ℝ}
    (h2 : 0 < upperBeurlingDensity s₂ Λ) :
    upperBeurlingDensity s₁ Λ = ⊤ := by
  by_contra hne
  exact h2.ne' (upperBeurlingDensity_eq_zero_of_lt_ne_top hs hne)

/-- Beurling dimension `dim_Be Λ = inf {u > 0 : D_u^+(Λ) = 0}` valued in `ℝ≥0∞`. -/
def beurlingDim (Λ : Set ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ upperBeurlingDensity u Λ = 0})

theorem beurlingDim_le_of_upperBeurlingDensity_eq_zero {Λ : Set ℝ} {u : ℝ} (hu : 0 < u)
    (h : upperBeurlingDensity u Λ = 0) :
    beurlingDim Λ ≤ ENNReal.ofReal u :=
  sInf_le ⟨u, ⟨hu, h⟩, rfl⟩

theorem le_beurlingDim_of_upperBeurlingDensity_pos {Λ : Set ℝ} {u : ℝ} (_hu : 0 < u)
    (h : 0 < upperBeurlingDensity u Λ) :
    ENNReal.ofReal u ≤ beurlingDim Λ := by
  refine le_sInf ?_
  rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hvu
  have htop := upperBeurlingDensity_eq_top_of_lt_pos hvu h
  rw [hv0] at htop
  exact ENNReal.zero_ne_top htop

theorem beurlingDim_eq_sSup (Λ : Set ℝ) :
    beurlingDim Λ = sSup (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ 0 < upperBeurlingDensity u Λ}) := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have htop : sSup (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ 0 < upperBeurlingDensity u Λ}) ≠ ⊤ :=
      hlt.ne_top
    let t : ℝ :=
      (sSup (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ 0 < upperBeurlingDensity u Λ})).toReal
    have ht_nonneg : 0 ≤ t := ENNReal.toReal_nonneg
    have hcut : ∃ u : ℝ, 0 < u ∧
        sSup (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ 0 < upperBeurlingDensity u Λ}) <
          ENNReal.ofReal u ∧
        ENNReal.ofReal u < beurlingDim Λ := by
      rcases eq_or_ne (beurlingDim Λ) ⊤ with hdim | hdim
      · refine ⟨t + 1, by linarith, ?_, ?_⟩
        · rw [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
        · rw [hdim]
          exact ENNReal.ofReal_lt_top
      · have ht_lt : t < (beurlingDim Λ).toReal :=
          (ENNReal.toReal_lt_toReal htop hdim).mpr hlt
        let u : ℝ := (t + (beurlingDim Λ).toReal) / 2
        refine ⟨u, by dsimp [u]; linarith, ?_, ?_⟩
        · rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [u]; linarith)).mpr
            (by dsimp [u]; linarith)
        · rw [← ENNReal.ofReal_toReal hdim]
          have hdim_pos : 0 < (beurlingDim Λ).toReal := by
            refine ENNReal.toReal_pos ?_ hdim
            exact (hlt.bot_lt.trans_le' bot_le).ne'
          exact (ENNReal.ofReal_lt_ofReal_iff hdim_pos).mpr (by dsimp [u]; linarith)
    obtain ⟨u, hu_pos, hu_gt, hu_lt⟩ := hcut
    have hu_nz : upperBeurlingDensity u Λ ≠ 0 := by
      intro h0
      exact (beurlingDim_le_of_upperBeurlingDensity_eq_zero hu_pos h0).not_gt hu_lt
    have hu_pos_dens : 0 < upperBeurlingDensity u Λ := pos_iff_ne_zero.mpr hu_nz
    have hle : ENNReal.ofReal u ≤
        sSup (ENNReal.ofReal '' {u : ℝ | 0 < u ∧ 0 < upperBeurlingDensity u Λ}) :=
      le_sSup ⟨u, ⟨hu_pos, hu_pos_dens⟩, rfl⟩
    exact hle.not_gt hu_gt
  · refine sSup_le ?_
    rintro _ ⟨u, ⟨hu, hpos⟩, rfl⟩
    exact le_beurlingDim_of_upperBeurlingDensity_pos hu hpos

theorem beurlingDim_mono {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) :
    beurlingDim Λ₁ ≤ beurlingDim Λ₂ := by
  refine le_sInf ?_
  rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
  refine beurlingDim_le_of_upperBeurlingDensity_eq_zero hu ?_
  exact le_zero_iff.mp ((upperBeurlingDensity_mono u hΛ).trans_eq hu0)

theorem beurlingDim_union_eq_of_forall_eq_zero {Λ E : Set ℝ}
    (hE : ∀ u : ℝ, 0 < u → upperBeurlingDensity u E = 0) :
    beurlingDim (Λ ∪ E) = beurlingDim Λ := by
  refine le_antisymm ?_ (beurlingDim_mono Set.subset_union_left)
  refine le_sInf ?_
  rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
  refine beurlingDim_le_of_upperBeurlingDensity_eq_zero hu ?_
  rw [upperBeurlingDensity_union_eq_of_eq_zero (hE u hu), hu0]

theorem beurlingDim_eq_ofReal_of_cut {Λ : Set ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h_above : ∀ u : ℝ, s < u → upperBeurlingDensity u Λ = 0)
    (h_below : ∀ u : ℝ, 0 < u → u < s → 0 < upperBeurlingDensity u Λ) :
    beurlingDim Λ = ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hle := beurlingDim_le_of_upperBeurlingDensity_eq_zero
      (by linarith : 0 < s + (ε : ℝ))
      (h_above (s + (ε : ℝ)) (by linarith))
    rwa [ENNReal.ofReal_add hs hε_pos.le, ENNReal.ofReal_coe_nnreal] at hle
  · rcases eq_or_lt_of_le hs with rfl | _hs_pos
    · simp
    · by_contra! hlt
      have hne : beurlingDim Λ ≠ ⊤ := hlt.ne_top
      have htoReal_lt : (beurlingDim Λ).toReal < s :=
        ENNReal.toReal_lt_of_lt_ofReal hlt
      let u : ℝ := ((beurlingDim Λ).toReal + s) / 2
      have hu_pos : 0 < u := by
        have h0 : 0 ≤ (beurlingDim Λ).toReal := ENNReal.toReal_nonneg
        dsimp [u]
        linarith
      have hu_lt : u < s := by dsimp [u]; linarith
      have hdens := h_below u hu_pos hu_lt
      have hdim_ge := le_beurlingDim_of_upperBeurlingDensity_pos hu_pos hdens
      have hle_real : u ≤ (beurlingDim Λ).toReal := by
        have h := ENNReal.toReal_mono hne hdim_ge
        rwa [ENNReal.toReal_ofReal hu_pos.le] at h
      linarith [htoReal_lt, show (beurlingDim Λ).toReal < u by dsimp [u]; linarith]

theorem beurlingDim_eq_ofReal_of_zero_lt_and_ne_top {Λ : Set ℝ} {s : ℝ} (hs : 0 < s)
    (hpos : 0 < upperBeurlingDensity s Λ) (htop : upperBeurlingDensity s Λ ≠ ⊤) :
    beurlingDim Λ = ENNReal.ofReal s := by
  refine beurlingDim_eq_ofReal_of_cut hs.le ?_ ?_
  · intro u hu
    exact upperBeurlingDensity_eq_zero_of_lt_ne_top hu htop
  · intro u _ hu
    rw [upperBeurlingDensity_eq_top_of_lt_pos hu hpos]
    exact zero_lt_one.trans (by simp)

/-! ### Lacunary Sets and Logarithmic Interval Bounds -/

/-- A positive set `E ⊆ (0, ∞)` is `b`-lacunary if its increasing enumeration `(e_j)`
(finite or indexed by `ℕ`) satisfies `e_{j+1} ≥ b * e_j`. -/
def IsLacunary (b : ℝ) (E : Set ℝ) : Prop :=
  (∀ x ∈ E, 0 < x) ∧
  ((∃ n : ℕ, ∃ e : Fin n → ℝ, StrictMono e ∧ E = Set.range e ∧
      ∀ j : Fin n, ∀ h : j.1 + 1 < n, b * e j ≤ e ⟨j.1 + 1, h⟩) ∨
   (∃ e : ℕ → ℝ, StrictMono e ∧ E = Set.range e ∧ ∀ j : ℕ, b * e j ≤ e (j + 1)))

private theorem isLacunary_step_ge {b : ℝ} (hb : 1 ≤ b) {E : Set ℝ} (hE : IsLacunary b E) :
    ∀ x ∈ E, ∀ y ∈ E, x < y → b * x ≤ y := by
  intro x hx y hy hxy
  rcases hE.2 with ⟨n, e, hmono, rfl, hstep⟩ | ⟨e, hmono, rfl, hstep⟩
  · rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨k, rfl⟩
    have hik : i.1 < k.1 := hmono.lt_iff_lt.mp hxy
    have hpow : ∀ d : ℕ, ∀ hk : i.1 + d < n, b ^ d * e i ≤ e ⟨i.1 + d, hk⟩ := by
      intro d
      induction d with
      | zero =>
        intro hk
        simp
      | succ d ih =>
        intro hk
        have h1 : i.1 + d < n := Nat.lt_of_succ_lt hk
        have h2 := ih h1
        have h3 := hstep ⟨i.1 + d, h1⟩ hk
        have hb0 : 0 ≤ b := by linarith
        calc
          b ^ (d + 1) * e i = b * (b ^ d * e i) := by ring
          _ ≤ b * e ⟨i.1 + d, h1⟩ := mul_le_mul_of_nonneg_left h2 hb0
          _ ≤ e ⟨i.1 + (d + 1), hk⟩ := h3
    obtain ⟨d, hd⟩ := Nat.le.dest hik
    have hge1 : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have hpow_ge : b ≤ b ^ (1 + d) := by
      simpa using pow_le_pow_right₀ hb hge1
    have he_pos : 0 < e i := hE.1 _ ⟨i, rfl⟩
    have hk_eq : i.1 + (1 + d) = k.1 := by omega
    have hle := hpow (1 + d) (by omega)
    have hfin : (⟨i.1 + (1 + d), by omega⟩ : Fin n) = k := Fin.ext hk_eq
    rw [hfin] at hle
    exact (mul_le_mul_of_nonneg_right hpow_ge he_pos.le).trans hle
  · rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨k, rfl⟩
    have hik : i < k := hmono.lt_iff_lt.mp hxy
    have hpow : ∀ d : ℕ, b ^ d * e i ≤ e (i + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hb0 : 0 ≤ b := by linarith
        calc
          b ^ (d + 1) * e i = b * (b ^ d * e i) := by ring
          _ ≤ b * e (i + d) := mul_le_mul_of_nonneg_left ih hb0
          _ ≤ e (i + (d + 1)) := hstep (i + d)
    obtain ⟨d, hd⟩ := Nat.le.dest hik
    have hge1 : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have hpow_ge : b ≤ b ^ (1 + d) := by
      simpa using pow_le_pow_right₀ hb hge1
    have he_pos : 0 < e i := hE.1 _ ⟨i, rfl⟩
    have hle := hpow (1 + d)
    have hk_eq : i + (1 + d) = k := by omega
    rw [hk_eq] at hle
    exact (mul_le_mul_of_nonneg_right hpow_ge he_pos.le).trans hle

private theorem isLacunary_of_bddBelow_pos {b : ℝ} (hb : 1 < b) {E : Set ℝ}
    (hpos : ∀ x ∈ E, 0 < x)
    (hbdd : E.Nonempty → ∃ c > 0, ∀ x ∈ E, c ≤ x)
    (hgap : ∀ x ∈ E, ∀ y ∈ E, x < y → b * x ≤ y) :
    IsLacunary b E := by
  classical
  refine ⟨hpos, ?_⟩
  rcases Set.eq_empty_or_nonempty E with rfl | hne
  · left
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
    ext x
    simp
  obtain ⟨c, hc, hc_le⟩ := hbdd hne
  have hfin_Iic : ∀ R : ℝ, (E ∩ Set.Iic R).Finite := by
    intro R
    let δ : ℝ := (b - 1) * c
    have hδ : 0 < δ := mul_pos (sub_pos.mpr hb) hc
    have hfloor_lt : ∀ x ∈ E ∩ Set.Iic R, ∀ y ∈ E ∩ Set.Iic R, x < y →
        Nat.floor (x / δ) < Nat.floor (y / δ) := by
      intro x hx y hy hlt
      have hmul : b * x ≤ y := hgap x hx.1 y hy.1 hlt
      have hdiff : δ ≤ y - x := by
        have h1 : (b - 1) * c ≤ (b - 1) * x :=
          mul_le_mul_of_nonneg_left (hc_le x hx.1) (sub_nonneg.mpr hb.le)
        linarith
      have hdiv : x / δ + 1 ≤ y / δ := by
        rw [← div_self hδ.ne', ← add_div, div_le_div_iff_of_pos_right hδ]
        linarith
      have hx0 : 0 ≤ x / δ := div_nonneg (hpos x hx.1).le hδ.le
      have hfl : Nat.floor (x / δ) + 1 ≤ Nat.floor (y / δ) := by
        rw [← Nat.floor_add_one hx0]
        exact Nat.floor_mono hdiv
      omega
    have hinj : Set.InjOn (fun x : ℝ ↦ Nat.floor (x / δ)) (E ∩ Set.Iic R) := by
      intro x hx y hy hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy (Nat.ne_of_lt (hfloor_lt x hx y hy hlt))
      · rfl
      · exact absurd hxy.symm (Nat.ne_of_lt (hfloor_lt y hy x hx hgt))
    have hsub : (fun x : ℝ ↦ Nat.floor (x / δ)) '' (E ∩ Set.Iic R) ⊆
        Set.Iic (Nat.floor (max R 0 / δ)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact Nat.floor_mono (div_le_div_of_nonneg_right (hx.2.trans (le_max_left R 0)) hδ.le)
    exact ((Set.finite_Iic _).subset hsub).of_finite_image hinj
  have hmin : ∀ S : Set ℝ, S ⊆ E → S.Nonempty → ∃ s₀ ∈ S, ∀ s ∈ S, s₀ ≤ s := by
    intro S hSE ⟨s₁, hs₁⟩
    have hSfin : (S ∩ Set.Iic s₁).Finite := (hfin_Iic s₁).subset (Set.inter_subset_inter_left _ hSE)
    obtain ⟨s₀, hs₀⟩ := hSfin.toFinset.exists_min_image id
      ⟨s₁, hSfin.mem_toFinset.mpr ⟨hs₁, le_rfl⟩⟩
    have hs₀_mem := hSfin.mem_toFinset.mp hs₀.1
    refine ⟨s₀, hs₀_mem.1, fun s hs ↦ ?_⟩
    rcases le_or_gt s s₁ with hle | hgt
    · exact hs₀.2 s (hSfin.mem_toFinset.mpr ⟨hs, hle⟩)
    · exact hs₀_mem.2.trans hgt.le
  by_cases hEfin : E.Finite
  · left
    let F := hEfin.toFinset
    let emb := F.orderEmbOfFin rfl
    refine ⟨F.card, emb, emb.strictMono, ?_, ?_⟩
    · ext x
      simp [emb, F]
    · intro j hj
      have hj1 : emb j ∈ E := hEfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl j)
      have hj2 : emb ⟨j.1 + 1, hj⟩ ∈ E :=
        hEfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl ⟨j.1 + 1, hj⟩)
      have hlt : emb j < emb ⟨j.1 + 1, hj⟩ := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      exact hgap _ hj1 _ hj2 hlt
  · right
    have hinf : ∀ R : ℝ, (E ∩ Set.Ioi R).Nonempty := by
      intro R
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : E ⊆ E ∩ Set.Iic R := by
        intro x hx
        refine ⟨hx, ?_⟩
        by_contra hnot
        have hgt : R < x := lt_of_not_ge (mt (fun h ↦ show x ∈ Set.Iic R from h) hnot)
        have hxmem : x ∈ E ∩ Set.Ioi R := ⟨hx, hgt⟩
        rw [hempty] at hxmem
        exact hxmem
      exact hEfin ((hfin_Iic R).subset hsub)
    let step : ℝ → ℝ :=
      fun x ↦ Classical.choose (hmin (E ∩ Set.Ioi x) Set.inter_subset_left (hinf x))
    have hstep_mem : ∀ x : ℝ, step x ∈ E ∩ Set.Ioi x := fun x ↦
      (Classical.choose_spec (hmin (E ∩ Set.Ioi x) Set.inter_subset_left (hinf x))).1
    have hstep_min : ∀ x : ℝ, ∀ y ∈ E, x < y → step x ≤ y := fun x y hy hxy ↦
      (Classical.choose_spec (hmin (E ∩ Set.Ioi x) Set.inter_subset_left (hinf x))).2 y ⟨hy, hxy⟩
    let e₀ : ℝ := Classical.choose (hmin E Set.Subset.rfl hne)
    have he₀_mem : e₀ ∈ E := (Classical.choose_spec (hmin E Set.Subset.rfl hne)).1
    have he₀_min : ∀ x ∈ E, e₀ ≤ x := (Classical.choose_spec (hmin E Set.Subset.rfl hne)).2
    let e : ℕ → ℝ := Nat.rec e₀ (fun _ prev ↦ step prev)
    have he_mem : ∀ j : ℕ, e j ∈ E := by
      intro j
      induction j with
      | zero => exact he₀_mem
      | succ j _ => exact (hstep_mem (e j)).1
    have he_lt : ∀ j : ℕ, e j < e (j + 1) := fun j ↦ (hstep_mem (e j)).2
    have hmono : StrictMono e := strictMono_nat_of_lt_succ he_lt
    refine ⟨e, hmono, ?_, fun j ↦ hgap _ (he_mem j) _ (he_mem (j + 1)) (he_lt j)⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      have hnot_all : ∃ j : ℕ, x ≤ e j := by
        by_contra hall
        push Not at hall
        have hinj : Set.InjOn e Set.univ := hmono.injective.injOn
        have hsub : e '' Set.univ ⊆ E ∩ Set.Iic x := by
          rintro _ ⟨j, -, rfl⟩
          exact ⟨he_mem j, (hall j).le⟩
        exact Set.infinite_univ.not_finite (((hfin_Iic x).subset hsub).of_finite_image hinj)
      classical
      let j := @Nat.find (fun n ↦ x ≤ e n) (Classical.decPred _) hnot_all
      have hj_le : x ≤ e j := @Nat.find_spec (fun n ↦ x ≤ e n) (Classical.decPred _) hnot_all
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · refine ⟨0, le_antisymm (he₀_min x hx) ?_⟩
        rwa [← hj0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        have hk_lt_j : k < j := by omega
        have hnot_le : ¬ (x ≤ e k) :=
          @Nat.find_min (fun n ↦ x ≤ e n) (Classical.decPred _) hnot_all k hk_lt_j
        have hk_lt : e k < x := lt_of_not_ge hnot_le
        refine ⟨k + 1, le_antisymm (hstep_min (e k) x hx hk_lt) ?_⟩
        rw [Nat.succ_eq_add_one] at hk
        rwa [← hk]
    · rintro _ ⟨j, rfl⟩
      exact he_mem j

theorem isLacunary_iff_bddBelow_pos {b : ℝ} (hb : 1 < b) (E : Set ℝ) :
    IsLacunary b E ↔
      (∀ x ∈ E, 0 < x) ∧
      (E.Nonempty → ∃ c > 0, ∀ x ∈ E, c ≤ x) ∧
      (∀ x ∈ E, ∀ y ∈ E, x < y → b * x ≤ y) := by
  refine ⟨fun hE ↦ ⟨hE.1, ?_, isLacunary_step_ge hb.le hE⟩,
    fun ⟨h1, h2, h3⟩ ↦ isLacunary_of_bddBelow_pos hb h1 h2 h3⟩
  intro hne
  rcases hE.2 with ⟨n, e, hmono, rfl, _⟩ | ⟨e, hmono, rfl, _⟩
  · rcases hne with ⟨_, i, rfl⟩
    refine ⟨e ⟨0, i.pos⟩, hE.1 _ ⟨⟨0, i.pos⟩, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  · refine ⟨e 0, hE.1 _ ⟨0, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hmono.monotone (Nat.zero_le j)

theorem IsLacunary.subset {b : ℝ} (hb : 1 < b) {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂)
    (hE₂ : IsLacunary b E₂) : IsLacunary b E₁ := by
  rw [isLacunary_iff_bddBelow_pos hb] at hE₂ ⊢
  refine ⟨fun x hx ↦ hE₂.1 x (hsub hx), fun hne ↦ ?_,
    fun x hx y hy hxy ↦ hE₂.2.2 x (hsub hx) y (hsub hy) hxy⟩
  obtain ⟨c, hc, hcle⟩ := hE₂.2.1 (hne.mono hsub)
  exact ⟨c, hc, fun x hx ↦ hcle x (hsub hx)⟩

theorem isLacunary_of_subset_posNat {b : ℝ} (hb : 1 < b) {E : Set ℝ}
    (hnat : ∃ S : Set ℕ, (∀ n ∈ S, 0 < n) ∧ E = ((↑) : ℕ → ℝ) '' S)
    (hgap : ∀ x ∈ E, ∀ y ∈ E, x < y → b * x ≤ y) :
    IsLacunary b E := by
  refine isLacunary_of_bddBelow_pos hb ?_ ?_ hgap
  · rcases hnat with ⟨S, hS, rfl⟩
    rintro _ ⟨n, hn, rfl⟩
    exact Nat.cast_pos.mpr (hS n hn)
  · intro _
    rcases hnat with ⟨S, hS, rfl⟩
    refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast hS n hn

/-- Explicit logarithmic interval-count bound for `b`-lacunary sets (Lemma 3.5). -/
theorem maxBallCount_le_of_isLacunary {b : ℝ} (hb : 1 < b) {E : Set ℝ} (hE : IsLacunary b E)
    {e₁ : ℝ} (he₁_pos : 0 < e₁) (he₁_le : ∀ x ∈ E, e₁ ≤ x) {h : ℝ} (_hh : 0 < h) :
    maxBallCount E h ≤ ENNReal.ofReal (1 + Real.log (1 + 2 * h / e₁) / Real.log b) := by
  have hgap := isLacunary_step_ge hb.le hE
  refine iSup_le fun x ↦ ?_
  have hfin : (E ∩ openIntervalBall x h).Finite := by
    rcases Set.eq_empty_or_nonempty (E ∩ openIntervalBall x h) with hempty | _hne
    · simp [hempty]
    · have hlac : IsLacunary b (E ∩ openIntervalBall x h) :=
        hE.subset hb Set.inter_subset_left
      rcases hlac.2 with ⟨n, e, _, he, _⟩ | ⟨e, _hmono, he, hstep⟩
      · rw [he]
        exact Set.finite_range e
      · exfalso
        have hpow : ∀ k : ℕ, b ^ k * e 0 ≤ e k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            calc
              b ^ (k + 1) * e 0 = b * (b ^ k * e 0) := by ring
              _ ≤ b * e k := mul_le_mul_of_nonneg_left ih (by linarith)
              _ ≤ e (k + 1) := hstep k
        have htend : Filter.Tendsto (fun k : ℕ ↦ b ^ k * e 0) Filter.atTop Filter.atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const (hlac.1 _ (he ▸ ⟨0, rfl⟩))
        obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (x + h)).exists
        have hek : e k ∈ E ∩ openIntervalBall x h := he ▸ ⟨k, rfl⟩
        linarith [hpow k, hek.2.2]
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  let F := hfin.toFinset
  have hcard : (E ∩ openIntervalBall x h).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hcard]
  rcases Nat.eq_zero_or_pos F.card with h0 | hr
  · rw [h0, Nat.cast_zero]
    exact bot_le
  let f := F.orderEmbOfFin rfl
  have hf_mem : ∀ i : Fin F.card, f i ∈ E ∩ openIntervalBall x h := fun i ↦
    hfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl i)
  have hf_pow : ∀ k : ℕ, ∀ hk : k < F.card, b ^ k * f ⟨0, hr⟩ ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk' : k < F.card := Nat.lt_of_succ_lt hk
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ :=
        f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      calc
        b ^ (k + 1) * f ⟨0, hr⟩ = b * (b ^ k * f ⟨0, hr⟩) := by ring
        _ ≤ b * f ⟨k, hk'⟩ := mul_le_mul_of_nonneg_left (ih hk') (by linarith)
        _ ≤ f ⟨k + 1, hk⟩ := hgap _ (hf_mem ⟨k, hk'⟩).1 _ (hf_mem ⟨k + 1, hk⟩).1 hlt
  have hlast_lt : f ⟨F.card - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ - f ⟨0, hr⟩ < 2 * h := by
    have h1 := (hf_mem ⟨0, hr⟩).2.1
    have h2 := (hf_mem ⟨F.card - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).2.2
    linarith
  have hf0_ge : e₁ ≤ f ⟨0, hr⟩ := he₁_le _ (hf_mem ⟨0, hr⟩).1
  have hpow_le : (b ^ (F.card - 1) - 1) * e₁ < 2 * h := by
    have h1 := hf_pow (F.card - 1) (Nat.sub_lt hr Nat.zero_lt_one)
    have hpow_nonneg : 0 ≤ b ^ (F.card - 1) - 1 := by
      have : 1 ≤ b ^ (F.card - 1) := one_le_pow₀ hb.le
      linarith
    have h2 : (b ^ (F.card - 1) - 1) * e₁ ≤ (b ^ (F.card - 1) - 1) * f ⟨0, hr⟩ :=
      mul_le_mul_of_nonneg_left hf0_ge hpow_nonneg
    linarith
  have hpow_lt : b ^ (F.card - 1) < 1 + 2 * h / e₁ := by
    have hdiv : b ^ (F.card - 1) - 1 < 2 * h / e₁ := (lt_div_iff₀ he₁_pos).mpr hpow_le
    linarith
  have hlog_le : ((F.card - 1 : ℕ) : ℝ) * Real.log b ≤ Real.log (1 + 2 * h / e₁) := by
    have hpos1 : 0 < b ^ (F.card - 1) := pow_pos (by linarith) _
    have hlog := Real.log_le_log hpos1 hpow_lt.le
    simpa [Real.log_pow] using hlog
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hcard_le : (F.card : ℝ) ≤ 1 + Real.log (1 + 2 * h / e₁) / Real.log b := by
    have h1 : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_one]
    have h2 : (F.card : ℝ) - 1 ≤ Real.log (1 + 2 * h / e₁) / Real.log b := by
      rw [le_div_iff₀ hlogb, ← h1]
      exact hlog_le
    linarith
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard_le

theorem exists_maxBallCount_le_one_add_log_of_isLacunary {b : ℝ} (hb : 1 < b) {E : Set ℝ}
    (hE : IsLacunary b E) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      maxBallCount E h ≤ ENNReal.ofReal (C * (1 + Real.log h)) := by
  rcases Set.eq_empty_or_nonempty E with rfl | hne
  · refine ⟨1, zero_lt_one, fun h _hh ↦ ?_⟩
    simp [maxBallCount]
  obtain ⟨c, hc_pos, hc_le⟩ := (isLacunary_iff_bddBelow_pos hb E).mp hE |>.2.1 hne
  let M : ℝ := 1 + 2 / c
  have hM : 1 < M := by
    have : 0 < 2 / c := div_pos two_pos hc_pos
    dsimp [M]
    linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM.le
  let C : ℝ := 1 + (Real.log M + 1) / Real.log b
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := zero_lt_one.trans_le hh
  have hbound := maxBallCount_le_of_isLacunary hb hE hc_pos hc_le hh_pos
  have h1_le : 1 + 2 * h / c ≤ M * h := by
    dsimp [M]
    calc
      1 + 2 * h / c ≤ h + 2 * h / c := by linarith
      _ = (1 + 2 / c) * h := by ring
  have hlog_le : Real.log (1 + 2 * h / c) ≤ Real.log M + Real.log h := by
    have hpos : 0 < 1 + 2 * h / c := by positivity
    calc
      Real.log (1 + 2 * h / c) ≤ Real.log (M * h) := Real.log_le_log hpos h1_le
      _ = Real.log M + Real.log h := Real.log_mul (by linarith) hh_pos.ne'
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg hh
  have hle_rhs : 1 + Real.log (1 + 2 * h / c) / Real.log b ≤ C * (1 + Real.log h) := by
    have hdiv : Real.log (1 + 2 * h / c) / Real.log b ≤ (Real.log M + Real.log h) / Real.log b :=
      div_le_div_of_nonneg_right hlog_le hlogb.le
    have hsub : (Real.log M + Real.log h) / Real.log b ≤
        ((Real.log M + 1) / Real.log b) * (1 + Real.log h) := by
      rw [div_le_iff₀ hlogb]
      have h1 : (Real.log M + 1) / Real.log b * (1 + Real.log h) * Real.log b =
          (Real.log M + 1) * (1 + Real.log h) := by
        field_simp [hlogb.ne']
      rw [h1]
      nlinarith
    dsimp [C]
    nlinarith
  exact hbound.trans (ENNReal.ofReal_le_ofReal hle_rhs)

theorem upperBeurlingDensity_eq_zero_of_isLacunary {b : ℝ} (hb : 1 < b) {E : Set ℝ}
    (hE : IsLacunary b E) {u : ℝ} (hu : 0 < u) :
    upperBeurlingDensity u E = 0 := by
  obtain ⟨C, _hC_pos, hC⟩ := exists_maxBallCount_le_one_add_log_of_isLacunary hb hE
  rw [← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have htend1 : Filter.Tendsto (fun h : ℝ ↦ (1 : ℝ) / h ^ u) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hu)
  have htend2 : Filter.Tendsto (fun h : ℝ ↦ Real.log h / h ^ u) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hu).tendsto_div_nhds_zero
  have htend : Filter.Tendsto (fun h : ℝ ↦ C * (1 + Real.log h) / h ^ u) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ ↦ C * (1 / h ^ u + Real.log h / h ^ u))
        Filter.atTop (nhds (C * (0 + 0))) :=
      tendsto_const_nhds.mul (htend1.add htend2)
    rw [add_zero, mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards with h
    ring
  have hev : ∀ᶠ h in Filter.atTop, C * (1 + Real.log h) / h ^ u < (ε : ℝ) :=
    htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hev] with h hh hlt
  have h1 := hC h hh
  have hpow_pos : 0 < h ^ u := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
  calc
    maxBallCount E h / ENNReal.ofReal (h ^ u)
      ≤ ENNReal.ofReal (C * (1 + Real.log h)) / ENNReal.ofReal (h ^ u) := by gcongr
    _ = ENNReal.ofReal (C * (1 + Real.log h) / h ^ u) := by
        rw [ENNReal.ofReal_div_of_pos hpow_pos]
    _ ≤ ε := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hlt.le

theorem upperBeurlingDensity_insert_zero_eq_zero_of_isLacunary {b : ℝ} (hb : 1 < b) {E : Set ℝ}
    (hE : IsLacunary b E) {u : ℝ} (hu : 0 < u) :
    upperBeurlingDensity u (insert 0 E) = 0 := by
  have hins : insert (0 : ℝ) E = E ∪ ({0} : Set ℝ) := by
    ext x
    simp [or_comm]
  rw [hins]
  have hzero : upperBeurlingDensity u ({0} : Set ℝ) = 0 := by
    rw [← le_zero_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have htend : Filter.Tendsto (fun h : ℝ ↦ (1 : ℝ) / h ^ u) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hu)
    have hev : ∀ᶠ h in Filter.atTop, (1 : ℝ) / h ^ u < (ε : ℝ) :=
      htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hev] with h hh hlt
    have hle1 : maxBallCount ({0} : Set ℝ) h ≤ (1 : ℝ≥0∞) := by
      simpa using maxBallCount_le_coe_ncard (Set.finite_singleton (0 : ℝ)) h
    calc
      maxBallCount ({0} : Set ℝ) h / ENNReal.ofReal (h ^ u)
        ≤ ENNReal.ofReal 1 / ENNReal.ofReal (h ^ u) := by
          gcongr
          simp [hle1]
      _ = ENNReal.ofReal (1 / h ^ u) := by
          rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hh _)]
      _ ≤ ε := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hlt.le
  rw [upperBeurlingDensity_union_eq_of_eq_zero hzero]
  exact upperBeurlingDensity_eq_zero_of_isLacunary hb hE hu

/-! ### Digit Words, Numerical Evaluation, and Word Sequences -/

/-- Digit words of length `n` over the alphabet `{0, ..., m - 1}`. -/
abbrev DigitWord (m n : ℕ) := Fin n → Fin m

/-- The unique digit word of length `0`. -/
def emptyWord (m : ℕ) : DigitWord m 0 :=
  Fin.elim0

/-- Constant zero digit word `0^n` of length `n`. -/
def zeroWord (m n : ℕ) [NeZero m] : DigitWord m n :=
  fun _ ↦ 0

@[simp]
lemma zeroWord_apply (m n : ℕ) [NeZero m] (i : Fin n) : zeroWord m n i = 0 := rfl

/-- Concatenation `u v` of words `u : DigitWord m n₁` and `v : DigitWord m n₂`. -/
def appendWord {m n₁ n₂ : ℕ} (u : DigitWord m n₁) (v : DigitWord m n₂) :
    DigitWord m (n₁ + n₂) :=
  fun i ↦ if hi : i.1 < n₁ then u ⟨i.1, hi⟩ else v ⟨i.1 - n₁, by omega⟩

lemma appendWord_apply {m n₁ n₂ : ℕ} (u : DigitWord m n₁) (v : DigitWord m n₂)
    (i : Fin (n₁ + n₂)) :
    appendWord u v i = if hi : i.1 < n₁ then u ⟨i.1, hi⟩ else v ⟨i.1 - n₁, by omega⟩ := rfl

/-- Prefix of length `k ≤ n` of a word `w : DigitWord m n`. -/
def prefixWord {m n k : ℕ} (hk : k ≤ n) (w : DigitWord m n) : DigitWord m k :=
  fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- High-digit suffix of length `n - k` after deleting the first `k ≤ n` digits. -/
def suffixWord {m n k : ℕ} (hk : k ≤ n) (w : DigitWord m n) : DigitWord m (n - k) :=
  fun i ↦ w ⟨k + i.1, by omega⟩

/-- Padding a word of length `n` on the right by `r` zero digits. -/
def padZeroWord {m n : ℕ} [NeZero m] (r : ℕ) (w : DigitWord m n) : DigitWord m (n + r) :=
  appendWord w (zeroWord m r)

lemma padZeroWord_apply {m n : ℕ} [NeZero m] (r : ℕ) (w : DigitWord m n)
    (i : Fin (n + r)) :
    padZeroWord r w i = if hi : i.1 < n then w ⟨i.1, hi⟩ else 0 := by
  simp only [padZeroWord, appendWord, zeroWord]

@[simp]
theorem prefixWord_appendWord {m n₁ n₂ : ℕ} (u : DigitWord m n₁) (v : DigitWord m n₂) :
    prefixWord (Nat.le_add_right n₁ n₂) (appendWord u v) = u := by
  ext i
  simp [prefixWord, appendWord, i.2]

@[simp]
theorem suffixWord_appendWord {m n₁ n₂ : ℕ} (u : DigitWord m n₁) (v : DigitWord m n₂) :
    suffixWord (Nat.le_add_right n₁ n₂) (appendWord u v) =
      fun i ↦ v ⟨i.1, by omega⟩ := by
  ext i
  have hnot : ¬ (n₁ + i.1 < n₁) := by omega
  simp [suffixWord, appendWord, hnot]

@[simp]
theorem prefixWord_padZeroWord {m n : ℕ} [NeZero m] (r : ℕ) (w : DigitWord m n) :
    prefixWord (Nat.le_add_right n r) (padZeroWord r w) = w :=
  prefixWord_appendWord w (zeroWord m r)

theorem prefixWord_prefixWord {m n k₁ k₂ : ℕ} (h1 : k₁ ≤ k₂) (h2 : k₂ ≤ n)
    (w : DigitWord m n) :
    prefixWord h1 (prefixWord h2 w) = prefixWord (h1.trans h2) w :=
  rfl

/-- Normalized digit-map predicate: `0 = l 0 < l 1 < ... < l (m-1) ≤ q - 2` with `2 ≤ m < q`. -/
def IsNormalizedDigitMap (q m : ℕ) (l : Fin m → ℕ) : Prop :=
  2 ≤ m ∧ m < q ∧ StrictMono l ∧ (∀ h0 : 0 < m, l ⟨0, h0⟩ = 0) ∧ ∀ i : Fin m, l i ≤ q - 2

theorem IsNormalizedDigitMap.two_le_q {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) : 2 ≤ q := by
  have hm := hl.1
  have hmq := hl.2.1
  omega

theorem IsNormalizedDigitMap.neZero_m {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) : NeZero m :=
  ⟨by have hm := hl.1; omega⟩

theorem IsNormalizedDigitMap.l_zero {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    let _ := hl.neZero_m
    l 0 = 0 :=
  hl.2.2.2.1 (by have hm := hl.1; omega)

theorem IsNormalizedDigitMap.lt_q {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) (i : Fin m) : l i < q := by
  have h1 := hl.2.2.2.2 i
  have h2 : 2 ≤ q := hl.two_le_q
  omega

/-- Numerical base-`q` evaluation `T_n(J) = ∑_{r=0}^{n-1} l(J(r)) q^r`. -/
def wordEval (q : ℕ) {m n : ℕ} (l : Fin m → ℕ) (J : DigitWord m n) : ℕ :=
  ∑ r : Fin n, l (J r) * q ^ r.1

lemma wordEval_def (q : ℕ) {m n : ℕ} (l : Fin m → ℕ) (J : DigitWord m n) :
    wordEval q l J = ∑ r : Fin n, l (J r) * q ^ r.1 := rfl

lemma wordEval_cast_equiv {q m n₁ n₂ : ℕ} (h : n₁ = n₂) (l : Fin m → ℕ)
    (w : DigitWord m n₂) :
    wordEval q l (fun i : Fin n₁ ↦ w (Fin.cast h i)) = wordEval q l w := by
  subst h
  rfl

@[simp]
theorem wordEval_empty (q m : ℕ) (l : Fin m → ℕ) :
    wordEval q l (emptyWord m) = 0 := by
  simp [wordEval]

@[simp]
theorem wordEval_zeroWord (q m n : ℕ) [NeZero m] (l : Fin m → ℕ)
    (hl0 : l 0 = 0) :
    wordEval q l (zeroWord m n) = 0 := by
  simp [wordEval, zeroWord, hl0]

theorem wordEval_appendWord (q : ℕ) {m n₁ n₂ : ℕ} (l : Fin m → ℕ)
    (u : DigitWord m n₁) (v : DigitWord m n₂) :
    wordEval q l (appendWord u v) = wordEval q l u + q ^ n₁ * wordEval q l v := by
  unfold wordEval
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [appendWord, i.2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (n₁ + i.1 < n₁) := by omega
    simp only [appendWord, Fin.val_natAdd, hnot, ↓reduceDIte]
    have hsub : n₁ + i.1 - n₁ = i.1 := by omega
    simp only [hsub, pow_add]
    ring

@[simp]
theorem wordEval_padZeroWord (q : ℕ) {m n : ℕ} [NeZero m] (l : Fin m → ℕ)
    (hl0 : l 0 = 0) (r : ℕ) (w : DigitWord m n) :
    wordEval q l (padZeroWord r w) = wordEval q l w := by
  rw [padZeroWord, wordEval_appendWord, wordEval_zeroWord q m r l hl0, mul_zero, add_zero]

theorem wordEval_split (q : ℕ) {m n k : ℕ} (hk : k ≤ n) (l : Fin m → ℕ)
    (w : DigitWord m n) :
    wordEval q l w = wordEval q l (prefixWord hk w) + q ^ k * wordEval q l (suffixWord hk w) := by
  let w' : DigitWord m (k + (n - k)) := appendWord (prefixWord hk w) (suffixWord hk w)
  have hsum : wordEval q l w = wordEval q l w' := by
    let e : Fin n ≃ Fin (k + (n - k)) := (Fin.castOrderIso (by omega)).toEquiv
    unfold wordEval
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_val : (e.symm i).1 = i.1 := rfl
    by_cases hi : i.1 < k
    · have h1 : w (e.symm i) = w' i := by
        simp only [w', appendWord, prefixWord, hi, ↓reduceDIte]
        rfl
      have h2 : (e.symm i).1 = i.1 := hi_val
      rw [h1, h2]
    · have h1 : w (e.symm i) = w' i := by
        simp only [w', appendWord, suffixWord, hi, ↓reduceDIte]
        have hk_eq : (e.symm i).1 = k + (i.1 - k) := by
          rw [hi_val]
          omega
        congr 1
        exact Fin.ext hk_eq
      have h2 : (e.symm i).1 = i.1 := hi_val
      rw [h1, h2]
  rw [hsum]
  exact wordEval_appendWord q l (prefixWord hk w) (suffixWord hk w)

theorem mul_wordEval_le {q m n : ℕ} {l : Fin m → ℕ} (hq : 2 ≤ q)
    (hl : ∀ i : Fin m, l i ≤ q - 2) (J : DigitWord m n) :
    (q - 1) * wordEval q l J ≤ (q - 2) * (q ^ n - 1) := by
  induction n with
  | zero =>
    simp [wordEval]
  | succ n ih =>
    let u : DigitWord m n := fun i ↦ J i.castSucc
    let d : Fin m := J (Fin.last n)
    have hsplit : wordEval q l J = wordEval q l u + l d * q ^ n := by
      unfold wordEval
      rw [Fin.sum_univ_castSucc]
      rfl
    have hih := ih u
    have hd : l d ≤ q - 2 := hl d
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    have h1' : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q (by omega)
    rw [hsplit, mul_add]
    have hmul_d : (q - 1) * (l d * q ^ n) ≤ (q - 1) * ((q - 2) * q ^ n) := by
      gcongr
    have hpow_id : (q - 2) * (q ^ n - 1) + (q - 1) * ((q - 2) * q ^ n) =
        (q - 2) * (q ^ (n + 1) - 1) := by
      have hz0 : (((q - 2) * (q ^ n - 1) + (q - 1) * ((q - 2) * q ^ n) : ℕ) : ℤ) =
          (((q - 2) * (q ^ (n + 1) - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub h1,
          Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub h1']
        push_cast
        rw [pow_succ]
        ring
      exact Int.ofNat.inj hz0
    omega

theorem wordEval_lt_pow {q m n : ℕ} {l : Fin m → ℕ} (hq : 2 ≤ q)
    (hl : ∀ i : Fin m, l i ≤ q - 2) (J : DigitWord m n) :
    wordEval q l J < q ^ n := by
  have hmul := mul_wordEval_le hq hl J
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hmul_lt : (q - 1) * wordEval q l J < (q - 1) * q ^ n := by
    have hz0 : ((q - 1 : ℤ) * (wordEval q l J : ℤ)) ≤ (q - 2 : ℤ) * ((q ^ n : ℤ) - 1) := by
      have hnat : (((q - 1) * wordEval q l J : ℕ) : ℤ) ≤
          (((q - 2) * (q ^ n - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hmul
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q),
        Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub h1] at hnat
      simpa using hnat
    have hqn_pos : (1 : ℤ) ≤ (q : ℤ) ^ n := by exact_mod_cast h1
    have hz : ((q - 1 : ℤ) * (wordEval q l J : ℤ)) < (q - 1 : ℤ) * (q ^ n : ℤ) := by
      nlinarith
    have hnat_lt : (((q - 1) * wordEval q l J : ℕ) : ℤ) < (((q - 1) * q ^ n : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
      simpa using hz
    exact Int.ofNat_lt.mp hnat_lt
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

theorem wordEval_mod_pow {q m n k : ℕ} (hk : k ≤ n) {l : Fin m → ℕ}
    (hq : 2 ≤ q) (hl : ∀ i : Fin m, l i ≤ q - 2) (w : DigitWord m n) :
    wordEval q l w % q ^ k = wordEval q l (prefixWord hk w) := by
  rw [wordEval_split q hk l w, add_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (wordEval_lt_pow hq hl (prefixWord hk w))

theorem wordEval_div_pow {q m n k : ℕ} (hk : k ≤ n) {l : Fin m → ℕ}
    (hq : 2 ≤ q) (hl : ∀ i : Fin m, l i ≤ q - 2) (w : DigitWord m n) :
    wordEval q l w / q ^ k = wordEval q l (suffixWord hk w) := by
  rw [wordEval_split q hk l w, add_comm, Nat.mul_add_div (pow_pos (by omega) k),
    Nat.div_eq_of_lt (wordEval_lt_pow hq hl (prefixWord hk w)), add_zero]

theorem wordEval_sub_ge_of_lt_aux {q m n : ℕ} {l : Fin m → ℕ} (hq : 2 ≤ q)
    (hmono : StrictMono l) (hl : ∀ i : Fin m, l i ≤ q - 2)
    {J J' : DigitWord m n} {j : Fin n} (hj : J' j < J j)
    (hagree : ∀ i : Fin n, j < i → J i = J' i) :
    (q : ℝ) ^ j.1 + (q : ℝ) - 2 ≤
      ((q - 1 : ℕ) : ℝ) * ((wordEval q l J : ℝ) - (wordEval q l J' : ℝ)) := by
  let k : ℕ := j.1
  have hk_lt : k < n := j.2
  have hk_le : k ≤ n := hk_lt.le
  have hk1_le : k + 1 ≤ n := hk_lt
  have hsuff_eq : suffixWord hk1_le J = suffixWord hk1_le J' := by
    ext i
    exact congrArg Fin.val (hagree ⟨k + 1 + i.1, by omega⟩
      (Fin.mk_lt_mk.mpr (by dsimp [k]; omega)))
  have hsplit_J : wordEval q l J = wordEval q l (prefixWord hk_le J) +
      l (J j) * q ^ k + q ^ (k + 1) * wordEval q l (suffixWord hk1_le J) := by
    rw [wordEval_split q hk1_le l J]
    have hpre : wordEval q l (prefixWord hk1_le J) =
        wordEval q l (prefixWord hk_le J) + l (J j) * q ^ k := by
      unfold wordEval prefixWord
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hfin : (⟨k, hk_lt⟩ : Fin n) = j := Fin.ext rfl
      rw [hfin]
    rw [hpre]
  have hsplit_J' : wordEval q l J' = wordEval q l (prefixWord hk_le J') +
      l (J' j) * q ^ k + q ^ (k + 1) * wordEval q l (suffixWord hk1_le J') := by
    rw [wordEval_split q hk1_le l J']
    have hpre : wordEval q l (prefixWord hk1_le J') =
        wordEval q l (prefixWord hk_le J') + l (J' j) * q ^ k := by
      unfold wordEval prefixWord
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hfin : (⟨k, hk_lt⟩ : Fin n) = j := Fin.ext rfl
      rw [hfin]
    rw [hpre]
  have hdiff : (wordEval q l J : ℝ) - (wordEval q l J' : ℝ) =
      ((l (J j) : ℝ) - (l (J' j) : ℝ)) * (q : ℝ) ^ k +
        ((wordEval q l (prefixWord hk_le J) : ℝ) -
          (wordEval q l (prefixWord hk_le J') : ℝ)) := by
    rw [hsplit_J, hsplit_J', hsuff_eq]
    push_cast
    ring
  have hl_ge : (1 : ℝ) ≤ (l (J j) : ℝ) - (l (J' j) : ℝ) := by
    have hlt_nat : l (J' j) < l (J j) := hmono hj
    have hle_nat : l (J' j) + 1 ≤ l (J j) := hlt_nat
    have hle_r : ((l (J' j) + 1 : ℕ) : ℝ) ≤ (l (J j) : ℝ) := Nat.cast_le.mpr hle_nat
    push_cast at hle_r
    linarith
  have hpref_ub : ((q - 1 : ℕ) : ℝ) * (wordEval q l (prefixWord hk_le J') : ℝ) ≤
      ((q - 2 : ℕ) : ℝ) * ((q : ℝ) ^ k - 1) := by
    have hnat := mul_wordEval_le hq hl (prefixWord hk_le J')
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hreal : (((q - 1) * wordEval q l (prefixWord hk_le J') : ℕ) : ℝ) ≤
        (((q - 2) * (q ^ k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_pow] at hreal
    exact hreal
  have hq1_pos : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq0_pos : (0 : ℝ) ≤ (q : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  have hpref_nonneg : (0 : ℝ) ≤ (wordEval q l (prefixWord hk_le J) : ℝ) := Nat.cast_nonneg _
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hq2_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_two]
  rw [hdiff, mul_add]
  have hterm1 : ((q - 1 : ℕ) : ℝ) * (q : ℝ) ^ k ≤
      ((q - 1 : ℕ) : ℝ) * (((l (J j) : ℝ) - (l (J' j) : ℝ)) * (q : ℝ) ^ k) := by
    have h1 := mul_le_mul_of_nonneg_right hl_ge hq0_pos
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 hq1_pos
  have hterm2 : -(((q - 2 : ℕ) : ℝ) * ((q : ℝ) ^ k - 1)) ≤
      ((q - 1 : ℕ) : ℝ) * ((wordEval q l (prefixWord hk_le J) : ℝ) -
        (wordEval q l (prefixWord hk_le J') : ℝ)) := by
    have h1 := mul_nonneg hq1_pos hpref_nonneg
    linarith [hpref_ub, show ((q - 1 : ℕ) : ℝ) *
      ((wordEval q l (prefixWord hk_le J) : ℝ) - (wordEval q l (prefixWord hk_le J') : ℝ)) =
      ((q - 1 : ℕ) : ℝ) * (wordEval q l (prefixWord hk_le J) : ℝ) -
        ((q - 1 : ℕ) : ℝ) * (wordEval q l (prefixWord hk_le J') : ℝ) by ring]
  rw [hq_cast] at hterm1
  rw [hq2_cast] at hterm2
  change (q : ℝ) ^ k + (q : ℝ) - 2 ≤
    ((q - 1 : ℕ) : ℝ) * (((l (J j) : ℝ) - (l (J' j) : ℝ)) * (q : ℝ) ^ k) +
      ((q - 1 : ℕ) : ℝ) * ((wordEval q l (prefixWord hk_le J) : ℝ) -
        (wordEval q l (prefixWord hk_le J') : ℝ))
  have hterm2' : -(((q : ℝ) - 2) * ((q : ℝ) ^ k - 1)) ≤
      ((q - 1 : ℕ) : ℝ) * ((wordEval q l (prefixWord hk_le J) : ℝ) -
        (wordEval q l (prefixWord hk_le J') : ℝ)) := hterm2
  have hterm1' : ((q : ℝ) - 1) * (q : ℝ) ^ k ≤
      ((q - 1 : ℕ) : ℝ) * (((l (J j) : ℝ) - (l (J' j) : ℝ)) * (q : ℝ) ^ k) := by
    simpa [hq_cast] using hterm1
  have hid : ((q : ℝ) - 1) * (q : ℝ) ^ k - ((q : ℝ) - 2) * ((q : ℝ) ^ k - 1) =
      (q : ℝ) ^ k + (q : ℝ) - 2 := by ring
  linarith [hterm1', hterm2', hid]

theorem wordEval_sub_ge_of_ne {q m n : ℕ} {l : Fin m → ℕ} (hq : 2 ≤ q)
    (hmono : StrictMono l) (hl : ∀ i : Fin m, l i ≤ q - 2)
    {J J' : DigitWord m n} (hne : J ≠ J') :
    ∃ j : Fin n,
      (q : ℝ) ^ j.1 + (q : ℝ) - 2 ≤
        ((q - 1 : ℕ) : ℝ) * |(wordEval q l J : ℝ) - (wordEval q l J' : ℝ)| := by
  classical
  have hex : ∃ i : Fin n, J i ≠ J' i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ J i ≠ J' i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image id hSne
  have hjne : J j ≠ J' j := (Finset.mem_filter.mp hjS).2
  have hagree : ∀ i : Fin n, j < i → J i = J' i := by
    intro i hi
    by_contra hne_i
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
    exact (hjmax i hiS).not_gt hi
  refine ⟨j, ?_⟩
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · have hbound := wordEval_sub_ge_of_lt_aux hq hmono hl hlt (fun i hi ↦ (hagree i hi).symm)
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
    have hnonneg : (0 : ℝ) ≤ (q : ℝ) ^ j.1 + (q : ℝ) - 2 := by linarith
    have hpos_val : 0 < ((q - 1 : ℕ) : ℝ) * ((wordEval q l J' : ℝ) - (wordEval q l J : ℝ)) := by
      have : (0 : ℝ) < (q : ℝ) ^ j.1 + (q : ℝ) - 2 := by
        have : (2 : ℝ) < (q : ℝ) ^ j.1 + (q : ℝ) := by linarith
        linarith
      linarith
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q - 1)
    have hdiff_nonneg : (0 : ℝ) ≤ (wordEval q l J' : ℝ) - (wordEval q l J : ℝ) := by
      by_contra! hneg
      have hmul : ((q - 1 : ℕ) : ℝ) * ((wordEval q l J' : ℝ) - (wordEval q l J : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
      linarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    exact hbound
  · have hbound := wordEval_sub_ge_of_lt_aux hq hmono hl hgt hagree
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
    have hpos_val : 0 < ((q - 1 : ℕ) : ℝ) * ((wordEval q l J : ℝ) - (wordEval q l J' : ℝ)) := by
      have : (2 : ℝ) < (q : ℝ) ^ j.1 + (q : ℝ) := by linarith
      linarith
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q - 1)
    have hdiff_nonneg : (0 : ℝ) ≤ (wordEval q l J : ℝ) - (wordEval q l J' : ℝ) := by
      by_contra! hneg
      have hmul : ((q - 1 : ℕ) : ℝ) * ((wordEval q l J : ℝ) - (wordEval q l J' : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
      linarith
    rw [abs_of_nonneg hdiff_nonneg]
    exact hbound

theorem wordEval_injective {q m n : ℕ} {l : Fin m → ℕ} (hq : 2 ≤ q)
    (hmono : StrictMono l) (hl : ∀ i : Fin m, l i ≤ q - 2) :
    Function.Injective (wordEval q l : DigitWord m n → ℕ) := by
  intro J J' heq
  by_contra hne
  obtain ⟨j, hj⟩ := wordEval_sub_ge_of_ne hq hmono hl hne
  rw [heq, sub_self, abs_zero, mul_zero] at hj
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
  linarith

/-- Increasing word sequence (Definition 3.1). -/
def IsIncreasingWordSeq (m : ℕ) [NeZero m]
    (Jseq : ∀ n : ℕ, Set (DigitWord m n)) : Prop :=
  Jseq 0 = {emptyWord m} ∧
  (∀ n : ℕ, zeroWord m n ∈ Jseq n) ∧
  (∀ n : ℕ, ∀ w : DigitWord m n, w ∈ Jseq n → padZeroWord 1 w ∈ Jseq (n + 1)) ∧
  (∀ n : ℕ, ∀ w : DigitWord m n, w ∉ Jseq n → padZeroWord 1 w ∉ Jseq (n + 1))

/-- Prefix-closed word sequence (Definition 3.1). -/
def IsPrefixClosedWordSeq (m : ℕ) (Jseq : ∀ n : ℕ, Set (DigitWord m n)) : Prop :=
  ∀ n : ℕ, ∀ w : DigitWord m (n + 1), w ∈ Jseq (n + 1) → prefixWord (Nat.le_succ n) w ∈ Jseq n

theorem IsIncreasingWordSeq.padZeroWord_mem {m : ℕ} [NeZero m]
    {Jseq : ∀ n : ℕ, Set (DigitWord m n)} (hJ : IsIncreasingWordSeq m Jseq) :
    ∀ r n : ℕ, ∀ w : DigitWord m n, w ∈ Jseq n → padZeroWord r w ∈ Jseq (n + r) := by
  intro r
  induction r with
  | zero =>
    intro n w hw
    have hfun : padZeroWord 0 w = w := by
      ext i
      simp [padZeroWord, appendWord]
    simpa [hfun] using hw
  | succ r ih =>
    intro n w hw
    have hstep : padZeroWord 1 (padZeroWord r w) = padZeroWord (r + 1) w := by
      ext i
      by_cases hi1 : i.1 < n
      · simp [padZeroWord, appendWord, hi1, show i.1 < n + r by omega]
      · simp only [padZeroWord, appendWord, zeroWord, hi1, ↓reduceDIte]
        split_ifs <;> rfl
    rw [← hstep]
    exact hJ.2.2.1 (n + r) (padZeroWord r w) (ih n w hw)

theorem IsPrefixClosedWordSeq.prefixWord_mem {m : ℕ}
    {Jseq : ∀ n : ℕ, Set (DigitWord m n)} (hP : IsPrefixClosedWordSeq m Jseq) :
    ∀ {k n : ℕ} (hk : k ≤ n) (w : DigitWord m n), w ∈ Jseq n → prefixWord hk w ∈ Jseq k := by
  intro k n hk
  induction n with
  | zero =>
    intro w hw
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hfun : prefixWord (le_refl 0) w = w := rfl
    simpa [hfun] using hw
  | succ n ih =>
    intro w hw
    rcases hk.eq_or_lt with rfl | hlt
    · have hfun : prefixWord (le_refl (n + 1)) w = w := rfl
      simpa [hfun] using hw
    · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hlt
      have h1 := hP n w hw
      have h2 := ih hk_le (prefixWord (Nat.le_succ n) w) h1
      rwa [prefixWord_prefixWord hk_le (Nat.le_succ n) w] at h2

/-- Natural-number core spectrum `Λ(J) ∩ ℕ = ⋃ n, T_n(J_n)`. -/
def wordSpectrumNat (q : ℕ) {m : ℕ} (l : Fin m → ℕ)
    (Jseq : ∀ n : ℕ, Set (DigitWord m n)) : Set ℕ :=
  ⋃ n : ℕ, wordEval q l '' Jseq n

lemma wordSpectrumNat_def (q : ℕ) {m : ℕ} (l : Fin m → ℕ)
    (Jseq : ∀ n : ℕ, Set (DigitWord m n)) :
    wordSpectrumNat q l Jseq = ⋃ n : ℕ, wordEval q l '' Jseq n := rfl

/-- Real core spectrum `Λ(J) ⊆ ℝ` associated with a word sequence `(J_n)`. -/
def wordSpectrum (q : ℕ) {m : ℕ} (l : Fin m → ℕ)
    (Jseq : ∀ n : ℕ, Set (DigitWord m n)) : Set ℝ :=
  ((↑) : ℕ → ℝ) '' wordSpectrumNat q l Jseq

lemma wordSpectrum_def (q : ℕ) {m : ℕ} (l : Fin m → ℕ)
    (Jseq : ∀ n : ℕ, Set (DigitWord m n)) :
    wordSpectrum q l Jseq = ((↑) : ℕ → ℝ) '' wordSpectrumNat q l Jseq := rfl

/-- Full base-`q` digit evaluation image `Γ_n = T_n(Ω^n)` as a `Finset ℕ`. -/
def fullDigitFinset (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (n : ℕ) : Finset ℕ :=
  Finset.univ.image (wordEval q l : DigitWord m n → ℕ)

lemma fullDigitFinset_def (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (n : ℕ) :
    fullDigitFinset q l n = Finset.univ.image (wordEval q l : DigitWord m n → ℕ) := rfl

@[simp, grind =]
lemma mem_fullDigitFinset_iff (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (n x : ℕ) :
    x ∈ fullDigitFinset q l n ↔ ∃ w : DigitWord m n, wordEval q l w = x := by
  simp [fullDigitFinset_def]

theorem card_fullDigitFinset (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (n : ℕ)
    (hq : 2 ≤ q) (hmono : StrictMono l) (hl : ∀ i : Fin m, l i ≤ q - 2) :
    (fullDigitFinset q l n).card = m ^ n := by
  rw [fullDigitFinset, Finset.card_image_of_injective _ (wordEval_injective hq hmono hl)]
  simp [DigitWord]

theorem zero_mem_fullDigitFinset (q : ℕ) {m : ℕ} [NeZero m] (l : Fin m → ℕ)
    (hl0 : l 0 = 0) (n : ℕ) :
    0 ∈ fullDigitFinset q l n := by
  refine Finset.mem_image.mpr ⟨zeroWord m n, Finset.mem_univ _, ?_⟩
  exact wordEval_zeroWord q m n l hl0

/-- Full digit set `Γ = ⋃_{n ≥ 1} Γ_n ⊆ ℝ`. -/
def fullDigitSet (q : ℕ) {m : ℕ} (l : Fin m → ℕ) : Set ℝ :=
  ⋃ n ≥ 1, ((↑) : ℕ → ℝ) '' (fullDigitFinset q l n : Set ℕ)

theorem fullDigitSet_eq_wordSpectrum_univ (q : ℕ) {m : ℕ} [NeZero m] (l : Fin m → ℕ)
    (hl0 : l 0 = 0) :
    fullDigitSet q l = wordSpectrum q l (fun _ ↦ Set.univ) := by
  ext x
  simp only [fullDigitSet, wordSpectrum, wordSpectrumNat, fullDigitFinset,
    Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, _, y, ⟨w, rfl⟩, rfl⟩
    exact ⟨wordEval q l w, ⟨n, w, ⟨trivial, rfl⟩⟩, rfl⟩
  · rintro ⟨_, ⟨n, w, ⟨_, hw_eq⟩⟩, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, le_refl 1, 0, ⟨zeroWord m 1, wordEval_zeroWord q m 1 l hl0⟩, ?_⟩
      have hw0 : wordEval q l w = 0 := by
        rw [Subsingleton.elim w (emptyWord m), wordEval_empty]
      rw [← hw_eq, hw0, Nat.cast_zero]
    · exact ⟨n, hn, wordEval q l w, ⟨w, rfl⟩, by rw [hw_eq]⟩

/-- Similarity dimension `r_0 = log m / log q` for digit size `m` and base `q`. -/
def similarityDim (q m : ℕ) : ℝ :=
  Real.log m / Real.log q

theorem similarityDim_pos {q m : ℕ} (hm : 2 ≤ m) (hq : m < q) :
    0 < similarityDim q m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact div_pos (Real.log_pos hm1) (Real.log_pos hq1)

theorem similarityDim_lt_one {q m : ℕ} (hm : 2 ≤ m) (hq : m < q) :
    similarityDim q m < 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  rw [similarityDim, div_lt_one hlogq]
  exact Real.log_lt_log hm_pos (by exact_mod_cast hq)

theorem rpow_similarityDim {q m : ℕ} (hm : 2 ≤ m) (hq : m < q) :
    (q : ℝ) ^ similarityDim q m = m := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
  rw [Real.rpow_def_of_pos hq_pos, similarityDim]
  have hmul : Real.log q * (Real.log m / Real.log q) = Real.log m := by
    field_simp [hlogq]
  rw [hmul, Real.exp_log hm_pos]

/-- Digit-truncation closure predicate for `F ⊆ Γ_g` (Section 4.2). -/
def IsDigitTruncClosed (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (g : ℕ) (F : Finset ℕ) : Prop :=
  F ⊆ fullDigitFinset q l g ∧
  ∀ w : DigitWord m g, ∀ (k : ℕ) (hk : k ≤ g), wordEval q l w ∈ F →
    wordEval q l (prefixWord hk w) ∈ F

theorem isDigitTruncClosed_iff_mod_pow {q m g : ℕ} {l : Fin m → ℕ} (hl : IsNormalizedDigitMap q m l)
    (F : Finset ℕ) :
    IsDigitTruncClosed q l g F ↔
      F ⊆ fullDigitFinset q l g ∧ ∀ x ∈ F, ∀ k ≤ g, x % q ^ k ∈ F := by
  constructor
  · rintro ⟨hsub, hcl⟩
    refine ⟨hsub, fun x hx k hk ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (hsub hx)
    rw [wordEval_mod_pow hk hl.two_le_q hl.2.2.2.2 w]
    exact hcl w k hk hx
  · rintro ⟨hsub, hmod⟩
    refine ⟨hsub, fun w k hk hw ↦ ?_⟩
    rw [← wordEval_mod_pow hk hl.two_le_q hl.2.2.2.2 w]
    exact hmod (wordEval q l w) hw k hk

end Papers.arxiv_2610_26146
