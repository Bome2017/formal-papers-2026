module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Distribution Functions and Non-Increasing Rearrangements on Closed Intervals

This module formalizes the distribution function and non-increasing rearrangement on a compact
interval `[a, b]` and establishes the auxiliary real-analysis and measure-theoretic results
needed for the one-dimensional fractional Pólya–Szegő principle under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.03450».eDistributionFn`, `Papers.«arxiv-2607.03450».distributionFn`:
  extended and real distribution functions of `|f|` on `[a, b]`.
* `Papers.«arxiv-2607.03450».eNonincRearr`, `Papers.«arxiv-2607.03450».nonincRearr`:
  extended and real non-increasing rearrangements on `[0, b - a]`.
* `Papers.«arxiv-2607.03450».eDistributionFn_eq_measure_eNonincRearr`,
  `Papers.«arxiv-2607.03450».eDistributionFn_eq_measure_nonincRearr`:
  equimeasurability of `|f|` on `[a, b]` and its rearrangement on `[0, b - a]`.
* `Papers.«arxiv-2607.03450».measure_levelSet_eq_eNonincRearr`,
  `Papers.«arxiv-2607.03450».measure_levelSet_eq_nonincRearr`,
  `Papers.«arxiv-2607.03450».strictAntiOn_eNonincRearr_iff`,
  `Papers.«arxiv-2607.03450».strictAntiOn_nonincRearr_iff`,
  `Papers.«arxiv-2607.03450».eDistributionFn_nonincRearr_eq`:
  preservation of level-set measures and characterization of strict decrease.
* `Papers.«arxiv-2607.03450».continuousOn_nonincRearr_of_continuousOn`:
  continuity of `nonincRearr f a b` on `[0, b - a]` for continuous `f` on `[a, b]`.
* `Papers.«arxiv-2607.03450».abs_nonincRearr_sub_le`:
  uniform contraction of non-increasing rearrangement.
* `Papers.«arxiv-2607.03450».exists_Ioo_extremal_of_continuousOn`:
  existence of extremal open subintervals between two values of a continuous function.
* `Papers.«arxiv-2607.03450».exists_lipschitz_levelSet_measure_zero`:
  arbitrarily small Lipschitz perturbations killing all positive-measure level sets.
* `Papers.«arxiv-2607.03450».setIntegral_comp_nonincRearr_eq`:
  integral preservation under rearrangement for integrable compositions `φ ∘ |f|`.

## Source correspondence

* Section 2.1 (`Auxiliary results`, `decreasingLem`) in `PolyaSzegoNew.tex`.
* Section 2.2 (`mainLemma`) and Section 3 (`LipschitzApprox`, `simplePS-pf1`) in
  `PolyaSzegoNew.tex`.
* Section 4.3 (`A nonlinear Fredholm integral equation`) integral invariance in
  `PolyaSzegoNew.tex`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2607_03450

/-! ### Distribution function and non-increasing rearrangement -/

/-- The extended Lebesgue distribution function of `|f|` on `[a, b]`:
`y ↦ volume (Icc a b ∩ {x | y < |f x|})`. -/
@[expose]
def eDistributionFn (f : ℝ → ℝ) (a b y : ℝ) : ℝ≥0∞ :=
  volume (Icc a b ∩ {x | y < |f x|})

theorem eDistributionFn_def (f : ℝ → ℝ) (a b y : ℝ) :
    eDistributionFn f a b y = volume (Icc a b ∩ {x | y < |f x|}) := rfl

@[simp]
theorem eDistributionFn_abs (f : ℝ → ℝ) (a b y : ℝ) :
    eDistributionFn (fun x ↦ |f x|) a b y = eDistributionFn f a b y := by
  simp only [eDistributionFn, abs_abs]

theorem eDistributionFn_eq_measure_restrict (f : ℝ → ℝ) (a b y : ℝ) :
    eDistributionFn f a b y = (volume.restrict (Icc a b)) {x | y < |f x|} := by
  rw [eDistributionFn_def, Measure.restrict_apply' measurableSet_Icc, inter_comm]

theorem eDistributionFn_eq_ofReal (f : ℝ → ℝ) (a b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    eDistributionFn f a b y = volume (Icc a b ∩ {x | ENNReal.ofReal y < ENNReal.ofReal |f x|}) := by
  rw [eDistributionFn_def]
  have hset : Icc a b ∩ {x | y < |f x|} =
      Icc a b ∩ {x | ENNReal.ofReal y < ENNReal.ofReal |f x|} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro _
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).symm
  rw [hset]

theorem eDistributionFn_le_volume (f : ℝ → ℝ) (a b y : ℝ) :
    eDistributionFn f a b y ≤ ENNReal.ofReal (b - a) :=
  (measure_mono inter_subset_left).trans_eq Real.volume_Icc

theorem eDistributionFn_ne_top (f : ℝ → ℝ) (a b y : ℝ) :
    eDistributionFn f a b y ≠ ∞ :=
  (lt_of_le_of_lt (eDistributionFn_le_volume f a b y) ENNReal.ofReal_lt_top).ne

theorem eDistributionFn_antitone (f : ℝ → ℝ) (a b : ℝ) :
    Antitone (eDistributionFn f a b) := fun _ _ hxy ↦
  measure_mono (inter_subset_inter_right _ fun _ hx ↦ hxy.trans_lt hx)

theorem eDistributionFn_congr_ae {f g : ℝ → ℝ} {a b : ℝ}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) (y : ℝ) :
    eDistributionFn f a b y = eDistributionFn g a b y := by
  rw [eDistributionFn_eq_measure_restrict, eDistributionFn_eq_measure_restrict]
  refine measure_congr (h.mono fun x hx ↦ ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq, hx]

/-- The real-valued Lebesgue distribution function of `|f|` on `[a, b]`. -/
@[expose]
def distributionFn (f : ℝ → ℝ) (a b y : ℝ) : ℝ :=
  (eDistributionFn f a b y).toReal

theorem distributionFn_def (f : ℝ → ℝ) (a b y : ℝ) :
    distributionFn f a b y = (eDistributionFn f a b y).toReal := rfl

@[simp]
theorem distributionFn_nonneg (f : ℝ → ℝ) (a b y : ℝ) :
    0 ≤ distributionFn f a b y :=
  ENNReal.toReal_nonneg

@[simp]
theorem ofReal_distributionFn (f : ℝ → ℝ) (a b y : ℝ) :
    ENNReal.ofReal (distributionFn f a b y) = eDistributionFn f a b y :=
  ENNReal.ofReal_toReal (eDistributionFn_ne_top f a b y)

/-- The extended non-increasing rearrangement of `f` on `[a, b]`, evaluated at `t : ℝ`. -/
@[expose]
def eNonincRearr (f : ℝ → ℝ) (a b t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then
    essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b))
  else if t < b - a then
    sInf {y : ℝ≥0∞ | 0 < y ∧
      volume (Icc a b ∩ {x | y < ENNReal.ofReal |f x|}) < ENNReal.ofReal t}
  else
    essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b))

theorem eNonincRearr_def (f : ℝ → ℝ) (a b t : ℝ) :
    eNonincRearr f a b t =
      if t ≤ 0 then
        essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b))
      else if t < b - a then
        sInf {y : ℝ≥0∞ | 0 < y ∧
          volume (Icc a b ∩ {x | y < ENNReal.ofReal |f x|}) < ENNReal.ofReal t}
      else
        essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := rfl

@[simp]
theorem eNonincRearr_zero (f : ℝ → ℝ) (a b : ℝ) :
    eNonincRearr f a b 0 =
      essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := by
  simp [eNonincRearr]

theorem eNonincRearr_sub_eq_essInf (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    eNonincRearr f a b (b - a) =
      essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := by
  have hpos : 0 < b - a := sub_pos.2 hab
  simp [eNonincRearr, hpos.not_ge]

@[simp]
theorem eNonincRearr_abs (f : ℝ → ℝ) (a b t : ℝ) :
    eNonincRearr (fun x ↦ |f x|) a b t = eNonincRearr f a b t := by
  simp only [eNonincRearr, abs_abs]

/-- The real-valued non-increasing rearrangement of `f` on `[a, b]`. -/
@[expose]
def nonincRearr (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  (eNonincRearr f a b t).toReal

theorem nonincRearr_def (f : ℝ → ℝ) (a b t : ℝ) :
    nonincRearr f a b t = (eNonincRearr f a b t).toReal := rfl

@[simp]
theorem nonincRearr_nonneg (f : ℝ → ℝ) (a b t : ℝ) :
    0 ≤ nonincRearr f a b t :=
  ENNReal.toReal_nonneg

@[simp]
theorem nonincRearr_abs (f : ℝ → ℝ) (a b t : ℝ) :
    nonincRearr (fun x ↦ |f x|) a b t = nonincRearr f a b t := by
  simp only [nonincRearr, eNonincRearr_abs]

private lemma eNonincRearr_of_Ioo {f : ℝ → ℝ} {a b t : ℝ} (ht0 : 0 < t) (htb : t < b - a) :
    eNonincRearr f a b t =
      sInf {y : ℝ≥0∞ | 0 < y ∧
        (volume.restrict (Icc a b)) {x | y < ENNReal.ofReal |f x|} < ENNReal.ofReal t} := by
  rw [eNonincRearr_def, ite_eq_right ht0.not_ge, ite_eq_left htb]
  congr 2; ext y
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm]

theorem decreasingRearrangement_le_eNonincRearr (f : ℝ → ℝ) {a b t : ℝ}
    (ht0 : 0 < t) (htb : t < b - a) :
    (volume.restrict (Icc a b)).decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) t ≤
      eNonincRearr f a b t := by
  rw [eNonincRearr_of_Ioo ht0 htb]
  refine le_sInf fun y hy ↦ ?_
  rw [Measure.decreasingRearrangement_le_iff]
  exact hy.2.le

theorem eNonincRearr_le_decreasingRearr (f : ℝ → ℝ) {a b s t : ℝ}
    (hs0 : 0 < s) (hst : s < t) (htb : t < b - a) :
    eNonincRearr f a b t ≤
      (volume.restrict (Icc a b)).decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) s := by
  set μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  set y := μ.decreasingRearrangement g s
  rw [eNonincRearr_of_Ioo (hs0.trans hst) htb]
  have hy_meas : μ {x | y < g x} < ENNReal.ofReal t :=
    (μ.measure_setOf_decreasingRearrangement_lt_le g s).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hst)).2 hst)
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [hy0]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    refine sInf_le (mem_ofPred_eq.mpr ⟨ENNReal.coe_pos.2 hε, (measure_mono fun x hx ↦ ?_).trans_lt
      hy_meas⟩)
    exact mem_ofPred_eq.mpr (hy0 ▸ (bot_le : (0 : ℝ≥0∞) ≤ ε).trans_lt (mem_ofPred_eq.mp hx))
  · exact sInf_le (mem_ofPred_eq.mpr ⟨pos_iff_ne_zero.2 hy0, hy_meas⟩)

private lemma eNonincRearr_le_essSup_of_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (ht0 : 0 < t) (htb : t < b - a) :
    eNonincRearr f a b t ≤ essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := by
  set μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  set M := essSup g μ
  rw [eNonincRearr_of_Ioo ht0 htb]
  have hM : μ {x | M < g x} = 0 := meas_essSup_lt
  have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht0
  rcases eq_or_ne M 0 with hM0 | hM0
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [hM0, zero_add]
    refine sInf_le (mem_ofPred_eq.mpr ⟨ENNReal.coe_pos.2 hε, ?_⟩)
    exact (measure_mono_null (fun x hx ↦ mem_ofPred_eq.mpr
      (hM0 ▸ (bot_le : (0 : ℝ≥0∞) ≤ ε).trans_lt (mem_ofPred_eq.mp hx))) hM).trans_lt ht_pos
  · exact sInf_le (mem_ofPred_eq.mpr ⟨pos_iff_ne_zero.2 hM0, hM.trans_lt ht_pos⟩)

private lemma essInf_le_eNonincRearr_of_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (ht0 : 0 < t) (htb : t < b - a) :
    essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) ≤ eNonincRearr f a b t := by
  set μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  rw [eNonincRearr_of_Ioo ht0 htb]
  refine le_sInf fun y hy ↦ ?_
  have hlt_univ : μ {x | y < g x} < μ univ := by
    refine hy.2.trans_le ?_
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal htb.le
  have hnot_ae : μ {x | g x ≤ y} ≠ 0 := by
    intro hnull
    have hcov : {x | y < g x} ∪ {x | g x ≤ y} = univ := by
      ext x; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact lt_or_ge y (g x)
    have hle : μ univ ≤ μ {x | y < g x} := by
      calc μ univ = μ ({x | y < g x} ∪ {x | g x ≤ y}) := by rw [hcov]
        _ ≤ μ {x | y < g x} + μ {x | g x ≤ y} := measure_union_le _ _
        _ = μ {x | y < g x} := by rw [hnull, add_zero]
    exact hlt_univ.not_ge hle
  by_contra hlt
  rw [not_le, essInf_eq_sSup] at hlt
  obtain ⟨c, hc, hyc⟩ := lt_sSup_iff.1 hlt
  rw [mem_ofPred_eq] at hc
  exact hnot_ae (measure_mono_null (fun x (hx : g x ≤ y) ↦ hx.trans_lt hyc) hc)

theorem antitoneOn_eNonincRearr (f : ℝ → ℝ) (a b : ℝ) :
    AntitoneOn (eNonincRearr f a b) (Icc 0 (b - a)) := by
  intro s hs t ht hst
  rcases le_or_gt b a with hba | hab
  · have : s = t := by linarith [hs.1, ht.2, sub_nonpos.2 hba]
    rw [this]
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rw [eNonincRearr_zero, eNonincRearr_sub_eq_essInf f hab]
      have hne : (ae (volume.restrict (Icc a b))).NeBot := by
        rw [ae_neBot]
        intro hzero
        have hvol : volume (Icc a b) = 0 := by simpa [Measure.restrict_eq_zero] using hzero
        rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
        linarith
      exact Filter.liminf_le_limsup
    · rw [eNonincRearr_zero]
      exact eNonincRearr_le_essSup_of_Ioo hlt htb
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rw [eNonincRearr_sub_eq_essInf f hab]
      exact essInf_le_eNonincRearr_of_Ioo hs0 hlt
    · rw [eNonincRearr_of_Ioo hs0 (hlt.trans htb), eNonincRearr_of_Ioo (hs0.trans hlt) htb]
      refine sInf_le_sInf fun y hy ↦ ⟨hy.1, hy.2.trans ?_⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hlt)).2 hlt

theorem eNonincRearr_lt_top_of_bddAbove {f : ℝ → ℝ} {a b : ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    eNonincRearr f a b t < ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  have hsup : essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal M := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)
  have hle0 : eNonincRearr f a b t ≤ eNonincRearr f a b 0 :=
    antitoneOn_eNonincRearr f a b ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [eNonincRearr_zero] at hle0
  exact (hle0.trans hsup).trans_lt ENNReal.ofReal_lt_top

theorem ofReal_nonincRearr_eq {f : ℝ → ℝ} {a b : ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    ENNReal.ofReal (nonincRearr f a b t) = eNonincRearr f a b t :=
  ENNReal.ofReal_toReal (eNonincRearr_lt_top_of_bddAbove hbdd ht).ne

theorem antitoneOn_nonincRearr {f : ℝ → ℝ} {a b : ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) :
    AntitoneOn (nonincRearr f a b) (Icc 0 (b - a)) := fun _ hs _ ht hst ↦
  ENNReal.toReal_mono (eNonincRearr_lt_top_of_bddAbove hbdd hs).ne
    (antitoneOn_eNonincRearr f a b hs ht hst)

/-! ### Equimeasurability -/

private lemma lt_eNonincRearr_of_Ioo_iff {f : ℝ → ℝ} {a b t : ℝ} (ht0 : 0 < t)
    (htb : t < b - a) {c : ℝ≥0∞} :
    c < eNonincRearr f a b t ↔
      ∃ d, c < d ∧
        ENNReal.ofReal t ≤ (volume.restrict (Icc a b)) {x | d < ENNReal.ofReal |f x|} := by
  rw [eNonincRearr_of_Ioo ht0 htb]
  set S : Set ℝ≥0∞ :=
    {y | 0 < y ∧ (volume.restrict (Icc a b)) {x | y < ENNReal.ofReal |f x|} < ENNReal.ofReal t}
  constructor
  · intro hc
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    refine ⟨d, hcd, not_lt.1 fun hlt ↦ (sInf_le (⟨(bot_le : (0 : ℝ≥0∞) ≤ c).trans_lt hcd, hlt⟩ :
      d ∈ S)).not_gt hd⟩
  · rintro ⟨d, hcd, hd⟩
    refine hcd.trans_le (le_sInf fun y hy ↦ not_lt.1 fun hlt ↦ ?_)
    exact (hd.trans (measure_mono fun x hx ↦ hlt.trans hx)).not_gt hy.2

/-- Equimeasurability of `|f|` on `[a, b]` and its extended rearrangement on `[0, b - a]`. -/
theorem eDistributionFn_eq_measure_eNonincRearr (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    {s : ℝ} (hs : 0 ≤ s) :
    eDistributionFn f a b s =
      volume (Icc 0 (b - a) ∩ {t | ENNReal.ofReal s < eNonincRearr f a b t}) := by
  rw [eDistributionFn_eq_ofReal f a b hs]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [sub_self, Icc_self]
    rw [measure_mono_null inter_subset_left (by simp),
      measure_mono_null inter_subset_left (by simp)]
  set μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  set c := ENNReal.ofReal s
  set m := μ {x | c < g x}
  have hm_eq : volume (Icc a b ∩ {x | c < g x}) = m := by
    dsimp only [m, μ]; rw [Measure.restrict_apply' measurableSet_Icc, inter_comm]
  have hm_le : m ≤ ENNReal.ofReal (b - a) :=
    hm_eq ▸ (measure_mono inter_subset_left).trans_eq Real.volume_Icc
  have hm_ne_top : m ≠ ⊤ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hm_real_le : m.toReal ≤ b - a :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hab)).1
      (by simpa [ENNReal.ofReal_toReal hm_ne_top] using hm_le)
  have hIoo_Icc : ∀ S : Set ℝ, volume (Icc 0 (b - a) ∩ S) = volume (Ioo 0 (b - a) ∩ S) := by
    intro S
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left S Ioo_subset_Icc_self))
    have hsub : Icc 0 (b - a) ∩ S ⊆ (Ioo 0 (b - a) ∩ S) ∪ ({0, b - a} : Set ℝ) := by
      rintro t ⟨ht, htS⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le ht.2 with rfl | htb
      · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨⟨ht0, htb⟩, htS⟩
    have hnull : volume ({0, b - a} : Set ℝ) = 0 :=
      (by simp : ({0, b - a} : Set ℝ).Finite).measure_zero volume
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  rw [hm_eq, hIoo_Icc]
  refine le_antisymm ?_ ?_
  · have hsub : Ioo 0 (b - a) ∩ {t | c < μ.decreasingRearrangement g t} ⊆
        Ioo 0 (b - a) ∩ {t | c < eNonincRearr f a b t} := fun t ⟨ht, hct⟩ ↦
      ⟨ht, hct.trans_le (decreasingRearrangement_le_eNonincRearr f ht.1 ht.2)⟩
    have hset : Ioo 0 (b - a) ∩ {t | c < μ.decreasingRearrangement g t} = Ioo 0 m.toReal := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, Measure.lt_decreasingRearrangement_iff]
      exact ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hm_ne_top).1 hlt⟩,
        fun ⟨ht0, htm⟩ ↦ ⟨⟨ht0, htm.trans_le hm_real_le⟩,
          (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hm_ne_top).2 htm⟩⟩
    calc m = ENNReal.ofReal (m.toReal - 0) := by rw [sub_zero, ENNReal.ofReal_toReal hm_ne_top]
      _ = volume (Ioo 0 m.toReal) := Real.volume_Ioo.symm
      _ = volume (Ioo 0 (b - a) ∩ {t | c < μ.decreasingRearrangement g t}) := by rw [hset]
      _ ≤ volume (Ioo 0 (b - a) ∩ {t | c < eNonincRearr f a b t}) := measure_mono hsub
  · have hsub : Ioo 0 (b - a) ∩ {t | c < eNonincRearr f a b t} ⊆ Ioc 0 m.toReal := by
      rintro t ⟨ht, hct⟩
      obtain ⟨d, hcd, hd⟩ := (lt_eNonincRearr_of_Ioo_iff ht.1 ht.2).1 hct
      exact ⟨ht.1, (ENNReal.ofReal_le_iff_le_toReal hm_ne_top).1
        (hd.trans (measure_mono fun x hx ↦ hcd.trans hx))⟩
    calc volume (Ioo 0 (b - a) ∩ {t | c < eNonincRearr f a b t})
          ≤ volume (Ioc 0 m.toReal) := measure_mono hsub
      _ = ENNReal.ofReal (m.toReal - 0) := Real.volume_Ioc
      _ = m := by rw [sub_zero, ENNReal.ofReal_toReal hm_ne_top]

/-- Equimeasurability of `|f|` on `[a, b]` and its real rearrangement `nonincRearr f a b`
on `[0, b - a]`. -/
theorem eDistributionFn_eq_measure_nonincRearr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) {s : ℝ} (hs : 0 ≤ s) :
    eDistributionFn f a b s =
      volume (Icc 0 (b - a) ∩ {t | s < nonincRearr f a b t}) := by
  rw [eDistributionFn_eq_measure_eNonincRearr f hab hs]
  congr 1; ext t
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro ht
  rw [← ofReal_nonincRearr_eq hbdd ht]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs

/-! ### Level-set measures and strict monotonicity -/

private lemma ordConnected_Icc_inter_eNonincRearr_lt (f : ℝ → ℝ) (a b : ℝ) (c : ℝ≥0∞) :
    (Icc 0 (b - a) ∩ {t | c < eNonincRearr f a b t}).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ⟨⟨ht₁.1.1.trans ht.1, ht.2.trans ht₂.1.2⟩, ?_⟩⟩
  exact ht₂.2.trans_le (antitoneOn_eNonincRearr f a b ⟨ht₁.1.1.trans ht.1, ht.2.trans ht₂.1.2⟩
    ht₂.1 ht.2)

/-- Preservation of level-set measures between `|f|` and its extended non-increasing
rearrangement. -/
theorem measure_levelSet_eq_eNonincRearr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {y : ℝ} (hy : 0 ≤ y) :
    volume (Icc a b ∩ {x | |f x| = y}) =
      volume (Icc 0 (b - a) ∩ {t | eNonincRearr f a b t = ENNReal.ofReal y}) := by
  set μ := volume.restrict (Icc a b)
  set g := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have hg_ae : f =ᵐ[μ] g := hf.ae_eq_mk
  have hg_abs_meas : Measurable fun x ↦ |g x| := continuous_abs.measurable.comp hg_meas
  have hlevel_mk : volume (Icc a b ∩ {x | |f x| = y}) = μ {x | |g x| = y} := by
    rw [inter_comm (Icc a b), ← Measure.restrict_apply' measurableSet_Icc]
    refine measure_congr (hg_ae.mono fun x hx ↦ ?_)
    rw [mem_ofPred_eq, mem_ofPred_eq, hx]
  have heDist_mk : ∀ r : ℝ, eDistributionFn f a b r = μ {x | r < |g x|} := fun r ↦ by
    rw [eDistributionFn_congr_ae hg_ae r, eDistributionFn_eq_measure_restrict]
  rw [hlevel_mk]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [ENNReal.ofReal_zero]
    have hset_L : {x | |g x| = 0} = {x | 0 < |g x|}ᶜ := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (abs_nonneg _)⟩
    have hset_R : Icc 0 (b - a) ∩ {t | eNonincRearr f a b t = 0} =
        Icc 0 (b - a) \ (Icc 0 (b - a) ∩ {t | 0 < eNonincRearr f a b t}) := by
      ext t; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨ht, heq⟩ ↦ ⟨ht, fun h ↦ h.2.ne' heq⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨ht, le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨ht, hlt⟩) bot_le⟩⟩
    have hm_L : MeasurableSet {x | 0 < |g x|} := measurableSet_lt measurable_const hg_abs_meas
    have hm_R : MeasurableSet (Icc 0 (b - a) ∩ {t | 0 < eNonincRearr f a b t}) :=
      (ordConnected_Icc_inter_eNonincRearr_lt f a b 0).measurableSet
    have hfin_L : μ {x | 0 < |g x|} ≠ ⊤ := heDist_mk 0 ▸ eDistributionFn_ne_top f a b 0
    have hfin_R : volume (Icc 0 (b - a) ∩ {t | 0 < eNonincRearr f a b t}) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
        ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)
    rw [hset_L, measure_compl hm_L hfin_L, hset_R,
      measure_sdiff inter_subset_left hm_R.nullMeasurableSet hfin_R]
    have huniv : μ univ = volume (Icc 0 (b - a)) := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
        Real.volume_Icc, sub_zero]
    have hzero : μ {x | 0 < |g x|} =
        volume (Icc 0 (b - a) ∩ {t | 0 < eNonincRearr f a b t}) := by
      rw [← heDist_mk 0, eDistributionFn_eq_measure_eNonincRearr f hab le_rfl, ENNReal.ofReal_zero]
    rw [huniv, hzero]
  · let u : ℕ → ℝ := fun n ↦ y - y / ((n : ℝ) + 2)
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
      have : y / ((n : ℝ) + 2) < y := div_lt_self hy_pos (by linarith)
      linarith
    have hu_lt : ∀ n : ℕ, u n < y := fun n ↦ by
      have : 0 < y / ((n : ℝ) + 2) := div_pos hy_pos (by positivity)
      linarith
    have hu_mono : Monotone u := fun m n hmn ↦ by
      have hdiv : y / ((n : ℝ) + 2) ≤ y / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left hy_pos.le (by positivity) (by gcongr)
      dsimp [u]; linarith
    have hu_lim : Tendsto u atTop (𝓝 y) := by
      have hsub : Tendsto (fun n : ℕ ↦ y - y / ((n : ℝ) + 2)) atTop (𝓝 (y - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [u, sub_zero] using hsub
    have hL_inter : {x | y ≤ |g x|} = ⋂ n : ℕ, {x | u n < |g x|} := by
      ext x; simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h n ↦ (hu_lt n).trans_le h,
        fun h ↦ le_of_tendsto_of_tendsto' hu_lim tendsto_const_nhds fun n ↦ (h n).le⟩
    have hL_meas_ge : μ {x | y ≤ |g x|} = ⨅ n : ℕ, eDistributionFn f a b (u n) := by
      rw [hL_inter, Antitone.measure_iInter (fun _ _ hmn _ hx ↦ (hu_mono hmn).trans_lt hx)
        (fun n ↦ (measurableSet_lt measurable_const hg_abs_meas).nullMeasurableSet)
        ⟨0, by rw [← heDist_mk]; exact eDistributionFn_ne_top f a b (u 0)⟩]
      simp_rw [heDist_mk]
    have hL_eq : {x | |g x| = y} = {x | y ≤ |g x|} \ {x | y < |g x|} := by
      ext x; simp only [Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.ge, h.not_gt⟩, fun h ↦ le_antisymm (not_lt.1 h.2) h.1⟩
    have hL_final : μ {x | |g x| = y} =
        (⨅ n : ℕ, eDistributionFn f a b (u n)) - eDistributionFn f a b y := by
      rw [hL_eq, measure_sdiff (fun _ hx ↦ le_of_lt hx)
        (measurableSet_lt measurable_const hg_abs_meas).nullMeasurableSet
        (heDist_mk y ▸ eDistributionFn_ne_top f a b y), hL_meas_ge, heDist_mk y]
    have hc_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop (𝓝 (ENNReal.ofReal y)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu_lim
    have hR_inter : Icc 0 (b - a) ∩ {t | ENNReal.ofReal y ≤ eNonincRearr f a b t} =
        ⋂ n : ℕ, Icc 0 (b - a) ∩ {t | ENNReal.ofReal (u n) < eNonincRearr f a b t} := by
      ext t; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun ⟨ht, hle⟩ n ↦ ⟨ht, ?_⟩,
        fun h ↦ ⟨(h 0).1, le_of_tendsto_of_tendsto' hc_tend tendsto_const_nhds fun n ↦ (h n).2.le⟩⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff hy_pos).2 (hu_lt n)).trans_le hle
    have hR_anti : Antitone fun n : ℕ ↦
        Icc 0 (b - a) ∩ {t | ENNReal.ofReal (u n) < eNonincRearr f a b t} := by
      intro _ _ hmn _ h
      refine ⟨h.1, mem_ofPred_eq.mpr ?_⟩
      exact (ENNReal.ofReal_le_ofReal (hu_mono hmn)).trans_lt (mem_ofPred_eq.mp h.2)
    have hR_meas_ge : volume (Icc 0 (b - a) ∩ {t | ENNReal.ofReal y ≤ eNonincRearr f a b t}) =
        ⨅ n : ℕ, eDistributionFn f a b (u n) := by
      rw [hR_inter, hR_anti.measure_iInter
        (fun n ↦ (ordConnected_Icc_inter_eNonincRearr_lt f a b _).measurableSet.nullMeasurableSet)
        ⟨0, ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
          ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)⟩]
      exact iInf_congr fun n ↦ (eDistributionFn_eq_measure_eNonincRearr f hab (hu_pos n).le).symm
    have hR_eq : Icc 0 (b - a) ∩ {t | eNonincRearr f a b t = ENNReal.ofReal y} =
        (Icc 0 (b - a) ∩ {t | ENNReal.ofReal y ≤ eNonincRearr f a b t}) \
          (Icc 0 (b - a) ∩ {t | ENNReal.ofReal y < eNonincRearr f a b t}) := by
      ext t; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨ht, heq⟩ ↦ ⟨⟨ht, heq.ge⟩, fun h ↦ h.2.ne' heq⟩,
        fun ⟨⟨ht, hle⟩, hnot⟩ ↦ ⟨ht, le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨ht, hlt⟩) hle⟩⟩
    have hR_fin : volume (Icc 0 (b - a) ∩ {t | ENNReal.ofReal y < eNonincRearr f a b t}) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
        ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)
    have hR_sub : Icc 0 (b - a) ∩ {t | ENNReal.ofReal y < eNonincRearr f a b t} ⊆
        Icc 0 (b - a) ∩ {t | ENNReal.ofReal y ≤ eNonincRearr f a b t} := by
      intro _ h
      exact ⟨h.1, mem_ofPred_eq.mpr (mem_ofPred_eq.mp h.2).le⟩
    have hR_final : volume (Icc 0 (b - a) ∩ {t | eNonincRearr f a b t = ENNReal.ofReal y}) =
        (⨅ n : ℕ, eDistributionFn f a b (u n)) - eDistributionFn f a b y := by
      rw [hR_eq, measure_sdiff hR_sub
        (ordConnected_Icc_inter_eNonincRearr_lt f a b _).measurableSet.nullMeasurableSet hR_fin,
        hR_meas_ge, ← eDistributionFn_eq_measure_eNonincRearr f hab hy]
    rw [hL_final, hR_final]

/-- Preservation of level-set measures between `|f|` and `nonincRearr f a b` for bounded
measurable functions on `[a, b]`. -/
theorem measure_levelSet_eq_nonincRearr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEMeasurable f (volume.restrict (Icc a b)))
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) {y : ℝ} (hy : 0 ≤ y) :
    volume (Icc a b ∩ {x | |f x| = y}) =
      volume (Icc 0 (b - a) ∩ {t | nonincRearr f a b t = y}) := by
  rw [measure_levelSet_eq_eNonincRearr hab hf hy]
  congr 1; ext t
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro ht
  rw [← ofReal_nonincRearr_eq hbdd ht, ENNReal.ofReal_eq_ofReal_iff (nonincRearr_nonneg _ _ _ _) hy]

private lemma eNonincRearr_lt_top_of_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {t : ℝ} (ht0 : 0 < t) (htb : t < b - a) :
    eNonincRearr f a b t < ⊤ := by
  set μ := volume.restrict (Icc a b)
  set g := hf.mk f
  have hg_abs_meas : Measurable fun x ↦ |g x| := continuous_abs.measurable.comp hf.measurable_mk
  have hinter_empty : (⋂ n : ℕ, {x | (n : ℝ) < |g x|}) = ∅ := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge |g x|
  have hfin0 : μ {x | ((0 : ℕ) : ℝ) < |g x|} ≠ ∞ := by
    rw [Nat.cast_zero, ← eDistributionFn_eq_measure_restrict]
    exact eDistributionFn_ne_top g a b 0
  have htend : ⨅ n : ℕ, μ {x | (n : ℝ) < |g x|} = 0 := by
    rw [← Antitone.measure_iInter (fun _ _ hmn _ hx ↦ (Nat.cast_le.2 hmn).trans_lt hx)
      (fun n ↦ (measurableSet_lt measurable_const hg_abs_meas).nullMeasurableSet) ⟨0, hfin0⟩,
      hinter_empty, measure_empty]
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 (htend ▸ ENNReal.ofReal_pos.2 ht0)
  have hlt_n1 :
      volume (Icc a b ∩ {x | ENNReal.ofReal ((n : ℝ) + 1) < ENNReal.ofReal |f x|}) <
        ENNReal.ofReal t := by
    calc volume (Icc a b ∩ {x | ENNReal.ofReal ((n : ℝ) + 1) < ENNReal.ofReal |f x|})
          ≤ volume (Icc a b ∩ {x | ENNReal.ofReal (n : ℝ) < ENNReal.ofReal |f x|}) :=
        measure_mono (inter_subset_inter_right _ fun _ hx ↦
          (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hx)
      _ = μ {x | (n : ℝ) < |g x|} := by
        rw [← eDistributionFn_eq_ofReal f a b n.cast_nonneg,
          eDistributionFn_congr_ae hf.ae_eq_mk n, eDistributionFn_eq_measure_restrict]
      _ < ENNReal.ofReal t := hn
  rw [eNonincRearr_def, ite_eq_right ht0.not_ge, ite_eq_left htb]
  exact (sInf_le (mem_ofPred_eq.mpr ⟨by positivity, hlt_n1⟩)).trans_lt ENNReal.ofReal_lt_top

private lemma eNonincRearr_lt_top_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : AEMeasurable f (volume.restrict (Icc a b))) {t : ℝ} (ht0 : 0 < t) :
    eNonincRearr f a b t < ⊤ := by
  rcases lt_or_ge t (b - a) with htb | htb
  · exact eNonincRearr_lt_top_of_Ioo hf ht0 htb
  · set t' := (b - a) / 2
    have ht'0 : 0 < t' := half_pos (sub_pos.2 hab)
    have ht'b : t' < b - a := half_lt_self (sub_pos.2 hab)
    have hle_m : eNonincRearr f a b t ≤ eNonincRearr f a b t' := by
      rw [eNonincRearr_def, ite_eq_right ht0.not_ge, ite_eq_right htb.not_gt]
      exact essInf_le_eNonincRearr_of_Ioo ht'0 ht'b
    exact hle_m.trans_lt (eNonincRearr_lt_top_of_Ioo hf ht'0 ht'b)

/-- Strict decrease of `eNonincRearr f a b` on `[0, b - a]` is equivalent to every level set
`{x ∈ [a, b] | |f x| = y}` (`y ≥ 0`) having measure zero. -/
theorem strictAntiOn_eNonincRearr_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEMeasurable f (volume.restrict (Icc a b))) :
    StrictAntiOn (eNonincRearr f a b) (Icc 0 (b - a)) ↔
      ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | |f x| = y}) = 0 := by
  constructor
  · intro hstrict y hy
    rw [measure_levelSet_eq_eNonincRearr hab hf hy]
    refine Set.Subsingleton.measure_zero (fun t₁ ht₁ t₂ ht₂ ↦ by_contra fun hne ↦ ?_) volume
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hstrict ht₁.1 ht₂.1 hlt).ne' (ht₁.2.trans ht₂.2.symm)
    · exact (hstrict ht₂.1 ht₁.1 hlt).ne' (ht₂.2.trans ht₁.2.symm)
  · intro hzero s hs t ht hst
    have hab_lt : a < b := by
      by_contra hba
      have heq : a = b := le_antisymm hab (not_lt.1 hba)
      subst heq; linarith [hs.1, ht.2]
    refine lt_of_le_of_ne (antitoneOn_eNonincRearr f a b hs ht hst.le) fun heq ↦ ?_
    have ht_top : eNonincRearr f a b t < ⊤ :=
      eNonincRearr_lt_top_of_pos hab_lt hf (hs.1.trans_lt hst)
    set y := (eNonincRearr f a b t).toReal
    have hc_eq : ENNReal.ofReal y = eNonincRearr f a b t := ENNReal.ofReal_toReal ht_top.ne
    have hIcc_sub : Icc s t ⊆ Icc 0 (b - a) ∩ {u | eNonincRearr f a b u = ENNReal.ofReal y} := by
      intro u hu
      have hu_I : u ∈ Icc 0 (b - a) := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      exact ⟨hu_I, hc_eq.symm ▸ le_antisymm (heq ▸ antitoneOn_eNonincRearr f a b hs hu_I hu.1)
        (antitoneOn_eNonincRearr f a b hu_I ht hu.2)⟩
    have hpos_vol : (0 : ℝ≥0∞) < volume (Icc s t) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; exact sub_pos.2 hst
    have hzero_vol : volume (Icc s t) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume (Icc s t)
            ≤ volume (Icc 0 (b - a) ∩ {u | eNonincRearr f a b u = ENNReal.ofReal y}) :=
          measure_mono hIcc_sub
        _ = volume (Icc a b ∩ {x | |f x| = y}) :=
          (measure_levelSet_eq_eNonincRearr hab hf ENNReal.toReal_nonneg).symm
        _ = 0 := hzero y ENNReal.toReal_nonneg
    exact hpos_vol.ne' hzero_vol

/-- Strict decrease of `nonincRearr f a b` on `[0, b - a]` for bounded measurable `f` is
equivalent to every level set `{x ∈ [a, b] | |f x| = y}` (`y ≥ 0`) having measure zero. -/
theorem strictAntiOn_nonincRearr_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEMeasurable f (volume.restrict (Icc a b)))
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) :
    StrictAntiOn (nonincRearr f a b) (Icc 0 (b - a)) ↔
      ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | |f x| = y}) = 0 := by
  rw [← strictAntiOn_eNonincRearr_iff hab hf]
  constructor
  · intro h s hs t ht hst
    rw [← ofReal_nonincRearr_eq hbdd hs, ← ofReal_nonincRearr_eq hbdd ht]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (nonincRearr_nonneg _ _ _ _)).2 (h hs ht hst)
  · intro h s hs t ht hst
    exact (ENNReal.toReal_lt_toReal (eNonincRearr_lt_top_of_bddAbove hbdd ht).ne
      (eNonincRearr_lt_top_of_bddAbove hbdd hs).ne).2 (h hs ht hst)

/-- When `f ≥ 0` is continuous on `[a, b]` (`a < b`) and all its level sets have measure zero,
`eDistributionFn f a b (nonincRearr f a b t) = ENNReal.ofReal t` for every `t ∈ [0, b - a]`. -/
theorem eDistributionFn_nonincRearr_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | f x = y}) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    eDistributionFn f a b (nonincRearr f a b t) = ENNReal.ofReal t := by
  have hmeas : AEMeasurable f (volume.restrict (Icc a b)) := hf.aemeasurable measurableSet_Icc
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  have hzero_abs : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | |f x| = y}) = 0 := by
    intro y hy
    have hset : Icc a b ∩ {x | |f x| = y} = Icc a b ∩ {x | f x = y} := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
      intro hx; rw [abs_of_nonneg (hf_nonneg x hx)]
    rw [hset]; exact hzero y hy
  have hstrict : StrictAntiOn (nonincRearr f a b) (Icc 0 (b - a)) :=
    (strictAntiOn_nonincRearr_iff hab.le hmeas hbdd).2 hzero_abs
  rw [eDistributionFn_eq_measure_nonincRearr hab.le hbdd (nonincRearr_nonneg _ _ _ _)]
  have hset : Icc 0 (b - a) ∩ {s | nonincRearr f a b t < nonincRearr f a b s} = Ico 0 t := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_Ico]
    refine ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs.1, not_le.1 fun hts ↦ ?_⟩,
      fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.le.trans ht.2⟩, hstrict ⟨hs0, hst.le.trans ht.2⟩ ht hst⟩⟩
    exact (antitoneOn_nonincRearr hbdd ht hs hts).not_gt hlt
  rw [hset, Real.volume_Ico, sub_zero]

/-! ### Continuity and uniform contraction -/

private lemma pos_measure_Ioo_of_continuousWithinAt {h : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Icc a b) (hcont : ContinuousWithinAt h (Icc a b) x₀) {P : ℝ → Prop}
    (hP_open : IsOpen {y | P y}) (hx₀P : P (h x₀)) :
    0 < volume (Ioo a b ∩ {x | P (h x)}) := by
  have hev : ∀ᶠ x in 𝓝[Icc a b] x₀, P (h x) := hcont.eventually (hP_open.mem_nhds hx₀P)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hclo : x₀ ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx₀
  obtain ⟨y, hy_Ioo, hy_ball⟩ := Metric.mem_closure_iff.1 hclo δ hδ
  have hU_open : IsOpen (Ioo a b ∩ Metric.ball x₀ δ) := isOpen_Ioo.inter Metric.isOpen_ball
  have hU_ne : (Ioo a b ∩ Metric.ball x₀ δ).Nonempty :=
    ⟨y, hy_Ioo, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
  refine (hU_open.measure_pos volume hU_ne).trans_le (measure_mono ?_)
  rintro x ⟨hx_Ioo, hx_ball⟩
  exact ⟨hx_Ioo, hball hx_ball (Ioo_subset_Icc_self hx_Ioo)⟩

private lemma essSup_ofReal_abs_eq_sSup {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) =
      ENNReal.ofReal (sSup ((fun x ↦ |f x|) '' Icc a b)) := by
  have hf_abs : ContinuousOn (fun x ↦ |f x|) (Icc a b) := hf.abs
  have himg_compact : IsCompact ((fun x ↦ |f x|) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hf_abs
  have himg_ne : ((fun x ↦ |f x|) '' Icc a b).Nonempty := ⟨|f a|, a, left_mem_Icc.2 hab.le, rfl⟩
  set M := sSup ((fun x ↦ |f x|) '' Icc a b)
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_le_ofReal (le_csSup himg_compact.bddAbove ⟨x, hx, rfl⟩)
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := himg_compact.sSup_mem himg_ne
    have hM_nonneg : 0 ≤ M := (abs_nonneg (f x₀)).trans_eq hx₀_eq
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · rw [← hM0, ENNReal.ofReal_zero]; exact bot_le
    have hlt_top : essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) < ⊤ := by
      refine (essSup_le_of_ae_le (ENNReal.ofReal M) ?_).trans_lt ENNReal.ofReal_lt_top
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact ENNReal.ofReal_le_ofReal (le_csSup himg_compact.bddAbove ⟨x, hx, rfl⟩)
    refine ENNReal.ofReal_le_of_le_toReal (le_of_forall_lt fun r hr ↦ ?_)
    set r' := (max 0 r + M) / 2
    have hr_lt_r' : r < r' := by
      have hmax : max 0 r < M := max_lt hM_pos hr
      dsimp [r']; linarith [le_max_right 0 r]
    have hr'_nonneg : 0 ≤ r' := by dsimp [r']; linarith [le_max_left (0 : ℝ) r, hM_nonneg]
    have hr'_lt_M : r' < M := by have hmax : max 0 r < M := max_lt hM_pos hr; dsimp [r']; linarith
    have hpos_meas : 0 < volume (Ioo a b ∩ {x | r' < |f x|}) :=
      pos_measure_Ioo_of_continuousWithinAt hab hx₀ (hf_abs x₀ hx₀) isOpen_Ioi
        (by simpa [hx₀_eq] using hr'_lt_M)
    have hle_sup : ENNReal.ofReal r' ≤
        essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := by
      by_contra hlt; rw [not_le] at hlt
      have hae : ∀ᵐ x ∂(volume.restrict (Icc a b)), ENNReal.ofReal |f x| ≤ ENNReal.ofReal r' :=
        (ENNReal.ae_le_essSup _).mono fun x hx ↦ hx.trans hlt.le
      have hnull : (volume.restrict (Icc a b)) {x | r' < |f x|} = 0 :=
        measure_mono_null (fun x (hx : r' < |f x|) ↦
          not_le.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr'_nonneg).2 hx)) (ae_iff.1 hae)
      rw [Measure.restrict_apply' measurableSet_Icc, inter_comm] at hnull
      exact hpos_meas.ne' (measure_mono_null (inter_subset_inter_left _ Ioo_subset_Icc_self) hnull)
    exact hr_lt_r'.trans_le ((ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).1 hle_sup)

private lemma essInf_ofReal_abs_eq_sInf {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) =
      ENNReal.ofReal (sInf ((fun x ↦ |f x|) '' Icc a b)) := by
  have hf_abs : ContinuousOn (fun x ↦ |f x|) (Icc a b) := hf.abs
  have himg_compact : IsCompact ((fun x ↦ |f x|) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hf_abs
  have himg_ne : ((fun x ↦ |f x|) '' Icc a b).Nonempty := ⟨|f a|, a, left_mem_Icc.2 hab.le, rfl⟩
  set m := sInf ((fun x ↦ |f x|) '' Icc a b)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := himg_compact.sInf_mem himg_ne
  have hm_nonneg : 0 ≤ m := (abs_nonneg (f x₀)).trans_eq hx₀_eq
  have hne : (ae (volume.restrict (Icc a b))).NeBot := by
    rw [ae_neBot]
    intro hzero
    have hvol : volume (Icc a b) = 0 := by simpa [Measure.restrict_eq_zero] using hzero
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have hlt_top : essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) < ⊤ := by
    have hle : essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) ≤
        essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) :=
      Filter.liminf_le_limsup
    rw [essSup_ofReal_abs_eq_sSup hab hf] at hle
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine le_antisymm ?_ ?_
  · refine (ENNReal.ofReal_toReal hlt_top.ne).symm ▸ ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r := m + ε
    have hr : m < r := lt_add_of_pos_right m hε
    have hpos_meas : 0 < volume (Ioo a b ∩ {x | |f x| < r}) :=
      pos_measure_Ioo_of_continuousWithinAt hab hx₀ (hf_abs x₀ hx₀) isOpen_Iio
        (by simpa [hx₀_eq] using hr)
    have hle_inf : essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) ≤
        ENNReal.ofReal r := by
      by_contra hlt; rw [not_le] at hlt
      have hae : ∀ᵐ x ∂(volume.restrict (Icc a b)), ENNReal.ofReal r < ENNReal.ofReal |f x| :=
        ae_lt_of_lt_essInf hlt
      have hnull : (volume.restrict (Icc a b)) {x | |f x| < r} = 0 :=
        measure_mono_null (fun x (hx : |f x| < r) ↦
          not_lt.2 (ENNReal.ofReal_le_ofReal hx.le)) (ae_iff.1 hae)
      rw [Measure.restrict_apply' measurableSet_Icc, inter_comm] at hnull
      exact hpos_meas.ne' (measure_mono_null (inter_subset_inter_left _ Ioo_subset_Icc_self) hnull)
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle_inf).trans_eq
      (ENNReal.toReal_ofReal (hm_nonneg.trans_lt hr).le)
  · refine le_essInf_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_le_ofReal (csInf_le himg_compact.bddBelow ⟨x, hx, rfl⟩)

private lemma nonincRearr_distributionFn_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {y : ℝ}
    (hy1 : nonincRearr f a b (b - a) < y) (hy2 : y < nonincRearr f a b 0) :
    nonincRearr f a b (distributionFn f a b y) = y := by
  have hf_abs : ContinuousOn (fun x ↦ |f x|) (Icc a b) := hf.abs
  have himg_compact : IsCompact ((fun x ↦ |f x|) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hf_abs
  have himg_ne : ((fun x ↦ |f x|) '' Icc a b).Nonempty := ⟨|f a|, a, left_mem_Icc.2 hab.le, rfl⟩
  set M := sSup ((fun x ↦ |f x|) '' Icc a b)
  set m := sInf ((fun x ↦ |f x|) '' Icc a b)
  have hM_eq : nonincRearr f a b 0 = M := by
    rw [nonincRearr_def, eNonincRearr_zero, essSup_ofReal_abs_eq_sSup hab hf, ENNReal.toReal_ofReal]
    obtain ⟨x₀, _, hx₀_eq⟩ := himg_compact.sSup_mem himg_ne
    exact (abs_nonneg (f x₀)).trans_eq hx₀_eq
  have hm_eq : nonincRearr f a b (b - a) = m := by
    rw [nonincRearr_def, eNonincRearr_sub_eq_essInf f hab, essInf_ofReal_abs_eq_sInf hab hf,
      ENNReal.toReal_ofReal]
    obtain ⟨x₀, _, hx₀_eq⟩ := himg_compact.sInf_mem himg_ne
    exact (abs_nonneg (f x₀)).trans_eq hx₀_eq
  rw [hM_eq] at hy2; rw [hm_eq] at hy1
  obtain ⟨x_min, hx_min, hx_min_eq⟩ := himg_compact.sInf_mem himg_ne
  obtain ⟨x_max, hx_max, hx_max_eq⟩ := himg_compact.sSup_mem himg_ne
  have hy_pos : 0 < y := ((abs_nonneg (f x_min)).trans_eq hx_min_eq).trans_lt hy1
  set t := distributionFn f a b y
  have ht_ofReal : ENNReal.ofReal t = eDistributionFn f a b y := ofReal_distributionFn f a b y
  have hpos_gt : 0 < volume (Ioo a b ∩ {x | y < |f x|}) :=
    pos_measure_Ioo_of_continuousWithinAt hab hx_max (hf_abs x_max hx_max) isOpen_Ioi
      (by simpa [hx_max_eq] using hy2)
  have hpos_lt : 0 < volume (Ioo a b ∩ {x | |f x| < y}) :=
    pos_measure_Ioo_of_continuousWithinAt hab hx_min (hf_abs x_min hx_min) isOpen_Iio
      (by simpa [hx_min_eq] using hy1)
  have ht0 : 0 < t := ENNReal.toReal_pos
    (hpos_gt.trans_le (measure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))).ne'
    (eDistributionFn_ne_top f a b y)
  have htb : t < b - a := by
    have hdisj : Disjoint (Icc a b ∩ {x | y < |f x|}) (Ioo a b ∩ {x | |f x| < y}) := by
      rw [disjoint_left]; intro x hx1 hx2
      exact ((mem_ofPred_eq.mp hx1.2).trans (mem_ofPred_eq.mp hx2.2)).false
    have hm_lt : MeasurableSet (Ioo a b ∩ {x | |f x| < y}) := by
      have hcl : IsClosed (Icc a b ∩ {x | y ≤ |f x|}) :=
        hf_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hset : Ioo a b ∩ {x | |f x| < y} = Ioo a b \ (Icc a b ∩ {x | y ≤ |f x|}) := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
        exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨hx, fun h ↦ hxy.not_ge h.2⟩,
          fun ⟨hx, hnot⟩ ↦ ⟨hx, not_le.1 fun hyx ↦ hnot ⟨Ioo_subset_Icc_self hx, hyx⟩⟩⟩
      rw [hset]; exact measurableSet_Ioo.diff hcl.measurableSet
    have hsum : eDistributionFn f a b y + volume (Ioo a b ∩ {x | |f x| < y}) ≤
        ENNReal.ofReal (b - a) := by
      rw [eDistributionFn_def, ← measure_union hdisj hm_lt]
      exact (measure_mono (union_subset inter_subset_left
        (inter_subset_left.trans Ioo_subset_Icc_self))).trans_eq Real.volume_Icc
    have hlt : eDistributionFn f a b y < ENNReal.ofReal (b - a) :=
      (ENNReal.lt_add_right (eDistributionFn_ne_top f a b y) hpos_lt.ne').trans_le hsum
    rw [← ENNReal.toReal_ofReal (sub_pos.2 hab).le]
    exact (ENNReal.toReal_lt_toReal (eDistributionFn_ne_top f a b y) ENNReal.ofReal_lt_top.ne).2 hlt
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b) := himg_compact.bddAbove
  have ht_Icc : t ∈ Icc 0 (b - a) := ⟨ht0.le, htb.le⟩
  have hge : y ≤ nonincRearr f a b t := by
    rw [← ENNReal.ofReal_le_ofReal_iff (nonincRearr_nonneg _ _ _ _),
      ofReal_nonincRearr_eq hbdd ht_Icc, eNonincRearr_of_Ioo ht0 htb]
    refine le_sInf fun z hz ↦ le_of_not_gt fun hle ↦ ?_
    have hmono : eDistributionFn f a b y ≤
        (volume.restrict (Icc a b)) {x | z < ENNReal.ofReal |f x|} := by
      rw [eDistributionFn_eq_ofReal f a b hy_pos.le, Measure.restrict_apply' measurableSet_Icc]
      rw [inter_comm]
      exact measure_mono (inter_subset_inter_left (Icc a b) fun x hx ↦
        mem_ofPred_eq.mpr (lt_trans hle (mem_ofPred_eq.mp hx)))
    exact (ht_ofReal ▸ hmono).not_gt hz.2
  have hle : nonincRearr f a b t ≤ y := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set z := y + ε
    have hz : y < z := lt_add_of_pos_right y hε
    have hz_pos : 0 < z := hy_pos.trans hz
    have he_le : eNonincRearr f a b t ≤ ENNReal.ofReal z := by
      rw [eNonincRearr_of_Ioo ht0 htb]
      refine sInf_le (mem_ofPred_eq.mpr ⟨ENNReal.ofReal_pos.2 hz_pos, ?_⟩)
      rcases lt_or_ge M z with hMz | hzM
      · have hemp : {x | ENNReal.ofReal z < ENNReal.ofReal |f x|} ∩ Icc a b = ∅ := by
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hlt hx
          have hleM : |f x| ≤ M := le_csSup himg_compact.bddAbove ⟨x, hx, rfl⟩
          exact (hleM.trans_lt hMz).not_ge
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz_pos.le).1 hlt).le
        rw [Measure.restrict_apply' measurableSet_Icc, hemp, measure_empty]
        exact ENNReal.ofReal_pos.2 ht0
      · set w := (y + z) / 2
        have hyw : y < w := by dsimp [w]; linarith
        have hwz : w < z := by dsimp [w]; linarith
        have hw_Icc : w ∈ Icc |f x_min| |f x_max| := by
          change w ∈ Icc ((fun x ↦ |f x|) x_min) ((fun x ↦ |f x|) x_max)
          rw [hx_min_eq, hx_max_eq]
          exact ⟨hy1.le.trans hyw.le, hwz.le.trans hzM⟩
        obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
          isPreconnected_Icc.intermediate_value hx_min hx_max hf_abs hw_Icc
        have hU_pos : 0 < volume (Ioo a b ∩ {x | y < |f x| ∧ |f x| < z}) :=
          pos_measure_Ioo_of_continuousWithinAt hab hx₀ (hf_abs x₀ hx₀)
            (isOpen_Ioi.inter isOpen_Iio) (by simpa [hx₀_eq] using ⟨hyw, hwz⟩)
        have hdisj : Disjoint (Ioo a b ∩ {x | y < |f x| ∧ |f x| < z})
            (Icc a b ∩ {x | z < |f x|}) := by
          rw [disjoint_left]; intro x hx1 hx2; exact (hx1.2.2.trans hx2.2).false
        have hZ_meas : MeasurableSet (Icc a b ∩ {x | z < |f x|}) := by
          have hcl : IsClosed (Icc a b ∩ {x | |f x| ≤ z}) :=
            hf_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hset : Icc a b ∩ {x | z < |f x|} = Icc a b \ (Icc a b ∩ {x | |f x| ≤ z}) := by
            ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
            exact ⟨fun ⟨hx, hxz⟩ ↦ ⟨hx, fun h ↦ hxz.not_ge h.2⟩,
              fun ⟨hx, hnot⟩ ↦ ⟨hx, not_le.1 fun hzx ↦ hnot ⟨hx, hzx⟩⟩⟩
          rw [hset]; exact measurableSet_Icc.diff hcl.measurableSet
        have hsum : volume (Icc a b ∩ {x | z < |f x|}) +
              volume (Ioo a b ∩ {x | y < |f x| ∧ |f x| < z}) ≤ eDistributionFn f a b y := by
          rw [add_comm, ← measure_union hdisj hZ_meas, eDistributionFn_def]
          exact measure_mono (union_subset (fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2.1⟩)
            (fun _ hx ↦ ⟨hx.1, hz.trans hx.2⟩))
        have hZ_ne_top : volume (Icc a b ∩ {x | z < |f x|}) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
            ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)
        rw [Measure.restrict_apply' measurableSet_Icc, inter_comm,
          ← eDistributionFn_eq_ofReal f a b hz_pos.le, eDistributionFn_def, ht_ofReal]
        exact (ENNReal.lt_add_right hZ_ne_top hU_pos.ne').trans_le hsum
    rw [← ofReal_nonincRearr_eq hbdd ht_Icc] at he_le
    exact (ENNReal.ofReal_le_ofReal_iff hz_pos.le).1 he_le
  exact le_antisymm hle hge

/-- Continuity of `nonincRearr f a b` on `[0, b - a]` whenever `f` is continuous on `[a, b]`. -/
theorem continuousOn_nonincRearr_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (nonincRearr f a b) (Icc 0 (b - a)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simpa only [sub_self, Icc_self] using continuousOn_singleton (nonincRearr f a a) 0
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  have hanti : AntitoneOn (nonincRearr f a b) (Icc 0 (b - a)) := antitoneOn_nonincRearr hbdd
  set g := nonincRearr f a b
  set m := g (b - a)
  set M := g 0
  have h0_I : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.2 hab⟩
  have hb_I : b - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.2 hab, le_rfl⟩
  have hs₀_I : ∀ y, distributionFn f a b y ∈ Icc 0 (b - a) := fun y ↦ by
    refine ⟨distributionFn_nonneg _ _ _ _, ?_⟩
    rw [distributionFn_def, ← ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
    exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (eDistributionFn_le_volume f a b y)
  intro t ht
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rcases lt_or_ge u m with hum | hmu
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ hum.trans_le (hanti hs hb_I hs.2)
    · obtain ⟨y, huy, hyt⟩ := exists_between hu
      have hs₀_eq : g (distributionFn f a b y) = y :=
        nonincRearr_distributionFn_eq hab_lt hf (hmu.trans_lt huy)
          (hyt.trans_le (hanti h0_I ht ht.1))
      have hts₀ : t < distributionFn f a b y :=
        not_le.1 fun hle ↦ hyt.not_ge (hs₀_eq ▸ hanti (hs₀_I y) ht hle)
      refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hts₀).mono fun s hs_lt hs_I ↦ ?_)
      exact huy.trans_le (hs₀_eq ▸ hanti hs_I (hs₀_I y) hs_lt.le)
  · rcases lt_or_ge M v with hMv | hvM
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ (hanti h0_I hs hs.1).trans_lt hMv
    · obtain ⟨y, hty, hyv⟩ := exists_between hv
      have hs₀_eq : g (distributionFn f a b y) = y :=
        nonincRearr_distributionFn_eq hab_lt hf ((hanti ht hb_I ht.2).trans_lt hty)
          (hyv.trans_le hvM)
      have hs₀t : distributionFn f a b y < t :=
        not_le.1 fun hle ↦ hty.not_ge (hs₀_eq ▸ hanti ht (hs₀_I y) hle)
      refine eventually_nhdsWithin_iff.2 ((eventually_gt_nhds hs₀t).mono fun s hs_gt hs_I ↦ ?_)
      exact (hanti (hs₀_I y) hs_I hs_gt.le).trans_lt (hs₀_eq.symm ▸ hyv)

private lemma eNonincRearr_le_add_of_abs_sub_le {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ x ∈ Icc a b, |f x - g x| ≤ C) (t : ℝ) :
    eNonincRearr f a b t ≤ eNonincRearr g a b t + ENNReal.ofReal C := by
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hC a (left_mem_Icc.2 hab))
  have hfg : ∀ x ∈ Icc a b, ENNReal.ofReal |f x| ≤ ENNReal.ofReal |g x| + ENNReal.ofReal C := by
    intro x hx
    rw [← ENNReal.ofReal_add (abs_nonneg _) hC_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_sub_abs_le_abs_sub (f x) (g x), hC x hx])
  by_cases ht0 : t ≤ 0
  · rw [eNonincRearr_def, ite_eq_left ht0, eNonincRearr_def, ite_eq_left ht0]
    calc essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b))
          ≤ essSup (fun x ↦ ENNReal.ofReal |g x| + ENNReal.ofReal C)
              (volume.restrict (Icc a b)) :=
          essSup_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hfg)
      _ ≤ essSup (fun x ↦ ENNReal.ofReal |g x|) (volume.restrict (Icc a b)) +
            essSup (fun _ : ℝ ↦ ENNReal.ofReal C) (volume.restrict (Icc a b)) :=
          ENNReal.essSup_add_le _ _
      _ ≤ essSup (fun x ↦ ENNReal.ofReal |g x|) (volume.restrict (Icc a b)) +
            ENNReal.ofReal C := by
          have hC_sup :
              essSup (fun _ : ℝ ↦ ENNReal.ofReal C) (volume.restrict (Icc a b)) ≤
                ENNReal.ofReal C :=
            essSup_le_of_ae_le (ENNReal.ofReal C) (ae_of_all _ fun _ ↦ le_rfl)
          gcongr
  · by_cases htb : t < b - a
    · rw [eNonincRearr_def, ite_eq_right ht0, ite_eq_left htb,
        eNonincRearr_def, ite_eq_right ht0, ite_eq_left htb, ← tsub_le_iff_right]
      refine le_sInf fun y hy ↦ tsub_le_iff_right.2 ?_
      have hpos_yC : 0 < y + ENNReal.ofReal C := lt_of_lt_of_le hy.1 (self_le_add_right y _)
      have hmeas_yC : volume (Icc a b ∩ {x | y + ENNReal.ofReal C < ENNReal.ofReal |f x|}) <
          ENNReal.ofReal t := by
        have hsub :
            Icc a b ∩ {x | y + ENNReal.ofReal C < ENNReal.ofReal |f x|} ⊆
              Icc a b ∩ {x | y < ENNReal.ofReal |g x|} := by
          rintro x ⟨hx1, hx2⟩
          refine ⟨hx1, mem_ofPred_eq.mpr ?_⟩
          have hlt_x : y + ENNReal.ofReal C < ENNReal.ofReal |g x| + ENNReal.ofReal C :=
            (mem_ofPred_eq.mp hx2).trans_le (hfg x hx1)
          exact not_le.1 fun hle ↦ hlt_x.not_ge (add_le_add hle le_rfl)
        exact (measure_mono hsub).trans_lt hy.2
      exact sInf_le (mem_ofPred_eq.mpr ⟨hpos_yC, hmeas_yC⟩)
    · rw [eNonincRearr_def, ite_eq_right ht0, ite_eq_right htb,
        eNonincRearr_def, ite_eq_right ht0, ite_eq_right htb]
      refine tsub_le_iff_right.1 (le_essInf_of_ae_le
        (essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) - ENNReal.ofReal C) ?_)
      have hae_inf : ∀ᵐ x ∂(volume.restrict (Icc a b)),
          essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) ≤
            ENNReal.ofReal |f x| :=
        ae_essInf_le
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_inf] with x hx hinf
      exact tsub_le_iff_right.2 (hinf.trans (hfg x hx))

/-- Uniform contraction of the non-increasing rearrangement: if `|f x - g x| ≤ C` on `[a, b]`,
then `|nonincRearr f a b t - nonincRearr g a b t| ≤ C` for all `t ∈ [0, b - a]`. -/
theorem abs_nonincRearr_sub_le {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf_bdd : BddAbove ((fun x ↦ |f x|) '' Icc a b))
    (hg_bdd : BddAbove ((fun x ↦ |g x|) '' Icc a b))
    (hC : ∀ x ∈ Icc a b, |f x - g x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    |nonincRearr f a b t - nonincRearr g a b t| ≤ C := by
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hC a (left_mem_Icc.2 hab))
  have h1 : eNonincRearr f a b t ≤ eNonincRearr g a b t + ENNReal.ofReal C :=
    eNonincRearr_le_add_of_abs_sub_le hab hC t
  have h2 : eNonincRearr g a b t ≤ eNonincRearr f a b t + ENNReal.ofReal C :=
    eNonincRearr_le_add_of_abs_sub_le hab
      (fun x hx ↦ by rw [abs_sub_comm]; exact hC x hx) t
  rw [← ofReal_nonincRearr_eq hf_bdd ht, ← ofReal_nonincRearr_eq hg_bdd ht,
    ← ENNReal.ofReal_add (nonincRearr_nonneg _ _ _ _) hC_nonneg] at h1
  rw [← ofReal_nonincRearr_eq hg_bdd ht, ← ofReal_nonincRearr_eq hf_bdd ht,
    ← ENNReal.ofReal_add (nonincRearr_nonneg _ _ _ _) hC_nonneg] at h2
  have h1' :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (nonincRearr_nonneg _ _ _ _) hC_nonneg)).1 h1
  have h2' :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (nonincRearr_nonneg _ _ _ _) hC_nonneg)).1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Extremal open subintervals -/

private lemma exists_Ioo_extremal_of_continuousOn_ordered {f : ℝ → ℝ} {a b a₀ b₀ y' y'' : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha₀ : a₀ ∈ Icc a b) (hb₀ : b₀ ∈ Icc a b)
    (ha₀b₀ : a₀ < b₀) (hfa₀ : f a₀ = y') (hfb₀ : f b₀ = y'') (hy : y' < y'') :
    ∃ x' x'', a ≤ x' ∧ x' < x'' ∧ x'' ≤ b ∧ f x' = y' ∧ f x'' = y'' ∧
      Ioo x' x'' ⊆ {x ∈ Icc a b | y' < f x ∧ f x < y''} ∧
      sInf (f '' Ioo x' x'') = y' ∧ sSup (f '' Ioo x' x'') = y'' := by
  let A : Set ℝ := {x ∈ Icc a₀ b₀ | f x = y'}
  have hA_closed : IsClosed A :=
    (hf.mono (Icc_subset_Icc ha₀.1 hb₀.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hA_bdd : BddAbove A := ⟨b₀, fun _ hx ↦ hx.1.2⟩
  set x' := sSup A
  have hx'_mem : x' ∈ A := hA_closed.csSup_mem ⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, hfa₀⟩ hA_bdd
  let B : Set ℝ := {x ∈ Icc x' b₀ | f x = y''}
  have hB_closed : IsClosed B :=
    (hf.mono (Icc_subset_Icc (ha₀.1.trans hx'_mem.1.1) hb₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hB_bdd : BddBelow B := ⟨x', fun _ hx ↦ hx.1.1⟩
  set x'' := sInf B
  have hx''_mem : x'' ∈ B := hB_closed.csInf_mem ⟨b₀, ⟨hx'_mem.1.2, le_rfl⟩, hfb₀⟩ hB_bdd
  have hx'x'' : x' < x'' := lt_of_le_of_ne hx''_mem.1.1 fun heq ↦
    hy.ne (hx'_mem.2.symm.trans (heq ▸ hx''_mem.2))
  have hIoo_sub : Ioo x' x'' ⊆ {x ∈ Icc a b | y' < f x ∧ f x < y''} := by
    intro x hx
    have hx_Icc : x ∈ Icc a b :=
      ⟨ha₀.1.trans (hx'_mem.1.1.trans hx.1.le), hx.2.le.trans (hx''_mem.1.2.trans hb₀.2)⟩
    refine ⟨hx_Icc, not_le.1 fun hle ↦ ?_, not_le.1 fun hle ↦ ?_⟩
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.2.le
        (hf.mono (Icc_subset_Icc hx_Icc.1 (hx''_mem.1.2.trans hb₀.2))) ⟨hle, hx''_mem.2 ▸ hy.le⟩
      have hcA : c ∈ A :=
        ⟨⟨hx'_mem.1.1.trans (hx.1.le.trans hc.1), hc.2.trans hx''_mem.1.2⟩, hfc⟩
      linarith [le_csSup hA_bdd hcA, hx.1, hc.1]
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.1.le
        (hf.mono (Icc_subset_Icc (ha₀.1.trans hx'_mem.1.1) hx_Icc.2)) ⟨hx'_mem.2 ▸ hy.le, hle⟩
      have hcB : c ∈ B := ⟨⟨hc.1, hc.2.trans (hx.2.le.trans hx''_mem.1.2)⟩, hfc⟩
      linarith [csInf_le hB_bdd hcB, hx.2, hc.2]
  have himg_ne : (f '' Ioo x' x'').Nonempty :=
    ⟨f ((x' + x'') / 2), (x' + x'') / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have h_bddB : BddBelow (f '' Ioo x' x'') :=
    ⟨y', by rintro _ ⟨x, hx, rfl⟩; exact (hIoo_sub hx).2.1.le⟩
  have h_bddA : BddAbove (f '' Ioo x' x'') :=
    ⟨y'', by rintro _ ⟨x, hx, rfl⟩; exact (hIoo_sub hx).2.2.le⟩
  have hsInf_eq : sInf (f '' Ioo x' x'') = y' := by
    refine le_antisymm (le_of_forall_gt fun z hz ↦ ?_)
      (le_csInf himg_ne fun z ⟨x, hx, hfx⟩ ↦ hfx ▸ (hIoo_sub hx).2.1.le)
    have hcont := (hf.mono (Icc_subset_Icc (ha₀.1.trans hx'_mem.1.1)
      (hx''_mem.1.2.trans hb₀.2))) x' ⟨le_rfl, hx'x''.le⟩
    have hev := hcont.eventually (Iio_mem_nhds (hx'_mem.2.symm ▸ hz))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t := min ((x' + x'') / 2) (x' + δ / 2)
    have ht_Ioo : t ∈ Ioo x' x'' :=
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    have ht_ball : dist t x' < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht_Ioo.1)]
      linarith [min_le_right ((x' + x'') / 2) (x' + δ / 2)]
    exact (csInf_le h_bddB ⟨t, ht_Ioo, rfl⟩).trans_lt (hball ht_ball (Ioo_subset_Icc_self ht_Ioo))
  have hsSup_eq : sSup (f '' Ioo x' x'') = y'' := by
    refine le_antisymm (csSup_le himg_ne fun z ⟨x, hx, hfx⟩ ↦ hfx ▸ (hIoo_sub hx).2.2.le)
      (le_of_forall_lt fun z hz ↦ ?_)
    have hcont := (hf.mono (Icc_subset_Icc (ha₀.1.trans hx'_mem.1.1)
      (hx''_mem.1.2.trans hb₀.2))) x'' ⟨hx'x''.le, le_rfl⟩
    have hev := hcont.eventually (Ioi_mem_nhds (hx''_mem.2.symm ▸ hz))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t := max ((x' + x'') / 2) (x'' - δ / 2)
    have ht_Ioo : t ∈ Ioo x' x'' :=
      ⟨(by linarith : x' < (x' + x'') / 2).trans_le (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have ht_ball : dist t x'' < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_Ioo.2), neg_sub]
      linarith [le_max_right ((x' + x'') / 2) (x'' - δ / 2)]
    exact (hball ht_ball (Ioo_subset_Icc_self ht_Ioo)).trans_le (le_csSup h_bddA ⟨t, ht_Ioo, rfl⟩)
  exact ⟨x', x'', ha₀.1.trans hx'_mem.1.1, hx'x'', hx''_mem.1.2.trans hb₀.2,
    hx'_mem.2, hx''_mem.2, hIoo_sub, hsInf_eq, hsSup_eq⟩

/-- For a continuous function `f` on `[a, b]` and values `y' < y''` in `f '' [a, b]`, there
exists an open subinterval `(x', x'') ⊆ {x ∈ [a, b] | y' < f x < y''}` whose image has infimum
`y'` and supremum `y''` (attaining `y', y''` at the endpoints in one of the two orders). -/
theorem exists_Ioo_extremal_of_continuousOn {f : ℝ → ℝ} {a b y' y'' : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hy' : y' ∈ f '' Icc a b) (hy'' : y'' ∈ f '' Icc a b)
    (hy : y' < y'') :
    ∃ x' x'', a ≤ x' ∧ x' < x'' ∧ x'' ≤ b ∧
      ((f x' = y' ∧ f x'' = y'') ∨ (f x' = y'' ∧ f x'' = y')) ∧
      Ioo x' x'' ⊆ {x ∈ Icc a b | y' < f x ∧ f x < y''} ∧
      sInf (f '' Ioo x' x'') = y' ∧ sSup (f '' Ioo x' x'') = y'' := by
  obtain ⟨a₀, ha₀, hfa₀⟩ := hy'
  obtain ⟨b₀, hb₀, hfb₀⟩ := hy''
  have hne : a₀ ≠ b₀ := fun h ↦ hy.ne (hfa₀.symm.trans (h ▸ hfb₀))
  rcases lt_or_gt_of_ne hne with hab₀ | hba₀
  · obtain ⟨x', x'', hx'a, hx'x'', hx''b, hfx', hfx'', hsub, hinf, hsup⟩ :=
      exists_Ioo_extremal_of_continuousOn_ordered hf ha₀ hb₀ hab₀ hfa₀ hfb₀ hy
    exact ⟨x', x'', hx'a, hx'x'', hx''b, Or.inl ⟨hfx', hfx''⟩, hsub, hinf, hsup⟩
  · let g : ℝ → ℝ := fun x ↦ f (-x)
    have hg : ContinuousOn g (Icc (-b) (-a)) := hf.comp continuous_neg.continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨u', u'', hu'b, hu'u'', hu''a, hgu', hgu'', hsub, hinf, hsup⟩ :=
      exists_Ioo_extremal_of_continuousOn_ordered hg ⟨by linarith [ha₀.2], by linarith [ha₀.1]⟩
        ⟨by linarith [hb₀.2], by linarith [hb₀.1]⟩ (neg_lt_neg hba₀) (by simp [g, hfa₀])
        (by simp [g, hfb₀]) hy
    have himg : f '' Ioo (-u'') (-u') = g '' Ioo u' u'' := by
      ext z; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, by simp [g]⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨-u, ⟨by linarith, by linarith⟩, by simp [g]⟩
    refine ⟨-u'', -u', by linarith, by linarith, by linarith,
      Or.inr ⟨by simpa [g] using hgu'', by simpa [g] using hgu'⟩, ?_, by rw [himg, hinf],
      by rw [himg, hsup]⟩
    intro x hx
    have hmem : -x ∈ Icc (-b) (-a) ∧ y' < g (-x) ∧ g (-x) < y'' :=
      hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, ?_⟩
    simpa [g] using hmem.2

/-! ### Lipschitz perturbation killing level sets -/

/-- Any continuous function on `[a, b]` admits an arbitrarily small Lipschitz perturbation
`g` such that every level set `{x ∈ [a, b] | f x + g x = y}` has Lebesgue measure zero. -/
theorem exists_lipschitz_levelSet_measure_zero {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      (∃ L < ε, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) ∧
      ∀ y : ℝ, volume (Icc a b ∩ {x | f x + g x = y}) = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨fun _ ↦ 0, ⟨0, hε, le_rfl, fun _ _ _ _ ↦ by simp⟩,
      fun _ ↦ measure_mono_null inter_subset_left (by simp)⟩
  by_contra hnot
  push Not at hnot
  have hchoice : ∀ c ∈ Ioo 0 ε,
      ∃ y : ℝ, 0 < volume (Icc a b ∩ {x | f x + c * (x - a) = y}) := by
    intro c hc
    obtain ⟨y, hy⟩ := hnot (fun x ↦ c * (x - a)) ⟨c, hc.2, hc.1.le, fun x _ y _ ↦ by
      have heq : c * (x - a) - c * (y - a) = c * (x - y) := by ring
      rw [heq, abs_mul, abs_of_pos hc.1]⟩
    exact ⟨y, pos_iff_ne_zero.2 hy⟩
  choose y hy using fun c : Ioo 0 ε ↦ hchoice c.1 c.2
  let S : Ioo 0 ε → Set ℝ := fun c ↦ Icc a b ∩ {x | f x + c.1 * (x - a) = y c}
  have hS_meas : ∀ c : Ioo 0 ε, MeasurableSet (S c) := fun c ↦ by
    have hcont : ContinuousOn (fun x ↦ f x + c.1 * (x - a)) (Icc a b) :=
      hf.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton |>.measurableSet
  have hS_disj : Pairwise fun c₁ c₂ ↦ AEDisjoint volume (S c₁) (S c₂) := by
    intro c₁ c₂ hne
    refine Set.Subsingleton.measure_zero (fun x₁ hx₁ x₂ hx₂ ↦ ?_) volume
    have h1 := hx₁.1.2; have h2 := hx₁.2.2; have h3 := hx₂.1.2; have h4 := hx₂.2.2
    simp only [mem_ofPred_eq] at h1 h2 h3 h4
    exact mul_left_cancel₀ (sub_ne_zero.2 (Subtype.coe_ne_coe.2 hne))
      (by linarith : (c₁.1 - c₂.1) * x₁ = (c₁.1 - c₂.1) * x₂)
  let U : ℕ → Set (Ioo 0 ε) := fun n ↦ {c | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < volume (S c)}
  have hcover : (⋃ n : ℕ, U n) = univ := by
    ext c; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, U]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    exact (htend.eventually (gt_mem_nhds (hy c))).exists
  have hunc : ¬ (univ : Set (Ioo 0 ε)).Countable := fun hc ↦ by
    have himg : (Ioo 0 ε).Countable := by
      simpa only [Subtype.coe_image_univ] using hc.image Subtype.val
    have hcard := Cardinal.le_aleph0_iff_set_countable.2 himg
    rw [Cardinal.mk_Ioo_real hε] at hcard
    exact Cardinal.aleph0_lt_continuum.not_ge hcard
  obtain ⟨n, hn_inf⟩ : ∃ n : ℕ, (U n).Infinite := by
    by_contra hfin; push Not at hfin
    exact hunc (hcover ▸ countable_iUnion fun n ↦ (hfin n).countable)
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) * ((n : ℝ) + 1))
  obtain ⟨T, hTU, hTcard⟩ := hn_inf.exists_subset_card_eq k
  have hsum_eq : volume (⋃ c ∈ T, S c) = ∑ c ∈ T, volume (S c) :=
    measure_biUnion_finset₀ (fun _ _ _ _ hne ↦ hS_disj hne) fun c _ ↦ (hS_meas c).nullMeasurableSet
  have hsum_ge : k * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ volume (⋃ c ∈ T, S c) := by
    rw [hsum_eq, ← nsmul_eq_mul, ← hTcard, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c hc ↦ (hTU hc).le
  have hsum_le : volume (⋃ c ∈ T, S c) ≤ ENNReal.ofReal (b - a) :=
    (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)).trans_eq Real.volume_Icc
  have hreal_le : (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ b - a := by
    have hle := hsum_ge.trans hsum_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (sub_pos.2 hab_lt).le).1 hle
  rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hreal_le
  exact hk.not_ge hreal_le

/-! ### Integral preservation -/

private lemma measurable_piecewise_nonincRearr (f : ℝ → ℝ) (a b : ℝ)
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) :
    Measurable (fun t ↦ if t ∈ Icc 0 (b - a) then nonincRearr f a b t else 0) := by
  refine measurable_of_Ioi fun c ↦ ?_
  set h : ℝ → ℝ := fun t ↦ if t ∈ Icc 0 (b - a) then nonincRearr f a b t else 0
  have hset : h ⁻¹' Ioi c =
      (Icc 0 (b - a) ∩ {t | c < nonincRearr f a b t}) ∪
        (if c < 0 then (Icc 0 (b - a))ᶜ else ∅) := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_ofPred_eq, h]
    by_cases ht : t ∈ Icc 0 (b - a) <;> by_cases hc : c < 0 <;> simp [ht, hc]
  have hord : (Icc 0 (b - a) ∩ {t | c < nonincRearr f a b t}).OrdConnected := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    have htI : t ∈ Icc 0 (b - a) := ⟨ht₁.1.1.trans ht.1, ht.2.trans ht₂.1.2⟩
    exact ⟨htI, ht₂.2.trans_le (antitoneOn_nonincRearr hbdd htI ht₂.1 ht.2)⟩
  rw [hset]
  refine hord.measurableSet.union ?_
  split_ifs
  · exact measurableSet_Icc.compl
  · exact MeasurableSet.empty

private lemma exists_measurable_ae_comp_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hmap : μ.map h₁ = ν.map h₂) {a b : ℝ} (hμ_supp : μ (Icc a b)ᶜ = 0)
    {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable (φ ∘ h₁) μ) :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (ψ ∘ h₁ =ᵐ[μ] φ ∘ h₁) ∧ (ψ ∘ h₂ =ᵐ[ν] φ ∘ h₂) := by
  classical
  have : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  set g := hφ.aemeasurable.mk (φ ∘ h₁)
  have hg_meas : Measurable g := hφ.aemeasurable.measurable_mk
  set N := toMeasurable μ {x | φ (h₁ x) ≠ g x}
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hφ.aemeasurable.ae_eq_mk
  have hs_meas : MeasurableSet (Icc a b \ N) :=
    measurableSet_Icc.diff (measurableSet_toMeasurable μ _)
  choose K hK_sub hK_closed hK_meas hK_cont using fun n : ℕ ↦
    hh₁.exists_isClosed_measure_sdiff_lt_continuousOn hs_meas.nullMeasurableSet (measure_ne_top μ _)
      (ENNReal.div_ne_zero.2 ⟨one_ne_zero,
        ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩⟩)
  set K_all := ⋃ n : ℕ, K n
  have hK_all_meas : MeasurableSet K_all := MeasurableSet.iUnion fun n ↦ (hK_closed n).measurableSet
  have hK_all_sub : K_all ⊆ Icc a b \ N := iUnion_subset hK_sub
  have hK_all_null : μ (Icc a b \ K_all) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
    have hsub : Icc a b \ K_all ⊆ N ∪ ((Icc a b \ N) \ K n) := fun x hx ↦
      if hxN : x ∈ N then Or.inl hxN
      else Or.inr ⟨⟨hx.1, hxN⟩, fun hxn ↦ hx.2 (mem_iUnion.2 ⟨n, hxn⟩)⟩
    calc μ (Icc a b \ K_all) ≤ μ (N ∪ ((Icc a b \ N) \ K n)) := measure_mono hsub
      _ ≤ μ N + μ ((Icc a b \ N) \ K n) := measure_union_le _ _
      _ ≤ 0 + 1 / ((n : ℝ≥0∞) + 1) := by rw [hN_zero]; exact add_le_add_right (hK_meas n).le 0
      _ ≤ ε := by
        rw [zero_add, one_div]
        exact (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)).trans hn.le
  set E := ⋃ n : ℕ, h₁ '' K n
  have hE_eq : E = h₁ '' K_all := by simp only [E, K_all, image_iUnion]
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun n ↦
    ((isCompact_Icc.of_isClosed_subset (hK_closed n)
      ((hK_sub n).trans sdiff_subset)).image_of_continuousOn (hK_cont n)).isClosed.measurableSet
  have hE_null_μ : μ (h₁ ⁻¹' Eᶜ) = 0 := by
    have hsub : h₁ ⁻¹' Eᶜ ⊆ (Icc a b)ᶜ ∪ (Icc a b \ K_all) := fun x hx ↦
      if hxI : x ∈ Icc a b then Or.inr ⟨hxI, fun hxK ↦ hx (hE_eq ▸ ⟨x, hxK, rfl⟩)⟩
      else Or.inl hxI
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hμ_supp, hK_all_null, add_zero]))) bot_le
  have hE_null_ν : ν (h₂ ⁻¹' Eᶜ) = 0 := by
    rw [← Measure.map_apply hh₂ hE_meas.compl, ← hmap, Measure.map_apply hh₁ hE_meas.compl]
    exact hE_null_μ
  set φ₁ : ℝ → ℝ := fun y ↦ Real.arctan (φ y)
  set g₁ : ℝ → ℝ := fun x ↦ Real.arctan (g x)
  have hg₁_meas : Measurable g₁ := Real.continuous_arctan.measurable.comp hg_meas
  have hS : ∀ q : ℚ, ∃ S : Set ℝ, MeasurableSet S ∧
      h₁ '' (K_all ∩ g₁ ⁻¹' Ioi (q : ℝ)) ⊆ S ∧
      Disjoint S (h₁ '' (K_all \ (K_all ∩ g₁ ⁻¹' Ioi (q : ℝ)))) := by
    intro q
    set B := K_all ∩ g₁ ⁻¹' Ioi (q : ℝ)
    set B' := K_all \ B
    have hB_meas : MeasurableSet B := hK_all_meas.inter (hg₁_meas measurableSet_Ioi)
    have hdisj : Disjoint (h₁ '' B) (h₁ '' B') := by
      rw [disjoint_left]; rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hgx₁ : g x₁ = φ (h₁ x₁) := by
        by_contra hne; exact (hK_all_sub hx₁.1).2 (subset_toMeasurable μ _ (fun h ↦ hne h.symm))
      have hgx₂ : g x₂ = φ (h₁ x₂) := by
        by_contra hne; exact (hK_all_sub hx₂.1).2 (subset_toMeasurable μ _ (fun h ↦ hne h.symm))
      have h1 : (q : ℝ) < φ₁ (h₁ x₁) := by simpa [φ₁, g₁, hgx₁] using hx₁.2
      exact hx₂.2 ⟨hx₂.1, by simpa [φ₁, g₁, hgx₂, heq] using h1⟩
    obtain ⟨S, hS1, hS2, hS_meas⟩ :=
      (hB_meas.analyticSet_image hh₁).measurablySeparable
        ((hK_all_meas.diff hB_meas).analyticSet_image hh₁) hdisj
    exact ⟨S, hS_meas, hS1, hS2.symm⟩
  choose S hS_meas hS_sub hS_disj using hS
  let S' : ℚ → Set ℝ := fun q ↦ E ∩ ⋃ (r : ℚ) (_ : q ≤ r), S r
  have hS'_meas : ∀ q : ℚ, MeasurableSet (S' q) := fun q ↦
    hE_meas.inter (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ hS_meas r)
  have hS'_mem : ∀ {y : ℝ}, y ∈ E → ∀ q : ℚ, y ∈ S' q ↔ (q : ℝ) < φ₁ y := by
    intro y hy q
    rw [hE_eq] at hy
    obtain ⟨x, hxK, rfl⟩ := hy
    have hgx : g x = φ (h₁ x) := by
      by_contra hne; exact (hK_all_sub hxK).2 (subset_toMeasurable μ _ (fun h ↦ hne h.symm))
    have hg₁x : g₁ x = φ₁ (h₁ x) := congrArg Real.arctan hgx
    constructor
    · rintro ⟨_, hyU⟩
      simp only [mem_iUnion, exists_prop] at hyU
      obtain ⟨r, hqr, hyr⟩ := hyU
      by_contra hnot
      refine (disjoint_left.1 (hS_disj r) hyr) ⟨x, ⟨hxK, fun hxB ↦ hnot ?_⟩, rfl⟩
      exact (Rat.cast_le.2 hqr).trans_lt (hg₁x ▸ hxB.2)
    · intro hlt
      refine ⟨hE_eq ▸ ⟨x, hxK, rfl⟩, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨le_rfl, ?_⟩⟩⟩
      exact hS_sub q ⟨x, ⟨hxK, by simpa only [mem_preimage, mem_Ioi, hg₁x] using hlt⟩, rfl⟩
  set ψ₁ : ℝ → ℝ := fun y ↦ sSup (insert (-2 : ℝ) ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | y ∈ S' q}))
  have hψ₁_meas : Measurable ψ₁ := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hset : ψ₁ ⁻¹' Ioi c =
        if c < -2 then univ else ⋃ q : ℚ, if c < (q : ℝ) then S' q else ∅ := by
      ext y; simp only [mem_preimage, mem_Ioi, ψ₁]
      have hbdd : BddAbove (insert (-2 : ℝ) ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | y ∈ S' q})) := by
        by_cases hyE : y ∈ E
        · refine ⟨2, ?_⟩; rintro x (rfl | ⟨q, hq, rfl⟩)
          · norm_num
          · exact (((hS'_mem hyE q).1 hq).trans
              ((Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_lt_four]))).le
        · have hemp : {q : ℚ | y ∈ S' q} = ∅ := by
            ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            exact fun hm ↦ hyE hm.1
          rw [hemp, image_empty, insert_empty_eq]; exact bddAbove_singleton
      split_ifs with hc
      · exact iff_of_true (hc.trans_le (le_csSup hbdd (mem_insert _ _))) (mem_univ _)
      · simp only [mem_iUnion]
        rw [lt_csSup_iff hbdd (insert_nonempty _ _)]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, rfl | ⟨q, hq, rfl⟩, hcx⟩
          · exact absurd hcx hc
          · refine ⟨q, ?_⟩; rw [ite_eq_left hcx]; exact hq
        · rintro ⟨q, hq⟩; split_ifs at hq with hcq
          · exact ⟨q, Or.inr ⟨q, hq, rfl⟩, hcq⟩
          · exact absurd hq (notMem_empty _)
    rw [hset]
    split_ifs
    · exact MeasurableSet.univ
    · refine MeasurableSet.iUnion fun q ↦ ?_
      split_ifs
      · exact hS'_meas q
      · exact MeasurableSet.empty
  have hψ₁_eq : ∀ {y : ℝ}, y ∈ E → ψ₁ y = φ₁ y := by
    intro y hyE
    have hlow : -2 < φ₁ y := (by linarith [Real.pi_lt_four] : (-2 : ℝ) < -(Real.pi / 2)).trans
      (Real.neg_pi_div_two_lt_arctan _)
    have hhigh : φ₁ y < 2 := (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_lt_four])
    have hbdd : BddAbove (insert (-2 : ℝ) ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | y ∈ S' q})) := by
      refine ⟨2, ?_⟩
      rintro x (rfl | ⟨q, hq, rfl⟩)
      · norm_num
      · exact (((hS'_mem hyE q).1 hq).trans hhigh).le
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) (le_of_forall_lt fun r hr ↦ ?_)
    · rintro x (rfl | ⟨q, hq, rfl⟩)
      · exact hlow.le
      · exact ((hS'_mem hyE q).1 hq).le
    · obtain ⟨q, hqr, hqφ⟩ := exists_rat_btwn (max_lt hlow hr)
      exact ((le_max_right _ _).trans_lt hqr).trans_le
        (le_csSup hbdd (Or.inr ⟨q, (hS'_mem hyE q).2 hqφ, rfl⟩))
  set ψ : ℝ → ℝ := fun y ↦ Real.tan (ψ₁ y)
  have hψ_meas : Measurable ψ := by
    have hψ_eq_tan : ψ = fun y ↦ Real.sin (ψ₁ y) / Real.cos (ψ₁ y) :=
      funext fun y ↦ Real.tan_eq_sin_div_cos (ψ₁ y)
    rw [hψ_eq_tan]
    exact (Real.continuous_sin.measurable.comp hψ₁_meas).div
      (Real.continuous_cos.measurable.comp hψ₁_meas)
  have hψ_eq : ∀ {y : ℝ}, y ∈ E → ψ y = φ y := fun hyE ↦ by
    dsimp only [ψ, φ₁]; rw [hψ₁_eq hyE, Real.tan_arctan]
  exact ⟨ψ, hψ_meas, (ae_iff.2 hE_null_μ).mono fun _ hx ↦ hψ_eq hx,
    (ae_iff.2 hE_null_ν).mono fun _ ht ↦ hψ_eq ht⟩

/-- Rearrangement preserves integrability and the integral of `φ ∘ |f|` on `[a, b]`. -/
theorem setIntegral_comp_nonincRearr_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEMeasurable f (volume.restrict (Icc a b)))
    (hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b)) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun x ↦ φ |f x|) (Icc a b)) :
    IntegrableOn (fun t ↦ φ (nonincRearr f a b t)) (Icc 0 (b - a)) ∧
      ∫ t in Icc 0 (b - a), φ (nonincRearr f a b t) = ∫ x in Icc a b, φ |f x| := by
  set μ := volume.restrict (Icc a b)
  set ν := volume.restrict (Icc 0 (b - a))
  set h₁ : ℝ → ℝ := fun x ↦ |hf.mk f x|
  set h₂ : ℝ → ℝ := fun t ↦ if t ∈ Icc 0 (b - a) then nonincRearr f a b t else 0
  have hh₁ : Measurable h₁ := continuous_abs.measurable.comp hf.measurable_mk
  have hh₂ : Measurable h₂ := measurable_piecewise_nonincRearr f a b hbdd
  have hmap : μ.map h₁ = ν.map h₂ := by
    have : IsFiniteMeasure (μ.map h₁) := Measure.isFiniteMeasure_map μ h₁
    refine ext_of_generate_finite (range Ioi)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ))
      (fun s hs t ht _ ↦ ?_) ?_ ?_
    · obtain ⟨u, rfl⟩ := hs; obtain ⟨v, rfl⟩ := ht
      exact ⟨max u v, by rw [Ioi_inter_Ioi]⟩
    · rintro - ⟨y, rfl⟩
      rw [Measure.map_apply hh₁ measurableSet_Ioi, Measure.map_apply hh₂ measurableSet_Ioi]
      rcases lt_or_ge y 0 with hy0 | hy0
      · have h1 : h₁ ⁻¹' Ioi y = univ := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, h₁]
          exact hy0.trans_le (abs_nonneg _)
        have h2 : h₂ ⁻¹' Ioi y = univ := by
          ext t; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, h₂]
          split_ifs
          · exact hy0.trans_le (nonincRearr_nonneg _ _ _ _)
          · exact hy0
        rw [h1, h2, Measure.restrict_apply MeasurableSet.univ,
          Measure.restrict_apply MeasurableSet.univ, univ_inter, univ_inter,
          Real.volume_Icc, Real.volume_Icc, sub_zero]
      · have hL : μ (h₁ ⁻¹' Ioi y) = eDistributionFn f a b y := by
          rw [← eDistributionFn_congr_ae hf.ae_eq_mk.symm y, eDistributionFn_eq_measure_restrict]
          rfl
        have hR : ν (h₂ ⁻¹' Ioi y) = eDistributionFn f a b y := by
          rw [eDistributionFn_eq_measure_nonincRearr hab hbdd hy0,
            Measure.restrict_apply' measurableSet_Icc, inter_comm]
          congr 1; ext t
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, h₂]
          exact ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, by rwa [ite_eq_left ht] at hlt⟩,
            fun ⟨ht, hlt⟩ ↦ ⟨ht, by rwa [ite_eq_left ht]⟩⟩
        rw [hL, hR]
    · rw [Measure.map_apply hh₁ MeasurableSet.univ, Measure.map_apply hh₂ MeasurableSet.univ,
        preimage_univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, univ_inter,
        Real.volume_Icc, Real.volume_Icc, sub_zero]
  have hφ₁_ae : (fun x ↦ φ |f x|) =ᵐ[μ] (φ ∘ h₁) :=
    hf.ae_eq_mk.mono fun x hx ↦ by simp only [Function.comp_apply, h₁, hx]
  have hφ₂_ae : (fun t ↦ φ (nonincRearr f a b t)) =ᵐ[ν] (φ ∘ h₂) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Function.comp_apply, h₂, ite_eq_left ht]
  have hφ_int₁ : Integrable (φ ∘ h₁) μ := hφ.congr hφ₁_ae
  have hμ_supp : μ (Icc a b)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  obtain ⟨ψ, hψ_meas, hψ₁_ae, hψ₂_ae⟩ :=
    exists_measurable_ae_comp_eq hh₁ hh₂ hmap hμ_supp hφ_int₁.aestronglyMeasurable
  have hψ_aesm : AEStronglyMeasurable ψ (μ.map h₁) := hψ_meas.aestronglyMeasurable
  have hψ_int_map : Integrable ψ (μ.map h₁) :=
    (integrable_map_measure hψ_aesm hh₁.aemeasurable).2 (hφ_int₁.congr hψ₁_ae.symm)
  have hψ_int₂ : Integrable (ψ ∘ h₂) ν :=
    (integrable_map_measure (hmap ▸ hψ_aesm) hh₂.aemeasurable).1 (hmap ▸ hψ_int_map)
  refine ⟨(hψ_int₂.congr hψ₂_ae).congr hφ₂_ae.symm, ?_⟩
  calc ∫ t in Icc 0 (b - a), φ (nonincRearr f a b t)
        = ∫ t, (φ ∘ h₂) t ∂ν := integral_congr_ae hφ₂_ae
    _ = ∫ t, (ψ ∘ h₂) t ∂ν := integral_congr_ae hψ₂_ae.symm
    _ = ∫ y, ψ y ∂(ν.map h₂) := (integral_map hh₂.aemeasurable (hmap ▸ hψ_aesm)).symm
    _ = ∫ y, ψ y ∂(μ.map h₁) := by rw [hmap]
    _ = ∫ x, (ψ ∘ h₁) x ∂μ := integral_map hh₁.aemeasurable hψ_aesm
    _ = ∫ x, (φ ∘ h₁) x ∂μ := integral_congr_ae hψ₁_ae
    _ = ∫ x in Icc a b, φ |f x| := integral_congr_ae hφ₁_ae.symm

end Papers.arxiv_2607_03450
