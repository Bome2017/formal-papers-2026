module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Combinatorial Complexity of Double-Wedge Intersections

This module formalizes Section 3.1 (`sec:complexity`, `thm:complexityOfIntersection`,
`main.tex:221-260`) of `arXiv:2604.23330`: for every `k : ℕ`, there exists an arrangement of
`n = 2k` double-wedges whose intersection consists of `(k + 1)²` interior-disjoint convex
regions (equivalently, its interior has exactly `(k + 1)²` connected components). We also
formalize the `π/4`-rotation remark (`main.tex:258`) producing a pure hourglass arrangement with
`(k + 1)²` interior-disjoint regions.

## Main definitions

* `gratingBowtie`, `gratingHourglass`, `gratingArrangement`: the vertical grating of `k` bowties
  and horizontal grating of `k` hourglasses with slope parameter `m = 2k + 1`.
* `gratingInter`, `gratingOpenCell`, `gratingClosedCell`: the common intersection and its
  `(k + 1)²` open/closed convex grid regions.
* `pureHourglassArrangement`: the `π/4`-rotated arrangement consisting solely of `2k` hourglasses.

## Main results

* `thm_complexityOfIntersection`: Theorem 3.1 (`thm:complexityOfIntersection`, `main.tex:223-225`).
* `pureHourglass_complexity`: pure hourglass arrangement variant (`main.tex:258`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_23330

/-! ### Grating construction -/

/-- Slope parameter `m = 2k + 3` ensuring every vertical grating region meets every horizontal
grating region and `m ≥ 3` for all `k : ℕ`. -/
def gratingSlope (k : ℕ) : ℝ := 2 * (k : ℝ) + 3

theorem gratingSlope_pos (k : ℕ) : 0 < gratingSlope k := by
  dsimp [gratingSlope]; positivity

/-- The `r`-th bowtie in the vertical grating: origin `(2r, 0)` and slopes `±(2k + 1)`. -/
def gratingBowtie (k : ℕ) (r : Fin k) : DoubleWedge where
  line₁ := ⟨gratingSlope k, -gratingSlope k * (2 * (r.val : ℝ))⟩
  line₂ := ⟨-gratingSlope k, gratingSlope k * (2 * (r.val : ℝ))⟩
  hslope := by
    have h := gratingSlope_pos k
    linarith
  kind := .bowtie

/-- The `s`-th hourglass in the horizontal grating: origin `(0, 2s)` and slopes `±1/(2k + 1)`. -/
def gratingHourglass (k : ℕ) (s : Fin k) : DoubleWedge where
  line₁ := ⟨(gratingSlope k)⁻¹, 2 * (s.val : ℝ)⟩
  line₂ := ⟨-(gratingSlope k)⁻¹, 2 * (s.val : ℝ)⟩
  hslope := by
    have h : 0 < (gratingSlope k)⁻¹ := inv_pos.mpr (gratingSlope_pos k)
    linarith
  kind := .hourglass

theorem mem_gratingBowtie_iff (k : ℕ) (r : Fin k) (p : Pt) :
    p ∈ (gratingBowtie k r).toSet ↔ |p 1| ≤ gratingSlope k * |p 0 - 2 * (r.val : ℝ)| := by
  rw [DoubleWedge.mem_toSet_bowtie_iff _ rfl]
  simp only [gratingBowtie, DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
    NonVerticalLine.eval_coords]
  have hm : 0 < gratingSlope k := gratingSlope_pos k
  have h1 : gratingSlope k * p 0 + -gratingSlope k * (2 * (r.val : ℝ)) =
      gratingSlope k * (p 0 - 2 * (r.val : ℝ)) := by ring
  have h2 : -gratingSlope k * p 0 + gratingSlope k * (2 * (r.val : ℝ)) =
      -(gratingSlope k * (p 0 - 2 * (r.val : ℝ))) := by ring
  rw [h1, h2, abs_le]
  rcases le_total (p 0 - 2 * (r.val : ℝ)) 0 with h | h
  · rw [abs_of_nonpos h, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · rw [abs_of_nonneg h, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]

theorem mem_gratingHourglass_iff (k : ℕ) (s : Fin k) (p : Pt) :
    p ∈ (gratingHourglass k s).toSet ↔ |p 0| ≤ gratingSlope k * |p 1 - 2 * (s.val : ℝ)| := by
  rw [DoubleWedge.mem_toSet_hourglass_iff _ rfl]
  simp only [gratingHourglass, DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
    NonVerticalLine.eval_coords]
  have hm : 0 < gratingSlope k := gratingSlope_pos k
  have hmi : 0 < (gratingSlope k)⁻¹ := inv_pos.mpr hm
  have hmax : max ((gratingSlope k)⁻¹ * p 0 + 2 * (s.val : ℝ))
      (-(gratingSlope k)⁻¹ * p 0 + 2 * (s.val : ℝ)) =
      2 * (s.val : ℝ) + (gratingSlope k)⁻¹ * |p 0| := by
    rcases le_total (p 0) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right (by nlinarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left (by nlinarith)]; ring
  have hmin : min ((gratingSlope k)⁻¹ * p 0 + 2 * (s.val : ℝ))
      (-(gratingSlope k)⁻¹ * p 0 + 2 * (s.val : ℝ)) =
      2 * (s.val : ℝ) - (gratingSlope k)⁻¹ * |p 0| := by
    rcases le_total (p 0) 0 with h | h
    · rw [abs_of_nonpos h, min_eq_left (by nlinarith)]; ring
    · rw [abs_of_nonneg h, min_eq_right (by nlinarith)]; ring
  rw [hmax, hmin]
  have hstep : 2 * (s.val : ℝ) + (gratingSlope k)⁻¹ * |p 0| ≤ p 1 ∨
      p 1 ≤ 2 * (s.val : ℝ) - (gratingSlope k)⁻¹ * |p 0| ↔
      (gratingSlope k)⁻¹ * |p 0| ≤ |p 1 - 2 * (s.val : ℝ)| := by
    rw [le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [hstep, inv_mul_le_iff₀ hm]

private theorem gratingElem_injective (k : ℕ) :
    Function.Injective
      (Sum.elim (gratingBowtie k) (gratingHourglass k) : Fin k ⊕ Fin k → DoubleWedge) := by
  intro a b hab
  cases a with
  | inl r₁ =>
    cases b with
    | inl r₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.intercept) hab
      simp only [Sum.elim_inl, gratingBowtie] at h
      have hm : gratingSlope k ≠ 0 := ne_of_gt (gratingSlope_pos k)
      have hr : (r₁.val : ℝ) = (r₂.val : ℝ) := by
        have : gratingSlope k * ((r₁.val : ℝ) - (r₂.val : ℝ)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hm)
      exact congrArg Sum.inl (Fin.ext (Nat.cast_injective hr))
    | inr s₂ =>
      have hk := congrArg DoubleWedge.kind hab
      simp [gratingBowtie, gratingHourglass] at hk
  | inr s₁ =>
    cases b with
    | inl r₂ =>
      have hk := congrArg DoubleWedge.kind hab
      simp [gratingBowtie, gratingHourglass] at hk
    | inr s₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.intercept) hab
      simp only [Sum.elim_inr, gratingHourglass] at h
      have hs : (s₁.val : ℝ) = (s₂.val : ℝ) := by linarith
      exact congrArg Sum.inr (Fin.ext (Nat.cast_injective hs))

/-- The `2k`-element double-wedge arrangement consisting of the vertical grating of `k` bowties
and the horizontal grating of `k` hourglasses. -/
def gratingArrangement (k : ℕ) : Finset DoubleWedge :=
  Finset.univ.map ⟨Sum.elim (gratingBowtie k) (gratingHourglass k), gratingElem_injective k⟩

theorem card_gratingArrangement (k : ℕ) : (gratingArrangement k).card = 2 * k := by
  rw [gratingArrangement, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

/-- No bounding line in `gratingArrangement k` is horizontal (or vertical). -/
theorem gratingArrangement_nonhorizontal (k : ℕ) {d : DoubleWedge}
    (hd : d ∈ gratingArrangement k) : d.line₁.slope ≠ 0 ∧ d.line₂.slope ≠ 0 := by
  rw [gratingArrangement, Finset.mem_map] at hd
  obtain ⟨x, -, rfl⟩ := hd
  have hm := gratingSlope_pos k
  have hmi : 0 < (gratingSlope k)⁻¹ := inv_pos.mpr hm
  cases x with
  | inl r => simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, gratingBowtie]
             exact ⟨by linarith, by linarith⟩
  | inr s => simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, gratingHourglass]
             exact ⟨by linarith, by linarith⟩

/-- Common intersection of all `2k` double-wedges in `gratingArrangement k`. -/
def gratingInter (k : ℕ) : Set Pt := ⋂ d ∈ gratingArrangement k, d.toSet

theorem mem_gratingInter_iff (k : ℕ) (p : Pt) :
    p ∈ gratingInter k ↔
      (∀ r : Fin k, |p 1| ≤ gratingSlope k * |p 0 - 2 * (r.val : ℝ)|) ∧
      (∀ s : Fin k, |p 0| ≤ gratingSlope k * |p 1 - 2 * (s.val : ℝ)|) := by
  simp only [gratingInter, Set.mem_iInter, gratingArrangement, Finset.mem_map, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
    · exact (mem_gratingBowtie_iff k r p).1 (h _ ⟨Sum.inl r, rfl⟩)
    · exact (mem_gratingHourglass_iff k s p).1 (h _ ⟨Sum.inr s, rfl⟩)
  · rintro ⟨hb, hh⟩ d ⟨x, rfl⟩
    cases x with
    | inl r => exact (mem_gratingBowtie_iff k r p).2 (hb r)
    | inr s => exact (mem_gratingHourglass_iff k s p).2 (hh s)

/-- Strict interior characterization of `gratingInter k`. -/
theorem mem_interior_gratingInter_iff (k : ℕ) (p : Pt) :
    p ∈ interior (gratingInter k) ↔
      (∀ r : Fin k, |p 1| < gratingSlope k * |p 0 - 2 * (r.val : ℝ)|) ∧
      (∀ s : Fin k, |p 0| < gratingSlope k * |p 1 - 2 * (s.val : ℝ)|) := by
  constructor
  · intro hp
    have hp_sub : p ∈ gratingInter k := interior_subset hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hpert : ∀ dx dy : ℝ, |dx| + |dy| < ε → mkPt (p 0 + dx) (p 1 + dy) ∈ gratingInter k := by
      intro dx dy hxy
      apply hball
      rw [Metric.mem_ball, dist_comm]
      have hdist : dist p (mkPt (p 0 + dx) (p 1 + dy)) ≤
          |p 0 - (p 0 + dx)| + |p 1 - (p 1 + dy)| := by
        simpa only [mkPt_eta] using dist_mkPt_le (p 0) (p 1) (p 0 + dx) (p 1 + dy)
      simp only [sub_add_cancel_left, abs_neg] at hdist
      linarith
    have hm : 0 < gratingSlope k := gratingSlope_pos k
    refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
    · have hle := ((mem_gratingInter_iff k p).1 hp_sub).1 r
      by_contra hnot
      push Not at hnot
      have heq : |p 1| = gratingSlope k * |p 0 - 2 * (r.val : ℝ)| := le_antisymm hle hnot
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      have hδlt : δ < ε := by dsimp [δ]; linarith
      by_cases hy : 0 ≤ p 1
      · have hq := ((mem_gratingInter_iff k _).1
          (hpert 0 δ (by simp [abs_of_pos hδ, hδlt]))).1 r
        simp only [mkPt_zero, mkPt_one, add_zero] at hq
        rw [abs_of_nonneg hy] at heq
        rw [abs_of_nonneg (by linarith : 0 ≤ p 1 + δ)] at hq
        linarith
      · push Not at hy
        have hq := ((mem_gratingInter_iff k _).1
          (hpert 0 (-δ) (by simp [abs_of_pos hδ, hδlt]))).1 r
        simp only [mkPt_zero, mkPt_one, add_zero] at hq
        rw [abs_of_neg hy] at heq
        rw [abs_of_neg (by linarith : p 1 + -δ < 0)] at hq
        linarith
    · have hle := ((mem_gratingInter_iff k p).1 hp_sub).2 s
      by_contra hnot
      push Not at hnot
      have heq : |p 0| = gratingSlope k * |p 1 - 2 * (s.val : ℝ)| := le_antisymm hle hnot
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      have hδlt : δ < ε := by dsimp [δ]; linarith
      by_cases hx : 0 ≤ p 0
      · have hq := ((mem_gratingInter_iff k _).1
          (hpert δ 0 (by simp [abs_of_pos hδ, hδlt]))).2 s
        simp only [mkPt_zero, mkPt_one, add_zero] at hq
        rw [abs_of_nonneg hx] at heq
        rw [abs_of_nonneg (by linarith : 0 ≤ p 0 + δ)] at hq
        linarith
      · push Not at hx
        have hq := ((mem_gratingInter_iff k _).1
          (hpert (-δ) 0 (by simp [abs_of_pos hδ, hδlt]))).2 s
        simp only [mkPt_zero, mkPt_one, add_zero] at hq
        rw [abs_of_neg hx] at heq
        rw [abs_of_neg (by linarith : p 0 + -δ < 0)] at hq
        linarith
  · rintro ⟨hb, hh⟩
    let U : Set Pt :=
      (⋂ r : Fin k, {q : Pt | |q 1| < gratingSlope k * |q 0 - 2 * (r.val : ℝ)|}) ∩
      (⋂ s : Fin k, {q : Pt | |q 0| < gratingSlope k * |q 1 - 2 * (s.val : ℝ)|})
    have hUopen : IsOpen U := by
      refine (isOpen_iInter_of_finite fun r ↦ ?_).inter (isOpen_iInter_of_finite fun s ↦ ?_)
      · refine isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs ?_
        exact continuous_const.mul
          (((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs)
      · refine isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.abs ?_
        exact continuous_const.mul
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs)
    have hUsub : U ⊆ gratingInter k := by
      intro q hq
      rw [mem_gratingInter_iff]
      simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hq
      exact ⟨fun r ↦ (hq.1 r).le, fun s ↦ (hq.2 s).le⟩
    refine interior_maximal hUsub hUopen ?_
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨hb, hh⟩

/-! ### Decomposition into `(k + 1)²` convex grid regions -/

/-- Open 1D slab `I(k, i)` between consecutive even integers `0, 2, …, 2(k - 1)`. -/
def gratingSlabOpen (k : ℕ) (i : Fin (k + 1)) : Set ℝ :=
  {x : ℝ | (∀ r : Fin k, r.val < i.val → 2 * (r.val : ℝ) < x) ∧
           (∀ r : Fin k, i.val ≤ r.val → x < 2 * (r.val : ℝ))}

/-- Representative coordinate `2i - 1` inside `gratingSlabOpen k i`. -/
def gratingRepCoord (i : ℕ) : ℝ := 2 * (i : ℝ) - 1

theorem gratingRepCoord_mem_slabOpen (k : ℕ) (i : Fin (k + 1)) :
    gratingRepCoord i.val ∈ gratingSlabOpen k i := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have : (r.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hr
    dsimp [gratingRepCoord]; linarith
  · have : (i.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr
    dsimp [gratingRepCoord]; linarith

theorem isOpen_gratingSlabOpen (k : ℕ) (i : Fin (k + 1)) : IsOpen (gratingSlabOpen k i) := by
  have heq : gratingSlabOpen k i =
      (⋂ r : Fin k, if r.val < i.val then {x : ℝ | 2 * (r.val : ℝ) < x} else Set.univ) ∩
      (⋂ r : Fin k, if i.val ≤ r.val then {x : ℝ | x < 2 * (r.val : ℝ)} else Set.univ) := by
    ext x
    simp only [gratingSlabOpen, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · split_ifs with hr
        · exact h1 r hr
        · trivial
      · split_ifs with hr
        · exact h2 r hr
        · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · simpa [hr] using h1 r
      · simpa [hr] using h2 r
  rw [heq]
  refine (isOpen_iInter_of_finite fun r ↦ ?_).inter (isOpen_iInter_of_finite fun r ↦ ?_)
  · split_ifs
    · exact isOpen_lt continuous_const continuous_id
    · exact isOpen_univ
  · split_ifs
    · exact isOpen_lt continuous_id continuous_const
    · exact isOpen_univ

theorem disjoint_gratingSlabOpen (k : ℕ) {i j : Fin (k + 1)} (hij : i ≠ j) :
    Disjoint (gratingSlabOpen k i) (gratingSlabOpen k j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · let r : Fin k := ⟨i.val, by omega⟩
    have h1 := hi.2 r le_rfl
    have h2 := hj.1 r hlt
    linarith
  · let r : Fin k := ⟨j.val, by omega⟩
    have h1 := hj.2 r le_rfl
    have h2 := hi.1 r hgt
    linarith

/-- Every real number avoiding `{0, 2, …, 2(k - 1)}` lies in some open slab
`gratingSlabOpen k i`. -/
theorem exists_mem_gratingSlabOpen (k : ℕ) {x : ℝ} (hx : ∀ r : Fin k, x ≠ 2 * (r.val : ℝ)) :
    ∃ i : Fin (k + 1), x ∈ gratingSlabOpen k i := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ 2 * (r.val : ℝ) < x
  have hcard : S.card < k + 1 :=
    lt_of_le_of_lt (S.card_le_univ.trans (by simp)) (Nat.lt_succ_self k)
  refine ⟨⟨S.card, hcard⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · -- If r.val < S.card, then 2*r < x (otherwise S ⊆ {r' | r' < r}, so S.card ≤ r.val).
    by_contra hle; push Not at hle
    have hsub : S ⊆ Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val := by
      intro r' hr'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      have hlt : (r'.val : ℝ) < (r.val : ℝ) := by linarith
      exact_mod_cast hlt
    have hle_card : S.card ≤ r.val := by
      calc S.card ≤ (Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val).card :=
            Finset.card_le_card hsub
        _ = r.val := by
            have hbi : (Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val).card =
                (Finset.range r.val).card := by
              refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
              · intro r' hr'; simp_all
              · intro a _ b _ h; exact Fin.ext h
              · intro n hn
                simp only [Finset.mem_range] at hn
                exact ⟨⟨n, lt_trans hn r.isLt⟩,
                  by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn, rfl⟩
            rw [hbi, Finset.card_range]
    dsimp only at hr
    omega
  · -- If S.card ≤ r.val, then x < 2*r (otherwise {r' | r' ≤ r} ⊆ S, so r.val + 1 ≤ S.card).
    have hne := hx r
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      have hsub : (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val) ⊆ S := by
        intro r' hr'
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
        have : (r'.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr'
        linarith
      have hge_card : r.val + 1 ≤ S.card := by
        have hbi : (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val).card =
            (Finset.range (r.val + 1)).card := by
          refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
          · intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr' ⊢
            omega
          · intro a _ b _ h; exact Fin.ext h
          · intro n hn
            simp only [Finset.mem_range] at hn
            exact ⟨⟨n, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        calc r.val + 1 = (Finset.range (r.val + 1)).card := (Finset.card_range _).symm
          _ = (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val).card := hbi.symm
          _ ≤ S.card := Finset.card_le_card hsub
      dsimp only at hr
      omega

/-- The `(i, j)` open grid cell inside `interior (gratingInter k)`. -/
def gratingOpenCell (k : ℕ) (i j : Fin (k + 1)) : Set Pt :=
  {p ∈ interior (gratingInter k) | p 0 ∈ gratingSlabOpen k i ∧ p 1 ∈ gratingSlabOpen k j}

/-- The `(i, j)` closed convex region `closure (gratingOpenCell k i j)`. -/
def gratingClosedCell (k : ℕ) (i j : Fin (k + 1)) : Set Pt :=
  closure (gratingOpenCell k i j)

theorem gratingRep_mem_openCell (k : ℕ) (i j : Fin (k + 1)) :
    mkPt (gratingRepCoord i.val) (gratingRepCoord j.val) ∈ gratingOpenCell k i j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_interior_gratingInter_iff]
    simp only [mkPt_zero, mkPt_one]
    have hcoord_abs : ∀ c : Fin (k + 1), |gratingRepCoord c.val| < gratingSlope k := by
      intro c
      dsimp [gratingRepCoord, gratingSlope]
      rw [abs_lt]
      have h1 : (0 : ℝ) ≤ (c.val : ℝ) := Nat.cast_nonneg _
      have h2 : (c.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ c.isLt
      constructor <;> linarith
    have hsep : ∀ (c : Fin (k + 1)) (r : Fin k), 1 ≤ |gratingRepCoord c.val - 2 * (r.val : ℝ)| := by
      intro c r
      dsimp [gratingRepCoord]
      by_cases h : r.val < c.val
      · have : (r.val : ℝ) + 1 ≤ (c.val : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (c.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt h
        rw [abs_of_nonpos (by linarith)]; linarith
    have hm : 0 < gratingSlope k := gratingSlope_pos k
    refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
    · calc |gratingRepCoord j.val| < gratingSlope k := hcoord_abs j
        _ = gratingSlope k * 1 := (mul_one _).symm
        _ ≤ gratingSlope k * |gratingRepCoord i.val - 2 * (r.val : ℝ)| :=
            mul_le_mul_of_nonneg_left (hsep i r) hm.le
    · calc |gratingRepCoord i.val| < gratingSlope k := hcoord_abs i
        _ = gratingSlope k * 1 := (mul_one _).symm
        _ ≤ gratingSlope k * |gratingRepCoord j.val - 2 * (s.val : ℝ)| :=
            mul_le_mul_of_nonneg_left (hsep j s) hm.le
  · simpa using gratingRepCoord_mem_slabOpen k i
  · simpa using gratingRepCoord_mem_slabOpen k j

theorem isOpen_gratingOpenCell (k : ℕ) (i j : Fin (k + 1)) : IsOpen (gratingOpenCell k i j) := by
  have heq : gratingOpenCell k i j =
      interior (gratingInter k) ∩
      ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' gratingSlabOpen k i ∩
       (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' gratingSlabOpen k j) := rfl
  rw [heq]
  exact isOpen_interior.inter
    (((isOpen_gratingSlabOpen k i).preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
     ((isOpen_gratingSlabOpen k j).preimage (EuclideanSpace.proj (1 : Fin 2)).continuous))

theorem convex_gratingOpenCell (k : ℕ) (i j : Fin (k + 1)) : Convex ℝ (gratingOpenCell k i j) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hpi, hpx, hpy⟩
  rcases hq with ⟨hqi, hqx, hqy⟩
  rw [mem_interior_gratingInter_iff] at hpi hqi
  have hcomb_x : (a • p + b • q) 0 = a * p 0 + b * q 0 := by simp
  have hcomb_y : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  have hpos_ab : 0 < a ∨ 0 < b := by
    by_contra hnot; push Not at hnot; linarith
  have hslab_x : (a • p + b • q) 0 ∈ gratingSlabOpen k i := by
    rw [hcomb_x]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hp1 := hpx.1 r hr; have hq1 := hqx.1 r hr
      rcases hpos_ab with ha' | hb' <;> nlinarith
    · have hp2 := hpx.2 r hr; have hq2 := hqx.2 r hr
      rcases hpos_ab with ha' | hb' <;> nlinarith
  have hslab_y : (a • p + b • q) 1 ∈ gratingSlabOpen k j := by
    rw [hcomb_y]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hp1 := hpy.1 s hs; have hq1 := hqy.1 s hs
      rcases hpos_ab with ha' | hb' <;> nlinarith
    · have hp2 := hpy.2 s hs; have hq2 := hqy.2 s hs
      rcases hpos_ab with ha' | hb' <;> nlinarith
  refine ⟨?_, hslab_x, hslab_y⟩
  rw [mem_interior_gratingInter_iff]
  rw [hcomb_x, hcomb_y]
  have hm := gratingSlope_pos k
  refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
  · have htri : |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1| := by
      calc |a * p 1 + b * q 1| ≤ |a * p 1| + |b * q 1| := abs_add_le _ _
        _ = a * |p 1| + b * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hpr := hpi.1 r; have hqr := hqi.1 r
    by_cases hr : r.val < i.val
    · have h1 := hpx.1 r hr; have h2 := hqx.1 r hr
      rw [abs_of_pos (sub_pos.mpr h1)] at hpr
      rw [abs_of_pos (sub_pos.mpr h2)] at hqr
      have h3 : 2 * (r.val : ℝ) < a * p 0 + b * q 0 := by
        rcases hpos_ab with ha' | hb' <;> nlinarith
      rw [abs_of_pos (sub_pos.mpr h3)]
      have hlin : gratingSlope k * (a * p 0 + b * q 0 - 2 * (r.val : ℝ)) =
          a * (gratingSlope k * (p 0 - 2 * (r.val : ℝ))) +
          b * (gratingSlope k * (q 0 - 2 * (r.val : ℝ))) := by
        linear_combination (gratingSlope k * (2 * (r.val : ℝ))) * hab
      rw [hlin]
      rcases hpos_ab with ha' | hb' <;> nlinarith
    · have hr' : i.val ≤ r.val := Nat.le_of_not_lt hr
      have h1 := hpx.2 r hr'; have h2 := hqx.2 r hr'
      rw [abs_of_neg (sub_neg.mpr h1)] at hpr
      rw [abs_of_neg (sub_neg.mpr h2)] at hqr
      have h3 : a * p 0 + b * q 0 < 2 * (r.val : ℝ) := by
        rcases hpos_ab with ha' | hb' <;> nlinarith
      rw [abs_of_neg (sub_neg.mpr h3)]
      have hlin : gratingSlope k * -(a * p 0 + b * q 0 - 2 * (r.val : ℝ)) =
          a * (gratingSlope k * -(p 0 - 2 * (r.val : ℝ))) +
          b * (gratingSlope k * -(q 0 - 2 * (r.val : ℝ))) := by
        linear_combination -(gratingSlope k * (2 * (r.val : ℝ))) * hab
      rw [hlin]
      rcases hpos_ab with ha' | hb' <;> nlinarith
  · have htri : |a * p 0 + b * q 0| ≤ a * |p 0| + b * |q 0| := by
      calc |a * p 0 + b * q 0| ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
        _ = a * |p 0| + b * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hps := hpi.2 s; have hqs := hqi.2 s
    by_cases hs : s.val < j.val
    · have h1 := hpy.1 s hs; have h2 := hqy.1 s hs
      rw [abs_of_pos (sub_pos.mpr h1)] at hps
      rw [abs_of_pos (sub_pos.mpr h2)] at hqs
      have h3 : 2 * (s.val : ℝ) < a * p 1 + b * q 1 := by
        rcases hpos_ab with ha' | hb' <;> nlinarith
      rw [abs_of_pos (sub_pos.mpr h3)]
      have hlin : gratingSlope k * (a * p 1 + b * q 1 - 2 * (s.val : ℝ)) =
          a * (gratingSlope k * (p 1 - 2 * (s.val : ℝ))) +
          b * (gratingSlope k * (q 1 - 2 * (s.val : ℝ))) := by
        linear_combination (gratingSlope k * (2 * (s.val : ℝ))) * hab
      rw [hlin]
      rcases hpos_ab with ha' | hb' <;> nlinarith
    · have hs' : j.val ≤ s.val := Nat.le_of_not_lt hs
      have h1 := hpy.2 s hs'; have h2 := hqy.2 s hs'
      rw [abs_of_neg (sub_neg.mpr h1)] at hps
      rw [abs_of_neg (sub_neg.mpr h2)] at hqs
      have h3 : a * p 1 + b * q 1 < 2 * (s.val : ℝ) := by
        rcases hpos_ab with ha' | hb' <;> nlinarith
      rw [abs_of_neg (sub_neg.mpr h3)]
      have hlin : gratingSlope k * -(a * p 1 + b * q 1 - 2 * (s.val : ℝ)) =
          a * (gratingSlope k * -(p 1 - 2 * (s.val : ℝ))) +
          b * (gratingSlope k * -(q 1 - 2 * (s.val : ℝ))) := by
        linear_combination -(gratingSlope k * (2 * (s.val : ℝ))) * hab
      rw [hlin]
      rcases hpos_ab with ha' | hb' <;> nlinarith

theorem pairwise_disjoint_gratingOpenCell (k : ℕ) :
    Pairwise fun u v : Fin (k + 1) × Fin (k + 1) ↦
      Disjoint (gratingOpenCell k u.1 u.2) (gratingOpenCell k v.1 v.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
    exact Set.disjoint_left.1 (disjoint_gratingSlabOpen k hj) hp₁.2.2 hp₂.2.2
  · exact Set.disjoint_left.1 (disjoint_gratingSlabOpen k hi) hp₁.2.1 hp₂.2.1

theorem interior_gratingInter_eq_iUnion (k : ℕ) :
    interior (gratingInter k) = ⋃ u : Fin (k + 1) × Fin (k + 1), gratingOpenCell k u.1 u.2 := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · intro hp
    have hstrict := (mem_interior_gratingInter_iff k p).1 hp
    have hx : ∀ r : Fin k, p 0 ≠ 2 * (r.val : ℝ) := by
      intro r heq
      have hlt := hstrict.1 r
      rw [heq, sub_self, abs_zero, mul_zero] at hlt
      exact absurd hlt (not_lt_of_ge (abs_nonneg _))
    have hy : ∀ s : Fin k, p 1 ≠ 2 * (s.val : ℝ) := by
      intro s heq
      have hlt := hstrict.2 s
      rw [heq, sub_self, abs_zero, mul_zero] at hlt
      exact absurd hlt (not_lt_of_ge (abs_nonneg _))
    obtain ⟨i, hi⟩ := exists_mem_gratingSlabOpen k hx
    obtain ⟨j, hj⟩ := exists_mem_gratingSlabOpen k hy
    exact ⟨(i, j), hp, hi, hj⟩
  · rintro ⟨⟨i, j⟩, hp⟩
    exact hp.1

/-- The connected components of `interior (gratingInter k)` are in bijection with
`Fin (k + 1) × Fin (k + 1)`. -/
def connectedComponentInteriorGratingEquiv (k : ℕ) :
    ConnectedComponents (interior (gratingInter k)) ≃ Fin (k + 1) × Fin (k + 1) := by
  let U : Fin (k + 1) × Fin (k + 1) → Set (interior (gratingInter k)) :=
    fun u ↦ Subtype.val ⁻¹' gratingOpenCell k u.1 u.2
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun u v huv ↦ by
    change Disjoint (U u) (U v)
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.1 (pairwise_disjoint_gratingOpenCell k huv) hx hy
  have hunion : (⋃ u, U u) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, Set.mem_preimage]
    have hx : (x : Pt) ∈ ⋃ u : Fin (k + 1) × Fin (k + 1), gratingOpenCell k u.1 u.2 := by
      rw [← interior_gratingInter_eq_iUnion]; exact x.2
    exact Set.mem_iUnion.1 hx
  have hclopen : ∀ u, IsClopen (U u) := by
    intro u
    refine ⟨?_, (isOpen_gratingOpenCell k u.1 u.2).preimage continuous_subtype_val⟩
    rw [← isOpen_compl_iff]
    have hcompl : (U u)ᶜ = ⋃ (v : Fin (k + 1) × Fin (k + 1)) (_ : v ≠ u), U v := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨v, hv⟩ := Set.mem_iUnion.1 (hunion ▸ Set.mem_univ x)
        exact ⟨v, fun hvu ↦ hx (hvu ▸ hv), hv⟩
      · rintro ⟨v, hvu, hv⟩ hu
        exact Set.disjoint_left.1 (hdisj hvu) hv hu
    rw [hcompl]
    exact isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦
      (isOpen_gratingOpenCell k v.1 v.2).preimage continuous_subtype_val
  have hconn : ∀ u, IsConnected (U u) := by
    intro u
    refine ⟨⟨⟨mkPt (gratingRepCoord u.1.val) (gratingRepCoord u.2.val),
        (gratingRep_mem_openCell k u.1 u.2).1⟩, gratingRep_mem_openCell k u.1 u.2⟩, ?_⟩
    have himg : Subtype.val '' U u = gratingOpenCell k u.1 u.2 := by
      ext p
      simp only [U, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hp.1, hp⟩⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1
      (by rw [himg]; exact (convex_gratingOpenCell k u.1 u.2).isPreconnected)
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion hconn

theorem card_connectedComponent_interior_gratingInter (k : ℕ) :
    Nat.card (ConnectedComponents (interior (gratingInter k))) = (k + 1) ^ 2 := by
  rw [Nat.card_congr (connectedComponentInteriorGratingEquiv k)]
  simp [Nat.card_eq_fintype_card, sq]

theorem interior_gratingClosedCell (k : ℕ) (i j : Fin (k + 1)) :
    interior (gratingClosedCell k i j) = gratingOpenCell k i j := by
  refine subset_antisymm ?_ (interior_maximal subset_closure (isOpen_gratingOpenCell k i j))
  intro p hp
  have hp_mem : p ∈ interior (gratingInter k) := by
    have hcl : gratingClosedCell k i j ⊆ gratingInter k := by
      refine closure_minimal (fun q hq ↦ interior_subset hq.1) ?_
      rw [gratingInter]
      exact isClosed_biInter fun d _ ↦ d.isClosed_toSet
    exact interior_mono hcl hp
  have hp_u : p ∈ ⋃ v : Fin (k + 1) × Fin (k + 1), gratingOpenCell k v.1 v.2 := by
    rw [← interior_gratingInter_eq_iUnion]; exact hp_mem
  obtain ⟨⟨i', j'⟩, hp'⟩ := Set.mem_iUnion.1 hp_u
  by_cases heq : (i', j') = (i, j)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hp'
  · exfalso
    have hdisj : Disjoint (gratingOpenCell k i' j') (gratingOpenCell k i j) :=
      pairwise_disjoint_gratingOpenCell k heq
    have hmem_cl : p ∈ closure (gratingOpenCell k i j) := interior_subset hp
    have hne := (mem_closure_iff.1 hmem_cl) (gratingOpenCell k i' j')
      (isOpen_gratingOpenCell k i' j') hp'
    obtain ⟨q, hq1, hq2⟩ := hne
    exact Set.disjoint_left.1 hdisj hq1 hq2

/-- The `(k + 1)²` closed grid cells cover the entire intersection `gratingInter k`. -/
theorem gratingInter_eq_iUnion_closedCell (k : ℕ) :
    gratingInter k = ⋃ u : Fin (k + 1) × Fin (k + 1), gratingClosedCell k u.1 u.2 := by
  apply subset_antisymm
  · intro p hp
    classical
    -- Choose slab indices i, j such that p 0 ∈ closure I(k, i) and p 1 ∈ closure I(k, j).
    have hchoose : ∀ x : ℝ, ∃ i : Fin (k + 1),
        (∀ r : Fin k, r.val < i.val → 2 * (r.val : ℝ) ≤ x) ∧
        (∀ r : Fin k, i.val ≤ r.val → x ≤ 2 * (r.val : ℝ)) := by
      intro x
      let S : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ 2 * (r.val : ℝ) < x
      have hcard : S.card < k + 1 :=
        lt_of_le_of_lt (S.card_le_univ.trans (by simp)) (Nat.lt_succ_self k)
      refine ⟨⟨S.card, hcard⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_contra hlt; push Not at hlt
        have hsub : S ⊆ Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val := by
          intro r' hr'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          have : (r'.val : ℝ) < (r.val : ℝ) := by linarith
          exact_mod_cast this
        have hle_card : S.card ≤ r.val := by
          calc S.card ≤ (Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val).card :=
                Finset.card_le_card hsub
            _ = r.val := by
                have hbi : (Finset.univ.filter fun r' : Fin k ↦ r'.val < r.val).card =
                    (Finset.range r.val).card := by
                  refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
                  · intro r' hr'; simp_all
                  · intro a _ b _ h; exact Fin.ext h
                  · intro n hn
                    simp only [Finset.mem_range] at hn
                    exact ⟨⟨n, lt_trans hn r.isLt⟩,
                      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn, rfl⟩
                rw [hbi, Finset.card_range]
        dsimp only at hr
        omega
      · by_contra hgt; push Not at hgt
        have hsub : (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val) ⊆ S := by
          intro r' hr'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          have : (r'.val : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr'
          linarith
        have hge_card : r.val + 1 ≤ S.card := by
          have hbi : (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val).card =
              (Finset.range (r.val + 1)).card := by
            refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
            · intro r' hr'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr' ⊢
              omega
            · intro a _ b _ h; exact Fin.ext h
            · intro n hn
              simp only [Finset.mem_range] at hn
              exact ⟨⟨n, by omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
          calc r.val + 1 = (Finset.range (r.val + 1)).card := (Finset.card_range _).symm
            _ = (Finset.univ.filter fun r' : Fin k ↦ r'.val ≤ r.val).card := hbi.symm
            _ ≤ S.card := Finset.card_le_card hsub
        dsimp only at hr
        omega
    obtain ⟨i, hi1, hi2⟩ := hchoose (p 0)
    obtain ⟨j, hj1, hj2⟩ := hchoose (p 1)
    rw [Set.mem_iUnion]
    refine ⟨(i, j), ?_⟩
    rw [gratingClosedCell, Metric.mem_closure_iff]
    intro ε hε
    let q : Pt := mkPt (gratingRepCoord i.val) (gratingRepCoord j.val)
    have hq_mem : q ∈ gratingOpenCell k i j := gratingRep_mem_openCell k i j
    let D : ℝ := dist p q + 1
    have hD : 0 < D := by positivity
    let t : ℝ := min (1 / 2) (ε / (2 * D))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : Pt := (1 - t) • p + t • q
    refine ⟨z, ?_, ?_⟩
    · have hp_ineq := (mem_gratingInter_iff k p).1 hp
      have hq_ineq := (mem_interior_gratingInter_iff k q).1 hq_mem.1
      have hq_x := hq_mem.2.1; have hq_y := hq_mem.2.2
      have hzx : z 0 = (1 - t) * p 0 + t * q 0 := by simp [z]
      have hzy : z 1 = (1 - t) * p 1 + t * q 1 := by simp [z]
      have h1t : 0 < 1 - t := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_interior_gratingInter_iff, hzx, hzy]
        have hm := gratingSlope_pos k
        refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
        · have htri : |(1 - t) * p 1 + t * q 1| ≤ (1 - t) * |p 1| + t * |q 1| := by
            calc |(1 - t) * p 1 + t * q 1| ≤ |(1 - t) * p 1| + |t * q 1| := abs_add_le _ _
              _ = (1 - t) * |p 1| + t * |q 1| := by
                  rw [abs_mul, abs_mul, abs_of_pos h1t, abs_of_pos ht0]
          have hpr := hp_ineq.1 r; have hqr := hq_ineq.1 r
          by_cases hr : r.val < i.val
          · have h1 := hi1 r hr; have h2 := hq_x.1 r hr
            rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hpr
            rw [abs_of_pos (sub_pos.mpr h2)] at hqr
            rw [abs_of_pos (by nlinarith : 0 < (1 - t) * p 0 + t * q 0 - 2 * (r.val : ℝ))]
            nlinarith
          · have hr' : i.val ≤ r.val := Nat.le_of_not_lt hr
            have h1 := hi2 r hr'; have h2 := hq_x.2 r hr'
            rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hpr
            rw [abs_of_neg (sub_neg.mpr h2)] at hqr
            rw [abs_of_neg (by nlinarith : (1 - t) * p 0 + t * q 0 - 2 * (r.val : ℝ) < 0)]
            nlinarith
        · have htri : |(1 - t) * p 0 + t * q 0| ≤ (1 - t) * |p 0| + t * |q 0| := by
            calc |(1 - t) * p 0 + t * q 0| ≤ |(1 - t) * p 0| + |t * q 0| := abs_add_le _ _
              _ = (1 - t) * |p 0| + t * |q 0| := by
                  rw [abs_mul, abs_mul, abs_of_pos h1t, abs_of_pos ht0]
          have hps := hp_ineq.2 s; have hqs := hq_ineq.2 s
          by_cases hs : s.val < j.val
          · have h1 := hj1 s hs; have h2 := hq_y.1 s hs
            rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hps
            rw [abs_of_pos (sub_pos.mpr h2)] at hqs
            rw [abs_of_pos (by nlinarith : 0 < (1 - t) * p 1 + t * q 1 - 2 * (s.val : ℝ))]
            nlinarith
          · have hs' : j.val ≤ s.val := Nat.le_of_not_lt hs
            have h1 := hj2 s hs'; have h2 := hq_y.2 s hs'
            rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hps
            rw [abs_of_neg (sub_neg.mpr h2)] at hqs
            rw [abs_of_neg (by nlinarith : (1 - t) * p 1 + t * q 1 - 2 * (s.val : ℝ) < 0)]
            nlinarith
      · rw [hzx]
        refine ⟨fun r hr ↦ by nlinarith [hi1 r hr, hq_x.1 r hr],
                fun r hr ↦ by nlinarith [hi2 r hr, hq_x.2 r hr]⟩
      · rw [hzy]
        refine ⟨fun s hs ↦ by nlinarith [hj1 s hs, hq_y.1 s hs],
                fun s hs ↦ by nlinarith [hj2 s hs, hq_y.2 s hs]⟩
    · have hsub : p - z = t • (p - q) := by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      have htle : t ≤ ε / (2 * D) := min_le_right _ _
      have hmul : t * dist p q ≤ (ε / (2 * D)) * D :=
        mul_le_mul htle (by dsimp [D]; linarith) dist_nonneg (by positivity)
      have hcalc : (ε / (2 * D)) * D = ε / 2 := by field_simp [ne_of_gt hD]
      linarith
  · refine Set.iUnion_subset fun ⟨i, j⟩ ↦ closure_minimal (fun q hq ↦ interior_subset hq.1) ?_
    rw [gratingInter]
    exact isClosed_biInter fun d _ ↦ d.isClosed_toSet

/-- **Theorem 3.1 (`thm:complexityOfIntersection`, `main.tex:223-225`)**:
For every `k : ℕ`, there exists a double-wedge arrangement `D` of `n = 2k` double-wedges (with
neither vertical nor horizontal bounding lines) whose intersection consists of `(k + 1)²`
interior-disjoint closed convex regions with nonempty interiors, and whose interior has exactly
`(k + 1)²` connected components. -/
theorem thm_complexityOfIntersection (k : ℕ) :
    ∃ (D : Finset DoubleWedge) (R : Fin (k + 1) × Fin (k + 1) → Set Pt),
      D.card = 2 * k ∧
      (∀ d ∈ D, d.line₁.slope ≠ 0 ∧ d.line₂.slope ≠ 0) ∧
      Nat.card (ConnectedComponents (interior (⋂ d ∈ D, d.toSet))) = (k + 1) ^ 2 ∧
      (∀ u, IsClosed (R u) ∧ Convex ℝ (R u) ∧ (interior (R u)).Nonempty) ∧
      Pairwise (fun u v ↦ Disjoint (interior (R u)) (interior (R v))) ∧
      (⋂ d ∈ D, d.toSet) = ⋃ u, R u := by
  refine ⟨gratingArrangement k, fun u ↦ gratingClosedCell k u.1 u.2,
    card_gratingArrangement k, fun d hd ↦ gratingArrangement_nonhorizontal k hd,
    card_connectedComponent_interior_gratingInter k, fun ⟨i, j⟩ ↦ ?_, ?_,
    gratingInter_eq_iUnion_closedCell k⟩
  · refine ⟨isClosed_closure, (convex_gratingOpenCell k i j).closure, ?_⟩
    rw [interior_gratingClosedCell]
    exact ⟨_, gratingRep_mem_openCell k i j⟩
  · intro u v huv
    rw [interior_gratingClosedCell, interior_gratingClosedCell]
    exact pairwise_disjoint_gratingOpenCell k huv

/-! ### Pure-hourglass `π/4`-rotation remark (`main.tex:258`) -/

/-- The `π/4`-rotation (scaled by `√2`) `T(x, y) = (x - y, x + y)` as an invertible continuous
linear equivalence of `ℝ²`. -/
def rot45Equiv : Pt ≃L[ℝ] Pt :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ mkPt (p 0 - p 1) (p 0 + p 1)
      invFun := fun q ↦ mkPt ((q 0 + q 1) / 2) ((q 1 - q 0) / 2)
      map_add' := fun p q ↦ pt_ext
        (by simp only [mkPt_zero, PiLp.add_apply]; ring)
        (by simp only [mkPt_one, PiLp.add_apply]; ring)
      map_smul' := fun c p ↦ pt_ext
        (by simp only [mkPt_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [mkPt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
      left_inv := fun p ↦ pt_ext
        (by simp only [mkPt_zero, mkPt_one]; ring)
        (by simp only [mkPt_zero, mkPt_one]; ring)
      right_inv := fun q ↦ pt_ext
        (by simp only [mkPt_zero, mkPt_one]; ring)
        (by simp only [mkPt_zero, mkPt_one]; ring) }

theorem rot45Equiv_symm_apply (q : Pt) :
    rot45Equiv.symm q = mkPt ((q 0 + q 1) / 2) ((q 1 - q 0) / 2) := by
  apply rot45Equiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply pt_ext <;> simp only [rot45Equiv, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one] <;> ring

/-- Image of `gratingBowtie k r` under `rot45Equiv` (for `k ≥ 1`, where `m = 2k + 1 > 1`):
an hourglass with negative slopes `-(m + 1)/(m - 1)` and `-(m - 1)/(m + 1)`. -/
def rotBowtieHourglass (k : ℕ) (hk : 1 ≤ k) (r : Fin k) : DoubleWedge where
  line₁ :=
    ⟨-(gratingSlope k + 1) / (gratingSlope k - 1),
      4 * gratingSlope k * (r.val : ℝ) / (gratingSlope k - 1)⟩
  line₂ :=
    ⟨-(gratingSlope k - 1) / (gratingSlope k + 1),
      4 * gratingSlope k * (r.val : ℝ) / (gratingSlope k + 1)⟩
  hslope := by
    have hm : 3 ≤ gratingSlope k := by
      dsimp [gratingSlope]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    intro h
    have h1 : gratingSlope k - 1 ≠ 0 := by linarith
    have h2 : gratingSlope k + 1 ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2] at h
    nlinarith
  kind := .hourglass

/-- Image of `gratingHourglass k s` under `rot45Equiv` (for `k ≥ 1`): an hourglass with positive
slopes `(m + 1)/(m - 1)` and `(m - 1)/(m + 1)`. -/
def rotHourglassHourglass (k : ℕ) (hk : 1 ≤ k) (s : Fin k) : DoubleWedge where
  line₁ :=
    ⟨(gratingSlope k + 1) / (gratingSlope k - 1),
      4 * gratingSlope k * (s.val : ℝ) / (gratingSlope k - 1)⟩
  line₂ :=
    ⟨(gratingSlope k - 1) / (gratingSlope k + 1),
      4 * gratingSlope k * (s.val : ℝ) / (gratingSlope k + 1)⟩
  hslope := by
    have hm : 3 ≤ gratingSlope k := by
      dsimp [gratingSlope]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    intro h
    have h1 : gratingSlope k - 1 ≠ 0 := by linarith
    have h2 : gratingSlope k + 1 ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2] at h
    nlinarith
  kind := .hourglass

theorem mem_rotBowtieHourglass_iff (k : ℕ) (hk : 1 ≤ k) (r : Fin k) (q : Pt) :
    q ∈ (rotBowtieHourglass k hk r).toSet ↔ rot45Equiv.symm q ∈ (gratingBowtie k r).toSet := by
  have hm : 3 ≤ gratingSlope k := by
    dsimp [gratingSlope]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm1 : 0 < gratingSlope k - 1 := by linarith
  have hm2 : 0 < gratingSlope k + 1 := by linarith
  rw [DoubleWedge.mem_toSet_hourglass_iff _ rfl, mem_gratingBowtie_iff, rot45Equiv_symm_apply]
  simp only [rotBowtieHourglass, DoubleWedge.upperVal_eq_max, DoubleWedge.lowerVal_eq_min,
    NonVerticalLine.eval_coords, mkPt_zero, mkPt_one]
  set m := gratingSlope k
  set u := q 0; set v := q 1; set c := (r.val : ℝ)
  have hiff_rhs : |(v - u) / 2| ≤ m * |(u + v) / 2 - 2 * c| ↔ |v - u| ≤ m * |u + v - 4 * c| := by
    have h1 : (v - u) / 2 = (1 / 2 : ℝ) * (v - u) := by ring
    have h2 : (u + v) / 2 - 2 * c = (1 / 2 : ℝ) * (u + v - 4 * c) := by ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> intro h <;> linarith
  rw [hiff_rhs]
  have he1 : -(m + 1) / (m - 1) * u + 4 * m * c / (m - 1) ≤ v ↔
      -(m + 1) * u + 4 * m * c ≤ (m - 1) * v := by
    have : -(m + 1) / (m - 1) * u + 4 * m * c / (m - 1) = (-(m + 1) * u + 4 * m * c) / (m - 1) := by
      ring
    rw [this, div_le_iff₀ hm1]; constructor <;> intro h <;> linarith
  have he2 : -(m - 1) / (m + 1) * u + 4 * m * c / (m + 1) ≤ v ↔
      -(m - 1) * u + 4 * m * c ≤ (m + 1) * v := by
    have : -(m - 1) / (m + 1) * u + 4 * m * c / (m + 1) = (-(m - 1) * u + 4 * m * c) / (m + 1) := by
      ring
    rw [this, div_le_iff₀ hm2]; constructor <;> intro h <;> linarith
  have hl1 : v ≤ -(m + 1) / (m - 1) * u + 4 * m * c / (m - 1) ↔
      (m - 1) * v ≤ -(m + 1) * u + 4 * m * c := by
    have : -(m + 1) / (m - 1) * u + 4 * m * c / (m - 1) = (-(m + 1) * u + 4 * m * c) / (m - 1) := by
      ring
    rw [this, le_div_iff₀ hm1]; constructor <;> intro h <;> linarith
  have hl2 : v ≤ -(m - 1) / (m + 1) * u + 4 * m * c / (m + 1) ↔
      (m + 1) * v ≤ -(m - 1) * u + 4 * m * c := by
    have : -(m - 1) / (m + 1) * u + 4 * m * c / (m + 1) = (-(m - 1) * u + 4 * m * c) / (m + 1) := by
      ring
    rw [this, le_div_iff₀ hm2]; constructor <;> intro h <;> linarith
  rw [max_le_iff, le_min_iff, he1, he2, hl1, hl2]
  rcases le_total (u + v - 4 * c) 0 with h | h
  · rw [abs_of_nonpos h, abs_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonneg h, abs_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨by nlinarith, by nlinarith⟩

theorem mem_rotHourglassHourglass_iff (k : ℕ) (hk : 1 ≤ k) (s : Fin k) (q : Pt) :
    q ∈ (rotHourglassHourglass k hk s).toSet ↔
      rot45Equiv.symm q ∈ (gratingHourglass k s).toSet := by
  have hm : 3 ≤ gratingSlope k := by
    dsimp [gratingSlope]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm1 : 0 < gratingSlope k - 1 := by linarith
  have hm2 : 0 < gratingSlope k + 1 := by linarith
  rw [DoubleWedge.mem_toSet_hourglass_iff _ rfl, mem_gratingHourglass_iff, rot45Equiv_symm_apply]
  simp only [rotHourglassHourglass, DoubleWedge.upperVal_eq_max, DoubleWedge.lowerVal_eq_min,
    NonVerticalLine.eval_coords, mkPt_zero, mkPt_one]
  set m := gratingSlope k
  set u := q 0; set v := q 1; set c := (s.val : ℝ)
  have hiff_rhs : |(u + v) / 2| ≤ m * |(v - u) / 2 - 2 * c| ↔
      |u + v| ≤ m * |v - u - 4 * c| := by
    have h1 : (u + v) / 2 = (1 / 2 : ℝ) * (u + v) := by ring
    have h2 : (v - u) / 2 - 2 * c = (1 / 2 : ℝ) * (v - u - 4 * c) := by ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> intro h <;> linarith
  rw [hiff_rhs]
  have he1 : (m + 1) / (m - 1) * u + 4 * m * c / (m - 1) ≤ v ↔
      (m + 1) * u + 4 * m * c ≤ (m - 1) * v := by
    have : (m + 1) / (m - 1) * u + 4 * m * c / (m - 1) = ((m + 1) * u + 4 * m * c) / (m - 1) := by
      ring
    rw [this, div_le_iff₀ hm1]; constructor <;> intro h <;> linarith
  have he2 : (m - 1) / (m + 1) * u + 4 * m * c / (m + 1) ≤ v ↔
      (m - 1) * u + 4 * m * c ≤ (m + 1) * v := by
    have : (m - 1) / (m + 1) * u + 4 * m * c / (m + 1) = ((m - 1) * u + 4 * m * c) / (m + 1) := by
      ring
    rw [this, div_le_iff₀ hm2]; constructor <;> intro h <;> linarith
  have hl1 : v ≤ (m + 1) / (m - 1) * u + 4 * m * c / (m - 1) ↔
      (m - 1) * v ≤ (m + 1) * u + 4 * m * c := by
    have : (m + 1) / (m - 1) * u + 4 * m * c / (m - 1) = ((m + 1) * u + 4 * m * c) / (m - 1) := by
      ring
    rw [this, le_div_iff₀ hm1]; constructor <;> intro h <;> linarith
  have hl2 : v ≤ (m - 1) / (m + 1) * u + 4 * m * c / (m + 1) ↔
      (m + 1) * v ≤ (m - 1) * u + 4 * m * c := by
    have : (m - 1) / (m + 1) * u + 4 * m * c / (m + 1) = ((m - 1) * u + 4 * m * c) / (m + 1) := by
      ring
    rw [this, le_div_iff₀ hm2]; constructor <;> intro h <;> linarith
  rw [max_le_iff, le_min_iff, he1, he2, hl1, hl2]
  rcases le_total (v - u - 4 * c) 0 with h | h
  · rw [abs_of_nonpos h, abs_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonneg h, abs_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨by nlinarith, by nlinarith⟩

private theorem pureHourglassElem_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective
      (Sum.elim (rotBowtieHourglass k hk) (rotHourglassHourglass k hk) :
        Fin k ⊕ Fin k → DoubleWedge) := by
  have hm : 3 ≤ gratingSlope k := by
    dsimp [gratingSlope]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  intro a b hab
  have h1 : gratingSlope k - 1 ≠ 0 := by linarith
  have hm0 : gratingSlope k ≠ 0 := by linarith
  cases a with
  | inl r₁ =>
    cases b with
    | inl r₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.intercept) hab
      simp only [Sum.elim_inl, rotBowtieHourglass] at h
      have heq : 4 * gratingSlope k * (r₁.val : ℝ) = 4 * gratingSlope k * (r₂.val : ℝ) :=
        (div_left_inj₀ h1).mp h
      have hr : (r₁.val : ℝ) = (r₂.val : ℝ) := by
        have : (4 * gratingSlope k) * ((r₁.val : ℝ) - (r₂.val : ℝ)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
      exact congrArg Sum.inl (Fin.ext (Nat.cast_injective hr))
    | inr s₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.slope) hab
      simp only [Sum.elim_inl, Sum.elim_inr, rotBowtieHourglass, rotHourglassHourglass] at h
      have hpos : 0 < (gratingSlope k + 1) / (gratingSlope k - 1) :=
        div_pos (by linarith) (by linarith)
      have hneg : -(gratingSlope k + 1) / (gratingSlope k - 1) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr hpos
      linarith
  | inr s₁ =>
    cases b with
    | inl r₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.slope) hab
      simp only [Sum.elim_inl, Sum.elim_inr, rotBowtieHourglass, rotHourglassHourglass] at h
      have hpos : 0 < (gratingSlope k + 1) / (gratingSlope k - 1) :=
        div_pos (by linarith) (by linarith)
      have hneg : -(gratingSlope k + 1) / (gratingSlope k - 1) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr hpos
      linarith
    | inr s₂ =>
      have h := congrArg (fun d : DoubleWedge ↦ d.line₁.intercept) hab
      simp only [Sum.elim_inr, rotHourglassHourglass] at h
      have heq : 4 * gratingSlope k * (s₁.val : ℝ) = 4 * gratingSlope k * (s₂.val : ℝ) :=
        (div_left_inj₀ h1).mp h
      have hs : (s₁.val : ℝ) = (s₂.val : ℝ) := by
        have : (4 * gratingSlope k) * ((s₁.val : ℝ) - (s₂.val : ℝ)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
      exact congrArg Sum.inr (Fin.ext (Nat.cast_injective hs))

/-- Pure-hourglass arrangement of `2k` hourglasses obtained by rotating the grating by `π/4`
(`main.tex:258`). -/
def pureHourglassArrangement (k : ℕ) (hk : 1 ≤ k) : Finset DoubleWedge :=
  Finset.univ.map
    ⟨Sum.elim (rotBowtieHourglass k hk) (rotHourglassHourglass k hk),
      pureHourglassElem_injective k hk⟩

/-- Pure-hourglass remark (`main.tex:258`): for every `k ≥ 1`, there exists an arrangement of
`2k` hourglasses (zero bowties) whose intersection still has `(k + 1)²` connected interior
components. -/
theorem pureHourglass_complexity (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : Finset DoubleWedge,
      D.card = 2 * k ∧
      (∀ d ∈ D, d.kind = .hourglass) ∧
      Nat.card (ConnectedComponents (interior (⋂ d ∈ D, d.toSet))) = (k + 1) ^ 2 := by
  have hcard : (pureHourglassArrangement k hk).card = 2 * k := by
    rw [pureHourglassArrangement, Finset.card_map, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega
  have hall : ∀ d ∈ pureHourglassArrangement k hk, d.kind = .hourglass := by
    intro d hd
    rw [pureHourglassArrangement, Finset.mem_map] at hd
    obtain ⟨x, -, rfl⟩ := hd
    cases x <;> rfl
  have hinter : (⋂ d ∈ pureHourglassArrangement k hk, d.toSet) =
      rot45Equiv.symm ⁻¹' gratingInter k := by
    ext q
    simp only [Set.mem_iInter, pureHourglassArrangement, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, Set.mem_preimage, mem_gratingInter_iff]
    constructor
    · intro h
      refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
      · exact (mem_gratingBowtie_iff k r _).1 ((mem_rotBowtieHourglass_iff k hk r q).1
          (h _ ⟨Sum.inl r, rfl⟩))
      · exact (mem_gratingHourglass_iff k s _).1 ((mem_rotHourglassHourglass_iff k hk s q).1
          (h _ ⟨Sum.inr s, rfl⟩))
    · rintro ⟨hb, hh⟩ d ⟨x, rfl⟩
      cases x with
      | inl r =>
        exact (mem_rotBowtieHourglass_iff k hk r q).2 ((mem_gratingBowtie_iff k r _).2 (hb r))
      | inr s =>
        exact (mem_rotHourglassHourglass_iff k hk s q).2 ((mem_gratingHourglass_iff k s _).2 (hh s))
  refine ⟨pureHourglassArrangement k hk, hcard, hall, ?_⟩
  rw [hinter]
  have hpre : interior (rot45Equiv.symm ⁻¹' gratingInter k) =
      rot45Equiv.symm ⁻¹' interior (gratingInter k) :=
    (rot45Equiv.toHomeomorph.symm.preimage_interior (gratingInter k)).symm
  rw [hpre]
  let e : (rot45Equiv.symm ⁻¹' interior (gratingInter k) : Set Pt) ≃ₜ
      (interior (gratingInter k) : Set Pt) :=
    { toFun := fun x ↦ ⟨rot45Equiv.symm x.1, x.2⟩
      invFun := fun y ↦ ⟨rot45Equiv y.1, by simp [y.2]⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      continuous_toFun :=
        (rot45Equiv.symm.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ x.2
      continuous_invFun :=
        (rot45Equiv.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by simp [y.2] }
  let ec : ConnectedComponents (rot45Equiv.symm ⁻¹' interior (gratingInter k) : Set Pt) ≃
      ConnectedComponents (interior (gratingInter k) : Set Pt) :=
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
        rw [e.symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (e (e.symm x)) = ConnectedComponents.mk x
        rw [e.apply_symm_apply] }
  rw [Nat.card_congr ec]
  exact card_connectedComponent_interior_gratingInter k

end Papers.arxiv_2604_23330
