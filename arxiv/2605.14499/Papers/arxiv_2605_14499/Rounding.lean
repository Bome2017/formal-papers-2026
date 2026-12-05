module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.StochasticDom

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Phase LP-Rounding Algorithm and Weighted Approximation Bounds (Section 2)

Formalizes Phase I systematic horizontal rounding, Phase II exact vertical block repair, and
the weighted approximation theorems from Section 2 of Rajiv Raman, Siddhartha Sarkar, and Jatin
Yadav, "Hitting Axis-Parallel Segments with Weighted Points" (`arXiv:2605.14499`).

## Main definitions

- `horY`, `vertX`, `horLinePts`, `vertLinePts`: line-indexed point orderings.
- `phase1Select`, `phase2Select`, `twoPhaseSelect`: the two-phase LP-rounding algorithm for
  axis-parallel segments.
- `horSegVertLineSelect`: the two-phase LP-rounding algorithm for horizontal segments and
  vertical lines.

## Main results

- `phase1_prob_selected`: Lemma `lem:unif` (`ℙ[p ∈ Phase I] = x_p`).
- `phase1_hits_all_horizontal`, `phase1_prob_hits_horizontal`: Lemma `lem:hor`.
- `phase1_expected_cost_eq_lp`: Lemma `lem:ph1` (`𝔼[cost(Phase I)] = LP`).
- `vertLine_phase1_indep`: mutual independence and survival probabilities on each vertical line.
- `weighted_axis_parallel_approx`: Theorem `thm:wt` (`(1 + 2 / e)`-approximation).
- `horSeg_vertLine_weighted_approx`: Theorem `thm:line` (`(1 + 1 / e)`-approximation).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Horizontal and Vertical Line Orderings & Phase I Rounding -/

/-- Distinct `y`-coordinates of horizontal lines containing at least one point of `P`. -/
noncomputable def horY (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact P.image Prod.snd

/-- Distinct `x`-coordinates of vertical lines containing at least one point of `P`. -/
noncomputable def vertX (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact P.image Prod.fst

/-- Membership characterization for `horY`. -/
theorem mem_horY {P : Finset (ℝ × ℝ)} {y : ℝ} :
    y ∈ horY P ↔ ∃ p ∈ P, p.2 = y := by
  classical
  unfold horY
  simp

/-- Membership characterization for `vertX`. -/
theorem mem_vertX {P : Finset (ℝ × ℝ)} {x₀ : ℝ} :
    x₀ ∈ vertX P ↔ ∃ p ∈ P, p.1 = x₀ := by
  classical
  unfold vertX
  simp

/-- If `p ∈ P`, then `p.2 ∈ horY P`. -/
theorem mem_horY_of_mem {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P) : p.2 ∈ horY P :=
  mem_horY.mpr ⟨p, hp, rfl⟩

/-- If `p ∈ P`, then `p.1 ∈ vertX P`. -/
theorem mem_vertX_of_mem {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P) : p.1 ∈ vertX P :=
  mem_vertX.mpr ⟨p, hp, rfl⟩

/-- Fiberwise summation over vertical lines `vertX P`. -/
theorem sum_vertX_fiberwise (P : Finset (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) :
    ∑ xv ∈ vertX P, ∑ p ∈ P with p.1 = xv, f p = ∑ p ∈ P, f p := by
  classical
  unfold vertX
  exact Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) _

/-- Points of `P` lying on horizontal line `y`, sorted in strictly increasing `x`-order. -/
noncomputable def horLinePts (P : Finset (ℝ × ℝ)) (y : ℝ) : List (ℝ × ℝ) := by
  classical
  exact (((P.filter fun p => p.2 = y).image Prod.fst).sort (· ≤ ·)).map fun x => (x, y)

/-- Points of `P` lying on vertical line `x₀`, sorted in strictly increasing `y`-order. -/
noncomputable def vertLinePts (P : Finset (ℝ × ℝ)) (x₀ : ℝ) : List (ℝ × ℝ) := by
  classical
  exact (((P.filter fun p => p.1 = x₀).image Prod.snd).sort (· ≤ ·)).map fun y => (x₀, y)

/-- Explicit formula for `horLinePts`. -/
theorem horLinePts_eq (P : Finset (ℝ × ℝ)) (y : ℝ) :
    horLinePts P y =
      List.map (fun x => (x, y))
        (by classical exact
          ((P.filter fun p => p.2 = y).image Prod.fst).sort (· ≤ ·) : List ℝ) := by
  classical
  rfl

/-- Explicit formula for `vertLinePts`. -/
theorem vertLinePts_eq (P : Finset (ℝ × ℝ)) (x₀ : ℝ) :
    vertLinePts P x₀ =
      List.map (fun y => (x₀, y))
        (by classical exact
          ((P.filter fun p => p.1 = x₀).image Prod.snd).sort (· ≤ ·) : List ℝ) := by
  classical
  rfl

theorem mem_horLinePts {P : Finset (ℝ × ℝ)} {y : ℝ} {p : ℝ × ℝ} :
    p ∈ horLinePts P y ↔ p ∈ P ∧ p.2 = y := by
  classical
  unfold horLinePts
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨q, ⟨hqP, hqy⟩, rfl⟩, rfl⟩
    exact ⟨by rwa [← hqy], rfl⟩
  · rintro ⟨hpP, hpy⟩
    exact ⟨p.1, ⟨p, ⟨hpP, hpy⟩, rfl⟩, Prod.ext rfl hpy.symm⟩

theorem mem_vertLinePts {P : Finset (ℝ × ℝ)} {x₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ vertLinePts P x₀ ↔ p ∈ P ∧ p.1 = x₀ := by
  classical
  unfold vertLinePts
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨q, ⟨hqP, hqx⟩, rfl⟩, rfl⟩
    exact ⟨by rwa [← hqx], rfl⟩
  · rintro ⟨hpP, hpx⟩
    exact ⟨p.2, ⟨p, ⟨hpP, hpx⟩, rfl⟩, Prod.ext hpx.symm rfl⟩

theorem nodup_horLinePts (P : Finset (ℝ × ℝ)) (y : ℝ) : (horLinePts P y).Nodup := by
  classical
  unfold horLinePts
  exact (Finset.sort_nodup _ _).map fun _ _ h => (Prod.mk.inj h).1

theorem nodup_vertLinePts (P : Finset (ℝ × ℝ)) (x₀ : ℝ) : (vertLinePts P x₀).Nodup := by
  classical
  unfold vertLinePts
  exact (Finset.sort_nodup _ _).map fun _ _ h => (Prod.mk.inj h).2

theorem horLinePts_sorted (P : Finset (ℝ × ℝ)) (y : ℝ) :
    (horLinePts P y).Pairwise (fun p q => p.1 ≤ q.1) := by
  classical
  unfold horLinePts
  exact List.pairwise_map.mpr (Finset.pairwise_sort _ (· ≤ ·))

theorem vertLinePts_sorted (P : Finset (ℝ × ℝ)) (x₀ : ℝ) :
    (vertLinePts P x₀).Pairwise (fun p q => p.2 ≤ q.2) := by
  classical
  unfold vertLinePts
  exact List.pairwise_map.mpr (Finset.pairwise_sort _ (· ≤ ·))

theorem horLinePts_fst_mono {P : Finset (ℝ × ℝ)} {y : ℝ}
    {i j : Fin (horLinePts P y).length} (hij : i ≤ j) :
    ((horLinePts P y)[i]).1 ≤ ((horLinePts P y)[j]).1 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (horLinePts_sorted P y) i.val j.val i.isLt j.isLt hlt

theorem vertLinePts_snd_mono {P : Finset (ℝ × ℝ)} {x₀ : ℝ}
    {i j : Fin (vertLinePts P x₀).length} (hij : i ≤ j) :
    ((vertLinePts P x₀)[i]).2 ≤ ((vertLinePts P x₀)[j]).2 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (vertLinePts_sorted P x₀) i.val j.val i.isLt j.isLt hlt

theorem vertLinePts_snd_injective (P : Finset (ℝ × ℝ)) (x₀ : ℝ) :
    Function.Injective (fun i : Fin (vertLinePts P x₀).length => ((vertLinePts P x₀)[i]).2) := by
  intro i j hij
  have h1 : ((vertLinePts P x₀)[i]).1 = x₀ := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).2
  have h2 : ((vertLinePts P x₀)[j]).1 = x₀ := (mem_vertLinePts.mp (List.getElem_mem j.isLt)).2
  have hp : (vertLinePts P x₀)[i] = (vertLinePts P x₀)[j] := Prod.ext (h1.trans h2.symm) hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts P x₀)).mp hp)

/-- LP values restricted to the sorted points on horizontal line `y`. -/
noncomputable def horLineX (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (y : ℝ) :
    Fin (horLinePts P y).length → ℝ :=
  fun i => x ((horLinePts P y)[i])

/-- Evaluation of `horLineX`. -/
theorem horLineX_apply (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (y : ℝ)
    (i : Fin (horLinePts P y).length) : horLineX P x y i = x ((horLinePts P y)[i]) := by
  rfl

/-- Points selected on horizontal line `y` given shift `u ∈ ℝ`. -/
noncomputable def horLineSelected (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (y : ℝ) (u : ℝ) :
    Finset (ℝ × ℝ) :=
  by classical
     exact (lineSelect (horLineX P x y) u).image (fun i => (horLinePts P y)[i])

/-- Membership characterization of `horLineSelected`. -/
theorem mem_horLineSelected {P : Finset (ℝ × ℝ)} {x : (ℝ × ℝ) → ℝ} {y u : ℝ} {p : ℝ × ℝ} :
    p ∈ horLineSelected P x y u ↔
      ∃ i ∈ lineSelect (horLineX P x y) u, (horLinePts P y)[i] = p := by
  classical
  unfold horLineSelected; simp

/-- Cardinality of `horLineSelected` equals the cardinality of `lineSelect`. -/
theorem card_horLineSelected (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (y u : ℝ) :
    (horLineSelected P x y u).card = (lineSelect (horLineX P x y) u).card := by
  classical
  unfold horLineSelected
  exact Finset.card_image_of_injective _ fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff (nodup_horLinePts P y)).mp hij)

/-- Phase I selection across all horizontal lines, given shift vector `ω : horY P → ℝ`. -/
noncomputable def phase1Select (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (ω : horY P → ℝ) : Finset (ℝ × ℝ) :=
  by classical
     exact Finset.univ.biUnion fun y : horY P => horLineSelected P x y.1 (ω y)

/-- Decomposition of `phase1Select` cardinality as the sum over horizontal lines. -/
theorem card_phase1Select (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (ω : horY P → ℝ) :
    (phase1Select P x ω).card = ∑ y : horY P, (horLineSelected P x y.1 (ω y)).card := by
  classical
  unfold phase1Select
  refine Finset.card_biUnion fun y₁ _ y₂ _ hne => ?_
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨i₁, -, rfl⟩ := mem_horLineSelected.mp hp1
  obtain ⟨i₂, -, hEq⟩ := mem_horLineSelected.mp hp2
  have h1 := (mem_horLinePts.mp (List.getElem_mem i₁.isLt)).2
  have h2 := (mem_horLinePts.mp (List.getElem_mem i₂.isLt)).2
  have hEq2 : (horLinePts P y₂.1)[i₂.val].2 = (horLinePts P y₁.1)[i₁.val].2 := congrArg Prod.snd hEq
  exact hne (Subtype.ext (h1.symm.trans (hEq2.symm.trans h2)))

/-- `phase1Select` is always a subset of `P`. -/
theorem phase1Select_subset (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (ω : horY P → ℝ) :
    phase1Select P x ω ⊆ P := by
  classical
  intro p hp
  simp only [phase1Select, Finset.mem_biUnion, Finset.mem_univ, true_and,
    horLineSelected, Finset.mem_image] at hp
  obtain ⟨y, i, _, rfl⟩ := hp
  exact (mem_horLinePts.mp (List.getElem_mem i.isLt)).1

/-- Membership in `phase1Select` depends solely on the shift at line `p.2`. -/
theorem mem_phase1Select_iff (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (ω : horY P → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    p ∈ phase1Select P x ω ↔
      ∃ i : Fin (horLinePts P p.2).length,
        (horLinePts P p.2)[i] = p ∧
        i ∈ lineSelect (horLineX P x p.2) (ω ⟨p.2, mem_horY_of_mem hp⟩) := by
  classical
  simp only [phase1Select, Finset.mem_biUnion, Finset.mem_univ, true_and,
    horLineSelected, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy⟩, i, hi, heq⟩
    have hpy : p.2 = y := by
      rw [← heq]
      exact (mem_horLinePts.mp (List.getElem_mem i.isLt)).2
    subst hpy
    exact ⟨i, heq, hi⟩
  · rintro ⟨i, heq, hi⟩
    exact ⟨⟨p.2, mem_horY_of_mem hp⟩, i, hi, heq⟩

/-- **Lemma `lem:unif` (`main.tex:362-372`)**: for every point `p ∈ P`, the probability that `p`
is selected in Phase I is exactly `x p`. -/
theorem phase1_prob_selected (P : Finset (ℝ × ℝ)) {x : (ℝ × ℝ) → ℝ}
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) {p : ℝ × ℝ} (hp : p ∈ P) :
    (piUnitUniform (horY P)).real {ω | p ∈ phase1Select P x ω} = x p := by
  classical
  have hmem_list : p ∈ horLinePts P p.2 := mem_horLinePts.mpr ⟨hp, rfl⟩
  obtain ⟨i, hi_eq⟩ := List.mem_iff_getElem.mp hmem_list
  let idx : Fin (horLinePts P p.2).length := ⟨i, hi_eq.1⟩
  have hidx_eq : (horLinePts P p.2)[idx] = p := hi_eq.2
  let y₀ : horY P := ⟨p.2, mem_horY_of_mem hp⟩
  let a := linePrefix (horLineX P x p.2) idx.val
  let b := linePrefix (horLineX P x p.2) (idx.val + 1)
  have hdiff : b - a = x p := by
    simp only [a, b, linePrefix_succ, horLineX, hidx_eq]
    ring
  have hset : {ω : horY P → ℝ | p ∈ phase1Select P x ω} =
      {ω : horY P → ℝ | ω y₀ ∈ {u : ℝ | inShiftedLattice a b u}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_phase1Select_iff P x ω hp]
    constructor
    · rintro ⟨j, hj_eq, hj_sel⟩
      have hjeq : j = idx :=
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_horLinePts P p.2)).mp
          (hj_eq.trans hidx_eq.symm))
      subst hjeq
      exact mem_lineSelect.mp hj_sel
    · intro hlat
      exact ⟨idx, hidx_eq, mem_lineSelect.mpr hlat⟩
  rw [Measure.real, hset, piUnitUniform_single_coord y₀ (measurableSet_inShiftedLattice_all a b),
    unitUniformMeasure_inShiftedLattice (by linarith [(hx p hp).2]),
    hdiff, ENNReal.toReal_ofReal (hx p hp).1]

/-- **Lemma `lem:hor` (`main.tex:374-389`, deterministic form)**: every horizontal segment `s`
with LP mass at least `1` is hit by Phase I for every shift vector `ω`. -/
theorem phase1_hits_all_horizontal (P : Finset (ℝ × ℝ)) {x : (ℝ × ℝ) → ℝ}
    {s : HorSeg} (hs_nonempty : ∃ p ∈ P, s.contains p)
    (hs_lp : 1 ≤ segSum P s.contains x) (ω : horY P → ℝ) :
    ∃ p ∈ phase1Select P x ω, s.contains p := by
  classical
  let L := horLinePts P s.y
  let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
  have hSne : S.Nonempty := by
    obtain ⟨p₀, hp₀P, hp₀s⟩ := hs_nonempty
    have hmem : p₀ ∈ L := mem_horLinePts.mpr ⟨hp₀P, hp₀s.1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀s⟩⟩
  let l := S.min' hSne
  let r := S.max' hSne
  have hlr : l ≤ r := Finset.min'_le S r (Finset.max'_mem S hSne)
  have hIcc : Finset.Icc l r = S := by
    ext i
    simp only [Finset.mem_Icc, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hli, hir⟩
      have hl_s : s.contains L[l] := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hr_s : s.contains L[r] := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hi_y : L[i].2 = s.y := (mem_horLinePts.mp (List.getElem_mem i.isLt)).2
      exact ⟨hi_y, le_trans hl_s.2.1 (horLinePts_fst_mono hli),
        le_trans (horLinePts_fst_mono hir) hr_s.2.2⟩
    · intro his
      exact ⟨Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩),
        Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)⟩
  have hsum_eq : ∑ i ∈ Finset.Icc l r, horLineX P x s.y i = segSum P s.contains x := by
    rw [hIcc, segSum_eq_sum_filter]
    have himg : S.image (fun i : Fin L.length => L[i]) = P.filter (fun p => s.contains p) := by
      ext p
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(mem_horLinePts.mp (List.getElem_mem i.isLt)).1, hi⟩
      · rintro ⟨hpP, hps⟩
        have hmem : p ∈ L := mem_horLinePts.mpr ⟨hpP, hps.1⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi⟩, hps, rfl⟩
    rw [← himg]
    exact (Finset.sum_image (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff (nodup_horLinePts P s.y)).mp hij)).symm
  obtain ⟨p₀, hp₀P, hp₀s⟩ := hs_nonempty
  have hy_mem : s.y ∈ horY P := hp₀s.1 ▸ mem_horY_of_mem hp₀P
  obtain ⟨j, hj_sel, hlj, hjr⟩ :=
    lineSelect_hits_interval hlr (by linarith [hsum_eq]) (ω ⟨s.y, hy_mem⟩)
  have hjS : j ∈ S := hIcc ▸ Finset.mem_Icc.mpr ⟨hlj, hjr⟩
  refine ⟨L[j], ?_, (Finset.mem_filter.mp hjS).2⟩
  simp only [phase1Select, Finset.mem_biUnion, Finset.mem_univ, true_and, horLineSelected,
    Finset.mem_image]
  exact ⟨⟨s.y, hy_mem⟩, j, hj_sel, rfl⟩

/-- **Lemma `lem:hor` (`main.tex:374-377`, probability-1 form)**: every horizontal segment is hit
by Phase I with probability `1`. -/
theorem phase1_prob_hits_horizontal (inst : AxisParallelInstance) {x : (ℝ × ℝ) → ℝ}
    (hx : inst.IsLPFeasible x) {s : HorSeg} (hs : s ∈ inst.horSegs) :
    (piUnitUniform (horY inst.points)).real
      {ω | ∃ p ∈ phase1Select inst.points x ω, s.contains p} = 1 := by
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  have hall : {ω : horY inst.points → ℝ | ∃ p ∈ phase1Select inst.points x ω, s.contains p} =
      Set.univ :=
    Set.eq_univ_of_forall fun ω =>
      phase1_hits_all_horizontal inst.points (inst.hor_nonempty s hs) (hx'.2.1 s hs) ω
  rw [hall, Measure.real, measure_univ, ENNReal.toReal_one]

/-- Measurability of the event `p ∈ phase1Select P x ω`. -/
theorem measurableSet_mem_phase1Select (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    MeasurableSet {ω : horY P → ℝ | p ∈ phase1Select P x ω} := by
  classical
  have hmem_list : p ∈ horLinePts P p.2 := mem_horLinePts.mpr ⟨hp, rfl⟩
  obtain ⟨i, hi_eq⟩ := List.mem_iff_getElem.mp hmem_list
  let idx : Fin (horLinePts P p.2).length := ⟨i, hi_eq.1⟩
  let y₀ : horY P := ⟨p.2, mem_horY_of_mem hp⟩
  have hset : {ω : horY P → ℝ | p ∈ phase1Select P x ω} =
      Function.eval y₀ ⁻¹' {u : ℝ | inShiftedLattice
        (linePrefix (horLineX P x p.2) idx.val)
        (linePrefix (horLineX P x p.2) (idx.val + 1)) u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval,
      mem_phase1Select_iff P x ω hp]
    constructor
    · rintro ⟨j, hj_eq, hj_sel⟩
      have hjeq : j = idx :=
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_horLinePts P p.2)).mp
          (hj_eq.trans hi_eq.2.symm))
      subst hjeq
      exact mem_lineSelect.mp hj_sel
    · intro hlat
      exact ⟨idx, hi_eq.2, mem_lineSelect.mpr hlat⟩
  rw [hset]
  exact measurable_pi_apply y₀ (measurableSet_inShiftedLattice_all _ _)

/-- Any real-valued function of `phase1Select P x ω` is measurable. -/
theorem measurable_comp_phase1Select (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (F : Finset (ℝ × ℝ) → ℝ) :
    Measurable (fun ω : horY P → ℝ => F (phase1Select P x ω)) := by
  classical
  have hpre (Q : Finset (ℝ × ℝ)) :
      MeasurableSet {ω : horY P → ℝ | phase1Select P x ω = Q} := by
    by_cases hQP : Q ⊆ P
    · have heq : {ω : horY P → ℝ | phase1Select P x ω = Q} =
          (⋂ p ∈ Q, {ω | p ∈ phase1Select P x ω}) ∩
          (⋂ p ∈ P \ Q, {ω | p ∈ phase1Select P x ω}ᶜ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_sdiff]
        constructor
        · rintro rfl; exact ⟨fun _ h => h, fun _ ⟨_, h⟩ => h⟩
        · rintro ⟨h1, h2⟩; ext p
          exact ⟨fun hp => by_contra fun hpQ => h2 p ⟨phase1Select_subset P x ω hp, hpQ⟩ hp,
            fun hpQ => h1 p hpQ⟩
      rw [heq]
      exact (MeasurableSet.biInter Q.countable_toSet fun p hp =>
        measurableSet_mem_phase1Select P x (hQP hp)).inter
        (MeasurableSet.biInter (P \ Q).countable_toSet fun p hp =>
          (measurableSet_mem_phase1Select P x (Finset.mem_sdiff.mp hp).1).compl)
    · have hemp : {ω : horY P → ℝ | phase1Select P x ω = Q} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hQP (h ▸ phase1Select_subset P x ω)
      rw [hemp]; exact MeasurableSet.empty
  intro s _
  have hpre_s : (fun ω => F (phase1Select P x ω)) ⁻¹' s =
      ⋃ Q ∈ P.powerset.filter (fun Q => F Q ∈ s), {ω | phase1Select P x ω = Q} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨phase1Select P x ω, ⟨phase1Select_subset P x ω, h⟩, rfl⟩,
      fun ⟨Q, ⟨_, hFQ⟩, heq⟩ => heq.symm ▸ hFQ⟩
  rw [hpre_s]
  exact MeasurableSet.biUnion (P.powerset.filter _).countable_toSet fun Q _ => hpre Q

/-- **Lemma `lem:ph1` (`main.tex:395-402`)**: the expected weight of Phase I equals
`∑ p ∈ P, w p * x p`. -/
theorem phase1_expected_cost_eq_lp (P : Finset (ℝ × ℝ)) (w : (ℝ × ℝ) → ℝ) {x : (ℝ × ℝ) → ℝ}
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) :
    ∫ ω, (∑ p ∈ phase1Select P x ω, w p) ∂(piUnitUniform (horY P)) =
      ∑ p ∈ P, w p * x p := by
  classical
  have hfun : (fun ω : horY P → ℝ => ∑ p ∈ phase1Select P x ω, w p) =
      fun ω => ∑ p ∈ P, if p ∈ phase1Select P x ω then w p else 0 := by
    funext ω
    have hsub := phase1Select_subset P x ω
    have hfilt : phase1Select P x ω = P.filter (fun p => p ∈ phase1Select P x ω) := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter]
  rw [hfun, integral_finsetSum P fun p hp =>
    integrable_ite_const (measurableSet_mem_phase1Select P x hp) (w p)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_ite_const (measurableSet_mem_phase1Select P x hp) (w p),
    phase1_prob_selected P hx hp, mul_comm]

/-! ### 2. Phase II Block Repair & Weighted `(1 + 2/e)`-Approximation (Theorem `thm:wt`) -/

/-- Residual vertical segments on line `xv` not hit by `Q₁`, as index intervals in
`Fin (vertLinePts inst.points xv).length`. -/
noncomputable def residualVertIntervals (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ))
    (xv : ℝ) : Finset (Fin (vertLinePts inst.points xv).length ×
      Fin (vertLinePts inst.points xv).length) := by
  classical
  let L := vertLinePts inst.points xv
  let segs := inst.vertSegs.filter fun s => s.x = xv ∧ ∀ p ∈ Q₁, ¬ s.contains p
  exact segs.biUnion fun s =>
    let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
    if h : S.Nonempty then {(S.min' h, S.max' h)} else ∅

/-- Every residual interval `(l, r)` satisfies `l ≤ r`. -/
theorem residualVertIntervals_valid (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ))
    (xv : ℝ) : ∀ iv ∈ residualVertIntervals inst Q₁ xv, iv.1 ≤ iv.2 := by
  classical
  intro iv hiv
  simp only [residualVertIntervals, Finset.mem_biUnion] at hiv
  obtain ⟨s, -, hsiv⟩ := hiv
  split_ifs at hsiv with hne
  · simp only [Finset.mem_singleton] at hsiv
    subst hsiv
    exact Finset.min'_le _ _ (Finset.max'_mem _ hne)
  · simp at hsiv

/-- Membership characterization of `residualVertIntervals`. -/
theorem mem_residualVertIntervals (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ)) (xv : ℝ)
    (iv : Fin (vertLinePts inst.points xv).length × Fin (vertLinePts inst.points xv).length) :
    iv ∈ residualVertIntervals inst Q₁ xv ↔
      ∃ s ∈ inst.vertSegs, s.x = xv ∧ (∀ p ∈ Q₁, ¬ s.contains p) ∧
        let S : Finset (Fin (vertLinePts inst.points xv).length) := by
          classical
          exact Finset.univ.filter fun i => s.contains (vertLinePts inst.points xv)[i]
        ∃ h : S.Nonempty, iv = (S.min' h, S.max' h) := by
  classical
  unfold residualVertIntervals
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨s, ⟨hsV, hsx, hsun⟩, hsiv⟩
    split_ifs at hsiv with hSne
    · simp only [Finset.mem_singleton] at hsiv
      exact ⟨s, hsV, hsx, hsun, hSne, hsiv⟩
    · simp at hsiv
  · rintro ⟨s, hsV, hsx, hsun, hSne, rfl⟩
    refine ⟨s, ⟨hsV, hsx, hsun⟩, ?_⟩
    rw [dite_eq_left hSne]
    exact Finset.mem_singleton_self _

/-- Exact Phase II optimal hitting-set cost on vertical line `xv` given Phase I selection `Q₁`. -/
noncomputable def vertLinePhase2Cost (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ))
    (xv : ℝ) : ℝ :=
  opt1D (residualVertIntervals inst Q₁ xv)
    (fun i => inst.weight ((vertLinePts inst.points xv)[i]))

/-- Expansion of `vertLinePhase2Cost` via `opt1D`. -/
theorem vertLinePhase2Cost_eq (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ)) (xv : ℝ) :
    vertLinePhase2Cost inst Q₁ xv =
      opt1D (residualVertIntervals inst Q₁ xv)
        (fun i => inst.weight ((vertLinePts inst.points xv)[i])) := by
  rfl

/-- Exact Phase II optimal hitting set on vertical line `xv` given Phase I selection `Q₁`. -/
noncomputable def vertLinePhase2Select (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ))
    (xv : ℝ) : Finset (ℝ × ℝ) := by
  classical
  let L := vertLinePts inst.points xv
  let segs := residualVertIntervals inst Q₁ xv
  let w : Fin L.length → ℝ := fun i => inst.weight L[i]
  have hw : ∀ i, 0 ≤ w i := fun i =>
    inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
  exact (exists_opt1D segs w hw (residualVertIntervals_valid inst Q₁ xv)).choose.image fun i => L[i]

/-- Phase II selection across all vertical lines. -/
noncomputable def phase2Select (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ)) :
    Finset (ℝ × ℝ) := by
  classical
  exact (vertX inst.points).biUnion fun xv => vertLinePhase2Select inst Q₁ xv

/-- Complete two-phase LP-rounding output `phase1Select ∪ phase2Select`. -/
noncomputable def twoPhaseSelect (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ)
    (ω : horY inst.points → ℝ) : Finset (ℝ × ℝ) :=
  phase1Select inst.points x ω ∪ phase2Select inst (phase1Select inst.points x ω)

/-- Expansion of `twoPhaseSelect`. -/
theorem twoPhaseSelect_eq (inst : AxisParallelInstance) (x : (ℝ × ℝ) → ℝ)
    (ω : horY inst.points → ℝ) :
    twoPhaseSelect inst x ω =
      phase1Select inst.points x ω ∪ phase2Select inst (phase1Select inst.points x ω) := by
  rfl

theorem phase2Select_subset (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ)) :
    phase2Select inst Q₁ ⊆ inst.points := by
  classical
  intro p hp
  simp only [phase2Select, Finset.mem_biUnion, vertLinePhase2Select, Finset.mem_image] at hp
  obtain ⟨_, _, i, _, rfl⟩ := hp
  exact (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1

theorem setWeight_vertLinePhase2Select (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ))
    (xv : ℝ) :
    inst.setWeight (vertLinePhase2Select inst Q₁ xv) = vertLinePhase2Cost inst Q₁ xv := by
  classical
  rw [AxisParallelInstance.setWeight_eq]
  unfold vertLinePhase2Select vertLinePhase2Cost
  set L := vertLinePts inst.points xv
  set segs := residualVertIntervals inst Q₁ xv
  set w : Fin L.length → ℝ := fun i => inst.weight L[i]
  have hw : ∀ i, 0 ≤ w i := fun i =>
    inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
  rw [Finset.sum_image]
  · exact (exists_opt1D segs w hw (residualVertIntervals_valid inst Q₁ xv)).choose_spec.2
  · intro i _ j _ hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)

theorem setWeight_phase2Select_le (inst : AxisParallelInstance) (Q₁ : Finset (ℝ × ℝ)) :
    inst.setWeight (phase2Select inst Q₁) ≤
      ∑ xv ∈ vertX inst.points, vertLinePhase2Cost inst Q₁ xv := by
  classical
  rw [AxisParallelInstance.setWeight_eq]
  unfold phase2Select
  refine (sum_biUnion_le_of_nonneg fun xv hxv p hp => ?_).trans_eq
    (Finset.sum_congr rfl fun xv _ => by
      rw [← AxisParallelInstance.setWeight_eq, setWeight_vertLinePhase2Select inst Q₁ xv])
  exact inst.weight_nonneg p (phase2Select_subset inst Q₁
    (by simp only [phase2Select, Finset.mem_biUnion]; exact ⟨xv, hxv, hp⟩))

/-- **Deterministic Validity of Two-Phase Rounding**: `twoPhaseSelect inst x ω` is always a valid
hitting set for `inst`. -/
theorem twoPhaseSelect_isHittingSet (inst : AxisParallelInstance) {x : (ℝ × ℝ) → ℝ}
    (hx : inst.IsLPFeasible x) (ω : horY inst.points → ℝ) :
    inst.IsHittingSet (twoPhaseSelect inst x ω) := by
  classical
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  rw [AxisParallelInstance.isHittingSet_iff]
  set Q₁ := phase1Select inst.points x ω
  refine ⟨Finset.union_subset (phase1Select_subset inst.points x ω)
    (phase2Select_subset inst Q₁), ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hpQ₁, hps⟩ :=
      phase1_hits_all_horizontal inst.points (inst.hor_nonempty s hs) (hx'.2.1 s hs) ω
    exact ⟨p, Finset.mem_union_left _ hpQ₁, hps⟩
  · intro s hs
    by_cases hhit : ∃ p ∈ Q₁, s.contains p
    · obtain ⟨p, hpQ₁, hps⟩ := hhit
      exact ⟨p, Finset.mem_union_left _ hpQ₁, hps⟩
    · push Not at hhit
      obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.vert_nonempty s hs
      have hxv : s.x ∈ vertX inst.points := hp₀s.1 ▸ mem_vertX_of_mem hp₀P
      set L := vertLinePts inst.points s.x
      let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
      have hSne : S.Nonempty := by
        have hmem : p₀ ∈ L := mem_vertLinePts.mpr ⟨hp₀P, hp₀s.1⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀s⟩⟩
      let iv : Fin L.length × Fin L.length := (S.min' hSne, S.max' hSne)
      have hiv : iv ∈ residualVertIntervals inst Q₁ s.x := by
        simp only [residualVertIntervals, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨s, ⟨hs, rfl, hhit⟩, ?_⟩
        dsimp only [iv, S, L]
        rw [dite_eq_left hSne]
        exact Finset.mem_singleton_self _
      let segs := residualVertIntervals inst Q₁ s.x
      let w : Fin L.length → ℝ := fun i => inst.weight L[i]
      have hw : ∀ i, 0 ≤ w i := fun i =>
        inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
      obtain ⟨j, hjQ₂, hlj, hjr⟩ :=
        (is1DHittingSet_iff _ _).mp
          (exists_opt1D segs w hw (residualVertIntervals_valid inst Q₁ s.x)).choose_spec.1 iv hiv
      have hjs : s.contains L[j] := by
        have hl_s : s.contains L[iv.1] := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hr_s : s.contains L[iv.2] := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hj_x : L[j].1 = s.x := (mem_vertLinePts.mp (List.getElem_mem j.isLt)).2
        exact ⟨hj_x, le_trans hl_s.2.1 (vertLinePts_snd_mono hlj),
          le_trans (vertLinePts_snd_mono hjr) hr_s.2.2⟩
      refine ⟨L[j], Finset.mem_union_right _ ?_, hjs⟩
      simp only [phase2Select, Finset.mem_biUnion, vertLinePhase2Select, Finset.mem_image]
      exact ⟨s.x, hxv, j, hjQ₂, rfl⟩

/-- **Weighted Line Block Charging (`main.tex:409-415`)**: on vertical line `xv`, the residual
Phase II cost is bounded by the weighted LP mass of points on `xv` that are unselected and lie
in a maximal unselected block of LP mass at least `1`. -/
theorem vertLinePhase2Cost_le_weighted_heavyBlock (inst : AxisParallelInstance) {x : (ℝ × ℝ) → ℝ}
    (hx : inst.IsLPFeasible x) (Q₁ : Finset (ℝ × ℝ)) (xv : ℝ) :
    let L := vertLinePts inst.points xv
    let sel : Fin L.length → Bool := fun i => decide (L[i] ∈ Q₁)
    let xl : Fin L.length → ℝ := fun i => x L[i]
    vertLinePhase2Cost inst Q₁ xv ≤
      ∑ i : Fin L.length,
        if sel i = false ∧ 1 ≤ blockMass xl sel i then inst.weight L[i] * xl i else 0 := by
  classical
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  intro L sel xl
  let y : Fin L.length → ℝ := fun i =>
    if sel i = false ∧ 1 ≤ blockMass xl sel i then xl i else 0
  have hw : ∀ i : Fin L.length, 0 ≤ inst.weight L[i] := fun i =>
    inst.weight_nonneg _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
  have hy0 : ∀ i : Fin L.length, 0 ≤ y i := fun i => by
    dsimp only [y]; split_ifs
    · exact (hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1).1
    · exact le_rfl
  have hy1 : ∀ i : Fin L.length, y i ≤ 1 := fun i => by
    dsimp only [y]; split_ifs
    · exact (hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1).2
    · exact zero_le_one
  have hfeas : ∀ iv ∈ residualVertIntervals inst Q₁ xv,
      1 ≤ ∑ j ∈ Finset.Icc iv.1 iv.2, y j := by
    intro iv hiv
    simp only [residualVertIntervals, Finset.mem_biUnion, Finset.mem_filter] at hiv
    obtain ⟨s, ⟨hsV, hsx, hsunhit⟩, hsiv⟩ := hiv
    let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
    split_ifs at hsiv with hSne
    · simp only [Finset.mem_singleton] at hsiv
      subst hsiv
      have hIcc : Finset.Icc (S.min' hSne) (S.max' hSne) = S := by
        ext i
        simp only [Finset.mem_Icc, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          have hls := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hrs := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hix := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).2
          exact ⟨hsx ▸ hix, le_trans hls.2.1 (vertLinePts_snd_mono h1),
            le_trans (vertLinePts_snd_mono h2) hrs.2.2⟩
        · intro his
          exact ⟨Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩),
            Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)⟩
      have hsum_xl : ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j =
          segSum inst.points s.contains x := by
        rw [hIcc, segSum_eq_sum_filter]
        have himg : S.image (fun i : Fin L.length => L[i]) =
            inst.points.filter (fun p => s.contains p) := by
          ext p
          simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨(mem_vertLinePts.mp (List.getElem_mem i.isLt)).1, hi⟩
          · rintro ⟨hpP, hps⟩
            have hmem : p ∈ L := mem_vertLinePts.mpr ⟨hpP, hsx ▸ hps.1⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact ⟨⟨i, hi⟩, hps, rfl⟩
        rw [← himg]
        exact (Finset.sum_image (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)).symm
      have hmass_ge : 1 ≤ ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j := by
        rw [hsum_xl]; exact hx'.2.2 s hsV
      have hall_un : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), sel j = false := by
        intro j hj
        have hjS : j ∈ S := hIcc ▸ hj
        have hjs : s.contains L[j] := (Finset.mem_filter.mp hjS).2
        simp only [sel, decide_eq_false_iff_not]
        intro hmem; exact hsunhit L[j] hmem hjs
      have hsub_block : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne),
          Finset.Icc (S.min' hSne) (S.max' hSne) ⊆ blockSet sel j := by
        intro j hj k hk
        rw [mem_blockSet]
        rcases le_or_gt k j with hkj | hjk
        · exact Or.inl ⟨hkj, fun u hku huj => hall_un u (Finset.mem_Icc.mpr
            ⟨le_trans (Finset.mem_Icc.mp hk).1 hku, le_trans huj (Finset.mem_Icc.mp hj).2⟩)⟩
        · exact Or.inr ⟨hjk, fun u hju huk => hall_un u (Finset.mem_Icc.mpr
            ⟨le_trans (Finset.mem_Icc.mp hj).1 hju, le_trans huk (Finset.mem_Icc.mp hk).2⟩)⟩
      have hy_eq : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), y j = xl j := by
        intro j hj
        have hbm : 1 ≤ blockMass xl sel j := by
          rw [blockMass_eq]
          exact hmass_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub_block j hj)
            (fun u _ _ => (hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem u.isLt)).1).1))
        simp [y, hall_un j hj, hbm]
      rw [Finset.sum_congr rfl hy_eq]
      exact hmass_ge
    · simp at hsiv
  refine (opt1D_le_lp hw hy0 hy1 (residualVertIntervals_valid inst Q₁ xv) hfeas).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [y]
  split_ifs <;> ring

/-- Phase I selection indicators on any vertical line `xv` are mutually independent with
survival probability `1 - x p`. -/
theorem vertLine_phase1_indep (P : Finset (ℝ × ℝ)) {x : (ℝ × ℝ) → ℝ}
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) (xv : ℝ) :
    let L := vertLinePts P xv
    let sel : Fin L.length → (horY P → ℝ) → Bool :=
      fun i ω => decide (L[i] ∈ phase1Select P x ω)
    (∀ i, Measurable (sel i)) ∧
    iIndepFun sel (piUnitUniform (horY P)) ∧
    (∀ i, (piUnitUniform (horY P)).real {ω | sel i ω = false} = 1 - x L[i]) := by
  classical
  intro L sel
  have hmeas : ∀ i : Fin L.length, Measurable (sel i) := fun i =>
    measurable_decide_of_measurableSet
      (measurableSet_mem_phase1Select P x (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1)
  have hcoord : ∀ i : Fin L.length, ∃ (y : horY P) (g : ℝ → Bool),
      y.1 = L[i].2 ∧ Measurable g ∧ sel i = fun ω => g (ω y) := by
    intro i
    have hP : L[i] ∈ P := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
    let y : horY P := ⟨L[i].2, mem_horY_of_mem hP⟩
    have hmem_h : L[i] ∈ horLinePts P y.1 := mem_horLinePts.mpr ⟨hP, rfl⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_h
    let idx : Fin (horLinePts P y.1).length := ⟨k, hk_lt⟩
    let g : ℝ → Bool := fun u => decide (inShiftedLattice
      (linePrefix (horLineX P x y.1) idx.val) (linePrefix (horLineX P x y.1) (idx.val + 1)) u)
    refine ⟨y, g, rfl,
      measurable_decide_of_measurableSet (measurableSet_inShiftedLattice_all _ _), ?_⟩
    funext ω
    simp only [sel, g]
    apply decide_eq_decide.mpr
    rw [mem_phase1Select_iff P x ω hP]
    constructor
    · rintro ⟨j, hj_eq, hj_sel⟩
      have hjeq : j = idx :=
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_horLinePts P y.1)).mp (hj_eq.trans hk_eq.symm))
      subst hjeq
      exact mem_lineSelect.mp hj_sel
    · intro hlat
      exact ⟨idx, hk_eq, mem_lineSelect.mpr hlat⟩
  choose yOf gOf hy_eq hg_meas hsel_eq using hcoord
  have hy_inj : Function.Injective yOf := fun i j hij =>
    vertLinePts_snd_injective P xv
      ((hy_eq i).symm.trans ((congrArg Subtype.val hij).trans (hy_eq j)))
  have hind : iIndepFun sel (piUnitUniform (horY P)) := by
    have h1 : iIndepFun (fun i (ω : horY P → ℝ) => ω (yOf i)) (piUnitUniform (horY P)) :=
      (iIndepFun_eval_piUnitUniform (horY P)).precomp hy_inj
    have h2 : iIndepFun (fun i ω => gOf i (ω (yOf i))) (piUnitUniform (horY P)) :=
      h1.comp gOf hg_meas
    convert h2 using 2 with i
    exact hsel_eq i
  have hsurv : ∀ i : Fin L.length,
      (piUnitUniform (horY P)).real {ω | sel i ω = false} = 1 - x L[i] := by
    intro i
    have hP : L[i] ∈ P := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
    have hcompl : {ω : horY P → ℝ | sel i ω = false} = {ω | L[i] ∈ phase1Select P x ω}ᶜ := by
      ext ω; simp [sel]
    rw [hcompl, Measure.real,
      prob_compl_eq_one_sub (measurableSet_mem_phase1Select P x hP),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hp_eq := phase1_prob_selected P hx hP
    rw [Measure.real] at hp_eq
    linarith
  exact ⟨hmeas, hind, hsurv⟩

/-- **Theorem `thm:wt` (`main.tex:152-160`, proof `main.tex:491-505`)**:
the two-phase LP-rounding algorithm always returns a valid hitting set for any weighted
axis-parallel instance `inst`, with expected weight at most `(1 + 2 / e) * LP ≤ (1 + 2 / e) * OPT`.
-/
theorem weighted_axis_parallel_approx (inst : AxisParallelInstance) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 2 / Real.exp 1) * inst.lpOpt ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 2 / Real.exp 1) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (AxisParallelInstance.isLPFeasible_iff inst x).mp hx
  let Ω := horY inst.points → ℝ
  let μ : Measure Ω := piUnitUniform (horY inst.points)
  let alg : Ω → Finset (ℝ × ℝ) := twoPhaseSelect inst x
  have hvalid : ∀ ω, inst.IsHittingSet (alg ω) := fun ω => twoPhaseSelect_isHittingSet inst hx ω
  have hmeas_alg : Measurable (fun ω => inst.setWeight (alg ω)) :=
    measurable_comp_phase1Select inst.points x
      (fun Q₁ => inst.setWeight (Q₁ ∪ phase2Select inst Q₁))
  have hint_alg : Integrable (fun ω => inst.setWeight (alg ω)) μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((AxisParallelInstance.isHittingSet_iff _ _).mp (hvalid ω)).1
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  let heavyEvt (xv : ℝ) (i : Fin (vertLinePts inst.points xv).length) (ω : Ω) : Prop :=
    decide ((vertLinePts inst.points xv)[i] ∈ phase1Select inst.points x ω) = false ∧
    1 ≤ blockMass (fun j => x (vertLinePts inst.points xv)[j])
      (fun j => decide ((vertLinePts inst.points xv)[j] ∈ phase1Select inst.points x ω)) i
  have hmeas_E (xv : ℝ) (i : Fin (vertLinePts inst.points xv).length) :
      MeasurableSet {ω : Ω | heavyEvt xv i ω} := by
    obtain ⟨hm, -, -⟩ := vertLine_phase1_indep inst.points hx'.1 xv
    have hm2 : Measurable (fun ω : Ω =>
        blockMass (fun j => x (vertLinePts inst.points xv)[j])
          (fun j => decide ((vertLinePts inst.points xv)[j] ∈ phase1Select inst.points x ω)) i) :=
      (measurable_of_finite (fun f : Fin (vertLinePts inst.points xv).length → Bool =>
        blockMass (fun j => x (vertLinePts inst.points xv)[j]) f i)).comp
        (Measurable.of_eval hm)
    exact ((hm i) (measurableSet_singleton false)).inter (measurableSet_le measurable_const hm2)
  let U : Ω → ℝ := fun ω =>
    inst.setWeight (phase1Select inst.points x ω) +
      ∑ xv ∈ vertX inst.points,
        ∑ i : Fin (vertLinePts inst.points xv).length,
          if heavyEvt xv i ω then
            inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
          else 0
  have hle_U : ∀ ω, inst.setWeight (alg ω) ≤ U ω := fun ω => by
    have h1 : inst.setWeight (alg ω) ≤
        inst.setWeight (phase1Select inst.points x ω) +
          inst.setWeight (phase2Select inst (phase1Select inst.points x ω)) :=
      inst.setWeight_union_le (phase1Select_subset inst.points x ω)
    exact h1.trans (add_le_add le_rfl ((setWeight_phase2Select_le inst _).trans
      (Finset.sum_le_sum fun xv _ =>
        vertLinePhase2Cost_le_weighted_heavyBlock inst hx (phase1Select inst.points x ω) xv)))
  have hint_ph1 : Integrable (fun ω => inst.setWeight (phase1Select inst.points x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_phase1Select inst.points x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := phase1Select_subset inst.points x ω
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph2 : Integrable (fun ω => ∑ xv ∈ vertX inst.points,
      ∑ i : Fin (vertLinePts inst.points xv).length,
        if heavyEvt xv i ω then
          inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
        else 0) μ :=
    integrable_finsetSum _ fun xv _ => integrable_finsetSum _ fun i _ =>
      integrable_ite_const (hmeas_E xv i) _
  have hEU_le : ∫ ω, U ω ∂μ ≤ (1 + 2 / Real.exp 1) * inst.lpValue x := by
    change ∫ ω, (inst.setWeight (phase1Select inst.points x ω) + _) ∂μ ≤ _
    rw [integral_add hint_ph1 hint_ph2]
    have hph1_eq : ∫ ω, inst.setWeight (phase1Select inst.points x ω) ∂μ = inst.lpValue x := by
      rw [AxisParallelInstance.lpValue_eq]
      simpa only [AxisParallelInstance.setWeight_eq] using
        phase1_expected_cost_eq_lp inst.points inst.weight hx'.1
    rw [hph1_eq, integral_finsetSum _ fun xv _ => integrable_finsetSum _ fun i _ =>
      integrable_ite_const (hmeas_E xv i) _]
    have hper_line : ∀ xv ∈ vertX inst.points,
        ∫ ω, (∑ i : Fin (vertLinePts inst.points xv).length,
          if heavyEvt xv i ω then
            inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
          else 0) ∂μ ≤
        (2 / Real.exp 1) * ∑ p ∈ inst.points with p.1 = xv, inst.weight p * x p := by
      intro xv _
      obtain ⟨hm, hind, hsurv⟩ := vertLine_phase1_indep inst.points hx'.1 xv
      rw [integral_finsetSum _ fun i _ => integrable_ite_const (hmeas_E xv i) _]
      have hstep : ∑ i : Fin (vertLinePts inst.points xv).length,
          ∫ ω, (if heavyEvt xv i ω then
            inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
          else 0) ∂μ ≤
          ∑ i : Fin (vertLinePts inst.points xv).length,
            (2 / Real.exp 1) * (inst.weight (vertLinePts inst.points xv)[i] *
              x (vertLinePts inst.points xv)[i]) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_ite_const (hmeas_E xv i)]
        have hsurv_exp : ∀ j : Fin (vertLinePts inst.points xv).length,
            μ.real {ω | decide ((vertLinePts inst.points xv)[j] ∈
              phase1Select inst.points x ω) = false} ≤
              Real.exp (-(1 * x (vertLinePts inst.points xv)[j])) := fun j => by
          rw [hsurv j, one_mul]
          linarith [Real.add_one_le_exp (-x (vertLinePts inst.points xv)[j])]
        have hprob := (runMass_bounds_of_indep (r := 1) one_pos hm hind hsurv_exp i).2.2.2
        have h2e : ((1 : ℝ) + 1) * Real.exp (-1) = 2 / Real.exp 1 := by
          rw [Real.exp_neg]; ring
        rw [h2e] at hprob
        have hP := (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1
        exact mul_le_mul_of_nonneg_right hprob
          (mul_nonneg (inst.weight_nonneg _ hP) (hx'.1 _ hP).1)
      refine hstep.trans_eq ?_
      rw [← Finset.mul_sum]
      congr 1
      have himg : (Finset.univ : Finset (Fin (vertLinePts inst.points xv).length)).image
          (fun i => (vertLinePts inst.points xv)[i]) =
          inst.points.filter (fun p => p.1 = xv) := by
        ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          exact mem_vertLinePts.mp (List.getElem_mem i.isLt)
        · intro hp
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_vertLinePts.mpr hp)
          exact ⟨⟨i, hi⟩, heq⟩
      rw [← himg]
      exact (Finset.sum_image (f := fun p => inst.weight p * x p)
        (g := fun i : Fin (vertLinePts inst.points xv).length =>
          (vertLinePts inst.points xv)[i]) fun i _ j _ hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points xv)).mp hij)).symm
    have hph2_bound : ∑ xv ∈ vertX inst.points,
        ∫ ω, (∑ i : Fin (vertLinePts inst.points xv).length,
          if heavyEvt xv i ω then
            inst.weight (vertLinePts inst.points xv)[i] * x (vertLinePts inst.points xv)[i]
          else 0) ∂μ ≤ (2 / Real.exp 1) * inst.lpValue x := by
      refine (Finset.sum_le_sum hper_line).trans_eq ?_
      rw [← Finset.mul_sum, AxisParallelInstance.lpValue_eq]
      congr 1
      unfold vertX
      exact Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) _
    linarith [hph2_bound]
  have hEalg_le_lp : ∫ ω, inst.setWeight (alg ω) ∂μ ≤ (1 + 2 / Real.exp 1) * inst.lpOpt := by
    rw [← hxlp]
    exact (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans hEU_le
  have hratio_nn : (0 : ℝ) ≤ 1 + 2 / Real.exp 1 := by positivity
  exact ⟨Ω, inferInstance, μ, inferInstance, alg, hvalid, hint_alg, hEalg_le_lp,
    hEalg_le_lp.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hratio_nn)⟩

/-! ### 3. Horizontal Segments and Vertical Lines: `(1 + 1/e)`-Approximation (Theorem `thm:line`) -/

/-- Minimum-weight candidate point on a vertical line `ℓ`. -/
noncomputable def minWeightPointOnVertLine (inst : HorSegVertLineInstance) (ℓ : VertLine)
    (hℓ : ℓ ∈ inst.vertLines) : ℝ × ℝ := by
  classical
  let S := inst.points.filter fun p => ℓ.contains p
  have hSne : S.Nonempty := by
    obtain ⟨p, hpP, hpℓ⟩ := inst.vert_nonempty ℓ hℓ
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpℓ⟩⟩
  exact (S.exists_min_image inst.weight hSne).choose

/-- Two-phase LP-rounding selection for horizontal segments and vertical lines
(`main.tex:632-644`). -/
noncomputable def horSegVertLineSelect (inst : HorSegVertLineInstance) (x : (ℝ × ℝ) → ℝ)
    (ω : horY inst.points → ℝ) : Finset (ℝ × ℝ) := by
  classical
  let Q₁ := phase1Select inst.points x ω
  let Q₂ : Finset (ℝ × ℝ) :=
    inst.vertLines.attach.biUnion fun ℓ =>
      if ∃ p ∈ Q₁, ℓ.1.contains p then ∅
      else {minWeightPointOnVertLine inst ℓ.1 ℓ.2}
  exact Q₁ ∪ Q₂

/-- **Theorem `thm:line` (`main.tex:206-214`, proof `main.tex:637-644`)**:
there is a randomized `(1 + 1/e)`-approximation algorithm for the weighted Hitting Set problem
on horizontal line segments and vertical lines. -/
theorem horSeg_vertLine_weighted_approx (inst : HorSegVertLineInstance) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 1 / Real.exp 1) * inst.lpOpt ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤ (1 + 1 / Real.exp 1) * inst.optCost := by
  classical
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  have hx' := (HorSegVertLineInstance.isLPFeasible_iff inst x).mp hx
  let Ω := horY inst.points → ℝ
  let μ : Measure Ω := piUnitUniform (horY inst.points)
  let alg : Ω → Finset (ℝ × ℝ) := horSegVertLineSelect inst x
  have hmin_spec (ℓ : VertLine) (hℓ : ℓ ∈ inst.vertLines) :
      minWeightPointOnVertLine inst ℓ hℓ ∈ inst.points ∧
      ℓ.contains (minWeightPointOnVertLine inst ℓ hℓ) ∧
      ∀ p ∈ inst.points, ℓ.contains p →
        inst.weight (minWeightPointOnVertLine inst ℓ hℓ) ≤ inst.weight p := by
    unfold minWeightPointOnVertLine
    set S := inst.points.filter fun p => ℓ.contains p
    have hSne : S.Nonempty := by
      obtain ⟨p, hpP, hpℓ⟩ := inst.vert_nonempty ℓ hℓ
      exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpℓ⟩⟩
    have hs := (S.exists_min_image inst.weight hSne).choose_spec
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.1).2,
      fun p hpP hpℓ => hs.2 p (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩)⟩
  have hvalid : ∀ ω, inst.IsHittingSet (alg ω) := fun ω => by
    rw [HorSegVertLineInstance.isHittingSet_iff]
    refine ⟨Finset.union_subset (phase1Select_subset inst.points x ω) ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and] at hp
      obtain ⟨⟨ℓ, hℓ⟩, hmem⟩ := hp
      split_ifs at hmem
      · simp at hmem
      · simp only [Finset.mem_singleton] at hmem
        subst hmem; exact (hmin_spec ℓ hℓ).1
    · intro s hs
      obtain ⟨p, hp, hps⟩ :=
        phase1_hits_all_horizontal inst.points (inst.hor_nonempty s hs) (hx'.2.1 s hs) ω
      exact ⟨p, Finset.mem_union_left _ hp, hps⟩
    · intro ℓ hℓ
      by_cases hhit : ∃ p ∈ phase1Select inst.points x ω, ℓ.contains p
      · obtain ⟨p, hp, hpℓ⟩ := hhit
        exact ⟨p, Finset.mem_union_left _ hp, hpℓ⟩
      · refine ⟨minWeightPointOnVertLine inst ℓ hℓ, Finset.mem_union_right _ ?_,
          (hmin_spec ℓ hℓ).2.1⟩
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
        exact ⟨⟨ℓ, hℓ⟩, by simp [hhit]⟩
  have hmin_le_lp (ℓ : VertLine) (hℓ : ℓ ∈ inst.vertLines) :
      inst.weight (minWeightPointOnVertLine inst ℓ hℓ) ≤
        ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p := by
    have hlp1 : 1 ≤ ∑ p ∈ inst.points with ℓ.contains p, x p := by
      have := hx'.2.2 ℓ hℓ; rwa [segSum_eq_sum_filter] at this
    have hnn : 0 ≤ inst.weight (minWeightPointOnVertLine inst ℓ hℓ) :=
      inst.weight_nonneg _ (hmin_spec ℓ hℓ).1
    calc inst.weight (minWeightPointOnVertLine inst ℓ hℓ)
        ≤ inst.weight (minWeightPointOnVertLine inst ℓ hℓ) *
            ∑ p ∈ inst.points with ℓ.contains p, x p := le_mul_of_one_le_right hnn hlp1
      _ = ∑ p ∈ inst.points with ℓ.contains p,
            inst.weight (minWeightPointOnVertLine inst ℓ hℓ) * x p := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpP, hpℓ⟩ := Finset.mem_filter.mp hp
            exact mul_le_mul_of_nonneg_right ((hmin_spec ℓ hℓ).2.2 p hpP hpℓ) (hx'.1 p hpP).1
  let U : Ω → ℝ := fun ω =>
    inst.setWeight (phase1Select inst.points x ω) +
      ∑ ℓ ∈ inst.vertLines,
        if ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p then
          ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p
        else 0
  have hle_U : ∀ ω, inst.setWeight (alg ω) ≤ U ω := fun ω => by
    dsimp only [alg, U]
    rw [HorSegVertLineInstance.setWeight_eq, HorSegVertLineInstance.setWeight_eq]
    unfold horSegVertLineSelect
    set Q₁ := phase1Select inst.points x ω
    set Q₂ : Finset (ℝ × ℝ) := inst.vertLines.attach.biUnion fun ℓ =>
      if ∃ p ∈ Q₁, ℓ.1.contains p then ∅ else {minWeightPointOnVertLine inst ℓ.1 ℓ.2}
    have hQ₂_nn : ∀ p ∈ Q₂, 0 ≤ inst.weight p := fun p hp => by
      simp only [Q₂, Finset.mem_biUnion, Finset.mem_attach, true_and] at hp
      obtain ⟨⟨ℓ, hℓ⟩, hm⟩ := hp
      split_ifs at hm
      · simp at hm
      · simp only [Finset.mem_singleton] at hm
        subst hm; exact inst.weight_nonneg _ (hmin_spec ℓ hℓ).1
    have h1 : ∑ p ∈ Q₁ ∪ Q₂, inst.weight p ≤
        (∑ p ∈ Q₁, inst.weight p) + ∑ p ∈ Q₂, inst.weight p := by
      have hu := Finset.sum_union_inter (s₁ := Q₁) (s₂ := Q₂) (f := inst.weight)
      have hinter : 0 ≤ ∑ p ∈ Q₁ ∩ Q₂, inst.weight p :=
        Finset.sum_nonneg fun p hp =>
          inst.weight_nonneg p
            (phase1Select_subset inst.points x ω (Finset.mem_of_mem_inter_left hp))
      linarith
    have h2 : ∑ p ∈ Q₂, inst.weight p ≤ ∑ ℓ ∈ inst.vertLines,
        if ∀ p ∈ Q₁, ¬ ℓ.contains p then
          ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p
        else 0 := by
      refine (sum_biUnion_le_of_nonneg fun ℓ _ p hp => ?_).trans ?_
      · exact hQ₂_nn p (by
          simp only [Q₂, Finset.mem_biUnion, Finset.mem_attach, true_and]
          exact ⟨ℓ, hp⟩)
      · rw [← Finset.sum_attach inst.vertLines]
        refine Finset.sum_le_sum fun ⟨ℓ, hℓ⟩ _ => ?_
        dsimp only
        by_cases hhit : ∃ p ∈ Q₁, ℓ.contains p
        · have hnot : ¬ (∀ p ∈ Q₁, ¬ ℓ.contains p) := by push Not; exact hhit
          rw [ite_eq_left hhit, ite_eq_right hnot]
          simp
        · have hall : ∀ p ∈ Q₁, ¬ ℓ.contains p := by push Not at hhit; exact hhit
          rw [ite_eq_right hhit, ite_eq_left hall, Finset.sum_singleton]
          exact hmin_le_lp ℓ hℓ
    exact h1.trans (add_le_add le_rfl h2)
  have hmeas_unhit (ℓ : VertLine) :
      MeasurableSet {ω : Ω | ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p} := by
    have heq : {ω : Ω | ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p} =
        ⋂ p ∈ inst.points.filter (fun p => ℓ.contains p),
          {ω : Ω | p ∈ phase1Select inst.points x ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Set.mem_compl_iff]
      exact ⟨fun h p ⟨_, hpℓ⟩ hpQ => h p hpQ hpℓ,
        fun h p hpQ hpℓ => h p ⟨phase1Select_subset inst.points x ω hpQ, hpℓ⟩ hpQ⟩
    rw [heq]
    exact MeasurableSet.biInter (inst.points.filter _).countable_toSet fun p hp =>
      (measurableSet_mem_phase1Select inst.points x (Finset.mem_filter.mp hp).1).compl
  have hprob_unhit (ℓ : VertLine) (hℓ : ℓ ∈ inst.vertLines) :
      μ.real {ω : Ω | ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p} ≤ 1 / Real.exp 1 := by
    obtain ⟨-, hind, hsurv⟩ := vertLine_phase1_indep inst.points hx'.1 ℓ.x
    set L := vertLinePts inst.points ℓ.x
    have heq : {ω : Ω | ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p} =
        ⋂ i ∈ (Finset.univ : Finset (Fin L.length)),
          (fun ω => decide (L[i] ∈ phase1Select inst.points x ω)) ⁻¹' {false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_imp_iff,
        Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not]
      constructor
      · intro h i hmem
        exact h L[i] hmem (mem_vertLinePts.mp (List.getElem_mem i.isLt)).2
      · intro h p hpQ hpℓ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
          (mem_vertLinePts.mpr ⟨phase1Select_subset inst.points x ω hpQ, hpℓ⟩)
        exact h ⟨i, hi⟩ hpQ
    have hfact := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
      (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)
    rw [Measure.real, heq, hfact, ENNReal.toReal_prod]
    have hsum_L : ∑ i : Fin L.length, x L[i] = segSum inst.points ℓ.contains x := by
      rw [segSum_eq_sum_filter]
      have himg : (Finset.univ : Finset (Fin L.length)).image (fun i => L[i]) =
          inst.points.filter (fun p => ℓ.contains p) := by
        ext p
        rw [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨i, -, rfl⟩
          exact mem_vertLinePts.mp (List.getElem_mem i.isLt)
        · intro hp
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_vertLinePts.mpr hp)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩
      rw [← himg]
      exact (Finset.sum_image (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_vertLinePts inst.points ℓ.x)).mp hij)).symm
    calc ∏ i : Fin L.length,
          (μ ((fun ω => decide (L[i] ∈ phase1Select inst.points x ω)) ⁻¹' {false})).toReal
        = ∏ i : Fin L.length, (1 - x L[i]) :=
          Finset.prod_congr rfl fun i _ => by
            have hs := hsurv i
            rw [Measure.real] at hs
            exact hs
      _ ≤ ∏ i : Fin L.length, Real.exp (-x L[i]) :=
          Finset.prod_le_prod₀
            (fun i _ => sub_nonneg.mpr (hx'.1 _ (mem_vertLinePts.mp (List.getElem_mem i.isLt)).1).2)
            (fun i _ => by linarith [Real.add_one_le_exp (-x L[i])])
      _ = Real.exp (∑ i : Fin L.length, -x L[i]) := (Real.exp_sum _ _).symm
      _ = Real.exp (-segSum inst.points ℓ.contains x) := by
          rw [Finset.sum_neg_distrib, hsum_L]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg (hx'.2.2 ℓ hℓ))
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have hmeas_alg : Measurable (fun ω => inst.setWeight (alg ω)) :=
    measurable_comp_phase1Select inst.points x fun Q₁ =>
      inst.setWeight (Q₁ ∪ inst.vertLines.attach.biUnion fun ℓ =>
        if ∃ p ∈ Q₁, ℓ.1.contains p then ∅ else {minWeightPointOnVertLine inst ℓ.1 ℓ.2})
  have hint_alg : Integrable (fun ω => inst.setWeight (alg ω)) μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((HorSegVertLineInstance.isHittingSet_iff _ _).mp (hvalid ω)).1
        rw [HorSegVertLineInstance.setWeight_eq, HorSegVertLineInstance.setWeight_eq,
          Real.norm_of_nonneg (Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hsub hp))]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => inst.weight_nonneg p hp)
  have hint_ph1 : Integrable (fun ω => inst.setWeight (phase1Select inst.points x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_phase1Select inst.points x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := phase1Select_subset inst.points x ω
        rw [HorSegVertLineInstance.setWeight_eq, HorSegVertLineInstance.setWeight_eq,
          Real.norm_of_nonneg (Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hsub hp))]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => inst.weight_nonneg p hp)
  have hint_ph2 : Integrable (fun ω => ∑ ℓ ∈ inst.vertLines,
      if ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p then
        ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p
      else 0) μ :=
    integrable_finsetSum _ fun ℓ _ => integrable_ite_const (hmeas_unhit ℓ) _
  have hEU_le : ∫ ω, U ω ∂μ ≤ (1 + 1 / Real.exp 1) * inst.lpValue x := by
    change ∫ ω, (inst.setWeight (phase1Select inst.points x ω) + _) ∂μ ≤ _
    rw [integral_add hint_ph1 hint_ph2]
    have hph1_eq : ∫ ω, inst.setWeight (phase1Select inst.points x ω) ∂μ = inst.lpValue x := by
      rw [HorSegVertLineInstance.lpValue_eq]
      simpa only [HorSegVertLineInstance.setWeight_eq] using
        phase1_expected_cost_eq_lp inst.points inst.weight hx'.1
    rw [hph1_eq, integral_finsetSum _ fun ℓ _ => integrable_ite_const (hmeas_unhit ℓ) _]
    have hph2_bound : ∑ ℓ ∈ inst.vertLines,
        ∫ ω, (if ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p then
          ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p
        else 0) ∂μ ≤ (1 / Real.exp 1) * inst.lpValue x := by
      have h1 : ∀ ℓ ∈ inst.vertLines,
          ∫ ω, (if ∀ p ∈ phase1Select inst.points x ω, ¬ ℓ.contains p then
            ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p
          else 0) ∂μ ≤
          (1 / Real.exp 1) * ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p := by
        intro ℓ hℓ
        rw [integral_ite_const (hmeas_unhit ℓ)]
        have hnn : 0 ≤ ∑ p ∈ inst.points with ℓ.contains p, inst.weight p * x p :=
          Finset.sum_nonneg fun p hp =>
            mul_nonneg (inst.weight_nonneg p (Finset.mem_filter.mp hp).1)
              (hx'.1 p (Finset.mem_filter.mp hp).1).1
        exact mul_le_mul_of_nonneg_right (hprob_unhit ℓ hℓ) hnn
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, HorSegVertLineInstance.lpValue_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdisj : Set.PairwiseDisjoint (inst.vertLines : Set VertLine)
          (fun ℓ => inst.points.filter fun p => ℓ.contains p) := by
        intro ℓ₁ _ ℓ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne (VertLine.ext
          ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr fun ℓ _ => Finset.filter_subset _ _)
        (fun p hp _ => mul_nonneg (inst.weight_nonneg p hp) (hx'.1 p hp).1)
    linarith [hph2_bound]
  have hEalg_le_lp : ∫ ω, inst.setWeight (alg ω) ∂μ ≤ (1 + 1 / Real.exp 1) * inst.lpOpt := by
    rw [← hxlp]
    exact (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans hEU_le
  have hratio_nn : (0 : ℝ) ≤ 1 + 1 / Real.exp 1 := by positivity
  exact ⟨Ω, inferInstance, μ, inferInstance, alg, hvalid, hint_alg, hEalg_le_lp,
    hEalg_le_lp.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hratio_nn)⟩

end Papers.arxiv_2605_14499
