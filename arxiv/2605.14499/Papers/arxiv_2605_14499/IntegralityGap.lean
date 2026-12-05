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

public import Papers.arxiv_2605_14499.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit `5/4` Integrality-Gap Construction (Section 3)

Formalizes the 16-point, 22-segment unweighted axis-parallel hitting-set instance of Figure 1
(`fig:gap`, `main.tex:651-742`) and proves Theorem `thm:gap` (`main.tex:711-715`) and the
introduction Integrality Gap Theorem (`main.tex:195-200`): the natural LP relaxation has
optimum `8` while the minimum integral hitting set has size `10`, giving an exact integrality
gap of `5 / 4`.

## Main definitions

- `gapPoint`: coordinates of the 16 candidate points `{0, …, 15}` from Figure 1.
- `gapInstance`: the unweighted `AxisParallelInstance` of Figure 1.

## Main results

- `gapInstance_lpOpt_eq_eight`: `LP = 8`.
- `gapInstance_opt_eq_ten`: `OPT = 10`.
- `gapInstance_integrality_gap`: `OPT / LP = 5 / 4` (Theorem `thm:gap`).
- `exists_integrality_gap_ge_five_fourths`: existence of an unweighted instance with integrality
  gap at least `5 / 4` (`main.tex:195-200`).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators

/-- Coordinates of the 16 points in Figure 1 (`fig:gap`, `main.tex:659-676`). -/
def gapPoint (i : Fin 16) : ℝ × ℝ :=
  ![(0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (2, 2), (4, 2),
    (1, 1), (3, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] i

/-- The 16 points of `gapPoint` are pairwise distinct. -/
theorem gapPoint_injective : Function.Injective gapPoint := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [gapPoint]

/-- Helper to construct a horizontal segment cleanly. -/
private def mkH (y x1 x2 : ℝ) (h : x1 ≤ x2 := by norm_num) : HorSeg := ⟨y, x1, x2, h⟩

private theorem mkH_contains_iff (y x1 x2 : ℝ) (h : x1 ≤ x2) (p : ℝ × ℝ) :
    (mkH y x1 x2 h).contains p ↔ p.2 = y ∧ x1 ≤ p.1 ∧ p.1 ≤ x2 := Iff.rfl

/-- Helper to construct a vertical segment cleanly. -/
private def mkV (x y1 y2 : ℝ) (h : y1 ≤ y2 := by norm_num) : VertSeg := ⟨x, y1, y2, h⟩

private theorem mkV_contains_iff (x y1 y2 : ℝ) (h : y1 ≤ y2) (p : ℝ × ℝ) :
    (mkV x y1 y2 h).contains p ↔ p.1 = x ∧ y1 ≤ p.2 ∧ p.2 ≤ y2 := Iff.rfl

/-- The 12 horizontal segments in Figure 1 (`main.tex:677-691`). -/
def gapHorSegList : List HorSeg :=
  [ mkH 3 0 1, mkH 3 1 2, mkH 3 2 3, mkH 3 3 4, mkH 3 4 5,
    mkH 0 0 1, mkH 0 1 2, mkH 0 2 3, mkH 0 3 4, mkH 0 4 5,
    mkH 2 2 4, mkH 1 1 3 ]

/-- The 10 vertical segments in Figure 1 (`main.tex:692-701`). -/
def gapVertSegList : List VertSeg :=
  [ mkV 0 0 3,
    mkV 1 1 3, mkV 1 0 1,
    mkV 2 2 3, mkV 2 0 2,
    mkV 3 1 3, mkV 3 0 1,
    mkV 4 2 3, mkV 4 0 2,
    mkV 5 0 3 ]

/-- The explicit 16-point, 22-segment unweighted integrality-gap instance of Figure 1
(`fig:gap`, `main.tex:651-710`). -/
noncomputable def gapInstance : AxisParallelInstance := by
  classical
  refine
    { points := Finset.univ.image gapPoint
      weight := fun _ => 1
      weight_nonneg := fun _ _ => zero_le_one
      horSegs := gapHorSegList.toFinset
      vertSegs := gapVertSegList.toFinset
      hor_nonempty := ?_
      vert_nonempty := ?_ }
  · intro s hs
    simp only [List.mem_toFinset, gapHorSegList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨gapPoint 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 1, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 2, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 3, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 4, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 10, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 11, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 12, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 13, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 14, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 6, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkH_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 8, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkH_contains_iff, gapPoint]⟩
  · intro s hs
    simp only [List.mem_toFinset, gapVertSegList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨gapPoint 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 1, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 8, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 2, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 6, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 3, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 9, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 4, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        norm_num [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 7, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩
    · exact ⟨gapPoint 5, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        simp [mkV_contains_iff, gapPoint]⟩

/-- Expansion of a sum over `Fin 16` into its 16 terms. -/
private lemma sum_fin16 {α : Type*} [AddCommMonoid α] (g : Fin 16 → α) :
    ∑ i : Fin 16, g i =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 := by
  have huniv : (Finset.univ : Finset (Fin 16)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  abel

/-- Helper lemma: if a segment contains two distinct points `gapPoint i` and `gapPoint j`, then
the uniform assignment `1 / 2` has sum at least `1` on that segment. -/
private lemma half_sum_ge_one {P : (ℝ × ℝ) → Prop} {i j : Fin 16}
    (hij : i ≠ j) (hi : P (gapPoint i)) (hj : P (gapPoint j)) :
    (1 : ℝ) ≤ segSum gapInstance.points P (fun _ => (1 / 2 : ℝ)) := by
  classical
  rw [segSum_eq_sum_filter]
  have hsub : ({gapPoint i, gapPoint j} : Finset (ℝ × ℝ)) ⊆
      gapInstance.points.filter P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩
  have hne : gapPoint i ≠ gapPoint j := fun h => hij (gapPoint_injective h)
  have hcard : ({gapPoint i, gapPoint j} : Finset (ℝ × ℝ)).card = 2 := Finset.card_pair hne
  calc (1 : ℝ) = ∑ _p ∈ ({gapPoint i, gapPoint j} : Finset (ℝ × ℝ)), (1 / 2 : ℝ) := by
        rw [Finset.sum_const, hcard]; norm_num
    _ ≤ ∑ _p ∈ gapInstance.points.filter P, (1 / 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)

/-- Helper lemma: the `segSum` over a horizontal segment `s` containing exactly
`{gapPoint i, gapPoint j}` equals `x (gapPoint i) + x (gapPoint j)`. -/
private lemma segSum_horSeg_eq_pair (s : HorSeg) (i j : Fin 16) (hij : i ≠ j)
    (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) (x : (ℝ × ℝ) → ℝ) :
    segSum gapInstance.points s.contains x = x (gapPoint i) + x (gapPoint j) := by
  classical
  rw [segSum_eq_sum_filter]
  have hflt : gapInstance.points.filter (fun p => s.contains p) = {gapPoint i, gapPoint j} := by
    ext p
    simp only [gapInstance, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      rcases (hiff k).mp hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨i, rfl⟩, (hiff i).mpr (Or.inl rfl)⟩
      · exact ⟨⟨j, rfl⟩, (hiff j).mpr (Or.inr rfl)⟩
  rw [hflt, Finset.sum_pair (fun h => hij (gapPoint_injective h))]

/-- Exact LP optimum of Figure 1: `LP = 8` (`main.tex:718-728`). -/
theorem gapInstance_lpOpt_eq_eight : gapInstance.lpOpt = 8 := by
  classical
  refine le_antisymm ?_ ?_
  · have hfeas : gapInstance.IsLPFeasible (fun _ => (1 / 2 : ℝ)) := by
      rw [AxisParallelInstance.isLPFeasible_iff]
      refine ⟨fun _ _ => by norm_num, fun s hs => ?_, fun s hs => ?_⟩
      · simp only [gapInstance, List.mem_toFinset, gapHorSegList, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact half_sum_ge_one (by decide : (0 : Fin 16) ≠ 1)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (1 : Fin 16) ≠ 2)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (2 : Fin 16) ≠ 3)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (3 : Fin 16) ≠ 4)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (4 : Fin 16) ≠ 5)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (10 : Fin 16) ≠ 11)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (11 : Fin 16) ≠ 12)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (12 : Fin 16) ≠ 13)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (13 : Fin 16) ≠ 14)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (14 : Fin 16) ≠ 15)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (6 : Fin 16) ≠ 7)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (8 : Fin 16) ≠ 9)
            (by norm_num [mkH_contains_iff, gapPoint])
            (by norm_num [mkH_contains_iff, gapPoint])
      · simp only [gapInstance, List.mem_toFinset, gapVertSegList, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact half_sum_ge_one (by decide : (0 : Fin 16) ≠ 10)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (1 : Fin 16) ≠ 8)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (8 : Fin 16) ≠ 11)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (2 : Fin 16) ≠ 6)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (6 : Fin 16) ≠ 12)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (3 : Fin 16) ≠ 9)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (9 : Fin 16) ≠ 13)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (4 : Fin 16) ≠ 7)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (7 : Fin 16) ≠ 14)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
        · exact half_sum_ge_one (by decide : (5 : Fin 16) ≠ 15)
            (by norm_num [mkV_contains_iff, gapPoint])
            (by norm_num [mkV_contains_iff, gapPoint])
    have hval : gapInstance.lpValue (fun _ => (1 / 2 : ℝ)) = 8 := by
      rw [AxisParallelInstance.lpValue_eq]
      simp only [gapInstance, one_mul, Finset.sum_const]
      rw [Finset.card_image_of_injective _ gapPoint_injective, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [← hval]
    exact gapInstance.lpOpt_le_of_isLPFeasible hfeas
  · obtain ⟨x, hx, hval⟩ := gapInstance.exists_lpOpt
    rw [AxisParallelInstance.isLPFeasible_iff] at hx
    rw [← hval]
    have hpair (s : HorSeg) (hs : s ∈ gapInstance.horSegs) (i j : Fin 16) (hij : i ≠ j)
        (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) :
        1 ≤ x (gapPoint i) + x (gapPoint j) := by
      have hc := hx.2.1 s hs
      rwa [segSum_horSeg_eq_pair s i j hij hiff x] at hc
    have h01 : 1 ≤ x (gapPoint 0) + x (gapPoint 1) :=
      hpair (mkH 3 0 1) (by simp [gapInstance, gapHorSegList]) 0 1 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h23 : 1 ≤ x (gapPoint 2) + x (gapPoint 3) :=
      hpair (mkH 3 2 3) (by simp [gapInstance, gapHorSegList]) 2 3 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h45 : 1 ≤ x (gapPoint 4) + x (gapPoint 5) :=
      hpair (mkH 3 4 5) (by simp [gapInstance, gapHorSegList]) 4 5 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h67 : 1 ≤ x (gapPoint 6) + x (gapPoint 7) :=
      hpair (mkH 2 2 4) (by simp [gapInstance, gapHorSegList]) 6 7 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h89 : 1 ≤ x (gapPoint 8) + x (gapPoint 9) :=
      hpair (mkH 1 1 3) (by simp [gapInstance, gapHorSegList]) 8 9 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h1011 : 1 ≤ x (gapPoint 10) + x (gapPoint 11) :=
      hpair (mkH 0 0 1) (by simp [gapInstance, gapHorSegList]) 10 11 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h1213 : 1 ≤ x (gapPoint 12) + x (gapPoint 13) :=
      hpair (mkH 0 2 3) (by simp [gapInstance, gapHorSegList]) 12 13 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have h1415 : 1 ≤ x (gapPoint 14) + x (gapPoint 15) :=
      hpair (mkH 0 4 5) (by simp [gapInstance, gapHorSegList]) 14 15 (by decide) (fun k => by
        fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have hsum : gapInstance.lpValue x = ∑ i : Fin 16, x (gapPoint i) := by
      rw [AxisParallelInstance.lpValue_eq]
      simp only [gapInstance, one_mul]
      exact Finset.sum_image fun _ _ _ _ h => gapPoint_injective h
    rw [hsum, sum_fin16]
    linarith

/-- Helper: every hitting set `Q` for `gapInstance` contains at least one endpoint of a
two-point horizontal segment. -/
private lemma hit_hor_pair {Q : Finset (ℝ × ℝ)} (hQ : gapInstance.IsHittingSet Q)
    (s : HorSeg) (hs : s ∈ gapInstance.horSegs) (i j : Fin 16)
    (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) :
    gapPoint i ∈ Q ∨ gapPoint j ∈ Q := by
  rw [AxisParallelInstance.isHittingSet_iff] at hQ
  obtain ⟨p, hpQ, hps⟩ := hQ.2.1 s hs
  have hpP : p ∈ gapInstance.points := hQ.1 hpQ
  simp only [gapInstance, Finset.mem_image, Finset.mem_univ, true_and] at hpP
  obtain ⟨k, rfl⟩ := hpP
  rcases (hiff k).mp hps with rfl | rfl
  · exact Or.inl hpQ
  · exact Or.inr hpQ

/-- Helper: every hitting set `Q` for `gapInstance` contains at least one endpoint of a
two-point vertical segment. -/
private lemma hit_vert_pair {Q : Finset (ℝ × ℝ)} (hQ : gapInstance.IsHittingSet Q)
    (s : VertSeg) (hs : s ∈ gapInstance.vertSegs) (i j : Fin 16)
    (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) :
    gapPoint i ∈ Q ∨ gapPoint j ∈ Q := by
  rw [AxisParallelInstance.isHittingSet_iff] at hQ
  obtain ⟨p, hpQ, hps⟩ := hQ.2.2 s hs
  have hpP : p ∈ gapInstance.points := hQ.1 hpQ
  simp only [gapInstance, Finset.mem_image, Finset.mem_univ, true_and] at hpP
  obtain ⟨k, rfl⟩ := hpP
  rcases (hiff k).mp hps with rfl | rfl
  · exact Or.inl hpQ
  · exact Or.inr hpQ

/-- Exact integral optimum of Figure 1: `OPT = 10` (`main.tex:729-737`). -/
theorem gapInstance_opt_eq_ten : gapInstance.optCost = 10 := by
  classical
  refine le_antisymm ?_ ?_
  · let idx : Finset (Fin 16) := {1, 3, 5, 6, 7, 9, 10, 11, 13, 15}
    let Q : Finset (ℝ × ℝ) := idx.image gapPoint
    have hQ : gapInstance.IsHittingSet Q := by
      rw [AxisParallelInstance.isHittingSet_iff]
      refine ⟨Finset.image_subset_image (Finset.subset_univ _), fun s hs => ?_, fun s hs => ?_⟩
      · simp only [gapInstance, List.mem_toFinset, gapHorSegList, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨gapPoint 1, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 1, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 3, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 3, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 5, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 10, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 11, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 13, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 13, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 15, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 6, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 9, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkH_contains_iff, gapPoint]⟩
      · simp only [gapInstance, List.mem_toFinset, gapVertSegList, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨gapPoint 10, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 1, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 11, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 6, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 6, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 3, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 9, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 7, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 7, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
        · exact ⟨gapPoint 5, Finset.mem_image_of_mem _ (by decide), by
            norm_num [mkV_contains_iff, gapPoint]⟩
    have hQval : gapInstance.setWeight Q = 10 := by
      rw [AxisParallelInstance.setWeight_eq]
      simp only [gapInstance, Finset.sum_const, nsmul_eq_mul, mul_one, Q]
      rw [Finset.card_image_of_injective _ gapPoint_injective]
      have hcard : idx.card = 10 := by decide
      exact_mod_cast hcard
    rw [← hQval]
    exact gapInstance.optCost_le_of_isHittingSet hQ
  · obtain ⟨Q, hQ, hQval⟩ := gapInstance.exists_optHittingSet
    rw [← hQval]
    let f : Fin 16 → ℕ := fun i => if gapPoint i ∈ Q then 1 else 0
    have hQsub : Q ⊆ gapInstance.points := (AxisParallelInstance.isHittingSet_iff _ _).mp hQ |>.1
    have hweight : gapInstance.setWeight Q = ((∑ i : Fin 16, f i : ℕ) : ℝ) := by
      have hQeq : Q = (Finset.univ.filter fun i : Fin 16 => gapPoint i ∈ Q).image gapPoint := by
        ext p
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hpQ
          have hpP := hQsub hpQ
          simp only [gapInstance, Finset.mem_image, Finset.mem_univ, true_and] at hpP
          obtain ⟨i, rfl⟩ := hpP
          exact ⟨i, hpQ, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact hi
      rw [AxisParallelInstance.setWeight_eq]
      simp only [gapInstance, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hQeq, Finset.card_image_of_injective _ gapPoint_injective, Finset.card_filter]
    rw [hweight]
    suffices h10 : 10 ≤ ∑ i : Fin 16, f i by exact_mod_cast h10
    have hedge_h (s : HorSeg) (hs : s ∈ gapInstance.horSegs) (i j : Fin 16)
        (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) :
        1 ≤ f i + f j := by
      rcases hit_hor_pair hQ s hs i j hiff with hi | hj
      · simp [f, hi]
      · simp [f, hj]
    have hedge_v (s : VertSeg) (hs : s ∈ gapInstance.vertSegs) (i j : Fin 16)
        (hiff : ∀ k : Fin 16, s.contains (gapPoint k) ↔ k = i ∨ k = j) :
        1 ≤ f i + f j := by
      rcases hit_vert_pair hQ s hs i j hiff with hi | hj
      · simp [f, hi]
      · simp [f, hj]
    have hle1 (i : Fin 16) : f i ≤ 1 := by dsimp only [f]; split_ifs <;> omega
    -- 5-cycle L = (0, 1, 8, 11, 10)
    have e01 : 1 ≤ f 0 + f 1 := hedge_h (mkH 3 0 1) (by simp [gapInstance, gapHorSegList]) 0 1
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e18 : 1 ≤ f 1 + f 8 := hedge_v (mkV 1 1 3) (by simp [gapInstance, gapVertSegList]) 1 8
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e811 : 1 ≤ f 8 + f 11 := hedge_v (mkV 1 0 1) (by simp [gapInstance, gapVertSegList]) 8 11
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e1011 : 1 ≤ f 10 + f 11 := hedge_h (mkH 0 0 1) (by simp [gapInstance, gapHorSegList])
      10 11 (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e010 : 1 ≤ f 0 + f 10 := hedge_v (mkV 0 0 3) (by simp [gapInstance, gapVertSegList]) 0 10
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    -- 6-cycle C = (2, 3, 9, 13, 12, 6)
    have e23 : 1 ≤ f 2 + f 3 := hedge_h (mkH 3 2 3) (by simp [gapInstance, gapHorSegList]) 2 3
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e39 : 1 ≤ f 3 + f 9 := hedge_v (mkV 3 1 3) (by simp [gapInstance, gapVertSegList]) 3 9
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e913 : 1 ≤ f 9 + f 13 := hedge_v (mkV 3 0 1) (by simp [gapInstance, gapVertSegList]) 9 13
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e1213 : 1 ≤ f 12 + f 13 := hedge_h (mkH 0 2 3) (by simp [gapInstance, gapHorSegList])
      12 13 (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e612 : 1 ≤ f 6 + f 12 := hedge_v (mkV 2 0 2) (by simp [gapInstance, gapVertSegList]) 6 12
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e26 : 1 ≤ f 2 + f 6 := hedge_v (mkV 2 2 3) (by simp [gapInstance, gapVertSegList]) 2 6
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    -- 5-cycle R = (4, 5, 15, 14, 7)
    have e45 : 1 ≤ f 4 + f 5 := hedge_h (mkH 3 4 5) (by simp [gapInstance, gapHorSegList]) 4 5
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e515 : 1 ≤ f 5 + f 15 := hedge_v (mkV 5 0 3) (by simp [gapInstance, gapVertSegList]) 5 15
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e1415 : 1 ≤ f 14 + f 15 := hedge_h (mkH 0 4 5) (by simp [gapInstance, gapHorSegList])
      14 15 (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e714 : 1 ≤ f 7 + f 14 := hedge_v (mkV 4 0 2) (by simp [gapInstance, gapVertSegList]) 7 14
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    have e47 : 1 ≤ f 4 + f 7 := hedge_v (mkV 4 2 3) (by simp [gapInstance, gapVertSegList]) 4 7
      (fun k => by fin_cases k <;> norm_num [mkV_contains_iff, gapPoint])
    -- Bridge edges between L, C, and R
    have e12 : 1 ≤ f 1 + f 2 := hedge_h (mkH 3 1 2) (by simp [gapInstance, gapHorSegList]) 1 2
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e89 : 1 ≤ f 8 + f 9 := hedge_h (mkH 1 1 3) (by simp [gapInstance, gapHorSegList]) 8 9
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e1112 : 1 ≤ f 11 + f 12 := hedge_h (mkH 0 1 2) (by simp [gapInstance, gapHorSegList])
      11 12 (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e34 : 1 ≤ f 3 + f 4 := hedge_h (mkH 3 3 4) (by simp [gapInstance, gapHorSegList]) 3 4
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e67 : 1 ≤ f 6 + f 7 := hedge_h (mkH 2 2 4) (by simp [gapInstance, gapHorSegList]) 6 7
      (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    have e1314 : 1 ≤ f 13 + f 14 := hedge_h (mkH 0 3 4) (by simp [gapInstance, gapHorSegList])
      13 14 (fun k => by fin_cases k <;> norm_num [mkH_contains_iff, gapPoint])
    -- Cycle lower bounds following main.tex:732-736
    have hL : 3 ≤ f 0 + f 1 + f 8 + f 11 + f 10 := by omega
    have hR : 3 ≤ f 4 + f 5 + f 15 + f 14 + f 7 := by omega
    have hC : 3 ≤ f 2 + f 3 + f 9 + f 13 + f 12 + f 6 := by omega
    rw [sum_fin16]
    by_cases hC4 : 4 ≤ f 2 + f 3 + f 9 + f 13 + f 12 + f 6
    · omega
    · have hC3 : f 2 + f 3 + f 9 + f 13 + f 12 + f 6 = 3 := by omega
      have h2 := hle1 2; have h3 := hle1 3; have h6 := hle1 6
      have h9 := hle1 9; have h12 := hle1 12; have h13 := hle1 13
      have halt : (f 2 = 0 ∧ f 9 = 0 ∧ f 12 = 0) ∨ (f 3 = 0 ∧ f 6 = 0 ∧ f 13 = 0) := by omega
      rcases halt with ⟨z2, z9, z12⟩ | ⟨z3, z6, z13⟩
      · have hL4 : 4 ≤ f 0 + f 1 + f 8 + f 11 + f 10 := by omega
        omega
      · have hR4 : 4 ≤ f 4 + f 5 + f 15 + f 14 + f 7 := by omega
        omega

/-- **Theorem `thm:gap` (`main.tex:711-715`)**: the instance of Figure 1 has integrality gap
exactly `5 / 4` for the natural LP relaxation. -/
theorem gapInstance_integrality_gap :
    gapInstance.optCost / gapInstance.lpOpt = 5 / 4 := by
  rw [gapInstance_opt_eq_ten, gapInstance_lpOpt_eq_eight]
  norm_num

/-- **Integrality Gap Theorem (`main.tex:195-200`)**: there exists an unweighted axis-parallel
hitting-set instance whose natural LP relaxation has integrality gap at least `5 / 4`. -/
theorem exists_integrality_gap_ge_five_fourths :
    ∃ inst : AxisParallelInstance,
      (∀ p ∈ inst.points, inst.weight p = 1) ∧
      0 < inst.lpOpt ∧
      5 / 4 ≤ inst.optCost / inst.lpOpt :=
  ⟨gapInstance, fun _ _ => rfl, by rw [gapInstance_lpOpt_eq_eight]; norm_num,
    by rw [gapInstance_integrality_gap]⟩

end Papers.arxiv_2605_14499
