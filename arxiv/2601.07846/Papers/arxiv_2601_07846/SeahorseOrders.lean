module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07846.PlanarWalk

import Mathlib.Analysis.Convex.Segment

/-!
# High-Order Seahorse Curves (Orders 1–5) and Order 10 Schematic

This module formalizes the Orders 1–5 recursive seahorse TikZ constructions (including Order 1
non-self-intersection, Order 3 overlap, and enclosed open unit squares in Orders 2–5) and the
Order 10 schematic grid from Section 8.3 of Campbell (2026), *Patterned Numbers: A Novel Number
Classification with Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07846.order1Set`–`Papers.arxiv_2601_07846.order5Set`: Orders 1–5 curves
  with inclusion chain `order1Set ⊆ order2Set ⊆ ... ⊆ order5Set` and compactness.
* `Papers.arxiv_2601_07846.order1Path`, `Papers.arxiv_2601_07846.continuousOn_order1Path`,
  `Papers.arxiv_2601_07846.image_order1Path`, `Papers.arxiv_2601_07846.injOn_order1Path`:
  unit-speed continuous injective parameterization of Order 1 (zero self-intersections).
* `Papers.arxiv_2601_07846.order3_self_inter`: branch-intersection points `(2, 0)` and `(2, 1)`
  in Order 3.
* `Papers.arxiv_2601_07846.order2Set_enclosed`–`Papers.arxiv_2601_07846.order5Set_enclosed`:
  exact enclosed open unit-square connected components in Orders 2–5.
* `Papers.arxiv_2601_07846.order10SchematicSet`,
  `Papers.arxiv_2601_07846.order10SchematicSet_subset_box`: `10 × 10` schematic motif grid and
  18 vertical/horizontal folding lines inside `[0, 19/4]²`.

## Source correspondence

* `main.tex:396-489` (Section 8.3): `order1Verts`, `order1Turns`, `order1Verts_eq`,
  `order1Set`, `isCompact_order1Set`, `order1Path`, `continuousOn_order1Path`, `image_order1Path`,
  `injOn_order1Path`, `order2Set`–`order5Set`, `order3_self_inter`, `order2Set_enclosed`–
  `order5Set_enclosed`.
* `main.tex:490-520` (Section 8.4): `order10MotifVerts`, `order10Grid`, `order10FoldCoord`,
  `order10FoldLines`, `order10SchematicSet`, `isCompact_order10SchematicSet`,
  `order10SchematicSet_subset_box`.
-/

public section

namespace Papers.arxiv_2601_07846

open Set

private lemma vec2_eq_of_coords {z : Plane} {a b : ℝ} (h0 : z 0 = a) (h1 : z 1 = b) :
    z = !₂[a, b] := by
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma vec2_add_vec2 (a b c d : ℝ) : !₂[a, b] + !₂[c, d] = !₂[a + c, b + d] := by
  ext i
  fin_cases i <;> simp

/-! ### 1. Orders 1–5 Seahorse Curves -/

/-- Order 1 seed motif vertices. -/
noncomputable def order1Verts : List Plane :=
  [!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 2]]

/-- Definitional unfolding of `order1Verts`. -/
theorem order1Verts_def :
    order1Verts = [!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 2]] := (rfl)

/-- Turn sequence generating `order1Verts`. -/
def order1Turns : List Turn :=
  [.L, .L, .R, .L]

/-- Definitional unfolding of `order1Turns`. -/
theorem order1Turns_def : order1Turns = [.L, .L, .R, .L] := (rfl)

/-- `order1Verts` equals `turtleVertices order1Turns`. -/
theorem order1Verts_eq : order1Verts = turtleVertices order1Turns := by
  rw [order1Verts, order1Turns, turtleVertices_def]
  simp only [List.scanl_cons, List.scanl_nil, List.map_cons, List.map_nil, turtleStep_apply,
    turnRot_L_apply, turnRot_R_apply, zero_add]
  have h0 : (0 : Plane) = !₂[0, 0] := vec2_eq_of_coords rfl rfl
  simp only [h0, vec2_add_vec2]
  norm_num

/-- Order 1 seed curve set. -/
noncomputable def order1Set : Set Plane :=
  polylineSet order1Verts

/-- Definitional unfolding of `order1Set`. -/
theorem order1Set_def : order1Set = polylineSet order1Verts := (rfl)

/-- Order 1 curve is compact. -/
theorem isCompact_order1Set : IsCompact order1Set :=
  isCompact_polylineSet order1Verts

private lemma mem_order1Set_iff (z : Plane) :
    z ∈ order1Set ↔
      (z 0 ∈ Set.Icc 0 1 ∧ z 1 = 0) ∨
      (z 0 = 1 ∧ z 1 ∈ Set.Icc 0 1) ∨
      (z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1) ∨
      (z 0 = 0 ∧ z 1 ∈ Set.Icc 1 2) := by
  rw [order1Set, order1Verts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[0, 0] !₂[1, 0] ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 = 0 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[1, 0] !₂[1, 1] ↔ z 0 = 1 ∧ z 1 ∈ Set.Icc 0 1 :=
    mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[1, 1] !₂[0, 1] ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e3 : z ∈ segment ℝ !₂[0, 1] !₂[0, 2] ↔ z 0 = 0 ∧ z 1 ∈ Set.Icc 1 2 :=
    mem_segment_vertical_iff (by norm_num)
  constructor
  · rintro (h | h | h | h | rfl)
    · exact Or.inl (e0.mp h)
    · exact Or.inr (Or.inl (e1.mp h))
    · exact Or.inr (Or.inr (Or.inl (e2.mp h)))
    · exact Or.inr (Or.inr (Or.inr (e3.mp h)))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by norm_num, by norm_num⟩))
  · rintro (h | h | h | h)
    · exact Or.inl (e0.mpr h)
    · exact Or.inr (Or.inl (e1.mpr h))
    · exact Or.inr (Or.inr (Or.inl (e2.mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3.mpr h))))

/-- Unit-speed continuous parameterization `[0, 4] → Plane` of `order1Set`. -/
noncomputable def order1Path (t : ℝ) : Plane :=
  if t ≤ 1 then !₂[t, 0]
  else if t ≤ 2 then !₂[1, t - 1]
  else if t ≤ 3 then !₂[3 - t, 1]
  else !₂[0, t - 2]

/-- Definitional unfolding of `order1Path`. -/
theorem order1Path_def (t : ℝ) :
    order1Path t =
      if t ≤ 1 then !₂[t, 0]
      else if t ≤ 2 then !₂[1, t - 1]
      else if t ≤ 3 then !₂[3 - t, 1]
      else !₂[0, t - 2] := (rfl)

private lemma order1Path_Icc_0_1 {t : ℝ} (ht : t ≤ 1) : order1Path t = !₂[t, 0] := by
  rw [order1Path]
  by_cases h1 : t ≤ 1
  · simp [h1]
  · exact absurd ht h1

private lemma order1Path_Icc_1_2 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    order1Path t = !₂[1, t - 1] := by
  rw [order1Path]
  by_cases h1 : t ≤ 1
  · have heq : t = 1 := le_antisymm h1 ht1
    subst heq; simp
  · simp [h1, ht2]

private lemma order1Path_Icc_2_3 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    order1Path t = !₂[3 - t, 1] := by
  rw [order1Path]
  by_cases h1 : t ≤ 1
  · linarith
  · by_cases h2 : t ≤ 2
    · have heq : t = 2 := le_antisymm h2 ht2
      subst heq; simp [h1]; norm_num
    · simp [h1, h2, ht3]

private lemma order1Path_Icc_3_4 {t : ℝ} (ht3 : 3 ≤ t) : order1Path t = !₂[0, t - 2] := by
  rw [order1Path]
  by_cases h1 : t ≤ 1
  · linarith
  · by_cases h2 : t ≤ 2
    · linarith
    · by_cases h3 : t ≤ 3
      · have heq : t = 3 := le_antisymm h3 ht3
        subst heq; simp [h1, h2]; norm_num
      · simp [h1, h2, h3]

/-- `order1Path` is continuous on `[0, 4]`. -/
theorem continuousOn_order1Path : ContinuousOn order1Path (Set.Icc 0 4) := by
  have h01 : ContinuousOn order1Path (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ t • !₂[1, 0]) ?_ fun t ht ↦ ?_
    · exact (continuous_id.smul continuous_const).continuousOn
    · rw [order1Path_Icc_0_1 ht.2]
      ext i; fin_cases i <;> simp
  have h12 : ContinuousOn order1Path (Set.Icc 1 2) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ !₂[1, 0] + (t - 1) • !₂[0, 1]) ?_ fun t ht ↦ ?_
    · exact (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).continuousOn
    · rw [order1Path_Icc_1_2 ht.1 ht.2]
      ext i; fin_cases i <;> simp
  have h23 : ContinuousOn order1Path (Set.Icc 2 3) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ !₂[0, 1] + (3 - t) • !₂[1, 0]) ?_ fun t ht ↦ ?_
    · exact (continuous_const.add ((continuous_const.sub continuous_id).smul
        continuous_const)).continuousOn
    · rw [order1Path_Icc_2_3 ht.1 ht.2]
      ext i; fin_cases i <;> simp
  have h34 : ContinuousOn order1Path (Set.Icc 3 4) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ (t - 2) • !₂[0, 1]) ?_ fun t ht ↦ ?_
    · exact ((continuous_id.sub continuous_const).smul continuous_const).continuousOn
    · rw [order1Path_Icc_3_4 ht.1]
      ext i; fin_cases i <;> simp
  have hU : Set.Icc (0 : ℝ) 4 =
      Set.Icc 0 1 ∪ (Set.Icc 1 2 ∪ (Set.Icc 2 3 ∪ Set.Icc 3 4)) := by
    ext t; simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · intro ⟨h0, h4⟩
      by_cases h1 : t ≤ 1
      · exact Or.inl ⟨h0, h1⟩
      · by_cases h2 : t ≤ 2
        · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
        · by_cases h3 : t ≤ 3
          · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge h2, h3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_ge h3, h4⟩))
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h4⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hU]
  exact h01.union_of_isClosed (h12.union_of_isClosed (h23.union_of_isClosed h34 isClosed_Icc
    isClosed_Icc) isClosed_Icc (isClosed_Icc.union isClosed_Icc)) isClosed_Icc
    (isClosed_Icc.union (isClosed_Icc.union isClosed_Icc))

/-- Image of `[0, 4]` under `order1Path` equals `order1Set`. -/
theorem image_order1Path : order1Path '' Set.Icc 0 4 = order1Set := by
  ext z
  rw [Set.mem_image, mem_order1Set_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht4⟩, rfl⟩
    by_cases h1 : t ≤ 1
    · rw [order1Path_Icc_0_1 h1]
      exact Or.inl ⟨⟨ht0, h1⟩, rfl⟩
    · by_cases h2 : t ≤ 2
      · rw [order1Path_Icc_1_2 (le_of_not_ge h1) h2]
        refine Or.inr (Or.inl ⟨rfl, ⟨?_, ?_⟩⟩) <;> simp <;> linarith
      · by_cases h3 : t ≤ 3
        · rw [order1Path_Icc_2_3 (le_of_not_ge h2) h3]
          refine Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_⟩, rfl⟩)) <;> simp <;> linarith
        · rw [order1Path_Icc_3_4 (le_of_not_ge h3)]
          refine Or.inr (Or.inr (Or.inr ⟨rfl, ⟨?_, ?_⟩⟩)) <;> simp <;> linarith
  · rintro (⟨⟨h0, h1⟩, hy⟩ | ⟨hx, ⟨h0, h1⟩⟩ | ⟨⟨h0, h1⟩, hy⟩ | ⟨hx, ⟨h0, h1⟩⟩)
    · refine ⟨z 0, ⟨h0, by linarith⟩, ?_⟩
      rw [order1Path_Icc_0_1 h1]
      exact (vec2_eq_of_coords rfl hy).symm
    · refine ⟨z 1 + 1, ⟨by linarith, by linarith⟩, ?_⟩
      rw [order1Path_Icc_1_2 (by linarith) (by linarith)]
      exact (vec2_eq_of_coords hx (by ring)).symm
    · refine ⟨3 - z 0, ⟨by linarith, by linarith⟩, ?_⟩
      rw [order1Path_Icc_2_3 (by linarith) (by linarith)]
      exact (vec2_eq_of_coords (by ring) hy).symm
    · refine ⟨z 1 + 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [order1Path_Icc_3_4 (by linarith)]
      exact (vec2_eq_of_coords hx (by ring)).symm

/-- Order 1 has no self-intersections: `order1Path` is injective on `[0, 4]`. -/
theorem injOn_order1Path : Set.InjOn order1Path (Set.Icc 0 4) := by
  intro s hs t ht heq
  have h0 : (order1Path s) 0 = (order1Path t) 0 := congrArg (fun q : Plane ↦ q 0) heq
  have h1 : (order1Path s) 1 = (order1Path t) 1 := congrArg (fun q : Plane ↦ q 1) heq
  rw [order1Path, order1Path] at h0 h1
  split_ifs at h0 h1 with hs1 ht1 ht2 ht3 hs2 ht1' ht2' ht3' hs3 ht1'' ht2'' ht3''
    ht1''' ht2''' ht3'''
  all_goals
    first
    | exact by change s = t at h0; exact h0
    | exact by change 1 = t at h0; change s - 1 = 0 at h1; linarith
    | exact by change 3 - s = t at h0; change 1 = 0 at h1; linarith
    | exact by change 0 = t at h0; change s - 2 = 0 at h1; linarith
    | exact by change s = 1 at h0; change 0 = t - 1 at h1; linarith
    | exact by change s - 1 = t - 1 at h1; linarith
    | exact by change 1 = 3 - t at h0; change s - 1 = 1 at h1; linarith
    | exact by change 1 = 0 at h0; linarith
    | exact by change s = 3 - t at h0; change 0 = 1 at h1; linarith
    | exact by change 3 - s = 1 at h0; change 1 = t - 1 at h1; linarith
    | exact by change 3 - s = 3 - t at h0; linarith
    | exact by change 3 - s = 0 at h0; change 1 = t - 2 at h1; linarith
    | exact by change s = 0 at h0; change 0 = t - 2 at h1; linarith
    | exact by change 0 = 1 at h0; linarith
    | exact by change 0 = 3 - t at h0; change s - 2 = 1 at h1; linarith
    | exact by change s - 2 = t - 2 at h1; linarith

/-- Second branch added in Order 2. -/
noncomputable def order2BranchVerts : List Plane :=
  [!₂[1, 1], !₂[2, 1], !₂[2, 0], !₂[1, 0]]

/-- Definitional unfolding of `order2BranchVerts`. -/
theorem order2BranchVerts_def :
    order2BranchVerts = [!₂[1, 1], !₂[2, 1], !₂[2, 0], !₂[1, 0]] := (rfl)

/-- Order 2 curve set. -/
noncomputable def order2Set : Set Plane :=
  order1Set ∪ polylineSet order2BranchVerts

/-- Definitional unfolding of `order2Set`. -/
theorem order2Set_def : order2Set = order1Set ∪ polylineSet order2BranchVerts := (rfl)

/-- `order1Set ⊆ order2Set`. -/
theorem order1Set_subset_order2Set : order1Set ⊆ order2Set :=
  subset_union_left

/-- `order2Set` is compact. -/
theorem isCompact_order2Set : IsCompact order2Set :=
  isCompact_order1Set.union (isCompact_polylineSet order2BranchVerts)

/-- Third branch added in Order 3. -/
noncomputable def order3BranchVerts : List Plane :=
  [!₂[2, 0], !₂[3, 0], !₂[3, 1], !₂[2, 1]]

/-- Definitional unfolding of `order3BranchVerts`. -/
theorem order3BranchVerts_def :
    order3BranchVerts = [!₂[2, 0], !₂[3, 0], !₂[3, 1], !₂[2, 1]] := (rfl)

/-- Order 3 curve set. -/
noncomputable def order3Set : Set Plane :=
  order2Set ∪ polylineSet order3BranchVerts

/-- Definitional unfolding of `order3Set`. -/
theorem order3Set_def : order3Set = order2Set ∪ polylineSet order3BranchVerts := (rfl)

/-- `order2Set ⊆ order3Set`. -/
theorem order2Set_subset_order3Set : order2Set ⊆ order3Set :=
  subset_union_left

/-- `order3Set` is compact. -/
theorem isCompact_order3Set : IsCompact order3Set :=
  isCompact_order2Set.union (isCompact_polylineSet order3BranchVerts)

/-- Self-intersection motif in Order 3: branch 3 intersects `order2Set` at both `(2, 0)` and
`(2, 1)`. -/
theorem order3_self_inter :
    !₂[2, 0] ∈ order2Set ∩ polylineSet order3BranchVerts ∧
      !₂[2, 1] ∈ order2Set ∩ polylineSet order3BranchVerts := by
  refine ⟨⟨Or.inr (mem_polylineSet_of_mem ?_), mem_polylineSet_of_mem ?_⟩,
    ⟨Or.inr (mem_polylineSet_of_mem ?_), mem_polylineSet_of_mem ?_⟩⟩ <;>
    simp [order2BranchVerts, order3BranchVerts]

/-- Fourth branch added in Order 4. -/
noncomputable def order4BranchVerts : List Plane :=
  [!₂[1, 0], !₂[1, -1], !₂[2, -1], !₂[2, 0]]

/-- Definitional unfolding of `order4BranchVerts`. -/
theorem order4BranchVerts_def :
    order4BranchVerts = [!₂[1, 0], !₂[1, -1], !₂[2, -1], !₂[2, 0]] := (rfl)

/-- Order 4 curve set. -/
noncomputable def order4Set : Set Plane :=
  order3Set ∪ polylineSet order4BranchVerts

/-- Definitional unfolding of `order4Set`. -/
theorem order4Set_def : order4Set = order3Set ∪ polylineSet order4BranchVerts := (rfl)

/-- `order3Set ⊆ order4Set`. -/
theorem order3Set_subset_order4Set : order3Set ⊆ order4Set :=
  subset_union_left

/-- `order4Set` is compact. -/
theorem isCompact_order4Set : IsCompact order4Set :=
  isCompact_order3Set.union (isCompact_polylineSet order4BranchVerts)

/-- Fifth branch added in Order 5. -/
noncomputable def order5BranchVerts : List Plane :=
  [!₂[2, -1], !₂[3, -1], !₂[3, 0]]

/-- Definitional unfolding of `order5BranchVerts`. -/
theorem order5BranchVerts_def :
    order5BranchVerts = [!₂[2, -1], !₂[3, -1], !₂[3, 0]] := (rfl)

/-- Order 5 curve set. -/
noncomputable def order5Set : Set Plane :=
  order4Set ∪ polylineSet order5BranchVerts

/-- Definitional unfolding of `order5Set`. -/
theorem order5Set_def : order5Set = order4Set ∪ polylineSet order5BranchVerts := (rfl)

/-- `order4Set ⊆ order5Set`. -/
theorem order4Set_subset_order5Set : order4Set ⊆ order5Set :=
  subset_union_left

/-- `order5Set` is compact. -/
theorem isCompact_order5Set : IsCompact order5Set :=
  isCompact_order4Set.union (isCompact_polylineSet order5BranchVerts)

private lemma mem_order2Branch_iff (z : Plane) :
    z ∈ polylineSet order2BranchVerts ↔
      (z 0 ∈ Set.Icc 1 2 ∧ z 1 = 1) ∨
      (z 0 = 2 ∧ z 1 ∈ Set.Icc 0 1) ∨
      (z 0 ∈ Set.Icc 1 2 ∧ z 1 = 0) := by
  rw [order2BranchVerts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[1, 1] !₂[2, 1] ↔ z 0 ∈ Set.Icc 1 2 ∧ z 1 = 1 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[2, 1] !₂[2, 0] ↔ z 0 = 2 ∧ z 1 ∈ Set.Icc 0 1 := by
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[2, 0] !₂[1, 0] ↔ z 0 ∈ Set.Icc 1 2 ∧ z 1 = 0 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have hlast : z = !₂[1, 0] → z 0 ∈ Set.Icc 1 2 ∧ z 1 = 0 := by rintro rfl; simp
  simp only [e0, e1, e2]
  tauto

private lemma mem_order3Branch_iff (z : Plane) :
    z ∈ polylineSet order3BranchVerts ↔
      (z 0 ∈ Set.Icc 2 3 ∧ z 1 = 0) ∨
      (z 0 = 3 ∧ z 1 ∈ Set.Icc 0 1) ∨
      (z 0 ∈ Set.Icc 2 3 ∧ z 1 = 1) := by
  rw [order3BranchVerts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[2, 0] !₂[3, 0] ↔ z 0 ∈ Set.Icc 2 3 ∧ z 1 = 0 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[3, 0] !₂[3, 1] ↔ z 0 = 3 ∧ z 1 ∈ Set.Icc 0 1 :=
    mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[3, 1] !₂[2, 1] ↔ z 0 ∈ Set.Icc 2 3 ∧ z 1 = 1 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have hlast : z = !₂[2, 1] → z 0 ∈ Set.Icc 2 3 ∧ z 1 = 1 := by rintro rfl; simp; norm_num
  simp only [e0, e1, e2]
  tauto

private lemma mem_order4Branch_iff (z : Plane) :
    z ∈ polylineSet order4BranchVerts ↔
      (z 0 = 1 ∧ z 1 ∈ Set.Icc (-1) 0) ∨
      (z 0 ∈ Set.Icc 1 2 ∧ z 1 = -1) ∨
      (z 0 = 2 ∧ z 1 ∈ Set.Icc (-1) 0) := by
  rw [order4BranchVerts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[1, 0] !₂[1, -1] ↔ z 0 = 1 ∧ z 1 ∈ Set.Icc (-1) 0 := by
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[1, -1] !₂[2, -1] ↔ z 0 ∈ Set.Icc 1 2 ∧ z 1 = -1 :=
    mem_segment_horizontal_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[2, -1] !₂[2, 0] ↔ z 0 = 2 ∧ z 1 ∈ Set.Icc (-1) 0 :=
    mem_segment_vertical_iff (by norm_num)
  have hlast : z = !₂[2, 0] → z 0 = 2 ∧ z 1 ∈ Set.Icc (-1) 0 := by rintro rfl; simp
  simp only [e0, e1, e2]
  tauto

private lemma mem_order5Branch_iff (z : Plane) :
    z ∈ polylineSet order5BranchVerts ↔
      (z 0 ∈ Set.Icc 2 3 ∧ z 1 = -1) ∨
      (z 0 = 3 ∧ z 1 ∈ Set.Icc (-1) 0) := by
  rw [order5BranchVerts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[2, -1] !₂[3, -1] ↔ z 0 ∈ Set.Icc 2 3 ∧ z 1 = -1 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[3, -1] !₂[3, 0] ↔ z 0 = 3 ∧ z 1 ∈ Set.Icc (-1) 0 :=
    mem_segment_vertical_iff (by norm_num)
  have hlast : z = !₂[3, 0] → z 0 = 3 ∧ z 1 ∈ Set.Icc (-1) 0 := by rintro rfl; simp
  simp only [e0, e1]
  tauto

private lemma mem_order5Set_iff (z : Plane) :
    z ∈ order5Set ↔
      z ∈ order1Set ∨ z ∈ polylineSet order2BranchVerts ∨ z ∈ polylineSet order3BranchVerts ∨
        z ∈ polylineSet order4BranchVerts ∨ z ∈ polylineSet order5BranchVerts := by
  simp only [order5Set, order4Set, order3Set, order2Set, mem_union]
  tauto

private lemma unitSquare_disjoint_order5 (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ = 1 ∧ x₂ = 2 ∨ x₁ = 2 ∧ x₂ = 3) (hy : y₁ = 0 ∧ y₂ = 1 ∨ y₁ = -1 ∧ y₂ = 0) :
    rectIoo x₁ x₂ y₁ y₂ ⊆ order5Setᶜ := by
  intro z hz hmem
  rw [mem_rectIoo] at hz
  rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rw [mem_order5Set_iff, mem_order1Set_iff, mem_order2Branch_iff, mem_order3Branch_iff,
    mem_order4Branch_iff, mem_order5Branch_iff] at hmem
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases hmem with (⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩) |
      (⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩) |
      (⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩) <;> linarith)

private lemma square_12_01_boundary_order2 (p : Plane) :
    (p 0 ∈ Set.Icc 1 2 ∧ p 1 = 0 → p ∈ order2Set) ∧
    (p 0 ∈ Set.Icc 1 2 ∧ p 1 = 1 → p ∈ order2Set) ∧
    (p 0 = 1 ∧ p 1 ∈ Set.Icc 0 1 → p ∈ order2Set) ∧
    (p 0 = 2 ∧ p 1 ∈ Set.Icc 0 1 → p ∈ order2Set) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order2Branch_iff p).mpr (Or.inr (Or.inr ⟨hx, hy⟩)))
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order2Branch_iff p).mpr (Or.inl ⟨hx, hy⟩))
  · rintro ⟨hx, hy⟩; exact Or.inl ((mem_order1Set_iff p).mpr (Or.inr (Or.inl ⟨hx, hy⟩)))
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order2Branch_iff p).mpr (Or.inr (Or.inl ⟨hx, hy⟩)))

private lemma square_23_01_boundary_order3 (p : Plane) :
    (p 0 ∈ Set.Icc 2 3 ∧ p 1 = 0 → p ∈ order3Set) ∧
    (p 0 ∈ Set.Icc 2 3 ∧ p 1 = 1 → p ∈ order3Set) ∧
    (p 0 = 2 ∧ p 1 ∈ Set.Icc 0 1 → p ∈ order3Set) ∧
    (p 0 = 3 ∧ p 1 ∈ Set.Icc 0 1 → p ∈ order3Set) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order3Branch_iff p).mpr (Or.inl ⟨hx, hy⟩))
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order3Branch_iff p).mpr (Or.inr (Or.inr ⟨hx, hy⟩)))
  · rintro ⟨hx, hy⟩
    exact order2Set_subset_order3Set ((square_12_01_boundary_order2 p).2.2.2 ⟨hx, hy⟩)
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order3Branch_iff p).mpr (Or.inr (Or.inl ⟨hx, hy⟩)))

private lemma square_12_neg10_boundary_order4 (p : Plane) :
    (p 0 ∈ Set.Icc 1 2 ∧ p 1 = -1 → p ∈ order4Set) ∧
    (p 0 ∈ Set.Icc 1 2 ∧ p 1 = 0 → p ∈ order4Set) ∧
    (p 0 = 1 ∧ p 1 ∈ Set.Icc (-1) 0 → p ∈ order4Set) ∧
    (p 0 = 2 ∧ p 1 ∈ Set.Icc (-1) 0 → p ∈ order4Set) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order4Branch_iff p).mpr (Or.inr (Or.inl ⟨hx, hy⟩)))
  · rintro ⟨hx, hy⟩
    exact order2Set_subset_order3Set.trans order3Set_subset_order4Set
      ((square_12_01_boundary_order2 p).1 ⟨hx, hy⟩)
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order4Branch_iff p).mpr (Or.inl ⟨hx, hy⟩))
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order4Branch_iff p).mpr (Or.inr (Or.inr ⟨hx, hy⟩)))

private lemma square_23_neg10_boundary_order5 (p : Plane) :
    (p 0 ∈ Set.Icc 2 3 ∧ p 1 = -1 → p ∈ order5Set) ∧
    (p 0 ∈ Set.Icc 2 3 ∧ p 1 = 0 → p ∈ order5Set) ∧
    (p 0 = 2 ∧ p 1 ∈ Set.Icc (-1) 0 → p ∈ order5Set) ∧
    (p 0 = 3 ∧ p 1 ∈ Set.Icc (-1) 0 → p ∈ order5Set) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order5Branch_iff p).mpr (Or.inl ⟨hx, hy⟩))
  · rintro ⟨hx, hy⟩
    exact order3Set_subset_order4Set.trans order4Set_subset_order5Set
      ((square_23_01_boundary_order3 p).1 ⟨hx, hy⟩)
  · rintro ⟨hx, hy⟩
    exact order4Set_subset_order5Set ((square_12_neg10_boundary_order4 p).2.2.2 ⟨hx, hy⟩)
  · rintro ⟨hx, hy⟩; exact Or.inr ((mem_order5Branch_iff p).mpr (Or.inr ⟨hx, hy⟩))

/-- Order 2 encloses the open unit square `(1, 2) × (0, 1)`. -/
theorem order2Set_enclosed :
    connectedComponentIn order2Setᶜ !₂[3 / 2, 1 / 2] = rectIoo 1 2 0 1 := by
  have hdisj : rectIoo 1 2 0 1 ⊆ order2Setᶜ :=
    (unitSquare_disjoint_order5 1 2 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans
      (compl_subset_compl.mpr (order2Set_subset_order3Set.trans
        (order3Set_subset_order4Set.trans order4Set_subset_order5Set)))
  exact connectedComponentIn_compl_rectIoo hdisj
    (fun p hx hy ↦ (square_12_01_boundary_order2 p).1 ⟨hx, hy⟩)
    (fun p hx hy ↦ (square_12_01_boundary_order2 p).2.1 ⟨hx, hy⟩)
    (fun p hx hy ↦ (square_12_01_boundary_order2 p).2.2.1 ⟨hx, hy⟩)
    (fun p hx hy ↦ (square_12_01_boundary_order2 p).2.2.2 ⟨hx, hy⟩)
    (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)

/-- Order 3 encloses two disjoint open unit squares `(1, 2) × (0, 1)` and `(2, 3) × (0, 1)`. -/
theorem order3Set_enclosed :
    connectedComponentIn order3Setᶜ !₂[3 / 2, 1 / 2] = rectIoo 1 2 0 1 ∧
      connectedComponentIn order3Setᶜ !₂[5 / 2, 1 / 2] = rectIoo 2 3 0 1 := by
  have h35 : order3Set ⊆ order5Set := order3Set_subset_order4Set.trans order4Set_subset_order5Set
  refine ⟨connectedComponentIn_compl_rectIoo
      ((unitSquare_disjoint_order5 1 2 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans
        (compl_subset_compl.mpr h35))
      (fun p hx hy ↦ order2Set_subset_order3Set ((square_12_01_boundary_order2 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order2Set_subset_order3Set ((square_12_01_boundary_order2 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order2Set_subset_order3Set
        ((square_12_01_boundary_order2 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order2Set_subset_order3Set
        ((square_12_01_boundary_order2 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      ((unitSquare_disjoint_order5 2 3 0 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans
        (compl_subset_compl.mpr h35))
      (fun p hx hy ↦ (square_23_01_boundary_order3 p).1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_01_boundary_order3 p).2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_01_boundary_order3 p).2.2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_01_boundary_order3 p).2.2.2 ⟨hx, hy⟩)
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)⟩

/-- Order 4 encloses three unit squares: `(1,2)×(0,1)`, `(2,3)×(0,1)`, and `(1,2)×(-1,0)`. -/
theorem order4Set_enclosed :
    connectedComponentIn order4Setᶜ !₂[3 / 2, 1 / 2] = rectIoo 1 2 0 1 ∧
      connectedComponentIn order4Setᶜ !₂[5 / 2, 1 / 2] = rectIoo 2 3 0 1 ∧
      connectedComponentIn order4Setᶜ !₂[3 / 2, -1 / 2] = rectIoo 1 2 (-1) 0 := by
  have h24 : order2Set ⊆ order4Set := order2Set_subset_order3Set.trans order3Set_subset_order4Set
  refine ⟨connectedComponentIn_compl_rectIoo
      ((unitSquare_disjoint_order5 1 2 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans
        (compl_subset_compl.mpr order4Set_subset_order5Set))
      (fun p hx hy ↦ h24 ((square_12_01_boundary_order2 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h24 ((square_12_01_boundary_order2 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h24 ((square_12_01_boundary_order2 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h24 ((square_12_01_boundary_order2 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      ((unitSquare_disjoint_order5 2 3 0 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).trans
        (compl_subset_compl.mpr order4Set_subset_order5Set))
      (fun p hx hy ↦ order3Set_subset_order4Set ((square_23_01_boundary_order3 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order3Set_subset_order4Set ((square_23_01_boundary_order3 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order3Set_subset_order4Set
        ((square_23_01_boundary_order3 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order3Set_subset_order4Set
        ((square_23_01_boundary_order3 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      ((unitSquare_disjoint_order5 1 2 (-1) 0 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).trans
        (compl_subset_compl.mpr order4Set_subset_order5Set))
      (fun p hx hy ↦ (square_12_neg10_boundary_order4 p).1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_12_neg10_boundary_order4 p).2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_12_neg10_boundary_order4 p).2.2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_12_neg10_boundary_order4 p).2.2.2 ⟨hx, hy⟩)
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)⟩

/-- Order 5 encloses all four unit squares `(1,2)×(0,1)`, `(2,3)×(0,1)`, `(1,2)×(-1,0)`, and
`(2,3)×(-1,0)`. -/
theorem order5Set_enclosed :
    connectedComponentIn order5Setᶜ !₂[3 / 2, 1 / 2] = rectIoo 1 2 0 1 ∧
      connectedComponentIn order5Setᶜ !₂[5 / 2, 1 / 2] = rectIoo 2 3 0 1 ∧
      connectedComponentIn order5Setᶜ !₂[3 / 2, -1 / 2] = rectIoo 1 2 (-1) 0 ∧
      connectedComponentIn order5Setᶜ !₂[5 / 2, -1 / 2] = rectIoo 2 3 (-1) 0 := by
  have h25 : order2Set ⊆ order5Set :=
    order2Set_subset_order3Set.trans (order3Set_subset_order4Set.trans order4Set_subset_order5Set)
  have h35 : order3Set ⊆ order5Set := order3Set_subset_order4Set.trans order4Set_subset_order5Set
  refine ⟨connectedComponentIn_compl_rectIoo
      (unitSquare_disjoint_order5 1 2 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fun p hx hy ↦ h25 ((square_12_01_boundary_order2 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h25 ((square_12_01_boundary_order2 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h25 ((square_12_01_boundary_order2 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h25 ((square_12_01_boundary_order2 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      (unitSquare_disjoint_order5 2 3 0 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fun p hx hy ↦ h35 ((square_23_01_boundary_order3 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h35 ((square_23_01_boundary_order3 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h35 ((square_23_01_boundary_order3 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ h35 ((square_23_01_boundary_order3 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      (unitSquare_disjoint_order5 1 2 (-1) 0 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      (fun p hx hy ↦ order4Set_subset_order5Set ((square_12_neg10_boundary_order4 p).1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order4Set_subset_order5Set
        ((square_12_neg10_boundary_order4 p).2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order4Set_subset_order5Set
        ((square_12_neg10_boundary_order4 p).2.2.1 ⟨hx, hy⟩))
      (fun p hx hy ↦ order4Set_subset_order5Set
        ((square_12_neg10_boundary_order4 p).2.2.2 ⟨hx, hy⟩))
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
    connectedComponentIn_compl_rectIoo
      (unitSquare_disjoint_order5 2 3 (-1) 0 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      (fun p hx hy ↦ (square_23_neg10_boundary_order5 p).1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_neg10_boundary_order5 p).2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_neg10_boundary_order5 p).2.2.1 ⟨hx, hy⟩)
      (fun p hx hy ↦ (square_23_neg10_boundary_order5 p).2.2.2 ⟨hx, hy⟩)
      (mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)⟩

/-! ### 2. Order 10 Schematic -/

/-- Vertices of the `(i, j)`-th base motif in the Order 10 schematic grid. -/
noncomputable def order10MotifVerts (i j : Fin 10) : List Plane :=
  let x : ℝ := (i : ℕ) * (1 / 2 : ℝ)
  let y : ℝ := (j : ℕ) * (1 / 2 : ℝ)
  [!₂[x, y], !₂[x + 1 / 4, y], !₂[x + 1 / 4, y + 1 / 4], !₂[x, y + 1 / 4]]

/-- Definitional unfolding of `order10MotifVerts`. -/
theorem order10MotifVerts_def (i j : Fin 10) :
    order10MotifVerts i j =
      let x : ℝ := (i : ℕ) * (1 / 2 : ℝ)
      let y : ℝ := (j : ℕ) * (1 / 2 : ℝ)
      [!₂[x, y], !₂[x + 1 / 4, y], !₂[x + 1 / 4, y + 1 / 4], !₂[x, y + 1 / 4]] := (rfl)

/-- The `10 × 10` grid of base motifs in the Order 10 schematic. -/
noncomputable def order10Grid : Set Plane :=
  ⋃ i : Fin 10, ⋃ j : Fin 10, polylineSet (order10MotifVerts i j)

/-- Definitional unfolding of `order10Grid`. -/
theorem order10Grid_def :
    order10Grid = ⋃ i : Fin 10, ⋃ j : Fin 10, polylineSet (order10MotifVerts i j) := (rfl)

/-- Coordinate `0.25 * (k + 1)` of the `k`-th recursive folding grid line. -/
noncomputable def order10FoldCoord (k : Fin 18) : ℝ :=
  ((k : ℕ) + 1 : ℝ) / 4

/-- Definitional unfolding of `order10FoldCoord`. -/
theorem order10FoldCoord_def (k : Fin 18) :
    order10FoldCoord k = ((k : ℕ) + 1 : ℝ) / 4 := (rfl)

/-- Union of the `18` horizontal and `18` vertical recursive folding lines. -/
noncomputable def order10FoldLines : Set Plane :=
  ⋃ k : Fin 18,
    segment ℝ !₂[order10FoldCoord k, 0] !₂[order10FoldCoord k, 9 / 2] ∪
      segment ℝ !₂[0, order10FoldCoord k] !₂[9 / 2, order10FoldCoord k]

/-- Definitional unfolding of `order10FoldLines`. -/
theorem order10FoldLines_def :
    order10FoldLines =
      ⋃ k : Fin 18,
        segment ℝ !₂[order10FoldCoord k, 0] !₂[order10FoldCoord k, 9 / 2] ∪
          segment ℝ !₂[0, order10FoldCoord k] !₂[9 / 2, order10FoldCoord k] := (rfl)

/-- Complete Order 10 schematic figure combining `order10Grid` and `order10FoldLines`. -/
noncomputable def order10SchematicSet : Set Plane :=
  order10Grid ∪ order10FoldLines

/-- Definitional unfolding of `order10SchematicSet`. -/
theorem order10SchematicSet_def : order10SchematicSet = order10Grid ∪ order10FoldLines := (rfl)

/-- `order10SchematicSet` is compact. -/
theorem isCompact_order10SchematicSet : IsCompact order10SchematicSet := by
  have hgrid : IsCompact order10Grid :=
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ isCompact_polylineSet _
  have hlines : IsCompact order10FoldLines :=
    isCompact_iUnion fun k ↦
      (isCompact_segment_plane _ _).union (isCompact_segment_plane _ _)
  exact hgrid.union hlines

/-- The Order 10 schematic figure fits inside `[0, 19 / 4] × [0, 19 / 4]`. -/
theorem order10SchematicSet_subset_box :
    order10SchematicSet ⊆ rectIcc 0 (19 / 4) 0 (19 / 4) := by
  rintro z (hz | hz)
  · rw [order10Grid, Set.mem_iUnion] at hz
    obtain ⟨i, hz⟩ := hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨j, hz⟩ := hz
    have hi : (i : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have hj : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    let x : ℝ := (i : ℕ) * (1 / 2 : ℝ)
    let y : ℝ := (j : ℕ) * (1 / 2 : ℝ)
    have hx_le : x + 1 / 4 ≤ 19 / 4 := by dsimp only [x]; linarith
    have hy_le : y + 1 / 4 ≤ 19 / 4 := by dsimp only [y]; linarith
    have hx0 : 0 ≤ x := by dsimp only [x]; linarith
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    rw [order10MotifVerts] at hz
    simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff] at hz
    rw [mem_rectIcc]
    rcases hz with h | h | h | rfl
    · obtain ⟨⟨hxa, hxb⟩, hyeq⟩ := (mem_segment_horizontal_iff (by linarith)).mp h
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · obtain ⟨hxeq, ⟨hya, hyb⟩⟩ := (mem_segment_vertical_iff (by linarith)).mp h
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [segment_symm] at h
      obtain ⟨⟨hxa, hxb⟩, hyeq⟩ := (mem_segment_horizontal_iff (by linarith)).mp h
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have hz0 : (!₂[x, y + 1 / 4] : Plane) 0 = x := rfl
      have hz1 : (!₂[x, y + 1 / 4] : Plane) 1 = y + 1 / 4 := rfl
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [order10FoldLines, Set.mem_iUnion] at hz
    obtain ⟨k, hseg | hseg⟩ := hz
    · have hk18 : (k : ℝ) ≤ 17 := by exact_mod_cast Nat.lt_succ_iff.mp k.2
      have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have hc0 : 0 ≤ order10FoldCoord k := by rw [order10FoldCoord]; linarith
      have hc9 : order10FoldCoord k ≤ 19 / 4 := by rw [order10FoldCoord]; linarith
      obtain ⟨hxeq, ⟨hya, hyb⟩⟩ := (mem_segment_vertical_iff (by norm_num)).mp hseg
      exact mem_rectIcc.mpr ⟨⟨by linarith, by linarith⟩, ⟨hya, by linarith⟩⟩
    · have hk18 : (k : ℝ) ≤ 17 := by exact_mod_cast Nat.lt_succ_iff.mp k.2
      have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have hc0 : 0 ≤ order10FoldCoord k := by rw [order10FoldCoord]; linarith
      have hc9 : order10FoldCoord k ≤ 19 / 4 := by rw [order10FoldCoord]; linarith
      obtain ⟨⟨hxa, hxb⟩, hyeq⟩ := (mem_segment_horizontal_iff (by norm_num)).mp hseg
      exact mem_rectIcc.mpr ⟨⟨hxa, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2601_07846
