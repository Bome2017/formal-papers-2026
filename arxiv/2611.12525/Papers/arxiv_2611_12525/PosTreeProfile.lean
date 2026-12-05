/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.PosTreeCode

/-!
# Weight and Edge-Count Preservation for `posTreeCodeEquiv`

This file establishes that `posTreeCodeEquiv` maps `posExcLaw` to the multiplicative node weight
`posCodeWeight`, maps `(zeroLabelCount, edgeCount 1 1, edgeCount 1 2, edgeCount 2 1)` to
`codeEdgeProfile`, and satisfies `numVertices t = 1 + e_{1,1} + e_{2,1}`.
-/

namespace Papers.arxiv_2611_12525

open scoped ENNReal BigOperators

public section

/-- Local weight of a single node `u : List PosChildVal` in a reduced code tree. -/
noncomputable def nodeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (u : List PosChildVal) : ℝ≥0∞ :=
  ξ u.length * η u.length (fun i ↦ u[i].step) *
    (u.map fun v ↦ match v with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1).prod

theorem nodeWeight_def (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (u : List PosChildVal) :
    nodeWeight ξ η hξ₁ hξm u =
      ξ u.length * η u.length (fun i ↦ u[i].step) *
        (u.map fun v ↦ match v with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1).prod := by
  rw [nodeWeight]; rfl

/-- Total `posExcLaw` weight of a reduced code tree. -/
noncomputable def posCodeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    OrderedTree (List PosChildVal) → ℝ≥0∞
  | .node u cs => nodeWeight ξ η hξ₁ hξm u * (cs.map (posCodeWeight ξ η hξ₁ hξm)).prod

@[simp]
theorem posCodeWeight_node (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (u : List PosChildVal) (cs : List (OrderedTree (List PosChildVal))) :
    posCodeWeight ξ η hξ₁ hξm (.node u cs) =
      nodeWeight ξ η hξ₁ hξm u * (cs.map (posCodeWeight ξ η hξ₁ hξm)).prod := by
  rw [posCodeWeight]

/-- Edge counts `(e_{1,0}, e_{1,1}, e_{1,2}, e_{2,1})` contributed by a single code-tree node. -/
def nodeEdgeProfile (u : List PosChildVal) : ℕ × ℕ × ℕ × ℕ :=
  (u.countP (fun v ↦ decide (v = .neg)),
   u.countP (fun v ↦ decide (v = .zero)),
   u.countP (fun v ↦ match v with | .pos _ => true | _ => false),
   (u.map fun v ↦ match v with | .pos τ => zeroLabelCount τ.1 | _ => 0).sum)

theorem nodeEdgeProfile_def (u : List PosChildVal) :
    nodeEdgeProfile u =
      (u.countP (fun v ↦ decide (v = .neg)),
       u.countP (fun v ↦ decide (v = .zero)),
       u.countP (fun v ↦ match v with | .pos _ => true | _ => false),
       (u.map fun v ↦ match v with | .pos τ => zeroLabelCount τ.1 | _ => 0).sum) := by
  rw [nodeEdgeProfile]; rfl

/-- Total edge counts `(e_{1,0}, e_{1,1}, e_{1,2}, e_{2,1})` across a reduced code tree. -/
def codeEdgeProfile : OrderedTree (List PosChildVal) → ℕ × ℕ × ℕ × ℕ
  | .node u cs =>
    let p0 := nodeEdgeProfile u
    let ps := cs.map codeEdgeProfile
    (p0.1 + (ps.map (·.1)).sum,
     p0.2.1 + (ps.map (·.2.1)).sum,
     p0.2.2.1 + (ps.map (·.2.2.1)).sum,
     p0.2.2.2 + (ps.map (·.2.2.2)).sum)

@[simp]
theorem codeEdgeProfile_node (u : List PosChildVal) (cs : List (OrderedTree (List PosChildVal))) :
    codeEdgeProfile (.node u cs) =
      let p0 := nodeEdgeProfile u
      let ps := cs.map codeEdgeProfile
      (p0.1 + (ps.map (·.1)).sum,
       p0.2.1 + (ps.map (·.2.1)).sum,
       p0.2.2.1 + (ps.map (·.2.2.1)).sum,
       p0.2.2.2 + (ps.map (·.2.2.2)).sum) := by
  rw [codeEdgeProfile]

private theorem posExcLaw_eq_posCodeWeight_aux
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    ∀ n (t : PosTree), numVertices t.1 = n →
      posExcLaw ξ η hξ₁ hξm t.1 = posCodeWeight ξ η hξ₁ hξm (posTreeToCode t).1 := by
  intro n
  refine Nat.strongRecOn n fun n ih t ht_nv ↦ ?_
  subst ht_nv
  rcases t with ⟨t_val, ht_pos⟩
  cases t_val with
  | node l cs =>
    have hl1 : l = 1 :=
      ((isWellLabelled_iff 1 (.node l cs)).mp ((isPosExcursion_def _).mp ht_pos).1).1
    subst hl1
    rw [posExcLaw_eq_excTreeWeight ξ η hξ₁ hξm ht_pos]
    have hwl := (isWellLabelled_iff 1 (.node 1 cs)).mp ((isPosExcursion_def _).mp ht_pos).1
    have hge := ((isPosExcursion_def _).mp ht_pos).2.1
    have hleaves := ((isPosExcursion_def _).mp ht_pos).2.2
    have hinc' : ∀ i : Fin cs.length,
        (cs[i]).label - 1 = -1 ∨ (cs[i]).label - 1 = 0 ∨ (cs[i]).label - 1 = 1 :=
      fun i ↦ ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] (List.getElem_mem _)).1
    rw [excTreeWeight_node_ne_zero ξ η (by omega) cs hinc']
    rw [posTreeToCode_eq, posCodeWeight_node, nodeWeight]
    let data := posTreeChildrenData ⟨.node 1 cs, ht_pos⟩
    have hdata_len : data.length = cs.length := posTreeChildrenData_length ht_pos
    have hη_eq :
        η (data.map Prod.fst).length (fun i ↦ (data.map Prod.fst)[i].step) =
          η cs.length (fun i ↦ ⟨(cs[i]).label - 1, hinc' i⟩) :=
      eta_congr_len η (by simp [hdata_len]) _ _ fun i ↦ by
        have hk : i.1 < cs.length := by simpa [hdata_len] using i.2
        have hstep_k : (data.map Prod.fst)[i].step =
            (data[i.1]'(by omega)).1.step := by
          simp only [Fin.getElem_fin, List.getElem_map]
        rw [hstep_k]
        by_cases h0 : cs[i.1].label = 0
        · have hd := posTreeChildrenData_getElem_neg ht_pos hk h0
          change (data[i.1]'(by omega)).1.step = ⟨cs[i.1].label - 1, _⟩
          rw [hd.1]
          exact Subtype.ext (by simp [stepNegOne_val, h0])
        · by_cases h1 : cs[i.1].label = 1
          · have hc_mem : cs[i.1] ∈ cs := List.getElem_mem hk
            have hc_ge : AllLabels (0 ≤ ·) cs[i.1] := allLabels_ge_child hge hc_mem
            have hc_inc : IsWellIncrement cs[i.1] :=
              ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i.1] hc_mem).2
            have hc_leaves : LeavesAtLabel 0 cs[i.1] :=
              ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i.1] hc_mem
            have hd := posTreeChildrenData_getElem_zero ht_pos hk h1 hc_inc hc_ge hc_leaves
            change (data[i.1]'(by omega)).1.step = ⟨cs[i.1].label - 1, _⟩
            rw [hd.1]
            exact Subtype.ext (by simp [stepZero_val, h1])
          · have hinc_i := hinc' ⟨i.1, hk⟩
            dsimp only [Fin.getElem_fin] at hinc_i
            have h2 : cs[i.1].label = 2 := by omega
            have hc_mem : cs[i.1] ∈ cs := List.getElem_mem hk
            have hc_ge : AllLabels (0 ≤ ·) cs[i.1] := allLabels_ge_child hge hc_mem
            have hc_inc : IsWellIncrement cs[i.1] :=
              ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i.1] hc_mem).2
            have hc_leaves : LeavesAtLabel 0 cs[i.1] :=
              ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i.1] hc_mem
            have hd := posTreeChildrenData_getElem_pos ht_pos hk h2 hc_inc hc_ge hc_leaves
            change (data[i.1]'(by omega)).1.step = ⟨cs[i.1].label - 1, _⟩
            rw [hd.1]
            exact Subtype.ext (by simp [stepPosOne_val, h2])
    have hex_prod :
        (∏ i : Fin cs.length, excTreeWeight ξ η cs[i]) =
          ((data.map Prod.fst).map fun v ↦
            match v with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1).prod *
          ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦
            (posTreeToCode s).1).map (posCodeWeight ξ η hξ₁ hξm)).prod := by
      rw [list_map_flatMap, list_flatMap_eq_flatten_map, List.prod_flatten, List.map_map,
        List.map_map]
      have h1 :
          (data.map ((fun v ↦
              match v with
              | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) ∘ Prod.fst)).prod =
          ∏ i : Fin cs.length,
            match (data[i]'(by omega)).1 with
            | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1 := by
        rw [list_prod_eq_fin_prod]
        refine Fintype.prod_equiv (finCongr hdata_len) _ _ fun i ↦ ?_
        simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, Function.comp_def]
      have h2 :
          (data.map (List.prod ∘ fun p ↦
            (p.2.1.attach.map fun ⟨s, _⟩ ↦
              (posTreeToCode s).1).map (posCodeWeight ξ η hξ₁ hξm))).prod =
          ∏ i : Fin cs.length,
            (((data[i]'(by omega)).2.1.attach.map fun ⟨s, _⟩ ↦
              (posTreeToCode s).1).map (posCodeWeight ξ η hξ₁ hξm)).prod := by
        rw [list_prod_eq_fin_prod]
        refine Fintype.prod_equiv (finCongr hdata_len) _ _ fun i ↦ ?_
        simp; rfl
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] :=
        ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · cases hci : cs[i] with | node cl ccs =>
          have h0' : cl = 0 := by
            rw [← OrderedTree.label_node (l := cl) (cs := ccs), ← hci]; exact h0
          have hc_leaves' : LeavesAtLabel 0 (.node cl ccs) := hci ▸ hc_leaves
          rw [leavesAtLabel_node_iff] at hc_leaves'
          have hccs : ccs = [] := hc_leaves'.1 h0'
          have hd := posTreeChildrenData_getElem_neg ht_pos i.2 h0
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          simp [h0', hccs, excTreeWeight_node_zero]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          have hrec := ih (numVertices c_tree.1) hlt c_tree rfl
          rw [← posExcLaw_eq_excTreeWeight ξ η hξ₁ hξm c_tree.2, hrec]
          have hd := posTreeChildrenData_getElem_zero ht_pos i.2 h1 hc_inc hc_ge hc_leaves
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          simp [c_tree]
        · have h2 : cs[i].label = 2 := by have := hinc' i; omega
          rw [excTreeWeight_eq_truncWeight_one_mul_collectAtLabel ξ η cs[i] hc_inc hc_ge
            hc_leaves (by omega)]
          have htw_eq :
              truncWeight 1 ξ η (truncateTree 1 cs[i]) =
                posExcLaw ξ η hξ₁ hξm (shiftTree (-1) (truncateTree 1 cs[i])) := by
            rw [← truncWeight_shiftTree 1 (-1) ξ η (truncateTree 1 cs[i])]
            have h0' : (1 : ℤ) + -1 = 0 := by omega
            rw [h0', truncWeight_zero_eq_excTreeWeight ξ η
              (isWellIncrement_shiftTree (-1) (isWellIncrement_truncateTree 1 hc_inc))]
            exact (posExcLaw_eq_excTreeWeight ξ η hξ₁ hξm
              (isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2)).symm
          rw [htw_eq]
          have hd := posTreeChildrenData_getElem_pos ht_pos i.2 h2 hc_inc hc_ge hc_leaves
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          dsimp only
          congr 1
          congr 1
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_attach]
          let s := (collectAtLabel 1 cs[i.1])[k]'(by simpa using hk1)
          have hs : s ∈ collectAtLabel 1 cs[i.1] := List.getElem_mem _
          have hs_pos := isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs
          have hlt : numVertices s < numVertices (.node 1 cs) :=
            (numVertices_collectAtLabel_le 1 hs).trans_lt (numVertices_mem_lt hc_mem)
          have hrec := ih (numVertices s) hlt ⟨s, hs_pos⟩ rfl
          rw [← posExcLaw_eq_excTreeWeight ξ η hξ₁ hξm hs_pos, hrec]
    rw [hex_prod, ← mul_assoc]
    have hξ_len : ξ cs.length = ξ (data.map Prod.fst).length := by simp [hdata_len]
    rw [hξ_len, ← hη_eq]

theorem posExcLaw_eq_posCodeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (t : PosTree) :
    posExcLaw ξ η hξ₁ hξm t.1 = posCodeWeight ξ η hξ₁ hξm (posTreeToCode t).1 :=
  posExcLaw_eq_posCodeWeight_aux ξ η hξ₁ hξm (numVertices t.1) t rfl

private theorem list_sum_eq_fin_sum {α : Type*} (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f a + ∑ i : Fin as.length, f as[i] = ∑ i : Fin (as.length + 1), f (a :: as)[i]
    rw [Fin.sum_univ_succ]
    rfl

private theorem list_countP_eq_fin_sum {α : Type*} (p : α → Bool) (l : List α) :
    l.countP (fun x ↦ p x) = ∑ i : Fin l.length, if p l[i] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons, Fin.sum_univ_succ]
    cases h : p a <;> simp [h, ih, add_comm]

private theorem posTree_profile_eq_codeEdgeProfile_aux :
    ∀ n (t : PosTree), numVertices t.1 = n →
      (zeroLabelCount t.1, edgeCount 1 1 t.1, edgeCount 1 2 t.1, edgeCount 2 1 t.1) =
        codeEdgeProfile (posTreeToCode t).1 := by
  intro n
  refine Nat.strongRecOn n fun n ih t ht_nv ↦ ?_
  subst ht_nv
  rcases t with ⟨t_val, ht_pos⟩
  cases t_val with
  | node l cs =>
    have hl1 : l = 1 :=
      ((isWellLabelled_iff 1 (.node l cs)).mp ((isPosExcursion_def _).mp ht_pos).1).1
    subst hl1
    have hwl := (isWellLabelled_iff 1 (.node 1 cs)).mp ((isPosExcursion_def _).mp ht_pos).1
    have hge := ((isPosExcursion_def _).mp ht_pos).2.1
    have hleaves := ((isPosExcursion_def _).mp ht_pos).2.2
    have hinc' : ∀ i : Fin cs.length,
        (cs[i]).label - 1 = -1 ∨ (cs[i]).label - 1 = 0 ∨ (cs[i]).label - 1 = 1 :=
      fun i ↦ ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] (List.getElem_mem _)).1
    dsimp only
    rw [posTreeToCode_eq, codeEdgeProfile_node, nodeEdgeProfile]
    let data := posTreeChildrenData ⟨.node 1 cs, ht_pos⟩
    have hdata_len : data.length = cs.length := posTreeChildrenData_length ht_pos
    have hdata_countP : ∀ (p : PosChildVal → Bool),
        (data.map Prod.fst).countP (fun v ↦ p v) =
          ∑ i : Fin cs.length, if p (data[i]'(by omega)).1 then 1 else 0 := fun p ↦ by
      rw [List.countP_map, list_countP_eq_fin_sum ((fun v ↦ p v) ∘ Prod.fst) data]
      exact Fintype.sum_equiv (finCongr hdata_len) _ _ fun i ↦ by
        simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, Function.comp_def]
    have hsub_sum : ∀ (φ : OrderedTree (List PosChildVal) → ℕ),
        ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦
          (posTreeToCode s).1).map φ).sum =
        ∑ i : Fin cs.length,
          ((data[i]'(by omega)).2.1.attach.map fun ⟨s, _⟩ ↦ φ (posTreeToCode s).1).sum := by
      intro φ
      rw [list_map_flatMap, list_flatMap_eq_flatten_map, List.sum_flatten, list_sum_eq_fin_sum]
      refine Fintype.sum_equiv (finCongr (by simp [hdata_len])) _ _ fun i ↦ ?_
      simp [Function.comp_def]; rfl
    have hmap_cs : ∀ (φ : OrderedTree ℤ → ℕ),
        (cs.map φ).sum = ∑ i : Fin cs.length, φ cs[i] := fun φ ↦ list_sum_eq_fin_sum φ cs
    have hz_eq : zeroLabelCount (.node 1 cs) =
        (data.map Prod.fst).countP (fun v ↦ decide (v = .neg)) +
        ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1).map
          (fun t ↦ (codeEdgeProfile t).1)).sum := by
      rw [zeroLabelCount_def, vertexLabelCount_node]
      simp only [show ((1 : ℤ) = 0) ↔ False by decide, ↓reduceIte, zero_add]
      have hsum_z : (cs.map (vertexLabelCount 0)).sum =
          ∑ i : Fin cs.length, zeroLabelCount cs[i] := by
        simp only [zeroLabelCount_def]; exact hmap_cs (vertexLabelCount 0)
      rw [hsum_z, hdata_countP, hsub_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] :=
        ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · cases hci : cs[i] with | node cl ccs =>
          have h0' : cl = 0 := by
            rw [← OrderedTree.label_node (l := cl) (cs := ccs), ← hci]; exact h0
          have hc_leaves' : LeavesAtLabel 0 (.node cl ccs) := hci ▸ hc_leaves
          rw [leavesAtLabel_node_iff] at hc_leaves'
          have hccs : ccs = [] := hc_leaves'.1 h0'
          have hd := posTreeChildrenData_getElem_neg ht_pos i.2 h0
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp [h0', hccs, zeroLabelCount_def, vertexLabelCount_node]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          have hrec := congrArg (·.1) (ih (numVertices c_tree.1) hlt c_tree rfl)
          have hd := posTreeChildrenData_getElem_zero ht_pos i.2 h1 hc_inc hc_ge hc_leaves
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [zeroLabelCount_def, reduceCtorEq, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
            List.sum_cons, List.sum_nil, add_zero, zero_add]
          rw [← zeroLabelCount_def]
          exact hrec
        · have h2 : cs[i].label = 2 := by have := hinc' i; omega
          rw [zeroLabelCount_eq_collectAtLabel_sum cs[i] hc_ge hc_inc (by omega)]
          have hd := posTreeChildrenData_getElem_pos ht_pos i.2 h2 hc_inc hc_ge hc_leaves
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [Int.reduceNeg, reduceCtorEq, decide_false, Bool.false_eq_true,
            ↓reduceIte, zero_add]
          congr 1
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_attach]
          let s := (collectAtLabel 1 cs[i])[k]'(by simpa using hk1)
          have hs : s ∈ collectAtLabel 1 cs[i] := List.getElem_mem _
          have hs_pos := isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs
          have hlt : numVertices s < numVertices (.node 1 cs) :=
            (numVertices_collectAtLabel_le 1 hs).trans_lt (numVertices_mem_lt hc_mem)
          exact congrArg (·.1) (ih (numVertices s) hlt ⟨s, hs_pos⟩ rfl)
    have he11_eq : edgeCount 1 1 (.node 1 cs) =
        (data.map Prod.fst).countP (fun v ↦ decide (v = .zero)) +
        ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1).map
          (fun t ↦ (codeEdgeProfile t).2.1)).sum := by
      rw [edgeCount_node, hmap_cs, list_countP_eq_fin_sum, hdata_countP, hsub_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] :=
        ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · cases hci : cs[i] with | node cl ccs =>
          have h0' : cl = 0 := by
            rw [← OrderedTree.label_node (l := cl) (cs := ccs), ← hci]; exact h0
          have hc_leaves' : LeavesAtLabel 0 (.node cl ccs) := hci ▸ hc_leaves
          rw [leavesAtLabel_node_iff] at hc_leaves'
          have hccs : ccs = [] := hc_leaves'.1 h0'
          have hd := posTreeChildrenData_getElem_neg ht_pos i.2 h0
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp [h0', hccs, edgeCount_node]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          have hrec := congrArg (·.2.1) (ih (numVertices c_tree.1) hlt c_tree rfl)
          have hd := posTreeChildrenData_getElem_zero ht_pos i.2 h1 hc_inc hc_ge hc_leaves
          have h1' : cs[i.1].label = 1 := h1
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [h1', true_and, decide_true, ↓reduceIte,
            List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
            List.sum_cons, List.sum_nil, add_zero]
          exact congrArg (1 + ·) hrec
        · have h2 : cs[i].label = 2 := by have := hinc' i; omega
          rw [edgeCount_eq_edgeCount_truncate_add_collect (a := 1) (b := 1)]
          rw [(edgeCount_truncate_one_12 _ (leavesAtLabel_truncateTree 1 cs[i])).2, zero_add]
          have hd := posTreeChildrenData_getElem_pos ht_pos i.2 h2 hc_inc hc_ge hc_leaves
          have h2' : cs[i.1].label = 2 := h2
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [h2', true_and, show ((2 : ℤ) = 1) ↔ False by decide,
            decide_false, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, reduceCtorEq, zero_add]
          congr 1
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_attach]
          let s := (collectAtLabel 1 cs[i])[k]'(by simpa using hk1)
          have hs : s ∈ collectAtLabel 1 cs[i] := List.getElem_mem _
          have hs_pos := isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs
          have hlt : numVertices s < numVertices (.node 1 cs) :=
            (numVertices_collectAtLabel_le 1 hs).trans_lt (numVertices_mem_lt hc_mem)
          exact congrArg (·.2.1) (ih (numVertices s) hlt ⟨s, hs_pos⟩ rfl)
    have he12_eq : edgeCount 1 2 (.node 1 cs) =
        (data.map Prod.fst).countP (fun v ↦ match v with | .pos _ => true | _ => false) +
        ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1).map
          (fun t ↦ (codeEdgeProfile t).2.2.1)).sum := by
      rw [edgeCount_node, hmap_cs, list_countP_eq_fin_sum, hdata_countP, hsub_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] :=
        ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · cases hci : cs[i] with | node cl ccs =>
          have h0' : cl = 0 := by
            rw [← OrderedTree.label_node (l := cl) (cs := ccs), ← hci]; exact h0
          have hc_leaves' : LeavesAtLabel 0 (.node cl ccs) := hci ▸ hc_leaves
          rw [leavesAtLabel_node_iff] at hc_leaves'
          have hccs : ccs = [] := hc_leaves'.1 h0'
          have hd := posTreeChildrenData_getElem_neg ht_pos i.2 h0
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp [h0', hccs, edgeCount_node]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          have hrec := congrArg (·.2.2.1) (ih (numVertices c_tree.1) hlt c_tree rfl)
          have hd := posTreeChildrenData_getElem_zero ht_pos i.2 h1 hc_inc hc_ge hc_leaves
          have h1' : cs[i.1].label = 1 := h1
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [h1', show ((1 : ℤ) = 2) ↔ False by decide, and_false,
            decide_false, Bool.false_eq_true, ↓reduceIte,
            List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
            List.sum_cons, List.sum_nil, add_zero, zero_add]
          exact hrec
        · have h2 : cs[i].label = 2 := by have := hinc' i; omega
          rw [edgeCount_eq_edgeCount_truncate_add_collect (a := 1) (b := 2)]
          rw [(edgeCount_truncate_one_12 _ (leavesAtLabel_truncateTree 1 cs[i])).1, zero_add]
          have hd := posTreeChildrenData_getElem_pos ht_pos i.2 h2 hc_inc hc_ge hc_leaves
          have h2' : cs[i.1].label = 2 := h2
          dsimp only [data, Fin.getElem_fin]
          simp only [hd.1]
          rw [hd.2]
          simp only [h2', ↓reduceIte]
          congr 1
          congr 1
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_attach]
          let s := (collectAtLabel 1 cs[i])[k]'(by simpa using hk1)
          have hs : s ∈ collectAtLabel 1 cs[i] := List.getElem_mem _
          have hs_pos := isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs
          have hlt : numVertices s < numVertices (.node 1 cs) :=
            (numVertices_collectAtLabel_le 1 hs).trans_lt (numVertices_mem_lt hc_mem)
          exact congrArg (·.2.2.1) (ih (numVertices s) hlt ⟨s, hs_pos⟩ rfl)
    have he21_eq : edgeCount 2 1 (.node 1 cs) =
        ((data.map Prod.fst).map fun v ↦
          match v with | .pos τ => zeroLabelCount τ.1 | _ => 0).sum +
        ((data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1).map
          (fun t ↦ (codeEdgeProfile t).2.2.2)).sum := by
      rw [edgeCount_node]
      have hcp0 : cs.countP (fun c ↦ decide ((1 : ℤ) = 2 ∧ c.label = 1)) = 0 :=
        List.countP_eq_zero.mpr fun _ _ ↦ by simp
      rw [hcp0, zero_add, hmap_cs, List.map_map, hsub_sum]
      have hdata_sum :
          (data.map ((fun v ↦
            match v with | .pos τ => zeroLabelCount τ.1 | _ => 0) ∘ Prod.fst)).sum =
          ∑ i : Fin cs.length,
            match (data[i]'(by omega)).1 with
            | .pos τ => zeroLabelCount τ.1 | _ => 0 := by
        rw [list_sum_eq_fin_sum]
        refine Fintype.sum_equiv (finCongr hdata_len) _ _ fun i ↦ ?_
        simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, Function.comp_def]
      rw [hdata_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] :=
        ((isWellIncrement_node_iff 1 cs).mp hwl.2 cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · cases hci : cs[i] with | node cl ccs =>
          have h0' : cl = 0 := by
            rw [← OrderedTree.label_node (l := cl) (cs := ccs), ← hci]; exact h0
          have hc_leaves' : LeavesAtLabel 0 (.node cl ccs) := hci ▸ hc_leaves
          rw [leavesAtLabel_node_iff] at hc_leaves'
          have hccs : ccs = [] := hc_leaves'.1 h0'
          have hd := posTreeChildrenData_getElem_neg ht_pos i.2 h0
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          simp [h0', hccs, edgeCount_node]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          have hrec := congrArg (·.2.2.2) (ih (numVertices c_tree.1) hlt c_tree rfl)
          have hd := posTreeChildrenData_getElem_zero ht_pos i.2 h1 hc_inc hc_ge hc_leaves
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          simp only [List.map_cons, List.attach_cons, List.attach_nil, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, zero_add]
          exact hrec
        · have h2 : cs[i].label = 2 := by have := hinc' i; omega
          rw [edgeCount_eq_edgeCount_truncate_add_collect (a := 2) (b := 1),
            edgeCount_21_truncate_one_eq_zeroLabelCount hc_inc hc_ge h2]
          have hd := posTreeChildrenData_getElem_pos ht_pos i.2 h2 hc_inc hc_ge hc_leaves
          dsimp only [Fin.getElem_fin]
          rw [hd.1, hd.2]
          dsimp only
          congr 1
          congr 1
          refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_attach]
          let s := (collectAtLabel 1 cs[i])[k]'(by simpa using hk1)
          have hs : s ∈ collectAtLabel 1 cs[i] := List.getElem_mem _
          have hs_pos := isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs
          have hlt : numVertices s < numVertices (.node 1 cs) :=
            (numVertices_collectAtLabel_le 1 hs).trans_lt (numVertices_mem_lt hc_mem)
          exact congrArg (·.2.2.2) (ih (numVertices s) hlt ⟨s, hs_pos⟩ rfl)
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [List.map_map]; exact hz_eq
    · dsimp only; rw [List.map_map]; exact he11_eq
    · dsimp only; rw [List.map_map]; exact he12_eq
    · dsimp only; rw [List.map_map] at he21_eq; rw [List.map_map, List.map_map]; exact he21_eq

theorem posTree_profile_eq_codeEdgeProfile (t : PosTree) :
    (zeroLabelCount t.1, edgeCount 1 1 t.1, edgeCount 1 2 t.1, edgeCount 2 1 t.1) =
      codeEdgeProfile (posTreeToCode t).1 :=
  posTree_profile_eq_codeEdgeProfile_aux (numVertices t.1) t rfl

theorem numVertices_posCodeTree (t : OrderedTree (List PosChildVal))
    (ht : IsValidDegTree posNodeDeg t) :
    numVertices t = 1 + (codeEdgeProfile t).2.1 + (codeEdgeProfile t).2.2.2 := by
  induction t using OrderedTree.ind with
  | node u cs ih =>
    have ht' := isValidDegTree_node.mp ht
    rw [numVertices_node, codeEdgeProfile_node]
    have hlen_u : posNodeDeg u = (nodeEdgeProfile u).2.1 + (nodeEdgeProfile u).2.2.2 := by
      rw [posNodeDeg_def, nodeEdgeProfile]
      clear ih ht ht'
      induction u with
      | nil => simp
      | cons v vs ih' =>
        cases v <;> simp [ih'] <;> omega
    have hsum_cs : ∀ (ds : List (OrderedTree (List PosChildVal))),
        (∀ d ∈ ds, IsValidDegTree posNodeDeg d) →
        (∀ d ∈ ds, IsValidDegTree posNodeDeg d →
          numVertices d = 1 + (codeEdgeProfile d).2.1 + (codeEdgeProfile d).2.2.2) →
        (ds.map numVertices).sum =
          ds.length + ((ds.map codeEdgeProfile).map (·.2.1)).sum +
            ((ds.map codeEdgeProfile).map (·.2.2.2)).sum := by
      intro ds hds hdih
      induction ds with
      | nil => simp
      | cons d ds' ih' =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hdih d List.mem_cons_self (hds d List.mem_cons_self)
        have h2 := ih' (fun x hx ↦ hds x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hdih x (List.mem_cons_of_mem _ hx))
        omega
    rw [hsum_cs cs ht'.2 ih, ht'.1, hlen_u]
    dsimp only
    omega

end

end Papers.arxiv_2611_12525
