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

public import Papers.arxiv_2611_12525.LukBijection
public import Papers.arxiv_2611_12525.ExcursionForest
public import Papers.arxiv_2611_12525.MarkovProperty

/-!
# Reduced-Tree Bijection for Positive Excursions

This file constructs the bijection `posTreeCodeEquiv` between `PosTree` and
`ValidDegTree (List PosChildVal) posNodeDeg`, encoding each level-`2+` excursion attached to a
level-`1` vertex via its shifted level-`1`-truncated positive excursion `τ : PosTree` along with
its list of sub-excursions collected at level `1`, together with the weight- and edge-count
factorization lemmas at level `1`.
-/

namespace Papers.arxiv_2611_12525

open scoped ENNReal BigOperators

public section

/-! ### 1. Factorization of `excTreeWeight` and `edgeCount` at level `1` -/

theorem allLabels_ge_child {l : ℤ} {cs : List (OrderedTree ℤ)} {b : ℤ}
    (h : AllLabels (b ≤ ·) (.node l cs)) {c : OrderedTree ℤ} (hc : c ∈ cs) :
    AllLabels (b ≤ ·) c := by
  rw [allLabels_node_iff] at h
  exact h.2 c hc

theorem allLabels_mono {P Q : ℤ → Prop} (hPQ : ∀ l, P l → Q l)
    {t : OrderedTree ℤ} (ht : AllLabels P t) : AllLabels Q t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at ht ⊢
    exact ⟨hPQ l ht.1, fun c hc ↦ ih c hc (ht.2 c hc)⟩

theorem allLabels_shiftTree_add (d : ℤ) {P : ℤ → Prop} :
    ∀ t : OrderedTree ℤ, AllLabels P t → AllLabels (fun l ↦ P (l - d)) (shiftTree d t) := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro h
    rw [allLabels_node_iff] at h
    rw [shiftTree_node, allLabels_node_iff]
    refine ⟨by simpa using h.1, fun c hc ↦ ?_⟩
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    exact ih c' hc' (h.2 c' hc')

theorem leavesAtLabel_shiftTree_add (d l₀ : ℤ) :
    ∀ t : OrderedTree ℤ, LeavesAtLabel l₀ t → LeavesAtLabel (l₀ + d) (shiftTree d t) := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro h
    rw [leavesAtLabel_node_iff] at h
    rw [shiftTree_node, leavesAtLabel_node_iff]
    refine ⟨fun heq ↦ by
      have hll : l = l₀ := by omega
      simp [h.1 hll], fun c hc ↦ ?_⟩
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    exact ih c' hc' (h.2 c' hc')

theorem allLabels_truncateTree_one_pos {t : OrderedTree ℤ}
    (hge : AllLabels (0 ≤ ·) t) (hinc : IsWellIncrement t) (hl : 1 ≤ t.label) :
    AllLabels (1 ≤ ·) (truncateTree 1 t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [OrderedTree.label_node] at hl
    rw [allLabels_node_iff] at hge
    rw [isWellIncrement_node_iff] at hinc
    rw [truncateTree_node]
    split_ifs with hl1
    · rw [allLabels_node_iff]; exact ⟨by omega, fun _ h ↦ by simp at h⟩
    · have hl2 : 2 ≤ l := by omega
      rw [allLabels_node_iff]
      refine ⟨by omega, fun c hc ↦ ?_⟩
      rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
      have hstep := (hinc c' hc').1
      exact ih c' hc' (hge.2 c' hc') (hinc c' hc').2 (by omega)

theorem list_prod_eq_fin_prod {α : Type*} (f : α → ℝ≥0∞) (l : List α) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    change f a * ∏ i : Fin as.length, f as[i] = ∏ i : Fin (as.length + 1), f (a :: as)[i]
    rw [Fin.prod_univ_succ]
    rfl

theorem eta_congr_len (η : ∀ k : ℕ, PMF (Fin k → Step)) {m n : ℕ} (h : m = n)
    (f : Fin m → Step) (g : Fin n → Step) (hfg : ∀ i : Fin m, f i = g (finCongr h i)) :
    η m f = η n g := by
  subst h; congr 1; funext i; exact hfg i

theorem list_flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l <;> simp [*]

theorem list_map_flatMap {α β γ : Type*} (g : β → γ) (f : α → List β) (l : List α) :
    (l.flatMap f).map g = l.flatMap (fun x ↦ (f x).map g) := by
  induction l <;> simp [*]

theorem truncWeight_one_eq_excTreeWeight_shift (ξ : PMF ℕ)
    (η : ∀ k : ℕ, PMF (Fin k → Step)) (u : OrderedTree ℤ)
    (hinc : IsWellIncrement (shiftTree (-1) u)) :
    truncWeight 1 ξ η u = excTreeWeight ξ η (shiftTree (-1) u) := by
  rw [← truncWeight_zero_eq_excTreeWeight ξ η hinc, ← truncWeight_shiftTree 1 (-1) ξ η u,
    show (1 : ℤ) + (-1) = 0 by omega]

theorem excTreeWeight_eq_truncWeight_one_mul_collectAtLabel (ξ : PMF ℕ)
    (η : ∀ k : ℕ, PMF (Fin k → Step)) :
    ∀ t : OrderedTree ℤ, IsWellIncrement t → AllLabels (0 ≤ ·) t → LeavesAtLabel 0 t →
      1 ≤ t.label →
      excTreeWeight ξ η t =
        truncWeight 1 ξ η (truncateTree 1 t) *
          ((collectAtLabel 1 t).map (excTreeWeight ξ η)).prod := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hinc hge hleaves hl
    rw [OrderedTree.label_node] at hl
    rw [allLabels_node_iff] at hge
    rw [isWellIncrement_node_iff] at hinc
    rw [leavesAtLabel_node_iff] at hleaves
    by_cases hl1 : l = 1
    · subst hl1
      simp only [truncateTree_node, ite_true, collectAtLabel_node, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have htw1 : truncWeight 1 ξ η (.node 1 []) = 1 := by
        rw [truncWeight_one_eq_excTreeWeight_shift ξ η (.node 1 []) (by
          simp [shiftTree_node, isWellIncrement_node_iff])]
        simp [shiftTree_node, excTreeWeight_node_zero]
      rw [htw1, one_mul]
    · have hl2 : 2 ≤ l := by omega
      have hne0 : l ≠ 0 := by omega
      have hinc' : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
        fun i ↦ (hinc cs[i] (List.getElem_mem _)).1
      have htr_sh : shiftTree (-1) (truncateTree 1 (.node l cs)) =
          .node (l + (-1)) ((cs.map (truncateTree 1)).map (shiftTree (-1))) := by
        rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1), shiftTree_node]
      have hinc_sh : IsWellIncrement (shiftTree (-1) (truncateTree 1 (.node l cs))) :=
        isWellIncrement_shiftTree (-1)
          (isWellIncrement_truncateTree 1 ((isWellIncrement_node_iff l cs).mpr hinc))
      rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1),
        collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1),
        excTreeWeight_node_ne_zero ξ η hne0 cs hinc']
      have hinc_sh' : ∀ i : Fin ((cs.map (truncateTree 1)).map (shiftTree (-1))).length,
          (((cs.map (truncateTree 1)).map (shiftTree (-1)))[i]).label - (l + (-1)) = -1 ∨
            (((cs.map (truncateTree 1)).map (shiftTree (-1)))[i]).label - (l + (-1)) = 0 ∨
            (((cs.map (truncateTree 1)).map (shiftTree (-1)))[i]).label - (l + (-1)) = 1 := by
        intro i
        have hi := hinc' ⟨i.1, by simpa using i.2⟩
        simp only [Fin.getElem_fin] at hi
        simp only [Fin.getElem_fin, List.getElem_map, shiftTree_label, truncateTree_label]
        omega
      have htw_eq :
          truncWeight 1 ξ η (.node l (cs.map (truncateTree 1))) =
            ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, hinc' i⟩) *
              ∏ i : Fin cs.length, truncWeight 1 ξ η (truncateTree 1 cs[i]) := by
        have htr_eq : OrderedTree.node l (cs.map (truncateTree 1)) =
            truncateTree 1 (.node l cs) := by
          rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]
        rw [htr_eq, truncWeight_one_eq_excTreeWeight_shift ξ η _ hinc_sh, htr_sh,
          excTreeWeight_node_ne_zero ξ η (by omega) _ hinc_sh']
        have hlen : ((cs.map (truncateTree 1)).map (shiftTree (-1))).length = cs.length := by simp
        have hη :
            η ((cs.map (truncateTree 1)).map (shiftTree (-1))).length
                (fun i ↦ ⟨(((cs.map (truncateTree 1)).map (shiftTree (-1)))[i]).label -
                  (l + (-1)), hinc_sh' i⟩) =
              η cs.length (fun i ↦ ⟨(cs[i]).label - l, hinc' i⟩) :=
          eta_congr_len η hlen _ _ fun i ↦ Subtype.ext (by
            simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_map,
              shiftTree_label, truncateTree_label]
            omega)
        have hprod :
            (∏ i : Fin ((cs.map (truncateTree 1)).map (shiftTree (-1))).length,
              excTreeWeight ξ η ((cs.map (truncateTree 1)).map (shiftTree (-1)))[i]) =
            ∏ i : Fin cs.length, truncWeight 1 ξ η (truncateTree 1 cs[i]) := by
          refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
          simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_map]
          have hci_inc : IsWellIncrement (shiftTree (-1) (truncateTree 1 cs[i.1])) :=
            isWellIncrement_shiftTree (-1)
              (isWellIncrement_truncateTree 1 (hinc cs[i.1] (List.getElem_mem _)).2)
          exact (truncWeight_one_eq_excTreeWeight_shift ξ η (truncateTree 1 cs[i.1]) hci_inc).symm
        rw [hprod]
        congr 1
        exact congrArg₂ (· * ·) (congrArg ξ hlen) hη
      rw [htw_eq]
      have hcol_prod :
          ((cs.map (collectAtLabel 1)).flatten.map (excTreeWeight ξ η)).prod =
            ∏ i : Fin cs.length, ((collectAtLabel 1 cs[i]).map (excTreeWeight ξ η)).prod := by
        simp only [List.map_flatten, List.prod_flatten, List.map_map]
        rw [list_prod_eq_fin_prod _ cs]
        rfl
      rw [hcol_prod, mul_assoc (ξ cs.length * η cs.length _), ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hc_l : 1 ≤ cs[i].label := by have := hinc' i; omega
      exact ih cs[i] hc_mem (hinc cs[i] hc_mem).2 (hge.2 cs[i] hc_mem)
        (hleaves.2 cs[i] hc_mem) hc_l

theorem isPosExcursion_of_mem_collectAtLabel_one {t : OrderedTree ℤ}
    (hinc : IsWellIncrement t) (hge : AllLabels (0 ≤ ·) t) (hleaves : LeavesAtLabel 0 t)
    {s : OrderedTree ℤ} (hs : s ∈ collectAtLabel 1 t) : IsPosExcursion s := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at hinc
    rw [allLabels_node_iff] at hge
    rw [leavesAtLabel_node_iff] at hleaves
    rw [collectAtLabel_node] at hs
    split_ifs at hs with hl1
    · simp only [List.mem_singleton] at hs; subst hs
      rw [isPosExcursion_def, isWellLabelled_iff]
      exact ⟨⟨hl1, (isWellIncrement_node_iff l cs).mpr hinc⟩,
        (allLabels_node_iff (0 ≤ ·) l cs).mpr hge,
        (leavesAtLabel_node_iff 0 l cs).mpr hleaves⟩
    · rw [List.mem_flatten] at hs
      rcases hs with ⟨ys, hys, hs⟩
      rcases List.mem_map.mp hys with ⟨c, hc, rfl⟩
      exact ih c hc (hinc c hc).2 (hge.2 c hc) (hleaves.2 c hc) hs

theorem isPosExcursion_shift_truncateTree_one {t : OrderedTree ℤ}
    (hinc : IsWellIncrement t) (hge : AllLabels (0 ≤ ·) t) (hl : t.label = 2) :
    IsPosExcursion (shiftTree (-1) (truncateTree 1 t)) := by
  have htr_ge := allLabels_truncateTree_one_pos hge hinc (by omega)
  rw [isPosExcursion_def, isWellLabelled_iff]
  refine ⟨⟨by simp [truncateTree_label, hl],
      isWellIncrement_shiftTree (-1) (isWellIncrement_truncateTree 1 hinc)⟩,
    allLabels_mono (fun _ h ↦ by omega) (allLabels_shiftTree_add (-1) _ htr_ge),
    by simpa using leavesAtLabel_shiftTree_add (-1) 1 _ (leavesAtLabel_truncateTree 1 t)⟩

theorem length_collectAtLabel_one_eq_zeroLabelCount (t : OrderedTree ℤ) :
    (collectAtLabel 1 t).length = zeroLabelCount (shiftTree (-1) (truncateTree 1 t)) := by
  rw [zeroLabelCount_def, show (0 : ℤ) = 1 + (-1) by omega,
    vertexLabelCount_shiftTree (-1) 1, ← firstHitCount_eq_vertexLabelCount_truncateTree]
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [collectAtLabel_node, firstHitCount_node]
    split_ifs with hl1
    · simp
    · rw [List.length_flatten, List.map_map]
      congr 1; exact List.map_congr_left fun c hc ↦ ih c hc

theorem numVertices_collectAtLabel_le (l₀ : ℤ) {t s : OrderedTree ℤ}
    (hs : s ∈ collectAtLabel l₀ t) : numVertices s ≤ numVertices t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [collectAtLabel_node] at hs
    split_ifs at hs with hl
    · simp only [List.mem_singleton] at hs; subst hs; exact le_rfl
    · rw [List.mem_flatten] at hs
      rcases hs with ⟨ys, hys, hs⟩
      rcases List.mem_map.mp hys with ⟨c, hc, rfl⟩
      exact (ih c hc hs).trans (numVertices_mem_lt hc).le

theorem edgeCount_eq_edgeCount_truncate_add_collect {a b : ℤ} {t : OrderedTree ℤ} :
    edgeCount a b t = edgeCount a b (truncateTree 1 t) +
      ((collectAtLabel 1 t).map (edgeCount a b)).sum := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [truncateTree_node, collectAtLabel_node]
    by_cases hl1 : l = 1
    · subst hl1; simp [edgeCount_node]
    · simp only [hl1, ite_false, edgeCount_node]
      have hcp : (cs.map (truncateTree 1)).countP (fun c ↦ decide (l = a ∧ c.label = b)) =
          cs.countP (fun c ↦ decide (l = a ∧ c.label = b)) := by
        rw [List.countP_map]; congr 1; funext c; simp [truncateTree_label]
      rw [hcp, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have hsum : (cs.map (edgeCount a b)).sum =
          (cs.map fun c ↦ edgeCount a b (truncateTree 1 c)).sum +
            (cs.map fun c ↦ ((collectAtLabel 1 c).map (edgeCount a b)).sum).sum := by
        clear hl1 hcp
        induction cs with
        | nil => simp
        | cons c cs' ih' =>
          simp only [List.map_cons, List.sum_cons]
          have hc1 := ih c List.mem_cons_self
          have hc2 := ih' (fun d hd ↦ ih d (List.mem_cons_of_mem _ hd))
          omega
      rw [hsum]
      simp only [List.map_map, Function.comp_def]
      omega

theorem edgeCount_truncate_one_12 :
    ∀ u : OrderedTree ℤ, LeavesAtLabel 1 u →
      edgeCount 1 2 u = 0 ∧ edgeCount 1 1 u = 0 := by
  intro u hleaves
  induction u using OrderedTree.ind with
  | node l cs ih =>
    rw [leavesAtLabel_node_iff] at hleaves
    by_cases hl1 : l = 1
    · have hcs : cs = [] := hleaves.1 hl1
      subst hcs; simp [edgeCount_node]
    · rw [edgeCount_node, edgeCount_node]
      have hcp1 : cs.countP (fun c ↦ decide (l = 1 ∧ c.label = 2)) = 0 :=
        List.countP_eq_zero.mpr fun _ _ ↦ by simp [hl1]
      have hcp2 : cs.countP (fun c ↦ decide (l = 1 ∧ c.label = 1)) = 0 :=
        List.countP_eq_zero.mpr fun _ _ ↦ by simp [hl1]
      have hsum1 : (cs.map (edgeCount 1 2)).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact (ih c hc (hleaves.2 c hc)).1
      have hsum2 : (cs.map (edgeCount 1 1)).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact (ih c hc (hleaves.2 c hc)).2
      omega

private theorem edgeCount_21_truncate_one_aux :
    ∀ u : OrderedTree ℤ, IsWellIncrement u → AllLabels (1 ≤ ·) u → LeavesAtLabel 1 u →
      2 ≤ u.label → edgeCount 2 1 u = vertexLabelCount 1 u := by
  intro u
  induction u using OrderedTree.ind with
  | node l cs ih =>
    intro htr_inc htr_ge htr_leaves htr_lbl
    rw [OrderedTree.label_node] at htr_lbl
    rw [isWellIncrement_node_iff] at htr_inc
    rw [allLabels_node_iff] at htr_ge
    rw [leavesAtLabel_node_iff] at htr_leaves
    rw [edgeCount_node, vertexLabelCount_node]
    have hlne1 : l ≠ 1 := by omega
    simp only [hlne1, ite_false, zero_add]
    have haux : ∀ c ∈ cs, AllLabels (1 ≤ ·) c → IsWellIncrement c → LeavesAtLabel 1 c →
        edgeCount 2 1 c + (if l = 2 ∧ c.label = 1 then 1 else 0) = vertexLabelCount 1 c := by
      intro c hc hgec hincc hlc
      cases c with | node cl ccs =>
        rw [OrderedTree.label_node]
        have hstep := (htr_inc (.node cl ccs) hc).1
        rw [OrderedTree.label_node] at hstep
        by_cases hcl1 : cl = 1
        · subst hcl1
          rw [leavesAtLabel_node_iff] at hlc
          have hccs : ccs = [] := hlc.1 rfl
          subst hccs
          have hl2 : l = 2 := by rcases hstep with h | h | h <;> omega
          simp [edgeCount_node, vertexLabelCount_node, hl2]
        · have hcl2 : 2 ≤ cl := by rw [allLabels_node_iff] at hgec; omega
          have heq := ih (.node cl ccs) hc hincc hgec hlc (by simp [hcl2])
          simp [hcl1, heq]
    have hinc_cs : ∀ d ∈ cs, IsWellIncrement d := fun d hd ↦ (htr_inc d hd).2
    have hge_cs := htr_ge.2
    have hleaves_cs := htr_leaves.2
    clear ih htr_inc htr_ge htr_leaves
    induction cs with
    | nil => simp
    | cons c cs' ih' =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
      have h1 := haux c List.mem_cons_self (hge_cs c List.mem_cons_self)
        (hinc_cs c List.mem_cons_self) (hleaves_cs c List.mem_cons_self)
      have h2 := ih'
        (fun d hd ↦ haux d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ hinc_cs d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ hge_cs d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ hleaves_cs d (List.mem_cons_of_mem _ hd))
      split_ifs at h1 ⊢ <;> omega

theorem edgeCount_21_truncate_one_eq_zeroLabelCount {t : OrderedTree ℤ}
    (hinc : IsWellIncrement t) (hge : AllLabels (0 ≤ ·) t) (hl : t.label = 2) :
    edgeCount 2 1 (truncateTree 1 t) = zeroLabelCount (shiftTree (-1) (truncateTree 1 t)) := by
  have hv_eq : vertexLabelCount 1 (truncateTree 1 t) =
      zeroLabelCount (shiftTree (-1) (truncateTree 1 t)) := by
    rw [zeroLabelCount_def, show (0 : ℤ) = 1 + (-1) by omega,
      vertexLabelCount_shiftTree (-1) 1 (truncateTree 1 t)]
  rw [← hv_eq]
  exact edgeCount_21_truncate_one_aux (truncateTree 1 t)
    (isWellIncrement_truncateTree 1 hinc)
    (allLabels_truncateTree_one_pos hge hinc (by omega))
    (leavesAtLabel_truncateTree 1 t)
    (by rw [truncateTree_label, hl])

theorem zeroLabelCount_eq_collectAtLabel_sum :
    ∀ t : OrderedTree ℤ, AllLabels (0 ≤ ·) t → IsWellIncrement t → 1 ≤ t.label →
      zeroLabelCount t = ((collectAtLabel 1 t).map zeroLabelCount).sum := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hge hinc hl
    rw [OrderedTree.label_node] at hl
    rw [allLabels_node_iff] at hge
    rw [isWellIncrement_node_iff] at hinc
    rw [collectAtLabel_node]
    split_ifs with hl1
    · subst hl1; simp
    · rw [zeroLabelCount_def, vertexLabelCount_node]
      have hne0 : l ≠ 0 := by omega
      simp only [hne0, ite_false, zero_add]
      rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def]
      congr 1
      refine List.map_congr_left fun c hc ↦ ?_
      have hstep := (hinc c hc).1
      rw [← zeroLabelCount_def]
      exact ih c hc (hge.2 c hc) (hinc c hc).2 (by omega)

/-! ### 2. `PosChildVal` and the bijection `posTreeCodeEquiv` -/

/-- Node-slot label for the reduced-tree encoding of a `PosTree`. -/
inductive PosChildVal
  | neg
  | zero
  | pos (τ : PosTree)
  deriving DecidableEq

/-- Underlying `Step` (`-1`, `0`, `+1`) of a `PosChildVal`. -/
def PosChildVal.step : PosChildVal → Step
  | .neg => stepNegOne
  | .zero => stepZero
  | .pos _ => stepPosOne

@[simp]
theorem PosChildVal.step_neg : PosChildVal.neg.step = stepNegOne := by
  unfold PosChildVal.step; rfl

@[simp]
theorem PosChildVal.step_zero : PosChildVal.zero.step = stepZero := by
  unfold PosChildVal.step; rfl

@[simp]
theorem PosChildVal.step_pos (τ : PosTree) : (PosChildVal.pos τ).step = stepPosOne := by
  unfold PosChildVal.step; rfl

/-- Number of sub-excursions encoded below a `PosChildVal` slot. -/
def PosChildVal.slotLen : PosChildVal → ℕ
  | .neg => 0
  | .zero => 1
  | .pos τ => zeroLabelCount τ.1

@[simp]
theorem PosChildVal.slotLen_neg : PosChildVal.neg.slotLen = 0 := by
  unfold PosChildVal.slotLen; rfl

@[simp]
theorem PosChildVal.slotLen_zero : PosChildVal.zero.slotLen = 1 := by
  unfold PosChildVal.slotLen; rfl

@[simp]
theorem PosChildVal.slotLen_pos (τ : PosTree) :
    (PosChildVal.pos τ).slotLen = zeroLabelCount τ.1 := by
  unfold PosChildVal.slotLen; rfl

/-- Total degree of a reduced-tree vertex carrying `u : List PosChildVal`. -/
def posNodeDeg (u : List PosChildVal) : ℕ :=
  (u.map PosChildVal.slotLen).sum

theorem posNodeDeg_def (u : List PosChildVal) :
    posNodeDeg u = (u.map PosChildVal.slotLen).sum := by
  unfold posNodeDeg; rfl

private theorem mem_zip_iff {α β : Type*} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ xs.zip ys ↔ ∃ i, ∃ (_ : i < xs.length) (_ : i < ys.length), (xs[i], ys[i]) = p := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip] at hi
    exact ⟨i, by omega, by omega, by simp [List.getElem_zip]⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩

private def splitBySlot {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitBySlot ns (xs.drop n)

private theorem splitBySlot_length {α : Type*} (lens : List ℕ) (xs : List α) :
    (splitBySlot lens xs).length = lens.length := by
  induction lens generalizing xs with
  | nil => simp [splitBySlot]
  | cons n ns ih => simp [splitBySlot, ih]

private theorem splitBySlot_getElem_length {α : Type*} (lens : List ℕ) (xs : List α)
    (hlen : xs.length = lens.sum) (i : ℕ) (hi : i < lens.length) :
    ((splitBySlot lens xs)[i]'(by rw [splitBySlot_length]; exact hi)).length = lens[i] := by
  induction lens generalizing xs i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      simp only [List.sum_cons] at hlen
      simp [splitBySlot, List.length_take]
      omega
    | succ i' =>
      simp only [List.sum_cons] at hlen
      simp only [splitBySlot, List.getElem_cons_succ, List.length_cons] at hi ⊢
      exact ih (xs.drop n) (by simp [hlen]) i' (by omega)

private theorem splitBySlot_flatten {α : Type*} (lens : List ℕ) (xs : List α)
    (hlen : xs.length = lens.sum) :
    (splitBySlot lens xs).flatten = xs := by
  induction lens generalizing xs with
  | nil => simp [splitBySlot, List.eq_nil_of_length_eq_zero hlen]
  | cons n ns ih =>
    simp only [List.sum_cons] at hlen
    simp only [splitBySlot, List.flatten_cons]
    rw [ih (xs.drop n) (by simp [hlen]), List.take_append_drop]

private theorem splitBySlot_map_flatMap {α : Type*} (ls : List (List α)) :
    splitBySlot (ls.map List.length) ls.flatten = ls := by
  induction ls with
  | nil => simp [splitBySlot]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, splitBySlot]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ih]

private theorem graftAtLabel_one_posTree (τ : PosTree) (subs : List PosTree)
    (hlen : subs.length = zeroLabelCount τ.1) :
    let t₀ := shiftTree 1 τ.1
    let res := (graftAtLabel 1 t₀ (subs.map Subtype.val)).1
    IsWellIncrement res ∧ res.label = 2 ∧ AllLabels (0 ≤ ·) res ∧ LeavesAtLabel 0 res := by
  have hneg := (isPosExcursion_def τ.1).mp τ.2
  have hwl := (isWellLabelled_iff 1 τ.1).mp hneg.1
  have hinc_t0 : IsWellIncrement (shiftTree 1 τ.1) := isWellIncrement_shiftTree 1 hwl.2
  have hlbl_t0 : (shiftTree 1 τ.1).label = 2 := by simp [hwl.1]
  have hge_t0 : AllLabels (1 ≤ ·) (shiftTree 1 τ.1) :=
    allLabels_mono (fun _ h ↦ by omega) (allLabels_shiftTree_add 1 _ hneg.2.1)
  have hleaves_t0 : LeavesAtLabel 1 (shiftTree 1 τ.1) := by
    simpa using leavesAtLabel_shiftTree_add 1 0 τ.1 hneg.2.2
  have hlen' : (subs.map Subtype.val).length = vertexLabelCount 1 (shiftTree 1 τ.1) := by
    have hv := vertexLabelCount_shiftTree 1 0 τ.1
    rw [zero_add] at hv
    rw [List.length_map, hlen, zeroLabelCount_def, hv]
  have hsubs_wl : ∀ s ∈ subs.map Subtype.val, IsWellLabelled 1 s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩
    exact ((isPosExcursion_def s).mp hs').1
  have gp :=
    graftAtLabel_props 1 (shiftTree 1 τ.1) hleaves_t0 (subs.map Subtype.val) hlen' hsubs_wl
  have hinc_res := gp.2.2.1 hinc_t0
  have htr_res := gp.1
  have hlbl_res : (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1.label = 2 := by
    rw [← truncateTree_label 1, htr_res, hlbl_t0]
  have hcol_res := gp.2.1
  have hall_1_0 : ∀ res : OrderedTree ℤ,
      AllLabels (1 ≤ ·) (truncateTree 1 res) →
      (∀ s ∈ collectAtLabel 1 res, IsPosExcursion s) →
      AllLabels (0 ≤ ·) res ∧ LeavesAtLabel 0 res := by
    intro res htr_ge' hcol_pos
    induction res using OrderedTree.ind with
    | node l cs ih =>
      by_cases hl1 : l = 1
      · have hmem : OrderedTree.node l cs ∈ collectAtLabel 1 (OrderedTree.node l cs) := by
          simp [collectAtLabel_node, hl1]
        have hpos := (isPosExcursion_def _).mp (hcol_pos _ hmem)
        exact ⟨hpos.2.1, hpos.2.2⟩
      · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1), allLabels_node_iff]
          at htr_ge'
        rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)] at hcol_pos
        have hsubs : ∀ c ∈ cs, AllLabels (0 ≤ ·) c ∧ LeavesAtLabel 0 c := fun c hc ↦
          ih c hc (htr_ge'.2 (truncateTree 1 c) (List.mem_map_of_mem hc))
            (fun s hs ↦ hcol_pos s (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hc, hs⟩))
        rw [allLabels_node_iff, leavesAtLabel_node_iff]
        exact ⟨⟨by omega, fun c hc ↦ (hsubs c hc).1⟩,
          ⟨fun h ↦ absurd h (by omega), fun c hc ↦ (hsubs c hc).2⟩⟩
  have hge_col := hall_1_0 _ (by rw [htr_res]; exact hge_t0) (by
    rw [hcol_res]; intro s hs
    rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩; exact hs')
  exact ⟨hinc_res, hlbl_res, hge_col.1, hge_col.2⟩

/-- Child slots and sub-excursion lists extracted from a `PosTree` root's children. -/
def posTreeChildrenData :
    (t : PosTree) →
      List (PosChildVal ×
        { subs : List PosTree // ∀ s ∈ subs, numVertices s.1 < numVertices t.1 })
  | ⟨.node l cs, ht_pos⟩ =>
    cs.attach.map fun ⟨c, hc⟩ ↦
      have hc_lt : numVertices c < numVertices (.node l cs) := numVertices_mem_lt hc
      have hwl := (isWellLabelled_iff 1 (.node l cs)).mp ((isPosExcursion_def _).mp ht_pos).1
      have hge := ((isPosExcursion_def _).mp ht_pos).2.1
      have hleaves := ((isPosExcursion_def _).mp ht_pos).2.2
      have hc_inc : IsWellIncrement c :=
        ((isWellIncrement_node_iff l cs).mp hwl.2 c hc).2
      have hc_ge : AllLabels (0 ≤ ·) c := allLabels_ge_child hge hc
      have hc_leaves : LeavesAtLabel 0 c :=
        ((leavesAtLabel_node_iff 0 l cs).mp hleaves).2 c hc
      if h0 : c.label = 0 then (.neg, ⟨[], fun _ h ↦ by simp at h⟩)
      else if h1 : c.label = 1 then
        let c_tree : PosTree := ⟨c, (isPosExcursion_def c).mpr
          ⟨(isWellLabelled_iff 1 c).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
        (.zero, ⟨[c_tree],
          fun s hs ↦ by simp only [List.mem_singleton] at hs; subst hs; exact hc_lt⟩)
      else
        have h2 : c.label = 2 := by
          have hl1 : l = 1 := hwl.1
          have hstep := ((isWellIncrement_node_iff l cs).mp hwl.2 c hc).1
          omega
        let τ : PosTree := ⟨shiftTree (-1) (truncateTree 1 c),
          isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2⟩
        (.pos τ, ⟨(collectAtLabel 1 c).attach.map fun ⟨s, hs⟩ ↦
            ⟨s, isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs⟩,
          fun s hs ↦ by
            rcases List.mem_map.mp hs with ⟨⟨s', hs'⟩, _, rfl⟩
            exact (numVertices_collectAtLabel_le 1 hs').trans_lt hc_lt⟩)

@[simp]
theorem posTreeChildrenData_length {l : ℤ} {cs : List (OrderedTree ℤ)}
    (ht : IsPosExcursion (.node l cs)) :
    (posTreeChildrenData ⟨.node l cs, ht⟩).length = cs.length := by
  unfold posTreeChildrenData
  simp only [List.length_map, List.length_attach]

theorem posTreeChildrenData_getElem_neg {cs : List (OrderedTree ℤ)}
    (ht : IsPosExcursion (.node 1 cs)) {i : ℕ} (hi : i < cs.length)
    (h0 : cs[i].label = 0) :
    ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).1 = .neg ∧
      ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).2.1 = [] := by
  have hi' : i < (posTreeChildrenData ⟨.node 1 cs, ht⟩).length := by simp [hi]
  have h1 : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].1 = .neg := by
    simp only [posTreeChildrenData, List.getElem_map, List.getElem_attach, h0, ↓reduceDIte]
  have h2 : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].2.1 = [] := by
    simp [posTreeChildrenData, h0]
  exact ⟨h1, h2⟩

theorem posTreeChildrenData_getElem_zero {cs : List (OrderedTree ℤ)}
    (ht : IsPosExcursion (.node 1 cs)) {i : ℕ} (hi : i < cs.length)
    (h1 : cs[i].label = 1)
    (hc_inc : IsWellIncrement cs[i]) (hc_ge : AllLabels (0 ≤ ·) cs[i])
    (hc_leaves : LeavesAtLabel 0 cs[i]) :
    ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).1 = .zero ∧
      ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).2.1 =
        [⟨cs[i], (isPosExcursion_def cs[i]).mpr
          ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩] := by
  have hi' : i < (posTreeChildrenData ⟨.node 1 cs, ht⟩).length := by simp [hi]
  have hf : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].1 = .zero := by
    simp [posTreeChildrenData, h1]
  have hs : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].2.1 =
      [⟨cs[i], (isPosExcursion_def cs[i]).mpr
        ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩] := by
    refine List.ext_getElem (by simp [posTreeChildrenData, h1]) fun k hk1 hk2 ↦ ?_
    exact Subtype.ext (by simp [posTreeChildrenData, h1])
  exact ⟨hf, hs⟩

theorem posTreeChildrenData_getElem_pos {cs : List (OrderedTree ℤ)}
    (ht : IsPosExcursion (.node 1 cs)) {i : ℕ} (hi : i < cs.length)
    (h2 : cs[i].label = 2)
    (hc_inc : IsWellIncrement cs[i]) (hc_ge : AllLabels (0 ≤ ·) cs[i])
    (hc_leaves : LeavesAtLabel 0 cs[i]) :
    ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).1 =
        .pos ⟨shiftTree (-1) (truncateTree 1 cs[i]),
          isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2⟩ ∧
      ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).2.1 =
        (collectAtLabel 1 cs[i]).attach.map fun x ↦
          ⟨x.1, isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves x.2⟩ := by
  have hi' : i < (posTreeChildrenData ⟨.node 1 cs, ht⟩).length := by simp [hi]
  have h0 : cs[i].label ≠ 0 := by omega
  have h1 : cs[i].label ≠ 1 := by omega
  have hf : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].1 =
      .pos ⟨shiftTree (-1) (truncateTree 1 cs[i]),
        isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2⟩ := by
    simp only [posTreeChildrenData, List.getElem_map, List.getElem_attach,
      h0, ↓reduceDIte, h1]
  have hs : (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i].2.1 =
      (collectAtLabel 1 cs[i]).attach.map fun x ↦
        ⟨x.1, isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves x.2⟩ := by
    refine List.ext_getElem (by simp [posTreeChildrenData, h0, h1]) fun k hk1 hk2 ↦ ?_
    exact Subtype.ext (by simp [posTreeChildrenData, h0, h1])
  exact ⟨hf, hs⟩

private def posTreeToCodeRaw (t : PosTree) : OrderedTree (List PosChildVal) :=
  let data := posTreeChildrenData t
  .node (data.map Prod.fst)
    (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ posTreeToCodeRaw s)
termination_by numVertices t.1
decreasing_by exact p.2.2 s ‹_›

private theorem posTreeToCodeRaw_eq (t : PosTree) :
    posTreeToCodeRaw t =
      (let data := posTreeChildrenData t
       .node (data.map Prod.fst)
         (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ posTreeToCodeRaw s)) := by
  conv_lhs => unfold posTreeToCodeRaw

private theorem isValidDegTree_posTreeToCodeRaw :
    ∀ n (t : PosTree),
      numVertices t.1 = n → IsValidDegTree posNodeDeg (posTreeToCodeRaw t) := by
  intro n
  refine Nat.strongRecOn n fun n ih t ht_nv ↦ ?_
  subst ht_nv
  rw [posTreeToCodeRaw_eq, isValidDegTree_node]
  let data := posTreeChildrenData t
  constructor
  · dsimp only [posNodeDeg]
    rw [List.length_flatMap, List.map_map]
    congr 1
    refine List.map_congr_left fun p hmem ↦ ?_
    rw [List.length_map, List.length_attach]
    rcases t with ⟨⟨l, cs'⟩, ht_pos⟩
    dsimp only [data, posTreeChildrenData] at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨c, hc⟩, _, heq⟩
    dsimp only at heq
    split_ifs at heq <;> cases heq
    · simp [PosChildVal.slotLen]
    · simp [PosChildVal.slotLen]
    · simp [PosChildVal.slotLen, length_collectAtLabel_one_eq_zeroLabelCount]
  · intro c hc
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨⟨v, ⟨subs, hsubs⟩⟩, hp_mem, hc⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨s, hs⟩, _, rfl⟩
    have hlt : numVertices s.1 < numVertices t.1 := hsubs s hs
    exact ih (numVertices s.1) hlt s rfl

/-- Encode a `PosTree` into a `ValidDegTree (List PosChildVal) posNodeDeg`. -/
def posTreeToCode (t : PosTree) : ValidDegTree (List PosChildVal) posNodeDeg :=
  ⟨posTreeToCodeRaw t, isValidDegTree_posTreeToCodeRaw (numVertices t.1) t rfl⟩

theorem posTreeToCode_eq (t : PosTree) :
    (posTreeToCode t).1 =
      (let data := posTreeChildrenData t
       .node (data.map Prod.fst)
         (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1)) := by
  dsimp only [posTreeToCode]
  exact posTreeToCodeRaw_eq t

private def codeChildToTree
    {n : ℕ}
    (decode : ∀ c : OrderedTree (List PosChildVal),
      IsValidDegTree posNodeDeg c → numVertices c ≤ n → PosTree)
    (v : PosChildVal) (sl : List (OrderedTree (List PosChildVal)))
    (hsl_len : sl.length = v.slotLen)
    (hsl_prop : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n) :
    OrderedTree ℤ :=
  match v with
  | .neg => .node 0 []
  | .zero =>
    have hlen1 : sl.length = 1 := by simpa [PosChildVal.slotLen] using hsl_len
    let c := sl[0]'(by omega)
    (decode c (hsl_prop c (List.getElem_mem _)).1 (hsl_prop c (List.getElem_mem _)).2).1
  | .pos τ =>
    let subs : List PosTree := sl.attach.map fun ⟨c, hc⟩ ↦
      decode c (hsl_prop c hc).1 (hsl_prop c hc).2
    (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1

private theorem codeChildToTree_congr {n : ℕ}
    (decode : ∀ c : OrderedTree (List PosChildVal),
      IsValidDegTree posNodeDeg c → numVertices c ≤ n → PosTree)
    {v₁ v₂ : PosChildVal} {sl : List (OrderedTree (List PosChildVal))}
    (h1 : sl.length = v₁.slotLen)
    (hp1 : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n)
    (h2 : sl.length = v₂.slotLen)
    (hp2 : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n)
    (hv : v₁ = v₂) :
    codeChildToTree decode v₁ sl h1 hp1 = codeChildToTree decode v₂ sl h2 hp2 := by
  subst hv; rfl

private theorem codeChildToTree_neg {n : ℕ}
    (decode : ∀ c : OrderedTree (List PosChildVal),
      IsValidDegTree posNodeDeg c → numVertices c ≤ n → PosTree)
    (sl : List (OrderedTree (List PosChildVal)))
    (hsl : sl.length = PosChildVal.neg.slotLen)
    (hp : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n) :
    codeChildToTree decode .neg sl hsl hp = .node 0 [] := rfl

private theorem codeChildToTree_zero {n : ℕ}
    (decode : ∀ c : OrderedTree (List PosChildVal),
      IsValidDegTree posNodeDeg c → numVertices c ≤ n → PosTree)
    (sl : List (OrderedTree (List PosChildVal)))
    (hsl : sl.length = PosChildVal.zero.slotLen)
    (hp : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n) :
    codeChildToTree decode .zero sl hsl hp =
      (decode (sl[0]'(by simp [PosChildVal.slotLen] at hsl; omega))
        (hp _ (List.getElem_mem _)).1 (hp _ (List.getElem_mem _)).2).1 := rfl

private theorem codeChildToTree_pos {n : ℕ}
    (decode : ∀ c : OrderedTree (List PosChildVal),
      IsValidDegTree posNodeDeg c → numVertices c ≤ n → PosTree)
    (τ : PosTree) (sl : List (OrderedTree (List PosChildVal)))
    (hsl : sl.length = (PosChildVal.pos τ).slotLen)
    (hp : ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n) :
    codeChildToTree decode (.pos τ) sl hsl hp =
      (graftAtLabel 1 (shiftTree 1 τ.1)
        ((sl.attach.map fun ⟨c, hc⟩ ↦ decode c (hp c hc).1 (hp c hc).2).map
          Subtype.val)).1 := rfl

private def codeToPosTreeByFuel :
    ∀ n (t : OrderedTree (List PosChildVal)),
      IsValidDegTree posNodeDeg t → numVertices t ≤ n → PosTree
  | 0, .node _ _, _, hnv => False.elim (by simp [numVertices_node] at hnv)
  | n + 1, .node u cs, hvalid, hnv =>
    have hvalid' := isValidDegTree_node.mp hvalid
    have hlen : cs.length = (u.map PosChildVal.slotLen).sum := hvalid'.1
    let slices := splitBySlot (u.map PosChildVal.slotLen) cs
    let paired := u.zip slices
    have hp_prop :
        ∀ v sl, (v, sl) ∈ paired → sl.length = v.slotLen ∧
          ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n := by
      intro v sl hp
      rcases mem_zip_iff.mp hp with ⟨i, hi1, hi2, hpi⟩
      have hi1' : i < (u.map PosChildVal.slotLen).length := by simpa using hi1
      have hlen_i := splitBySlot_getElem_length (u.map PosChildVal.slotLen) cs hlen i hi1'
      have hflat := splitBySlot_flatten (u.map PosChildVal.slotLen) cs hlen
      have hv_eq : u[i] = v := congrArg Prod.fst hpi
      have hsl_eq : slices[i] = sl := congrArg Prod.snd hpi
      subst hv_eq; subst hsl_eq
      refine ⟨by simpa using hlen_i, fun c hc ↦ ?_⟩
      have hc_cs : c ∈ cs := by
        rw [← hflat]
        exact List.mem_flatten.mpr ⟨slices[i], List.getElem_mem _, hc⟩
      have hlt : numVertices c < numVertices (.node u cs) := numVertices_mem_lt hc_cs
      exact ⟨hvalid'.2 c hc_cs, by omega⟩
    let childTrees : List (OrderedTree ℤ) :=
      paired.attach.map fun p ↦
        codeChildToTree (codeToPosTreeByFuel n) p.1.1 p.1.2
          (hp_prop p.1.1 p.1.2 p.2).1 (hp_prop p.1.1 p.1.2 p.2).2
    ⟨.node 1 childTrees, by
      rw [isPosExcursion_def, isWellLabelled_iff, allLabels_node_iff, leavesAtLabel_node_iff,
        isWellIncrement_node_iff]
      have hch : ∀ c ∈ childTrees,
          (c.label - 1 = -1 ∨ c.label - 1 = 0 ∨ c.label - 1 = 1) ∧
          IsWellIncrement c ∧ AllLabels (0 ≤ ·) c ∧ LeavesAtLabel 0 c := by
        intro c hc
        rw [List.mem_map] at hc
        rcases hc with ⟨⟨⟨v, sl⟩, hp⟩, _, rfl⟩
        cases v with
        | neg =>
          simp [codeChildToTree, OrderedTree.label_node, isWellIncrement_node_iff,
            allLabels_node_iff, leavesAtLabel_node_iff]
        | zero =>
          dsimp only [codeChildToTree]
          have hlen1 : sl.length = 1 := by
            simpa [PosChildVal.slotLen] using (hp_prop .zero sl hp).1
          let c' := sl[0]'(by omega)
          let r := codeToPosTreeByFuel n c'
            (((hp_prop .zero sl hp).2 c' (List.getElem_mem _)).1)
            (((hp_prop .zero sl hp).2 c' (List.getElem_mem _)).2)
          have hr := (isPosExcursion_def r.1).mp r.2
          have hwl := (isWellLabelled_iff 1 r.1).mp hr.1
          exact ⟨by rw [hwl.1]; simp, hwl.2, hr.2.1, hr.2.2⟩
        | pos τ =>
          dsimp only [codeChildToTree]
          let subs : List PosTree := sl.attach.map fun ⟨c', hc'⟩ ↦
            codeToPosTreeByFuel n c' (((hp_prop (.pos τ) sl hp).2 c' hc').1)
              (((hp_prop (.pos τ) sl hp).2 c' hc').2)
          have hlen_sub : subs.length = zeroLabelCount τ.1 := by
            rw [List.length_map, List.length_attach]
            simpa [PosChildVal.slotLen] using (hp_prop (.pos τ) sl hp).1
          have hg := graftAtLabel_one_posTree τ subs hlen_sub
          exact ⟨by rw [hg.2.1]; simp, hg.1, hg.2.2.1, hg.2.2.2⟩
      exact ⟨⟨rfl, fun c hc ↦ ⟨(hch c hc).1, (hch c hc).2.1⟩⟩,
        ⟨by omega, fun c hc ↦ (hch c hc).2.2.1⟩,
        ⟨fun h ↦ by simp at h, fun c hc ↦ (hch c hc).2.2.2⟩⟩⟩

/-- Decode a `ValidDegTree (List PosChildVal) posNodeDeg` back to a `PosTree`. -/
def codeToPosTree (u : ValidDegTree (List PosChildVal) posNodeDeg) : PosTree :=
  codeToPosTreeByFuel (numVertices u.1) u.1 u.2 le_rfl

private theorem codeToPosTree_left_inv_aux :
    ∀ m (t : PosTree), numVertices t.1 = m →
      ∀ n (hn : numVertices (posTreeToCode t).1 ≤ n),
        codeToPosTreeByFuel n (posTreeToCode t).1 (posTreeToCode t).2 hn = t := by
  intro m
  refine Nat.strongRecOn m fun m ih t ht_nv n hn ↦ ?_
  subst ht_nv
  rcases t with ⟨t_val, ht_pos⟩
  cases t_val with
  | node l cs =>
    have hl1 : l = 1 :=
      ((isWellLabelled_iff 1 (.node l cs)).mp ((isPosExcursion_def _).mp ht_pos).1).1
    subst hl1
    have heq_code := posTreeToCode_eq ⟨.node 1 cs, ht_pos⟩
    have hpos_nv : 0 < numVertices (posTreeToCode ⟨.node 1 cs, ht_pos⟩).1 := by
      rw [heq_code, numVertices_node]; omega
    cases n with
    | zero => omega
    | succ n' =>
      apply Subtype.ext
      let data := posTreeChildrenData ⟨.node 1 cs, ht_pos⟩
      have hdata_len : data.length = cs.length := by simp [data, posTreeChildrenData]
      let ls := data.map fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1
      have hlen_map :
          (data.map Prod.fst).map PosChildVal.slotLen = ls.map List.length := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun p hp ↦ ?_
        dsimp only [Function.comp_def, ls]
        rw [List.length_map, List.length_attach]
        dsimp only [data, posTreeChildrenData] at hp
        rw [List.mem_map] at hp
        rcases hp with ⟨⟨c, hc⟩, _, heq⟩
        dsimp only at heq
        split_ifs at heq <;> cases heq
        · simp [PosChildVal.slotLen]
        · simp [PosChildVal.slotLen]
        · simp [PosChildVal.slotLen, length_collectAtLabel_one_eq_zeroLabelCount]
      have hflat_ls :
          (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1) =
            ls.flatten := by
        rw [list_flatMap_eq_flatten_map]
      have hsplit :
          splitBySlot ((data.map Prod.fst).map PosChildVal.slotLen)
            (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦
              (posTreeToCode s).1) = ls := by
        rw [hflat_ls, hlen_map, splitBySlot_map_flatMap]
      have hlen_paired :
          ((data.map Prod.fst).zip (splitBySlot ((data.map Prod.fst).map PosChildVal.slotLen)
            (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦
              (posTreeToCode s).1))).length =
          cs.length := by
        rw [List.length_zip, hsplit, List.length_map, List.length_map, min_self, hdata_len]
      have hstep_eq :
          (codeToPosTreeByFuel (n' + 1) (posTreeToCode ⟨.node 1 cs, ht_pos⟩).1
              (posTreeToCode ⟨.node 1 cs, ht_pos⟩).2 hn).1 =
            (codeToPosTreeByFuel (n' + 1)
              (.node (data.map Prod.fst)
                (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1))
              (by rw [← heq_code]; exact (posTreeToCode ⟨.node 1 cs, ht_pos⟩).2)
              (by rw [← heq_code]; exact hn)).1 := by
        congr 2
      rw [hstep_eq]
      dsimp only [codeToPosTreeByFuel]
      congr 1
      refine List.ext_getElem (by
        simp only [List.length_map, List.length_attach]; exact hlen_paired) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_attach]
      have hi_data : i < data.length := by simpa [hdata_len] using hi2
      have hi_ls : i < ls.length := by simpa [ls] using hi_data
      have hpair_eq :
          ((data.map Prod.fst).zip (splitBySlot ((data.map Prod.fst).map PosChildVal.slotLen)
            (data.flatMap fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦
              (posTreeToCode s).1)))[i]'(by
              rw [hlen_paired]; exact hi2) =
          (data[i].1, ls[i]) := by
        simp only [hsplit, List.getElem_zip, List.getElem_map]
      have hcongr_child :
          ∀ {v₁ v₂ : PosChildVal} {sl₁ sl₂ : List (OrderedTree (List PosChildVal))}
          (h1 : sl₁.length = v₁.slotLen)
          (h2 : ∀ c ∈ sl₁, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n')
          (h1' : sl₂.length = v₂.slotLen)
          (h2' : ∀ c ∈ sl₂, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n'),
          (v₁, sl₁) = (v₂, sl₂) →
          codeChildToTree (codeToPosTreeByFuel n') v₁ sl₁ h1 h2 =
            codeChildToTree (codeToPosTreeByFuel n') v₂ sl₂ h1' h2' := by
        intro v₁ v₂ sl₁ sl₂ h1 h2 h1' h2' heq
        cases heq; rfl
      have hc_mem : cs[i] ∈ cs := List.getElem_mem _
      have hinc_cs := (isWellIncrement_node_iff 1 cs).mp
        ((isWellLabelled_iff 1 (.node 1 cs)).mp ((isPosExcursion_def _).mp ht_pos).1).2
      have hstep := (hinc_cs cs[i] hc_mem).1
      have hge := ((isPosExcursion_def _).mp ht_pos).2.1
      have hleaves := ((isPosExcursion_def _).mp ht_pos).2.2
      have hc_ge : AllLabels (0 ≤ ·) cs[i] := allLabels_ge_child hge hc_mem
      have hc_inc : IsWellIncrement cs[i] := (hinc_cs cs[i] hc_mem).2
      have hc_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 1 cs).mp hleaves).2 cs[i] hc_mem
      by_cases h0 : cs[i].label = 0
      · have hp_neg : data[i].1 = .neg ∧ ls[i] = [] := by
          have hfst : data[i].1 = .neg := by
            simp only [data, posTreeChildrenData, List.getElem_map, List.getElem_attach,
              h0, ↓reduceDIte]
          have hsnd : ls[i] = [] := by
            have hdata_2 : data[i].2.1 = [] := by
              simp [data, posTreeChildrenData, h0]
            have hls_eq : ls[i] = data[i].2.1.attach.map (fun x ↦ (posTreeToCode x.1).1) := by
              dsimp only [ls]; rw [List.getElem_map]
            rw [hls_eq]
            simp [hdata_2]
          exact ⟨hfst, hsnd⟩
        trans codeChildToTree (codeToPosTreeByFuel n') .neg []
            (by simp [PosChildVal.slotLen]) (fun _ h ↦ by simp at h)
        · exact hcongr_child _ _ (by simp [PosChildVal.slotLen]) (fun _ h ↦ by simp at h)
            (hpair_eq.trans (Prod.ext hp_neg.1 hp_neg.2))
        simp only [codeChildToTree]
        cases hci : cs[i] with | node cl ccs =>
          rw [hci, OrderedTree.label_node] at h0
          rw [hci, leavesAtLabel_node_iff] at hc_leaves
          have := hc_leaves.1 h0
          simp [h0, this]
      · by_cases h1 : cs[i].label = 1
        · let c_tree : PosTree := ⟨cs[i], (isPosExcursion_def cs[i]).mpr
            ⟨(isWellLabelled_iff 1 cs[i]).mpr ⟨h1, hc_inc⟩, hc_ge, hc_leaves⟩⟩
          have hp_zero : data[i].1 = .zero ∧ ls[i] = [(posTreeToCode c_tree).1] := by
            have hfst : data[i].1 = .zero := by
              simp [data, posTreeChildrenData, h1]
            have hsnd : ls[i] = [(posTreeToCode c_tree).1] := by
              have hdata_2 : data[i].2.1 = [c_tree] := by
                refine List.ext_getElem (by
                    simp [data, posTreeChildrenData, h1]) fun k hk1 hk2 ↦ ?_
                exact Subtype.ext (by simp [data, posTreeChildrenData, h1, c_tree])
              have hls_eq : ls[i] = data[i].2.1.attach.map (fun x ↦ (posTreeToCode x.1).1) := by
                dsimp only [ls]; rw [List.getElem_map]
              have hcongr_l : ∀ {l₁ l₂ : List PosTree}, l₁ = l₂ →
                  l₁.attach.map (fun x ↦ (posTreeToCode x.1).1) =
                    l₂.attach.map (fun x ↦ (posTreeToCode x.1).1) := by
                intro l₁ l₂ hl; subst hl; rfl
              rw [hls_eq, hcongr_l hdata_2]
              rfl
            exact ⟨hfst, hsnd⟩
          have hc_le_n' : numVertices (posTreeToCode c_tree).1 ≤ n' := by
            have hmem_flat : (posTreeToCode c_tree).1 ∈
                (data.flatMap fun p ↦
                  p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1) := by
              rw [hflat_ls]; exact List.mem_flatten.mpr ⟨ls[i], List.getElem_mem hi_ls, by
                rw [hp_zero.2]; exact List.mem_singleton_self _⟩
            have hlt_nv : numVertices (posTreeToCode c_tree).1 <
                numVertices (posTreeToCode ⟨.node 1 cs, ht_pos⟩).1 := by
              rw [heq_code]; exact numVertices_mem_lt hmem_flat
            omega
          have hprop_zero : ∀ c ∈ [(posTreeToCode c_tree).1],
              IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n' := by
            intro c hc
            simp only [List.mem_singleton] at hc; subst hc
            exact ⟨(posTreeToCode c_tree).2, hc_le_n'⟩
          trans codeChildToTree (codeToPosTreeByFuel n') .zero [(posTreeToCode c_tree).1]
              (by simp [PosChildVal.slotLen]) hprop_zero
          · exact hcongr_child _ _ (by simp [PosChildVal.slotLen]) hprop_zero
              (hpair_eq.trans (Prod.ext hp_zero.1 hp_zero.2))
          simp only [codeChildToTree]
          have hlt : numVertices c_tree.1 < numVertices (.node 1 cs) := numVertices_mem_lt hc_mem
          exact congrArg Subtype.val (ih (numVertices c_tree.1) hlt c_tree rfl n' hc_le_n')
        · have h2 : cs[i].label = 2 := by omega
          let τ : PosTree := ⟨shiftTree (-1) (truncateTree 1 cs[i]),
            isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2⟩
          let subs_pos : List PosTree := (collectAtLabel 1 cs[i]).attach.map fun ⟨s, hs⟩ ↦
            ⟨s, isPosExcursion_of_mem_collectAtLabel_one hc_inc hc_ge hc_leaves hs⟩
          have hp_pos : data[i].1 = .pos τ ∧
              ls[i] = subs_pos.map (fun s ↦ (posTreeToCode s).1) := by
            have hfst : data[i].1 = .pos τ := by
              simp only [data, posTreeChildrenData, List.getElem_map, List.getElem_attach,
                h0, ↓reduceDIte, h1]
              rfl
            have hsnd : ls[i] = subs_pos.map (fun s ↦ (posTreeToCode s).1) := by
              have hdata_2 : data[i].2.1 = subs_pos := by
                refine List.ext_getElem (by
                    simp [data, posTreeChildrenData, h0, h1, subs_pos]) fun k hk1 hk2 ↦ ?_
                exact Subtype.ext (by simp [data, posTreeChildrenData, h0, h1, subs_pos])
              have hls_eq : ls[i] = data[i].2.1.attach.map (fun x ↦ (posTreeToCode x.1).1) := by
                dsimp only [ls]; rw [List.getElem_map]
              rw [hls_eq]
              refine List.ext_getElem (by simp [hdata_2]) fun k hk1 hk2 ↦ ?_
              simp only [List.getElem_map, List.getElem_attach]
              exact congrArg (fun p : PosTree ↦ (posTreeToCode p).1)
                (Subtype.ext (by simp [hdata_2]))
            exact ⟨hfst, hsnd⟩
          have hprop_subs : ∀ c ∈ subs_pos.map (fun s ↦ (posTreeToCode s).1),
              IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n' := by
            intro c hc
            have hc_mem_flat : c ∈
                (data.flatMap fun p ↦
                  p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1) := by
              rw [hflat_ls]; exact List.mem_flatten.mpr ⟨ls[i], List.getElem_mem hi_ls, by
                rw [hp_pos.2]; exact hc⟩
            have hlt_nv : numVertices c <
                numVertices (posTreeToCode ⟨.node 1 cs, ht_pos⟩).1 := by
              rw [heq_code]; exact numVertices_mem_lt hc_mem_flat
            rcases List.mem_map.mp hc with ⟨s, _, rfl⟩
            exact ⟨(posTreeToCode s).2, by omega⟩
          have hslot_pos : (subs_pos.map (fun s ↦ (posTreeToCode s).1)).length =
              (PosChildVal.pos τ).slotLen := by
            simp [PosChildVal.slotLen, subs_pos, τ, length_collectAtLabel_one_eq_zeroLabelCount]
          trans codeChildToTree (codeToPosTreeByFuel n') (.pos τ)
              (subs_pos.map fun s ↦ (posTreeToCode s).1) hslot_pos hprop_subs
          · exact hcongr_child _ _ hslot_pos hprop_subs
              (hpair_eq.trans (Prod.ext hp_pos.1 hp_pos.2))
          simp only [codeChildToTree]
          have hsubs_eq :
              ((subs_pos.map (fun s ↦ (posTreeToCode s).1)).attach.map (fun ⟨c, hc⟩ ↦
                codeToPosTreeByFuel n' c (hprop_subs c hc).1 (hprop_subs c hc).2)).map
                  Subtype.val = collectAtLabel 1 cs[i] := by
            refine List.ext_getElem (by simp [subs_pos]) fun j hj1 hj2 ↦ ?_
            simp only [List.getElem_map, List.getElem_attach]
            let s := subs_pos[j]'(by simpa [subs_pos] using hj2)
            have hs_mem : s.1 ∈ collectAtLabel 1 cs[i] := by
              have := List.getElem_mem (l := subs_pos) (n := j) (h := by simpa [subs_pos] using hj2)
              dsimp only [subs_pos] at this
              rw [List.mem_map] at this
              rcases this with ⟨⟨u, hu⟩, _, heq⟩
              have hu' : s.1 = u := congrArg Subtype.val heq.symm
              rwa [hu']
            have hlt : numVertices s.1 < numVertices (.node 1 cs) :=
              (numVertices_collectAtLabel_le 1 hs_mem).trans_lt (numVertices_mem_lt hc_mem)
            have hs_val : s.1 = (collectAtLabel 1 cs[i])[j]'(by simpa [subs_pos] using hj2) := by
              simp [s, subs_pos]
            rw [← hs_val]
            exact congrArg Subtype.val (ih (numVertices s.1) hlt s rfl n' _)
          rw [hsubs_eq]
          have hτ_eq : shiftTree 1 τ.1 = truncateTree 1 cs[i] := by
            simp [τ, shiftTree_shiftTree]
          rw [hτ_eq]
          exact congrArg Prod.fst (graftAtLabel_roundtrip 1 cs[i])

private theorem posTreeToCode_right_inv_aux :
    ∀ u_val : OrderedTree (List PosChildVal),
      ∀ (hu_val : IsValidDegTree posNodeDeg u_val) (n : ℕ) (hn : numVertices u_val ≤ n),
        posTreeToCode (codeToPosTreeByFuel n u_val hu_val hn) = ⟨u_val, hu_val⟩ := by
  intro u_val
  induction u_val using OrderedTree.ind with
  | node v cs ih =>
    intro hu_val n hn
    cases n with
    | zero => exfalso; simp [numVertices_node] at hn
    | succ n' =>
      have hv' := isValidDegTree_node.mp hu_val
      have hlen : cs.length = (v.map PosChildVal.slotLen).sum := hv'.1
      let slices := splitBySlot (v.map PosChildVal.slotLen) cs
      let paired := v.zip slices
      have hlen_slices : slices.length = v.length := by simp [slices, splitBySlot_length]
      have hlen_paired : paired.length = v.length := by simp [paired, hlen_slices]
      have hp_prop :
          ∀ w sl, (w, sl) ∈ paired → sl.length = w.slotLen ∧
            ∀ c ∈ sl, IsValidDegTree posNodeDeg c ∧ numVertices c ≤ n' := by
        intro w sl hp
        rcases mem_zip_iff.mp hp with ⟨i, hi1, hi2, hpi⟩
        have hi1' : i < (v.map PosChildVal.slotLen).length := by simpa using hi1
        have hlen_i := splitBySlot_getElem_length (v.map PosChildVal.slotLen) cs hlen i hi1'
        have hflat := splitBySlot_flatten (v.map PosChildVal.slotLen) cs hlen
        have hw_eq : v[i] = w := congrArg Prod.fst hpi
        have hsl_eq : slices[i] = sl := congrArg Prod.snd hpi
        subst hw_eq; subst hsl_eq
        refine ⟨by simpa using hlen_i, fun c hc ↦ ?_⟩
        have hc_cs : c ∈ cs := by
          rw [← hflat]
          exact List.mem_flatten.mpr ⟨slices[i], List.getElem_mem _, hc⟩
        have hlt : numVertices c < numVertices (.node v cs) := numVertices_mem_lt hc_cs
        exact ⟨hv'.2 c hc_cs, by omega⟩
      apply Subtype.ext
      rw [posTreeToCode_eq]
      dsimp only [codeToPosTreeByFuel]
      let childTrees : List (OrderedTree ℤ) :=
        paired.attach.map fun p ↦
          codeChildToTree (codeToPosTreeByFuel n') p.1.1 p.1.2
            (hp_prop p.1.1 p.1.2 p.2).1 (hp_prop p.1.1 p.1.2 p.2).2
      have hct_pos_exc : IsPosExcursion (.node 1 childTrees) :=
        (codeToPosTreeByFuel (n' + 1) (.node v cs) hu_val hn).2
      have hct_len : childTrees.length = v.length := by simp [childTrees, hlen_paired]
      have hdata_fst :
          (posTreeChildrenData ⟨.node 1 childTrees, hct_pos_exc⟩).map Prod.fst = v := by
        dsimp only [posTreeChildrenData]
        rw [List.map_map]
        refine List.ext_getElem (by simp [hct_len]) fun i hi1 hi2 ↦ ?_
        dsimp only [Function.comp_def]
        rw [List.getElem_map, List.getElem_attach]
        have hp_i : (v[i], slices[i]'(by omega)) ∈ paired :=
          mem_zip_iff.mpr ⟨i, by omega, by omega, rfl⟩
        have hprop_i := hp_prop (v[i]) (slices[i]'(by omega)) hp_i
        have hct_i : childTrees[i]'(by omega) =
            codeChildToTree (codeToPosTreeByFuel n') (v[i]) (slices[i]'(by omega))
              hprop_i.1 hprop_i.2 := by
          simp [childTrees, paired, List.getElem_zip]
        cases hv_i : v[i] with
        | neg =>
          have hct_neg : childTrees[i]'(by omega) = .node 0 [] := by
            rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _
              (by rw [← hv_i]; exact hprop_i.1) hprop_i.2 hv_i,
              codeChildToTree_neg]
          have hlbl0 : (childTrees[i]'(by omega)).label = 0 := by
            rw [hct_neg, OrderedTree.label_node]
          simp only [hlbl0]
          split_ifs <;> first | omega | rfl
        | zero =>
          have hlen1 : (slices[i]'(by omega)).length = PosChildVal.zero.slotLen := by
            rw [← hv_i]; exact hprop_i.1
          let c' := (slices[i]'(by omega))[0]'(by
            simp only [PosChildVal.slotLen] at hlen1; omega)
          have hct_zero : childTrees[i]'(by omega) =
              (codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                (hprop_i.2 c' (List.getElem_mem _)).2).1 := by
            rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _ hlen1 hprop_i.2 hv_i,
              codeChildToTree_zero]
          have hwl1 : ((codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
              (hprop_i.2 c' (List.getElem_mem _)).2).1).label = 1 :=
            ((isWellLabelled_iff 1 _).mp ((isPosExcursion_def _).mp
              (codeToPosTreeByFuel n' c' _ _).2).1).1
          have hlbl1 : (childTrees[i]'(by omega)).label = 1 := by
            rw [hct_zero]; exact hwl1
          simp only [hlbl1]
          split_ifs <;> first | omega | rfl
        | pos τ =>
          let subs : List PosTree := (slices[i]'(by omega)).attach.map fun ⟨c', hc'⟩ ↦
            codeToPosTreeByFuel n' c' (hprop_i.2 c' hc').1 (hprop_i.2 c' hc').2
          have hlen_sub : subs.length = zeroLabelCount τ.1 := by
            rw [List.length_map, List.length_attach]
            simpa [hv_i, PosChildVal.slotLen] using hprop_i.1
          have hlen_pos : (slices[i]'(by omega)).length = (PosChildVal.pos τ).slotLen := by
            rw [← hv_i]; exact hprop_i.1
          have hct_pos : childTrees[i]'(by omega) =
              (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1 := by
            rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _ hlen_pos hprop_i.2 hv_i,
              codeChildToTree_pos]
          have hg := graftAtLabel_one_posTree τ subs hlen_sub
          have hlbl2 : (childTrees[i]'(by omega)).label = 2 := by
            rw [hct_pos]; exact hg.2.1
          have htr_eq : truncateTree 1 (childTrees[i]'(by omega)) = shiftTree 1 τ.1 := by
            rw [hct_pos]
            have hlen' : (subs.map Subtype.val).length = vertexLabelCount 1 (shiftTree 1 τ.1) := by
              have hv := vertexLabelCount_shiftTree 1 0 τ.1; rw [zero_add] at hv
              rw [List.length_map, hlen_sub, zeroLabelCount_def, hv]
            have hleaves_t0 : LeavesAtLabel 1 (shiftTree 1 τ.1) := by
              simpa using
                leavesAtLabel_shiftTree_add 1 0 τ.1 ((isPosExcursion_def τ.1).mp τ.2).2.2
            have hsubs_wl : ∀ s ∈ subs.map Subtype.val, IsWellLabelled 1 s := fun s hs ↦ by
              rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩
              exact ((isPosExcursion_def s).mp hs').1
            exact (graftAtLabel_props 1 (shiftTree 1 τ.1) hleaves_t0
              (subs.map Subtype.val) hlen' hsubs_wl).1
          simp only [hlbl2]
          split_ifs
          · omega
          · omega
          · refine congrArg PosChildVal.pos (Subtype.ext ?_)
            dsimp only; rw [htr_eq, shiftTree_shiftTree, neg_add_cancel, shiftTree_zero]
      have hcs_eq :
          ((posTreeChildrenData ⟨.node 1 childTrees, hct_pos_exc⟩).flatMap
            fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1) = cs := by
        have hflat := splitBySlot_flatten (v.map PosChildVal.slotLen) cs hlen
        rw [← hflat]
        have heq_slices :
            (posTreeChildrenData ⟨.node 1 childTrees, hct_pos_exc⟩).map
              (fun p ↦ p.2.1.attach.map fun ⟨s, _⟩ ↦ (posTreeToCode s).1) = slices := by
          dsimp only [posTreeChildrenData]
          refine List.ext_getElem (by simp [hct_len, hlen_slices]) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_map, List.getElem_map, List.getElem_attach]
          dsimp only
          have hp_i : (v[i], slices[i]'(by omega)) ∈ paired :=
            mem_zip_iff.mpr ⟨i, by omega, by omega, rfl⟩
          have hprop_i := hp_prop (v[i]) (slices[i]'(by omega)) hp_i
          have hct_i : childTrees[i]'(by omega) =
              codeChildToTree (codeToPosTreeByFuel n') (v[i]) (slices[i]'(by omega))
                hprop_i.1 hprop_i.2 := by
            simp [childTrees, paired, List.getElem_zip]
          have hmem_slice : ∀ c ∈ slices[i]'(by omega), c ∈ cs := fun c hc ↦ by
            rw [← hflat]
            exact List.mem_flatten.mpr ⟨slices[i]'(by omega), List.getElem_mem _, hc⟩
          cases hv_i : v[i] with
          | neg =>
            have hct_neg : childTrees[i]'(by omega) = .node 0 [] := by
              rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _
                (by rw [← hv_i]; exact hprop_i.1) hprop_i.2 hv_i,
                codeChildToTree_neg]
            have hlbl0 : (childTrees[i]'(by omega)).label = 0 := by
              rw [hct_neg, OrderedTree.label_node]
            have hsl0 : slices[i]'(by omega) = [] := List.eq_nil_of_length_eq_zero (by
              simpa [hv_i, PosChildVal.slotLen] using hprop_i.1)
            rw [dite_eq_left hlbl0, hsl0]
            rfl
          | zero =>
            have hlen1 : (slices[i]'(by omega)).length = PosChildVal.zero.slotLen := by
              rw [← hv_i]; exact hprop_i.1
            let c' := (slices[i]'(by omega))[0]'(by
              simp only [PosChildVal.slotLen] at hlen1; omega)
            have hct_zero : childTrees[i]'(by omega) =
                (codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                  (hprop_i.2 c' (List.getElem_mem _)).2).1 := by
              rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _ hlen1 hprop_i.2 hv_i,
                codeChildToTree_zero]
            have hwl1 : ((codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                (hprop_i.2 c' (List.getElem_mem _)).2).1).label = 1 :=
              ((isWellLabelled_iff 1 _).mp ((isPosExcursion_def _).mp
                (codeToPosTreeByFuel n' c' _ _).2).1).1
            have hlbl1 : (childTrees[i]'(by omega)).label = 1 := by
              rw [hct_zero]; exact hwl1
            have ih_c' := ih c' (hmem_slice c' (List.getElem_mem _))
              (hprop_i.2 c' (List.getElem_mem _)).1 n' (hprop_i.2 c' (List.getElem_mem _)).2
            have hct_exc : IsPosExcursion (childTrees[i]'(by omega)) := by
              rw [hct_zero]; exact (codeToPosTreeByFuel n' c' _ _).2
            have hpt_eq : (⟨childTrees[i]'(by omega), hct_exc⟩ : PosTree) =
                codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                  (hprop_i.2 c' (List.getElem_mem _)).2 :=
              Subtype.ext hct_zero
            have hres_pt : (posTreeToCode ⟨childTrees[i]'(by omega), hct_exc⟩).1 = c' :=
              (congrArg (fun p : PosTree ↦ (posTreeToCode p).1) hpt_eq).trans
                (congrArg Subtype.val ih_c')
            have hsl_eq : slices[i]'(by omega) = [c'] := by
              dsimp only [PosChildVal.slotLen] at hlen1
              rcases List.length_eq_one_iff.mp hlen1 with ⟨a, ha⟩
              have hac : a = c' := by simp [c', ha]
              rw [ha, hac]
            rw [dite_eq_right (by rw [hlbl1]; omega), dite_eq_left hlbl1, hsl_eq]
            dsimp only [List.attach, List.attachWith, List.map_pmap, List.pmap]
            exact congrArg (fun x ↦ [x]) hres_pt
          | pos τ =>
            let subs : List PosTree := (slices[i]'(by omega)).attach.map fun ⟨c', hc'⟩ ↦
              codeToPosTreeByFuel n' c' (hprop_i.2 c' hc').1 (hprop_i.2 c' hc').2
            have hlen_sub : subs.length = zeroLabelCount τ.1 := by
              rw [List.length_map, List.length_attach]
              simpa [hv_i, PosChildVal.slotLen] using hprop_i.1
            have hlen_pos : (slices[i]'(by omega)).length = (PosChildVal.pos τ).slotLen := by
              rw [← hv_i]; exact hprop_i.1
            have hct_pos : childTrees[i]'(by omega) =
                (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1 := by
              rw [hct_i, codeChildToTree_congr (codeToPosTreeByFuel n') _ _ hlen_pos hprop_i.2 hv_i,
                codeChildToTree_pos]
            have hg := graftAtLabel_one_posTree τ subs hlen_sub
            have hlbl2 : (childTrees[i]'(by omega)).label = 2 := by
              rw [hct_pos]; exact hg.2.1
            have hcol_eq :
                collectAtLabel 1 (childTrees[i]'(by omega)) = subs.map Subtype.val := by
              rw [hct_pos]
              have hlen' :
                  (subs.map Subtype.val).length = vertexLabelCount 1 (shiftTree 1 τ.1) := by
                have hv := vertexLabelCount_shiftTree 1 0 τ.1; rw [zero_add] at hv
                rw [List.length_map, hlen_sub, zeroLabelCount_def, hv]
              have hleaves_t0 : LeavesAtLabel 1 (shiftTree 1 τ.1) := by
                simpa using leavesAtLabel_shiftTree_add 1 0 τ.1
                  ((isPosExcursion_def τ.1).mp τ.2).2.2
              have hsubs_wl : ∀ s ∈ subs.map Subtype.val, IsWellLabelled 1 s := fun s hs ↦ by
                rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩
                exact ((isPosExcursion_def s).mp hs').1
              exact (graftAtLabel_props 1 (shiftTree 1 τ.1) hleaves_t0
                (subs.map Subtype.val) hlen' hsubs_wl).2.1
            rw [dite_eq_right (by rw [hlbl2]; omega), dite_eq_right (by rw [hlbl2]; omega)]
            dsimp only
            refine List.ext_getElem (by simp [hcol_eq, subs]) fun j hj1 hj2 ↦ ?_
            simp only [List.getElem_map, List.getElem_attach]
            let c' := (slices[i]'(by omega))[j]'(by simpa using hj2)
            have ih_c' := ih c' (hmem_slice c' (List.getElem_mem _))
              (hprop_i.2 c' (List.getElem_mem _)).1 n' (hprop_i.2 c' (List.getElem_mem _)).2
            have hcol_j : (collectAtLabel 1 (childTrees[i]'(by omega)))[j]'(by
                simpa [hcol_eq, subs] using hj2) =
                (codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                  (hprop_i.2 c' (List.getElem_mem _)).2).1 := by
              simp [hcol_eq, subs, c']
            have hcol_exc : IsPosExcursion ((collectAtLabel 1 (childTrees[i]'(by omega)))[j]'(by
                simpa [hcol_eq, subs] using hj2)) := by
              rw [hcol_j]; exact (codeToPosTreeByFuel n' c' _ _).2
            have hpt_eq : (⟨(collectAtLabel 1 (childTrees[i]'(by omega)))[j]'(by
                simpa [hcol_eq, subs] using hj2), hcol_exc⟩ : PosTree) =
                codeToPosTreeByFuel n' c' (hprop_i.2 c' (List.getElem_mem _)).1
                  (hprop_i.2 c' (List.getElem_mem _)).2 := Subtype.ext hcol_j
            exact (congrArg (fun p : PosTree ↦ (posTreeToCode p).1) hpt_eq).trans
              (congrArg Subtype.val ih_c')
        rw [list_flatMap_eq_flatten_map, heq_slices]
      exact (OrderedTree.node.injEq _ _ _ _).mpr ⟨hdata_fst, hcs_eq⟩

/-- Weight- and profile-preserving bijection between positive excursions `PosTree` and
degree-valid reduced code trees `ValidDegTree (List PosChildVal) posNodeDeg`. -/
def posTreeCodeEquiv : PosTree ≃ ValidDegTree (List PosChildVal) posNodeDeg where
  toFun := posTreeToCode
  invFun := codeToPosTree
  left_inv t :=
    codeToPosTree_left_inv_aux (numVertices t.1) t rfl (numVertices (posTreeToCode t).1) le_rfl
  right_inv u := posTreeToCode_right_inv_aux u.1 u.2 (numVertices u.1) le_rfl

end

end Papers.arxiv_2611_12525
