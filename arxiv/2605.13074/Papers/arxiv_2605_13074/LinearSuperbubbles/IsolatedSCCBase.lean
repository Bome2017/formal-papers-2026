module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.LocalShortcutSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungCorrectness
import Mathlib.Tactic.Linarith

/-!
# Isolated-SCC Non-Interior Witnesses: Dominator Splitting, Feedback Arc, and Split Cut

Foundational lemmas for Engine 3c (`IsolatedSCCSpec.lean`) of the linear-time weak superbubble
algorithm (`lem:linear-superbubbles`, `main.tex:704-707`):

* `Papers.«arxiv-2605.13074».IsNotInteriorWitness`: predicate that `C[rLoc]` is never a strict
  interior vertex of any weak superbubble `(C[s], C[t])` in `G`.
* `Papers.«arxiv-2605.13074».dominator_splits_weakSuperbubble`: no strict interior vertex of a
  weak superbubble `(u, v)` can lie on every simple `u`–`v` dipath.
* `Papers.«arxiv-2605.13074».isNotInteriorWitness_of_isFeedbackArc`: any endpoint of a size-1
  feedback arc of the induced multigraph `M` is a valid non-interior witness.
* `Papers.«arxiv-2605.13074».splitCutSet_of_weakSuperbubble`: every weak superbubble `(C[s], C[t])`
  induces an acyclic 2-edge-cut `{splitBlackEdge M s, splitBlackEdge M t}` in `splitGraph M`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

/-! ### Non-interior witness predicate and Dominator Splitting Lemma -/

/-- `rLoc : Fin C.length` is a non-interior witness for SCC `C` if `C[rLoc]` never lies in the
strict interior of any weak superbubble `(C[s], C[t])` in `G`. -/
@[expose] def IsNotInteriorWitness (G : Graph) (C : List (Fin G.n))
    (rLoc : Fin C.length) : Prop :=
  ∀ s t : Fin C.length, s ≠ t →
    IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] →
    C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
    rLoc = s ∨ rLoc = t

/-- The first vertex of a simple dipath never recurs in its tail. -/
theorem not_mem_tail_of_isDipath_iso {V : Type*} {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : u ∉ p.tail := by
  cases p with
  | nil => simp [Digraph.IsDipath] at hp
  | cons a r =>
    have hau : a = u := Option.some.inj hp.2.1
    subst hau
    exact (List.nodup_cons.mp hp.1).1

private theorem not_mem_dropLast_of_isDipath_iso {V : Type*} {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : v ∉ p.dropLast := by
  have hne : p ≠ [] := fun h => by simp [h, Digraph.IsDipath] at hp
  have hlast : p.getLast hne = v := by
    have h1 := hp.2.2.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  have hnd := hp.1
  rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
  intro hv
  exact hnd.2.2 v hv v (by simp) rfl

private theorem mem_tail_of_mem_zip_tail {α : Type*} {w : List α} {x y : α}
    (h : (x, y) ∈ w.zip w.tail) : y ∈ w.tail :=
  (List.of_mem_zip h).2

private theorem mem_dropLast_of_mem_zip_tail {α : Type*} {w : List α} {x y : α}
    (h : (x, y) ∈ w.zip w.tail) : x ∈ w.dropLast := by
  obtain ⟨i, hi, rfl, _⟩ := mem_zip_tail_iff_exists_getElem.mp h
  have hlen : i < w.dropLast.length := by rw [List.length_dropLast]; omega
  rw [show w[i]'(by omega) = w.dropLast[i]'hlen by rw [List.getElem_dropLast]]
  exact List.getElem_mem hlen

private theorem isDiwalk_in_B_of_avoid_u {V : Type*} {G : Digraph V} {u v s t : V}
    (hsep : IsWeakSuperbubbleSeparable G u v) {p : List V} (hp : IsDiwalk G s t p)
    (ht : t ∈ (weakSuperbubbleComponent G u v).verts) (hu : u ∉ p.tail) :
    IsDiwalk (weakSuperbubbleComponent G u v).toDigraph s t p := by
  let B := weakSuperbubbleComponent G u v
  have hall_v : ∀ x ∈ p, x ∈ B.verts := by
    intro x hx
    by_contra hxB
    obtain ⟨p₁, p₂, hp₁, hp₂, hsplit, _, _, _, _⟩ := split_isDiwalk_at_mem hp hx
    obtain ⟨a, b, hab, haB, hbB⟩ := exists_crossing_arc_in B.verts hp₂ hxB ht
    have hnot_adj : ¬B.Adj a b := fun h => haB (B.left_mem h)
    have hG_adj : G.Adj a b := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₂.2.2) (a, b) hab
    have hbu : b = u := (hsep a b hG_adj hnot_adj).2 hbB
    have hbt : b ∈ p₂.tail := mem_tail_of_mem_zip_tail hab
    have hbp : b ∈ p.tail := by
      rw [hsplit]
      cases p₁ with
      | nil => simp [isDiwalk_iff] at hp₁
      | cons _ r₁ => exact List.mem_append_right r₁ hbt
    exact hu (hbu ▸ hbp)
  refine isDiwalk_mono hp fun a b hab => ?_
  have hG_adj : G.Adj a b := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2) (a, b) hab
  by_contra hnot
  have hbu : b = u := (hsep a b hG_adj hnot).2 (hall_v b (mem_of_mem_zip_tail hab).2)
  exact hu (hbu ▸ mem_tail_of_mem_zip_tail hab)

private theorem isDiwalk_in_B_of_avoid_v {V : Type*} {G : Digraph V} {u v s t : V}
    (hsep : IsWeakSuperbubbleSeparable G u v) {p : List V} (hp : IsDiwalk G s t p)
    (hs : s ∈ (weakSuperbubbleComponent G u v).verts) (hv : v ∉ p.dropLast) :
    IsDiwalk (weakSuperbubbleComponent G u v).toDigraph s t p := by
  let B := weakSuperbubbleComponent G u v
  have hall_v : ∀ x ∈ p, x ∈ B.verts := by
    intro x hx
    by_contra hxB
    obtain ⟨p₁, _, hp₁, _, hsplit, _, _, _, _⟩ := split_isDiwalk_at_mem hp hx
    obtain ⟨a, b, hab, haB, hbB⟩ := exists_crossing_arc_out B.verts hp₁ hs hxB
    have hnot_adj : ¬B.Adj a b := fun h => hbB (B.right_mem h)
    have hG_adj : G.Adj a b := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₁.2.2) (a, b) hab
    have hav : a = v := (hsep a b hG_adj hnot_adj).1 haB
    have hadl : a ∈ p₁.dropLast := mem_dropLast_of_mem_zip_tail hab
    have hap : a ∈ p.dropLast := by
      have hsub : ∀ {l₁ l₂ : List V}, a ∈ l₁.dropLast → a ∈ (l₁ ++ l₂).dropLast := by
        intro l₁ l₂ ha
        obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
        rw [List.length_dropLast] at hk
        rw [List.getElem_dropLast] at hka
        have hk2 : k < (l₁ ++ l₂).dropLast.length := by
          rw [List.length_dropLast, List.length_append]; omega
        rw [show a = (l₁ ++ l₂).dropLast[k]'hk2 by
          rw [List.getElem_dropLast, List.getElem_append_left (by omega)]; exact hka.symm]
        exact List.getElem_mem hk2
      rw [hsplit]; exact hsub hadl
    exact hv (hav ▸ hap)
  refine isDiwalk_mono hp fun a b hab => ?_
  have hG_adj : G.Adj a b := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2) (a, b) hab
  by_contra hnot
  have hav : a = v := (hsep a b hG_adj hnot).1 (hall_v a (mem_of_mem_zip_tail hab).1)
  exact hv (hav ▸ mem_dropLast_of_mem_zip_tail hab)

/-- **Dominator Splitting Lemma:** no strict interior vertex `w` of a weak superbubble `(u, v)`
can lie on every simple `u`–`v` dipath. -/
theorem dominator_splits_weakSuperbubble {V : Type*} {G : Digraph V} {u v w : V}
    (hws : IsWeakSuperbubbleSimplified G u v)
    (hw : w ∈ (weakSuperbubbleComponent G u v).verts)
    (hwu : w ≠ u) (hwv : w ≠ v)
    (hdom : ∀ p : List V, G.IsDipath u v p → w ∈ p) : False := by
  let B := weakSuperbubbleComponent G u v
  have huv : u ≠ v := hws.1.1
  have hsep : IsWeakSuperbubbleSeparable G u v := hws.1.2.2.1
  have hacyc : IsWeakSuperbubbleAcyclic G u v := hws.1.2.2.2
  have hno_cyc : ∀ {x y : V} {p₁ p₂ : List V},
      IsDiwalk B.toDigraph x y p₁ → IsDiwalk B.toDigraph y x p₂ → x ≠ y → False := by
    intro x y p₁ p₂ hp₁ hp₂ hxy
    have hw_c := isDiwalk_append_tail hp₁ hp₂
    have hlen : 2 ≤ (p₁ ++ p₂.tail).length := by
      have h1 : 2 ≤ p₁.length := by
        cases p₁ with
        | nil => simp [isDiwalk_iff] at hp₁
        | cons a r =>
          cases r with
          | nil =>
            have h1' : a = x := Option.some.inj hp₁.1
            have h2' : a = y := Option.some.inj (by simpa using hp₁.2.1)
            exact absurd (h1'.symm.trans h2') hxy
          | cons _ _ => simp
      rw [length_append_tail_of_isDiwalk hp₂]
      have h2 : 1 ≤ p₂.length := by cases p₂ <;> simp [isDiwalk_iff] at hp₂ ⊢
      omega
    exact hacyc x (p₁ ++ p₂.tail) ⟨hw_c, hlen⟩
  obtain ⟨p₀, hp₀, hwp₀⟩ : ∃ p₀, G.IsDipath u v p₀ ∧ w ∈ p₀ := by
    rcases hw with rfl | rfl | h
    · exact absurd rfl hwu
    · exact absurd rfl hwv
    · exact h
  obtain ⟨p₀₁, p₀₂, hp₀₁, hp₀₂, _, _⟩ := split_isDipath_at_mem hp₀ hwp₀
  have huw_in_B : ∀ {p}, G.IsDipath u w p → IsDiwalk B.toDigraph u w p := fun hp =>
    isDiwalk_in_B_of_avoid_u hsep (isDiwalk_of_isDipath hp) hw (not_mem_tail_of_isDipath_iso hp)
  have hwv_in_B : ∀ {p}, G.IsDipath w v p → IsDiwalk B.toDigraph w v p := fun hp =>
    isDiwalk_in_B_of_avoid_v hsep (isDiwalk_of_isDipath hp) hw (not_mem_dropLast_of_isDipath_iso hp)
  have hacyc_uw : IsWeakSuperbubbleAcyclic G u w := by
    intro x c hc
    refine hacyc x c ⟨isDiwalk_mono hc.1 fun a b hab => ?_, hc.2⟩
    obtain ⟨_, p, hp, hmem⟩ := (Digraph.isChain_iff_forall_mem_zip_tail.mp hc.1.2.2) (a, b) hab
    exact (Digraph.isChain_iff_forall_mem_zip_tail.mp (huw_in_B hp).2.2) (a, b) hmem
  have hacyc_wv : IsWeakSuperbubbleAcyclic G w v := by
    intro x c hc
    refine hacyc x c ⟨isDiwalk_mono hc.1 fun a b hab => ?_, hc.2⟩
    obtain ⟨_, p, hp, hmem⟩ := (Digraph.isChain_iff_forall_mem_zip_tail.mp hc.1.2.2) (a, b) hab
    exact (Digraph.isChain_iff_forall_mem_zip_tail.mp (hwv_in_B hp).2.2) (a, b) hmem
  have hnodup_B : ∀ {s t : V} {q : List V}, IsDiwalk B.toDigraph s t q → q.Nodup := by
    intro s t q hq
    by_contra hnd
    obtain ⟨x, c, hc, _, _⟩ := exists_properDicycle_of_not_nodup hq hnd
    exact hacyc x c hc
  have hdiwalk_B_to_G : ∀ {s t : V} {q : List V},
      IsDiwalk B.toDigraph s t q → IsDiwalk G s t q := fun hq =>
    isDiwalk_mono hq fun a b hab =>
      B.adj_sub ((Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2) (a, b) hab)
  have hB_reach_from_u : ∀ z ∈ B.verts, ∃ q, IsDiwalk B.toDigraph u z q := by
    intro z hz
    rcases hz with hz | hz | ⟨p, hp, hzp⟩
    · rw [hz]; exact ⟨[u], ⟨rfl, rfl, by simp⟩⟩
    · rw [hz]
      exact ⟨p₀, isDiwalk_in_B_of_avoid_u hsep (isDiwalk_of_isDipath hp₀) (Or.inr (Or.inl rfl))
        (not_mem_tail_of_isDipath_iso hp₀)⟩
    · obtain ⟨q₁, _, hq₁, _, _, _, _, _, _⟩ :=
        split_isDiwalk_at_mem (isDiwalk_in_B_of_avoid_u hsep (isDiwalk_of_isDipath hp)
          (Or.inr (Or.inl rfl)) (not_mem_tail_of_isDipath_iso hp)) hzp
      exact ⟨q₁, hq₁⟩
  have hB_reach_to_v : ∀ z ∈ B.verts, ∃ q, IsDiwalk B.toDigraph z v q := by
    intro z hz
    rcases hz with hz | hz | ⟨p, hp, hzp⟩
    · rw [hz]
      exact ⟨p₀, isDiwalk_in_B_of_avoid_u hsep (isDiwalk_of_isDipath hp₀) (Or.inr (Or.inl rfl))
        (not_mem_tail_of_isDipath_iso hp₀)⟩
    · rw [hz]; exact ⟨[v], ⟨rfl, rfl, by simp⟩⟩
    · obtain ⟨_, q₂, _, hq₂, _, _, _, _, _⟩ :=
        split_isDiwalk_at_mem (isDiwalk_in_B_of_avoid_u hsep (isDiwalk_of_isDipath hp)
          (Or.inr (Or.inl rfl)) (not_mem_tail_of_isDipath_iso hp)) hzp
      exact ⟨q₂, hq₂⟩
  have hmem_Buw_adj : ∀ {x y : V} {q₁ q₂ : List V}, B.Adj x y →
      IsDiwalk B.toDigraph u x q₁ → IsDiwalk B.toDigraph y w q₂ →
      (weakSuperbubbleComponent G u w).Adj x y := by
    intro x y q₁ q₂ hxy hq₁ hq₂
    have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hxy]⟩
    have hq_cat : IsDiwalk B.toDigraph u w ((q₁ ++ [y]) ++ q₂.tail) :=
      isDiwalk_append_tail (isDiwalk_append_tail hq₁ hstep) hq₂
    have hp_uw : G.IsDipath u w ((q₁ ++ [y]) ++ q₂.tail) :=
      isDipath_iff_nodup_isDiwalk.mpr ⟨hnodup_B hq_cat, hdiwalk_B_to_G hq_cat⟩
    have hxy_in : (x, y) ∈ ((q₁ ++ [y]) ++ q₂.tail).zip ((q₁ ++ [y]) ++ q₂.tail).tail := by
      have h1 : IsDiwalk B.toDigraph u y (q₁ ++ [y]) := isDiwalk_append_tail hq₁ hstep
      rw [zip_tail_append_tail h1.2.1 hq₂.1]
      apply List.mem_append_left
      rw [show q₁ ++ [y] = q₁ ++ [x, y].tail from rfl, zip_tail_append_tail hq₁.2.1 rfl]
      exact List.mem_append_right _ (by simp)
    exact ⟨B.adj_sub hxy, _, hp_uw, hxy_in⟩
  have hmem_Bwv_adj : ∀ {x y : V} {q₁ q₂ : List V}, B.Adj x y →
      IsDiwalk B.toDigraph w x q₁ → IsDiwalk B.toDigraph y v q₂ →
      (weakSuperbubbleComponent G w v).Adj x y := by
    intro x y q₁ q₂ hxy hq₁ hq₂
    have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hxy]⟩
    have hq_cat : IsDiwalk B.toDigraph w v ((q₁ ++ [y]) ++ q₂.tail) :=
      isDiwalk_append_tail (isDiwalk_append_tail hq₁ hstep) hq₂
    have hp_wv : G.IsDipath w v ((q₁ ++ [y]) ++ q₂.tail) :=
      isDipath_iff_nodup_isDiwalk.mpr ⟨hnodup_B hq_cat, hdiwalk_B_to_G hq_cat⟩
    have hxy_in : (x, y) ∈ ((q₁ ++ [y]) ++ q₂.tail).zip ((q₁ ++ [y]) ++ q₂.tail).tail := by
      have h1 : IsDiwalk B.toDigraph w y (q₁ ++ [y]) := isDiwalk_append_tail hq₁ hstep
      rw [zip_tail_append_tail h1.2.1 hq₂.1]
      apply List.mem_append_left
      rw [show q₁ ++ [y] = q₁ ++ [x, y].tail from rfl, zip_tail_append_tail hq₁.2.1 rfl]
      exact List.mem_append_right _ (by simp)
    exact ⟨B.adj_sub hxy, _, hp_wv, hxy_in⟩
  have hBuw_verts : ∀ z ∈ (weakSuperbubbleComponent G u w).verts,
      z ∈ B.verts ∧ z ≠ v ∧
      (∃ q₁, IsDiwalk B.toDigraph u z q₁ ∧ (z ≠ w → w ∉ q₁)) ∧
      (∃ q₂, IsDiwalk B.toDigraph z w q₂) := by
    intro z hz
    rcases hz with hz | hz | ⟨p, hp, hzp⟩
    · rw [hz]
      exact ⟨Or.inl rfl, huv,
        ⟨[u], ⟨rfl, rfl, by simp⟩, fun h hmem => h (List.mem_singleton.mp hmem).symm⟩,
        ⟨p₀₁, huw_in_B hp₀₁⟩⟩
    · rw [hz]
      exact ⟨hw, hwv, ⟨p₀₁, huw_in_B hp₀₁, fun h => absurd rfl h⟩, ⟨[w], ⟨rfl, rfl, by simp⟩⟩⟩
    · have hpB := huw_in_B hp
      obtain ⟨q₁, q₂, hq₁, hq₂, _, _, _, _, _⟩ := split_isDiwalk_at_mem hpB hzp
      have hzB : z ∈ B.verts := by
        by_cases hzu : z = u
        · exact hzu ▸ Or.inl rfl
        · have hne_q1 : q₁.length ≥ 2 := by
            cases q₁ with
            | nil => simp [isDiwalk_iff] at hq₁
            | cons a r =>
              cases r with
              | nil =>
                have h1 := Option.some.inj hq₁.1
                have h2 := Option.some.inj (by simpa using hq₁.2.1)
                exact absurd (h2.symm.trans h1) hzu
              | cons _ _ => simp
          have hmem_last : ∃ a, (a, z) ∈ q₁.zip q₁.tail := by
            refine ⟨q₁[q₁.length - 2]'(by omega), mem_zip_tail_iff_exists_getElem.mpr
              ⟨q₁.length - 2, by omega, rfl, ?_⟩⟩
            have h1 := hq₁.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
            have h2 := Option.some.inj h1
            simpa [show q₁.length - 2 + 1 = q₁.length - 1 by omega] using h2
          obtain ⟨a, haz⟩ := hmem_last
          exact B.right_mem ((Digraph.isChain_iff_forall_mem_zip_tail.mp hq₁.2.2) (a, z) haz)
      have hzv : z ≠ v := by
        intro hzv'; subst hzv'; exact hno_cyc hq₂ (hwv_in_B hp₀₂) hwv.symm
      refine ⟨hzB, hzv, ⟨q₁, hq₁, fun hzw hwm => ?_⟩, ⟨q₂, hq₂⟩⟩
      obtain ⟨_, q₁', _, hq₁', _, _, _, _, _⟩ := split_isDiwalk_at_mem hq₁ hwm
      exact hno_cyc hq₁' hq₂ hzw.symm
  have hBwv_verts : ∀ z ∈ (weakSuperbubbleComponent G w v).verts,
      z ∈ B.verts ∧ z ≠ u ∧
      (∃ q₁, IsDiwalk B.toDigraph w z q₁) ∧
      (∃ q₂, IsDiwalk B.toDigraph z v q₂ ∧ (z ≠ w → w ∉ q₂)) := by
    intro z hz
    rcases hz with hz | hz | ⟨p, hp, hzp⟩
    · rw [hz]
      exact ⟨hw, hwu, ⟨[w], ⟨rfl, rfl, by simp⟩⟩,
        ⟨p₀₂, hwv_in_B hp₀₂, fun h => absurd rfl h⟩⟩
    · rw [hz]
      exact ⟨Or.inr (Or.inl rfl), huv.symm, ⟨p₀₂, hwv_in_B hp₀₂⟩,
        ⟨[v], ⟨rfl, rfl, by simp⟩, fun h hmem => h (List.mem_singleton.mp hmem).symm⟩⟩
    · have hpB := hwv_in_B hp
      obtain ⟨q₁, q₂, hq₁, hq₂, _, _, _, _, _⟩ := split_isDiwalk_at_mem hpB hzp
      have hzB : z ∈ B.verts := by
        by_cases hzv : z = v
        · exact hzv ▸ Or.inr (Or.inl rfl)
        · have hne_q2 : q₂.length ≥ 2 := by
            cases q₂ with
            | nil => simp [isDiwalk_iff] at hq₂
            | cons a r =>
              cases r with
              | nil =>
                have h1 := Option.some.inj hq₂.1
                have h2 := Option.some.inj (by simpa using hq₂.2.1)
                exact absurd (h1.symm.trans h2) hzv
              | cons _ _ => simp
          have hmem_hd : ∃ b, (z, b) ∈ q₂.zip q₂.tail := by
            refine ⟨q₂[1]'(by omega), mem_zip_tail_iff_exists_getElem.mpr ⟨0, by omega, ?_, rfl⟩⟩
            have h1 := hq₂.1
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1
          obtain ⟨b, hzb⟩ := hmem_hd
          exact B.left_mem ((Digraph.isChain_iff_forall_mem_zip_tail.mp hq₂.2.2) (z, b) hzb)
      have hzu : z ≠ u := by
        intro hzu'; subst hzu'; exact hno_cyc (huw_in_B hp₀₁) hq₁ hwu.symm
      refine ⟨hzB, hzu, ⟨q₁, hq₁⟩, ⟨q₂, hq₂, fun hzw hwm => ?_⟩⟩
      obtain ⟨q₂', _, hq₂', _, _, _, _, _, _⟩ := split_isDiwalk_at_mem hq₂ hwm
      exact hno_cyc hq₁ hq₂' hzw.symm
  have hsep_uw : IsWeakSuperbubbleSeparable G u w := by
    intro x y hGxy hnot_uw
    constructor
    · intro hx
      by_contra hxw
      obtain ⟨hxB, hxv, ⟨q₁, hq₁, hq₁_w⟩, _⟩ := hBuw_verts x hx
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hxv ((hsep x y hGxy hnotB).1 hxB)
      have hyB : y ∈ B.verts := B.right_mem hBxy
      obtain ⟨q₂, hq₂⟩ := hB_reach_to_v y hyB
      have hw_q2 : w ∈ q₂ := by
        by_contra hnotw
        have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hBxy]⟩
        have hwalk := isDiwalk_append_tail (isDiwalk_append_tail hq₁ hstep) hq₂
        have hp_uv : G.IsDipath u v ((q₁ ++ [y]) ++ q₂.tail) :=
          isDipath_iff_nodup_isDiwalk.mpr ⟨hnodup_B hwalk, hdiwalk_B_to_G hwalk⟩
        have hwm := hdom _ hp_uv
        have h1 : IsDiwalk B.toDigraph u y (q₁ ++ [y]) := isDiwalk_append_tail hq₁ hstep
        rw [mem_append_tail_of_isDiwalk h1 hq₂] at hwm
        rcases hwm with h1' | h2'
        · rcases List.mem_append.mp h1' with hq1w | hyw
          · exact hq₁_w hxw hq1w
          · have : w = y := List.mem_singleton.mp hyw
            exact hnotw (this ▸ head_mem_of_isDiwalk hq₂)
        · exact hnotw h2'
      obtain ⟨q₂', _, hq₂', _, _, _, _, _, _⟩ := split_isDiwalk_at_mem hq₂ hw_q2
      exact hnot_uw (hmem_Buw_adj hBxy hq₁ hq₂')
    · intro hy
      by_contra hyu
      obtain ⟨hyB, _, _, ⟨q₂, hq₂⟩⟩ := hBuw_verts y hy
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hyu ((hsep x y hGxy hnotB).2 hyB)
      have hxB : x ∈ B.verts := B.left_mem hBxy
      obtain ⟨q₁, hq₁⟩ := hB_reach_from_u x hxB
      exact hnot_uw (hmem_Buw_adj hBxy hq₁ hq₂)
  have hsep_wv : IsWeakSuperbubbleSeparable G w v := by
    intro x y hGxy hnot_wv
    constructor
    · intro hx
      by_contra hxv
      obtain ⟨hxB, _, ⟨q₁, hq₁⟩, _⟩ := hBwv_verts x hx
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hxv ((hsep x y hGxy hnotB).1 hxB)
      have hyB : y ∈ B.verts := B.right_mem hBxy
      obtain ⟨q₂, hq₂⟩ := hB_reach_to_v y hyB
      exact hnot_wv (hmem_Bwv_adj hBxy hq₁ hq₂)
    · intro hy
      by_contra hyw
      obtain ⟨hyB, hyu, _, ⟨q₂, hq₂, hq₂_w⟩⟩ := hBwv_verts y hy
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hyu ((hsep x y hGxy hnotB).2 hyB)
      have hxB : x ∈ B.verts := B.left_mem hBxy
      obtain ⟨q₁, hq₁⟩ := hB_reach_from_u x hxB
      have hw_q1 : w ∈ q₁ := by
        by_contra hnotw
        have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hBxy]⟩
        have hwalk := isDiwalk_append_tail (isDiwalk_append_tail hq₁ hstep) hq₂
        have hp_uv : G.IsDipath u v ((q₁ ++ [y]) ++ q₂.tail) :=
          isDipath_iff_nodup_isDiwalk.mpr ⟨hnodup_B hwalk, hdiwalk_B_to_G hwalk⟩
        have hwm := hdom _ hp_uv
        have h1 : IsDiwalk B.toDigraph u y (q₁ ++ [y]) := isDiwalk_append_tail hq₁ hstep
        rw [mem_append_tail_of_isDiwalk h1 hq₂] at hwm
        rcases hwm with h1' | h2'
        · rcases List.mem_append.mp h1' with hq1w | hyw'
          · exact hnotw hq1w
          · exact hyw (List.mem_singleton.mp hyw').symm
        · exact hq₂_w hyw h2'
      obtain ⟨_, q₁', _, hq₁', _, _, _, _, _⟩ := split_isDiwalk_at_mem hq₁ hw_q1
      exact hnot_wv (hmem_Bwv_adj hBxy hq₁' hq₂)
  exact hws.2 w hw hwu hwv
    ⟨⟨hwu.symm, ⟨p₀₁, hp₀₁⟩, hsep_uw, hacyc_uw⟩, ⟨hwv, ⟨p₀₂, hp₀₂⟩, hsep_wv, hacyc_wv⟩⟩

/-! ### Step 1: Size-1 feedback arc endpoint witness -/

private theorem lift_diwalk_to_multiDigraph_without {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    {e₀ : Fin M.m} {a b : Fin M.n} {p : List (Fin G.n)}
    (hp : IsDiwalk (toDigraph G) (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)) p)
    (havoid : C[(M.src e₀).val]'(hMn ▸ (M.src e₀).isLt) ∉ p) :
    Relation.ReflTransGen (M.EdgeWithout e₀) a b := by
  have hall_C : ∀ x ∈ p, x ∈ C := by
    intro x hx
    obtain ⟨p₁, p₂, hp₁, hp₂, _, _, _, _, _⟩ := split_isDiwalk_at_mem hp hx
    have ha_lt : a.val < C.length := by omega
    have hb_lt : b.val < C.length := by omega
    have hsc_ab := (hC_scc (C[a.val]'ha_lt) (List.getElem_mem ha_lt) (C[b.val]'hb_lt)).mp
      (List.getElem_mem hb_lt)
    exact (hC_scc (C[a.val]'ha_lt) (List.getElem_mem ha_lt) x).mpr
      ⟨reflTransGen_of_isDiwalk hp₁, (reflTransGen_of_isDiwalk hp₂).trans hsc_ab.2⟩
  have hgo : ∀ (q : List (Fin G.n)) (u : Fin M.n),
      IsDiwalk (toDigraph G) (C[u.val]'(hMn ▸ u.isLt)) (C[b.val]'(hMn ▸ b.isLt)) q →
      (∀ x ∈ q, x ∈ C) → C[(M.src e₀).val]'(hMn ▸ (M.src e₀).isLt) ∉ q →
      Relation.ReflTransGen (M.EdgeWithout e₀) u b := by
    intro q
    induction q with
    | nil => intro _ hq _ _; simp [isDiwalk_iff] at hq
    | cons x r ih =>
      intro u hq hqC hqav
      have hxu : x = C[u.val]'(hMn ▸ u.isLt) := Option.some.inj hq.1
      subst hxu
      cases r with
      | nil =>
        have hub : C[u.val]'(hMn ▸ u.isLt) = C[b.val]'(hMn ▸ b.isLt) :=
          Option.some.inj (by simpa using hq.2.1)
        have hval : u.val = b.val :=
          congrArg (Fin.val (n := C.length)) ((List.nodup_iff_injective_getElem.mp hC_nd)
            (a₁ := ⟨u.val, hMn ▸ u.isLt⟩) (a₂ := ⟨b.val, hMn ▸ b.isLt⟩) hub)
        have heq : u = b := Fin.ext hval
        subst heq; exact .refl
      | cons y r' =>
        have hch := List.isChain_cons_cons.mp hq.2.2
        have hyC : y ∈ C := hqC y (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyC
        let v : Fin M.n := ⟨j, hMn.symm ▸ hj⟩
        obtain ⟨e, hse, hde⟩ := (hM_adj u v).mpr hch.1
        have hne : e ≠ e₀ := fun he => by
          apply hqav
          have : u = M.src e₀ := hse.symm.trans (congrArg M.src he)
          rw [this]; exact List.mem_cons_self
        exact .head ⟨e, hne, hse, hde⟩ (ih v ⟨rfl, by simpa using hq.2.1, hch.2⟩
          (fun z hz => hqC z (List.mem_cons_of_mem _ hz))
          (fun hm => hqav (List.mem_cons_of_mem _ hm)))
  exact hgo p a hp hall_C havoid

/-- **Step 1 (Feedback Arc Witness):** If `e₀` is a size-1 feedback arc of `M`, then `M.src e₀` is
a valid non-interior witness for `C`. -/
theorem isNotInteriorWitness_of_isFeedbackArc {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    {e₀ : Fin M.m} (hfb : IsFeedbackArc M e₀) :
    IsNotInteriorWitness G C ⟨(M.src e₀).val, hMn ▸ (M.src e₀).isLt⟩ := by
  intro s t hne hws hr
  by_contra hnot
  push Not at hnot
  obtain ⟨hrs, hrt⟩ := hnot
  let rLoc : Fin C.length := ⟨(M.src e₀).val, hMn ▸ (M.src e₀).isLt⟩
  have hru : C[rLoc] ≠ C[s] := fun h => hrs (List.nodup_iff_injective_getElem.mp hC_nd h)
  have hrv : C[rLoc] ≠ C[t] := fun h => hrt (List.nodup_iff_injective_getElem.mp hC_nd h)
  refine dominator_splits_weakSuperbubble hws hr hru hrv fun p hp => ?_
  by_contra hrav
  let s' : Fin M.n := ⟨s.val, hMn.symm ▸ s.isLt⟩
  let t' : Fin M.n := ⟨t.val, hMn.symm ▸ t.isLt⟩
  have hp_lift := lift_diwalk_to_multiDigraph_without hC_nd hC_scc hMn hM_adj (a := s') (b := t')
    (isDiwalk_of_isDipath hp) hrav
  have hsc_ts := ((hC_scc C[t] (List.getElem_mem t.isLt) C[s]).mp (List.getElem_mem s.isLt)).1
  obtain ⟨q₀, hq₀⟩ := isDiwalk_of_reflTransGen hsc_ts
  obtain ⟨q, hq, _, _⟩ := exists_isDipath_of_isDiwalk hq₀
  have hrav_q : C[rLoc] ∉ q := by
    intro hrq
    obtain ⟨q₁, q₂, hq₁, hq₂, _, hdisj⟩ := split_isDipath_at_mem hq hrq
    have hs_not_q1 : C[s] ∉ q₁ := fun hsq1 =>
      hru.symm (hdisj C[s] hsq1 (last_mem_of_isDiwalk (isDiwalk_of_isDipath hq₂)))
    have hq₁B : IsDiwalk (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).toDigraph
        C[t] C[rLoc] q₁ :=
      isDiwalk_in_B_of_avoid_u hws.1.2.2.1 (isDiwalk_of_isDipath hq₁) hr
        (fun hm => hs_not_q1 (List.mem_of_mem_tail hm))
    obtain ⟨p₁, hp₁, hrp₁⟩ : ∃ p₁, (toDigraph G).IsDipath C[s] C[t] p₁ ∧ C[rLoc] ∈ p₁ := by
      rcases hr with h | h | h
      · exact absurd h hru
      · exact absurd h hrv
      · exact h
    obtain ⟨_, p₁₂, _, hp₁₂, _, _, _, _, _⟩ := split_isDiwalk_at_mem
      (isDiwalk_in_B_of_avoid_u hws.1.2.2.1 (isDiwalk_of_isDipath hp₁) (Or.inr (Or.inl rfl))
        (not_mem_tail_of_isDipath_iso hp₁)) hrp₁
    have hcyc := isDiwalk_append_tail hq₁B hp₁₂
    have hlen : 2 ≤ (q₁ ++ p₁₂.tail).length := by
      have h1 : 2 ≤ q₁.length := by
        cases q₁ with
        | nil => simp [Digraph.IsDipath] at hq₁
        | cons a r =>
          cases r with
          | nil =>
            have h1' := Option.some.inj hq₁.2.1
            have h2' := Option.some.inj (by simpa using hq₁.2.2.1)
            exact absurd (h2'.symm.trans h1') hrv
          | cons _ _ => simp
      rw [length_append_tail_of_isDiwalk hp₁₂]
      have h2 : 1 ≤ p₁₂.length := by cases p₁₂ <;> simp [isDiwalk_iff] at hp₁₂ ⊢
      omega
    exact hws.1.2.2.2 C[t] (q₁ ++ p₁₂.tail) ⟨hcyc, hlen⟩
  have hq_lift := lift_diwalk_to_multiDigraph_without hC_nd hC_scc hMn hM_adj (a := t') (b := s')
    (isDiwalk_of_isDipath hq) hrav_q
  have hne' : s' ≠ t' := fun h => hne (Fin.ext (by simpa [s', t'] using congrArg Fin.val h))
  have htr : Relation.TransGen (M.EdgeWithout e₀) s' t' :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hp_lift).resolve_left hne'.symm
  have htr2 : Relation.TransGen (M.EdgeWithout e₀) t' s' :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hq_lift).resolve_left hne'
  exact hfb.irrefl s' (htr.trans htr2)

/-! ### Step 2: Unconditional split-graph 2-edge-cut and acyclicity -/

/-- **Step 2 (Split-Graph Cut & Acyclicity):** Every weak superbubble `(C[s], C[t])` in `C`
induces a vertex set `A_B ⊆ Fin (splitDigraph M).n` forming a 2-edge-cut
`{splitBlackEdge M s, splitBlackEdge M t}` of `splitGraph M` on which `splitDigraph M` is
acyclic. -/
theorem splitCutSet_of_weakSuperbubble {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    {s t : Fin M.n} (hne : s ≠ t)
    (hws : IsWeakSuperbubbleSimplified (toDigraph G)
      (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))) :
    let B := weakSuperbubbleComponent (toDigraph G)
      (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))
    ∃ A_B : Finset (Fin (splitDigraph M).n),
      (∀ v : Fin M.n, splitIn M v ∈ A_B ↔ C[v.val]'(hMn ▸ v.isLt) ∈ B.verts ∧ v ≠ s) ∧
      (∀ v : Fin M.n, splitOut M v ∈ A_B ↔ C[v.val]'(hMn ▸ v.isLt) ∈ B.verts ∧ v ≠ t) ∧
      IsTwoEdgeCut (splitGraph M) (splitBlackEdge M s) (splitBlackEdge M t) A_B ∧
      Relation.Acyclic (fun x y => x ∈ A_B ∧ y ∈ A_B ∧ (splitDigraph M).EdgeAll x y) := by
  classical
  let B := weakSuperbubbleComponent (toDigraph G)
    (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))
  let A_B : Finset (Fin (splitDigraph M).n) := Finset.univ.filter fun x =>
    let v : Fin M.n := ⟨x.val / 2, by have := x.isLt; simp only [splitDigraph_n] at this; omega⟩
    C[v.val]'(hMn ▸ v.isLt) ∈ B.verts ∧ (if x.val % 2 = 0 then v ≠ s else v ≠ t)
  have hmem_in : ∀ v : Fin M.n, splitIn M v ∈ A_B ↔ C[v.val]'(hMn ▸ v.isLt) ∈ B.verts ∧ v ≠ s := by
    intro v
    simp only [A_B, Finset.mem_filter, Finset.mem_univ, true_and, splitIn_val]
    have hdiv : (2 * v.val) / 2 = v.val := by omega
    have hmod : (2 * v.val) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  have hmem_out :
      ∀ v : Fin M.n, splitOut M v ∈ A_B ↔ C[v.val]'(hMn ▸ v.isLt) ∈ B.verts ∧ v ≠ t := by
    intro v
    simp only [A_B, Finset.mem_filter, Finset.mem_univ, true_and, splitOut_val]
    have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
    have hmod : (2 * v.val + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  have hsep : IsWeakSuperbubbleSeparable (toDigraph G)
      (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt)) := hws.1.2.2.1
  have hacyc : IsWeakSuperbubbleAcyclic (toDigraph G)
      (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt)) := hws.1.2.2.2
  have hB_adj_ends : ∀ x y : Fin M.n,
      B.Adj (C[x.val]'(hMn ▸ x.isLt)) (C[y.val]'(hMn ▸ y.isLt)) →
      C[x.val]'(hMn ▸ x.isLt) ∈ B.verts ∧ x ≠ t ∧
      C[y.val]'(hMn ▸ y.isLt) ∈ B.verts ∧ y ≠ s := by
    intro x y hxy
    refine ⟨B.left_mem hxy, ?_, B.right_mem hxy, ?_⟩
    · intro rfl
      obtain ⟨_, p, hp, hmem⟩ := hxy
      exact not_mem_dropLast_of_isDipath_iso hp (mem_dropLast_of_mem_zip_tail hmem)
    · intro rfl
      obtain ⟨_, p, hp, hmem⟩ := hxy
      exact not_mem_tail_of_isDipath_iso hp (mem_tail_of_mem_zip_tail hmem)
  have hcut : IsTwoEdgeCut (splitGraph M) (splitBlackEdge M s) (splitBlackEdge M t) A_B := by
    refine ⟨⟨splitOut M s, (hmem_out s).mpr ⟨Or.inl rfl, hne⟩⟩,
      fun huniv => ((hmem_in s).mp (huniv ▸ Finset.mem_univ _)).2 rfl,
      fun h => hne (Fin.ext (by simpa [splitBlackEdge_val] using congrArg Fin.val h)), fun e => ?_⟩
    change ((splitDigraph M).src e ∈ A_B ∧ (splitDigraph M).dst e ∉ A_B) ∨
      ((splitDigraph M).src e ∉ A_B ∧ (splitDigraph M).dst e ∈ A_B) ↔
      e = splitBlackEdge M s ∨ e = splitBlackEdge M t
    by_cases he : e.val < M.n
    · let v : Fin M.n := ⟨e.val, he⟩
      have he_eq : e = splitBlackEdge M v := Fin.ext rfl
      rw [he_eq, splitDigraph_src_black, splitDigraph_dst_black, hmem_in, hmem_out]
      constructor
      · rintro (⟨⟨hvB, _⟩, hnot⟩ | ⟨hnot, ⟨hvB, _⟩⟩)
        · have : v = t := by by_contra hvt; exact hnot ⟨hvB, hvt⟩
          exact Or.inr (congrArg (splitBlackEdge M) this)
        · have : v = s := by by_contra hvs; exact hnot ⟨hvB, hvs⟩
          exact Or.inl (congrArg (splitBlackEdge M) this)
      · rintro (h | h)
        · have hvs : v = s := Fin.ext (by simpa [splitBlackEdge_val] using congrArg Fin.val h)
          subst hvs
          exact Or.inr ⟨fun h1 => h1.2 rfl, ⟨Or.inl rfl, hne⟩⟩
        · have hvt : v = t := Fin.ext (by simpa [splitBlackEdge_val] using congrArg Fin.val h)
          subst hvt
          exact Or.inl ⟨⟨Or.inr (Or.inl rfl), hne.symm⟩, fun h1 => h1.2 rfl⟩
    · let j : Fin M.m := ⟨e.val - M.n, by
        have := e.isLt; simp only [splitGraph_m] at this; omega⟩
      have he_eq : e = splitGreyEdge M j := Fin.ext (by simp only [splitGreyEdge_val, j]; omega)
      rw [he_eq, splitDigraph_src_grey, splitDigraph_dst_grey, hmem_out, hmem_in]
      have hGadj : (toDigraph G).Adj
          (C[(M.src j).val]'(hMn ▸ (M.src j).isLt))
          (C[(M.dst j).val]'(hMn ▸ (M.dst j).isLt)) :=
        (hM_adj (M.src j) (M.dst j)).mp ⟨j, rfl, rfl⟩
      constructor
      · intro hcr
        exfalso
        rcases hcr with ⟨⟨hsB, hst⟩, hnot⟩ | ⟨hnot, ⟨hdB, hds⟩⟩
        · by_cases hBadj : B.Adj (C[(M.src j).val]'(hMn ▸ (M.src j).isLt))
              (C[(M.dst j).val]'(hMn ▸ (M.dst j).isLt))
          · have := hB_adj_ends _ _ hBadj; exact hnot ⟨this.2.2.1, this.2.2.2⟩
          · have heq := (hsep _ _ hGadj hBadj).1 hsB
            have hval : (M.src j).val = t.val :=
              congrArg (Fin.val (n := C.length)) ((List.nodup_iff_injective_getElem.mp hC_nd)
                (a₁ := ⟨(M.src j).val, hMn ▸ (M.src j).isLt⟩)
                (a₂ := ⟨t.val, hMn ▸ t.isLt⟩) heq)
            exact hst (Fin.ext hval)
        · by_cases hBadj : B.Adj (C[(M.src j).val]'(hMn ▸ (M.src j).isLt))
              (C[(M.dst j).val]'(hMn ▸ (M.dst j).isLt))
          · have := hB_adj_ends _ _ hBadj; exact hnot ⟨this.1, this.2.1⟩
          · have heq := (hsep _ _ hGadj hBadj).2 hdB
            have hval : (M.dst j).val = s.val :=
              congrArg (Fin.val (n := C.length)) ((List.nodup_iff_injective_getElem.mp hC_nd)
                (a₁ := ⟨(M.dst j).val, hMn ▸ (M.dst j).isLt⟩)
                (a₂ := ⟨s.val, hMn ▸ s.isLt⟩) heq)
            exact hds (Fin.ext hval)
      · rintro (h | h)
        · exfalso; have := congrArg Fin.val h
          simp only [splitGreyEdge_val, splitBlackEdge_val] at this; omega
        · exfalso; have := congrArg Fin.val h
          simp only [splitGreyEdge_val, splitBlackEdge_val] at this; omega
  have hacyc_AB :
      Relation.Acyclic (fun x y => x ∈ A_B ∧ y ∈ A_B ∧ (splitDigraph M).EdgeAll x y) := by
    refine ⟨fun x hxx => ?_⟩
    let R := fun a b : Fin (splitDigraph M).n => a ∈ A_B ∧ b ∈ A_B ∧ (splitDigraph M).EdgeAll a b
    let proj : Fin (splitDigraph M).n → Fin M.n := fun z =>
      ⟨z.val / 2, by have := z.isLt; simp only [splitDigraph_n] at this; omega⟩
    have hstep_proj : ∀ {a b : Fin (splitDigraph M).n}, R a b →
        (a.val % 2 = 0 ∧ b.val % 2 = 1 ∧ proj a = proj b) ∨
        (a.val % 2 = 1 ∧ b.val % 2 = 0 ∧
          B.Adj (C[(proj a).val]'(hMn ▸ (proj a).isLt))
            (C[(proj b).val]'(hMn ▸ (proj b).isLt))) := by
      intro a b ⟨ha, hb, e, hse, hde⟩
      by_cases he : e.val < M.n
      · left
        have hs' : a.val = 2 * e.val := by rw [← hse, splitDigraph_src]; simp [he]
        have hd' : b.val = 2 * e.val + 1 := by rw [← hde, splitDigraph_dst]; simp [he]
        exact ⟨by omega, by omega, Fin.ext (by dsimp [proj]; omega)⟩
      · right
        let j : Fin M.m := ⟨e.val - M.n, by
          have := e.isLt; simp only [splitDigraph_m] at this; omega⟩
        have hs' : a = splitOut M (M.src j) := by
          rw [← hse]; ext; simp only [splitDigraph_src, splitOut_val, j]; simp [he]
        have hd' : b = splitIn M (M.dst j) := by
          rw [← hde]; ext; simp only [splitDigraph_dst, splitIn_val, j]; simp [he]
        have hpa : proj a = M.src j := Fin.ext (by rw [hs']; simp only [proj, splitOut_val]; omega)
        have hpb : proj b = M.dst j := Fin.ext (by rw [hd']; simp only [proj, splitIn_val]; omega)
        refine ⟨by rw [hs']; simp only [splitOut_val]; omega,
          by rw [hd']; simp only [splitIn_val]; omega, ?_⟩
        rw [hpa, hpb]
        by_contra hnotB
        have hGadj := (hM_adj (M.src j) (M.dst j)).mp ⟨j, rfl, rfl⟩
        have ha' := (hmem_out (M.src j)).mp (hs' ▸ ha)
        have heq := (hsep _ _ hGadj hnotB).1 ha'.1
        have hval : (M.src j).val = t.val :=
          congrArg (Fin.val (n := C.length)) ((List.nodup_iff_injective_getElem.mp hC_nd)
            (a₁ := ⟨(M.src j).val, hMn ▸ (M.src j).isLt⟩)
            (a₂ := ⟨t.val, hMn ▸ t.isLt⟩) heq)
        exact ha'.2 (Fin.ext hval)
    have hproj_rt : ∀ {a b}, Relation.ReflTransGen R a b →
        Relation.ReflTransGen B.Adj
          (C[(proj a).val]'(hMn ▸ (proj a).isLt))
          (C[(proj b).val]'(hMn ▸ (proj b).isLt)) := by
      intro a b h
      induction h with
      | refl => exact .refl
      | @tail y z _ hyz ih =>
        rcases hstep_proj hyz with ⟨_, _, hpeq⟩ | ⟨_, _, hBadj⟩
        · exact hpeq ▸ ih
        · exact ih.tail hBadj
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hxx
    have htr_B : Relation.TransGen B.Adj
        (C[(proj x).val]'(hMn ▸ (proj x).isLt))
        (C[(proj x).val]'(hMn ▸ (proj x).isLt)) := by
      rcases hstep_proj hxy with ⟨hx0, hy1, hpeq⟩ | ⟨_, _, hBadj⟩
      · have hne_yx : y ≠ x := fun h => by rw [h] at hy1; omega
        obtain ⟨z, hyz, hzx⟩ := Relation.TransGen.head'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp hyx).resolve_left hne_yx.symm)
        rcases hstep_proj hyz with ⟨hy0, _, _⟩ | ⟨_, _, hBadj⟩
        · omega
        · have hzx' := hproj_rt hzx
          rw [← hpeq] at hBadj
          exact Relation.TransGen.head' hBadj hzx'
      · exact Relation.TransGen.head' hBadj (hproj_rt hyx)
    obtain ⟨u₁, hxu₁, hu₁x⟩ := Relation.TransGen.head'_iff.mp htr_B
    obtain ⟨w₁, hhd1, hlast1, hch1⟩ := walk_list_of_reflTransGen hu₁x
    have hchain1 : w₁.IsChain B.toDigraph.Adj :=
      Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he => by
        obtain ⟨k, hk, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp he
        rw [← h1, ← h2]; exact hch1 k hk
    have hcyc : IsProperDicycle B.toDigraph (C[(proj x).val]'(hMn ▸ (proj x).isLt))
        ((C[(proj x).val]'(hMn ▸ (proj x).isLt)) :: w₁) := by
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
      · cases w₁ with
        | nil => simp at hhd1
        | cons a r => simpa using hlast1
      · cases w₁ with
        | nil => simp at hhd1
        | cons a r =>
          have hau : a = u₁ := Option.some.inj hhd1
          subst hau
          exact List.isChain_cons_cons.mpr ⟨hxu₁, hchain1⟩
      · cases w₁ with
        | nil => simp at hhd1
        | cons _ _ => simp
    exact hacyc _ _ hcyc
  exact ⟨A_B, hmem_in, hmem_out, hcut, hacyc_AB⟩

end Papers.arxiv_2605_13074
