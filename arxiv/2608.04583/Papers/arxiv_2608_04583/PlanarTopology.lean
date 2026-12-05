module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2608_04583.PlanarSeparator
public import Papers.arxiv_2608_04583.Separator

import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Topological-to-Wagner Planarity Bridge and Planar Separator Theorem

This module bridges topological planarity (`SimpleGraph.IsTopologicallyPlanar`) to Wagner planarity
(`SimpleGraph.IsWagnerPlanar`) unconditionally under standard Lean axioms, deriving the
topologically planar form of the Lipton–Tarjan Planar Separator Theorem (`thm:planar-separator`,
`main.tex:655-657`) from `Papers.arxiv_2608_04583.PlanarSeparator`:

1. **4-terminal dichotomy** (`connected_four_terminals`): in any connected graph with 4 terminals,
   either all 4 terminals meet at a single center via internally vertex-disjoint paths (a 4-star
   spider), or the graph splits into two adjacent disjoint connected subgraphs each containing 2
   terminals.
2. **Topological-to-Wagner planarity** (`isWagnerPlanar_of_isTopologicallyPlanar`): a $K_5$ minor
   whose branch sets all admit 4-star spiders yields a $K_5$ topological minor, while any branch set
   splitting `(2, 2)` yields a $K_{3,3}$ minor; both are impossible in a topologically planar graph
   by `PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski`.
3. **Topologically planar Lipton–Tarjan separator**: direct corollary via
   `exists_alphaSeparator_of_isWagnerPlanar`.

## Main results

* `Papers.arxiv_2608_04583.isWagnerPlanar_of_isTopologicallyPlanar`: every topologically planar
  graph is Wagner-planar.
* `Papers.arxiv_2608_04583.exists_alphaSeparator_of_isTopologicallyPlanar`,
  `Papers.arxiv_2608_04583.isAlphaBalancedSeparable_of_isTopologicallyPlanar`,
  `Papers.arxiv_2608_04583.isClassAlphaBalancedSeparable_topologicallyPlanar`: Lipton–Tarjan
  Planar Separator Theorem for topologically planar graphs (`thm:planar-separator`,
  `main.tex:655-657`).
-/

public section

namespace Papers.arxiv_2608_04583

open SimpleGraph

section TopologicalPlanarBridge

private lemma exists_path_hit_first {U : Type*} {H : SimpleGraph U} {S : Set U}
    {a b : U} (w : H.Walk a b) (hb : b ∈ S) :
    ∃ (y : U) (q : H.Walk a y), y ∈ S ∧ q.IsPath ∧ ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction w with
  | nil => exact ⟨_, .nil, hb, .nil, fun z hz _ ↦ by simpa using hz⟩
  | @cons u v c h w' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, hu, .nil, fun z hz _ ↦ by simpa using hz⟩
    · obtain ⟨y, q, hy, _, hfirst⟩ := ih hb
      let r := (Walk.cons h q).toPath
      refine ⟨y, r.1, hy, r.2, fun z hz hzS ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_toPath_subset_support (Walk.cons h q) hz) with
        rfl | hzq
      · exact (hu hzS).elim
      · exact hfirst z hzq hzS

private lemma connected_induce_support {U : Type*} {H : SimpleGraph U} {a b : U}
    (w : H.Walk a b) : (H.induce {v : U | v ∈ w.support}).Connected := by
  classical
  have ha : a ∈ {v : U | v ∈ w.support} := w.start_mem_support
  let _ : Nonempty {v : U | v ∈ w.support} := ⟨⟨a, ha⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : {v : U | v ∈ w.support},
      (H.induce {v : U | v ∈ w.support}).Reachable ⟨a, ha⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(w.takeUntil z hz).induce _ fun _ hmem ↦ w.support_takeUntil_subset_support hz hmem⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_union_of_mem {U : Type*} {H : SimpleGraph U} {A B : Set U}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {v₀ : U} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (H.induce (A ∪ B)).Connected := by
  let _ : Nonempty (A ∪ B : Set U) := ⟨⟨v₀, Or.inl hvA⟩⟩
  let fA : H.induce A →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inl t.2⟩, fun h ↦ h⟩
  let fB : H.induce B →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inr t.2⟩, fun h ↦ h⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : (A ∪ B : Set U), (H.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · obtain ⟨p⟩ := hA ⟨v₀, hvA⟩ ⟨z, hzA⟩; exact ⟨p.map fA⟩
    · obtain ⟨p⟩ := hB ⟨v₀, hvB⟩ ⟨z, hzB⟩; exact ⟨p.map fB⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_image_val {V : Type*} {G : SimpleGraph V} {B : Set V}
    {X : Set (B : Set V)} (hX : ((G.induce B).induce X).Connected) :
    (G.induce (Subtype.val '' X)).Connected := by
  let f : (G.induce B).induce X →g G.induce (Subtype.val '' X) :=
    ⟨fun t ↦ ⟨t.1.1, ⟨t.1, t.2, rfl⟩⟩, fun h ↦ h⟩
  obtain ⟨x₀⟩ := hX.nonempty
  let _ : Nonempty (Subtype.val '' X : Set V) := ⟨f x₀⟩
  refine Connected.mk fun ⟨u, a, ha, hua⟩ ⟨v, b, hb, hvb⟩ ↦ ?_
  obtain ⟨p⟩ := hX ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨(p.map f).copy (Subtype.ext hua) (Subtype.ext hvb)⟩

private lemma eq_of_mem_takeUntil_of_mem_dropUntil {U : Type*} [DecidableEq U] {H : SimpleGraph U}
    {a b x : U} {p : H.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) {z : U}
    (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) : z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hx, Walk.support_append, List.nodup_append] at hnd
  have htail : z ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => rw [hq, Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
    | cons _ _ =>
      rw [hq, Walk.support_cons, List.mem_cons] at h2; simpa [hq] using h2.resolve_left hzx
  exact hnd.2.2 z h1 z htail rfl

private lemma split_spider_at_leg {U : Type*} {H : SimpleGraph U}
    {x y v₀ v₁ v₂ v₃ : U} {r₀ : H.Walk x v₀} {r₁ : H.Walk x v₁} {r₂ : H.Walk x v₂}
    {q : H.Walk v₃ y} (hr₀ : r₀.IsPath) (hy : y ∈ r₀.support) (hyx : y ≠ x)
    (h01 : ∀ z, z ∈ r₀.support → z ∈ r₁.support → z = x)
    (h02 : ∀ z, z ∈ r₀.support → z ∈ r₂.support → z = x)
    (hq : ∀ z ∈ q.support, (z ∈ r₀.support ∨ z ∈ r₁.support ∨ z ∈ r₂.support) → z = y) :
    ∃ X Y : Set U, (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
      v₀ ∈ X ∧ v₃ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b := by
  classical
  let t := r₀.takeUntil y hy
  let d := r₀.dropUntil y hy
  have hrev_path : t.reverse.IsPath := (hr₀.takeUntil hy).reverse
  cases hrev : t.reverse with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hyw t' =>
    rw [hrev, Walk.cons_isPath_iff] at hrev_path
    have ht'_sub : ∀ z, z ∈ t'.support → z ∈ t.support ∧ z ≠ y := fun z hz ↦ by
      have hmem : z ∈ t.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact ⟨hmem, fun hzy ↦ hrev_path.2 (hzy ▸ hz)⟩
    let X : Set U := {z | z ∈ d.support} ∪ {z | z ∈ q.support}
    let Y : Set U := ({z | z ∈ t'.support} ∪ {z | z ∈ r₁.support}) ∪ {z | z ∈ r₂.support}
    refine ⟨X, Y,
      connected_induce_union_of_mem (connected_induce_support d) (connected_induce_support q)
        d.start_mem_support q.end_mem_support,
      connected_induce_union_of_mem
        (connected_induce_union_of_mem (connected_induce_support t') (connected_induce_support r₁)
          t'.end_mem_support r₁.start_mem_support)
        (connected_induce_support r₂) (Or.inl t'.end_mem_support) r₂.start_mem_support,
      ?_, Or.inl d.end_mem_support, Or.inr q.start_mem_support,
      Or.inl (Or.inr r₁.end_mem_support), Or.inr r₂.end_mem_support,
      y, Or.inl d.start_mem_support, w, Or.inl (Or.inl t'.start_mem_support), hyw⟩
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with hzd | hzq
    · change z ∈ (r₀.dropUntil y hy).support at hzd
      have hzr₀ : z ∈ r₀.support := r₀.support_dropUntil_subset_support hy hzd
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2
          (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy (ht'_sub z hzt').1 hzd)
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h01 z hzr₀ hzr₁ ▸ hzd)).symm
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h02 z hzr₀ hzr₂ ▸ hzd)).symm
    · have hy_eq : z = y := by
        rcases hzY with (hzt' | hzr₁) | hzr₂
        · exact hq z hzq (Or.inl (r₀.support_takeUntil_subset_support hy (ht'_sub z hzt').1))
        · exact hq z hzq (Or.inr (Or.inl hzr₁))
        · exact hq z hzq (Or.inr (Or.inr hzr₂))
      subst hy_eq
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2 rfl
      · exact hyx (h01 z hy hzr₁)
      · exact hyx (h02 z hy hzr₂)

private lemma connected_four_terminals {U : Type*} {H : SimpleGraph U}
    (hH : H.Connected) (u : Fin 4 → U) :
    (∃ (c : U) (p : ∀ k : Fin 4, H.Walk c (u k)),
      (∀ k, (p k).IsPath) ∧
        ∀ k l, k ≠ l → ∀ z, z ∈ (p k).support → z ∈ (p l).support → z = c) ∨
      (∃ (e : Fin 4 ≃ Fin 4) (X Y : Set U),
        (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
          u (e 0) ∈ X ∧ u (e 1) ∈ X ∧ u (e 2) ∈ Y ∧ u (e 3) ∈ Y ∧
          ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b) := by
  classical
  let p01 := (hH (u 0) (u 1)).some.toPath
  obtain ⟨x, q2, hx, hq2, hq2_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ p01.1.support})
      (hH (u 2) (u 0)).some p01.1.start_mem_support
  let r0 : H.Walk x (u 0) := (p01.1.takeUntil x hx).reverse
  let r1 : H.Walk x (u 1) := p01.1.dropUntil x hx
  let r2 : H.Walk x (u 2) := q2.reverse
  have hr0 : r0.IsPath := (p01.2.takeUntil hx).reverse
  have hr1 : r1.IsPath := p01.2.dropUntil hx
  have hr2 : r2.IsPath := hq2.reverse
  have h01 : ∀ z, z ∈ r0.support → z ∈ r1.support → z = x := fun z h0 h1 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0
    exact eq_of_mem_takeUntil_of_mem_dropUntil p01.2 hx h0 h1
  have h02 : ∀ z, z ∈ r0.support → z ∈ r2.support → z = x := fun z h0 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0 h2
    exact hq2_first z h2 (p01.1.support_takeUntil_subset_support hx h0)
  have h12 : ∀ z, z ∈ r1.support → z ∈ r2.support → z = x := fun z h1 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h2
    exact hq2_first z h2 (p01.1.support_dropUntil_subset_support hx h1)
  obtain ⟨y, q3, hy, hq3, hq3_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support})
      (hH (u 3) x).some (Or.inl r0.start_mem_support)
  by_cases hyx : y = x
  · subst hyx; left
    have hr3 : q3.reverse.IsPath := hq3.reverse
    let p : ∀ k : Fin 4, H.Walk y (u k)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => q3.reverse
    have h3 : ∀ z, z ∈ q3.reverse.support →
        (z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support) → z = y := fun z hz hS ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq3_first z hz hS
    refine ⟨y, p, fun k ↦ by fin_cases k <;> assumption, fun k l hkl z hzk hzl ↦ ?_⟩
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim | exact h01 z hzk hzl | exact h01 z hzl hzk
      | exact h02 z hzk hzl | exact h02 z hzl hzk | exact h12 z hzk hzl | exact h12 z hzl hzk
      | exact h3 z hzl (Or.inl hzk) | exact h3 z hzl (Or.inr (Or.inl hzk))
      | exact h3 z hzl (Or.inr (Or.inr hzk)) | exact h3 z hzk (Or.inl hzl)
      | exact h3 z hzk (Or.inr (Or.inl hzl)) | exact h3 z hzk (Or.inr (Or.inr hzl))
  · right
    rcases hy with hy0 | hy1 | hy2
    · obtain ⟨X, Y, hX, hY, hXY, h0, h3, h1, h2, hE⟩ :=
        split_spider_at_leg hr0 hy0 hyx h01 h02 hq3_first
      refine ⟨Equiv.swap (1 : Fin 4) 3, X, Y, hX, hY, hXY, ?_, ?_, ?_, ?_, hE⟩ <;>
        simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h1, h3, h0, h2, hE⟩ :=
        split_spider_at_leg hr1 hy1 hyx (fun z ha hb ↦ h01 z hb ha) h12
          (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h2, h3, h0, h1, hE⟩ :=
        split_spider_at_leg hr2 hy2 hyx (fun z ha hb ↦ h02 z hb ha)
          (fun z ha hb ↦ h12 z hb ha) (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]

/-- Every topologically planar simple graph is Wagner-planar (excludes $K_5$ and $K_{3,3}$ as
graph minors). -/
theorem isWagnerPlanar_of_isTopologicallyPlanar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsWagnerPlanar := by
  classical
  have hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
    hG.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨fun h5 ↦ ?_, hnot33⟩
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff _ _).mp h5
  have hedge : ∀ (i j : Fin 5), i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := fun _ _ hij ↦ hBadj hij
  let att : ∀ (i j : Fin 5), i ≠ j → B i := fun i j hij ↦
    if _ : i < j then ⟨(hedge i j hij).choose, (hedge i j hij).choose_spec.1⟩
    else ⟨(hedge j i hij.symm).choose_spec.2.choose,
      (hedge j i hij.symm).choose_spec.2.choose_spec.1⟩
  have hatt_adj : ∀ (i j : Fin 5) (hij : i ≠ j), G.Adj (att i j hij).1 (att j i hij.symm).1 := by
    intro i j hij; dsimp [att]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (hedge i j hij).choose_spec.2.choose_spec.2
    · exact (hedge j i hij.symm).choose_spec.2.choose_spec.2.symm
    · exact (hij (le_antisymm (not_lt.mp h2) (not_lt.mp h1))).elim
  have hcase : ∀ i : Fin 5,
      ∃ (c : B i) (p : ∀ (j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk c (att i j hij)),
        (∀ j hij, (p j hij).IsPath) ∧
          ∀ j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ ≠ j₂ →
            ∀ z, z ∈ (p j₁ h₁).support → z ∈ (p j₂ h₂).support → z = c := by
    intro i
    let emb : Fin 4 ↪ Fin 5 := Fin.succAboveEmb i
    have hemb_ne : ∀ k : Fin 4, i ≠ emb k := fun k ↦ (Fin.succAbove_ne i k).symm
    rcases connected_four_terminals (hBconn i) (fun k ↦ att i (emb k) (hemb_ne k)) with
      ⟨c, p, hp_path, hp_disj⟩ | ⟨e, X, Y, hX, hY, hXY, hx0, hx1, hy2, hy3, a, haX, b, hbY, hab⟩
    · have hcongr : ∀ {j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ = j₂ →
          att i j₁ h₁ = att i j₂ h₂ := by rintro j _ _ _ rfl; rfl
      refine ⟨c, fun j hij ↦ (p (Fin.exists_succAbove_eq hij.symm).choose).copy rfl
          (hcongr (hemb_ne _) hij (Fin.exists_succAbove_eq hij.symm).choose_spec),
        fun j hij ↦ by
          rw [Walk.isPath_def, Walk.support_copy]; exact (hp_path _).support_nodup,
        fun j₁ j₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
      set k₁ := (Fin.exists_succAbove_eq h₁.symm).choose
      set k₂ := (Fin.exists_succAbove_eq h₂.symm).choose
      have hk₁ : emb k₁ = j₁ := (Fin.exists_succAbove_eq h₁.symm).choose_spec
      have hk₂ : emb k₂ = j₂ := (Fin.exists_succAbove_eq h₂.symm).choose_spec
      rw [Walk.support_copy] at hz₁ hz₂
      exact hp_disj k₁ k₂ (fun h ↦ hne (hk₁.symm.trans (h ▸ hk₂))) z hz₁ hz₂
    · exfalso; apply hnot33
      let X' : Set V := Subtype.val '' X
      let Y' : Set V := Subtype.val '' Y
      have hX'_sub : X' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
      have hY'_sub : Y' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
      have hXY' : Disjoint X' Y' := Set.disjoint_image_of_injective Subtype.val_injective hXY
      have hne_all : ∀ k l : Fin 4, k ≠ l → emb (e k) ≠ emb (e l) :=
        fun _ _ hkl ↦ emb.injective.ne (e.injective.ne hkl)
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => X' | Sum.inl 1 => B (emb (e 2)) | Sum.inl 2 => B (emb (e 3))
        | Sum.inr 0 => Y' | Sum.inr 1 => B (emb (e 0)) | Sum.inr 2 => B (emb (e 1))
      refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBne _ | exact ⟨a.1, ⟨a, haX, rfl⟩⟩ | exact ⟨b.1, ⟨b, hbY, rfl⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBconn _ | exact connected_induce_image_val hX
          | exact connected_induce_image_val hY
      · intro u v huv
        have hdisj_X : ∀ k : Fin 4, Disjoint X' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hX'_sub
        have hdisj_Y : ∀ k : Fin 4, Disjoint Y' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hY'_sub
        rcases u with r | r <;> rcases v with s | s <;> fin_cases r <;> fin_cases s
        all_goals first
          | exact (huv rfl).elim | exact hXY' | exact hXY'.symm
          | exact hdisj_X _ | exact (hdisj_X _).symm | exact hdisj_Y _ | exact (hdisj_Y _).symm
          | exact hBdisj (hne_all _ _ (by decide))
      · have hpair : ∀ (r s : Fin 3), ∃ x ∈ M (Sum.inl r), ∃ y ∈ M (Sum.inr s), G.Adj x y := by
          let hk := fun k : Fin 4 ↦ hemb_ne (e k)
          intro r s; fin_cases r <;> fin_cases s
          · exact ⟨a.1, ⟨a, haX, rfl⟩, b.1, ⟨b, hbY, rfl⟩, hab⟩
          · exact ⟨_, ⟨_, hx0, rfl⟩, _, (att _ i (hk 0).symm).2, hatt_adj i _ (hk 0)⟩
          · exact ⟨_, ⟨_, hx1, rfl⟩, _, (att _ i (hk 1).symm).2, hatt_adj i _ (hk 1)⟩
          · exact ⟨_, (att _ i (hk 2).symm).2, _, ⟨_, hy2, rfl⟩, hatt_adj _ i (hk 2).symm⟩
          · exact hBadj (hne_all 2 0 (by decide))
          · exact hBadj (hne_all 2 1 (by decide))
          · exact ⟨_, (att _ i (hk 3).symm).2, _, ⟨_, hy3, rfl⟩, hatt_adj _ i (hk 3).symm⟩
          · exact hBadj (hne_all 3 0 (by decide))
          · exact hBadj (hne_all 3 1 (by decide))
        rintro (r | r) (s | s) huv
        · simp at huv
        · exact hpair r s
        · obtain ⟨x, hx, y, hy, hxy⟩ := hpair s r; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp at huv
  apply hG.not_isTopologicalMinor_completeGraph_fin5
  let c : ∀ i : Fin 5, B i := fun i ↦ (hcase i).choose
  let p : ∀ (i j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk (c i) (att i j hij) :=
    fun i ↦ (hcase i).choose_spec.choose
  have hp_path : ∀ i j hij, (p i j hij).IsPath := fun i ↦ (hcase i).choose_spec.choose_spec.1
  have hp_disj : ∀ i j₁ j₂ h₁ h₂, j₁ ≠ j₂ →
      ∀ z, z ∈ (p i j₁ h₁).support → z ∈ (p i j₂ h₂).support → z = c i :=
    fun i ↦ (hcase i).choose_spec.choose_spec.2
  let f : Fin 5 → V := fun i ↦ (c i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    change (c i).1 = (c j).1 at hij
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c i).2 (hij ▸ (c j).2)
  let lift : ∀ i : Fin 5, G.induce (B i) →g G := fun _ ↦ ⟨Subtype.val, fun h ↦ h⟩
  let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → G.Walk (f i) (f j) := fun i j hij ↦
    ((p i j hij).map (lift i)).append
      (.cons (hatt_adj i j hij) ((p j i hij.symm).map (lift j)).reverse)
  have hP_mem : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (P hij).support →
      (∃ hz : z ∈ B i, ⟨z, hz⟩ ∈ (p i j hij).support) ∨
        (∃ hz : z ∈ B j, ⟨z, hz⟩ ∈ (p j i hij.symm).support) := by
    intro i j hij z hz
    dsimp only [P] at hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_reverse, List.mem_reverse, Walk.support_map, Walk.support_map,
      List.mem_map, List.mem_map] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t.2, ht⟩
    · exact Or.inr ⟨t.2, ht⟩
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j hij
    have hnd1 := ((hp_path i j hij).map (f := lift i) Subtype.val_injective).support_nodup
    have hnd2 :=
      (((hp_path j i hij.symm).map (f := lift j) Subtype.val_injective).reverse).support_nodup
    dsimp only [P]
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Walk.support_map, List.mem_map] at ha
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at hb
    rcases ha with ⟨ta, _, rfl⟩; rcases hb with ⟨tb, _, htb⟩
    change tb.1 = ta.1 at htb
    exact Set.disjoint_left.mp (hBdisj hij) ta.2 (htb ▸ tb.2)
  · intro i j hij w hw
    rcases hP_mem hij hw with ⟨hz, _⟩ | ⟨hz, _⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
    · right; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
    have hdisj_aux : ∀ {a b c' d : Fin 5} (hab : a ≠ b) (hcd : c' ≠ d),
        s(a, b) ≠ s(c', d) → (∃ hza : z ∈ B a, ⟨z, hza⟩ ∈ (p a b hab).support) →
        (∃ hzc : z ∈ B c', ⟨z, hzc⟩ ∈ (p c' d hcd).support) → z = f a ∧ z = f c' := by
      intro a b c' d hab hcd hne' ⟨hza, hpa⟩ ⟨hzc, hpc⟩
      obtain rfl : a = c' := by
        by_contra hne_ac; exact Set.disjoint_left.mp (hBdisj hne_ac) hza hzc
      have heq := hp_disj a b d hab hcd (fun h ↦ hne' (by rw [h])) ⟨z, hza⟩ hpa hpc
      exact ⟨congrArg Subtype.val heq, congrArg Subtype.val heq⟩
    rcases hP_mem h₁ hz₁ with h1a | h1b <;> rcases hP_mem h₂ hz₂ with h2a | h2b
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂ hne h1a h2a; exact ⟨Or.inl e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂.symm (by rwa [Sym2.eq_swap (a := j₂)]) h1a h2b
      exact ⟨Or.inl e1, Or.inr e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂ (by rwa [Sym2.eq_swap (a := j₁)]) h1b h2a
      exact ⟨Or.inr e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := j₁), Sym2.eq_swap (a := j₂)]) h1b h2b
      exact ⟨Or.inr e1, Or.inr e2⟩

/-- **Lipton–Tarjan Planar Separator Theorem (topologically planar version, `thm:planar-separator`,
`main.tex:655-657`)**: every finite topologically planar graph on `n` vertices admits a
`(2/3)`-separator of size at most `⌊2√2 √n⌋`. -/
theorem exists_alphaSeparator_of_isTopologicallyPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧ S.ncard ≤ planarSepBound (Nat.card V) :=
  exists_alphaSeparator_of_isWagnerPlanar (isWagnerPlanar_of_isTopologicallyPlanar hP)

/-- Every finite topologically planar graph is `(2/3, planarSepBound)`-balanced-separable
(`thm:planar-separator`, `main.tex:655-657`). -/
theorem isAlphaBalancedSeparable_of_isTopologicallyPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    IsAlphaBalancedSeparable G (2 / 3) planarSepBound :=
  isAlphaBalancedSeparable_of_isWagnerPlanar (isWagnerPlanar_of_isTopologicallyPlanar hP)

/-- The hereditary class of finite topologically planar graphs is
`(2/3, planarSepBound)`-balanced-separable (`thm:planar-separator`, `main.tex:655-657`). -/
theorem isClassAlphaBalancedSeparable_topologicallyPlanar :
    IsClassAlphaBalancedSeparable
      (fun {X : Type} (G : SimpleGraph X) ↦ Finite X ∧ G.IsTopologicallyPlanar)
      (2 / 3) planarSepBound :=
  isClassAlphaBalancedSeparable_of_hereditary
    (isHereditaryClass_of_forall fun G ⟨_, hP⟩ X ↦
      ⟨inferInstance, (SimpleGraph.Copy.induce G X).isTopologicallyPlanar hP⟩)
    (fun _ ⟨_, hP⟩ ↦ exists_alphaSeparator_of_isTopologicallyPlanar hP)

end TopologicalPlanarBridge

end Papers.arxiv_2608_04583
