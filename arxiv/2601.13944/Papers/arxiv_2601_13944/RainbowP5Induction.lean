module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark
   Budden, "Gallai-Ramsey Numbers for $\ell$-Connected Graphs", arXiv:2601.13944,
   https://arxiv.org/abs/2601.13944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13944.Defs
public import Papers.arxiv_2601_13944.ConnectivityAndK5
public import Papers.arxiv_2601_13944.RainbowStarStructure
public import Papers.arxiv_2601_13944.RainbowP5Structure

import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Structural Classification of Rainbow $P_5$-Free Edge-Colorings: Induction

- Section 1, `\label{Thm:P_5}` (lines 119–135): Thomason–Wagner structural theorem (`|V| ≥ 5`)
  and exact-$k$ specializations for $k = 4$ and $k \ge 5$, proved strictly under standard Lean
  axioms. Connectivity extraction lemmas live in
  `Papers/arxiv_2601_13944/RainbowP5Extraction.lean`.

## Main declarations

- General classification (`|V| ≥ 5`): `rainbow_pathGraph_five_structure`.
- Exact-$k$ specializations: `rainbow_pathGraph_five_exact_four`,
  `rainbow_pathGraph_five_exact_four_of_six_le`, and `rainbow_pathGraph_five_exact_five_le`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944`):
- Section 1, `\label{Thm:P_5}` (lines 119–135): `rainbow_pathGraph_five_structure`,
  `rainbow_pathGraph_five_exact_four`, `rainbow_pathGraph_five_exact_four_of_six_le`, and
  `rainbow_pathGraph_five_exact_five_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Path, Deletion, and Color-Exclusion Helpers -/

section Helpers

private lemma topGet_symm {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) {x y : V}
    (h : x ≠ y) : C.get x y h = C.get y x h.symm :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma get_eq_of_sym2 {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) {x y p q : V}
    (hx : x ≠ y) (hp : p ≠ q) (hs : s(x, y) = s(p, q)) : C.get x y hx = C.get p q hp :=
  congrArg C (Subtype.ext hs)

private lemma sym2_val_eq {V : Type*} {v : V} {p q a b : ↑({v}ᶜ : Set V)}
    (h : s(p, q) = s(a, b)) : s(p.1, q.1) = s(a.1, b.1) := by
  simpa using congrArg (Sym2.map Subtype.val) h

private lemma vne {V : Type*} {v : V} {x y : ↑({v}ᶜ : Set V)} (h : x ≠ y) : x.1 ≠ y.1 :=
  Subtype.val_injective.ne h

private lemma v_ne_del {V : Type*} {v : V} (x : ↑({v}ᶜ : Set V)) : v ≠ x.1 := fun h ↦ x.2 h.symm
private lemma del_ne_v {V : Type*} {v : V} (x : ↑({v}ᶜ : Set V)) : x.1 ≠ v := x.2

private lemma nodup3_mk {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup := by
  simp [List.nodup_cons, hab, hac, hbc]

private lemma nodup4_mk {α : Type*} {w x y z : α}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    [w, x, y, z].Nodup := by
  simp [List.nodup_cons, hwx, hwy, hwz, hxy, hxz, hyz]

private lemma nodup5_mk {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (b_d : b ≠ d) (b_e : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, hab, hac, had, hae, hbc, b_d, b_e, hcd, hce, hde]

private lemma nodup3_unpk {α : Type*} {a b c : α} (h : [a, b, c].Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

private lemma nodup4_unpk {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

private lemma nodup5_unpk {α : Type*} {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩,
    ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩, ⟨h.2.2.1.1, h.2.2.1.2⟩, h.2.2.2.1⟩

private lemma p5_no_rainbow {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C)
    {v₀ v₁ v₂ v₃ v₄ : V} (hn : [v₀, v₁, v₂, v₃, v₄].Nodup)
    {h01 : v₀ ≠ v₁} {h12 : v₁ ≠ v₂} {h23 : v₂ ≠ v₃} {h34 : v₃ ≠ v₄}
    (hc : [C.get v₀ v₁ h01, C.get v₁ v₂ h12, C.get v₂ v₃ h23, C.get v₃ v₄ h34].Nodup) : False :=
  hno ((hasRainbowCopy_pathGraph_five_iff C).mpr ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, hn, hc⟩)

private lemma p5_edge0_mem {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v₀ v₁ v₂ v₃ v₄ : V}
    (hn : [v₀, v₁, v₂, v₃, v₄].Nodup) {h01 : v₀ ≠ v₁} {h12 : v₁ ≠ v₂}
    {h23 : v₂ ≠ v₃} {h34 : v₃ ≠ v₄} {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc1 : C.get v₁ v₂ h12 = x) (hc2 : C.get v₂ v₃ h23 = y) (hc3 : C.get v₃ v₄ h34 = z) :
    C.get v₀ v₁ h01 = x ∨ C.get v₀ v₁ h01 = y ∨ C.get v₀ v₁ h01 = z := by
  by_contra! hnot
  refine p5_no_rainbow hno hn (h01 := h01) (h12 := h12) (h23 := h23) (h34 := h34) ?_
  rw [hc1, hc2, hc3]; exact nodup4_mk hnot.1 hnot.2.1 hnot.2.2 hxy hxz hyz

private lemma p5_v_mem {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : V}
    {p q r s : ↑({v}ᶜ : Set V)} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc1 : C.get p.1 q.1 (vne hpq) = x) (hc2 : C.get q.1 r.1 (vne hqr) = y)
    (hc3 : C.get r.1 s.1 (vne hrs) = z) :
    C.get v p.1 (v_ne_del p) = x ∨ C.get v p.1 (v_ne_del p) = y ∨
      C.get v p.1 (v_ne_del p) = z :=
  p5_edge0_mem hno (nodup5_mk (v_ne_del _) (v_ne_del _) (v_ne_del _) (v_ne_del _) (vne hpq)
    (vne hpr) (vne hps) (vne hqr) (vne hqs) (vne hrs))
    (h01 := v_ne_del p) (h12 := vne hpq) (h23 := vne hqr) (h34 := vne hrs) hxy hxz hyz hc1 hc2 hc3

private lemma p5_dv_mem {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : V}
    {p q r s : ↑({v}ᶜ : Set V)} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc1 : C.get v q.1 (v_ne_del q) = x) (hc2 : C.get q.1 r.1 (vne hqr) = y)
    (hc3 : C.get r.1 s.1 (vne hrs) = z) :
    C.get v p.1 (v_ne_del p) = x ∨ C.get v p.1 (v_ne_del p) = y ∨
      C.get v p.1 (v_ne_del p) = z := by
  rw [← topGet_symm C (del_ne_v p)]
  exact p5_edge0_mem hno (nodup5_mk (del_ne_v _) (vne hpq) (vne hpr) (vne hps) (v_ne_del _)
    (v_ne_del _) (v_ne_del _) (vne hqr) (vne hqs) (vne hrs))
    (h01 := del_ne_v p) (h12 := v_ne_del q) (h23 := vne hqr) (h34 := vne hrs) hxy hxz hyz
    hc1 hc2 hc3

private lemma p5_del_v_mem {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : V}
    {p q r s : ↑({v}ᶜ : Set V)} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc0 : C.get v p.1 (v_ne_del p) = x) (hc2 : C.get q.1 r.1 (vne hqr) = y)
    (hc3 : C.get r.1 s.1 (vne hrs) = z) :
    C.get v q.1 (v_ne_del q) = x ∨ C.get v q.1 (v_ne_del q) = y ∨
      C.get v q.1 (v_ne_del q) = z := by
  by_contra! hnot
  refine p5_no_rainbow hno (nodup5_mk (del_ne_v _) (vne hpq) (vne hpr) (vne hps) (v_ne_del _)
      (v_ne_del _) (v_ne_del _) (vne hqr) (vne hqs) (vne hrs))
    (h01 := del_ne_v p) (h12 := v_ne_del q) (h23 := vne hqr) (h34 := vne hrs) ?_
  rw [topGet_symm C (del_ne_v p), hc0, hc2, hc3]
  exact nodup4_mk hnot.1.symm hxy hxz hnot.2.1 hnot.2.2 hyz

private lemma mem_three_inter {α : Type*} {t a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : t = a ∨ t = b ∨ t = d) (h2 : t = a ∨ t = c ∨ t = d)
    (h3 : t = b ∨ t = c ∨ t = d) : t = d := by
  rcases h1 with rfl | rfl | rfl <;> simp_all

private lemma mem_two_inter {α : Type*} {t a b c d : α}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : t = a ∨ t = b ∨ t = d) (h2 : t = a ∨ t = c ∨ t = d) : t = a ∨ t = d := by
  rcases h1 with rfl | rfl | rfl <;> simp_all

private def delCopy {V : Type*} (v : V) :
    SimpleGraph.Copy (⊤ : SimpleGraph ↑({v}ᶜ : Set V)) (⊤ : SimpleGraph V) :=
  ⟨⟨Subtype.val, fun h ↦ vne h⟩, Subtype.val_injective⟩

private noncomputable def delLabeling {V K : Type*}
    (C : SimpleGraph.TopEdgeLabeling V K) (v : V) :
    SimpleGraph.TopEdgeLabeling ↑({v}ᶜ : Set V) K :=
  SimpleGraph.EdgeLabeling.pullback C (delCopy v).toHom

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↑({v}ᶜ : Set V) = Fintype.card V - 1 := by
  change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma exists_avoiding_three_col {V K : Type*}
    {C : SimpleGraph.TopEdgeLabeling V K} (h4 : 4 ≤ (Set.range C).ncard) (a b c : K) :
    ∃ d ∈ Set.range C, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have hnot : ¬ Set.range C ⊆ ({a, b, c} : Set K) := fun hsub ↦ by
    have hcard : ({a, b, c} : Set K).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    have := Set.ncard_le_ncard hsub (by simp); omega
  obtain ⟨d, hd, hnin⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnin
  exact ⟨d, hd, hnin.1, hnin.2.1, hnin.2.2⟩

private lemma two_le_card_sdiff_three {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 5 ≤ Fintype.card V) (a b c : V) :
    2 ≤ (Finset.univ \ ({a, b, c} : Finset V)).card := by
  have hle : ({a, b, c} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega

private lemma exists_not_mem_four {V : Type*} [Fintype V]
    (hV : 5 ≤ Fintype.card V) (a b c d : V) : ∃ x : V, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  classical
  have hle : ({a, b, c, d} : Finset V).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have hne : (Finset.univ \ ({a, b, c, d} : Finset V)).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
  obtain ⟨x, hx⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩

end Helpers

/-! ### 2. Subcase A: Every Vertex-Deleted Subgraph Uses at Most 3 Colors -/

section SubcaseA

private def appearsAvoid {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (v : V) (c : K) : Prop :=
  ∃ (x y : V) (hxy : x ≠ y), x ≠ v ∧ y ≠ v ∧ C.get x y hxy = c

private lemma mem_range_delLabeling_iff {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    {v : V} {c : K} : c ∈ Set.range (delLabeling C v) ↔ appearsAvoid C v c := by
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | hf x y => exact ⟨x.1, y.1, vne he, x.2, y.2, rfl⟩
  · rintro ⟨x, y, hxy, hxv, hyv, rfl⟩
    exact ⟨⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), fun h ↦ hxy (congrArg Subtype.val h)⟩, rfl⟩

private lemma induction_step_all_le_three {V K : Type*} [Fintype V]
    (hV : 6 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K}
    (h4 : 4 ≤ (Set.range C).ncard) (hall : ∀ v : V, (Set.range (delLabeling C v)).ncard ≤ 3) :
    ∃ d ∈ Set.range C, IsDominantColor C d ∧ IsDominantColorPartition C d := by
  classical
  have hRfin : (Set.range C).Finite := Set.finite_range C
  let R : Finset K := hRfin.toFinset
  have hRcard_ge : 4 ≤ R.card := by rw [← Set.ncard_eq_toFinset_card _ hRfin]; exact h4
  let kill : V → Finset K := fun v ↦ R.filter (fun c ↦ ¬ appearsAvoid C v c)
  let killers : K → Finset V := fun c ↦ Finset.univ.filter (fun v ↦ ¬ appearsAvoid C v c)
  let S : Finset K := R.filter (fun c ↦ (killers c).Nonempty)
  have hkill_sub : ∀ v, kill v ⊆ R := fun v ↦ Finset.filter_subset _ _
  have hS_sub : S ⊆ R := Finset.filter_subset _ _
  have hkill_ge : ∀ v : V, R.card - 3 ≤ (kill v).card := fun v ↦ by
    have hC'fin : (Set.range (delLabeling C v)).Finite := Set.finite_range _
    have hsub : R \ kill v ⊆ hC'fin.toFinset := fun c hc ↦ by
      rw [Finset.mem_sdiff] at hc
      refine hC'fin.mem_toFinset.mpr (mem_range_delLabeling_iff.mpr ?_)
      by_contra hnot; exact hc.2 (Finset.mem_filter.mpr ⟨hc.1, hnot⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (hkill_sub v), ← Set.ncard_eq_toFinset_card _ hC'fin] at hle
    have h3 := hall v; omega
  have hkillers_pair : ∀ {x y : V} (hxy : x ≠ y),
      killers (C.get x y hxy) ⊆ ({x, y} : Finset V) := fun {x y} hxy w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra! hne
    exact (Finset.mem_filter.mp hw).2 ⟨x, y, hxy, hne.1.symm, hne.2.symm, rfl⟩
  have hkillers_le : ∀ c ∈ R, (killers c).card ≤ 2 := fun c hc ↦ by
    obtain ⟨⟨ed, hed⟩, rfl⟩ := hRfin.mem_toFinset.mp hc
    induction ed using Sym2.inductionOn with | hf x y =>
    exact (Finset.card_le_card (hkillers_pair hed)).trans Finset.card_le_two
  have hsum_eq : ∑ v : V, (kill v).card = ∑ c ∈ S, (killers c).card := by
    have hL : ∑ v : V, (kill v).card =
        ∑ v : V, ∑ c ∈ R, (if ¬ appearsAvoid C v c then 1 else 0) :=
      Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
    have hR : ∑ c ∈ R, (killers c).card =
        ∑ c ∈ R, ∑ v : V, (if ¬ appearsAvoid C v c then 1 else 0) :=
      Finset.sum_congr rfl fun c _ ↦ Finset.card_filter _ _
    have hS : ∑ c ∈ R, (killers c).card = ∑ c ∈ S, (killers c).card := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun c ↦ (killers c).Nonempty)]
      have hz : ∑ c ∈ R.filter (fun c ↦ ¬ (killers c).Nonempty), (killers c).card = 0 :=
        Finset.sum_eq_zero fun c hc ↦ Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hc).2)
      rw [hz, add_zero]
    rw [hL, Finset.sum_comm, ← hR, hS]
  have hsum_lo : Fintype.card V * (R.card - 3) ≤ ∑ v : V, (kill v).card := by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hkill_ge v
    rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have hsum_hi : ∑ c ∈ S, (killers c).card ≤ 2 * S.card := by
    have h1 := Finset.sum_le_sum fun c hc ↦ hkillers_le c (hS_sub hc)
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h1
  have hS_le_R : S.card ≤ R.card := Finset.card_le_card hS_sub
  have h6_lo : 6 * (R.card - 3) ≤ ∑ v : V, (kill v).card :=
    (Nat.mul_le_mul_right (R.card - 3) hV).trans hsum_lo
  have hR4 : R.card = 4 := by omega
  have hS_ne4 : S.card ≠ 4 := fun hS4 ↦ by
    have hSR : S = R := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hchoose : ∀ c : S, ∃ v : V, v ∈ killers c.1 := fun c ↦ (Finset.mem_filter.mp c.2).2
    let f : S → V := fun c ↦ (hchoose c).choose
    let T : Finset V := Finset.univ.image f
    have hT_le : T.card ≤ 4 := Finset.card_image_le.trans (by simp [hS4])
    have hdiff : 2 ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hdiff)
    have hc₀S : C.get x y hxy ∈ S := hSR ▸ hRfin.mem_toFinset.mpr ⟨⟨s(x, y), hxy⟩, rfl⟩
    have hv₀_T : f ⟨C.get x y hxy, hc₀S⟩ ∈ T := Finset.mem_image_of_mem f (Finset.mem_univ _)
    exact (Finset.mem_filter.mp (hchoose ⟨C.get x y hxy, hc₀S⟩).choose_spec).2
      ⟨x, y, hxy, fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hv₀_T),
        fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hv₀_T), rfl⟩
  have hsum_lo1 : Fintype.card V ≤ ∑ v : V, (kill v).card := by simpa [hR4] using hsum_lo
  have hS3 : S.card = 3 := by rw [hR4] at h6_lo; omega
  have hsum_hi6 : ∑ c ∈ S, (killers c).card ≤ 6 := by simpa [hS3] using hsum_hi
  have hV6 : Fintype.card V = 6 := by omega
  have hkill_eq1 : ∀ v : V, (kill v).card = 1 := fun v ↦ by
    have hge1 : 1 ≤ (kill v).card := by have := hkill_ge v; omega
    by_contra hne1
    have hrest : 5 ≤ ∑ w ∈ Finset.univ.erase v, (kill w).card := by
      have h1 : ∑ _w ∈ Finset.univ.erase v, 1 ≤ ∑ w ∈ Finset.univ.erase v, (kill w).card :=
        Finset.sum_le_sum fun w _ ↦ by have := hkill_ge w; omega
      rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hV6, smul_eq_mul] at h1
    have := Finset.add_sum_erase Finset.univ (fun w ↦ (kill w).card) (Finset.mem_univ v); omega
  have hkillers_eq2 : ∀ c ∈ S, (killers c).card = 2 := fun c hc ↦ by
    have hle2 := hkillers_le c (hS_sub hc)
    by_contra hne2
    have hrest : ∑ c' ∈ S.erase c, (killers c').card ≤ 4 := by
      have h1 : ∑ c' ∈ S.erase c, (killers c').card ≤ ∑ _c' ∈ S.erase c, 2 :=
        Finset.sum_le_sum fun c' hc' ↦ hkillers_le c' (hS_sub (Finset.mem_of_mem_erase hc'))
      rwa [Finset.sum_const, Finset.card_erase_of_mem hc, hS3, smul_eq_mul] at h1
    have hsum6c : ∑ c' ∈ S, (killers c').card = 6 := by
      rw [← hsum_eq, Finset.sum_congr rfl fun v _ ↦ hkill_eq1 v,
        Finset.sum_const, Finset.card_univ, hV6, smul_eq_mul]
    have := Finset.add_sum_erase S (fun c' ↦ (killers c').card) hc; omega
  have hdiff1 : (R \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hS_sub, hR4, hS3]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hdR : d ∈ R := (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).1
  have hdom : IsDominantColor C d := by
    rw [isDominantColor_iff]
    intro v x y hvx hvy hx hy
    have memS : ∀ {z : V} (hvz : v ≠ z), C.get v z hvz ≠ d → C.get v z hvz ∈ S :=
      fun {z} hvz hne ↦ by
        have hR : C.get v z hvz ∈ R := hRfin.mem_toFinset.mpr ⟨⟨s(v, z), hvz⟩, rfl⟩
        by_contra hnin
        have hm : C.get v z hvz ∈ R \ S := Finset.mem_sdiff.mpr ⟨hR, hnin⟩
        rw [hd_eq, Finset.mem_singleton] at hm; exact hne hm
    have hv_kill : ∀ {z : V} (hvz : v ≠ z), C.get v z hvz ∈ S → C.get v z hvz ∈ kill v :=
      fun {z} hvz hcS ↦ by
        have hkeq : killers (C.get v z hvz) = {v, z} :=
          Finset.eq_of_subset_of_card_le (hkillers_pair hvz)
            (by rw [Finset.card_pair hvz, hkillers_eq2 _ hcS])
        have hv_k : v ∈ killers (C.get v z hvz) := hkeq ▸ Finset.mem_insert_self v {z}
        exact Finset.mem_filter.mpr ⟨hS_sub hcS, (Finset.mem_filter.mp hv_k).2⟩
    have hv1 := hv_kill hvx (memS hvx hx); have hv2 := hv_kill hvy (memS hvy hy)
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (hkill_eq1 v)
    rw [hc₀, Finset.mem_singleton] at hv1 hv2; exact hv1.trans hv2.symm
  exact ⟨d, hRfin.mem_toFinset.mp hdR, hdom,
    (isDominantColorPartition_iff_isDominantColor C d).mpr hdom⟩

end SubcaseA

/-! ### 3. Subcase B: Lifting Vertex-Deleted Templates `(f)–(b)` -/

section SubcaseB

private lemma lift_typeF {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) (v : V)
    (hF : IsP5TypeF (delLabeling C v)) : False := by
  rw [isP5TypeF_iff] at hF
  obtain ⟨a, b, c, d, e, c₁, c₂, c₃, c₄, hvnod, hcnod, _, hc1, hc2, hc3, hc4⟩ := hF
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := nodup5_unpk hvnod
  obtain ⟨hc12, hc13, hc14, hc23, hc24, hc34⟩ := nodup4_unpk hcnod
  have h1 : ∀ {x y : ↑({v}ᶜ : Set V)} (h : x ≠ y),
      (s(x, y) = s(a, d) ∨ s(x, y) = s(a, e) ∨ s(x, y) = s(b, c)) →
      C.get x.1 y.1 (vne h) = c₁ := fun h hs ↦ (hc1 h).mpr hs
  have h2 : ∀ {x y : ↑({v}ᶜ : Set V)} (h : x ≠ y),
      (s(x, y) = s(b, d) ∨ s(x, y) = s(b, e) ∨ s(x, y) = s(a, c)) →
      C.get x.1 y.1 (vne h) = c₂ := fun h hs ↦ (hc2 h).mpr hs
  have h3 : ∀ {x y : ↑({v}ᶜ : Set V)} (h : x ≠ y),
      (s(x, y) = s(c, d) ∨ s(x, y) = s(c, e) ∨ s(x, y) = s(a, b)) →
      C.get x.1 y.1 (vne h) = c₃ := fun h hs ↦ (hc3 h).mpr hs
  have h4 : ∀ {x y : ↑({v}ᶜ : Set V)} (h : x ≠ y),
      s(x, y) = s(d, e) → C.get x.1 y.1 (vne h) = c₄ := fun h hs ↦ (hc4 h).mpr hs
  have hva : C.get v a.1 (v_ne_del a) = c₄ := mem_three_inter hc12 hc13 hc14 hc23 hc24 hc34
    ((p5_v_mem hno had hae hab hde hbd.symm hbe.symm hc14 hc12 hc24.symm
      (h1 had (Or.inl rfl)) (h4 hde rfl) (h2 hbe.symm (Or.inr (Or.inl Sym2.eq_swap)))).imp_right
      Or.symm)
    ((p5_v_mem hno had hae hac hde hcd.symm hce.symm hc14 hc13 hc34.symm
      (h1 had (Or.inl rfl)) (h4 hde rfl) (h3 hce.symm (Or.inr (Or.inl Sym2.eq_swap)))).imp_right
      Or.symm)
    (by rcases p5_v_mem hno hab had hae hbd hbe hde hc23.symm hc34 hc24
          (h3 hab (Or.inr (Or.inr rfl))) (h2 hbd (Or.inl rfl)) (h4 hde rfl) with h | h | h <;>
        simp [h])
  have hvb : C.get v b.1 (v_ne_del b) = c₄ := mem_three_inter hc12 hc13 hc14 hc23 hc24 hc34
    (by rcases p5_v_mem hno hbd hbe hab.symm hde had.symm hae.symm hc24 hc12.symm hc14.symm
          (h2 hbd (Or.inl rfl)) (h4 hde rfl) (h1 hae.symm (Or.inr (Or.inl Sym2.eq_swap))) with
          h | h | h <;> simp [h])
    (by rcases p5_v_mem hno hab.symm hbd hbe had hae hde hc13.symm hc34 hc14
          (h3 hab.symm (Or.inr (Or.inr Sym2.eq_swap))) (h1 had (Or.inl rfl)) (h4 hde rfl) with
          h | h | h <;> simp [h])
    ((p5_v_mem hno hbd hbe hbc hde hcd.symm hce.symm hc24 hc23 hc34.symm
      (h2 hbd (Or.inl rfl)) (h4 hde rfl) (h3 hce.symm (Or.inr (Or.inl Sym2.eq_swap)))).imp_right
      Or.symm)
  have hvc : C.get v c.1 (v_ne_del c) = c₄ := mem_three_inter hc12 hc13 hc14 hc23 hc24 hc34
    (by rcases p5_v_mem hno hac.symm hcd hce had hae hde hc12.symm hc24 hc14
          (h2 hac.symm (Or.inr (Or.inr Sym2.eq_swap))) (h1 had (Or.inl rfl)) (h4 hde rfl) with
          h | h | h <;> simp [h])
    (by rcases p5_v_mem hno hcd hce hac.symm hde had.symm hae.symm hc34 hc13.symm hc14.symm
          (h3 hcd (Or.inl rfl)) (h4 hde rfl) (h1 hae.symm (Or.inr (Or.inl Sym2.eq_swap))) with
          h | h | h <;> simp [h])
    (by rcases p5_v_mem hno hcd hce hbc.symm hde hbd.symm hbe.symm hc34 hc23.symm hc24.symm
          (h3 hcd (Or.inl rfl)) (h4 hde rfl) (h2 hbe.symm (Or.inr (Or.inl Sym2.eq_swap))) with
          h | h | h <;> simp [h])
  have q0 := p5_v_mem hno had.symm hcd.symm hde hac hae hce hc12 hc13 hc23
    (h1 had.symm (Or.inl Sym2.eq_swap)) (h2 hac (Or.inr (Or.inr rfl)))
    (h3 hce (Or.inr (Or.inl rfl)))
  have q1 := p5_dv_mem hno hbd.symm had.symm hcd.symm hab.symm hbc hac hc34.symm hc24.symm hc23.symm
    hvb (h3 hab.symm (Or.inr (Or.inr Sym2.eq_swap))) (h2 hac (Or.inr (Or.inr rfl)))
  have q2 := p5_dv_mem hno had.symm hbd.symm hcd.symm hab hac hbc hc34.symm hc14.symm hc13.symm
    hva (h3 hab (Or.inr (Or.inr rfl))) (h1 hbc (Or.inr (Or.inr rfl)))
  have q3 := p5_dv_mem hno had.symm hcd.symm hbd.symm hac hab hbc.symm hc24.symm hc14.symm hc12.symm
    hva (h2 hac (Or.inr (Or.inr rfl))) (h1 hbc.symm (Or.inr (Or.inr Sym2.eq_swap)))
  rcases q0 with h | h | h <;> rw [h] at q1 q2 q3
  · rcases q1 with e | e | e <;> [exact hc14 e; exact hc13 e; exact hc12 e]
  · rcases q2 with e | e | e <;> [exact hc24 e; exact hc23 e; exact hc12 e.symm]
  · rcases q3 with e | e | e <;> [exact hc34 e; exact hc23 e.symm; exact hc13 e.symm]

private lemma mk_typeD_of_k4 {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    {A B C' D : V} (hn : [A, B, C', D].Nodup) {k₁ k₂ k₃ k₄ : K} (hkn : [k₁, k₂, k₃, k₄].Nodup)
    (hout : ∀ {x y : V} (h : x ≠ y),
      s(x, y) ∉ ({s(A, B), s(A, C'), s(A, D), s(B, C'), s(B, D), s(C', D)} : Set (Sym2 V)) →
      C.get x y h = k₁)
    {hAB : A ≠ B} {hAC : A ≠ C'} {hBC : B ≠ C'} {hAD : A ≠ D} {hBD : B ≠ D} {hCD : C' ≠ D}
    (cAB : C.get A B hAB = k₂) (cAC : C.get A C' hAC = k₃) (cBC : C.get B C' hBC = k₄)
    (cAD : C.get A D hAD = k₁ ∨ C.get A D hAD = k₄)
    (cBD : C.get B D hBD = k₁) (cCD : C.get C' D hCD = k₁) : IsP5TypeD C := by
  obtain ⟨hvn1, hvn2, _, hvn4, _, _⟩ := nodup4_unpk hn
  have hcases : ∀ {x y : V} (h : x ≠ y),
      (s(x, y) = s(A, B) ∧ C.get x y h = k₂) ∨ (s(x, y) = s(A, C') ∧ C.get x y h = k₃) ∨
      (s(x, y) = s(A, D) ∧ (C.get x y h = k₁ ∨ C.get x y h = k₄)) ∨
      (s(x, y) = s(B, C') ∧ C.get x y h = k₄) ∨ (s(x, y) = s(B, D) ∧ C.get x y h = k₁) ∨
      (s(x, y) = s(C', D) ∧ C.get x y h = k₁) ∨ C.get x y h = k₁ := fun {x y} h ↦ by
    by_cases hm : s(x, y) ∈
        ({s(A, B), s(A, C'), s(A, D), s(B, C'), s(B, D), s(C', D)} : Set (Sym2 V))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hs | hs | hs | hs | hs | hs
      · exact Or.inl ⟨hs, (get_eq_of_sym2 C h hAB hs).trans cAB⟩
      · exact Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hAC hs).trans cAC⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hs, by rw [get_eq_of_sym2 C h hAD hs]; exact cAD⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hBC hs).trans cBC⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hBD hs).trans cBD⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hs, (get_eq_of_sym2 C h hCD hs).trans cCD⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hout h hm))))))
  rw [isP5TypeD_iff]
  refine ⟨A, B, C', k₁, k₂, k₃, k₄, nodup3_mk hvn1 hvn2 hvn4, hkn, ?_, ?_, fun _ ↦ cBC, ?_, ?_⟩
  · intro x y h; refine ⟨fun hc ↦ ?_, fun hs ↦ (get_eq_of_sym2 C h hAB hs).trans cAB⟩
    rcases hcases h with ⟨s, _⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | e
    · exact s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h; refine ⟨fun hc ↦ ?_, fun hs ↦ (get_eq_of_sym2 C h hAC hs).trans cAC⟩
    rcases hcases h with ⟨_, e⟩ | ⟨s, _⟩ | ⟨_, e | e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | e
    case inr.inl => exact s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h hc
    rcases hcases h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨s, _⟩ | ⟨s, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | e
    case inr.inr.inl =>
      rcases Sym2.eq_iff.mp s with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    case inr.inr.inr.inl => exact Or.inl s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h
    rcases hcases h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | e <;> simp [e]

private lemma mk_typeE_of_k4 {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    {A B C' D : V} (hn : [A, B, C', D].Nodup) {k₁ k₂ k₃ k₄ : K} (hkn : [k₁, k₂, k₃, k₄].Nodup)
    (hout : ∀ {x y : V} (h : x ≠ y),
      s(x, y) ∉ ({s(A, B), s(A, C'), s(A, D), s(B, C'), s(B, D), s(C', D)} : Set (Sym2 V)) →
      C.get x y h = k₁)
    {hAB : A ≠ B} {hAC : A ≠ C'} {hBC : B ≠ C'} {hAD : A ≠ D} {hBD : B ≠ D} {hCD : C' ≠ D}
    (cAB : C.get A B hAB = k₂) (cAC : C.get A C' hAC = k₃) (cBC : C.get B C' hBC = k₄)
    (cAD : C.get A D hAD = k₄) (cBD : C.get B D hBD = k₃)
    (cCD : C.get C' D hCD = k₁ ∨ C.get C' D hCD = k₂) : IsP5TypeE C := by
  have hcases : ∀ {x y : V} (h : x ≠ y),
      (s(x, y) = s(A, B) ∧ C.get x y h = k₂) ∨ (s(x, y) = s(A, C') ∧ C.get x y h = k₃) ∨
      (s(x, y) = s(A, D) ∧ C.get x y h = k₄) ∨ (s(x, y) = s(B, C') ∧ C.get x y h = k₄) ∨
      (s(x, y) = s(B, D) ∧ C.get x y h = k₃) ∨
      (s(x, y) = s(C', D) ∧ (C.get x y h = k₁ ∨ C.get x y h = k₂)) ∨ C.get x y h = k₁ :=
    fun {x y} h ↦ by
      by_cases hm : s(x, y) ∈
          ({s(A, B), s(A, C'), s(A, D), s(B, C'), s(B, D), s(C', D)} : Set (Sym2 V))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with hs | hs | hs | hs | hs | hs
        · exact Or.inl ⟨hs, (get_eq_of_sym2 C h hAB hs).trans cAB⟩
        · exact Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hAC hs).trans cAC⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hAD hs).trans cAD⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, (get_eq_of_sym2 C h hBC hs).trans cBC⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hs, (get_eq_of_sym2 C h hBD hs).trans cBD⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hs, by rw [get_eq_of_sym2 C h hCD hs]; exact cCD⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hout h hm))))))
  rw [isP5TypeE_iff]
  refine ⟨A, B, C', D, k₁, k₂, k₃, k₄, hn, hkn, fun _ ↦ cAB, ?_, ?_, ?_, ?_⟩
  · intro x y h hc
    rcases hcases h with ⟨s, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨s, _⟩ | e
    · exact Or.inl s
    case inr.inr.inr.inr.inr.inl => exact Or.inr s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h
    refine ⟨fun hc ↦ ?_, fun hs ↦ hs.elim
      (fun s ↦ (get_eq_of_sym2 C h hAC s).trans cAC)
      (fun s ↦ (get_eq_of_sym2 C h hBD s).trans cBD)⟩
    rcases hcases h with ⟨_, e⟩ | ⟨s, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨s, _⟩ | ⟨_, e | e⟩ | e
    case inr.inl => exact Or.inl s
    case inr.inr.inr.inr.inl => exact Or.inr s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h
    refine ⟨fun hc ↦ ?_, fun hs ↦ hs.elim
      (fun s ↦ (get_eq_of_sym2 C h hAD s).trans cAD)
      (fun s ↦ (get_eq_of_sym2 C h hBC s).trans cBC)⟩
    rcases hcases h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨s, _⟩ | ⟨s, _⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ | e
    case inr.inr.inl => exact Or.inl s
    case inr.inr.inr.inl => exact Or.inr s
    all_goals (exfalso; rw [hc] at e; rw [e] at hkn; simp at hkn)
  · intro x y h
    rcases hcases h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ | e <;> simp [e]

private lemma lift_typeE {V K : Type*} [Fintype V] (hV : 6 ≤ Fintype.card V)
    {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C)
    (v : V) (hE : IsP5TypeE (delLabeling C v)) : IsP5TypeE C := by
  classical
  let V' : Type _ := ↑({v}ᶜ : Set V)
  have hV' : 5 ≤ Fintype.card V' := by rw [card_compl_singleton]; omega
  rw [isP5TypeE_iff] at hE
  obtain ⟨a, b, c, d, c₁, c₂, c₃, c₄, hvnod, hcnod, h_ab, h_c2, h_c3, h_c4, hall⟩ := hE
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := nodup4_unpk hvnod
  obtain ⟨hc12, hc13, hc14, hc23, hc24, hc34⟩ := nodup4_unpk hcnod
  have h_ac : C.get a.1 c.1 (vne hac) = c₃ := (h_c3 hac).mpr (Or.inl rfl)
  have h_bd : C.get b.1 d.1 (vne hbd) = c₃ := (h_c3 hbd).mpr (Or.inr rfl)
  have h_ad : C.get a.1 d.1 (vne had) = c₄ := (h_c4 had).mpr (Or.inl rfl)
  have h_bc : C.get b.1 c.1 (vne hbc) = c₄ := (h_c4 hbc).mpr (Or.inr rfl)
  have h_ab' : C.get a.1 b.1 (vne hab) = c₂ := h_ab hab
  have h_edge_sub : ∀ {p q : V'} (hpq : p ≠ q),
      C.get p.1 q.1 (vne hpq) = c₁ ∨
      (C.get p.1 q.1 (vne hpq) = c₂ ∧ (s(p, q) = s(a, b) ∨ s(p, q) = s(c, d))) ∨
      (C.get p.1 q.1 (vne hpq) = c₃ ∧ (s(p, q) = s(a, c) ∨ s(p, q) = s(b, d))) ∨
      (C.get p.1 q.1 (vne hpq) = c₄ ∧ (s(p, q) = s(a, d) ∨ s(p, q) = s(b, c))) :=
    fun {p q} hpq ↦ by
      have hm := hall hpq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2, h_c2 hpq h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3, (h_c3 hpq).mp h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h4, (h_c4 hpq).mp h4⟩))
  have h_out : ∀ {y w : V'}, y ≠ a → y ≠ b → y ≠ c → y ≠ d → ∀ (hyw : y ≠ w),
      C.get y.1 w.1 (vne hyw) = c₁ := fun hya hyb hyc hyd hyw ↦ by
    rcases h_edge_sub hyw with h1 | ⟨_, hs | hs⟩ | ⟨_, hs | hs⟩ | ⟨_, hs | hs⟩
    · exact h1
    all_goals (exfalso; rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto)
  obtain ⟨x, hxa, hxb, hxc, hxd⟩ := exists_not_mem_four hV' a b c d
  have three1 : ∀ {t : K},
      (t = c₂ ∨ t = c₃ ∨ t = c₁) → (t = c₂ ∨ t = c₄ ∨ t = c₁) → (t = c₃ ∨ t = c₄ ∨ t = c₁) →
      t = c₁ := mem_three_inter hc23 hc24 hc12.symm hc34 hc13.symm hc14.symm
  have hvy_out : ∀ {y : V'}, y ≠ a → y ≠ b → y ≠ c → y ≠ d → C.get v y.1 (v_ne_del y) = c₁ :=
    fun {y} hya hyb hyc hyd ↦ three1
      (by rcases p5_v_mem hno hya hyb hyd hab had hbd hc12 hc13 hc23
            (h_out hya hyb hyc hyd hya) h_ab' h_bd with h | h | h <;> simp [h])
      (by rcases p5_v_mem hno hya hyb hyc hab hac hbc hc12 hc14 hc24
            (h_out hya hyb hyc hyd hya) h_ab' h_bc with h | h | h <;> simp [h])
      (by rcases p5_v_mem hno hya hyd hyb had hab hbd.symm hc14 hc13 hc34.symm
            (h_out hya hyb hyc hyd hya) h_ad ((topGet_symm C _).trans h_bd) with h | h | h <;>
          simp [h])
  have force_u : ∀ {u₁ u₂ u₃ : V'} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
      (h1x : u₁ ≠ x) (h2x : u₂ ≠ x) (h3x : u₃ ≠ x) {p₁ p₂ : K}, p₁ ≠ p₂ → p₁ ≠ c₁ → p₂ ≠ c₁ →
      C.get u₁.1 u₂.1 (vne h12) = p₁ → C.get u₂.1 u₃.1 (vne h23) = p₂ →
      C.get v u₁.1 (v_ne_del u₁) = p₁ ∨ C.get v u₁.1 (v_ne_del u₁) = p₂ ∨
        C.get v u₁.1 (v_ne_del u₁) = c₁ :=
    fun {u₁ u₂ u₃} h12 h13 h23 h1x h2x h3x {p₁ p₂} hp12 hp11 hp21 c12 c23 ↦
      p5_v_mem hno h12 h13 h1x h23 h2x h3x hp12 hp11 hp21 c12 c23
        ((topGet_symm C _).trans (h_out hxa hxb hxc hxd h3x.symm))
  have hva : C.get v a.1 (v_ne_del a) = c₁ := three1
    (force_u hab had hbd hxa.symm hxb.symm hxd.symm hc23 hc12.symm hc13.symm h_ab' h_bd)
    (force_u hab hac hbc hxa.symm hxb.symm hxc.symm hc24 hc12.symm hc14.symm h_ab' h_bc)
    (force_u hac hab hbc.symm hxa.symm hxc.symm hxb.symm hc34 hc13.symm hc14.symm h_ac
      ((topGet_symm C _).trans h_bc))
  have hvb : C.get v b.1 (v_ne_del b) = c₁ := three1
    (force_u hab.symm hbc hac hxb.symm hxa.symm hxc.symm hc23 hc12.symm hc13.symm
      ((topGet_symm C _).trans h_ab') h_ac)
    (force_u hab.symm hbd had hxb.symm hxa.symm hxd.symm hc24 hc12.symm hc14.symm
      ((topGet_symm C _).trans h_ab') h_ad)
    (force_u hbd hab.symm had.symm hxb.symm hxd.symm hxa.symm hc34 hc13.symm hc14.symm h_bd
      ((topGet_symm C _).trans h_ad))
  have hvc : C.get v c.1 (v_ne_del c) = c₁ := three1
    (by rcases force_u hac.symm hbc.symm hab hxc.symm hxa.symm hxb.symm hc23.symm hc13.symm
          hc12.symm ((topGet_symm C _).trans h_ac) h_ab' with h | h | h <;> simp [h])
    (by rcases force_u hbc.symm hac.symm hab.symm hxc.symm hxb.symm hxa.symm hc24.symm hc14.symm
          hc12.symm ((topGet_symm C _).trans h_bc) ((topGet_symm C _).trans h_ab') with
          h | h | h <;> simp [h])
    (force_u hac.symm hcd had hxc.symm hxa.symm hxd.symm hc34 hc13.symm hc14.symm
      ((topGet_symm C _).trans h_ac) h_ad)
  have hvd : C.get v d.1 (v_ne_del d) = c₁ := three1
    (by rcases force_u hbd.symm had.symm hab.symm hxd.symm hxb.symm hxa.symm hc23.symm hc13.symm
          hc12.symm ((topGet_symm C _).trans h_bd) ((topGet_symm C _).trans h_ab') with
          h | h | h <;> simp [h])
    (by rcases force_u had.symm hbd.symm hab hxd.symm hxa.symm hxb.symm hc24.symm hc14.symm
          hc12.symm ((topGet_symm C _).trans h_ad) h_ab' with h | h | h <;> simp [h])
    (force_u hbd.symm hcd.symm hbc hxd.symm hxb.symm hxc.symm hc34 hc13.symm hc14.symm
      ((topGet_symm C _).trans h_bd) h_bc)
  have hv_all : ∀ y : V', C.get v y.1 (v_ne_del y) = c₁ := fun y ↦ by
    by_cases hya : y = a; · exact hya ▸ hva
    by_cases hyb : y = b; · exact hyb ▸ hvb
    by_cases hyc : y = c; · exact hyc ▸ hvc
    by_cases hyd : y = d; · exact hyd ▸ hvd
    exact hvy_out hya hyb hyc hyd
  have hout_E : ∀ {p q : V} (hpq : p ≠ q),
      s(p, q) ∉ ({s(a.1, b.1), s(a.1, c.1), s(a.1, d.1),
        s(b.1, c.1), s(b.1, d.1), s(c.1, d.1)} : Set (Sym2 V)) → C.get p q hpq = c₁ :=
    fun {p q} hpq hm ↦ by
      by_cases hpv : p = v
      · subst hpv; exact hv_all ⟨q, hpq.symm⟩
      · by_cases hqv : q = v
        · subst hqv; exact (topGet_symm C hpq).trans (hv_all ⟨p, hpq⟩)
        · let p' : V' := ⟨p, hpv⟩; let q' : V' := ⟨q, hqv⟩
          have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
          have hpq_eq : s(p, q) = s(p'.1, q'.1) := rfl
          rcases h_edge_sub hpq' with h1 | ⟨_, hs | hs⟩ | ⟨_, hs | hs⟩ | ⟨_, hs | hs⟩
          · exact h1
          all_goals (exfalso; apply hm; rw [hpq_eq, sym2_val_eq hs]; simp)
  have h_cd_c12 : C.get c.1 d.1 (vne hcd) = c₁ ∨ C.get c.1 d.1 (vne hcd) = c₂ := by
    rcases h_edge_sub hcd with h1 | ⟨h2, _⟩ | ⟨_, hs | hs⟩ | ⟨_, hs | hs⟩
    · exact Or.inl h1
    · exact Or.inr h2
    all_goals (exfalso; rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto)
  exact mk_typeE_of_k4 (nodup4_mk (vne hab) (vne hac) (vne had) (vne hbc) (vne hbd) (vne hcd))
    hcnod hout_E h_ab' h_ac h_bc h_ad h_bd h_cd_c12

private lemma lift_typeD {V K : Type*} [Fintype V] (hV : 6 ≤ Fintype.card V)
    {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C)
    (v : V) (hD : IsP5TypeD (delLabeling C v)) : IsP5TypeD C ∨ IsP5TypeE C := by
  classical
  let V' : Type _ := ↑({v}ᶜ : Set V)
  have hV' : 5 ≤ Fintype.card V' := by rw [card_compl_singleton]; omega
  rw [isP5TypeD_iff] at hD
  obtain ⟨a, b, c, c₁, c₂, c₃, c₄, hvnod, hcnod, h_c2, h_c3, h_bc, h_c4, hall⟩ := hD
  obtain ⟨hab, hac, hbc⟩ := nodup3_unpk hvnod
  obtain ⟨hc12, hc13, hc14, hc23, hc24, hc34⟩ := nodup4_unpk hcnod
  have h_ab' : C.get a.1 b.1 (vne hab) = c₂ := (h_c2 hab).mpr rfl
  have h_ac' : C.get a.1 c.1 (vne hac) = c₃ := (h_c3 hac).mpr rfl
  have h_bc' : C.get b.1 c.1 (vne hbc) = c₄ := h_bc hbc
  have h_out_bc : ∀ {z : V'} (hzb : z ≠ b) (hzc : z ≠ c), z ≠ a →
      C.get z.1 b.1 (vne hzb) = c₁ ∧ C.get z.1 c.1 (vne hzc) = c₁ := fun {z} hzb hzc hza ↦ by
    have get1 : ∀ {w : V'}, w ≠ a → ∀ (hzw : z ≠ w), s(z, w) ≠ s(a, b) →
        s(z, w) ≠ s(a, c) → s(z, w) ≠ s(b, c) → C.get z.1 w.1 (vne hzw) = c₁ :=
      fun {w} hw hzw hs1 hs2 hs3 ↦ by
        have hm := hall hzw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact h1
        · exact absurd ((h_c2 hzw).mp h2) hs1
        · exact absurd ((h_c3 hzw).mp h3) hs2
        · exfalso; rcases h_c4 hzw h4 with hs | rfl | rfl <;> tauto
    refine ⟨get1 hab.symm hzb ?_ ?_ ?_, get1 hac.symm hzc ?_ ?_ ?_⟩ <;>
      intro hs <;> rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  have hvz : ∀ {z : V'}, z ≠ a → z ≠ b → z ≠ c → C.get v z.1 (v_ne_del z) = c₁ :=
    fun {z} hza hzb hzc ↦ by
      obtain ⟨hzb_c1, hzc_c1⟩ := h_out_bc hzb hzc hza
      exact mem_three_inter hc23 hc24 hc12.symm hc34 hc13.symm hc14.symm
        (by rcases p5_v_mem hno hzb hza hzc hab.symm hbc hac hc12 hc13 hc23
              hzb_c1 ((topGet_symm C _).trans h_ab') h_ac' with h | h | h <;> simp [h])
        (by rcases p5_v_mem hno hzc hzb hza hbc.symm hac.symm hab.symm hc14 hc12 hc24.symm
              hzc_c1 ((topGet_symm C _).trans h_bc') ((topGet_symm C _).trans h_ab') with
              h | h | h <;> simp [h])
        (by rcases p5_v_mem hno hzb hzc hza hbc hab.symm hac.symm hc14 hc13 hc34.symm
              hzb_c1 h_bc' ((topGet_symm C _).trans h_ac') with h | h | h <;> simp [h])
  have hdiff2 := two_le_card_sdiff_three hV' a b c
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hdiff2)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hx
  rcases hx with ⟨hxa', hxb', hxc'⟩
  obtain ⟨hxb_c1, hxc_c1⟩ := h_out_bc hxb' hxc' hxa'
  have hvx_c1 : C.get v x.1 (v_ne_del x) = c₁ := hvz hxa' hxb' hxc'
  have hcx_c1 : C.get c.1 x.1 (vne (Ne.symm hxc')) = c₁ := (topGet_symm C _).trans hxc_c1
  have hbx_c1 : C.get b.1 x.1 (vne (Ne.symm hxb')) = c₁ := (topGet_symm C _).trans hxb_c1
  have hva : C.get v a.1 (v_ne_del a) = c₁ ∨ C.get v a.1 (v_ne_del a) = c₄ :=
    mem_two_inter hc23 hc24 hc34
      (by rcases p5_v_mem hno hab hac (Ne.symm hxa') hbc (Ne.symm hxb') (Ne.symm hxc') hc24
            hc12.symm hc14.symm h_ab' h_bc' hcx_c1 with h | h | h <;> simp [h])
      (by rcases p5_v_mem hno hac hab (Ne.symm hxa') hbc.symm (Ne.symm hxc') (Ne.symm hxb') hc34
            hc13.symm hc14.symm h_ac' ((topGet_symm C _).trans h_bc') hbx_c1 with h | h | h <;>
          simp [h])
  have hvb : C.get v b.1 (v_ne_del b) = c₁ ∨ C.get v b.1 (v_ne_del b) = c₃ :=
    mem_two_inter hc24 hc23 hc34.symm
      (by rcases p5_v_mem hno hab.symm hbc (Ne.symm hxb') hac (Ne.symm hxa') (Ne.symm hxc') hc23
            hc12.symm hc13.symm ((topGet_symm C _).trans h_ab') h_ac' hcx_c1 with h | h | h <;>
          simp [h])
      (by rcases p5_del_v_mem hno hxb' hxc' hxa' hbc hab.symm hac.symm hc14 hc13 hc34.symm
            hvx_c1 h_bc' ((topGet_symm C _).trans h_ac') with h | h | h <;> simp [h])
  have hvc : C.get v c.1 (v_ne_del c) = c₁ ∨ C.get v c.1 (v_ne_del c) = c₂ :=
    mem_two_inter hc34 hc23.symm hc24.symm
      (by rcases p5_v_mem hno hac.symm hbc.symm (Ne.symm hxc') hab (Ne.symm hxa') (Ne.symm hxb')
            hc23.symm hc13.symm hc12.symm ((topGet_symm C _).trans h_ac') h_ab' hbx_c1 with
            h | h | h <;> simp [h])
      (by rcases p5_del_v_mem hno hxc' hxb' hxa' hbc.symm hac.symm hab.symm hc14 hc12
            hc24.symm hvx_c1 ((topGet_symm C _).trans h_bc') ((topGet_symm C _).trans h_ab') with
            h | h | h <;> simp [h])
  by_cases hbc_both : C.get v b.1 (v_ne_del b) = c₁ ∧ C.get v c.1 (v_ne_del c) = c₁
  · left
    have hv_mem : ∀ {q : V'}, C.get v q.1 (v_ne_del q) = c₁ ∨
        (q = a ∧ C.get v q.1 (v_ne_del q) = c₄) := fun {q} ↦ by
      by_cases hqa : q = a
      · subst hqa; exact hva.elim Or.inl fun h ↦ Or.inr ⟨rfl, h⟩
      · by_cases hqb : q = b; · exact Or.inl (hqb ▸ hbc_both.1)
        by_cases hqc : q = c; · exact Or.inl (hqc ▸ hbc_both.2)
        exact Or.inl (hvz hqa hqb hqc)
    have hnot_v : ∀ {k : K}, k ≠ c₁ → k ≠ c₄ → ∀ {p q : V} (hpq : p ≠ q),
        (p = v ∨ q = v) → C.get p q hpq ≠ k := fun {k} hk1 hk4 {p q} hpq hpqv hc ↦ by
      rcases hpqv with rfl | rfl
      · rcases hv_mem (q := ⟨q, hpq.symm⟩) with h1 | ⟨_, h4⟩ <;>
          [exact hk1 (hc.symm.trans h1); exact hk4 (hc.symm.trans h4)]
      · have hc' := (topGet_symm C hpq).symm.trans hc
        rcases hv_mem (q := ⟨p, hpq⟩) with h1 | ⟨_, h4⟩ <;>
          [exact hk1 (hc'.symm.trans h1); exact hk4 (hc'.symm.trans h4)]
    rw [isP5TypeD_iff]
    refine ⟨a.1, b.1, c.1, c₁, c₂, c₃, c₄,
      nodup3_mk (vne hab) (vne hac) (vne hbc), hcnod, ?_, ?_, fun _ ↦ h_bc', ?_, ?_⟩
    · intro p q hpq; refine ⟨fun hc ↦ ?_, fun hs ↦ (get_eq_of_sym2 C hpq _ hs).trans h_ab'⟩
      by_cases hpqv : p = v ∨ q = v
      · exact absurd hc (hnot_v hc12.symm hc24 hpq hpqv)
      · rw [not_or] at hpqv
        exact sym2_val_eq ((@h_c2 ⟨p, hpqv.1⟩ ⟨q, hpqv.2⟩
          (fun h ↦ hpq (congrArg Subtype.val h))).mp hc)
    · intro p q hpq; refine ⟨fun hc ↦ ?_, fun hs ↦ (get_eq_of_sym2 C hpq _ hs).trans h_ac'⟩
      by_cases hpqv : p = v ∨ q = v
      · exact absurd hc (hnot_v hc13.symm hc34 hpq hpqv)
      · rw [not_or] at hpqv
        exact sym2_val_eq ((@h_c3 ⟨p, hpqv.1⟩ ⟨q, hpqv.2⟩
          (fun h ↦ hpq (congrArg Subtype.val h))).mp hc)
    · intro p q hpq hc
      by_cases hpv : p = v
      · subst hpv; rcases hv_mem (q := ⟨q, hpq.symm⟩) with h1 | ⟨rfl, _⟩
        · exact absurd (h1.symm.trans hc) hc14
        · exact Or.inr (Or.inr rfl)
      · by_cases hqv : q = v
        · subst hqv; have hc' := (topGet_symm C hpq).symm.trans hc
          rcases hv_mem (q := ⟨p, hpq⟩) with h1 | ⟨rfl, _⟩
          · exact absurd (h1.symm.trans hc') hc14
          · exact Or.inr (Or.inl rfl)
        · rcases @h_c4 ⟨p, hpv⟩ ⟨q, hqv⟩ (fun h ↦ hpq (congrArg Subtype.val h)) hc with
            hs | rfl | rfl
          · exact Or.inl (sym2_val_eq hs)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    · intro p q hpq
      by_cases hpv : p = v
      · subst hpv; rcases hv_mem (q := ⟨q, hpq.symm⟩) with h1 | ⟨_, h4⟩ <;> [simp [h1]; simp [h4]]
      · by_cases hqv : q = v
        · subst hqv; rw [topGet_symm C hpq]
          rcases hv_mem (q := ⟨p, hpq⟩) with h1 | ⟨_, h4⟩ <;> [simp [h1]; simp [h4]]
        · exact @hall ⟨p, hpv⟩ ⟨q, hqv⟩ (fun h ↦ hpq (congrArg Subtype.val h))
  · have hflip : C.get v b.1 (v_ne_del b) = c₃ ∨ C.get v c.1 (v_ne_del c) = c₂ := by tauto
    have hza_c1 : ∀ {z : V'} (hza : z ≠ a), z ≠ b → z ≠ c → C.get z.1 a.1 (vne hza) = c₁ :=
      fun {z} hza hzb hzc ↦ by
        have hdiff_er : ((Finset.univ \ ({a, b, c} : Finset V')).erase z).Nonempty := by
          refine Finset.card_pos.mp ?_
          have hmem : z ∈ Finset.univ \ ({a, b, c} : Finset V') := by simp [hza, hzb, hzc]
          rw [Finset.card_erase_of_mem hmem]; omega
        obtain ⟨w, hw⟩ := hdiff_er; rw [Finset.mem_erase, Finset.mem_sdiff] at hw
        have hwz : w ≠ z := hw.1
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hw
        rcases hw.2 with ⟨hwa, hwb, hwc⟩
        have hvw_c1 : C.get v w.1 (v_ne_del w) = c₁ := hvz hwa hwb hwc
        have hza_ne2 : C.get z.1 a.1 (vne hza) ≠ c₂ := fun h ↦ by
          rcases Sym2.eq_iff.mp ((h_c2 hza).mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        have hza_ne3 : C.get z.1 a.1 (vne hza) ≠ c₃ := fun h ↦ by
          rcases Sym2.eq_iff.mp ((h_c3 hza).mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        rcases hflip with hvb3 | hvc2
        · have p := p5_edge0_mem hno (nodup5_mk (vne hza) (vne hzb) (del_ne_v z) (vne hwz.symm)
              (vne hab) (del_ne_v a) (vne (Ne.symm hwa)) (del_ne_v b) (vne (Ne.symm hwb))
              (v_ne_del w)) (h01 := vne hza) (h12 := vne hab) (h23 := del_ne_v b)
            (h34 := v_ne_del w) hc23 hc12.symm hc13.symm h_ab' ((topGet_symm C _).trans hvb3) hvw_c1
          rcases p with h | h | h
          · exact absurd h hza_ne2
          · exact absurd h hza_ne3
          · exact h
        · have p := p5_edge0_mem hno (nodup5_mk (vne hza) (vne hzc) (del_ne_v z) (vne hwz.symm)
              (vne hac) (del_ne_v a) (vne (Ne.symm hwa)) (del_ne_v c) (vne (Ne.symm hwc))
              (v_ne_del w)) (h01 := vne hza) (h12 := vne hac) (h23 := del_ne_v c)
            (h34 := v_ne_del w) hc23.symm hc13.symm hc12.symm h_ac' ((topGet_symm C _).trans hvc2)
            hvw_c1
          rcases p with h | h | h
          · exact absurd h hza_ne3
          · exact absurd h hza_ne2
          · exact h
    have hout_D : ∀ {p q : V} (hpq : p ≠ q),
        ¬ (p ∈ ({a.1, b.1, c.1, v} : Finset V) ∧ q ∈ ({a.1, b.1, c.1, v} : Finset V)) →
        C.get p q hpq = c₁ := fun {p q} hpq hnout ↦ by
      have hm : ∀ {r : V'}, r = a ∨ r = b ∨ r = c → r.1 ∈ ({a.1, b.1, c.1, v} : Finset V) :=
        fun hr ↦ by rcases hr with rfl | rfl | rfl <;> simp
      by_cases hpv : p = v
      · subst hpv; exact hvz (z := ⟨q, hpq.symm⟩) (fun h ↦ hnout ⟨by simp, hm (Or.inl h)⟩)
          (fun h ↦ hnout ⟨by simp, hm (Or.inr (Or.inl h))⟩)
          (fun h ↦ hnout ⟨by simp, hm (Or.inr (Or.inr h))⟩)
      · by_cases hqv : q = v
        · subst hqv; exact (topGet_symm C hpq).trans (hvz (z := ⟨p, hpq⟩)
            (fun h ↦ hnout ⟨hm (Or.inl h), by simp⟩)
            (fun h ↦ hnout ⟨hm (Or.inr (Or.inl h)), by simp⟩)
            (fun h ↦ hnout ⟨hm (Or.inr (Or.inr h)), by simp⟩))
        · let p' : V' := ⟨p, hpv⟩; let q' : V' := ⟨q, hqv⟩
          have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
          have hm' := hall hpq'; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
          have hp_in : ∀ {r : V'}, p' = r → r = a ∨ r = b ∨ r = c →
              p ∈ ({a.1, b.1, c.1, v} : Finset V) := by
            intro r e hr; rw [show p = p'.1 from rfl, e]; exact hm hr
          have hq_in : ∀ {r : V'}, q' = r → r = a ∨ r = b ∨ r = c →
              q ∈ ({a.1, b.1, c.1, v} : Finset V) := by
            intro r e hr; rw [show q = q'.1 from rfl, e]; exact hm hr
          rcases hm' with h1 | h2 | h3 | h4
          · exact h1
          · exfalso; rcases Sym2.eq_iff.mp ((h_c2 hpq').mp h2) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact hnout ⟨hp_in h1 (Or.inl rfl), hq_in h2' (Or.inr (Or.inl rfl))⟩
            · exact hnout ⟨hp_in h1 (Or.inr (Or.inl rfl)), hq_in h2' (Or.inl rfl)⟩
          · exfalso; rcases Sym2.eq_iff.mp ((h_c3 hpq').mp h3) with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact hnout ⟨hp_in h1 (Or.inl rfl), hq_in h2' (Or.inr (Or.inr rfl))⟩
            · exact hnout ⟨hp_in h1 (Or.inr (Or.inr rfl)), hq_in h2' (Or.inl rfl)⟩
          · exfalso; rcases h_c4 hpq' h4 with hs | hpa | hqa
            · rcases Sym2.eq_iff.mp hs with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · exact hnout ⟨hp_in h1 (Or.inr (Or.inl rfl)), hq_in h2' (Or.inr (Or.inr rfl))⟩
              · exact hnout ⟨hp_in h1 (Or.inr (Or.inr rfl)), hq_in h2' (Or.inr (Or.inl rfl))⟩
            · have hpqa : a ≠ q' := fun h ↦ hpq' (hpa.trans h)
              have h4C : C.get a.1 q'.1 (vne hpqa) = c₄ :=
                (get_eq_of_sym2 C (vne hpqa) (vne hpq')
                  (congrArg (fun x : V' ↦ s(x.1, q'.1)) hpa.symm)).trans h4
              by_cases hqb : q' = b
              · subst hqb; exact hc24 (h_ab'.symm.trans h4C)
              · by_cases hqc : q' = c
                · subst hqc; exact hc34 (h_ac'.symm.trans h4C)
                · have hq1 : C.get q'.1 a.1 (vne hpqa.symm) = c₁ := hza_c1 hpqa.symm hqb hqc
                  exact hc14 (hq1.symm.trans ((topGet_symm C (vne hpqa.symm)).trans h4C))
            · have hqpa : p' ≠ a := fun h ↦ hpq' (h.trans hqa.symm)
              have h4C : C.get p'.1 a.1 (vne hqpa) = c₄ :=
                (get_eq_of_sym2 C (vne hqpa) (vne hpq')
                  (congrArg (fun y : V' ↦ s(p'.1, y.1)) hqa.symm)).trans h4
              by_cases hpb : p' = b
              · subst hpb
                exact hc24 (h_ab'.symm.trans ((topGet_symm C (vne hqpa)).symm.trans h4C))
              · by_cases hpc : p' = c
                · subst hpc
                  exact hc34 (h_ac'.symm.trans ((topGet_symm C (vne hqpa)).symm.trans h4C))
                · have hp1 : C.get p'.1 a.1 (vne hqpa) = c₁ := hza_c1 hqpa hpb hpc
                  exact hc14 (hp1.symm.trans h4C)
    have hout_perm : ∀ {A B C' D : V},
        a.1 ∈ ({A, B, C', D} : Finset V) → b.1 ∈ ({A, B, C', D} : Finset V) →
        c.1 ∈ ({A, B, C', D} : Finset V) → v ∈ ({A, B, C', D} : Finset V) →
        ∀ {p q : V} (hpq : p ≠ q),
        s(p, q) ∉ ({s(A, B), s(A, C'), s(A, D), s(B, C'), s(B, D), s(C', D)} : Set (Sym2 V)) →
        C.get p q hpq = c₁ := fun {A B C' D} ha' hb' hc' hv' _ _ hpq hm ↦
      hout_D hpq fun ⟨hp, hq⟩ ↦ hm (by
        have hsub : ∀ z ∈ ({a.1, b.1, c.1, v} : Finset V), z ∈ ({A, B, C', D} : Finset V) :=
          fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hp' := hsub _ hp; have hq' := hsub _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
        rcases hp' with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hpq | simp [Sym2.eq_swap])
    rcases hvb with hvb1 | hvb3
    · have hvc2 : C.get v c.1 (v_ne_del c) = c₂ := hvc.resolve_left fun h ↦ hbc_both ⟨hvb1, h⟩
      rcases hva with hva1 | hva4
      · left; exact mk_typeD_of_k4
          (nodup4_mk (vne hbc.symm) (vne hac.symm) (del_ne_v c) (vne hab.symm) (del_ne_v b)
            (del_ne_v a)) (nodup4_mk hc14 hc13 hc12 hc34.symm hc24.symm hc23.symm)
          (hout_perm (by simp) (by simp) (by simp) (by simp))
          ((topGet_symm C (vne hbc.symm)).trans h_bc')
          ((topGet_symm C (vne hac.symm)).trans h_ac')
          ((topGet_symm C (vne hab.symm)).trans h_ab')
          (Or.inr ((topGet_symm C (del_ne_v c)).trans hvc2))
          ((topGet_symm C (del_ne_v b)).trans hvb1)
          ((topGet_symm C (del_ne_v a)).trans hva1)
      · right; exact mk_typeE_of_k4
          (nodup4_mk (vne hac) (vne hab) (del_ne_v a) (vne hbc.symm) (del_ne_v c) (del_ne_v b))
          (nodup4_mk hc13 hc12 hc14 hc23.symm hc34 hc24)
          (hout_perm (by simp) (by simp) (by simp) (by simp))
          h_ac' h_ab' ((topGet_symm C (vne hbc.symm)).trans h_bc')
          ((topGet_symm C (del_ne_v a)).trans hva4)
          ((topGet_symm C (del_ne_v c)).trans hvc2)
          (Or.inl ((topGet_symm C (del_ne_v b)).trans hvb1))
    · rcases hva with hva1 | hva4
      · rcases hvc with hvc1 | hvc2
        · left; exact mk_typeD_of_k4
            (nodup4_mk (vne hab.symm) (vne hbc) (del_ne_v b) (vne hac) (del_ne_v a) (del_ne_v c))
            (nodup4_mk hc12 hc14 hc13 hc24 hc23 hc34.symm)
            (hout_perm (by simp) (by simp) (by simp) (by simp))
            ((topGet_symm C (vne hab.symm)).trans h_ab') h_bc' h_ac'
            (Or.inr ((topGet_symm C (del_ne_v b)).trans hvb3))
            ((topGet_symm C (del_ne_v a)).trans hva1)
            ((topGet_symm C (del_ne_v c)).trans hvc1)
        · right; exact mk_typeE_of_k4
            (nodup4_mk (vne hbc) (del_ne_v b) (vne hab.symm) (del_ne_v c) (vne hac.symm)
              (v_ne_del a)) (nodup4_mk hc14 hc13 hc12 hc34.symm hc24.symm hc23.symm)
            (hout_perm (by simp) (by simp) (by simp) (by simp))
            h_bc' ((topGet_symm C (del_ne_v b)).trans hvb3)
            ((topGet_symm C (del_ne_v c)).trans hvc2)
            ((topGet_symm C (vne hab.symm)).trans h_ab')
            ((topGet_symm C (vne hac.symm)).trans h_ac') (Or.inl hva1)
      · right; exact mk_typeE_of_k4
          (nodup4_mk (vne hab) (vne hac) (del_ne_v a) (vne hbc) (del_ne_v b) (del_ne_v c))
          hcnod (hout_perm (by simp) (by simp) (by simp) (by simp))
          h_ab' h_ac' h_bc' ((topGet_symm C (del_ne_v a)).trans hva4)
          ((topGet_symm C (del_ne_v b)).trans hvb3)
          (hvc.imp (fun h ↦ (topGet_symm C (del_ne_v c)).trans h)
            (fun h ↦ (topGet_symm C (del_ne_v c)).trans h))

private lemma lift_nearlyMono {V K : Type*} [Fintype V] (hV : 6 ≤ Fintype.card V)
    {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C)
    (v : V) (h4' : 4 ≤ (Set.range (delLabeling C v)).ncard)
    (hnm : IsNearlyMonochromatic (delLabeling C v)) : IsNearlyMonochromatic C := by
  classical
  let V' : Type _ := ↑({v}ᶜ : Set V)
  have hV' : 5 ≤ Fintype.card V' := by rw [card_compl_singleton]; omega
  let C' := delLabeling C v
  rw [isNearlyMonochromatic_iff] at hnm ⊢
  obtain ⟨a, c₁, hc₁⟩ := hnm
  have hRfin : (Set.range C').Finite := Set.finite_range C'
  let Cols : Finset K := hRfin.toFinset.erase c₁
  have hCols_card : 3 ≤ Cols.card := by
    have h1 := Finset.pred_card_le_card_erase (s := hRfin.toFinset) (a := c₁)
    rw [← Set.ncard_eq_toFinset_card _ hRfin] at h1
    change 4 ≤ (Set.range C').ncard at h4'; dsimp only [Cols]; omega
  have hex_inc : ∀ c ∈ Cols, ∃ (w : V') (hwa : w ≠ a),
      C.get a.1 w.1 (vne hwa.symm) = c := fun c hc ↦ by
    rw [Finset.mem_erase] at hc
    obtain ⟨⟨e, he⟩, hce⟩ := hRfin.mem_toFinset.mp hc.2
    induction e using Sym2.inductionOn with | hf x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he; change C'.get x y he = c at hce
    by_cases hxa : x = a
    · subst hxa; exact ⟨y, he.symm, hce⟩
    · by_cases hya : y = a
      · subst hya; exact ⟨x, he, (topGet_symm C _).trans hce⟩
      · exact absurd ((hc₁ he hxa hya).symm.trans hce) hc.1.symm
  have hv_all : ∀ (y : V'), y ≠ a → C.get v y.1 (v_ne_del y) = c₁ := fun y hya ↦ by
    by_contra hcstar
    have hcstar' : C.get v y.1 (v_ne_del y) ≠ c₁ := hcstar
    set cstar := C.get v y.1 (v_ne_del y); set c₂ := C.get a.1 y.1 (vne hya.symm)
    by_cases hc2_out : c₂ ≠ c₁ ∧ c₂ ≠ cstar
    · have hne : (Cols \ {c₂, cstar}).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      obtain ⟨c₃, hc3⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc3
      obtain ⟨hc3C, hc32, hc3s⟩ := hc3
      have hc31 : c₃ ≠ c₁ := (Finset.mem_erase.mp hc3C).1
      obtain ⟨w, hwa, haw⟩ := hex_inc c₃ hc3C
      have hwy : w ≠ y := fun h ↦ hc32 (by subst h; exact haw.symm)
      obtain ⟨x, hxa, hxy, hxw, _⟩ := exists_not_mem_four hV' a y w w
      have hwx : C.get w.1 x.1 (vne hxw.symm) = c₁ := hc₁ hxw.symm hwa hxa
      refine p5_no_rainbow hno (nodup5_mk (v_ne_del _) (v_ne_del _) (v_ne_del _) (v_ne_del _)
          (vne hya) (vne hwy.symm) (vne hxy.symm) (vne hwa.symm) (vne hxa.symm) (vne hxw.symm))
        (h01 := v_ne_del y) (h12 := vne hya) (h23 := vne hwa.symm) (h34 := vne hxw.symm) ?_
      rw [topGet_symm C (vne hya), haw, hwx]
      exact nodup4_mk hc2_out.2.symm (Ne.symm hc3s) hcstar' (Ne.symm hc32) hc2_out.1 hc31
    · have h2 : 2 ≤ (Cols.erase cstar).card := by
        have := Finset.pred_card_le_card_erase (s := Cols) (a := cstar); omega
      obtain ⟨c₃, hc3, c₄, hc4, hc34⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2)
      rw [Finset.mem_erase] at hc3 hc4
      have hc31 : c₃ ≠ c₁ := (Finset.mem_erase.mp hc3.2).1
      have hc41 : c₄ ≠ c₁ := (Finset.mem_erase.mp hc4.2).1
      have hc2_in : c₂ = c₁ ∨ c₂ = cstar := by tauto
      obtain ⟨p, hpa, hap⟩ := hex_inc c₃ hc3.2; obtain ⟨q, hqa, haq⟩ := hex_inc c₄ hc4.2
      have hpq : p ≠ q := fun h ↦ hc34 (by subst h; exact hap.symm.trans haq)
      have hpy : p ≠ y := fun h ↦ hc2_in.elim
        (fun h21 ↦ hc31 (hap.symm.trans (by subst h; exact h21)))
        (fun h2s ↦ hc3.1 (hap.symm.trans (by subst h; exact h2s)))
      have hqy : q ≠ y := fun h ↦ hc2_in.elim
        (fun h21 ↦ hc41 (haq.symm.trans (by subst h; exact h21)))
        (fun h2s ↦ hc4.1 (haq.symm.trans (by subst h; exact h2s)))
      have hyp : C.get y.1 p.1 (vne hpy.symm) = c₁ := hc₁ hpy.symm hya hpa
      refine p5_no_rainbow hno (nodup5_mk (v_ne_del _) (v_ne_del _) (v_ne_del _) (v_ne_del _)
          (vne hpy.symm) (vne hya) (vne hqy.symm) (vne hpa) (vne hpq) (vne hqa.symm))
        (h01 := v_ne_del y) (h12 := vne hpy.symm) (h23 := vne hpa) (h34 := vne hqa.symm) ?_
      change [cstar, C.get y.1 p.1 (vne hpy.symm), C.get p.1 a.1 (vne hpa),
        C.get a.1 q.1 (vne hqa.symm)].Nodup
      rw [hyp, topGet_symm C (vne hpa), hap, haq]
      exact nodup4_mk hcstar' hc3.1.symm hc4.1.symm hc31.symm hc41.symm hc34
  refine ⟨a.1, c₁, fun {x y} h hxa hya ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv; exact hv_all ⟨y, h.symm⟩ (fun e ↦ hya (congrArg Subtype.val e))
  · by_cases hyv : y = v
    · subst hyv
      exact (topGet_symm C h).trans (hv_all ⟨x, h⟩ (fun e ↦ hxa (congrArg Subtype.val e)))
    · exact @hc₁ ⟨x, hxv⟩ ⟨y, hyv⟩ (fun e ↦ h (congrArg Subtype.val e))
        (fun e ↦ hxa (congrArg Subtype.val e)) (fun e ↦ hya (congrArg Subtype.val e))

private lemma lift_dominant {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) (v : V)
    (h4' : 4 ≤ (Set.range (delLabeling C v)).ncard) (d : K)
    (hd : d ∈ Set.range (delLabeling C v)) (hdom' : IsDominantColor (delLabeling C v) d) :
    ∃ d' ∈ Set.range C, IsDominantColor C d' ∧ IsDominantColorPartition C d' := by
  let V' : Type _ := ↑({v}ᶜ : Set V); let C' := delLabeling C v
  have hdom'_iff := (isDominantColor_iff C' d).mp hdom'
  have hclaim1 : ∀ {u₀ w : V'} (huw : u₀ ≠ w),
      C.get v u₀.1 (v_ne_del u₀) ≠ d → C'.get u₀ w huw ≠ d →
      C.get v u₀.1 (v_ne_del u₀) = C'.get u₀ w huw := fun {u₀ w} huw hvu hcw ↦ by
    by_contra hne
    obtain ⟨c₃, hc3, hc3d, hc31, hc32⟩ :=
      exists_avoiding_three_col h4' d (C.get v u₀.1 (v_ne_del u₀)) (C'.get u₀ w huw)
    obtain ⟨⟨e, he⟩, hce⟩ := hc3
    induction e using Sym2.inductionOn with | hf p q =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he; change C'.get p q he = c₃ at hce
    have hpd : C'.get p q he ≠ d := hce.symm ▸ hc3d
    have hqd : ∀ (h : q ≠ p), C'.get q p h ≠ d := fun h ↦ by
      rw [← topGet_symm C' he, hce]; exact hc3d
    have hwd : ∀ (h : w ≠ u₀), C'.get w u₀ h ≠ d := fun h ↦ by
      rw [← topGet_symm C' huw]; exact hcw
    have hpu : p ≠ u₀ := fun h ↦ by
      subst p; exact hc32 (hce.symm.trans (hdom'_iff u₀ q w he huw hpd hcw))
    have hpw : p ≠ w := fun h ↦ by
      subst p; exact hc32 (hce.symm.trans
        ((hdom'_iff w q u₀ he huw.symm hpd (hwd huw.symm)).trans (topGet_symm C' huw.symm)))
    have hqu : q ≠ u₀ := fun h ↦ by
      subst q; exact hc32 (hce.symm.trans
        ((topGet_symm C' he).trans (hdom'_iff u₀ p w he.symm huw (hqd he.symm) hcw)))
    have hqw : q ≠ w := fun h ↦ by
      subst q; exact hc32 (hce.symm.trans ((topGet_symm C' he).trans
        ((hdom'_iff w p u₀ he.symm huw.symm (hqd he.symm) (hwd huw.symm)).trans
          (topGet_symm C' huw.symm))))
    have hwp : C'.get w p hpw.symm = d := by
      by_contra hnd
      have e1 := hdom'_iff w u₀ p huw.symm hpw.symm (hwd huw.symm) hnd
      have e2 := hdom'_iff p w q hpw he (fun e ↦ hnd ((topGet_symm C' hpw.symm).trans e)) hpd
      exact hc32 ((((topGet_symm C' huw).trans e1).trans
        ((topGet_symm C' hpw.symm).trans e2)).trans hce).symm
    refine p5_no_rainbow hno (nodup5_mk (v_ne_del _) (v_ne_del _) (v_ne_del _) (v_ne_del _)
        (vne huw) (vne hpu.symm) (vne hqu.symm) (vne hpw.symm) (vne hqw.symm) (vne he))
      (h01 := v_ne_del u₀) (h12 := vne huw) (h23 := vne hpw.symm) (h34 := vne he) ?_
    change [C.get v u₀.1 (v_ne_del u₀), C'.get u₀ w huw, C'.get w p hpw.symm, C'.get p q he].Nodup
    rw [hwp, hce]; exact nodup4_mk hne hvu hc31.symm hcw hc32.symm hc3d.symm
  have hclaim2 : ∀ {y₀ z₀ : V'} (hyz : y₀ ≠ z₀),
      C.get v y₀.1 (v_ne_del y₀) ≠ d → C.get v z₀.1 (v_ne_del z₀) ≠ d →
      C.get v y₀.1 (v_ne_del y₀) = C.get v z₀.1 (v_ne_del z₀) := fun {y₀ z₀} hyz hvy hvz ↦ by
    by_contra hne
    obtain ⟨c₃, hc3, hc3d, hc31, hc32⟩ :=
      exists_avoiding_three_col h4' d (C.get v y₀.1 (v_ne_del y₀)) (C.get v z₀.1 (v_ne_del z₀))
    obtain ⟨⟨e, he⟩, hce⟩ := hc3
    induction e using Sym2.inductionOn with | hf p q =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he; change C'.get p q he = c₃ at hce
    have hpd : C'.get p q he ≠ d := hce.symm ▸ hc3d
    have hqd : ∀ (h : q ≠ p), C'.get q p h ≠ d := fun h ↦ by
      rw [← topGet_symm C' he, hce]; exact hc3d
    have hyp : y₀ ≠ p := fun h ↦ by
      subst p; exact hc31 (hce.symm.trans (hclaim1 he hvy hpd).symm)
    have hyq : y₀ ≠ q := fun h ↦ by
      subst q; exact hc31 (hce.symm.trans
        ((topGet_symm C' he).trans (hclaim1 he.symm hvy (hqd he.symm)).symm))
    have hzp : z₀ ≠ p := fun h ↦ by
      subst p; exact hc32 (hce.symm.trans (hclaim1 he hvz hpd).symm)
    have hzq : z₀ ≠ q := fun h ↦ by
      subst q; exact hc32 (hce.symm.trans
        ((topGet_symm C' he).trans (hclaim1 he.symm hvz (hqd he.symm)).symm))
    have hyp_d : C'.get y₀ p hyp = d := by
      by_contra hnd
      have e1 := hclaim1 hyp hvy hnd
      have e2 := hdom'_iff p y₀ q hyp.symm he (fun e ↦ hnd ((topGet_symm C' hyp).trans e)) hpd
      exact hc31 ((e1.trans (topGet_symm C' hyp)).trans (e2.trans hce)).symm
    refine p5_no_rainbow hno (nodup5_mk (del_ne_v z₀) (vne hyz.symm)
        (vne hzp) (vne hzq) (v_ne_del y₀) (v_ne_del p) (v_ne_del q) (vne hyp) (vne hyq) (vne he))
      (h01 := del_ne_v z₀) (h12 := v_ne_del y₀) (h23 := vne hyp) (h34 := vne he) ?_
    change [C.get z₀.1 v (del_ne_v z₀), C.get v y₀.1 (v_ne_del y₀),
      C'.get y₀ p hyp, C'.get p q he].Nodup
    rw [topGet_symm C (del_ne_v z₀), hyp_d, hce]
    exact nodup4_mk (Ne.symm hne) hvz hc32.symm hvy hc31.symm hc3d.symm
  have hdom : IsDominantColor C d := by
    rw [isDominantColor_iff]
    intro x y z hxy hxz hx hy
    by_cases hxv : x = v
    · subst x; by_cases hyz : y = z
      · subst y; rfl
      · exact hclaim2 (y₀ := ⟨y, hxy.symm⟩) (z₀ := ⟨z, hxz.symm⟩)
          (fun e ↦ hyz (congrArg Subtype.val e)) hx hy
    · by_cases hyv : y = v
      · subst y; by_cases hzv : z = v
        · subst z; rfl
        · exact (topGet_symm C hxy).trans (hclaim1 (u₀ := ⟨x, hxv⟩) (w := ⟨z, hzv⟩)
            (fun e ↦ hxz (congrArg Subtype.val e))
            (fun e ↦ hx ((topGet_symm C hxy).trans e)) hy)
      · by_cases hzv : z = v
        · subst z
          have h1 := hclaim1 (u₀ := ⟨x, hxv⟩) (w := ⟨y, hyv⟩)
            (fun e ↦ hxy (congrArg Subtype.val e))
            (fun e ↦ hy ((topGet_symm C hxz).trans e)) hx
          exact ((topGet_symm C hxz).trans h1).symm
        · exact hdom'_iff ⟨x, hxv⟩ ⟨y, hyv⟩ ⟨z, hzv⟩
            (fun e ↦ hxy (congrArg Subtype.val e)) (fun e ↦ hxz (congrArg Subtype.val e)) hx hy
  obtain ⟨x, y, hxy, _, _, rfl⟩ := mem_range_delLabeling_iff.mp hd
  exact ⟨C.get x y hxy, ⟨⟨s(x, y), hxy⟩, rfl⟩, hdom,
    (isDominantColorPartition_iff_isDominantColor C _).mpr hdom⟩

end SubcaseB

/-! ### 4. Main Structural Classification and Exact-`k` Specializations -/

section MainClassification

private lemma rainbow_pathGraph_five_structure_aux {K : Type*} :
    ∀ n : ℕ, 5 ≤ n → ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (C : SimpleGraph.TopEdgeLabeling V K),
      ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C →
      (Set.range C).ncard ≤ 3 ∨
      (∃ d ∈ Set.range C, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
      IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ (Fintype.card V = 5 ∧ IsP5TypeF C) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro V _ hV C hno; exact rainbow_pathGraph_five_structure_card_five hV C hno
  | succ m hm ih =>
    intro V _ hV C hno; classical
    by_cases h3 : (Set.range C).ncard ≤ 3
    · exact Or.inl h3
    · have h4 : 4 ≤ (Set.range C).ncard := by omega
      by_cases hall : ∀ v : V, (Set.range (delLabeling C v)).ncard ≤ 3
      · exact Or.inr (Or.inl (induction_step_all_le_three (by omega) h4 hall))
      · push Not at hall; obtain ⟨v, hv4⟩ := hall
        have hmV : Fintype.card ↑({v}ᶜ : Set V) = m := by
          rw [card_compl_singleton, hV]; omega
        have hno' : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) (delLabeling C v) :=
          fun h ↦ hno (h.pullback (delCopy v))
        rcases ih hmV (delLabeling C v) hno' with ha | ⟨d, hd, hdom, _⟩ | hc | hd | he | hf
        · exact absurd ha (not_le_of_gt hv4)
        · exact Or.inr (Or.inl (lift_dominant hno v hv4 d hd hdom))
        · exact Or.inr (Or.inr (Or.inl (lift_nearlyMono (by omega) hno v hv4 hc)))
        · rcases lift_typeD (by omega) hno v hd with hD | hE
          · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hE))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_typeE (by omega) hno v he)))))
        · exact absurd hf.2 (fun h ↦ lift_typeF hno v h)

/-- Thomason–Wagner structural classification: every rainbow-$P_5$-free
edge-coloring of `K_V` with `|V| ≥ 5` satisfies one of templates `(a)–(f)`. -/
theorem rainbow_pathGraph_five_structure {V K : Type*} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (C : SimpleGraph.TopEdgeLabeling V K)
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) :
    (Set.range C).ncard ≤ 3 ∨
    (∃ d ∈ Set.range C, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ (Fintype.card V = 5 ∧ IsP5TypeF C) :=
  rainbow_pathGraph_five_structure_aux (Fintype.card V) hV rfl C hno

private lemma ncard_range_le_four_of_mem_four {V K : Type*}
    {C : SimpleGraph.TopEdgeLabeling V K} {c₁ c₂ c₃ c₄ : K}
    (hall : ∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K)) :
    (Set.range C).ncard ≤ 4 := by
  have hsub : Set.range C ⊆ ({c₁, c₂, c₃, c₄} : Set K) := by
    rintro c ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | hf x y => exact hall he
  have hcard : ({c₁, c₂, c₃, c₄} : Set K).ncard ≤ 4 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))
  exact (Set.ncard_le_ncard hsub (by simp)).trans hcard

private lemma ncard_range_eq_of_isExact {V : Type*} {k : ℕ}
    {C : SimpleGraph.TopEdgeLabeling V (Fin k)} (hC : IsExactEdgeLabeling C) :
    (Set.range C).ncard = k := by
  rw [Set.range_eq_univ.mpr (isExactEdgeLabeling_iff.mp hC), Set.ncard_univ, Nat.card_fin]

/-- Exact `4`-color specialization of `rainbow_pathGraph_five_structure` for `|V| ≥ 5`. -/
theorem rainbow_pathGraph_five_exact_four {V : Type*} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (C : SimpleGraph.TopEdgeLabeling V (Fin 4)) (hC : IsExactEdgeLabeling C)
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) :
    (∃ d : Fin 4, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ (Fintype.card V = 5 ∧ IsP5TypeF C) := by
  rcases rainbow_pathGraph_five_structure hV C hno with ha | ⟨d, _, hdom, hpart⟩ | hb
  · exfalso; have := ncard_range_eq_of_isExact hC; omega
  · exact Or.inl ⟨d, hdom, hpart⟩
  · exact Or.inr hb

/-- Exact `4`-color specialization of `rainbow_pathGraph_five_structure` for `|V| ≥ 6`, omitting
template `(f)`. -/
theorem rainbow_pathGraph_five_exact_four_of_six_le {V : Type*} [Fintype V]
    (hV : 6 ≤ Fintype.card V) (C : SimpleGraph.TopEdgeLabeling V (Fin 4))
    (hC : IsExactEdgeLabeling C) (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) :
    (∃ d : Fin 4, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C := by
  rcases rainbow_pathGraph_five_exact_four (by omega) C hC hno with hb | hc | hd | he | ⟨h5, _⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr he))
  · omega

/-- Exact `k`-color specialization (`k ≥ 5`) of `rainbow_pathGraph_five_structure` for `|V| ≥ 5`:
only templates `(b)` (dominant color) and `(c)` (nearly monochromatic) can occur. -/
theorem rainbow_pathGraph_five_exact_five_le {V : Type*} [Fintype V] {k : ℕ} (hk : 5 ≤ k)
    (hV : 5 ≤ Fintype.card V) (C : SimpleGraph.TopEdgeLabeling V (Fin k))
    (hC : IsExactEdgeLabeling C) (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) :
    (∃ d : Fin k, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
    IsNearlyMonochromatic C := by
  have hkC := ncard_range_eq_of_isExact hC
  rcases rainbow_pathGraph_five_structure hV C hno with
    ha | ⟨d, _, hdom, hpart⟩ | hc | hd | he | ⟨_, hf⟩
  · omega
  · exact Or.inl ⟨d, hdom, hpart⟩
  · exact Or.inr hc
  · rw [isP5TypeD_iff] at hd
    obtain ⟨_, _, _, c₁, c₂, c₃, c₄, _, _, _, _, _, _, hall⟩ := hd
    have := ncard_range_le_four_of_mem_four hall; omega
  · rw [isP5TypeE_iff] at he
    obtain ⟨_, _, _, _, c₁, c₂, c₃, c₄, _, _, _, _, _, _, hall⟩ := he
    have := ncard_range_le_four_of_mem_four hall; omega
  · rw [isP5TypeF_iff] at hf
    obtain ⟨a, b, c, d, e, c₁, c₂, c₃, c₄, _, _, hcov, hc1, hc2, hc3, hc4⟩ := hf
    have hall : ∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set (Fin k)) := by
      intro x y h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hcov x with rfl | rfl | rfl | rfl | rfl <;>
        rcases hcov y with rfl | rfl | rfl | rfl | rfl
      · exact (h rfl).elim
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inr (Or.inr rfl))))
      · exact Or.inl ((hc1 h).mpr (Or.inl rfl))
      · exact Or.inl ((hc1 h).mpr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inr (Or.inr Sym2.eq_swap)))))
      · exact (h rfl).elim
      · exact Or.inl ((hc1 h).mpr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inl rfl)))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inl ((hc1 h).mpr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact (h rfl).elim
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inr (Or.inl rfl)))))
      · exact Or.inl ((hc1 h).mpr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inl Sym2.eq_swap))))
      · exact (h rfl).elim
      · exact Or.inr (Or.inr (Or.inr ((hc4 h).mpr rfl)))
      · exact Or.inl ((hc1 h).mpr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl ((hc2 h).mpr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl ((hc3 h).mpr (Or.inr (Or.inl Sym2.eq_swap)))))
      · exact Or.inr (Or.inr (Or.inr ((hc4 h).mpr Sym2.eq_swap)))
      · exact (h rfl).elim
    have := ncard_range_le_four_of_mem_four hall; omega

end MainClassification

end Papers.arxiv_2601_13944
