module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Basic
public import Papers.arxiv_2609_08484.ChiThreeCases

import Mathlib.Tactic.FinCases

/-!
# Complementary Cases for Connected 3-Chromatic Graphs Realizing `(2, 1^∞)`

Formalizes Cases `3` (`\overline{P_3}`) and `4` (`\overline{K_3}`) in the proof of Theorem
`\label{t:chi3}` for connected `3`-chromatic graphs realizing `(2, 1^∞)`.

## Main declarations

- `chi3_case_p3_compl`: Case `3` (`\overline{P_3}`), producing `(2, 1, 1)`.
- `chi3_case_k3_compl`: Case `4` (`\overline{K_3}`), producing `(2, 1, 1)`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 6
  (`\label{s:oneAdd}`, lines 874–930): Cases `3` and `4` in the proof of Theorem `\label{t:chi3}`.
-/

public section

namespace Papers.arxiv_2609_08484

open SimpleGraph

/-! ### 1. Local Recoloring and Boundary Helpers -/

section LocalHelpers

private noncomputable def recolorSet {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (S : Set V) (a₀ d : Fin 3) (hS : ∀ w ∈ S, c w = a₀)
    (hno : ∀ w ∈ S, ∀ p, G.Adj w p → c p ≠ d) : G.Coloring (Fin 3) := by
  classical
  refine Coloring.mk (fun p ↦ if p ∈ S then d else c p) fun {p q} hadj heq ↦ ?_
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp only [hp, hq, ↓reduceIte] at heq
  · exact c.valid hadj ((hS p hp).trans (hS q hq).symm)
  · exact hno p hp q hadj heq.symm
  · exact hno q hq p hadj.symm heq
  · exact c.valid hadj heq

private lemma recolorSet_mem {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (S : Set V) (a₀ d : Fin 3) (hS : ∀ w ∈ S, c w = a₀)
    (hno : ∀ w ∈ S, ∀ p, G.Adj w p → c p ≠ d) {p : V} (hp : p ∈ S) :
    recolorSet c S a₀ d hS hno p = d := by
  classical
  change (if p ∈ S then d else c p) = d
  simp [hp]

private lemma recolorSet_notMem {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (S : Set V) (a₀ d : Fin 3) (hS : ∀ w ∈ S, c w = a₀)
    (hno : ∀ w ∈ S, ∀ p, G.Adj w p → c p ≠ d) {p : V} (hp : p ∉ S) :
    recolorSet c S a₀ d hS hno p = c p := by
  classical
  change (if p ∈ S then d else c p) = c p
  simp [hp]

private lemma walk_boundary {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (S : Set V)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) : ∃ v ∈ S, ∃ u ∉ S, G.Adj v u := by
  obtain ⟨p⟩ := hconn a b
  let rec aux : ∀ {s t : V} (q : G.Walk s t), s ∈ S → t ∉ S →
      ∃ v ∈ S, ∃ u ∉ S, G.Adj v u
    | _, _, Walk.nil, hs, ht => absurd hs ht
    | s, _, Walk.cons hadj q', hs, ht => by
      rename_i m
      by_cases hm : m ∈ S
      · exact aux q' hm ht
      · exact ⟨s, hs, m, hm, hadj⟩
  exact aux p ha hb

private lemma chromaticNumber_le_two_false {V : Type*} {G : SimpleGraph V}
    (hchi : G.chromaticNumber = 3) (c : G.Coloring (Fin 2)) : False := by
  have hle : G.chromaticNumber ≤ 2 := Colorable.chromaticNumber_le ⟨c⟩
  rw [hchi] at hle
  exact absurd hle (by decide)

end LocalHelpers

/-! ### 2. Case 3: Induced `\overline{P_3}` -/

section CaseP3Compl

private lemma p3Compl_normalized {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchi : G.chromaticNumber = 3)
    (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (hx_cdv : IsCDV G c x) (hy_cdv : IsCDV G c y) (hz_cdv : IsCDV G c z)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hyz : G.Adj y z) (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z)
    (hy_nbr : ∀ v, G.Adj y v → v ≠ z → c v = 0)
    (hz_nbr : ∀ v, G.Adj z v → v ≠ y → c v = 0) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  have hsurj : Function.Surjective c := fun i ↦ by
    fin_cases i; exacts [⟨x, hx0⟩, ⟨y, hy1⟩, ⟨z, hz2⟩]
  let X1 : Set V := {v | G.Adj x v ∧ c v = 1}
  let X2 : Set V := {v | G.Adj x v ∧ c v = 2}
  let Y0 : Set V := {v | G.Adj y v ∧ c v = 0}
  let Z0 : Set V := {v | G.Adj z v ∧ c v = 0}
  have hX1_ne : X1.Nonempty := by
    rcases (isCDV_iff_of_surjective hsurj).mp hx_cdv 1 with h | ⟨v, hv, hcv⟩
    · simp [hx0] at h
    · exact ⟨v, hv, hcv⟩
  have hX2_ne : X2.Nonempty := by
    rcases (isCDV_iff_of_surjective hsurj).mp hx_cdv 2 with h | ⟨v, hv, hcv⟩
    · simp [hx0] at h
    · exact ⟨v, hv, hcv⟩
  have hY0_ne : Y0.Nonempty := by
    rcases (isCDV_iff_of_surjective hsurj).mp hy_cdv 0 with h | ⟨v, hv, hcv⟩
    · simp [hy1] at h
    · exact ⟨v, hv, hcv⟩
  have hZ0_ne : Z0.Nonempty := by
    rcases (isCDV_iff_of_surjective hsurj).mp hz_cdv 0 with h | ⟨v, hv, hcv⟩
    · simp [hz2] at h
    · exact ⟨v, hv, hcv⟩
  let S : Set V := {x, y, z} ∪ X1 ∪ X2 ∪ Y0 ∪ Z0
  by_cases hout : ∃ u : V, u ∉ S
  · obtain ⟨u₀, hu₀⟩ := hout
    obtain ⟨v, hvS, u, huS, hvu⟩ := walk_boundary hconn S (a := x) (by simp [S]) hu₀
    have hu_not : u ≠ x ∧ u ≠ y ∧ u ≠ z :=
      ⟨fun h ↦ huS (by simp [S, h]), fun h ↦ huS (by simp [S, h]), fun h ↦ huS (by simp [S, h])⟩
    have hnux : ¬ G.Adj x u := fun hxu ↦ by
      have hcu : c u ≠ 0 := hx0 ▸ (c.valid hxu).symm
      obtain ⟨cu, hcu_eq⟩ : ∃ cu, c u = cu := ⟨_, rfl⟩
      fin_cases cu
      · exact hcu hcu_eq
      · exact huS (by simp [S, X1, hxu, hcu_eq])
      · exact huS (by simp [S, X2, hxu, hcu_eq])
    have hnuy : ¬ G.Adj y u := fun hyu ↦
      huS (by simp [S, Y0, hyu, hy_nbr u hyu hu_not.2.2])
    have hnuz : ¬ G.Adj z u := fun hzu ↦
      huS (by simp [S, Z0, hzu, hz_nbr u hzu hu_not.2.1])
    have hx_keep : ∀ b : Fin 3, b ≠ 0 → ∃ p, p ≠ u ∧ G.Adj x p ∧ c p = b := by
      intro b hb; fin_cases b
      · exact absurd rfl hb
      · obtain ⟨p, hp1, hp2⟩ := hX1_ne; exact ⟨p, fun h ↦ hnux (h ▸ hp1), hp1, hp2⟩
      · obtain ⟨p, hp1, hp2⟩ := hX2_ne; exact ⟨p, fun h ↦ hnux (h ▸ hp1), hp1, hp2⟩
    have hy_keep : ∀ b : Fin 3, b ≠ 1 → ∃ p, p ≠ u ∧ G.Adj y p ∧ c p = b := by
      intro b hb; fin_cases b
      · obtain ⟨p, hp1, hp2⟩ := hY0_ne; exact ⟨p, fun h ↦ hnuy (h ▸ hp1), hp1, hp2⟩
      · exact absurd rfl hb
      · exact ⟨z, hu_not.2.2.symm, hyz, hz2⟩
    have hz_keep : ∀ b : Fin 3, b ≠ 2 → ∃ p, p ≠ u ∧ G.Adj z p ∧ c p = b := by
      intro b hb; fin_cases b
      · obtain ⟨p, hp1, hp2⟩ := hZ0_ne; exact ⟨p, fun h ↦ hnuz (h ▸ hp1), hp1, hp2⟩
      · exact ⟨y, hu_not.2.1.symm, hyz.symm, hy1⟩
      · exact absurd rfl hb
    have hstep {a : V} (hav : G.Adj a v) (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) (hua : u ≠ a) :
        RealizesFinSeq G (finSeq3 2 1 1) :=
      realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq hav hvu hv hu_not hua
        hx_keep hy_keep hz_keep
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
    rcases hvS with ((((rfl | rfl | rfl) | hv1) | hv2) | hv3) | hv4
    · exact absurd hvu hnux
    · exact absurd hvu hnuy
    · exact absurd hvu hnuz
    · exact hstep hv1.1 ⟨fun h ↦ absurd (hv1.2.symm.trans (h ▸ hx0)) (by decide),
        fun h ↦ hnxy (h ▸ hv1.1), fun h ↦ hnxz (h ▸ hv1.1)⟩ hu_not.1
    · exact hstep hv2.1 ⟨fun h ↦ absurd (hv2.2.symm.trans (h ▸ hx0)) (by decide),
        fun h ↦ hnxy (h ▸ hv2.1), fun h ↦ hnxz (h ▸ hv2.1)⟩ hu_not.1
    · exact hstep hv3.1 ⟨fun h ↦ hnxy (h ▸ hv3.1).symm,
        fun h ↦ absurd (hv3.2.symm.trans (h ▸ hy1)) (by decide),
        fun h ↦ absurd (hv3.2.symm.trans (h ▸ hz2)) (by decide)⟩ hu_not.2.1
    · exact hstep hv4.1 ⟨fun h ↦ hnxz (h ▸ hv4.1).symm,
        fun h ↦ absurd (hv4.2.symm.trans (h ▸ hy1)) (by decide),
        fun h ↦ absurd (hv4.2.symm.trans (h ▸ hz2)) (by decide)⟩ hu_not.2.2
  · push Not at hout
    have hY0_Z0 : ∀ v, v ∈ Y0 → v ∉ Z0 := fun v hy hz ↦ by
      rcases huniq v (isCDV_fin3_of_witnesses c hy.1.symm hz.1.symm
        (by rw [hy1, hz2]; decide)) with rfl | rfl | rfl
      · exact hnxy hy.1.symm
      · exact absurd (hy.2.symm.trans hy1) (by decide)
      · exact absurd (hz.2.symm.trans hz2) (by decide)
    have hX1_X2_no : ∀ u ∈ X1, ∀ v ∈ X2, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
      rcases huniq u (isCDV_fin3_of_witnesses c hu.1.symm hadj
        (by rw [hx0, hv.2]; decide)) with rfl | rfl | rfl
      · exact absurd (hu.2.symm.trans hx0) (by decide)
      · exact hnxy hu.1
      · exact absurd (hu.2.symm.trans hz2) (by decide)
    have hX1_Z0_no : ∀ u ∈ X1, ∀ v ∈ Z0, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
      rcases huniq v (isCDV_fin3_of_witnesses c hv.1.symm hadj.symm
        (by rw [hz2, hu.2]; decide)) with rfl | rfl | rfl
      · exact hnxz hv.1.symm
      · exact absurd (hv.2.symm.trans hy1) (by decide)
      · exact absurd (hv.2.symm.trans hz2) (by decide)
    have hX2_Y0_no : ∀ u ∈ X2, ∀ v ∈ Y0, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
      rcases huniq v (isCDV_fin3_of_witnesses c hv.1.symm hadj.symm
        (by rw [hy1, hu.2]; decide)) with rfl | rfl | rfl
      · exact hnxy hv.1.symm
      · exact absurd (hv.2.symm.trans hy1) (by decide)
      · exact absurd (hv.2.symm.trans hz2) (by decide)
    have hX2_y_no : ∀ u ∈ X2, ¬ G.Adj u y := fun u hu hadj ↦ by
      rcases huniq u (isCDV_fin3_of_witnesses c hu.1.symm hadj
        (by rw [hx0, hy1]; decide)) with rfl | rfl | rfl
      · exact absurd (hu.2.symm.trans hx0) (by decide)
      · exact absurd (hu.2.symm.trans hy1) (by decide)
      · exact hnxz hu.1
    have hX1_z_no : ∀ u ∈ X1, ¬ G.Adj u z := fun u hu hadj ↦ by
      rcases huniq u (isCDV_fin3_of_witnesses c hu.1.symm hadj
        (by rw [hx0, hz2]; decide)) with rfl | rfl | rfl
      · exact absurd (hu.2.symm.trans hx0) (by decide)
      · exact hnxy hu.1
      · exact absurd (hu.2.symm.trans hz2) (by decide)
    have hX2_Z0_edge : ∃ u ∈ X2, ∃ v ∈ Z0, G.Adj u v := by
      by_contra hno
      push Not at hno
      let col2 : V → Fin 2 := fun p ↦ if p = x ∨ p = z ∨ p ∈ Y0 then 1 else 0
      have hproper2 : ∀ p q : V, G.Adj p q → col2 p ≠ col2 q := by
        have hor : ∀ p q : V, G.Adj p q → (p = x ∨ p = z ∨ p ∈ Y0) →
            ¬ (q = x ∨ q = z ∨ q ∈ Y0) := by
          intro p q hpq hp hq
          rcases hp with rfl | rfl | hpY
          · rcases hq with rfl | rfl | hqY
            · exact G.irrefl hpq
            · exact hnxz hpq
            · exact c.valid hpq (hx0.trans hqY.2.symm)
          · rcases hq with rfl | rfl | hqY
            · exact hnxz hpq.symm
            · exact G.irrefl hpq
            · exact hY0_Z0 q hqY ⟨hpq, hqY.2⟩
          · rcases hq with rfl | rfl | hqY
            · exact c.valid hpq (hpY.2.trans hx0.symm)
            · exact hY0_Z0 p hpY ⟨hpq.symm, hpY.2⟩
            · exact c.valid hpq (hpY.2.trans hqY.2.symm)
        have hnor : ∀ p q : V, G.Adj p q → ¬ (p = x ∨ p = z ∨ p ∈ Y0) →
            (q = x ∨ q = z ∨ q ∈ Y0) := by
          intro p q hpq hp
          have hpS := hout p
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS
          have hqS := hout q
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hqS
          rcases hpS with ((((rfl | rfl | rfl) | hp1) | hp2) | hp3) | hp4
          · exact absurd (Or.inl rfl) hp
          · by_contra hq
            have hqz : q ≠ z := fun h ↦ hq (Or.inr (Or.inl h))
            exact hq (Or.inr (Or.inr ⟨hpq, hy_nbr q hpq hqz⟩))
          · exact absurd (Or.inr (Or.inl rfl)) hp
          · have hq_cases : q = x ∨ q = z ∨ q ∈ Y0 ∨ q ∈ X1 ∨ q ∈ X2 ∨ q ∈ Z0 ∨ q = y := by
              rcases hqS with ((((rfl | rfl | rfl) | hq1) | hq2) | hq3) | hq4
              · exact Or.inl rfl
              · right; right; right; right; right; right; rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inl hq1)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq2))))
              · exact Or.inr (Or.inr (Or.inl hq3))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq4)))))
            rcases hq_cases with rfl | rfl | hqY | hq1 | hq2 | hq4 | rfl
            · exact Or.inl rfl
            · exact absurd hpq (hX1_z_no p hp1)
            · exact Or.inr (Or.inr hqY)
            · exact absurd (hp1.2.trans hq1.2.symm) (c.valid hpq)
            · exact absurd hpq (hX1_X2_no p hp1 q hq2)
            · exact absurd hpq (hX1_Z0_no p hp1 q hq4)
            · exact absurd (hp1.2.trans hy1.symm) (c.valid hpq)
          · by_contra hq
            rcases hqS with ((((rfl | rfl | rfl) | hq1) | hq2) | hq3) | hq4
            · exact hq (Or.inl rfl)
            · exact hX2_y_no p hp2 hpq
            · exact hq (Or.inr (Or.inl rfl))
            · exact hX1_X2_no q hq1 p hp2 hpq.symm
            · exact c.valid hpq (hp2.2.trans hq2.2.symm)
            · exact hq (Or.inr (Or.inr hq3))
            · exact hno p hp2 q hq4 hpq
          · exact absurd (Or.inr (Or.inr hp3)) hp
          · by_contra hq
            rcases hqS with ((((rfl | rfl | rfl) | hq1) | hq2) | hq3) | hq4
            · exact hq (Or.inl rfl)
            · exact hY0_Z0 p ⟨hpq.symm, hp4.2⟩ hp4
            · exact hq (Or.inr (Or.inl rfl))
            · exact hX1_Z0_no q hq1 p hp4 hpq.symm
            · exact hno q hq2 p hp4 hpq.symm
            · exact hq (Or.inr (Or.inr hq3))
            · exact c.valid hpq (hp4.2.trans hq4.2.symm)
        intro p q hpq
        by_cases hp : p = x ∨ p = z ∨ p ∈ Y0
        · simp [col2, hp, hor p q hpq hp]
        · simp [col2, hp, hnor p q hpq hp]
      exact chromaticNumber_le_two_false hchi (Coloring.mk col2 fun {p q} h ↦ hproper2 p q h)
    obtain ⟨u₀, hu₀X2, v₀, hv₀Z0, huv₀⟩ := hX2_Z0_edge
    let col3 : V → Fin 3 := fun p ↦
      if p = x ∨ p = z ∨ p ∈ Y0 then 0 else if p ∈ X1 ∨ p ∈ Z0 then 1 else 2
    have h0_mem : ∀ {p}, (p = x ∨ p = z ∨ p ∈ Y0) → col3 p = 0 := fun hp ↦ by simp [col3, hp]
    have h1_mem : ∀ {p}, p ≠ x → p ≠ z → p ∉ Y0 → (p ∈ X1 ∨ p ∈ Z0) → col3 p = 1 :=
      fun hpx hpz hpY hp1 ↦ by simp [col3, hpx, hpz, hpY, hp1]
    have h2_mem : ∀ {p}, p ≠ x → p ≠ z → p ∉ Y0 → p ∉ X1 → p ∉ Z0 → col3 p = 2 :=
      fun hpx hpz hpY hp1 hp4 ↦ by simp [col3, hpx, hpz, hpY, hp1, hp4]
    have hcx' : col3 x = 0 := h0_mem (Or.inl rfl)
    have hcz' : col3 z = 0 := h0_mem (Or.inr (Or.inl rfl))
    have hcy' : col3 y = 2 := h2_mem (fun h ↦ absurd (hy1.symm.trans (h ▸ hx0)) (by decide))
      (G.ne_of_adj hyz) (fun h ↦ absurd (h.2.symm.trans hy1) (by decide))
      (fun h ↦ hnxy h.1) (fun h ↦ absurd (h.2.symm.trans hy1) (by decide))
    have hX1_col : ∀ p ∈ X1, col3 p = 1 := fun p hp ↦ h1_mem
      (fun h ↦ absurd (hp.2.symm.trans (h ▸ hx0)) (by decide))
      (fun h ↦ absurd (hp.2.symm.trans (h ▸ hz2)) (by decide))
      (fun h ↦ absurd (h.2.symm.trans hp.2) (by decide)) (Or.inl hp)
    have hZ0_col : ∀ p ∈ Z0, col3 p = 1 := fun p hp ↦ h1_mem
      (fun h ↦ hnxz (h ▸ hp.1).symm) (G.ne_of_adj hp.1).symm (fun h ↦ hY0_Z0 p h hp)
      (Or.inr hp)
    have hX2_col : ∀ p ∈ X2, col3 p = 2 := fun p hp ↦ h2_mem
      (fun h ↦ absurd (hp.2.symm.trans (h ▸ hx0)) (by decide)) (fun h ↦ hnxz (h ▸ hp.1))
      (fun h ↦ absurd (h.2.symm.trans hp.2) (by decide))
      (fun h ↦ absurd (h.2.symm.trans hp.2) (by decide))
      (fun h ↦ absurd (h.2.symm.trans hp.2) (by decide))
    have hproper3 : ∀ p q : V, G.Adj p q → col3 p ≠ col3 q := by
      have hsub : ∀ p q : V, G.Adj p q → (p = x ∨ p = z ∨ p ∈ Y0) →
          ¬ (q = x ∨ q = z ∨ q ∈ Y0) := fun p q hpq hp hq ↦ by
        rcases hp with rfl | rfl | hpY <;> rcases hq with rfl | rfl | hqY
        · exact G.irrefl hpq
        · exact hnxz hpq
        · exact c.valid hpq (hx0.trans hqY.2.symm)
        · exact hnxz hpq.symm
        · exact G.irrefl hpq
        · exact hY0_Z0 q hqY ⟨hpq, hqY.2⟩
        · exact c.valid hpq (hpY.2.trans hx0.symm)
        · exact hY0_Z0 p hpY ⟨hpq.symm, hpY.2⟩
        · exact c.valid hpq (hpY.2.trans hqY.2.symm)
      have hsub1 : ∀ p q : V, G.Adj p q → (p ∈ X1 ∨ p ∈ Z0) → ¬ (q ∈ X1 ∨ q ∈ Z0) :=
        fun p q hpq hp hq ↦ by
          rcases hp with hp1 | hp4 <;> rcases hq with hq1 | hq4
          · exact c.valid hpq (hp1.2.trans hq1.2.symm)
          · exact hX1_Z0_no p hp1 q hq4 hpq
          · exact hX1_Z0_no q hq1 p hp4 hpq.symm
          · exact c.valid hpq (hp4.2.trans hq4.2.symm)
      have hsub2 : ∀ p q : V, G.Adj p q → p ∉ ({x, z} ∪ Y0 ∪ X1 ∪ Z0 : Set V) →
          q ∈ ({x, z} ∪ Y0 ∪ X1 ∪ Z0 : Set V) := fun p q hpq hp ↦ by
        have hp_cases : p = y ∨ p ∈ X2 := by
          have hpS := hout p
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS
          rcases hpS with ((((rfl | rfl | rfl) | hp1) | hp2) | hp3) | hp4
          · exact absurd (by simp) hp
          · exact Or.inl rfl
          · exact absurd (by simp) hp
          · exact absurd (by simp [hp1]) hp
          · exact Or.inr hp2
          · exact absurd (by simp [hp3]) hp
          · exact absurd (by simp [hp4]) hp
        have hqS := hout q
        simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hqS
        rcases hp_cases with rfl | hp2
        · rcases hqS with ((((rfl | rfl | rfl) | hq1) | hq2) | hq3) | hq4
          · exact absurd hpq.symm hnxy
          · exact absurd hpq G.irrefl
          · simp
          · exact absurd (hy1.trans hq1.2.symm) (c.valid hpq)
          · exact absurd hpq.symm (hX2_y_no q hq2)
          · simp [hq3]
          · simp [hq4]
        · rcases hqS with ((((rfl | rfl | rfl) | hq1) | hq2) | hq3) | hq4
          · simp
          · exact absurd hpq (hX2_y_no p hp2)
          · simp
          · simp [hq1]
          · exact absurd (hp2.2.trans hq2.2.symm) (c.valid hpq)
          · simp [hq3]
          · simp [hq4]
      intro p q hpq
      by_cases hp0 : p = x ∨ p = z ∨ p ∈ Y0
      · have hq0 := hsub p q hpq hp0
        rw [h0_mem hp0]
        by_cases hq1 : q ∈ X1 ∨ q ∈ Z0
        · rw [h1_mem (fun h ↦ hq0 (Or.inl h)) (fun h ↦ hq0 (Or.inr (Or.inl h)))
            (fun h ↦ hq0 (Or.inr (Or.inr h))) hq1]; decide
        · have hnot : q ∉ X1 ∧ q ∉ Z0 := not_or.mp hq1
          rw [h2_mem (fun h ↦ hq0 (Or.inl h)) (fun h ↦ hq0 (Or.inr (Or.inl h)))
            (fun h ↦ hq0 (Or.inr (Or.inr h))) hnot.1 hnot.2]; decide
      · by_cases hq0 : q = x ∨ q = z ∨ q ∈ Y0
        · have hp_not0 : ¬ (p = x ∨ p = z ∨ p ∈ Y0) := hp0
          rw [h0_mem hq0]
          by_cases hp1 : p ∈ X1 ∨ p ∈ Z0
          · rw [h1_mem (fun h ↦ hp_not0 (Or.inl h)) (fun h ↦ hp_not0 (Or.inr (Or.inl h)))
              (fun h ↦ hp_not0 (Or.inr (Or.inr h))) hp1]; decide
          · have hnot : p ∉ X1 ∧ p ∉ Z0 := not_or.mp hp1
            rw [h2_mem (fun h ↦ hp_not0 (Or.inl h)) (fun h ↦ hp_not0 (Or.inr (Or.inl h)))
              (fun h ↦ hp_not0 (Or.inr (Or.inr h))) hnot.1 hnot.2]; decide
        · by_cases hp1 : p ∈ X1 ∨ p ∈ Z0
          · have hq1 := hsub1 p q hpq hp1
            have hnot : q ∉ X1 ∧ q ∉ Z0 := not_or.mp hq1
            rw [h1_mem (fun h ↦ hp0 (Or.inl h)) (fun h ↦ hp0 (Or.inr (Or.inl h)))
                (fun h ↦ hp0 (Or.inr (Or.inr h))) hp1,
              h2_mem (fun h ↦ hq0 (Or.inl h)) (fun h ↦ hq0 (Or.inr (Or.inl h)))
                (fun h ↦ hq0 (Or.inr (Or.inr h))) hnot.1 hnot.2]
            decide
          · have hp_not : p ∉ ({x, z} ∪ Y0 ∪ X1 ∪ Z0 : Set V) := by
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              tauto
            have hq_mem := hsub2 p q hpq hp_not
            have hq1 : q ∈ X1 ∨ q ∈ Z0 := by
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
              rcases hq_mem with (((rfl | rfl) | hqY) | hq1) | hq4
              · exact absurd (Or.inl rfl) hq0
              · exact absurd (Or.inr (Or.inl rfl)) hq0
              · exact absurd (Or.inr (Or.inr hqY)) hq0
              · exact Or.inl hq1
              · exact Or.inr hq4
            have hnotp : p ∉ X1 ∧ p ∉ Z0 := not_or.mp hp1
            rw [h2_mem (fun h ↦ hp0 (Or.inl h)) (fun h ↦ hp0 (Or.inr (Or.inl h)))
                (fun h ↦ hp0 (Or.inr (Or.inr h))) hnotp.1 hnotp.2,
              h1_mem (fun h ↦ hq0 (Or.inl h)) (fun h ↦ hq0 (Or.inr (Or.inl h)))
                (fun h ↦ hq0 (Or.inr (Or.inr h))) hq1]
            decide
    let c3 : G.Coloring (Fin 3) := Coloring.mk col3 fun {p q} h ↦ hproper3 p q h
    obtain ⟨w₁, hw₁⟩ := hX1_ne
    have hx_cdv3 := isCDV_fin3_of_witnesses c3 hw₁.1 hu₀X2.1
      (by change col3 w₁ ≠ col3 u₀; rw [hX1_col w₁ hw₁, hX2_col u₀ hu₀X2]; decide)
    have hz_cdv3 := isCDV_fin3_of_witnesses c3 hyz.symm hv₀Z0.1
      (by change col3 y ≠ col3 v₀; rw [hcy', hZ0_col v₀ hv₀Z0]; decide)
    have hv₀_cdv3 := isCDV_fin3_of_witnesses c3 hv₀Z0.1.symm huv₀.symm
      (by change col3 z ≠ col3 u₀; rw [hcz', hX2_col u₀ hu₀X2]; decide)
    have hu₀_cdv3 := isCDV_fin3_of_witnesses c3 hu₀X2.1.symm huv₀
      (by change col3 x ≠ col3 v₀; rw [hcx', hZ0_col v₀ hv₀Z0]; decide)
    have hzx : z ≠ x := fun h ↦ absurd (hz2.symm.trans (h ▸ hx0)) (by decide)
    exact realizes_twoOneOne_of_cdvs c3 0 hzx.symm ⟨hcx', hx_cdv3⟩ ⟨hcz', hz_cdv3⟩ fun b hb ↦ by
      fin_cases b
      · exact absurd rfl hb
      · exact ⟨v₀, hZ0_col v₀ hv₀Z0, hv₀_cdv3⟩
      · exact ⟨u₀, hX2_col u₀ hu₀X2, hu₀_cdv3⟩

/-- Case 3 of Theorem `t:chi3`: if the three unique CDVs `x, y, z` induce `\overline{P_3}`
(`y ~ z`, `¬ x ~ y`, `¬ x ~ z`), then `G` realizes `(2, 1, 1)`. -/
theorem chi3_case_p3_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchi : G.chromaticNumber = 3)
    (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (hx_cdv : IsCDV G c x) (hy_cdv : IsCDV G c y) (hz_cdv : IsCDV G c z)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hyz : G.Adj y z) (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  have hsurj : Function.Surjective c := fun i ↦ by
    fin_cases i; exacts [⟨x, hx0⟩, ⟨y, hy1⟩, ⟨z, hz2⟩]
  let Ry : Set V := {v | G.Adj y v ∧ v ≠ z ∧ c v = 2}
  have hRy_col : ∀ w ∈ Ry, c w = 2 := fun _ hw ↦ hw.2.2
  have hRy_no0 : ∀ w ∈ Ry, ∀ p, G.Adj w p → c p ≠ 0 := fun w hw p hwp hp0 ↦ by
    rcases huniq w (isCDV_fin3_of_witnesses c hw.1.symm hwp
      (by rw [hy1, hp0]; decide)) with rfl | rfl | rfl
    · exact absurd (hw.2.2.symm.trans hx0) (by decide)
    · exact absurd (hw.2.2.symm.trans hy1) (by decide)
    · exact hw.2.1 rfl
  let c₁ := recolorSet c Ry 2 0 hRy_col hRy_no0
  have hx1_nin : x ∉ Ry := fun h ↦ hnxy h.1.symm
  have hy1_nin : y ∉ Ry := fun h ↦ G.irrefl h.1
  have hz1_nin : z ∉ Ry := fun h ↦ h.2.1 rfl
  have hx1_0 : c₁ x = 0 := (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hx1_nin).trans hx0
  have hy1_1 : c₁ y = 1 := (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hy1_nin).trans hy1
  have hz1_2 : c₁ z = 2 := (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hz1_nin).trans hz2
  have hx1_cdv : IsCDV G c₁ x := by
    rw [isCDV_iff]; intro a _; fin_cases a
    · exact Or.inl hx1_0.symm
    · rcases (isCDV_iff_of_surjective hsurj).mp hx_cdv 1 with h | ⟨p, hxp, hp1⟩
      · simp [hx0] at h
      · have hp_nin : p ∉ Ry := fun h ↦ absurd (h.2.2.symm.trans hp1) (by decide)
        exact Or.inr ⟨p, hxp, (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hp_nin).trans hp1⟩
    · rcases (isCDV_iff_of_surjective hsurj).mp hx_cdv 2 with h | ⟨p, hxp, hp2⟩
      · simp [hx0] at h
      · have hp_nin : p ∉ Ry := fun hpRy ↦ by
          rcases huniq p (isCDV_fin3_of_witnesses c hxp.symm hpRy.1.symm
            (by rw [hx0, hy1]; decide)) with rfl | rfl | rfl
          · exact absurd (hp2.symm.trans hx0) (by decide)
          · exact absurd (hp2.symm.trans hy1) (by decide)
          · exact hpRy.2.1 rfl
        exact Or.inr ⟨p, hxp, (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hp_nin).trans hp2⟩
  have hy1_cdv : IsCDV G c₁ y := by
    rw [isCDV_iff]; intro a _; fin_cases a
    · rcases (isCDV_iff_of_surjective hsurj).mp hy_cdv 0 with h | ⟨p, hyp, hp0⟩
      · simp [hy1] at h
      · have hp_nin : p ∉ Ry := fun h ↦ absurd (h.2.2.symm.trans hp0) (by decide)
        exact Or.inr ⟨p, hyp, (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hp_nin).trans hp0⟩
    · exact Or.inl hy1_1.symm
    · exact Or.inr ⟨z, hyz, hz1_2⟩
  have hz1_cdv : IsCDV G c₁ z := by
    rw [isCDV_iff]; intro a _; fin_cases a
    · rcases (isCDV_iff_of_surjective hsurj).mp hz_cdv 0 with h | ⟨p, hzp, hp0⟩
      · simp [hz2] at h
      · have hp_nin : p ∉ Ry := fun h ↦ absurd (h.2.2.symm.trans hp0) (by decide)
        exact Or.inr ⟨p, hzp, (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hp_nin).trans hp0⟩
    · exact Or.inr ⟨y, hyz.symm, hy1_1⟩
    · exact Or.inl hz1_2.symm
  by_cases h4_1 : ∃ w, IsCDV G c₁ w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z
  · obtain ⟨w, hw, hwx, hwy, hwz⟩ := h4_1
    exact realizes_twoOneOne_of_fourth_cdv c₁ ⟨hx1_0, hx1_cdv⟩ ⟨hy1_1, hy1_cdv⟩ ⟨hz1_2, hz1_cdv⟩
      ⟨hwx, hwy, hwz⟩ hw
  · push Not at h4_1
    have huniq1 : ∀ w, IsCDV G c₁ w → w = x ∨ w = y ∨ w = z := fun w hw ↦ by
      by_contra hnot
      push Not at hnot
      exact hnot.2.2 (h4_1 w hw hnot.1 hnot.2.1)
    have hy1_nbr : ∀ v, G.Adj y v → v ≠ z → c₁ v = 0 := fun v hyv hvz ↦ by
      by_cases hv2 : c v = 2
      · exact recolorSet_mem c Ry 2 0 hRy_col hRy_no0 ⟨hyv, hvz, hv2⟩
      · have hv1 : c v ≠ 1 := hy1 ▸ (c.valid hyv).symm
        have hv0 : c v = 0 := by
          obtain ⟨cv, hcv⟩ : ∃ cv, c v = cv := ⟨_, rfl⟩
          rw [hcv] at hv1 hv2
          fin_cases cv
          · exact hcv
          · exact absurd rfl hv1
          · exact absurd rfl hv2
        have hvnin : v ∉ Ry := fun h ↦ hv2 h.2.2
        exact (recolorSet_notMem c Ry 2 0 hRy_col hRy_no0 hvnin).trans hv0
    have hsurj1 : Function.Surjective c₁ := fun i ↦ by
      fin_cases i; exacts [⟨x, hx1_0⟩, ⟨y, hy1_1⟩, ⟨z, hz1_2⟩]
    let Rz : Set V := {v | G.Adj z v ∧ v ≠ y ∧ c₁ v = 1}
    have hRz_col : ∀ w ∈ Rz, c₁ w = 1 := fun _ hw ↦ hw.2.2
    have hRz_no0 : ∀ w ∈ Rz, ∀ p, G.Adj w p → c₁ p ≠ 0 := fun w hw p hwp hp0 ↦ by
      rcases huniq1 w (isCDV_fin3_of_witnesses c₁ hw.1.symm hwp
        (by rw [hz1_2, hp0]; decide)) with rfl | rfl | rfl
      · exact absurd (hw.2.2.symm.trans hx1_0) (by decide)
      · exact hw.2.1 rfl
      · exact absurd (hw.2.2.symm.trans hz1_2) (by decide)
    let c₂ := recolorSet c₁ Rz 1 0 hRz_col hRz_no0
    have hx2_nin : x ∉ Rz := fun h ↦ hnxz h.1.symm
    have hy2_nin : y ∉ Rz := fun h ↦ h.2.1 rfl
    have hz2_nin : z ∉ Rz := fun h ↦ G.irrefl h.1
    have hx2_0 : c₂ x = 0 := (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hx2_nin).trans hx1_0
    have hy2_1 : c₂ y = 1 := (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hy2_nin).trans hy1_1
    have hz2_2 : c₂ z = 2 := (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hz2_nin).trans hz1_2
    have hx2_cdv : IsCDV G c₂ x := by
      rw [isCDV_iff]; intro a _; fin_cases a
      · exact Or.inl hx2_0.symm
      · rcases (isCDV_iff_of_surjective hsurj1).mp hx1_cdv 1 with h | ⟨p, hxp, hp1⟩
        · simp [hx1_0] at h
        · have hp_nin : p ∉ Rz := fun hpRz ↦ by
            rcases huniq1 p (isCDV_fin3_of_witnesses c₁ hxp.symm hpRz.1.symm
              (by rw [hx1_0, hz1_2]; decide)) with rfl | rfl | rfl
            · exact absurd (hp1.symm.trans hx1_0) (by decide)
            · exact hpRz.2.1 rfl
            · exact absurd (hp1.symm.trans hz1_2) (by decide)
          exact Or.inr ⟨p, hxp, (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hp_nin).trans hp1⟩
      · rcases (isCDV_iff_of_surjective hsurj1).mp hx1_cdv 2 with h | ⟨p, hxp, hp2⟩
        · simp [hx1_0] at h
        · have hp_nin : p ∉ Rz := fun h ↦ absurd (h.2.2.symm.trans hp2) (by decide)
          exact Or.inr ⟨p, hxp, (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hp_nin).trans hp2⟩
    have hy2_cdv : IsCDV G c₂ y := by
      rw [isCDV_iff]; intro a _; fin_cases a
      · rcases (isCDV_iff_of_surjective hsurj1).mp hy1_cdv 0 with h | ⟨p, hyp, hp0⟩
        · simp [hy1_1] at h
        · have hp_nin : p ∉ Rz := fun h ↦ absurd (h.2.2.symm.trans hp0) (by decide)
          exact Or.inr ⟨p, hyp, (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hp_nin).trans hp0⟩
      · exact Or.inl hy2_1.symm
      · exact Or.inr ⟨z, hyz, hz2_2⟩
    have hz2_cdv : IsCDV G c₂ z := by
      rw [isCDV_iff]; intro a _; fin_cases a
      · rcases (isCDV_iff_of_surjective hsurj1).mp hz1_cdv 0 with h | ⟨p, hzp, hp0⟩
        · simp [hz1_2] at h
        · have hp_nin : p ∉ Rz := fun h ↦ absurd (h.2.2.symm.trans hp0) (by decide)
          exact Or.inr ⟨p, hzp, (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hp_nin).trans hp0⟩
      · exact Or.inr ⟨y, hyz.symm, hy2_1⟩
      · exact Or.inl hz2_2.symm
    by_cases h4_2 : ∃ w, IsCDV G c₂ w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z
    · obtain ⟨w, hw, hwx, hwy, hwz⟩ := h4_2
      exact realizes_twoOneOne_of_fourth_cdv c₂ ⟨hx2_0, hx2_cdv⟩ ⟨hy2_1, hy2_cdv⟩ ⟨hz2_2, hz2_cdv⟩
        ⟨hwx, hwy, hwz⟩ hw
    · push Not at h4_2
      have huniq2 : ∀ w, IsCDV G c₂ w → w = x ∨ w = y ∨ w = z := fun w hw ↦ by
        by_contra hnot; push Not at hnot; exact hnot.2.2 (h4_2 w hw hnot.1 hnot.2.1)
      have hy2_nbr : ∀ v, G.Adj y v → v ≠ z → c₂ v = 0 := fun v hyv hvz ↦ by
        by_cases hvRz : v ∈ Rz
        · exact recolorSet_mem c₁ Rz 1 0 hRz_col hRz_no0 hvRz
        · exact (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hvRz).trans (hy1_nbr v hyv hvz)
      have hz2_nbr : ∀ v, G.Adj z v → v ≠ y → c₂ v = 0 := fun v hzv hvy ↦ by
        by_cases hv1 : c₁ v = 1
        · exact recolorSet_mem c₁ Rz 1 0 hRz_col hRz_no0 ⟨hzv, hvy, hv1⟩
        · have hv2 : c₁ v ≠ 2 := hz1_2 ▸ (c₁.valid hzv).symm
          have hv0 : c₁ v = 0 := by
            obtain ⟨cv, hcv⟩ : ∃ cv, c₁ v = cv := ⟨_, rfl⟩
            rw [hcv] at hv1 hv2
            fin_cases cv
            · exact hcv
            · exact absurd rfl hv1
            · exact absurd rfl hv2
          have hvnin : v ∉ Rz := fun h ↦ hv1 h.2.2
          exact (recolorSet_notMem c₁ Rz 1 0 hRz_col hRz_no0 hvnin).trans hv0
      exact p3Compl_normalized hconn hchi c₂ hx2_0 hy2_1 hz2_2 hx2_cdv hy2_cdv hz2_cdv
        huniq2 hyz hnxy hnxz hy2_nbr hz2_nbr

end CaseP3Compl

/-! ### 3. Case 4: Induced `\overline{K_3}` -/

section CaseK3Compl

private lemma k3Compl_solve_of_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hall : ∀ p : V, p ∈ ({x, y, z} : Set V) ∪ {v | G.Adj x v ∧ c v = 1} ∪
      {v | G.Adj x v ∧ c v = 2} ∪ {v | G.Adj y v ∧ c v = 0} ∪
      {v | G.Adj y v ∧ c v = 2} ∪ {v | G.Adj z v ∧ c v = 0} ∪
      {v | G.Adj z v ∧ c v = 1})
    (hX1_ne : {v | G.Adj x v ∧ c v = 1}.Nonempty)
    (hX2_ne : {v | G.Adj x v ∧ c v = 2}.Nonempty)
    (hZ1_ne : {v | G.Adj z v ∧ c v = 1}.Nonempty)
    (hE_xy : ∃ u ∈ {v | G.Adj x v ∧ c v = 1}, ∃ v ∈ {v | G.Adj y v ∧ c v = 0}, G.Adj u v)
    (hE_xz : ∃ w ∈ {v | G.Adj x v ∧ c v = 2}, ∃ p ∈ {v | G.Adj z v ∧ c v = 0}, G.Adj w p) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  let X1 : Set V := {v | G.Adj x v ∧ c v = 1}
  let X2 : Set V := {v | G.Adj x v ∧ c v = 2}
  let Y0 : Set V := {v | G.Adj y v ∧ c v = 0}
  let Y2 : Set V := {v | G.Adj y v ∧ c v = 2}
  let Z0 : Set V := {v | G.Adj z v ∧ c v = 0}
  let Z1 : Set V := {v | G.Adj z v ∧ c v = 1}
  have hxy_ne : x ≠ y := fun h ↦ absurd (hx0.symm.trans (h ▸ hy1)) (by decide)
  have hxz_ne : x ≠ z := fun h ↦ absurd (hx0.symm.trans (h ▸ hz2)) (by decide)
  have hyz_ne : y ≠ z := fun h ↦ absurd (hy1.symm.trans (h ▸ hz2)) (by decide)
  have hadj_anchor_false : ∀ {a p : V}, a ∈ ({x, y, z} : Set V) →
      (p = x ∨ p = y ∨ p = z) → G.Adj a p → False := fun {a p} ha hp hap ↦ by
    rcases ha with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl
    · exact G.irrefl hap
    · exact hnxy hap
    · exact hnxz hap
    · exact hnxy hap.symm
    · exact G.irrefl hap
    · exact hnyz hap
    · exact hnxz hap.symm
    · exact hnyz hap.symm
    · exact G.irrefl hap
  have hanchor_col_ne : ∀ {a b : V}, a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
      a ≠ b → c a ≠ c b := fun {a b} ha hb hab ↦ by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [hx0, hy1]; decide
    · rw [hx0, hz2]; decide
    · rw [hy1, hx0]; decide
    · exact absurd rfl hab
    · rw [hy1, hz2]; decide
    · rw [hz2, hx0]; decide
    · rw [hz2, hy1]; decide
    · exact absurd rfl hab
  have no_two_anchors : ∀ (a b : V) {p : V},
      a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
      a ≠ b → G.Adj a p → G.Adj b p → False := fun a b {p} ha hb hab hap _ ↦
    hadj_anchor_false ha (huniq p (isCDV_fin3_of_witnesses c hap.symm ‹G.Adj b p›.symm
      (hanchor_col_ne ha hb hab))) hap
  have hno_edge : ∀ (a b : V) {p q : V},
      a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
      a ≠ b → G.Adj a p → c q = c b → G.Adj p q → False :=
    fun a b {p q} ha hb hab hap hqb hpq ↦
      hadj_anchor_false ha (huniq p (isCDV_fin3_of_witnesses c hap.symm hpq
        fun h ↦ hanchor_col_ne ha hb hab (h.trans hqb))) hap
  let C0 : Set V := {x, z} ∪ Y0 ∪ Y2
  let C1 : Set V := X1 ∪ Z0 ∪ Z1
  let col : V → Fin 3 := fun p ↦ if p ∈ C0 then 0 else if p ∈ C1 then 1 else 2
  have hx_C0 : x ∈ C0 := by simp [C0]
  have hz_C0 : z ∈ C0 := by simp [C0]
  have hy_not_C0 : y ∉ C0 := by
    simp only [C0, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨⟨⟨fun h ↦ absurd (hy1.symm.trans (h ▸ hx0)) (by decide),
      fun h ↦ absurd (hy1.symm.trans (h ▸ hz2)) (by decide)⟩, fun h ↦ G.irrefl h.1⟩,
      fun h ↦ G.irrefl h.1⟩
  have hy_not_C1 : y ∉ C1 := by
    simp only [C1, Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ hnxy h.1, fun h ↦ hnyz h.1.symm⟩, fun h ↦ hnyz h.1.symm⟩
  have hX2_not_C0 : ∀ {p}, p ∈ X2 → p ∉ C0 := fun {p} hp h ↦ by
    simp only [C0, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with ((rfl | rfl) | hY0) | hY2
    · exact G.irrefl hp.1
    · exact hnxz hp.1
    · exact absurd (hY0.2.symm.trans hp.2) (by decide)
    · exact no_two_anchors x y (by simp) (by simp) hxy_ne hp.1 hY2.1
  have hX2_not_C1 : ∀ {p}, p ∈ X2 → p ∉ C1 := fun {p} hp h ↦ by
    simp only [C1, Set.mem_union] at h
    rcases h with (h1 | h4) | h5
    · exact absurd (h1.2.symm.trans hp.2) (by decide)
    · exact absurd (h4.2.symm.trans hp.2) (by decide)
    · exact absurd (h5.2.symm.trans hp.2) (by decide)
  have hC0_nin_C1 : ∀ {p}, p ∈ C0 → p ∉ C1 := fun {p} hp0 hp1 ↦ by
    simp only [C0, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hp0
    simp only [C1, Set.mem_union] at hp1
    rcases hp0 with ((rfl | rfl) | hY0) | hY2 <;> rcases hp1 with (hX1 | hZ0) | hZ1
    · exact G.irrefl hX1.1
    · exact hnxz hZ0.1.symm
    · exact hnxz hZ1.1.symm
    · exact hnxz hX1.1
    · exact G.irrefl hZ0.1
    · exact G.irrefl hZ1.1
    · exact absurd (hY0.2.symm.trans hX1.2) (by decide)
    · exact no_two_anchors y z (by simp) (by simp) hyz_ne hY0.1 hZ0.1
    · exact absurd (hY0.2.symm.trans hZ1.2) (by decide)
    · exact absurd (hY2.2.symm.trans hX1.2) (by decide)
    · exact absurd (hY2.2.symm.trans hZ0.2) (by decide)
    · exact no_two_anchors y z (by simp) (by simp) hyz_ne hY2.1 hZ1.1
  have hC0_ind : ∀ {p q}, p ∈ C0 → q ∈ C0 → ¬ G.Adj p q := fun {p q} hp hq hpq ↦ by
    simp only [C0, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with ((hpx | hpz) | hp) | hp <;> rcases hq with ((hqx | hqz) | hq) | hq
    · subst p; subst q; exact G.irrefl hpq
    · subst p; subst q; exact hnxz hpq
    · subst p; exact c.valid hpq (hx0.trans hq.2.symm)
    · subst p; exact no_two_anchors x y (by simp) (by simp) hxy_ne hpq hq.1
    · subst p; subst q; exact hnxz hpq.symm
    · subst p; subst q; exact G.irrefl hpq
    · subst p; exact no_two_anchors z y (by simp) (by simp) hyz_ne.symm hpq hq.1
    · subst p; exact c.valid hpq (hz2.trans hq.2.symm)
    · subst q; exact c.valid hpq (hp.2.trans hx0.symm)
    · subst q; exact no_two_anchors z y (by simp) (by simp) hyz_ne.symm hpq.symm hp.1
    · exact c.valid hpq (hp.2.trans hq.2.symm)
    · exact hno_edge y z (by simp) (by simp) hyz_ne hp.1 (hq.2.trans hz2.symm) hpq
    · subst q; exact no_two_anchors x y (by simp) (by simp) hxy_ne hpq.symm hp.1
    · subst q; exact c.valid hpq (hp.2.trans hz2.symm)
    · exact hno_edge y z (by simp) (by simp) hyz_ne hq.1 (hp.2.trans hz2.symm) hpq.symm
    · exact c.valid hpq (hp.2.trans hq.2.symm)
  have hC1_ind : ∀ {p q}, p ∈ C1 → q ∈ C1 → ¬ G.Adj p q := fun {p q} hp hq hpq ↦ by
    simp only [C1, Set.mem_union] at hp hq
    rcases hp with (hp | hp) | hp <;> rcases hq with (hq | hq) | hq
    · exact c.valid hpq (hp.2.trans hq.2.symm)
    · exact hno_edge z y (by simp) (by simp) hyz_ne.symm hq.1 (hp.2.trans hy1.symm) hpq.symm
    · exact c.valid hpq (hp.2.trans hq.2.symm)
    · exact hno_edge z y (by simp) (by simp) hyz_ne.symm hp.1 (hq.2.trans hy1.symm) hpq
    · exact c.valid hpq (hp.2.trans hq.2.symm)
    · exact hno_edge z y (by simp) (by simp) hyz_ne.symm hp.1 (hq.2.trans hy1.symm) hpq
    · exact c.valid hpq (hp.2.trans hq.2.symm)
    · exact hno_edge z y (by simp) (by simp) hyz_ne.symm hq.1 (hp.2.trans hy1.symm) hpq.symm
    · exact c.valid hpq (hp.2.trans hq.2.symm)
  have hC2_ind : ∀ {p q}, p ∉ C0 → p ∉ C1 → q ∉ C0 → q ∉ C1 → ¬ G.Adj p q := by
    have sub : ∀ {p}, p ∉ C0 → p ∉ C1 → p = y ∨ p ∈ X2 := fun {p} hp0 hp1 ↦ by
      have hp_hall := hall p
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hp_hall
      rcases hp_hall with ((((((rfl | rfl | rfl) | h) | h) | h) | h) | h) | h
      · exact absurd hx_C0 hp0
      · exact Or.inl rfl
      · exact absurd hz_C0 hp0
      · exact absurd (Or.inl (Or.inl h) : p ∈ C1) hp1
      · exact Or.inr h
      · exact absurd (Or.inl (Or.inr h) : p ∈ C0) hp0
      · exact absurd (Or.inr h : p ∈ C0) hp0
      · exact absurd (Or.inl (Or.inr h) : p ∈ C1) hp1
      · exact absurd (Or.inr h : p ∈ C1) hp1
    intro p q hp0 hp1 hq0 hq1 hpq
    rcases sub hp0 hp1 with hpy | hp2 <;> rcases sub hq0 hq1 with hqy | hq2
    · subst p; subst q; exact G.irrefl hpq
    · subst p; exact no_two_anchors x y (by simp) (by simp) hxy_ne hq2.1 hpq
    · subst q; exact no_two_anchors x y (by simp) (by simp) hxy_ne hp2.1 hpq.symm
    · exact c.valid hpq (hp2.2.trans hq2.2.symm)
  let c' : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hpq heq ↦ by
    dsimp [col] at heq
    by_cases hp0 : p ∈ C0 <;> by_cases hq0 : q ∈ C0 <;> simp only [hp0, hq0, ↓reduceIte] at heq
    · exact hC0_ind hp0 hq0 hpq
    · by_cases hq1 : q ∈ C1 <;> simp only [hq1, ↓reduceIte] at heq <;> cases heq
    · by_cases hp1 : p ∈ C1 <;> simp only [hp1, ↓reduceIte] at heq <;> cases heq
    · by_cases hp1 : p ∈ C1 <;> by_cases hq1 : q ∈ C1 <;> simp only [hp1, hq1, ↓reduceIte] at heq
      · exact hC1_ind hp1 hq1 hpq
      · cases heq
      · cases heq
      · exact hC2_ind hp0 hp1 hq0 hq1 hpq
  have hc'0 : ∀ {p}, p ∈ C0 → c' p = 0 := fun {p} hp ↦ by
    change col p = 0; simp only [col, hp, ↓reduceIte]
  have hc'1 : ∀ {p}, p ∈ C1 → c' p = 1 := fun {p} hp ↦ by
    change col p = 1; have hp0 : p ∉ C0 := fun h ↦ hC0_nin_C1 h hp
    simp only [col, hp0, hp, ↓reduceIte]
  have hc'y : c' y = 2 := by
    change col y = 2; simp only [col, hy_not_C0, hy_not_C1, ↓reduceIte]
  have hc'X2 : ∀ {p}, p ∈ X2 → c' p = 2 := fun {p} hp ↦ by
    change col p = 2; simp only [col, hX2_not_C0 hp, hX2_not_C1 hp, ↓reduceIte]
  obtain ⟨u, huX1, v, hvY0, huv⟩ := hE_xy
  obtain ⟨w, hwX2, p, hpZ0, hwp⟩ := hE_xz
  have hx_cdv' : IsCDV G c' x :=
    isCDV_fin3_of_witnesses c' huX1.1 hwX2.1
      (by rw [hc'1 (Or.inl (Or.inl huX1)), hc'X2 hwX2]; decide)
  have hv_cdv' : IsCDV G c' v :=
    isCDV_fin3_of_witnesses c' huv.symm hvY0.1.symm
      (by rw [hc'1 (Or.inl (Or.inl huX1)), hc'y]; decide)
  have hp_cdv' : IsCDV G c' p :=
    isCDV_fin3_of_witnesses c' hpZ0.1.symm hwp.symm
      (by rw [hc'0 hz_C0, hc'X2 hwX2]; decide)
  have hw_cdv' : IsCDV G c' w :=
    isCDV_fin3_of_witnesses c' hwX2.1.symm hwp
      (by rw [hc'0 hx_C0, hc'1 (Or.inl (Or.inr hpZ0))]; decide)
  have hvx : v ≠ x := fun h ↦ hnxy (h ▸ hvY0.1).symm
  exact realizes_twoOneOne_of_cdvs c' 0 hvx ⟨hc'0 (Or.inl (Or.inr hvY0)), hv_cdv'⟩
    ⟨hc'0 hx_C0, hx_cdv'⟩ fun b hb ↦ by
      fin_cases b
      · exact absurd rfl hb
      · exact ⟨p, hc'1 (Or.inl (Or.inr hpZ0)), hp_cdv'⟩
      · exact ⟨w, hc'X2 hwX2, hw_cdv'⟩

/-- Case 4 of Theorem `t:chi3`: if the three unique CDVs `x, y, z` induce `\overline{K_3}`,
then `G` realizes `(2, 1, 1)`. -/
theorem chi3_case_k3_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (hx_cdv : IsCDV G c x) (hy_cdv : IsCDV G c y) (hz_cdv : IsCDV G c z)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  have hsurj : Function.Surjective c := fun i ↦ by
    fin_cases i; exacts [⟨x, hx0⟩, ⟨y, hy1⟩, ⟨z, hz2⟩]
  let X1 : Set V := {v | G.Adj x v ∧ c v = 1}
  let X2 : Set V := {v | G.Adj x v ∧ c v = 2}
  let Y0 : Set V := {v | G.Adj y v ∧ c v = 0}
  let Y2 : Set V := {v | G.Adj y v ∧ c v = 2}
  let Z0 : Set V := {v | G.Adj z v ∧ c v = 0}
  let Z1 : Set V := {v | G.Adj z v ∧ c v = 1}
  have get_wit : ∀ {a : V} {ca cb : Fin 3}, c a = ca → IsCDV G c a → cb ≠ ca →
      {v : V // G.Adj a v ∧ c v = cb} := fun {a ca cb} hca ha hne ↦ by
    have hex : ∃ v, G.Adj a v ∧ c v = cb := by
      rcases (isCDV_iff_of_surjective hsurj).mp ha cb with h | ⟨v, hav, hcv⟩
      · exact absurd (hca ▸ h) hne
      · exact ⟨v, hav, hcv⟩
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  have hX1_ne : X1.Nonempty := let ⟨v, hv⟩ := get_wit hx0 hx_cdv (by decide); ⟨v, hv⟩
  have hX2_ne : X2.Nonempty := let ⟨v, hv⟩ := get_wit hx0 hx_cdv (by decide); ⟨v, hv⟩
  have hY0_ne : Y0.Nonempty := let ⟨v, hv⟩ := get_wit hy1 hy_cdv (by decide); ⟨v, hv⟩
  have hY2_ne : Y2.Nonempty := let ⟨v, hv⟩ := get_wit hy1 hy_cdv (by decide); ⟨v, hv⟩
  have hZ0_ne : Z0.Nonempty := let ⟨v, hv⟩ := get_wit hz2 hz_cdv (by decide); ⟨v, hv⟩
  have hZ1_ne : Z1.Nonempty := let ⟨v, hv⟩ := get_wit hz2 hz_cdv (by decide); ⟨v, hv⟩
  let S : Set V := {x, y, z} ∪ X1 ∪ X2 ∪ Y0 ∪ Y2 ∪ Z0 ∪ Z1
  by_cases hout : ∃ u : V, u ∉ S
  · obtain ⟨u₀, hu₀⟩ := hout
    obtain ⟨v, hvS, u, huS, hvu⟩ := walk_boundary hconn S (a := x) (by simp [S]) hu₀
    have hu_not : u ≠ x ∧ u ≠ y ∧ u ≠ z :=
      ⟨fun h ↦ huS (by simp [S, h]), fun h ↦ huS (by simp [S, h]), fun h ↦ huS (by simp [S, h])⟩
    have hnux : ¬ G.Adj x u := fun hxu ↦ by
      have hcu : c u ≠ 0 := hx0 ▸ (c.valid hxu).symm
      obtain ⟨cu, hcu_eq⟩ : ∃ cu, c u = cu := ⟨_, rfl⟩
      fin_cases cu
      · exact hcu hcu_eq
      · exact huS (by simp [S, X1, hxu, hcu_eq])
      · exact huS (by simp [S, X2, hxu, hcu_eq])
    have hnuy : ¬ G.Adj y u := fun hyu ↦ by
      have hcu : c u ≠ 1 := hy1 ▸ (c.valid hyu).symm
      obtain ⟨cu, hcu_eq⟩ : ∃ cu, c u = cu := ⟨_, rfl⟩
      fin_cases cu
      · exact huS (by simp [S, Y0, hyu, hcu_eq])
      · exact hcu hcu_eq
      · exact huS (by simp [S, Y2, hyu, hcu_eq])
    have hnuz : ¬ G.Adj z u := fun hzu ↦ by
      have hcu : c u ≠ 2 := hz2 ▸ (c.valid hzu).symm
      obtain ⟨cu, hcu_eq⟩ : ∃ cu, c u = cu := ⟨_, rfl⟩
      fin_cases cu
      · exact huS (by simp [S, Z0, hzu, hcu_eq])
      · exact huS (by simp [S, Z1, hzu, hcu_eq])
      · exact hcu hcu_eq
    have hx_keep : ∀ b : Fin 3, b ≠ 0 → ∃ p, p ≠ u ∧ G.Adj x p ∧ c p = b := fun b hb ↦ by
      fin_cases b
      · exact absurd rfl hb
      · obtain ⟨p, hp⟩ := hX1_ne; exact ⟨p, fun h ↦ hnux (h ▸ hp.1), hp.1, hp.2⟩
      · obtain ⟨p, hp⟩ := hX2_ne; exact ⟨p, fun h ↦ hnux (h ▸ hp.1), hp.1, hp.2⟩
    have hy_keep : ∀ b : Fin 3, b ≠ 1 → ∃ p, p ≠ u ∧ G.Adj y p ∧ c p = b := fun b hb ↦ by
      fin_cases b
      · obtain ⟨p, hp⟩ := hY0_ne; exact ⟨p, fun h ↦ hnuy (h ▸ hp.1), hp.1, hp.2⟩
      · exact absurd rfl hb
      · obtain ⟨p, hp⟩ := hY2_ne; exact ⟨p, fun h ↦ hnuy (h ▸ hp.1), hp.1, hp.2⟩
    have hz_keep : ∀ b : Fin 3, b ≠ 2 → ∃ p, p ≠ u ∧ G.Adj z p ∧ c p = b := fun b hb ↦ by
      fin_cases b
      · obtain ⟨p, hp⟩ := hZ0_ne; exact ⟨p, fun h ↦ hnuz (h ▸ hp.1), hp.1, hp.2⟩
      · obtain ⟨p, hp⟩ := hZ1_ne; exact ⟨p, fun h ↦ hnuz (h ▸ hp.1), hp.1, hp.2⟩
      · exact absurd rfl hb
    have hstep {a : V} (hav : G.Adj a v) (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) (hua : u ≠ a) :
        RealizesFinSeq G (finSeq3 2 1 1) :=
      realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq hav hvu hv hu_not hua
        hx_keep hy_keep hz_keep
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
    rcases hvS with ((((((rfl | rfl | rfl) | hv1) | hv2) | hv3) | hv4) | hv5) | hv6
    · exact absurd hvu hnux
    · exact absurd hvu hnuy
    · exact absurd hvu hnuz
    · exact hstep hv1.1 ⟨fun h ↦ absurd (hv1.2.symm.trans (h ▸ hx0)) (by decide),
        fun h ↦ hnxy (h ▸ hv1.1), fun h ↦ hnxz (h ▸ hv1.1)⟩ hu_not.1
    · exact hstep hv2.1 ⟨fun h ↦ absurd (hv2.2.symm.trans (h ▸ hx0)) (by decide),
        fun h ↦ hnxy (h ▸ hv2.1), fun h ↦ hnxz (h ▸ hv2.1)⟩ hu_not.1
    · exact hstep hv3.1 ⟨fun h ↦ hnxy (h ▸ hv3.1).symm,
        fun h ↦ absurd (hv3.2.symm.trans (h ▸ hy1)) (by decide),
        fun h ↦ hnyz (h ▸ hv3.1)⟩ hu_not.2.1
    · exact hstep hv4.1 ⟨fun h ↦ hnxy (h ▸ hv4.1).symm,
        fun h ↦ absurd (hv4.2.symm.trans (h ▸ hy1)) (by decide),
        fun h ↦ hnyz (h ▸ hv4.1)⟩ hu_not.2.1
    · exact hstep hv5.1 ⟨fun h ↦ hnxz (h ▸ hv5.1).symm,
        fun h ↦ hnyz (h ▸ hv5.1).symm,
        fun h ↦ absurd (hv5.2.symm.trans (h ▸ hz2)) (by decide)⟩ hu_not.2.2
    · exact hstep hv6.1 ⟨fun h ↦ hnxz (h ▸ hv6.1).symm,
        fun h ↦ hnyz (h ▸ hv6.1).symm,
        fun h ↦ absurd (hv6.2.symm.trans (h ▸ hz2)) (by decide)⟩ hu_not.2.2
  · push Not at hout
    have hcomp :
        ((∃ u ∈ X1, ∃ v ∈ Y0, G.Adj u v) ∧ (∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p)) ∨
        ((∃ u ∈ X1, ∃ v ∈ Y0, G.Adj u v) ∧ (∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s)) ∨
        ((∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p) ∧ (∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s)) := by
      let Cx : Set V := {x} ∪ X1 ∪ X2
      let Cy : Set V := {y} ∪ Y0 ∪ Y2
      let Cz : Set V := {z} ∪ Z0 ∪ Z1
      have hbad : ∀ (a b : V) {p : V}, a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
          a ≠ b → G.Adj a p → G.Adj b p → False := fun a b {p} ha hb hab hap hbp ↦ by
        have hcab : c a ≠ c b := by
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · rw [hx0, hy1]; decide
          · rw [hx0, hz2]; decide
          · rw [hy1, hx0]; decide
          · exact absurd rfl hab
          · rw [hy1, hz2]; decide
          · rw [hz2, hx0]; decide
          · rw [hz2, hy1]; decide
          · exact absurd rfl hab
        have hmem := huniq p (isCDV_fin3_of_witnesses c hap.symm hbp.symm hcab)
        rcases ha with rfl | rfl | rfl <;> rcases hmem with rfl | rfl | rfl
        · exact G.irrefl hap
        · exact hnxy hap
        · exact hnxz hap
        · exact hnxy hap.symm
        · exact G.irrefl hap
        · exact hnyz hap
        · exact hnxz hap.symm
        · exact hnyz hap.symm
        · exact G.irrefl hap
      have hcross_x : ¬ (∃ u ∈ X1, ∃ v ∈ Y0, G.Adj u v) →
          ¬ (∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p) → False := fun hno1 hno2 ↦ by
        have hy_nin : y ∉ Cx := fun h ↦ by
          rcases h with (rfl | h1) | h2
          · exact absurd (hx0.symm.trans hy1) (by decide)
          · exact hnxy h1.1
          · exact absurd (h2.2.symm.trans hy1) (by decide)
        obtain ⟨a, ha, b, hb, hab⟩ := walk_boundary hconn Cx (a := x) (by simp [Cx]) hy_nin
        have hb_cases : b ∈ Y0 ∨ b ∈ Y2 ∨ b ∈ Z0 ∨ b ∈ Z1 ∨ b = y ∨ b = z := by
          have hbS := hout b
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hbS
          rcases hbS with ((((((rfl | rfl | rfl) | h1) | h2) | h3) | h4) | h5) | h6
          · exact absurd (by simp [Cx]) hb
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd (by simp [Cx, h1]) hb
          · exact absurd (by simp [Cx, h2]) hb
          · exact Or.inl h3
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inl h5))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        rcases ha with (ha0 | ha1) | ha2 <;>
          rcases hb_cases with hb3 | hb4 | hb5 | hb6 | hby | hbz
        · subst a; exact c.valid hab (hx0.trans hb3.2.symm)
        · subst a; exact hbad x y (by simp) (by simp)
            (fun h ↦ absurd (hx0.symm.trans (h ▸ hy1)) (by decide)) hab hb4.1
        · subst a; exact c.valid hab (hx0.trans hb5.2.symm)
        · subst a; exact hbad x z (by simp) (by simp)
            (fun h ↦ absurd (hx0.symm.trans (h ▸ hz2)) (by decide)) hab hb6.1
        · subst a; subst b; exact hnxy hab
        · subst a; subst b; exact hnxz hab
        · exact hno1 ⟨a, ha1, b, hb3, hab⟩
        · rcases huniq a (isCDV_fin3_of_witnesses c ha1.1.symm hab (by rw [hx0, hb4.2]; decide))
            with rfl | rfl | rfl
          · exact G.irrefl ha1.1
          · exact hnxy ha1.1
          · exact absurd (ha1.2.symm.trans hz2) (by decide)
        · rcases huniq b (isCDV_fin3_of_witnesses c hb5.1.symm hab.symm
            (by rw [hz2, ha1.2]; decide)) with rfl | rfl | rfl
          · exact hnxz hb5.1.symm
          · exact absurd (hb5.2.symm.trans hy1) (by decide)
          · exact G.irrefl hb5.1
        · exact c.valid hab (ha1.2.trans hb6.2.symm)
        · subst b; exact c.valid hab (ha1.2.trans hy1.symm)
        · subst b; exact hbad x z (by simp) (by simp)
            (fun h ↦ absurd (hx0.symm.trans (h ▸ hz2)) (by decide)) ha1.1 hab.symm
        · rcases huniq b (isCDV_fin3_of_witnesses c hb3.1.symm hab.symm
            (by rw [hy1, ha2.2]; decide)) with rfl | rfl | rfl
          · exact hnxy hb3.1.symm
          · exact G.irrefl hb3.1
          · exact absurd (hb3.2.symm.trans hz2) (by decide)
        · exact c.valid hab (ha2.2.trans hb4.2.symm)
        · exact hno2 ⟨a, ha2, b, hb5, hab⟩
        · rcases huniq a (isCDV_fin3_of_witnesses c ha2.1.symm hab (by rw [hx0, hb6.2]; decide))
            with rfl | rfl | rfl
          · exact G.irrefl ha2.1
          · exact hnxy ha2.1
          · exact hnxz ha2.1
        · subst b; exact hbad x y (by simp) (by simp)
            (fun h ↦ absurd (hx0.symm.trans (h ▸ hy1)) (by decide)) ha2.1 hab.symm
        · subst b; exact c.valid hab (ha2.2.trans hz2.symm)
      have hcross_y : ¬ (∃ u ∈ X1, ∃ v ∈ Y0, G.Adj u v) →
          ¬ (∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s) → False := fun hno1 hno2 ↦ by
        have hx_nin : x ∉ Cy := fun h ↦ by
          rcases h with (rfl | h1) | h2
          · exact absurd (hy1.symm.trans hx0) (by decide)
          · exact hnxy h1.1.symm
          · exact hnxy h2.1.symm
        obtain ⟨a, ha, b, hb, hab⟩ := walk_boundary hconn Cy (a := y) (by simp [Cy]) hx_nin
        have hb_cases : b ∈ X1 ∨ b ∈ X2 ∨ b ∈ Z0 ∨ b ∈ Z1 ∨ b = x ∨ b = z := by
          have hbS := hout b
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hbS
          rcases hbS with ((((((rfl | rfl | rfl) | h1) | h2) | h3) | h4) | h5) | h6
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact absurd (by simp [Cy]) hb
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact absurd (by simp [Cy, h3]) hb
          · exact absurd (by simp [Cy, h4]) hb
          · exact Or.inr (Or.inr (Or.inl h5))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        rcases ha with (ha0 | ha1) | ha2 <;>
          rcases hb_cases with hb1 | hb2 | hb5 | hb6 | hbx | hbz
        · subst a; exact c.valid hab (hy1.trans hb1.2.symm)
        · subst a; exact hbad y x (by simp) (by simp)
            (fun h ↦ absurd (hy1.symm.trans (h ▸ hx0)) (by decide)) hab hb2.1
        · subst a; exact hbad y z (by simp) (by simp)
            (fun h ↦ absurd (hy1.symm.trans (h ▸ hz2)) (by decide)) hab hb5.1
        · subst a; exact c.valid hab (hy1.trans hb6.2.symm)
        · subst a; subst b; exact hnxy hab.symm
        · subst a; subst b; exact hnyz hab
        · exact hno1 ⟨b, hb1, a, ha1, hab.symm⟩
        · rcases huniq a (isCDV_fin3_of_witnesses c ha1.1.symm hab (by rw [hy1, hb2.2]; decide))
            with rfl | rfl | rfl
          · exact hnxy ha1.1.symm
          · exact G.irrefl ha1.1
          · exact hnyz ha1.1
        · exact c.valid hab (ha1.2.trans hb5.2.symm)
        · rcases huniq b (isCDV_fin3_of_witnesses c hb6.1.symm hab.symm
            (by rw [hz2, ha1.2]; decide)) with rfl | rfl | rfl
          · exact absurd (hb6.2.symm.trans hx0) (by decide)
          · exact hnyz hb6.1.symm
          · exact G.irrefl hb6.1
        · subst b; exact c.valid hab (ha1.2.trans hx0.symm)
        · subst b; exact hbad y z (by simp) (by simp)
            (fun h ↦ absurd (hy1.symm.trans (h ▸ hz2)) (by decide)) ha1.1 hab.symm
        · rcases huniq b (isCDV_fin3_of_witnesses c hb1.1.symm hab.symm
            (by rw [hx0, ha2.2]; decide)) with rfl | rfl | rfl
          · exact G.irrefl hb1.1
          · exact hnxy hb1.1
          · exact absurd (hb1.2.symm.trans hz2) (by decide)
        · exact c.valid hab (ha2.2.trans hb2.2.symm)
        · rcases huniq a (isCDV_fin3_of_witnesses c ha2.1.symm hab (by rw [hy1, hb5.2]; decide))
            with rfl | rfl | rfl
          · exact hnxy ha2.1.symm
          · exact G.irrefl ha2.1
          · exact hnyz ha2.1
        · exact hno2 ⟨a, ha2, b, hb6, hab⟩
        · subst b; exact hbad y x (by simp) (by simp)
            (fun h ↦ absurd (hy1.symm.trans (h ▸ hx0)) (by decide)) ha2.1 hab.symm
        · subst b; exact c.valid hab (ha2.2.trans hz2.symm)
      have hcross_z : ¬ (∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p) →
          ¬ (∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s) → False := fun hno1 hno2 ↦ by
        have hx_nin : x ∉ Cz := fun h ↦ by
          rcases h with (rfl | h1) | h2
          · exact absurd (hz2.symm.trans hx0) (by decide)
          · exact hnxz h1.1.symm
          · exact hnxz h2.1.symm
        obtain ⟨a, ha, b, hb, hab⟩ := walk_boundary hconn Cz (a := z) (by simp [Cz]) hx_nin
        have hb_cases : b ∈ X1 ∨ b ∈ X2 ∨ b ∈ Y0 ∨ b ∈ Y2 ∨ b = x ∨ b = y := by
          have hbS := hout b
          simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hbS
          rcases hbS with ((((((rfl | rfl | rfl) | h1) | h2) | h3) | h4) | h5) | h6
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd (by simp [Cz]) hb
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · exact absurd (by simp [Cz, h5]) hb
          · exact absurd (by simp [Cz, h6]) hb
        rcases ha with (ha0 | ha1) | ha2 <;>
          rcases hb_cases with hb1 | hb2 | hb3 | hb4 | hbx | hby
        · subst a; exact hbad z x (by simp) (by simp)
            (fun h ↦ absurd (hz2.symm.trans (h ▸ hx0)) (by decide)) hab hb1.1
        · subst a; exact c.valid hab (hz2.trans hb2.2.symm)
        · subst a; exact hbad z y (by simp) (by simp)
            (fun h ↦ absurd (hz2.symm.trans (h ▸ hy1)) (by decide)) hab hb3.1
        · subst a; exact c.valid hab (hz2.trans hb4.2.symm)
        · subst a; subst b; exact hnxz hab.symm
        · subst a; subst b; exact hnyz hab.symm
        · rcases huniq a (isCDV_fin3_of_witnesses c ha1.1.symm hab (by rw [hz2, hb1.2]; decide))
            with rfl | rfl | rfl
          · exact hnxz ha1.1.symm
          · exact hnyz ha1.1.symm
          · exact G.irrefl ha1.1
        · exact hno1 ⟨b, hb2, a, ha1, hab.symm⟩
        · exact c.valid hab (ha1.2.trans hb3.2.symm)
        · rcases huniq b (isCDV_fin3_of_witnesses c hb4.1.symm hab.symm
            (by rw [hy1, ha1.2]; decide)) with rfl | rfl | rfl
          · exact hnxy hb4.1.symm
          · exact G.irrefl hb4.1
          · exact hnyz hb4.1
        · subst b; exact c.valid hab (ha1.2.trans hx0.symm)
        · subst b; exact hbad z y (by simp) (by simp)
            (fun h ↦ absurd (hz2.symm.trans (h ▸ hy1)) (by decide)) ha1.1 hab.symm
        · exact c.valid hab (ha2.2.trans hb1.2.symm)
        · rcases huniq b (isCDV_fin3_of_witnesses c hb2.1.symm hab.symm
            (by rw [hx0, ha2.2]; decide)) with rfl | rfl | rfl
          · exact G.irrefl hb2.1
          · exact absurd (hb2.2.symm.trans hy1) (by decide)
          · exact hnxz hb2.1
        · rcases huniq a (isCDV_fin3_of_witnesses c ha2.1.symm hab
            (by rw [hz2, hb3.2]; decide)) with rfl | rfl | rfl
          · exact hnxz ha2.1.symm
          · exact hnyz ha2.1.symm
          · exact G.irrefl ha2.1
        · exact hno2 ⟨b, hb4, a, ha2, hab.symm⟩
        · subst b; exact hbad z x (by simp) (by simp)
            (fun h ↦ absurd (hz2.symm.trans (h ▸ hx0)) (by decide)) ha2.1 hab.symm
        · subst b; exact c.valid hab (ha2.2.trans hy1.symm)
      by_cases h1 : ∃ u ∈ X1, ∃ v ∈ Y0, G.Adj u v
      · by_cases h2 : ∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p
        · exact Or.inl ⟨h1, h2⟩
        · by_cases h3 : ∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s
          · exact Or.inr (Or.inl ⟨h1, h3⟩)
          · exact (hcross_z h2 h3).elim
      · by_cases h2 : ∃ w ∈ X2, ∃ p ∈ Z0, G.Adj w p
        · by_cases h3 : ∃ r ∈ Y2, ∃ s ∈ Z1, G.Adj r s
          · exact Or.inr (Or.inr ⟨h2, h3⟩)
          · exact (hcross_y h1 h3).elim
        · exact (hcross_x h1 h2).elim
    rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact k3Compl_solve_of_edges c hx0 hy1 hz2 huniq hnxy hnxz hnyz hout
        hX1_ne hX2_ne hZ1_ne h1 h2
    · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let c' := G.recolorOfEquiv e c
      have huniq' : ∀ w, IsCDV G c' w → w = y ∨ w = x ∨ w = z := fun w hw ↦ by
        rcases huniq w ((isCDV_recolorOfEquiv e).mp hw) with rfl | rfl | rfl <;> tauto
      have hy0' : c' y = 0 := by dsimp [c', e]; rw [hy1]; decide
      have hx1' : c' x = 1 := by dsimp [c', e]; rw [hx0]; decide
      have hz2' : c' z = 2 := by dsimp [c', e]; rw [hz2]; decide
      have hall' : ∀ p : V, p ∈ ({y, x, z} : Set V) ∪ {v | G.Adj y v ∧ c' v = 1} ∪
          {v | G.Adj y v ∧ c' v = 2} ∪ {v | G.Adj x v ∧ c' v = 0} ∪
          {v | G.Adj x v ∧ c' v = 2} ∪ {v | G.Adj z v ∧ c' v = 0} ∪
          {v | G.Adj z v ∧ c' v = 1} := fun p ↦ by
        have hp_c' : (c' p = 0 ↔ c p = 1) ∧ (c' p = 1 ↔ c p = 0) ∧ (c' p = 2 ↔ c p = 2) := by
          change (Equiv.swap (0 : Fin 3) 1 (c p) = 0 ↔ c p = 1) ∧
            (Equiv.swap (0 : Fin 3) 1 (c p) = 1 ↔ c p = 0) ∧
            (Equiv.swap (0 : Fin 3) 1 (c p) = 2 ↔ c p = 2)
          obtain ⟨cp, hcp⟩ : ∃ cp, c p = cp := ⟨_, rfl⟩
          rw [hcp]
          fin_cases cp <;> decide
        have hpS := hout p
        simp only [S, X1, X2, Y0, Y2, Z0, Z1, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hpS
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, hp_c']
        rcases hpS with ((((((rfl | rfl | rfl) | h) | h) | h) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hY0' : {v | G.Adj y v ∧ c' v = 1}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hY0_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hY2' : {v | G.Adj y v ∧ c' v = 2}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hY2_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hZ0' : {v | G.Adj z v ∧ c' v = 1}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hZ0_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hE_yx' : ∃ u ∈ {v | G.Adj y v ∧ c' v = 1}, ∃ v ∈ {v | G.Adj x v ∧ c' v = 0},
          G.Adj u v := by
        obtain ⟨u, hu, v, hv, huv⟩ := h1
        exact ⟨v, ⟨hv.1, by dsimp [c', e]; rw [hv.2]; decide⟩,
          u, ⟨hu.1, by dsimp [c', e]; rw [hu.2]; decide⟩, huv.symm⟩
      have hE_yz' : ∃ w ∈ {v | G.Adj y v ∧ c' v = 2}, ∃ p ∈ {v | G.Adj z v ∧ c' v = 0},
          G.Adj w p := by
        obtain ⟨r, hr, s, hs, hrs⟩ := h3
        exact ⟨r, ⟨hr.1, by dsimp [c', e]; rw [hr.2]; decide⟩,
          s, ⟨hs.1, by dsimp [c', e]; rw [hs.2]; decide⟩, hrs⟩
      exact k3Compl_solve_of_edges c' hy0' hx1' hz2' huniq'
        (fun h ↦ hnxy h.symm) hnyz hnxz hall' hY0' hY2' hZ0' hE_yx' hE_yz'
    · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let c' := G.recolorOfEquiv e c
      have huniq' : ∀ w, IsCDV G c' w → w = z ∨ w = y ∨ w = x := fun w hw ↦ by
        rcases huniq w ((isCDV_recolorOfEquiv e).mp hw) with rfl | rfl | rfl <;> tauto
      have hz0' : c' z = 0 := by dsimp [c', e]; rw [hz2]; decide
      have hy1' : c' y = 1 := by dsimp [c', e]; rw [hy1]; decide
      have hx2' : c' x = 2 := by dsimp [c', e]; rw [hx0]; decide
      have hall' : ∀ p : V, p ∈ ({z, y, x} : Set V) ∪ {v | G.Adj z v ∧ c' v = 1} ∪
          {v | G.Adj z v ∧ c' v = 2} ∪ {v | G.Adj y v ∧ c' v = 0} ∪
          {v | G.Adj y v ∧ c' v = 2} ∪ {v | G.Adj x v ∧ c' v = 0} ∪
          {v | G.Adj x v ∧ c' v = 1} := fun p ↦ by
        have hp_c' : (c' p = 0 ↔ c p = 2) ∧ (c' p = 1 ↔ c p = 1) ∧ (c' p = 2 ↔ c p = 0) := by
          change (Equiv.swap (0 : Fin 3) 2 (c p) = 0 ↔ c p = 2) ∧
            (Equiv.swap (0 : Fin 3) 2 (c p) = 1 ↔ c p = 1) ∧
            (Equiv.swap (0 : Fin 3) 2 (c p) = 2 ↔ c p = 0)
          obtain ⟨cp, hcp⟩ : ∃ cp, c p = cp := ⟨_, rfl⟩
          rw [hcp]
          fin_cases cp <;> decide
        have hpS := hout p
        simp only [S, X1, X2, Y0, Y2, Z0, Z1, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hpS
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, hp_c']
        rcases hpS with ((((((rfl | rfl | rfl) | h) | h) | h) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      have hZ1' : {v | G.Adj z v ∧ c' v = 1}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hZ1_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hZ0' : {v | G.Adj z v ∧ c' v = 2}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hZ0_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hX1' : {v | G.Adj x v ∧ c' v = 1}.Nonempty := by
        obtain ⟨v, hv1, hv2⟩ := hX1_ne
        exact ⟨v, hv1, by dsimp [c', e]; rw [hv2]; decide⟩
      have hE_zy' : ∃ u ∈ {v | G.Adj z v ∧ c' v = 1}, ∃ v ∈ {v | G.Adj y v ∧ c' v = 0},
          G.Adj u v := by
        obtain ⟨r, hr, s, hs, hrs⟩ := h3
        exact ⟨s, ⟨hs.1, by dsimp [c', e]; rw [hs.2]; decide⟩,
          r, ⟨hr.1, by dsimp [c', e]; rw [hr.2]; decide⟩, hrs.symm⟩
      have hE_zx' : ∃ w ∈ {v | G.Adj z v ∧ c' v = 2}, ∃ p ∈ {v | G.Adj x v ∧ c' v = 0},
          G.Adj w p := by
        obtain ⟨w, hw, p, hp, hwp⟩ := h2
        exact ⟨p, ⟨hp.1, by dsimp [c', e]; rw [hp.2]; decide⟩,
          w, ⟨hw.1, by dsimp [c', e]; rw [hw.2]; decide⟩, hwp.symm⟩
      exact k3Compl_solve_of_edges c' hz0' hy1' hx2' huniq'
        (fun h ↦ hnyz h.symm) (fun h ↦ hnxz h.symm) (fun h ↦ hnxy h.symm)
        hall' hZ1' hZ0' hX1' hE_zy' hE_zx'

end CaseK3Compl

end Papers.arxiv_2609_08484
