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

import Mathlib.Tactic.FinCases

/-!
# Case Analysis for Connected 3-Chromatic Graphs Realizing `(2, 1^∞)`

Formalizes the shared recoloring helpers and Case `2` (`P_3`) for the characterization of
connected `3`-chromatic graphs realizing `(2, 1^∞)`.

## Main declarations

- `fin3Other`, `isCDV_fin3_of_witnesses`, `realizes_twoOneOne_of_cdvs`,
  `realizes_twoOneOne_of_fourth_cdv`, `realizes_twoOneOne_of_recolor_step`.
- `chi3_case_p3`: Case `2` (`P_3`), producing either `(2, 1, 1)` or an isomorphism to `C_5`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 6
  (`\label{s:oneAdd}`, lines 801–870): induced-subgraph Case `2` in the proof of Theorem
  `\label{t:chi3}`.
-/

public section

namespace Papers.arxiv_2609_08484

open SimpleGraph

/-! ### 1. Shared Recoloring and Graph Helpers -/

section Helpers

/-- Complementary color in `Fin 3` distinct from `a` and `b` when `a ≠ b`. -/
def fin3Other (a b : Fin 3) : Fin 3 := -(a + b)

lemma fin3Other_def (a b : Fin 3) : fin3Other a b = -(a + b) := by rfl

@[simp, grind =]
lemma fin3Other_apply (a b : Fin 3) : fin3Other a b = -(a + b) := by rfl

lemma fin3Other_ne_left {a b : Fin 3} (hab : a ≠ b) : fin3Other a b ≠ a := by
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

lemma fin3Other_ne_right {a b : Fin 3} (hab : a ≠ b) : fin3Other a b ≠ b := by
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

lemma fin3_eq_of_ne {a b d : Fin 3} (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    d = fin3Other a b := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> revert hab hda hdb <;> decide

/-- Witnessing CDV status in a `Fin 3`-coloring via two neighbors of distinct colors. -/
lemma isCDV_fin3_of_witnesses {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    {w w₁ w₂ : V} (h₁ : G.Adj w w₁) (h₂ : G.Adj w w₂) (hne : c w₁ ≠ c w₂) : IsCDV G c w := by
  rw [isCDV_iff]
  intro a _
  by_cases ha : a = c w
  · exact Or.inl ha
  · by_cases ha1 : a = c w₁
    · exact Or.inr ⟨w₁, h₁, ha1.symm⟩
    · exact Or.inr ⟨w₂, h₂,
        ((fin3_eq_of_ne (c.valid h₁) ha ha1).trans
          (fin3_eq_of_ne (c.valid h₁) (c.valid h₂).symm hne.symm).symm).symm⟩

private noncomputable def recolorSingle {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (u : V) (d : Fin 3) (hno : ∀ w, G.Adj u w → c w ≠ d) : G.Coloring (Fin 3) := by
  classical
  refine Coloring.mk (fun p ↦ if p = u then d else c p) fun {p q} hadj heq ↦ ?_
  by_cases hp : p = u <;> by_cases hq : q = u <;> simp only [hp, hq, ↓reduceIte] at heq
  · exact G.irrefl (hp ▸ hq ▸ hadj)
  · exact hno q (hp ▸ hadj) heq.symm
  · exact hno p (hq ▸ hadj.symm) heq
  · exact c.valid hadj heq

private lemma recolorSingle_self {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (u : V) (d : Fin 3) (hno : ∀ w, G.Adj u w → c w ≠ d) :
    recolorSingle c u d hno u = d := by
  classical
  change (if u = u then d else c u) = d
  simp

private lemma recolorSingle_ne {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    (u : V) (d : Fin 3) (hno : ∀ w, G.Adj u w → c w ≠ d) {p : V} (hp : p ≠ u) :
    recolorSingle c u d hno p = c p := by
  classical
  change (if p = u then d else c p) = c p
  simp [hp]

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

private lemma walk_mem_notMem_trichotomy {V : Type*} {G : SimpleGraph V} (A : Set V) :
    ∀ (n : ℕ) {s t : V} (wk : G.Walk s t), wk.length ≤ n → s ∈ A → t ∉ A →
      (∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃) ∨
        (∃ w₁ ∈ A, G.Adj t w₁)
  | 0, _, _, wk, hlen, hs, ht => by
    cases wk with
    | nil => exact absurd hs ht
    | cons _ _ => simp at hlen
  | n + 1, s, t, wk, hlen, hs, ht => by
    cases wk with
    | nil => exact absurd hs ht
    | cons hadj wk' =>
      rename_i m
      simp only [Walk.length_cons] at hlen
      by_cases hm : m ∈ A
      · exact walk_mem_notMem_trichotomy A n wk' (by omega) hm ht
      · cases wk' with
        | nil => exact Or.inr ⟨s, hs, hadj.symm⟩
        | cons hadj₂ wk'' =>
          rename_i p
          simp only [Walk.length_cons] at hlen
          by_cases hp : p ∈ A
          · exact walk_mem_notMem_trichotomy A n wk'' (by omega) hp ht
          · exact Or.inl ⟨s, hs, m, hm, p, hp, hadj, hadj₂⟩

private lemma exists_adj_in_set_of_no_two_step {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (A : Set V) {a₀ : V} (ha₀ : a₀ ∈ A)
    (hno : ¬ ∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃) :
    ∀ q ∉ A, ∃ a ∈ A, G.Adj q a := fun q hq ↦ by
  obtain ⟨wk⟩ := hconn a₀ q
  exact (walk_mem_notMem_trichotomy A wk.length wk le_rfl ha₀ hq).resolve_left hno

/-- Upgrading a `Fin 3`-coloring with two CDVs in color `a` and one in each other color to
`RealizesFinSeq G (finSeq3 2 1 1)`. -/
lemma realizes_twoOneOne_of_cdvs {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (a : Fin 3) {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hu₁ : c u₁ = a ∧ IsCDV G c u₁) (hu₂ : c u₂ = a ∧ IsCDV G c u₂)
    (hother : ∀ b : Fin 3, b ≠ a → ∃ w : V, c w = b ∧ IsCDV G c w) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap a 0
  let c' : G.Coloring (Fin 3) := G.recolorOfEquiv e c
  refine realizesFinSeq_iff.mpr ⟨c', coloringRealizes_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · change finSeq3 2 1 1 0 ≤ cdvCount G c' 0
    rw [finSeq3_zero, cdvCount_def]
    have hsub : ({u₁, u₂} : Set V) ⊆ {v : V | c' v = 0 ∧ IsCDV G c' v} := by
      rintro v (rfl | rfl)
      · exact ⟨by simp [c', e, SimpleGraph.coe_recolorOfEquiv, hu₁.1],
          (isCDV_recolorOfEquiv e).mpr hu₁.2⟩
      · exact ⟨by simp [c', e, SimpleGraph.coe_recolorOfEquiv, hu₂.1],
          (isCDV_recolorOfEquiv e).mpr hu₂.2⟩
    exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  · change finSeq3 2 1 1 1 ≤ cdvCount G c' 1
    rw [finSeq3_one, cdvCount_def]
    have hne1 : e.symm 1 ≠ a := fun h ↦ by
      have : (1 : Fin 3) = e a := by rw [← h]; simp
      simp [e] at this
    obtain ⟨w, hw, hwcdv⟩ := hother (e.symm 1) hne1
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨w, by simp [c', SimpleGraph.coe_recolorOfEquiv, hw], (isCDV_recolorOfEquiv e).mpr hwcdv⟩)
  · change finSeq3 2 1 1 2 ≤ cdvCount G c' 2
    rw [finSeq3_two, cdvCount_def]
    have hne2 : e.symm 2 ≠ a := fun h ↦ by
      have : (2 : Fin 3) = e a := by rw [← h]; simp
      simp [e] at this
    obtain ⟨w, hw, hwcdv⟩ := hother (e.symm 2) hne2
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨w, by simp [c', SimpleGraph.coe_recolorOfEquiv, hw], (isCDV_recolorOfEquiv e).mpr hwcdv⟩)

/-- Upgrading a `Fin 3`-coloring with CDVs `x, y, z` of colors `0, 1, 2` and a fourth CDV `w`. -/
lemma realizes_twoOneOne_of_fourth_cdv {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {x y z w : V} (hx : c x = 0 ∧ IsCDV G c x)
    (hy : c y = 1 ∧ IsCDV G c y) (hz : c z = 2 ∧ IsCDV G c z)
    (hw : w ≠ x ∧ w ≠ y ∧ w ≠ z) (hwcdv : IsCDV G c w) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  let f : Fin 3 → V := fun | 0 => x | 1 => y | 2 => z
  have hf : ∀ b : Fin 3, c (f b) = b ∧ IsCDV G c (f b) := fun b ↦ by
    fin_cases b <;> [exact hx; exact hy; exact hz]
  have hne : w ≠ f (c w) := by
    obtain ⟨cw, hcw⟩ : ∃ cw, c w = cw := ⟨_, rfl⟩
    rw [hcw]
    fin_cases cw <;> simp [f, hw]
  exact realizes_twoOneOne_of_cdvs c (c w) hne ⟨rfl, hwcdv⟩ (hf (c w)) fun b _ ↦ ⟨f b, hf b⟩

private lemma isCDV_recolor_of_witnesses_ne {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) (u : V) (d : Fin 3) (hno : ∀ p, G.Adj u p → c p ≠ d)
    {w : V} (hwu : w ≠ u) (hkeep : ∀ a : Fin 3, a ≠ c w → ∃ p, p ≠ u ∧ G.Adj w p ∧ c p = a) :
    IsCDV G (recolorSingle c u d hno) w := by
  rw [isCDV_iff]
  intro a _
  by_cases ha : a = recolorSingle c u d hno w
  · exact Or.inl ha
  · have haw : a ≠ c w := by rwa [recolorSingle_ne c u d hno hwu] at ha
    obtain ⟨p, hpu, hadj, hp⟩ := hkeep a haw
    exact Or.inr ⟨p, hadj, (recolorSingle_ne c u d hno hpu).trans hp⟩

/-- Shared single-vertex recoloring step: recoloring `u` turns `v` into a fourth CDV while keeping
`x, y, z` as CDVs. -/
lemma realizes_twoOneOne_of_recolor_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {x y z : V} (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    {a v u : V} (hav : G.Adj a v) (hvu : G.Adj v u)
    (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) (hu : u ≠ x ∧ u ≠ y ∧ u ≠ z) (hua : u ≠ a)
    (hx_keep : ∀ b : Fin 3, b ≠ 0 → ∃ p, p ≠ u ∧ G.Adj x p ∧ c p = b)
    (hy_keep : ∀ b : Fin 3, b ≠ 1 → ∃ p, p ≠ u ∧ G.Adj y p ∧ c p = b)
    (hz_keep : ∀ b : Fin 3, b ≠ 2 → ∃ p, p ≠ u ∧ G.Adj z p ∧ c p = b) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  have hca_ne_cv : c a ≠ c v := c.valid hav
  let d : Fin 3 := fin3Other (c a) (c v)
  have hda : d ≠ c a := fin3Other_ne_left hca_ne_cv
  have hdv : d ≠ c v := fin3Other_ne_right hca_ne_cv
  have hv_no_d : ∀ p, G.Adj v p → c p ≠ d := fun p hadj hp ↦ by
    have hcdv := isCDV_fin3_of_witnesses c hav.symm hadj (by rw [hp]; exact hda.symm)
    rcases huniq v hcdv with rfl | rfl | rfl <;> simp at hv
  have hca_eq : c a = fin3Other d (c v) := fin3_eq_of_ne hdv hda.symm hca_ne_cv
  have hcu : c u = c a :=
    (fin3_eq_of_ne hdv (hv_no_d u hvu) (c.valid hvu).symm).trans hca_eq.symm
  have hu_no_d : ∀ p, G.Adj u p → c p ≠ d := fun p hadj hp ↦ by
    have hcdv := isCDV_fin3_of_witnesses c hvu.symm hadj (by rw [hp]; exact hdv.symm)
    rcases huniq u hcdv with rfl | rfl | rfl <;> simp at hu
  let c' := recolorSingle c u d hu_no_d
  have hcx' : c' x = 0 := (recolorSingle_ne c u d hu_no_d hu.1.symm).trans hx0
  have hcy' : c' y = 1 := (recolorSingle_ne c u d hu_no_d hu.2.1.symm).trans hy1
  have hcz' : c' z = 2 := (recolorSingle_ne c u d hu_no_d hu.2.2.symm).trans hz2
  have hx_cdv' :=
    isCDV_recolor_of_witnesses_ne c u d hu_no_d hu.1.symm (by simpa [hx0] using hx_keep)
  have hy_cdv' :=
    isCDV_recolor_of_witnesses_ne c u d hu_no_d hu.2.1.symm (by simpa [hy1] using hy_keep)
  have hz_cdv' :=
    isCDV_recolor_of_witnesses_ne c u d hu_no_d hu.2.2.symm (by simpa [hz2] using hz_keep)
  have hv_cdv' : IsCDV G c' v := by
    have hca' : c' a = c a := recolorSingle_ne c u d hu_no_d hua.symm
    have hcu' : c' u = d := recolorSingle_self c u d hu_no_d
    exact isCDV_fin3_of_witnesses c' hav.symm hvu (by rw [hca', hcu']; exact hda.symm)
  exact realizes_twoOneOne_of_fourth_cdv c' ⟨hcx', hx_cdv'⟩ ⟨hcy', hy_cdv'⟩ ⟨hcz', hz_cdv'⟩
    hv hv_cdv'

private lemma chromaticNumber_le_two_false {V : Type*} {G : SimpleGraph V}
    (hchi : G.chromaticNumber = 3) (c : G.Coloring (Fin 2)) : False := by
  have hle : G.chromaticNumber ≤ 2 := Colorable.chromaticNumber_le ⟨c⟩
  rw [hchi] at hle
  exact absurd hle (by decide)

end Helpers

/-! ### 2. Case 2: Induced `P_3` -/

section CaseP3

private lemma cycle5_adj_iff_fin5 {V : Type*} {G : SimpleGraph V} (f : Fin 5 → V)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3))
    (h34 : G.Adj (f 3) (f 4)) (h40 : G.Adj (f 4) (f 0))
    (h02 : ¬ G.Adj (f 0) (f 2)) (h03 : ¬ G.Adj (f 0) (f 3))
    (h13 : ¬ G.Adj (f 1) (f 3)) (h14 : ¬ G.Adj (f 1) (f 4))
    (h24 : ¬ G.Adj (f 2) (f 4)) :
    ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact ⟨fun h ↦ absurd h G.irrefl, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ h01.symm⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ h12.symm⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ h23.symm⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h34⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ h34.symm⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h40⟩ | exact ⟨fun _ ↦ by decide, fun _ ↦ h40.symm⟩
    | exact ⟨fun h ↦ absurd h h02, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h.symm h02, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h h03, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h.symm h03, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h h13, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h.symm h13, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h h14, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h.symm h14, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h h24, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ absurd h.symm h24, fun h ↦ absurd h (by decide)⟩

private lemma p3_a2_xv_recolor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring (Fin 3)) {u x y z v w : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2) (hu2 : c u = 2) (hv0 : c v = 0)
    (huniq : ∀ p, IsCDV G c p → p = x ∨ p = y ∨ p = z)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzv : G.Adj z v) (hvu : G.Adj v u)
    (hnxz : ¬ G.Adj x z) (hnuy : ¬ G.Adj u y) (hnvy : ¬ G.Adj v y)
    (hnuz : ¬ G.Adj u z) (hnxv : ¬ G.Adj x v)
    (hwA : w ∉ ({u, x, y, z, v} : Set V)) (hxw : G.Adj x w) (hvw : G.Adj v w)
    (hno_a1 : ¬ ∃ w₁ ∈ ({u, x, y, z, v} : Set V),
      ∃ w₂ ∉ ({u, x, y, z, v} : Set V), ∃ w₃ ∉ ({u, x, y, z, v} : Set V),
        G.Adj w₁ w₂ ∧ G.Adj w₂ w₃) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  let A : Set V := {u, x, y, z, v}
  have hA_adj := exists_adj_in_set_of_no_two_step hconn A (a₀ := u) (by simp [A]) hno_a1
  have hA'_ind : ∀ p ∉ A, ∀ q ∉ A, ¬ G.Adj p q := fun p hp q hq hpq ↦ by
    obtain ⟨a, ha, hpa⟩ := hA_adj p hp
    exact hno_a1 ⟨a, ha, p, hp, q, hq, hpa.symm, hpq⟩
  have hsame_col : ∀ q ∉ A, ∀ a₁ a₂ : V, G.Adj q a₁ → G.Adj q a₂ → c a₁ = c a₂ := by
    intro q hq a₁ a₂ h₁ h₂
    by_contra hne
    rcases huniq q (isCDV_fin3_of_witnesses c h₁ h₂ hne) with rfl | rfl | rfl <;> simp [A] at hq
  let col : V → Fin 3 := fun p ↦
    if p = u then 0 else if p = x then 1 else if p = y then 2
    else if p = z then 0 else if p = v then 2
    else if G.Adj p u ∨ G.Adj p z then 1 else 0
  have hu_ne_x : u ≠ x := G.ne_of_adj hux
  have hx_ne_y : x ≠ y := G.ne_of_adj hxy
  have hy_ne_z : y ≠ z := G.ne_of_adj hyz
  have hz_ne_v : z ≠ v := G.ne_of_adj hzv
  have hv_ne_u : v ≠ u := G.ne_of_adj hvu
  have hu_ne_y : u ≠ y := fun h ↦ absurd (hu2.symm.trans (congrArg c h ▸ hy1)) (by decide)
  have hu_ne_z : u ≠ z := fun h ↦ hnuy (h ▸ hyz.symm)
  have hx_ne_z : x ≠ z := fun h ↦ absurd (hx0.symm.trans (congrArg c h ▸ hz2)) (by decide)
  have hx_ne_v : x ≠ v := fun h ↦ hnxz (h ▸ hzv.symm)
  have hy_ne_v : y ≠ v := fun h ↦ absurd (hy1.symm.trans (congrArg c h ▸ hv0)) (by decide)
  have hcu : col u = 0 := by simp [col]
  have hcx : col x = 1 := by simp [col, hu_ne_x.symm]
  have hcy : col y = 2 := by simp [col, hu_ne_y.symm, hx_ne_y.symm]
  have hcz : col z = 0 := by simp [col, hu_ne_z.symm, hx_ne_z.symm, hy_ne_z.symm]
  have hcv : col v = 2 := by simp [col, hv_ne_u, hx_ne_v.symm, hy_ne_v.symm, hz_ne_v.symm]
  have hq_apply : ∀ q ∉ A, col q = if G.Adj q u ∨ G.Adj q z then 1 else 0 := fun q hq ↦ by
    have hqu : q ≠ u := fun h ↦ hq (by simp [A, h])
    have hqx : q ≠ x := fun h ↦ hq (by simp [A, h])
    have hqy : q ≠ y := fun h ↦ hq (by simp [A, h])
    have hqz : q ≠ z := fun h ↦ hq (by simp [A, h])
    have hqv : q ≠ v := fun h ↦ hq (by simp [A, h])
    simp [col, hqu, hqx, hqy, hqz, hqv]
  have hcw : col w = 0 := by
    rw [hq_apply w hwA]
    have h1 : ¬ G.Adj w u := fun hwu ↦ by
      have := hsame_col w hwA x u hxw.symm hwu; simp [hx0, hu2] at this
    have h2 : ¬ G.Adj w z := fun hwz ↦ by
      have := hsame_col w hwA x z hxw.symm hwz; simp [hx0, hz2] at this
    simp [h1, h2]
  have hproper_A : ∀ p ∈ A, ∀ q ∈ A, G.Adj p q → col p ≠ col q := fun p hp q hq hadj ↦ by
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd hadj G.irrefl
      | (rw [hcu, hcx]; decide) | (rw [hcu, hcv]; decide)
      | (rw [hcx, hcy]; decide)
      | (rw [hcy, hcz]; decide)
      | (rw [hcz, hcv]; decide)
      | exact absurd hadj hnuy | exact absurd hadj.symm hnuy
      | exact absurd hadj hnuz | exact absurd hadj.symm hnuz
      | exact absurd hadj hnxz | exact absurd hadj.symm hnxz
      | exact absurd hadj hnxv | exact absurd hadj.symm hnxv
      | exact absurd hadj hnvy | exact absurd hadj.symm hnvy
  have hproper_cross : ∀ q ∉ A, ∀ p ∈ A, G.Adj q p → col q ≠ col p := fun q hq p hp hadj ↦ by
    rw [hq_apply q hq]
    split_ifs with huz
    · have hcp2 : c p = 2 := by
        rcases huz with hqu | hqz
        · simpa [hu2] using hsame_col q hq p u hadj hqu
        · simpa [hz2] using hsame_col q hq p z hadj hqz
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · rw [hcu]; decide
      · simp [hx0] at hcp2
      · simp [hy1] at hcp2
      · rw [hcz]; decide
      · simp [hv0] at hcp2
    · push Not at huz
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact absurd hadj huz.1
      · rw [hcx]; decide
      · rw [hcy]; decide
      · exact absurd hadj huz.2
      · rw [hcv]; decide
  let c' : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hadj ↦ by
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
    · exact hproper_A p hp q hq hadj
    · exact (hproper_cross q hq p hp hadj.symm).symm
    · exact hproper_cross p hp q hq hadj
    · exact absurd hadj (hA'_ind p hp q hq)
  have hu_cdv := isCDV_fin3_of_witnesses c' hux hvu.symm
    (by change col x ≠ col v; rw [hcx, hcv]; decide)
  have hw_cdv := isCDV_fin3_of_witnesses c' hxw.symm hvw.symm
    (by change col x ≠ col v; rw [hcx, hcv]; decide)
  have hx_cdv := isCDV_fin3_of_witnesses c' hux.symm hxy
    (by change col u ≠ col y; rw [hcu, hcy]; decide)
  have hy_cdv := isCDV_fin3_of_witnesses c' hxy.symm hyz
    (by change col x ≠ col z; rw [hcx, hcz]; decide)
  exact realizes_twoOneOne_of_cdvs c' 0 (fun h ↦ hwA (by simp [h]))
    ⟨hcw, hw_cdv⟩ ⟨hcu, hu_cdv⟩ fun b hb ↦ by
    fin_cases b
    · exact absurd rfl hb
    · exact ⟨x, hcx, hx_cdv⟩
    · exact ⟨y, hcy, hy_cdv⟩

private lemma p3_a3_recolor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u x y z v w' : V}
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzv : G.Adj z v) (hvu : G.Adj v u)
    (hnxz : ¬ G.Adj x z) (hnuy : ¬ G.Adj u y) (hnvy : ¬ G.Adj v y)
    (hnuz : ¬ G.Adj u z) (hnxv : ¬ G.Adj x v)
    (hinj5 : Function.Injective (fun i : Fin 5 ↦ match i with
      | 0 => u | 1 => x | 2 => y | 3 => z | 4 => v))
    (hw'A : w' ∉ ({u, x, y, z, v} : Set V))
    (hno_a1 : ¬ ∃ w₁ ∈ ({u, x, y, z, v} : Set V),
      ∃ w₂ ∉ ({u, x, y, z, v} : Set V), ∃ w₃ ∉ ({u, x, y, z, v} : Set V),
        G.Adj w₁ w₂ ∧ G.Adj w₂ w₃)
    (hno_a2 : ¬ ∃ w ∈ ({u, x, y, z, v} : Set V)ᶜ,
      ∃ p₁ ∈ ({u, x, y, z, v} : Set V), ∃ p₂ ∈ ({u, x, y, z, v} : Set V),
        p₁ ≠ p₂ ∧ G.Adj p₁ w ∧ G.Adj p₂ w) :
    RealizesFinSeq G (finSeq3 2 1 1) := by
  classical
  let A : Set V := {u, x, y, z, v}
  let f : Fin 5 → V := fun | 0 => u | 1 => x | 2 => y | 3 => z | 4 => v
  have hf_mem : ∀ i : Fin 5, f i ∈ A := fun i ↦ by fin_cases i <;> simp [f, A]
  have hmem_f : ∀ p ∈ A, ∃ i : Fin 5, f i = p := fun p hp ↦ by
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j :=
    cycle5_adj_iff_fin5 f hux hxy hyz hzv hvu hnuy hnuz hnxz hnxv (fun h ↦ hnvy h.symm)
  have hA_adj := exists_adj_in_set_of_no_two_step hconn A (a₀ := u) (by simp [A]) hno_a1
  have hA'_ind : ∀ p ∉ A, ∀ q ∉ A, ¬ G.Adj p q := fun p hp q hq hpq ↦ by
    obtain ⟨a, ha, hpa⟩ := hA_adj p hp
    exact hno_a1 ⟨a, ha, p, hp, q, hq, hpa.symm, hpq⟩
  have hq_idx : ∀ q ∉ A, ∃ i : Fin 5, G.Adj q (f i) := fun q hq ↦ by
    obtain ⟨a, ha, hqa⟩ := hA_adj q hq; obtain ⟨i, rfl⟩ := hmem_f a ha; exact ⟨i, hqa⟩
  choose idx hidx using fun q : {q : V // q ∉ A} ↦ hq_idx q.1 q.2
  have hidx_uniq : ∀ q : {q : V // q ∉ A}, ∀ j : Fin 5, G.Adj q.1 (f j) → j = idx q := by
    intro q j hqj; by_contra hne
    exact hno_a2 ⟨q.1, q.2, f j, hf_mem j, f (idx q), hf_mem (idx q),
      fun heq ↦ hne (hinj5 heq), hqj.symm, (hidx q).symm⟩
  let k : Fin 5 := idx ⟨w', hw'A⟩
  let g : Fin 5 → V := fun i ↦ f (k + i)
  have hg_inj : Function.Injective g := fun i j h ↦ add_left_cancel (hinj5 h)
  have hg_adj : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ (cycleGraph 5).Adj i j := fun i j ↦ by
    dsimp [g]; rw [hf_adj, cycleGraph_adj, cycleGraph_adj]; simp [add_sub_add_left_eq_sub]
  have hg_mem : ∀ i : Fin 5, g i ∈ A := fun i ↦ hf_mem (k + i)
  have hmem_g : ∀ p ∈ A, ∃ i : Fin 5, g i = p := fun p hp ↦ by
    obtain ⟨j, rfl⟩ := hmem_f p hp; exact ⟨j - k, by simp [g]⟩
  let colA : Fin 5 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
  have hcolA_adj : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → colA i ≠ colA j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  let col : V → Fin 3 := fun p ↦
    if p = g 0 then 0 else if p = g 1 then 1 else if p = g 2 then 2
    else if p = g 3 then 0 else if p = g 4 then 1 else if p = w' then 2
    else if hp : p ∉ A then colA (idx ⟨p, hp⟩ - k) + 1 else 0
  have hcg : ∀ i : Fin 5, col (g i) = colA i := fun i ↦ by
    fin_cases i <;> simp [col, colA, hg_inj.eq_iff]
  have hg_ne_A' : ∀ {q : V} (hq : q ∉ A) (i : Fin 5), q ≠ g i := fun hq i h ↦ hq (h ▸ hg_mem i)
  have hcw' : col w' = 2 := by
    simp [col, hg_ne_A' hw'A 0, hg_ne_A' hw'A 1, hg_ne_A' hw'A 2, hg_ne_A' hw'A 3,
      hg_ne_A' hw'A 4]
  have hcq : ∀ {q : V} (hq : q ∉ A), q ≠ w' → col q = colA (idx ⟨q, hq⟩ - k) + 1 :=
    fun hq hqw ↦ by simp [col, hg_ne_A' hq 0, hg_ne_A' hq 1, hg_ne_A' hq 2, hg_ne_A' hq 3,
      hg_ne_A' hq 4, hqw, hq]
  have hproper_cross : ∀ {q : V} (hq : q ∉ A) {p : V} (hp : p ∈ A),
      G.Adj q p → col q ≠ col p := by
    intro q hq p hp hadj
    obtain ⟨i, rfl⟩ := hmem_g p hp
    have hi_eq : idx ⟨q, hq⟩ = k + i := (hidx_uniq ⟨q, hq⟩ (k + i) hadj).symm
    rw [hcg i]
    by_cases hqw : q = w'
    · subst hqw
      have hi0 : i = 0 := calc
        i = k + i - k := (add_sub_cancel_left k i).symm
        _ = k - k := congrArg (· - k) hi_eq.symm
        _ = 0 := sub_self k
      rw [hcw', hi0]; decide
    · rw [hcq hq hqw, show idx ⟨q, hq⟩ - k = i by rw [hi_eq]; simp]
      intro h; exact absurd h (by fin_cases i <;> decide)
  let c' : G.Coloring (Fin 3) := Coloring.mk col fun {p q} hadj ↦ by
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
    · obtain ⟨i, rfl⟩ := hmem_g p hp; obtain ⟨j, rfl⟩ := hmem_g q hq
      rw [hcg i, hcg j]; exact hcolA_adj i j ((hg_adj i j).mp hadj)
    · exact (hproper_cross hq hp hadj.symm).symm
    · exact hproper_cross hp hq hadj
    · exact absurd hadj (hA'_ind p hp q hq)
  have hg0_cdv := isCDV_fin3_of_witnesses c' ((hg_adj 0 1).mpr (by decide))
    (by simpa [g, k] using (hidx ⟨w', hw'A⟩).symm : G.Adj (g 0) w')
    (by change col (g 1) ≠ col w'; rw [hcg 1, hcw']; decide)
  have hg1_cdv := isCDV_fin3_of_witnesses c' ((hg_adj 1 0).mpr (by decide))
    ((hg_adj 1 2).mpr (by decide)) (by change col (g 0) ≠ col (g 2); rw [hcg 0, hcg 2]; decide)
  have hg2_cdv := isCDV_fin3_of_witnesses c' ((hg_adj 2 1).mpr (by decide))
    ((hg_adj 2 3).mpr (by decide)) (by change col (g 1) ≠ col (g 3); rw [hcg 1, hcg 3]; decide)
  have hg3_cdv := isCDV_fin3_of_witnesses c' ((hg_adj 3 2).mpr (by decide))
    ((hg_adj 3 4).mpr (by decide)) (by change col (g 2) ≠ col (g 4); rw [hcg 2, hcg 4]; decide)
  exact realizes_twoOneOne_of_cdvs c' 0 (hg_inj.ne (by decide)) ⟨hcg 0, hg0_cdv⟩
    ⟨hcg 3, hg3_cdv⟩ fun b hb ↦ by
    fin_cases b
    · exact absurd rfl hb
    · exact ⟨g 1, hcg 1, hg1_cdv⟩
    · exact ⟨g 2, hcg 2, hg2_cdv⟩

private lemma p3_b3_contradiction {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hchi : G.chromaticNumber = 3) (c : G.Coloring (Fin 3))
    {u x y z v : V} (hx0 : c x = 0) (hz2 : c z = 2)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzv : G.Adj z v)
    (hnuv : ¬ G.Adj u v) (hnxz : ¬ G.Adj x z) (hnuy : ¬ G.Adj u y) (hnvy : ¬ G.Adj v y)
    (hnuz : ¬ G.Adj u z) (hnxv : ¬ G.Adj x v)
    (hno_b1 : ¬ ∃ w ∉ ({u, x, y, z, v} : Set V), G.Adj u w ∨ G.Adj v w)
    (hno_b2 : ¬ ∃ a ∈ ({x, y, z} : Set V), ∃ w₂ ∉ ({u, x, y, z, v} : Set V),
      ∃ w₃ : V, w₃ ≠ a ∧ G.Adj a w₂ ∧ G.Adj w₂ w₃) :
    False := by
  classical
  let A : Set V := {u, x, y, z, v}
  have hno_two : ¬ ∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ := by
    rintro ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h23⟩
    have hw₃_ne : w₃ ≠ w₁ := fun h ↦ hw₃ (h ▸ hw₁)
    rcases hw₁ with rfl | rfl | rfl | rfl | rfl
    · exact hno_b1 ⟨w₂, hw₂, Or.inl h12⟩
    · exact hno_b2 ⟨w₁, by simp, w₂, hw₂, w₃, hw₃_ne, h12, h23⟩
    · exact hno_b2 ⟨w₁, by simp, w₂, hw₂, w₃, hw₃_ne, h12, h23⟩
    · exact hno_b2 ⟨w₁, by simp, w₂, hw₂, w₃, hw₃_ne, h12, h23⟩
    · exact hno_b1 ⟨w₂, hw₂, Or.inr h12⟩
  have hA_adj := exists_adj_in_set_of_no_two_step hconn A (a₀ := u) (by simp [A]) hno_two
  have hq_nbr : ∀ q ∉ A, ∃ a ∈ ({x, y, z} : Set V), G.Adj q a ∧ ∀ p : V, G.Adj q p → p = a := by
    intro q hq
    obtain ⟨a, ha, hqa⟩ := hA_adj q hq
    have ha_xyz : a ∈ ({x, y, z} : Set V) := by
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact absurd hqa.symm (fun h ↦ hno_b1 ⟨q, hq, Or.inl h⟩)
      · simp
      · simp
      · simp
      · exact absurd hqa.symm (fun h ↦ hno_b1 ⟨q, hq, Or.inr h⟩)
    exact ⟨a, ha_xyz, hqa, fun p hqp ↦ by
      by_contra hpa; exact hno_b2 ⟨a, ha_xyz, q, hq, p, hpa, hqa.symm, hqp⟩⟩
  let col : V → Fin 2 := fun p ↦
    if p = u ∨ p = y ∨ p = v then 0 else if p = x ∨ p = z then 1
    else if G.Adj y p then 1 else 0
  have hx_ne_y := G.ne_of_adj hxy
  have hy_ne_z := G.ne_of_adj hyz
  have hz_ne_v := G.ne_of_adj hzv
  have hu_ne_x := G.ne_of_adj hux
  have hu_ne_z : u ≠ z := fun h ↦ hnuy (h ▸ hyz.symm)
  have hx_ne_z : x ≠ z := fun h ↦ by simp [h, hz2] at hx0
  have hx_ne_v : x ≠ v := fun h ↦ hnxz (h ▸ hzv.symm)
  have hcu : col u = 0 := by simp [col]
  have hcy : col y = 0 := by simp [col]
  have hcv : col v = 0 := by simp [col]
  have hcx : col x = 1 := by simp [col, hu_ne_x.symm, hx_ne_y, hx_ne_v]
  have hcz : col z = 1 := by simp [col, hu_ne_z.symm, hy_ne_z.symm, hz_ne_v]
  have hproper_A : ∀ p ∈ A, ∀ q ∈ A, G.Adj p q → col p ≠ col q := fun p hp q hq hadj ↦ by
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd hadj G.irrefl
      | (rw [hcu, hcx]; decide)
      | (rw [hcx, hcy]; decide)
      | (rw [hcy, hcz]; decide)
      | (rw [hcz, hcv]; decide)
      | exact absurd hadj hnuv | exact absurd hadj.symm hnuv
      | exact absurd hadj hnuy | exact absurd hadj.symm hnuy
      | exact absurd hadj hnuz | exact absurd hadj.symm hnuz
      | exact absurd hadj hnxz | exact absurd hadj.symm hnxz
      | exact absurd hadj hnxv | exact absurd hadj.symm hnxv
      | exact absurd hadj hnvy | exact absurd hadj.symm hnvy
  have hcq_ne : ∀ q ∉ A, ∀ p : V, G.Adj q p → col q ≠ col p := by
    intro q hq p hqp
    obtain ⟨a, ha, hqa, huniq⟩ := hq_nbr q hq
    obtain rfl := huniq p hqp
    have hcolq : col q = if G.Adj y q then 1 else 0 := by
      have h1 : q ≠ u := fun h ↦ hq (by simp [A, h])
      have h2 : q ≠ y := fun h ↦ hq (by simp [A, h])
      have h3 : q ≠ v := fun h ↦ hq (by simp [A, h])
      have h4 : q ≠ x := fun h ↦ hq (by simp [A, h])
      have h5 : q ≠ z := fun h ↦ hq (by simp [A, h])
      simp [col, h1, h2, h3, h4, h5]
    rcases ha with rfl | rfl | rfl
    · have hny : ¬ G.Adj y q := fun h ↦ hx_ne_y (huniq y h.symm).symm
      simp [hcolq, hny, hcx]
    · simp [hcolq, hqa.symm, hcy]
    · have hny : ¬ G.Adj y q := fun h ↦ hy_ne_z (huniq y h.symm)
      simp [hcolq, hny, hcz]
  refine chromaticNumber_le_two_false hchi (Coloring.mk col fun {p q} hadj ↦ ?_)
  by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
  · exact hproper_A p hp q hq hadj
  · exact (hcq_ne q hq p hadj.symm).symm
  · exact hcq_ne p hp q hadj
  · exact hcq_ne p hp q hadj

/-- Case 2 of Theorem `t:chi3`: if the three unique CDVs `x, y, z` induce `P_3` (`y ~ x`, `y ~ z`,
`¬ x ~ z`), then either `G` realizes `(2, 1, 1)` or `G` is isomorphic to `C_5`. -/
theorem chi3_case_p3 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchi : G.chromaticNumber = 3)
    (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (hx_cdv : IsCDV G c x) (hz_cdv : IsCDV G c z)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hyx : G.Adj y x) (hyz : G.Adj y z) (hnxz : ¬ G.Adj x z) :
    RealizesFinSeq G (finSeq3 2 1 1) ∨ Nonempty (G ≃g cycleGraph 5) := by
  classical
  have hsurj : Function.Surjective c := fun i ↦ by
    fin_cases i; exacts [⟨x, hx0⟩, ⟨y, hy1⟩, ⟨z, hz2⟩]
  obtain ⟨u, hxu, hu2⟩ : ∃ u, G.Adj x u ∧ c u = 2 := by
    rcases (isCDV_iff_of_surjective hsurj).mp hx_cdv 2 with h | h
    · simp [hx0] at h
    · exact h
  obtain ⟨v, hzv, hv0⟩ : ∃ v, G.Adj z v ∧ c v = 0 := by
    rcases (isCDV_iff_of_surjective hsurj).mp hz_cdv 0 with h | h
    · simp [hz2] at h
    · exact h
  have hux := hxu.symm; have hxy := hyx.symm
  have hu_not_xyz : u ≠ x ∧ u ≠ y ∧ u ≠ z :=
    ⟨G.ne_of_adj hux, fun h ↦ by simp [h, hy1] at hu2, fun h ↦ hnxz (h ▸ hxu)⟩
  have hv_not_xyz : v ≠ x ∧ v ≠ y ∧ v ≠ z :=
    ⟨fun h ↦ hnxz (h ▸ hzv).symm, fun h ↦ by simp [h, hy1] at hv0, G.ne_of_adj hzv.symm⟩
  have huv_ne : u ≠ v := fun h ↦ by simp [h, hv0] at hu2
  have hnuy : ¬ G.Adj u y := fun huy ↦ by
    rcases huniq u (isCDV_fin3_of_witnesses c hux huy (by rw [hx0, hy1]; decide)) with
      rfl | rfl | rfl <;> simp at hu_not_xyz
  have hnvy : ¬ G.Adj v y := fun hvy ↦ by
    rcases huniq v (isCDV_fin3_of_witnesses c hzv.symm hvy (by rw [hz2, hy1]; decide)) with
      rfl | rfl | rfl <;> simp at hv_not_xyz
  have hnuz : ¬ G.Adj u z := fun huz ↦ c.valid huz (hu2.trans hz2.symm)
  have hnxv : ¬ G.Adj x v := fun hxv ↦ c.valid hxv (hx0.trans hv0.symm)
  let A : Set V := {u, x, y, z, v}
  have hinj5 : Function.Injective (fun i : Fin 5 ↦ match i with
      | 0 => u | 1 => x | 2 => y | 3 => z | 4 => v) := fun i j hij ↦ by
    have hxy_ne := G.ne_of_adj hxy; have hyz_ne := G.ne_of_adj hyz
    have hxz_ne : x ≠ z := fun h ↦ by simp [h, hz2] at hx0
    fin_cases i <;> fin_cases j <;> simp only at hij
    all_goals first
      | rfl
      | exact absurd hij hu_not_xyz.1 | exact absurd hij.symm hu_not_xyz.1
      | exact absurd hij hu_not_xyz.2.1 | exact absurd hij.symm hu_not_xyz.2.1
      | exact absurd hij hu_not_xyz.2.2 | exact absurd hij.symm hu_not_xyz.2.2
      | exact absurd hij huv_ne | exact absurd hij.symm huv_ne
      | exact absurd hij hxy_ne | exact absurd hij.symm hxy_ne
      | exact absurd hij hxz_ne | exact absurd hij.symm hxz_ne
      | exact absurd hij hv_not_xyz.1.symm | exact absurd hij.symm hv_not_xyz.1.symm
      | exact absurd hij hyz_ne | exact absurd hij.symm hyz_ne
      | exact absurd hij hv_not_xyz.2.1.symm | exact absurd hij.symm hv_not_xyz.2.1.symm
      | exact absurd hij hv_not_xyz.2.2.symm | exact absurd hij.symm hv_not_xyz.2.2.symm
  have hxyz_keep : ∀ w₂ w₃ : V, w₂ ∉ A → w₃ ∉ A → G.Adj w₂ w₃ →
      (∀ w₁ ∈ A, G.Adj w₁ w₂ → RealizesFinSeq G (finSeq3 2 1 1)) := by
    intro w₂ w₃ hw₂A hw₃A h23 w₁ hw₁A h12
    have hw₂_not : w₂ ≠ x ∧ w₂ ≠ y ∧ w₂ ≠ z :=
      ⟨fun h ↦ hw₂A (by simp [A, h]), fun h ↦ hw₂A (by simp [A, h]), fun h ↦ hw₂A (by simp [A, h])⟩
    have hw₃_not : w₃ ≠ x ∧ w₃ ≠ y ∧ w₃ ≠ z :=
      ⟨fun h ↦ hw₃A (by simp [A, h]), fun h ↦ hw₃A (by simp [A, h]), fun h ↦ hw₃A (by simp [A, h])⟩
    refine realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq h12 h23 hw₂_not hw₃_not
      (fun h ↦ hw₃A (h ▸ hw₁A)) ?_ ?_ ?_
    · intro b hb; fin_cases b
      · exact absurd rfl hb
      · exact ⟨y, hw₃_not.2.1.symm, hxy, hy1⟩
      · exact ⟨u, fun h ↦ hw₃A (by simp [A, h]), hxu, hu2⟩
    · intro b hb; fin_cases b
      · exact ⟨x, hw₃_not.1.symm, hyx, hx0⟩
      · exact absurd rfl hb
      · exact ⟨z, hw₃_not.2.2.symm, hyz, hz2⟩
    · intro b hb; fin_cases b
      · exact ⟨v, fun h ↦ hw₃A (by simp [A, h]), hzv, hv0⟩
      · exact ⟨y, hw₃_not.2.1.symm, hyz.symm, hy1⟩
      · exact absurd rfl hb
  by_cases huv : G.Adj u v
  · by_cases hall : ∀ p : V, p ∈ A
    · refine Or.inr ⟨?_⟩
      let f : Fin 5 → V := fun | 0 => u | 1 => x | 2 => y | 3 => z | 4 => v
      have hfsurj : Function.Surjective f := fun p ↦ by
        rcases hall p with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      let eb := Equiv.ofBijective f ⟨hinj5, hfsurj⟩
      have hf_adj := cycle5_adj_iff_fin5 f hux hxy hyz hzv huv.symm hnuy hnuz hnxz hnxv
        (fun h ↦ hnvy h.symm)
      refine ⟨eb.symm, ?_⟩
      intro p q
      obtain ⟨i, rfl⟩ := hfsurj p; obtain ⟨j, rfl⟩ := hfsurj q
      change (cycleGraph 5).Adj (eb.symm (eb i)) (eb.symm (eb j)) ↔ _
      rw [eb.symm_apply_apply, eb.symm_apply_apply]; exact (hf_adj i j).symm
    · push Not at hall
      obtain ⟨w₀, hw₀A⟩ := hall
      by_cases ha1 : ∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃
      · obtain ⟨w₁, hw₁A, w₂, hw₂A, w₃, hw₃A, h12, h23⟩ := ha1
        exact Or.inl (hxyz_keep w₂ w₃ hw₂A hw₃A h23 w₁ hw₁A h12)
      · by_cases ha2 : ∃ w ∉ A, ∃ p₁ ∈ A, ∃ p₂ ∈ A, p₁ ≠ p₂ ∧ G.Adj p₁ w ∧ G.Adj p₂ w
        · obtain ⟨w, hwA, p₁, hp₁, p₂, hp₂, hne12, h1w, h2w⟩ := ha2
          have hp_col : c p₁ = c p₂ := by
            by_contra hcol
            rcases huniq w (isCDV_fin3_of_witnesses c h1w.symm h2w.symm hcol) with
              rfl | rfl | rfl <;> simp [A] at hwA
          have hpair : (G.Adj x w ∧ G.Adj v w) ∨ (G.Adj u w ∧ G.Adj z w) := by
            rcases hp₁ with rfl | rfl | rfl | rfl | rfl <;>
              rcases hp₂ with rfl | rfl | rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hne12
              | (exfalso; simp only [hu2, hx0, hy1, hv0, hz2] at hp_col
                 exact absurd hp_col (by decide))
              | exact Or.inl ⟨h1w, h2w⟩ | exact Or.inl ⟨h2w, h1w⟩
              | exact Or.inr ⟨h1w, h2w⟩ | exact Or.inr ⟨h2w, h1w⟩
          rcases hpair with ⟨hxw, hvw⟩ | ⟨huw, hzw⟩
          · exact Or.inl (p3_a2_xv_recolor hconn c hx0 hy1 hz2 hu2 hv0 huniq
              hux hxy hyz hzv huv.symm hnxz hnuy hnvy hnuz hnxv hwA hxw hvw ha1)
          · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
            let c' := G.recolorOfEquiv e c
            have huniq' : ∀ p, IsCDV G c' p → p = z ∨ p = y ∨ p = x := fun p hp ↦ by
              rcases huniq p ((isCDV_recolorOfEquiv e).mp hp) with rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
            have ha1' : ¬ ∃ w₁ ∈ ({v, z, y, x, u} : Set V),
                ∃ w₂ ∉ ({v, z, y, x, u} : Set V), ∃ w₃ ∉ ({v, z, y, x, u} : Set V),
                  G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ := by
              rintro ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h23⟩
              exact ha1 ⟨w₁, by rcases hw₁ with rfl | rfl | rfl | rfl | rfl <;> simp [A],
                w₂, fun h ↦ hw₂ (by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp),
                w₃, fun h ↦ hw₃ (by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp),
                h12, h23⟩
            have hwA' : w ∉ ({v, z, y, x, u} : Set V) := fun h ↦
              hwA (by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [A])
            exact Or.inl (p3_a2_xv_recolor hconn c' (by simp [c', e, hz2])
              (by dsimp [c', e]; rw [hy1]; decide)
              (by simp [c', e, hx0]) (by simp [c', e, hv0])
              (by simp [c', e, hu2]) huniq' hzv.symm hyz.symm hxy.symm hux.symm huv
              (fun h ↦ hnxz h.symm) hnvy hnuy (fun h ↦ hnxv h.symm) (fun h ↦ hnuz h.symm)
              hwA' hzw huw ha1')
        · exact Or.inl (p3_a3_recolor hconn hux hxy hyz hzv huv.symm hnxz hnuy hnvy
            hnuz hnxv hinj5 hw₀A ha1 ha2)
  · by_cases hb1 : ∃ w ∉ A, G.Adj u w ∨ G.Adj v w
    · obtain ⟨w, hwA, huw | hvw⟩ := hb1
      · refine Or.inl (realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq hxu huw
          hu_not_xyz ⟨fun h ↦ hwA (by simp [A, h]), fun h ↦ hwA (by simp [A, h]),
            fun h ↦ hwA (by simp [A, h])⟩ (fun h ↦ hwA (by simp [A, h])) ?_ ?_ ?_)
        · intro b hb; fin_cases b
          · exact absurd rfl hb
          · exact ⟨y, fun h ↦ hwA (by simp [A, h]), hxy, hy1⟩
          · exact ⟨u, fun h ↦ hwA (by simp [A, h]), hxu, hu2⟩
        · intro b hb; fin_cases b
          · exact ⟨x, fun h ↦ hwA (by simp [A, h]), hyx, hx0⟩
          · exact absurd rfl hb
          · exact ⟨z, fun h ↦ hwA (by simp [A, h]), hyz, hz2⟩
        · intro b hb; fin_cases b
          · exact ⟨v, fun h ↦ hwA (by simp [A, h]), hzv, hv0⟩
          · exact ⟨y, fun h ↦ hwA (by simp [A, h]), hyz.symm, hy1⟩
          · exact absurd rfl hb
      · refine Or.inl (realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq hzv hvw
          hv_not_xyz ⟨fun h ↦ hwA (by simp [A, h]), fun h ↦ hwA (by simp [A, h]),
            fun h ↦ hwA (by simp [A, h])⟩ (fun h ↦ hwA (by simp [A, h])) ?_ ?_ ?_)
        · intro b hb; fin_cases b
          · exact absurd rfl hb
          · exact ⟨y, fun h ↦ hwA (by simp [A, h]), hxy, hy1⟩
          · exact ⟨u, fun h ↦ hwA (by simp [A, h]), hxu, hu2⟩
        · intro b hb; fin_cases b
          · exact ⟨x, fun h ↦ hwA (by simp [A, h]), hyx, hx0⟩
          · exact absurd rfl hb
          · exact ⟨z, fun h ↦ hwA (by simp [A, h]), hyz, hz2⟩
        · intro b hb; fin_cases b
          · exact ⟨v, fun h ↦ hwA (by simp [A, h]), hzv, hv0⟩
          · exact ⟨y, fun h ↦ hwA (by simp [A, h]), hyz.symm, hy1⟩
          · exact absurd rfl hb
    · by_cases hb2 : ∃ a ∈ ({x, y, z} : Set V), ∃ w₂ ∉ A, ∃ w₃ : V,
          w₃ ≠ a ∧ G.Adj a w₂ ∧ G.Adj w₂ w₃
      · obtain ⟨a, ha, w₂, hw₂A, w₃, hw₃a, ha2, h23⟩ := hb2
        have hw₂_not_cdv : ¬ IsCDV G c w₂ := fun h ↦ by
          rcases huniq w₂ h with rfl | rfl | rfl <;> simp [A] at hw₂A
        have hca_ne := c.valid ha2
        let d := fin3Other (c a) (c w₂)
        have hcw₃ : c w₃ = c a := by
          have hne1 : c w₃ ≠ c w₂ := (c.valid h23).symm
          have hne2 : c w₃ ≠ d := fun h ↦ hw₂_not_cdv (isCDV_fin3_of_witnesses c ha2.symm h23
            (by rw [h]; exact (fin3Other_ne_left hca_ne).symm))
          exact (fin3_eq_of_ne (fin3Other_ne_right hca_ne).symm hne1 hne2).trans
            (fin3_eq_of_ne (fin3Other_ne_right hca_ne).symm hca_ne
              (fin3Other_ne_left hca_ne).symm).symm
        have hw₃u : w₃ ≠ u := fun h ↦ hb1 ⟨w₂, hw₂A, Or.inl (h ▸ h23.symm)⟩
        have hw₃v : w₃ ≠ v := fun h ↦ hb1 ⟨w₂, hw₂A, Or.inr (h ▸ h23.symm)⟩
        have hw₃_not : w₃ ≠ x ∧ w₃ ≠ y ∧ w₃ ≠ z := by
          rcases ha with rfl | rfl | rfl
          · exact ⟨hw₃a, fun h ↦ by simp [h, hy1, hx0] at hcw₃,
              fun h ↦ by simp [h, hz2, hx0] at hcw₃⟩
          · exact ⟨fun h ↦ by simp [h, hx0, hy1] at hcw₃, hw₃a,
              fun h ↦ by simp [h, hz2, hy1] at hcw₃⟩
          · exact ⟨fun h ↦ by simp [h, hx0, hz2] at hcw₃,
              fun h ↦ by simp [h, hy1, hz2] at hcw₃, hw₃a⟩
        have hw₃A : w₃ ∉ A := fun h ↦ by
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hw₃u rfl
          · exact hw₃_not.1 rfl
          · exact hw₃_not.2.1 rfl
          · exact hw₃_not.2.2 rfl
          · exact hw₃v rfl
        have haA : a ∈ A := by rcases ha with rfl | rfl | rfl <;> simp [A]
        exact Or.inl (hxyz_keep w₂ w₃ hw₂A hw₃A h23 a haA ha2)
      · exfalso
        exact p3_b3_contradiction hconn hchi c hx0 hz2 hux hxy hyz hzv huv
          hnxz hnuy hnvy hnuz hnxv hb1 hb2

end CaseP3

end Papers.arxiv_2609_08484
