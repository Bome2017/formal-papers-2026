module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.MaxDegreeTools
public import Papers.arxiv_2602_09585.MaxDegreeBounds
public import Papers.arxiv_2602_09585.MaxDegreeLocalBounds
public import Papers.arxiv_2602_09585.MaxDegreeMinima
public import Papers.arxiv_2602_09585.MaxDegreeFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fourth and Fifth Minima of the Degree Growth Constant and Characterizations of `𝒢₃`, `𝒢₄`

This module completes the formalization of Section 3.2 of Aryan Sanghi, Anubhav Dhar, and
Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), in Lean with standard Lean axioms.

## Main declarations

- **Claim 2 (`clm:ge7`)**: `claim_ge7` showing `7 ≤ dgc G` for every prolific graph
  `G ∉ 𝒢₁ ∪ 𝒢₂ ∪ {G₃} ∪ {G₄} ∪ ℋ₄`.
- **Fourth minimum (`G4M`, `c₄ = 6`)**: `theorem_g4_min`, `no_dgc_strictly_between_six_and_seven`.
- **Exact characterizations (`thm:G3`)**: `theorem_g3_char`, `theorem_g4_char`,
  `theorem_g3_g4_char`.
- **Fifth minimum (`c₅ = 7`)**: `theorem_c5_min`.
- **Erratum counterexample for literal `def:H_4`**: `IsInH4PrimeLiteral`,
  `counterexample_h4_literal`.

## Source correspondence

- `Maximum_degree.tex`: `\label{def:H_4}`,
  and the fifth-minimum theorem `c_5 = 7` (lines 327–484).

## Formalization Notes

- `def:H_4` in `Maximum_degree.tex:327-329` omits the hypotheses `IsProlific G` and
  `G.maxDegree ≤ 3`, which would otherwise admit `SimpleGraph.pathGraph 4` (not prolific,
  `(iterLineGraph (pathGraph 4) 3).maxDegree = 0`) and `SimpleGraph.clawGraph 4` (prolific,
  `8 ≤ dgc ≠ 6`); see `IsInH4PrimeLiteral` and `counterexample_h4_literal`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Core Decomposition, Embeddings, and Lower Bound `7 ≤ dgc G` (`clm:ge7`) -/

section ClassificationHelpers

universe u

private lemma one_le_deg_of_connected {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hvw rfl).elim
  | @cons _ u _ hvu _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G _ _).mpr hvu⟩

private lemma walk_exists_exit_set {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {x y : V}, G.Walk x y → x ∈ S → y ∉ S → ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  classical
  intro x y q hx hy
  induction q with
  | nil => exact (hy hx).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a, hx, b, hb, hab⟩

private lemma g4_copy_of_fin {V : Type*} {G : SimpleGraph V} (f : Fin 7 → V)
    (hinj : Function.Injective f) (h01 : G.Adj (f 0) (f 1)) (h02 : G.Adj (f 0) (f 2))
    (h13 : G.Adj (f 1) (f 3)) (h14 : G.Adj (f 1) (f 4)) (h25 : G.Adj (f 2) (f 5))
    (h26 : G.Adj (f 2) (f 6)) : g4Graph ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide) | exact h01 | exact h01.symm | exact h02 | exact h02.symm
    | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h25 | exact h25.symm
    | exact h26 | exact h26.symm

private lemma g4Prime_copy_of_fin {V : Type*} {G : SimpleGraph V} (f : Fin 8 → V)
    (hinj : Function.Injective f) (h01 : G.Adj (f 0) (f 1)) (h02 : G.Adj (f 0) (f 2))
    (h13 : G.Adj (f 1) (f 3)) (h14 : G.Adj (f 1) (f 4)) (h25 : G.Adj (f 2) (f 5))
    (h26 : G.Adj (f 2) (f 6)) (h37 : G.Adj (f 3) (f 7)) : g4PrimeGraph ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide) | exact h01 | exact h01.symm | exact h02 | exact h02.symm
    | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h25 | exact h25.symm
    | exact h26 | exact h26.symm | exact h37 | exact h37.symm

private lemma g4Prime_copy_of_perm {V : Type*} {G : SimpleGraph V} (f : Fin 7 → V)
    (hfinj : Function.Injective f) (w : V) (hw : w ∉ Set.range f)
    (p : Fin 7 → Fin 7) (hpinj : Function.Injective p)
    (h01 : G.Adj (f (p 0)) (f (p 1))) (h02 : G.Adj (f (p 0)) (f (p 2)))
    (h13 : G.Adj (f (p 1)) (f (p 3))) (h14 : G.Adj (f (p 1)) (f (p 4)))
    (h25 : G.Adj (f (p 2)) (f (p 5))) (h26 : G.Adj (f (p 2)) (f (p 6)))
    (h3w : G.Adj (f (p 3)) w) : g4PrimeGraph ⊑ G := by
  let g : Fin 8 → V := fun i ↦ if hi : i.1 < 7 then f (p ⟨i.1, hi⟩) else w
  refine g4Prime_copy_of_fin g (fun x y hxy ↦ ?_) h01 h02 h13 h14 h25 h26 h3w
  rcases lt_or_ge x.1 7 with hx | hx <;> rcases lt_or_ge y.1 7 with hy | hy
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have := hpinj (hfinj hxy)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · simp only [g, hx, show ¬ y.1 < 7 by omega, ↓reduceDIte] at hxy
    exact absurd ⟨_, hxy⟩ hw
  · simp only [g, show ¬ x.1 < 7 by omega, hy, ↓reduceDIte] at hxy
    exact absurd ⟨_, hxy.symm⟩ hw
  · exact Fin.ext (by omega)

private lemma g4DoublePrime_copy_of_fin {V : Type*} {G : SimpleGraph V} (f : Fin 7 → V)
    (hinj : Function.Injective f) (h01 : G.Adj (f 0) (f 1)) (h02 : G.Adj (f 0) (f 2))
    (h13 : G.Adj (f 1) (f 3)) (h14 : G.Adj (f 1) (f 4)) (h25 : G.Adj (f 2) (f 5))
    (h26 : G.Adj (f 2) (f 6)) (h35 : G.Adj (f 3) (f 5)) : g4DoublePrimeGraph ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide) | exact h01 | exact h01.symm | exact h02 | exact h02.symm
    | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h25 | exact h25.symm
    | exact h26 | exact h26.symm | exact h35 | exact h35.symm

private lemma cross_perm_inj (i j : Fin 7) (hi : i = 3 ∨ i = 4) (hj : j = 5 ∨ j = 6) :
    Function.Injective (fun x : Fin 7 ↦ match x with
      | 0 => 0 | 1 => 1 | 2 => 2
      | 3 => i | 4 => if i = 3 then 4 else 3
      | 5 => j | 6 => if j = 5 then 6 else 5) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

private lemma fin7_le2 : ∀ u : Fin 7, u.1 ≤ 2 → u = 0 ∨ u = 1 ∨ u = 2 := by decide

private lemma fin7_ge3 : ∀ u : Fin 7, 3 ≤ u.1 → u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by decide

private lemma dgc_ge_seven_of_g4_copy {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (hmax : G.maxDegree ≤ 3)
    (hno_adj3 : ¬ ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂)
    (hno_3deg2 : ¬ ∃ v v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v v₃ ∧
      3 ≤ G.degree v ∧ 2 ≤ G.degree v₁ ∧ 2 ≤ G.degree v₂ ∧ 2 ≤ G.degree v₃)
    (hnotG4 : ¬ Nonempty (G ≃g g4Graph)) (hcopy : g4Graph ⊑ G) :
    7 ≤ dgc G := by
  classical
  obtain ⟨f⟩ := hcopy
  have hfinj : Function.Injective f := f.injective
  have hadj : ∀ a b : Fin 7, g4Graph.Adj a b → G.Adj (f a) (f b) := fun a b h ↦ f.toHom.map_adj h
  have h01 := hadj 0 1 (by simp); have h02 := hadj 0 2 (by simp)
  have h13 := hadj 1 3 (by simp); have h14 := hadj 1 4 (by simp)
  have h25 := hadj 2 5 (by simp); have h26 := hadj 2 6 (by simp)
  have hnbr1 : G.neighborFinset (f 1) = {f 0, f 3, f 4} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact h01.symm
      · exact h13
      · exact h14
    · rw [Finset.card_insert_of_notMem (by simp [hfinj.ne_iff]),
        Finset.card_pair (hfinj.ne (by decide)), card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree _).trans hmax
  have hnbr2 : G.neighborFinset (f 2) = {f 0, f 5, f 6} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact h02.symm
      · exact h25
      · exact h26
    · rw [Finset.card_insert_of_notMem (by simp [hfinj.ne_iff]),
        Finset.card_pair (hfinj.ne (by decide)), card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree _).trans hmax
  have hd1 : G.degree (f 1) = 3 := by
    rw [← card_neighborFinset_eq_degree, hnbr1,
      Finset.card_insert_of_notMem (by simp [hfinj.ne_iff]),
      Finset.card_pair (hfinj.ne (by decide))]
  have hdeg0_lt3 : G.degree (f 0) < 3 := by
    by_contra hge
    exact hno_adj3 ⟨f 0, f 1, h01, by omega, by omega⟩
  have hnbr0 : G.neighborFinset (f 0) = {f 1, f 2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact h01
      · exact h02
    · rw [Finset.card_pair (hfinj.ne (by decide)), card_neighborFinset_eq_degree]
      omega
  have hadj_range : ∀ {i : Fin 7} {y : V}, i.1 ≤ 2 → G.Adj (f i) y → y ∈ Set.range f := by
    intro i y hi hadjy
    have hym : y ∈ G.neighborFinset (f i) := (mem_neighborFinset G _ _).mpr hadjy
    rcases fin7_le2 i hi with rfl | rfl | rfl
    · rw [hnbr0] at hym; simp only [Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [hnbr1] at hym; simp only [Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [hnbr2] at hym; simp only [Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  by_cases hex_edge : ∃ a b : Fin 7, G.Adj (f a) (f b) ∧ ¬ g4Graph.Adj a b
  · obtain ⟨a, b, hab_G, hab_not⟩ := hex_edge
    have hnot012 : ∀ {c d : Fin 7}, G.Adj (f c) (f d) → ¬ g4Graph.Adj c d → 3 ≤ c.1 := by
      intro c d hcd hnc
      by_contra hlt
      have hcd' : f d ∈ G.neighborFinset (f c) := (mem_neighborFinset G _ _).mpr hcd
      rcases fin7_le2 c (by omega) with rfl | rfl | rfl
      · rw [hnbr0] at hcd'; simp only [Finset.mem_insert, Finset.mem_singleton] at hcd'
        rcases hcd' with h | h <;>
          [obtain rfl := hfinj h; obtain rfl := hfinj h] <;> exact hnc (by simp)
      · rw [hnbr1] at hcd'; simp only [Finset.mem_insert, Finset.mem_singleton] at hcd'
        rcases hcd' with h | h | h <;>
          [obtain rfl := hfinj h; obtain rfl := hfinj h; obtain rfl := hfinj h] <;>
          exact hnc (by simp)
      · rw [hnbr2] at hcd'; simp only [Finset.mem_insert, Finset.mem_singleton] at hcd'
        rcases hcd' with h | h | h <;>
          [obtain rfl := hfinj h; obtain rfl := hfinj h; obtain rfl := hfinj h] <;>
          exact hnc (by simp)
    have ha3 : 3 ≤ a.1 := hnot012 hab_G hab_not
    have hb3 : 3 ≤ b.1 := hnot012 hab_G.symm fun h ↦ hab_not h.symm
    have hab_ne : a ≠ b := fun h ↦ hab_G.ne (congrArg f h)
    have hdeg_ge2_of_adj : ∀ {x y z : V}, y ≠ z → G.Adj x y → G.Adj x z → 2 ≤ G.degree x :=
      fun {x y z} hyz hxy hxz ↦ by
        rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hyz]
        exact Finset.card_le_card fun w hw ↦ by
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hxy
          · exact (Finset.mem_singleton.mp hw') ▸ hxz
    have hdeg0_2 : 2 ≤ G.degree (f 0) := hdeg_ge2_of_adj (hfinj.ne (by decide)) h01 h02
    have hd2 : 3 ≤ G.degree (f 2) := by
      rw [← card_neighborFinset_eq_degree, hnbr2,
        Finset.card_insert_of_notMem (by simp [hfinj.ne_iff]),
        Finset.card_pair (hfinj.ne (by decide))]
    by_cases h34 : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
    · have hG34 : G.Adj (f 3) (f 4) := h34.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hab_G)
        fun ⟨h1, h2⟩ ↦ (h1 ▸ h2 ▸ hab_G).symm
      exfalso
      exact hno_3deg2 ⟨f 1, f 0, f 3, f 4, hfinj.ne (by decide), hfinj.ne (by decide),
        hfinj.ne (by decide), h01.symm, h13, h14, hd1.ge, hdeg0_2,
        hdeg_ge2_of_adj (hfinj.ne (by decide)) h13.symm hG34,
        hdeg_ge2_of_adj (hfinj.ne (by decide)) h14.symm hG34.symm⟩
    · by_cases h56 : (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5)
      · have hG56 : G.Adj (f 5) (f 6) := h56.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hab_G)
          fun ⟨h1, h2⟩ ↦ (h1 ▸ h2 ▸ hab_G).symm
        exfalso
        exact hno_3deg2 ⟨f 2, f 0, f 5, f 6, hfinj.ne (by decide), hfinj.ne (by decide),
          hfinj.ne (by decide), h02.symm, h25, h26, hd2, hdeg0_2,
          hdeg_ge2_of_adj (hfinj.ne (by decide)) h25.symm hG56,
          hdeg_ge2_of_adj (hfinj.ne (by decide)) h26.symm hG56.symm⟩
      · have hcross : ∃ i j : Fin 7, (i = 3 ∨ i = 4) ∧ (j = 5 ∨ j = 6) ∧ G.Adj (f i) (f j) := by
          rcases fin7_ge3 a ha3 with rfl | rfl | rfl | rfl <;>
            rcases fin7_ge3 b hb3 with rfl | rfl | rfl | rfl <;> first
            | exact (hab_ne rfl).elim
            | exact (h34 (by decide)).elim
            | exact (h56 (by decide)).elim
            | exact ⟨_, _, by decide, by decide, hab_G⟩
            | exact ⟨_, _, by decide, by decide, hab_G.symm⟩
        obtain ⟨i, j, hi, hj, hij⟩ := hcross
        let p : Fin 7 → Fin 7
          | 0 => 0 | 1 => 1 | 2 => 2
          | 3 => i | 4 => if i = 3 then 4 else 3
          | 5 => j | 6 => if j = 5 then 6 else 5
        let g : Fin 7 → V := fun x ↦ f (p x)
        have hginj : Function.Injective g := hfinj.comp (cross_perm_inj i j hi hj)
        have hg13 : G.Adj (g 1) (g 3) := by rcases hi with rfl | rfl <;> [exact h13; exact h14]
        have hg14 : G.Adj (g 1) (g 4) := by
          rcases hi with rfl | rfl <;> simp only [g, p] <;> [exact h14; exact h13]
        have hg25 : G.Adj (g 2) (g 5) := by rcases hj with rfl | rfl <;> [exact h25; exact h26]
        have hg26 : G.Adj (g 2) (g 6) := by
          rcases hj with rfl | rfl <;> simp only [g, p] <;> [exact h26; exact h25]
        have hc2 : g4DoublePrimeGraph ⊑ G :=
          g4DoublePrime_copy_of_fin g hginj h01 h02 hg13 hg14 hg25 hg26 hij
        have hle := observation_r2_to_dgc isProlific_g4DoublePrimeGraph hprof ⟨le_rfl,
          (iterLineGraphZeroIso _).isContained.trans
            (hc2.trans (iterLineGraphZeroIso G).symm.isContained)⟩
        rw [g4DoublePrimeGraph_dgc.1] at hle; linarith
  · push Not at hex_edge
    have hsurj : ¬ Function.Surjective f := fun hf_surj ↦ hnotG4 ⟨Iso.symm
      ⟨Equiv.ofBijective f ⟨hfinj, hf_surj⟩, fun {a b} ↦
        ⟨fun h ↦ hex_edge a b h, fun h ↦ hadj a b h⟩⟩⟩
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ Finset.univ.image f := by
      by_contra h; push Not at h
      exact hsurj fun x ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp (h x); ⟨a, ha⟩
    obtain ⟨u, hu, w, hw, huw⟩ :=
      walk_exists_exit_set (Finset.univ.image f) ((isProlific_iff.mp hprof).1 (f 0) w₀).some
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩) hw₀
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    have hw_not : w ∉ Set.range f := fun ⟨k, hk⟩ ↦
      hw (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have ha3 : 3 ≤ a.1 := by
      by_contra hlt
      exact hw_not (hadj_range (by omega) huw)
    have hprime : g4PrimeGraph ⊑ G := by
      rcases fin7_ge3 a ha3 with rfl | rfl | rfl | rfl
      · exact g4Prime_copy_of_perm f hfinj w hw_not
          (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6)
          (by decide) h01 h02 h13 h14 h25 h26 huw
      · exact g4Prime_copy_of_perm f hfinj w hw_not
          (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6)
          (by decide) h01 h02 h14 h13 h25 h26 huw
      · exact g4Prime_copy_of_perm f hfinj w hw_not
          (fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 6 | 5 => 3 | 6 => 4)
          (by decide) h02 h01 h25 h26 h13 h14 huw
      · exact g4Prime_copy_of_perm f hfinj w hw_not
          (fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 5 | 5 => 3 | 6 => 4)
          (by decide) h02 h01 h26 h25 h13 h14 huw
    have hle := observation_r2_to_dgc isProlific_g4PrimeGraph hprof ⟨le_rfl,
      (iterLineGraphZeroIso _).isContained.trans
        (hprime.trans (iterLineGraphZeroIso G).symm.isContained)⟩
    rwa [g4PrimeGraph_dgc.1] at hle

private lemma cycle4_step : ∀ ix iz iy : Fin 4,
    (SimpleGraph.cycleGraph 4).Adj ix iz →
    (SimpleGraph.cycleGraph 4).Adj iz iy → ix ≠ iy →
    (SimpleGraph.cycleGraph 4).Adj iy (iz + 2) ∧
    (SimpleGraph.cycleGraph 4).Adj (iz + 2) ix ∧
    ix ≠ iz ∧ ix ≠ iy ∧ ix ≠ iz + 2 ∧ iz ≠ iy ∧ iz ≠ iz + 2 ∧ iy ≠ iz + 2 := by
  decide

private lemma cycle4_mem : ∀ ix iz iy u : Fin 4,
    (SimpleGraph.cycleGraph 4).Adj ix iz →
    (SimpleGraph.cycleGraph 4).Adj iz iy → ix ≠ iy →
    u = ix ∨ u = iz ∨ u = iy ∨ u = iz + 2 := by
  decide

private lemma iso_hsGraph_of_cycle4 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S : Set V} (hpendant : ∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)
    (iso : G.induce S ≃g SimpleGraph.cycleGraph 4) {x y z : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hzS : z ∈ S) (hxy : x ≠ y) (hdx : G.degree x = 3) (hdy : G.degree y = 3)
    (hxz : G.Adj x z) (hzy : G.Adj z y)
    (hno_adj3 : ¬ ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂) :
    Nonempty (G ≃g hsGraph) := by
  classical
  let ix : Fin 4 := iso ⟨x, hxS⟩
  let iy : Fin 4 := iso ⟨y, hyS⟩
  let iz : Fin 4 := iso ⟨z, hzS⟩
  have hcyc_xz : (SimpleGraph.cycleGraph 4).Adj ix iz :=
    (iso.map_rel_iff (a := ⟨x, hxS⟩) (b := ⟨z, hzS⟩)).mpr hxz
  have hcyc_zy : (SimpleGraph.cycleGraph 4).Adj iz iy :=
    (iso.map_rel_iff (a := ⟨z, hzS⟩) (b := ⟨y, hyS⟩)).mpr hzy
  have hixy : ix ≠ iy := fun h ↦ hxy (congrArg Subtype.val (iso.injective h))
  let iz' : Fin 4 := iz + 2
  have hstep := cycle4_step ix iz iy hcyc_xz hcyc_zy hixy
  let z' : V := (iso.symm iz').1
  have hz'S : z' ∈ S := (iso.symm iz').2
  have hxz' : G.Adj x z' := by
    have h := (iso.symm.map_rel_iff (a := iz') (b := ix)).mpr hstep.2.1
    change G.Adj z' (iso.symm ix).1 at h
    rw [show ix = iso ⟨x, hxS⟩ from rfl, iso.symm_apply_apply] at h
    exact h.symm
  have hyz' : G.Adj y z' := by
    have h := (iso.symm.map_rel_iff (a := iy) (b := iz')).mpr hstep.1
    change G.Adj (iso.symm iy).1 z' at h
    rw [show iy = iso ⟨y, hyS⟩ from rfl, iso.symm_apply_apply] at h
    exact h
  have hzy_ne : z ≠ y := hzy.ne
  have hz'x : z' ≠ x := hxz'.ne.symm
  have hz'y : z' ≠ y := hyz'.ne.symm
  have hzz' : z ≠ z' := fun h ↦ hstep.2.2.2.2.2.2.1 (by
    have hz_eq : (⟨z, hzS⟩ : S) = iso.symm iz' := Subtype.ext h
    have := congrArg iso hz_eq
    rw [iso.apply_symm_apply] at this
    exact this)
  have hnot_adj_xy : ¬ G.Adj x y := fun h ↦ hno_adj3 ⟨x, y, h, hdx.ge, hdy.ge⟩
  have hdeg2_common : ∀ u : V, G.Adj x u → G.Adj y u → G.degree u = 2 := fun u hxu hyu ↦ by
    have h2 : 2 ≤ G.degree u := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hxy]
      exact Finset.card_le_card fun w hw ↦ by
        rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxu.symm
        · exact (Finset.mem_singleton.mp hw') ▸ hyu.symm
    have h3 : G.degree u < 3 := by
      by_contra hge
      exact hno_adj3 ⟨x, u, hxu, hdx.ge, by omega⟩
    omega
  have hz_deg2 : G.degree z = 2 := hdeg2_common z hxz hzy.symm
  have hz'_deg2 : G.degree z' = 2 := hdeg2_common z' hxz' hyz'
  have hnbr_z : G.neighborFinset z = {x, y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset G _ _).mpr hxz.symm,
      Finset.singleton_subset_iff.mpr ((mem_neighborFinset G _ _).mpr hzy)⟩)
    (by rw [card_neighborFinset_eq_degree, hz_deg2, Finset.card_pair hxy])).symm
  have hnbr_z' : G.neighborFinset z' = {x, y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset G _ _).mpr hxz'.symm,
      Finset.singleton_subset_iff.mpr ((mem_neighborFinset G _ _).mpr hyz'.symm)⟩)
    (by rw [card_neighborFinset_eq_degree, hz'_deg2, Finset.card_pair hxy])).symm
  have hnot_adj_zz' : ¬ G.Adj z z' := fun h ↦ by
    have hm : z' ∈ G.neighborFinset z := (mem_neighborFinset G _ _).mpr h
    rw [hnbr_z] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hz'x hz'y
  have hS_cov : ∀ u ∈ S, u = x ∨ u = z ∨ u = y ∨ u = z' := fun u hu ↦ by
    have hmem := cycle4_mem ix iz iy (iso ⟨u, hu⟩) hcyc_xz hcyc_zy hixy
    rcases hmem with h | h | h | h
    · left; exact congrArg Subtype.val (iso.injective h)
    · right; left; exact congrArg Subtype.val (iso.injective h)
    · right; right; left; exact congrArg Subtype.val (iso.injective h)
    · right; right; right
      have hu_eq := congrArg iso.symm h
      rw [iso.symm_apply_apply] at hu_eq
      exact congrArg Subtype.val hu_eq
  have hpend_uniq : ∀ (a : V), a = x ∨ a = y → G.degree a = 3 → G.Adj a z → G.Adj a z' →
      ∃ w ∉ S, G.degree w = 1 ∧ G.Adj a w ∧ ∀ w' ∉ S, G.Adj a w' → w' = w := by
    intro a ha hda haz haz'
    have hcard1 : (G.neighborFinset a \ {z, z'}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
        ⟨(mem_neighborFinset G _ _).mpr haz,
         Finset.singleton_subset_iff.mpr ((mem_neighborFinset G _ _).mpr haz')⟩),
        Finset.card_pair hzz', card_neighborFinset_eq_degree, hda]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hw_mem := hw_eq ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      at hw_mem
    obtain ⟨haw, hnz, hnz'⟩ := hw_mem
    have hwS : w ∉ S := fun hwS ↦ by
      rcases hS_cov w hwS with hwx | hwz | hwy | hwz'
      · rw [hwx] at haw
        rcases ha with rfl | rfl
        · exact G.loopless.irrefl _ haw
        · exact hnot_adj_xy haw.symm
      · exact hnz hwz
      · rw [hwy] at haw
        rcases ha with rfl | rfl
        · exact hnot_adj_xy haw
        · exact G.loopless.irrefl _ haw
      · exact hnz' hwz'
    refine ⟨w, hwS, (hpendant w hwS).1, haw, fun w' hw'S haw' ↦ ?_⟩
    have hw'nz : w' ≠ z := fun h ↦ hw'S (h ▸ hzS)
    have hw'nz' : w' ≠ z' := fun h ↦ hw'S (h ▸ hz'S)
    exact Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G _ _).mpr haw', fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim hw'nz hw'nz'⟩)
  obtain ⟨w₁, hw1S, hdw1, hxw1, hw1_uniq⟩ := hpend_uniq x (.inl rfl) hdx hxz hxz'
  obtain ⟨w₂, hw2S, hdw2, hyw2, hw2_uniq⟩ := hpend_uniq y (.inr rfl) hdy hzy.symm hyz'
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw1
    exact hxy ((hu x hxw1.symm).trans (hu y (h ▸ hyw2.symm)).symm)
  have hw_adj_only : ∀ {w a : V}, G.degree w = 1 → G.Adj a w → ∀ u, G.Adj w u ↔ u = a :=
    fun {w a} hdw haw u ↦ by
      obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw
      exact ⟨fun h ↦ (hu u h).trans (hu a haw.symm).symm, fun h ↦ h ▸ haw.symm⟩
  let g4 : Fin 4 → V | 0 => x | 1 => z | 2 => y | 3 => z'
  have hg4_mem : ∀ i : Fin 4, g4 i ∈ S := fun i ↦ by
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first
      | exact hxS | exact hzS | exact hyS | exact hz'S | omega
  have hg4_inj : Function.Injective g4 := fun i j hij ↦ by
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;>
      dsimp only [g4] at hij <;> first
      | rfl | omega
      | exact absurd hij hxz.ne | exact absurd hij hxy | exact absurd hij hxz'.ne
      | exact absurd hij.symm hxz.ne | exact absurd hij hzy_ne | exact absurd hij hzz'
      | exact absurd hij.symm hxy | exact absurd hij.symm hzy_ne | exact absurd hij hyz'.ne
      | exact absurd hij.symm hxz'.ne | exact absurd hij.symm hzz' | exact absurd hij.symm hyz'.ne
  let enc : Fin 6 → Fin 4 ⊕ Fin 2
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1
  have henc_inj : Function.Injective enc := by decide
  let dec : Fin 4 ⊕ Fin 2 → V := Sum.elim g4 (fun k ↦ if k = 0 then w₁ else w₂)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hdec_inj : Function.Injective dec := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hg4_inj hab)
    · exfalso; rcases hfin2 b with rfl | rfl
      · change g4 a = w₁ at hab; exact hw1S (hab ▸ hg4_mem a)
      · change g4 a = w₂ at hab; exact hw2S (hab ▸ hg4_mem a)
    · exfalso; rcases hfin2 a with rfl | rfl
      · change w₁ = g4 b at hab; exact hw1S (hab.symm ▸ hg4_mem b)
      · change w₂ = g4 b at hab; exact hw2S (hab.symm ▸ hg4_mem b)
    · rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rfl
      · change w₁ = w₂ at hab; exact absurd hab hw12
      · change w₂ = w₁ at hab; exact absurd hab.symm hw12
      · rfl
  let f : Fin 6 → V | 0 => x | 1 => z | 2 => y | 3 => z' | 4 => w₁ | 5 => w₂
  have hf_eq : ∀ i : Fin 6, f i = dec (enc i) := fun i ↦ by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  have hfinj : Function.Injective f := fun i j hij ↦ by
    rw [hf_eq i, hf_eq j] at hij
    exact henc_inj (hdec_inj hij)
  have hfsurj : Function.Surjective f := fun u ↦ by
    by_cases huS : u ∈ S
    · rcases hS_cov u huS with rfl | huz | rfl | huz'
      · exact ⟨0, rfl⟩
      · exact ⟨1, huz.symm⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, huz'.symm⟩
    · obtain ⟨_, v, hvS, huv⟩ := hpendant u huS
      rcases hS_cov v hvS with rfl | hvz | rfl | hvz'
      · exact ⟨4, (hw1_uniq u huS huv.symm).symm⟩
      · exfalso
        rw [hvz] at huv
        have hm : u ∈ G.neighborFinset z := (mem_neighborFinset G _ _).mpr huv.symm
        rw [hnbr_z] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ huS (h ▸ hxS)) (fun h ↦ huS (h ▸ hyS))
      · exact ⟨5, (hw2_uniq u huS huv.symm).symm⟩
      · exfalso
        rw [hvz'] at huv
        have hm : u ∈ G.neighborFinset z' := (mem_neighborFinset G _ _).mpr huv.symm
        rw [hnbr_z'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ huS (h ▸ hxS)) (fun h ↦ huS (h ▸ hyS))
  refine ⟨Iso.symm ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (f a) (f b) ↔ hsGraph.Adj a b
  have hw1_only := hw_adj_only hdw1 hxw1
  have hw2_only := hw_adj_only hdw2 hyw2
  have hadj_w1 : ∀ u : Fin 6, G.Adj (f u) w₁ ↔ u = 0 := fun u ↦
    (G.adj_comm (f u) w₁).trans ((hw1_only (f u)).trans (hfinj.eq_iff (a := u) (b := 0)))
  have hadj_w2 : ∀ u : Fin 6, G.Adj (f u) w₂ ↔ u = 2 := fun u ↦
    (G.adj_comm (f u) w₂).trans ((hw2_only (f u)).trans (hfinj.eq_iff (a := u) (b := 2)))
  have h1w_adj : ∀ u : Fin 6, G.Adj w₁ (f u) ↔ u = 0 := fun u ↦
    (hw1_only (f u)).trans (hfinj.eq_iff (a := u) (b := 0))
  have h2w_adj : ∀ u : Fin 6, G.Adj w₂ (f u) ↔ u = 2 := fun u ↦
    (hw2_only (f u)).trans (hfinj.eq_iff (a := u) (b := 2))
  have hfin6 : ∀ u : Fin 6, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by decide
  rcases hfin6 a with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true hxz (by decide)
    · exact iff_of_false hnot_adj_xy (by decide)
    · exact iff_of_true hxz' (by decide)
    · rw [show f 4 = w₁ from rfl, hadj_w1 0]; decide
    · rw [show f 5 = w₂ from rfl, hadj_w2 0]; decide
  · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true hxz.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true hzy (by decide)
    · exact iff_of_false hnot_adj_zz' (by decide)
    · rw [show f 4 = w₁ from rfl, hadj_w1 1]; decide
    · rw [show f 5 = w₂ from rfl, hadj_w2 1]; decide
  · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_false (fun h ↦ hnot_adj_xy h.symm) (by decide)
    · exact iff_of_true hzy.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true hyz' (by decide)
    · rw [show f 4 = w₁ from rfl, hadj_w1 2]; decide
    · rw [show f 5 = w₂ from rfl, hadj_w2 2]; decide
  · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true hxz'.symm (by decide)
    · exact iff_of_false (fun h ↦ hnot_adj_zz' h.symm) (by decide)
    · exact iff_of_true hyz'.symm (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · rw [show f 4 = w₁ from rfl, hadj_w1 3]; decide
    · rw [show f 5 = w₂ from rfl, hadj_w2 3]; decide
  · rw [show f 4 = w₁ from rfl, h1w_adj b]
    fin_cases b <;> decide
  · rw [show f 5 = w₂ from rfl, h2w_adj b]
    fin_cases b <;> decide

private lemma g4_copy_of_path_core {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (S : Set V) (hS_deg : ∀ v, 2 ≤ G.degree v → v ∈ S)
    (hacyc : (G.induce S).IsAcyclic) {x y z : V} (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S)
    (hxy : x ≠ y) (hdx : G.degree x = 3) (hdy : G.degree y = 3)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hnot_adj_xy : ¬ G.Adj x y) :
    g4Graph ⊑ G := by
  classical
  have hz_x : x ≠ z := hxz.ne
  have hz_y : y ≠ z := hzy.ne.symm
  have hcx : (G.neighborFinset x \ {z}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((mem_neighborFinset G _ _).mpr hxz)), Finset.card_singleton,
      card_neighborFinset_eq_degree, hdx]
  have hcy : (G.neighborFinset y \ {z}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((mem_neighborFinset G _ _).mpr hzy.symm)), Finset.card_singleton,
      card_neighborFinset_eq_degree, hdy]
  obtain ⟨a₁, a₂, ha12, hSa⟩ := Finset.card_eq_two.mp hcx
  obtain ⟨b₁, b₂, hb12, hSb⟩ := Finset.card_eq_two.mp hcy
  have ha_mem : ∀ {a : V}, a ∈ ({a₁, a₂} : Finset V) → G.Adj x a ∧ a ≠ z := fun ha ↦ by
    have hm := hSa ▸ ha
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hm
    exact hm
  have hb_mem : ∀ {b : V}, b ∈ ({b₁, b₂} : Finset V) → G.Adj y b ∧ b ≠ z := fun hb ↦ by
    have hm := hSb ▸ hb
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hm
    exact hm
  obtain ⟨hxa1, ha1z⟩ := ha_mem (a := a₁) (by simp)
  obtain ⟨hxa2, ha2z⟩ := ha_mem (a := a₂) (by simp)
  obtain ⟨hyb1, hb1z⟩ := hb_mem (b := b₁) (by simp)
  obtain ⟨hyb2, hb2z⟩ := hb_mem (b := b₂) (by simp)
  have hno_common : ∀ {w : V}, G.Adj x w → G.Adj y w → w ≠ z → False := fun {w} hxw hyw hwz ↦ by
    have h2 : 2 ≤ G.degree w := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hxy]
      exact Finset.card_le_card fun u hu ↦ by
        rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hxw.symm
        · exact (Finset.mem_singleton.mp hu') ▸ hyw.symm
    have hwS : w ∈ S := hS_deg w h2
    let sx : ↥S := ⟨x, hxS⟩; let sy : ↥S := ⟨y, hyS⟩
    let sz : ↥S := ⟨z, hzS⟩; let sw : ↥S := ⟨w, hwS⟩
    have h1x : (G.induce S).Adj sx sz := hxz
    have h1y : (G.induce S).Adj sz sy := hzy
    have h2x : (G.induce S).Adj sx sw := hxw
    have h2y : (G.induce S).Adj sw sy := hyw.symm
    let p₁ : (G.induce S).Walk sx sy := .cons h1x (.cons h1y .nil)
    let p₂ : (G.induce S).Walk sx sy := .cons h2x (.cons h2y .nil)
    have hne_xy : sx ≠ sy := fun h ↦ hxy (congrArg Subtype.val h)
    have hp1 : p₁.IsPath := by
      rw [Walk.isPath_def]; simp [p₁, h1x.ne, h1y.ne, hne_xy]
    have hp2 : p₂.IsPath := by
      rw [Walk.isPath_def]; simp [p₂, h2x.ne, h2y.ne, hne_xy]
    have heq := congrArg (fun q : (G.induce S).Path sx sy ↦ (q : (G.induce S).Walk sx sy).support)
      ((hacyc.subsingleton_path sx sy).elim ⟨p₁, hp1⟩ ⟨p₂, hp2⟩)
    simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.cons.injEq, Subtype.ext_iff]
      at heq
    exact hwz heq.2.1.symm
  have ha1_y : a₁ ≠ y := fun h ↦ hnot_adj_xy (h ▸ hxa1)
  have ha2_y : a₂ ≠ y := fun h ↦ hnot_adj_xy (h ▸ hxa2)
  have hb1_x : b₁ ≠ x := fun h ↦ hnot_adj_xy (h ▸ hyb1.symm)
  have hb2_x : b₂ ≠ x := fun h ↦ hnot_adj_xy (h ▸ hyb2.symm)
  have ha1b1 : a₁ ≠ b₁ := fun h ↦ hno_common hxa1 (h ▸ hyb1) ha1z
  have ha1b2 : a₁ ≠ b₂ := fun h ↦ hno_common hxa1 (h ▸ hyb2) ha1z
  have ha2b1 : a₂ ≠ b₁ := fun h ↦ hno_common hxa2 (h ▸ hyb1) ha2z
  have ha2b2 : a₂ ≠ b₂ := fun h ↦ hno_common hxa2 (h ▸ hyb2) ha2z
  let f : Fin 7 → V | 0 => z | 1 => x | 2 => y | 3 => a₁ | 4 => a₂ | 5 => b₁ | 6 => b₂
  refine g4_copy_of_fin f (fun i j hij ↦ ?_) hxz.symm hzy hxa1 hxa2 hyb1 hyb2
  fin_cases i <;> fin_cases j <;> simp only [f] at hij <;> first
    | rfl
    | exact absurd hij hz_x.symm | exact absurd hij hz_y.symm | exact absurd hij ha1z.symm
    | exact absurd hij ha2z.symm | exact absurd hij hb1z.symm | exact absurd hij hb2z.symm
    | exact absurd hij.symm hz_x.symm | exact absurd hij hxy | exact absurd hij hxa1.ne
    | exact absurd hij hxa2.ne | exact absurd hij hb1_x.symm | exact absurd hij hb2_x.symm
    | exact absurd hij.symm hz_y.symm | exact absurd hij.symm hxy | exact absurd hij ha1_y
    | exact absurd hij ha2_y | exact absurd hij hyb1.ne | exact absurd hij hyb2.ne
    | exact absurd hij.symm ha1z.symm | exact absurd hij.symm hxa1.ne | exact absurd hij.symm ha1_y
    | exact absurd hij ha12 | exact absurd hij ha1b1 | exact absurd hij ha1b2
    | exact absurd hij.symm ha2z.symm | exact absurd hij.symm hxa2.ne | exact absurd hij.symm ha2_y
    | exact absurd hij.symm ha12 | exact absurd hij ha2b1 | exact absurd hij ha2b2
    | exact absurd hij.symm hb1z.symm | exact absurd hij.symm hb1_x.symm
      | exact absurd hij.symm hyb1.ne
    | exact absurd hij.symm ha1b1 | exact absurd hij.symm ha2b1 | exact absurd hij hb12
    | exact absurd hij.symm hb2z.symm | exact absurd hij.symm hb2_x.symm
      | exact absurd hij.symm hyb2.ne
    | exact absurd hij.symm ha1b2 | exact absurd hij.symm ha2b2 | exact absurd hij.symm hb12

private lemma cycle3_adj_of_ne : ∀ a b : Fin 3, a ≠ b → (SimpleGraph.cycleGraph 3).Adj a b := by
  decide

private lemma cycle_fin_five_distinct {m : ℕ} [NeZero m] (hm : 5 ≤ m) (iz δ : Fin m)
    (hδ : δ = 1 ∨ δ = -1) :
    Function.Injective (fun i : Fin 5 ↦
      match i with
      | 0 => iz + δ + δ
      | 1 => iz + δ
      | 2 => iz
      | 3 => iz - δ
      | 4 => iz - δ - δ) := by
  let off : Fin 5 → Fin m
    | 0 => 0
    | 1 => 1
    | 2 => 1 + 1
    | 3 => 1 + 1 + 1
    | 4 => 1 + 1 + 1 + 1
  have h1val : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hoff_val : ∀ k : Fin 5, (off k).val = k.1 := fun k ↦ by
    rcases k with ⟨_ | _ | _ | _ | _ | _, hk⟩
    · simp [off]
    · exact h1val
    · change ((1 + 1 : Fin m) : ℕ) = 2
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m)]
    · change ((1 + 1 + 1 : Fin m) : ℕ) = 3
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m),
        Nat.mod_eq_of_lt (by omega : 3 < m)]
    · change ((1 + 1 + 1 + 1 : Fin m) : ℕ) = 4
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m),
        Nat.mod_eq_of_lt (by omega : 3 < m), Nat.mod_eq_of_lt (by omega : 4 < m)]
    · omega
  have hoff_inj : Function.Injective off := fun a b hab ↦
    Fin.ext (by simpa [hoff_val] using congrArg Fin.val hab)
  intro i j hij
  dsimp only at hij
  rcases hδ with rfl | rfl
  · let rev : Fin 5 → Fin 5 | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0
    have hrev_inj : Function.Injective rev := by decide
    have hstep : ∀ k : Fin 5, (match k with
        | 0 => iz + 1 + 1 | 1 => iz + 1 | 2 => iz | 3 => iz - 1 | 4 => iz - 1 - 1) =
        (iz - 1 - 1) + off (rev k) := fun k ↦ by
      rcases k with ⟨_ | _ | _ | _ | _ | _, hk⟩
      · simp only [off, rev]; abel
      · simp only [off, rev]; abel
      · simp only [off, rev]; abel
      · simp only [off, rev]; abel
      · simp only [off, rev]; abel
      · omega
    rw [hstep i, hstep j] at hij
    exact hrev_inj (hoff_inj (add_left_cancel hij))
  · have hstep : ∀ k : Fin 5, (match k with
        | 0 => iz + -1 + -1 | 1 => iz + -1 | 2 => iz | 3 => iz - -1 | 4 => iz - -1 - -1) =
        (iz - 1 - 1) + off k := fun k ↦ by
      rcases k with ⟨_ | _ | _ | _ | _ | _, hk⟩
      · simp only [off]; abel
      · simp only [off]; abel
      · simp only [off]; abel
      · simp only [off]; abel
      · simp only [off]; abel
      · omega
    rw [hstep i, hstep j] at hij
    exact hoff_inj (add_left_cancel hij)

private lemma g4_copy_of_cycle_ge5 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S : Set V} (hpendant : ∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)
    {m : ℕ} (hm : 5 ≤ m) (iso : G.induce S ≃g SimpleGraph.cycleGraph m)
    {x y z : V} (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S) (hxy : x ≠ y)
    (hdx : G.degree x = 3) (hdy : G.degree y = 3) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    g4Graph ⊑ G := by
  classical
  have : NeZero m := ⟨by omega⟩
  let ix := iso ⟨x, hxS⟩; let iy := iso ⟨y, hyS⟩; let iz := iso ⟨z, hzS⟩
  have h1val : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  have adj_step : ∀ {a b : Fin m}, (SimpleGraph.cycleGraph m).Adj a b →
      a - b = 1 ∨ b - a = 1 := fun {a b} hab ↦ by
    rw [SimpleGraph.cycleGraph_adj'] at hab
    exact hab.elim (fun h ↦ .inl (Fin.ext (h.trans h1val.symm)))
      (fun h ↦ .inr (Fin.ext (h.trans h1val.symm)))
  have hstep_adj : ∀ a d : Fin m, d = 1 ∨ d = -1 → (SimpleGraph.cycleGraph m).Adj a (a + d) := by
    intro a d hd; rw [SimpleGraph.cycleGraph_adj']
    rcases hd with rfl | rfl
    · right; rw [add_sub_cancel_left]; exact h1val
    · left; rw [show a - (a + -1) = 1 by abel]; exact h1val
  have hixz : (SimpleGraph.cycleGraph m).Adj ix iz :=
    (iso.map_rel_iff (a := ⟨x, hxS⟩) (b := ⟨z, hzS⟩)).mpr hxz
  have hizy : (SimpleGraph.cycleGraph m).Adj iz iy :=
    (iso.map_rel_iff (a := ⟨z, hzS⟩) (b := ⟨y, hyS⟩)).mpr hzy
  let δ : Fin m := ix - iz
  have hδ : δ = 1 ∨ δ = -1 := by
    rcases adj_step hixz with h | h
    · exact .inl h
    · right; rw [← h, neg_sub]
  have hix_eq : ix = iz + δ := by dsimp [δ]; exact (add_sub_cancel iz ix).symm
  have hδ_neg : (-1 : Fin m) ≠ 1 := fun h ↦ by
    have h2 : (1 : Fin m) + 1 = 0 :=
      (congrArg ((1 : Fin m) + ·) h.symm).trans (add_neg_cancel 1)
    have hv := congrArg Fin.val h2
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 + 1 < m)] at hv
    omega
  have hiy_eq : iy = iz - δ := by
    have hixy : ix ≠ iy := fun h ↦ hxy (congrArg Subtype.val (iso.injective h))
    have hiy_d : iy - iz = 1 ∨ iy - iz = -1 := by
      rcases adj_step hizy.symm with h | h
      · exact .inl h
      · right; rw [← h, neg_sub]
    rcases hδ with hδ1 | hδ1
    · have hix1 : ix = iz + 1 := by rw [hix_eq, hδ1]
      rcases hiy_d with h | h
      · exact (hixy (by rw [hix1, ← h]; abel)).elim
      · calc iy = iz + (iy - iz) := by abel
          _ = iz - δ := by rw [h, hδ1]; abel
    · have hix1 : ix = iz - 1 := by rw [hix_eq, hδ1]; abel
      rcases hiy_d with h | h
      · calc iy = iz + (iy - iz) := by abel
          _ = iz - δ := by rw [h, hδ1]; abel
      · exact (hixy (calc
          ix = iz - 1 := hix1
          _ = iz + (iy - iz) := by rw [h]; abel
          _ = iy := by abel)).elim
  let f5 : Fin 5 → Fin m
    | 0 => iz + δ + δ | 1 => iz + δ | 2 => iz | 3 => iz - δ | 4 => iz - δ - δ
  have hinj5 : Function.Injective f5 := cycle_fin_five_distinct hm iz δ hδ
  let ip : Fin m := iz + δ + δ
  let iq : Fin m := iz - δ - δ
  let p : V := (iso.symm ip).1; have hpS : p ∈ S := (iso.symm ip).2
  let q : V := (iso.symm iq).1; have hqS : q ∈ S := (iso.symm iq).2
  have hpx_adj_fin : (SimpleGraph.cycleGraph m).Adj ix ip := by
    rw [hix_eq, show ip = iz + δ + δ from rfl]; exact hstep_adj _ _ hδ
  have hqy_adj_fin : (SimpleGraph.cycleGraph m).Adj iy iq := by
    rw [hiy_eq, show iq = iz - δ - δ from rfl, sub_eq_add_neg (iz - δ) δ]
    exact hstep_adj _ _ (hδ.elim (fun h ↦ .inr (congrArg Neg.neg h))
      (fun h ↦ .inl (by rw [h, neg_neg])))
  have hpx : G.Adj p x := by
    have h := (iso.symm.map_rel_iff (a := ix) (b := ip)).mpr hpx_adj_fin
    change G.Adj (iso.symm ix).1 p at h
    rw [show ix = iso ⟨x, hxS⟩ from rfl, iso.symm_apply_apply] at h
    exact h.symm
  have hqy : G.Adj q y := by
    have h := (iso.symm.map_rel_iff (a := iy) (b := iq)).mpr hqy_adj_fin
    change G.Adj (iso.symm iy).1 q at h
    rw [show iy = iso ⟨y, hyS⟩ from rfl, iso.symm_apply_apply] at h
    exact h.symm
  have hpz_ne : p ≠ z := fun h ↦ by
    have h_eq : f5 0 = f5 2 := by
      have := congrArg iso (Subtype.ext h : (iso.symm ip : ↥S) = ⟨z, hzS⟩)
      rw [iso.apply_symm_apply] at this
      exact this
    exact absurd (@hinj5 0 2 h_eq) (by decide)
  have hqz_ne : q ≠ z := fun h ↦ by
    have h_eq : f5 4 = f5 2 := by
      have := congrArg iso (Subtype.ext h : (iso.symm iq : ↥S) = ⟨z, hzS⟩)
      rw [iso.apply_symm_apply] at this
      exact this
    exact absurd (@hinj5 4 2 h_eq) (by decide)
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
  have hdeg_ind_two : ∀ a : ↥S, (G.induce S).degree a = 2 := fun a ↦ by
    have h2 : (SimpleGraph.cycleGraph m).degree (iso a) = 2 := by
      let isoC : SimpleGraph.cycleGraph m ≃g SimpleGraph.cycleGraph (m' + 3) :=
        { toEquiv := (Fin.castOrderIso hm').toEquiv
          map_rel_iff' := fun {u v} ↦ by
            change (SimpleGraph.cycleGraph (m' + 3)).Adj (Fin.cast hm' u) (Fin.cast hm' v) ↔
              (SimpleGraph.cycleGraph m).Adj u v
            have hL : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : Fin n₁),
                (SimpleGraph.cycleGraph n₂).Adj (Fin.cast h a) (Fin.cast h b) ↔
                  (SimpleGraph.cycleGraph n₁).Adj a b := by rintro n₁ _ rfl _ _; rfl
            exact hL hm' u v }
      rw [← isoC.degree_eq]; exact SimpleGraph.cycleGraph_degree_three_le
    rw [← iso.degree_eq, h2]
  have hpendant_of_S : ∀ {a b c : V} (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S),
      G.degree a = 3 → b ≠ c → G.Adj a b → G.Adj a c →
      ∃ w ∉ S, G.degree w = 1 ∧ G.Adj a w := fun {a b c} haS hbS hcS hda hbc hab hac ↦ by
    have hnbr_S : (G.induce S).neighborFinset ⟨a, haS⟩ = {⟨b, hbS⟩, ⟨c, hcS⟩} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr
          ⟨(mem_neighborFinset (G.induce S) ⟨a, haS⟩ ⟨b, hbS⟩).mpr hab,
           Finset.singleton_subset_iff.mpr
            ((mem_neighborFinset (G.induce S) ⟨a, haS⟩ ⟨c, hcS⟩).mpr hac)⟩)
        (by rw [card_neighborFinset_eq_degree, hdeg_ind_two ⟨a, haS⟩,
              Finset.card_pair (by simp [Subtype.ext_iff, hbc])])).symm
    have hcard1 : (G.neighborFinset a \ {b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
        ⟨(mem_neighborFinset G _ _).mpr hab,
         Finset.singleton_subset_iff.mpr ((mem_neighborFinset G _ _).mpr hac)⟩),
        Finset.card_pair hbc, card_neighborFinset_eq_degree, hda]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hw_mem := hw_eq ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      at hw_mem
    obtain ⟨haw, hnb, hnc⟩ := hw_mem
    have hwS : w ∉ S := fun hwS ↦ by
      have hm : (⟨w, hwS⟩ : ↥S) ∈ (G.induce S).neighborFinset ⟨a, haS⟩ :=
        (mem_neighborFinset (G.induce S) _ _).mpr haw
      rw [hnbr_S] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
      exact hm.elim hnb hnc
    exact ⟨w, hwS, (hpendant w hwS).1, haw⟩
  obtain ⟨w₁, hw1S, hdw1, hxw1⟩ := hpendant_of_S hxS hpS hzS hdx hpz_ne hpx.symm hxz
  obtain ⟨w₂, hw2S, _, hyw2⟩ := hpendant_of_S hyS hqS hzS hdy hqz_ne hqy.symm hzy.symm
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw1
    exact hxy ((hu x hxw1.symm).trans (hu y (h ▸ hyw2.symm)).symm)
  let g5 : Fin 5 → V | 0 => p | 1 => x | 2 => z | 3 => y | 4 => q
  have hg5_eq : ∀ i : Fin 5, g5 i = (iso.symm (f5 i)).1 := fun i ↦ by
    fin_cases i
    · rfl
    · simp only [g5, f5, ← hix_eq, ix]
      exact congrArg Subtype.val (iso.symm_apply_apply ⟨x, hxS⟩).symm
    · simp only [g5, f5, iz]; exact congrArg Subtype.val (iso.symm_apply_apply ⟨z, hzS⟩).symm
    · simp only [g5, f5, ← hiy_eq, iy]
      exact congrArg Subtype.val (iso.symm_apply_apply ⟨y, hyS⟩).symm
    · rfl
  have hg5_inj : Function.Injective g5 := fun i j hij ↦ by
    have hi := hg5_eq i; have hj := hg5_eq j
    rw [hi, hj] at hij
    exact hinj5 (iso.symm.injective (Subtype.ext hij))
  have hg5_mem : ∀ i : Fin 5, g5 i ∈ S := fun i ↦ by
    fin_cases i <;> first | exact hpS | exact hxS | exact hzS | exact hyS | exact hqS
  let enc : Fin 7 → Fin 5 ⊕ Fin 2
    | 0 => .inl 2 | 1 => .inl 1 | 2 => .inl 3 | 3 => .inl 0
    | 4 => .inr 0 | 5 => .inl 4 | 6 => .inr 1
  have henc_inj : Function.Injective enc := by decide
  let dec : Fin 5 ⊕ Fin 2 → V := Sum.elim g5 (fun k ↦ if k = 0 then w₁ else w₂)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hdec_inj : Function.Injective dec := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hg5_inj hab)
    · exfalso; rcases hfin2 b with rfl | rfl
      · change g5 a = w₁ at hab; exact hw1S (hab ▸ hg5_mem a)
      · change g5 a = w₂ at hab; exact hw2S (hab ▸ hg5_mem a)
    · exfalso; rcases hfin2 a with rfl | rfl
      · change w₁ = g5 b at hab; exact hw1S (hab.symm ▸ hg5_mem b)
      · change w₂ = g5 b at hab; exact hw2S (hab.symm ▸ hg5_mem b)
    · rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rfl
      · change w₁ = w₂ at hab; exact absurd hab hw12
      · change w₂ = w₁ at hab; exact absurd hab.symm hw12
      · rfl
  let f : Fin 7 → V | 0 => z | 1 => x | 2 => y | 3 => p | 4 => w₁ | 5 => q | 6 => w₂
  have hf_eq : ∀ i : Fin 7, f i = dec (enc i) := fun i ↦ by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    rw [hf_eq i, hf_eq j] at hij
    exact henc_inj (hdec_inj hij)
  exact g4_copy_of_fin f hf_inj hxz.symm hzy hpx.symm hxw1 hqy.symm hyw2

/-- **Claim 2 (`clm:ge7`, `Maximum_degree.tex:392-394`)**: for every prolific graph
`G ∉ 𝒢₁ ∪ 𝒢₂ ∪ {G₃} ∪ {G₄} ∪ ℋ₄`, we have `7 ≤ dgc G`. -/
theorem claim_ge7 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (h1 : ¬ IsInG1 G) (h2 : ¬ IsInG2 G)
    (h3 : ¬ IsInG3 G) (h4 : ¬ IsInG4 G) : 7 ≤ dgc G := by
  classical
  have hnotG4 : ¬ Nonempty (G ≃g g4Graph) := fun h ↦ h4 (.inl h)
  have hnotH4 : ¬ IsInH4 G := fun h ↦ h4 (.inr h)
  by_cases hdeg4 : 4 ≤ G.maxDegree
  · exact le_trans (by norm_num : (7 : ℚ) ≤ 8) (lemma_deg4_above hprof hdeg4).2
  · have hmax : G.maxDegree = 3 := by
      have := (isProlific_iff.mp hprof).2.1
      omega
    by_cases hadj3 : ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂
    · exact le_trans (by norm_num : (7 : ℚ) ≤ 8) (lemma_deg3_to_deg3 hprof hadj3).2
    · by_cases h3deg2 : ∃ v v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
          G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v v₃ ∧
          3 ≤ G.degree v ∧ 2 ≤ G.degree v₁ ∧ 2 ≤ G.degree v₂ ∧ 2 ≤ G.degree v₃
      · exact le_trans (by norm_num : (7 : ℚ) ≤ 8) (lemma_deg3_to_3deg2 hprof h3deg2).2
      · obtain ⟨hconn, _, _⟩ := isProlific_iff.mp hprof
        have : Nonempty V := hconn.nonempty
        obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
        have hdv₀ : G.degree v₀ = 3 := hv₀.symm ▸ hmax
        have hcard4 : 4 ≤ Fintype.card V := by
          have := G.degree_lt_card_verts v₀
          omega
        let S : Set V := {v : V | 2 ≤ G.degree v}
        have hS_deg : ∀ v : V, 2 ≤ G.degree v → v ∈ S := fun _ hv ↦ hv
        have hpendant : ∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u := fun w hw ↦ by
          have hw_le : G.degree w ≤ 1 := by
            by_contra hge
            exact hw (hS_deg w (by omega))
          have hdw : G.degree w = 1 :=
            le_antisymm hw_le (one_le_deg_of_connected hconn (by omega) w)
          obtain ⟨u, hwu, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw
          have huS : u ∈ S := by
            by_contra hu
            have hu_le : G.degree u ≤ 1 := by
              by_contra hge; exact hu (hS_deg u (by omega))
            have hdu : G.degree u = 1 :=
              le_antisymm hu_le (one_le_deg_of_connected hconn (by omega) u)
            obtain ⟨_, -, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdu
            have hcomp : ∀ {a b : V}, G.Walk a b → a = w ∨ a = u → b = w ∨ b = u := by
              intro a b p
              induction p with
              | nil => exact id
              | @cons a b' c hab' _ ih =>
                intro ha
                refine ih ?_
                rcases ha with rfl | rfl
                · exact .inr (hw_uniq b' hab')
                · exact .inl ((hu_uniq b' hab').trans (hu_uniq w hwu.symm).symm)
            rcases hcomp (hconn w v₀).some (.inl rfl) with rfl | rfl <;> omega
          exact ⟨hdw, u, huS, hwu⟩
        have hsupp_S : ∀ {x y : V} (q : G.Walk x y), q.IsPath → x ∈ S → y ∈ S →
            ∀ z ∈ q.support, z ∈ S := by
          intro x y q
          induction q with
          | nil =>
            intro _ hx _ z hz
            simp only [Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ hx
          | @cons a b c hab q ih =>
            intro hq ha hc z hz
            cases q with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              exact hz.elim (· ▸ ha) (· ▸ hc)
            | @cons _ d _ hbd q' =>
              have hne : a ≠ d := by
                have hnd := hq.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                intro heq; subst heq
                exact hnd.1
                  (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ q'.start_mem_support)
              have hbS : b ∈ S := by
                change 2 ≤ G.degree b
                rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne]
                exact Finset.card_le_card fun w hw ↦ by
                  rw [mem_neighborFinset]
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact hab.symm
                  · exact (Finset.mem_singleton.mp hw') ▸ hbd
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ha
              · exact ih hq.of_cons hbS hc z hz'
        have lift_walk : ∀ {x y : V} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ S) →
            ∀ (hx : x ∈ S) (hy : y ∈ S), Nonempty ((G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩) := by
          intro x y q
          induction q with
          | nil =>
            intro _ hx hy
            exact ⟨.nil⟩
          | @cons a b c hab q ih =>
            intro hq ha hc
            have hb : b ∈ S := hq b (by simp)
            obtain ⟨q'⟩ := ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hb hc
            have hab' : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
            exact ⟨Walk.cons hab' q'⟩
        have : Nonempty ↥S := ⟨⟨v₀, hS_deg v₀ (by omega)⟩⟩
        have hconnS : (G.induce S).Connected := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
          let q := (hconn x y).some.toPath
          exact lift_walk q.1 (hsupp_S q.1 q.2 hx hy) hx hy⟩
        have hdegS_le2 : ∀ a : ↥S, (G.induce S).degree a ≤ 2 := fun a ↦ by
          by_contra hge
          have h3 : 3 ≤ (G.induce S).degree a := by omega
          rw [← card_neighborFinset_eq_degree] at h3
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
          obtain ⟨b₁, b₂, b₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
          have hb_adj : ∀ b ∈ T, (G.induce S).Adj a b := fun b hb ↦
            (mem_neighborFinset (G.induce S) _ _).mp (hTsub hb)
          have hda_ge : 3 ≤ G.degree a.1 := by
            have hinj : Function.Injective (Subtype.val : ↥S → V) := Subtype.val_injective
            rw [← Finset.card_map ⟨Subtype.val, hinj⟩] at h3
            rw [← card_neighborFinset_eq_degree]
            refine h3.trans (Finset.card_le_card fun z hz ↦ ?_)
            obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
            exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.induce S) _ _).mp hw)
          exact h3deg2 ⟨a.1, b₁.1, b₂.1, b₃.1, Subtype.val_injective.ne h12,
            Subtype.val_injective.ne h13, Subtype.val_injective.ne h23,
            hb_adj b₁ (by simp [hTeq]), hb_adj b₂ (by simp [hTeq]), hb_adj b₃ (by simp [hTeq]),
            hda_ge, b₁.2, b₂.2, b₃.2⟩
        have hcore := isPathGraph_or_isCycleGraph_of_degree_le_two hconnS hdegS_le2
        have hdist_fail : ∃ x y : V, x ≠ y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧ G.dist x y < 3 := by
          by_contra hdist
          push Not at hdist
          exact hnotH4 ⟨⟨hprof, hmax.le, ⟨S, hcore, hpendant⟩, hdist⟩, h1, h2, h3⟩
        obtain ⟨x, y, hxy, hdx, hdy, hdist_lt⟩ := hdist_fail
        have hnot_adj_xy : ¬ G.Adj x y := fun h ↦ hadj3 ⟨x, y, h, hdx.ge, hdy.ge⟩
        have hdist_ne0 : G.dist x y ≠ 0 := by
          rw [ne_eq, (hconn x y).dist_eq_zero_iff]; exact hxy
        have hdist_ne1 : G.dist x y ≠ 1 := by
          rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnot_adj_xy
        have hdist2 : G.dist x y = 2 := by omega
        obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hdist_ne0
        rw [hdist2] at hp_len
        cases p with
        | nil => simp at hp_len
        | @cons _ z _ hxz p' =>
          cases p' with
          | nil => simp at hp_len
          | @cons _ _ _ hzy p'' =>
            cases p'' with
            | cons _ _ => simp at hp_len
            | nil =>
              have hxS : x ∈ S := hS_deg x (by omega)
              have hyS : y ∈ S := hS_deg y (by omega)
              have hzS : z ∈ S := by
                change 2 ≤ G.degree z
                rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hxy]
                exact Finset.card_le_card fun w hw ↦ by
                  rw [mem_neighborFinset]
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact hxz.symm
                  · exact (Finset.mem_singleton.mp hw') ▸ hzy
              rcases hcore with ⟨m, _, ⟨iso⟩⟩ | ⟨m, hm, ⟨iso⟩⟩
              · have hcopy := g4_copy_of_path_core S hS_deg
                  (iso.isAcyclic_iff.mpr (SimpleGraph.isAcyclic_pathGraph m))
                  hxS hyS hzS hxy hdx hdy hxz hzy hnot_adj_xy
                exact dgc_ge_seven_of_g4_copy hprof hmax.le hadj3 h3deg2 hnotG4 hcopy
              · rcases (by omega : m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | hm5
                · exfalso
                  have hixy : iso ⟨x, hxS⟩ ≠ iso ⟨y, hyS⟩ :=
                    fun h ↦ hxy (congrArg Subtype.val (iso.injective h))
                  have hadj_c3 := cycle3_adj_of_ne (iso ⟨x, hxS⟩) (iso ⟨y, hyS⟩) hixy
                  exact hnot_adj_xy ((iso.map_rel_iff (a := ⟨x, hxS⟩) (b := ⟨y, hyS⟩)).mp hadj_c3)
                · obtain ⟨isoHs⟩ := iso_hsGraph_of_cycle4 hpendant iso hxS hyS hzS
                    hxy hdx hdy hxz hzy hadj3
                  rw [iso_dgc_eq isoHs, hsGraph_dgc.1]
                  norm_num
                · have hcopy := g4_copy_of_cycle_ge5 hpendant hm5 iso hxS hyS hzS
                    hxy hdx hdy hxz hzy
                  exact dgc_ge_seven_of_g4_copy hprof hmax.le hadj3 h3deg2 hnotG4 hcopy

end ClassificationHelpers

/-! ### 2. Fourth Minimum `c₄ = 6` (`G4M`), Characterizations `thm:G3`, and `c₅ = 7` -/

section MinimaAndCharacterizations

universe u

private lemma not_isInG1_g4Graph : ¬ IsInG1 g4Graph := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at h
  omega

private lemma not_isInG2_g4Graph : ¬ IsInG2 g4Graph := by
  intro hg2
  have h := (theorem_g2_char.mp hg2).2
  rw [g4Graph_dgc.1] at h
  norm_num at h

private lemma not_isInG3_g4Graph : ¬ IsInG3 g4Graph := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at h
  omega

/-- **Theorem `G4M` (`Maximum_degree.tex:353-361`)**: `dgc(G_4) = 6`, every `H ∈ ℋ_4` satisfies
`dgc(H) = 6`, every prolific graph `G ∉ 𝒢₁ ∪ 𝒢₂ ∪ {G₃} ∪ {G₄} ∪ ℋ_4` satisfies `7 ≤ dgc(G)`,
and the fourth minimum `min {dgc(G) | G ∈ 𝒢 \ (𝒢₁ ∪ 𝒢₂ ∪ {G₃})}` equals `6` (attained by
`g4Graph`). -/
theorem theorem_g4_min :
    (dgc g4Graph = 6 ∧ IsProlific g4Graph ∧ ¬ IsInG1 g4Graph ∧ ¬ IsInG2 g4Graph ∧
        ¬ IsInG3 g4Graph) ∧
      (∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        IsInH4 H → dgc H = 6) ∧
      (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
        IsProlific G → ¬ IsInG1 G → ¬ IsInG2 G → ¬ IsInG3 G → ¬ IsInG4 G → 7 ≤ dgc G) ∧
      (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
        IsProlific G → ¬ IsInG1 G → ¬ IsInG2 G → ¬ IsInG3 G → 6 ≤ dgc G) := by
  refine ⟨⟨g4Graph_dgc.1, isProlific_g4Graph, not_isInG1_g4Graph, not_isInG2_g4Graph,
      not_isInG3_g4Graph⟩,
    fun {_} _ _ _ _ hH ↦ (claim_h4_delta_triangle3 hH).2.2,
    fun {_} _ _ _ _ hp h1 h2 h3 h4 ↦ claim_ge7 hp h1 h2 h3 h4,
    fun {_} _ _ G _ hp h1 h2 h3 ↦ ?_⟩
  by_cases h4 : IsInG4 G
  · rcases h4 with h | hH
    · obtain ⟨iso⟩ := h
      rw [iso_dgc_eq iso, g4Graph_dgc.1]
    · rw [(claim_h4_delta_triangle3 hH).2.2]
  · exact le_trans (by norm_num) (claim_ge7 hp h1 h2 h3 h4)

/-- **Characterization of `𝒢₃`**: `IsInG3 G ↔ IsProlific G ∧ dgc G = 11 / 2`. -/
theorem theorem_g3_char {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsInG3 G ↔ IsProlific G ∧ dgc G = 11 / 2 := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(iso_isProlific_iff e).mpr isProlific_g3Graph,
    (iso_dgc_eq e).trans g3Graph_dgc.2.1⟩, fun ⟨hp, hdgc⟩ ↦ ?_⟩
  have h1 : ¬ IsInG1 G := fun hg1 ↦ by have := (theorem_g1_char.mp hg1).2; linarith
  have h2 : ¬ IsInG2 G := fun hg2 ↦ by have := (theorem_g2_char.mp hg2).2; linarith
  by_contra h3
  have hge6 := theorem_g4_min.2.2.2 G hp h1 h2 h3
  linarith

/-- **Characterization of `𝒢₄`**: `IsInG4 G ↔ IsProlific G ∧ dgc G = 6`. -/
theorem theorem_g4_char {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsInG4 G ↔ IsProlific G ∧ dgc G = 6 := by
  refine ⟨?_, fun ⟨hp, hdgc⟩ ↦ ?_⟩
  · rintro (h | hH)
    · obtain ⟨e⟩ := h
      exact ⟨(iso_isProlific_iff e).mpr isProlific_g4Graph,
        (iso_dgc_eq e).trans g4Graph_dgc.1⟩
    · exact ⟨hH.1.1, (claim_h4_delta_triangle3 hH).2.2⟩
  · have h1 : ¬ IsInG1 G := fun hg1 ↦ by have := (theorem_g1_char.mp hg1).2; linarith
    have h2 : ¬ IsInG2 G := fun hg2 ↦ by have := (theorem_g2_char.mp hg2).2; linarith
    have h3 : ¬ IsInG3 G := fun hg3 ↦ by have := (theorem_g3_char.mp hg3).2; linarith
    by_contra h4
    have hge7 := claim_ge7 hp h1 h2 h3 h4
    linarith

/-- **Theorem `thm:G3` (`Maximum_degree.tex:459-461`)**: exact characterizations of `𝒢₃` and `𝒢₄`
in terms of `dgc`: `𝒢₃ = {G ∈ 𝒢 | dgc(G) = 11/2}` and `𝒢₄ = {G ∈ 𝒢 | dgc(G) = 6}`. -/
theorem theorem_g3_g4_char {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (IsInG3 G ↔ IsProlific G ∧ dgc G = 11 / 2) ∧ (IsInG4 G ↔ IsProlific G ∧ dgc G = 6) :=
  ⟨theorem_g3_char, theorem_g4_char⟩

/-- **Empty gap `(6, 7)`**: no prolific graph has `6 < dgc G < 7`. -/
theorem no_dgc_strictly_between_six_and_seven {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hprof : IsProlific G) :
    ¬ (6 < dgc G ∧ dgc G < 7) := by
  rintro ⟨hlt6, hlt7⟩
  have h1 : ¬ IsInG1 G := fun hg1 ↦ by have := (theorem_g1_char.mp hg1).2; linarith
  have h2 : ¬ IsInG2 G := fun hg2 ↦ by have := (theorem_g2_char.mp hg2).2; linarith
  have h3 : ¬ IsInG3 G := fun hg3 ↦ by have := (theorem_g3_char.mp hg3).2; linarith
  have h4 : ¬ IsInG4 G := fun hg4 ↦ by have := (theorem_g4_char.mp hg4).2; linarith
  have hge7 := claim_ge7 hprof h1 h2 h3 h4
  linarith

/-- **Fifth minimum theorem (`c₅ = 7`, `Maximum_degree.tex:476-484`)**: `dgc(G_4') = 7`,
`G_4' ∈ 𝒢 \ (𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ ∪ 𝒢₄)`, and `min {dgc(G) | G ∈ 𝒢 \ (𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ ∪ 𝒢₄)} = 7`. -/
theorem theorem_c5_min :
    (dgc g4PrimeGraph = 7 ∧ IsProlific g4PrimeGraph ∧ ¬ IsInG1 g4PrimeGraph ∧
        ¬ IsInG2 g4PrimeGraph ∧ ¬ IsInG3 g4PrimeGraph ∧ ¬ IsInG4 g4PrimeGraph) ∧
      (∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
        IsProlific G → ¬ IsInG1 G → ¬ IsInG2 G → ¬ IsInG3 G → ¬ IsInG4 G → 7 ≤ dgc G) := by
  refine ⟨⟨g4PrimeGraph_dgc.1, isProlific_g4PrimeGraph, ?_, ?_, ?_, ?_⟩,
    fun {_} _ _ _ _ hp h1 h2 h3 h4 ↦ claim_ge7 hp h1 h2 h3 h4⟩
  · intro hg1; have := (theorem_g1_char.mp hg1).2; rw [g4PrimeGraph_dgc.1] at this; norm_num at this
  · intro hg2; have := (theorem_g2_char.mp hg2).2; rw [g4PrimeGraph_dgc.1] at this; norm_num at this
  · intro hg3; have := (theorem_g3_char.mp hg3).2; rw [g4PrimeGraph_dgc.1] at this; norm_num at this
  · intro hg4; have := (theorem_g4_char.mp hg4).2; rw [g4PrimeGraph_dgc.1] at this; norm_num at this

end MinimaAndCharacterizations

/-! ### 3. Erratum Counterexamples for Literal `def:H_4` (`Maximum_degree.tex:327-329`) -/

section ErrataDefH4

/-- Literal definition `def:H_4` of `ℋ_4'` (`Maximum_degree.tex:327-329`), omitting `IsProlific G`
and `G.maxDegree ≤ 3`. -/
def IsInH4PrimeLiteral {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  (∃ S : Set V,
    (IsPathGraph (G.induce S) ∨ IsCycleGraph (G.induce S)) ∧
    (∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)) ∧
  (∀ x y : V, x ≠ y → G.degree x = 3 → G.degree y = 3 → 3 ≤ G.dist x y)

/-- Definitional expansion of `IsInH4PrimeLiteral`. -/
theorem isInH4PrimeLiteral_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInH4PrimeLiteral G =
      ((∃ S : Set V,
        (IsPathGraph (G.induce S) ∨ IsCycleGraph (G.induce S)) ∧
        (∀ w ∉ S, G.degree w = 1 ∧ ∃ u ∈ S, G.Adj w u)) ∧
      (∀ x y : V, x ≠ y → G.degree x = 3 → G.degree y = 3 → 3 ≤ G.dist x y)) := by
  unfold IsInH4PrimeLiteral
  rfl

/-- **Erratum counterexamples for literal `def:H_4`**:
1. Omitting `IsProlific G` admits `SimpleGraph.pathGraph 4 ∉ 𝒢₁ ∪ 𝒢₂ ∪ {G₃}`, which is not
   prolific and satisfies `(iterLineGraph (pathGraph 4) 3).maxDegree = 0 ≠ 5`.
2. Omitting `G.maxDegree ≤ 3` admits the prolific star `K_{1,4} = SimpleGraph.clawGraph 4 ∉
   𝒢₁ ∪ 𝒢₂ ∪ {G₃}`, which satisfies `IsInH4PrimeLiteral` (with `S = {none}`) yet has
   `dgc (clawGraph 4) ≥ 8 ≠ 6`. -/
theorem counterexample_h4_literal :
    (IsInH4PrimeLiteral (SimpleGraph.pathGraph 4) ∧
      ¬ IsInG1 (SimpleGraph.pathGraph 4) ∧ ¬ IsInG2 (SimpleGraph.pathGraph 4) ∧
      ¬ IsInG3 (SimpleGraph.pathGraph 4) ∧ ¬ IsProlific (SimpleGraph.pathGraph 4) ∧
      (iterLineGraph (SimpleGraph.pathGraph 4) 3).maxDegree ≠ 5) ∧
    (IsInH4PrimeLiteral (SimpleGraph.clawGraph 4) ∧ IsProlific (SimpleGraph.clawGraph 4) ∧
      ¬ IsInG1 (SimpleGraph.clawGraph 4) ∧ ¬ IsInG2 (SimpleGraph.clawGraph 4) ∧
      ¬ IsInG3 (SimpleGraph.clawGraph 4) ∧ 8 ≤ dgc (SimpleGraph.clawGraph 4) ∧
      dgc (SimpleGraph.clawGraph 4) ≠ 6) := by
  classical
  have hp4_lit : IsInH4PrimeLiteral (SimpleGraph.pathGraph 4) := by
    refine ⟨⟨Set.univ,
      .inl ⟨4, by omega, ⟨Iso.symm ⟨(Equiv.Set.univ (Fin 4)).symm, fun {a b} ↦ ?_⟩⟩⟩,
      fun w hw ↦ (hw (Set.mem_univ w)).elim⟩, fun x _ hx ↦ ?_⟩
    · simp [SimpleGraph.pathGraph_adj]
    · have hle : (SimpleGraph.pathGraph 4).degree x ≤ 2 :=
        (isPathGraph_iff_isTree_and_degree_le_two.mp
          (⟨4, by omega, ⟨Iso.refl⟩⟩ : IsPathGraph (SimpleGraph.pathGraph 4))).2 x
      omega
  have hp4_not_prof : ¬ IsProlific (SimpleGraph.pathGraph 4) := fun h ↦
    (isProlific_iff_connected_and_not_path_cycle_claw.mp h).2.1
      ⟨4, by omega, ⟨Iso.refl⟩⟩
  have hp4_not_g1 : ¬ IsInG1 (SimpleGraph.pathGraph 4) := fun hg1 ↦
    hp4_not_prof (theorem_g1_char.mp hg1).1
  have hp4_not_g2 : ¬ IsInG2 (SimpleGraph.pathGraph 4) := fun hg2 ↦
    hp4_not_prof (theorem_g2_char.mp hg2).1
  have hp4_not_g3 : ¬ IsInG3 (SimpleGraph.pathGraph 4) := fun hg3 ↦
    hp4_not_prof (theorem_g3_char.mp hg3).1
  have hp4_max3 : (iterLineGraph (SimpleGraph.pathGraph 4) 3).maxDegree ≠ 5 := by
    have hiso : iterLineGraph (SimpleGraph.pathGraph 4) 3 ≃g SimpleGraph.pathGraph 1 := by
      have hiso1 : iterLineGraph (SimpleGraph.pathGraph 4) 1 ≃g SimpleGraph.pathGraph 3 :=
        (iterLineGraphSuccIso _ 0).trans (lineGraph_pathGraph_iso 3)
      have hiso2 : iterLineGraph (SimpleGraph.pathGraph 4) 2 ≃g SimpleGraph.pathGraph 2 :=
        (iterLineGraphSuccIso _ 1).trans (hiso1.lineGraph.trans (lineGraph_pathGraph_iso 2))
      exact (iterLineGraphSuccIso _ 2).trans (hiso2.lineGraph.trans (lineGraph_pathGraph_iso 1))
    rw [hiso.maxDegree_eq]
    have h0 : (SimpleGraph.pathGraph 1).maxDegree = 0 :=
      Nat.le_zero.mp ((SimpleGraph.pathGraph 1).maxDegree_le_of_forall_degree_le 0
        fun v ↦ Nat.le_zero.mpr (SimpleGraph.degree_eq_zero_of_subsingleton v))
    omega
  have hclaw_conn : (SimpleGraph.clawGraph 4).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hto0 : ∀ x : Option (Fin 4), (SimpleGraph.clawGraph 4).Reachable x none := fun
      | none => .rfl
      | some i => (by simp : (SimpleGraph.clawGraph 4).Adj (some i) none).reachable
    exact (hto0 u).trans (hto0 v).symm
  have hclaw_deg4 : 4 ≤ (SimpleGraph.clawGraph 4).maxDegree := by
    have h0 : (SimpleGraph.clawGraph 4).degree none = 4 := by decide
    exact h0 ▸ (SimpleGraph.clawGraph 4).degree_le_maxDegree none
  have hclaw_edge4 : 4 ≤ (SimpleGraph.clawGraph 4).edgeFinset.card := by
    have h0 : (SimpleGraph.clawGraph 4).degree none = 4 := by decide
    exact h0 ▸ (SimpleGraph.clawGraph 4).degree_le_card_edgeFinset none
  have hclaw_prof : IsProlific (SimpleGraph.clawGraph 4) := ⟨hclaw_conn, by omega, hclaw_edge4⟩
  have hclaw_dgc8 : 8 ≤ dgc (SimpleGraph.clawGraph 4) := (lemma_deg4_above hclaw_prof hclaw_deg4).2
  have hclaw_some_deg : ∀ j : Fin 4, (SimpleGraph.clawGraph 4).degree (some j) = 1 :=
    fun j ↦ by fin_cases j <;> decide
  have hclaw_lit : IsInH4PrimeLiteral (SimpleGraph.clawGraph 4) := by
    let S : Set (Option (Fin 4)) := {none}
    let eqv : Fin 1 ≃ ↥S :=
      { toFun := fun _ ↦ ⟨none, rfl⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ Fin.ext (by simp [Fin.eq_zero i])
        right_inv := fun ⟨x, hx⟩ ↦
          Subtype.ext (by simp only [S, Set.mem_singleton_iff] at hx; exact hx.symm) }
    refine ⟨⟨S, .inl ⟨1, le_rfl, ⟨Iso.symm ⟨eqv, fun {a b} ↦ ?_⟩⟩⟩, fun w hw ↦ ?_⟩,
      fun x _ hx ↦ ?_⟩
    · fin_cases a; fin_cases b; simp [eqv]
    · rcases w with _ | i
      · exact (hw rfl).elim
      · exact ⟨hclaw_some_deg i, none, rfl, by simp⟩
    · rcases x with _ | i
      · have h0 : (SimpleGraph.clawGraph 4).degree none = 4 := by decide
        omega
      · have hi := hclaw_some_deg i
        omega
  refine ⟨⟨hp4_lit, hp4_not_g1, hp4_not_g2, hp4_not_g3, hp4_not_prof, hp4_max3⟩,
    ⟨hclaw_lit, hclaw_prof, ?_, ?_, ?_, hclaw_dgc8, by linarith⟩⟩
  · intro h; have := (theorem_g1_char.mp h).2; linarith
  · intro h; have := (theorem_g2_char.mp h).2; linarith
  · intro h; have := (theorem_g3_char.mp h).2; linarith

end ErrataDefH4

end Papers.arxiv_2602_09585
