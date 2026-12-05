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

public import Papers.arxiv_2609_08484.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings of Cycles: Basic Bounds and Constructions

Formalizes the elementary chromatic and b-chromatic properties of cycle graphs, the necessary
lower bounds on cycle length for three-color sequence b-colorings, and the two explicit modular
coloring constructions used to characterize all three-term sequences realized by cycles.

## Main declarations

- Classical cycle facts: `chromaticNumber_cycleGraph_even`, `bChromaticNumber_cycleGraph_le_three`,
  `bChromaticNumber_cycleGraph_four`, `bChromaticNumber_cycleGraph_even_ge_six`,
  `chromaticNumber_cycleGraph_odd`, `bChromaticNumber_cycleGraph_odd`,
  `not_realizesTwo_cycleGraph_odd`, `cdvCount_cycleGraph_even_twoColoring`,
  `realizes_rr_cycleGraph_even`, `not_realizes_r_add_one_cycleGraph_even`.
- Three-color bounds on cycles: `cycleGraph_two_mul_add_le`,
  `realizesFinSeq3_cycleGraph_two_mul_add_le`, `cycleGraph_even_sub_of_all_cdv`,
  `realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd`.
- Explicit three-color cycle constructions: `realizes_cycleGraph_four_mul_add_three_mul`,
  `realizes_cycleGraph_three_mul_add_two`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 4
  (`\label{s:cycles}`, lines 265–361):
  - Lines 271–277: `chromaticNumber_cycleGraph_even`, `bChromaticNumber_cycleGraph_four`,
    `bChromaticNumber_cycleGraph_even_ge_six`, `chromaticNumber_cycleGraph_odd`,
    `bChromaticNumber_cycleGraph_odd`, `not_realizesTwo_cycleGraph_odd`,
    `cdvCount_cycleGraph_even_twoColoring`, `realizes_rr_cycleGraph_even`,
    `not_realizes_r_add_one_cycleGraph_even`.
  - Lemma `\label{l:ab,2a+b}` (lines 281–295): `cycleGraph_two_mul_add_le`.
  - Corollary `\label{c:abc,2a+b}` (lines 299–304): `realizesFinSeq3_cycleGraph_two_mul_add_le`.
  - Lemma `\label{l:n-a,even}` (lines 310–324): `cycleGraph_even_sub_of_all_cdv`.
  - Corollary `\label{c:n-aodd,2a+b+2}` (lines 328–335):
    `realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd`.
  - Lemma `\label{l:4r+3s,2r+sss}` (lines 341–349): `realizes_cycleGraph_four_mul_add_three_mul`.
  - Lemma `\label{l:3k+2,kkk}` (lines 353–360): `realizes_cycleGraph_three_mul_add_two`.
-/

public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. Cycle Adjacency, Arithmetic, and CDV Helpers -/

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i - 1).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  have hsum : (i - 1) + 1 = i := sub_add_cancel i 1
  have hval := fin_add_one_val hn (i - 1)
  rw [hsum] at hval
  by_cases h1 : (i - 1).1 + 1 < n
  · simp only [h1, ↓reduceIte] at hval
    have hi0 : i.1 ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte] at hval
    have : (i - 1).1 < n := (i - 1).isLt
    simp only [hval, ↓reduceIte]; omega

private lemma cycleGraph_adj_step {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v + 1) ∧ (cycleGraph n).Adj v (v - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cycleGraph_adj, cycleGraph_adj]
  exact ⟨Or.inr (by simp), Or.inl (by simp)⟩

private lemma cycleGraph_adj_iff_pm_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq,
    eq_comm (a := u) (b := v + 1), or_comm]

private def cycleGraph_coloring_of_step_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : Type*}
    (f : Fin n → α) (hstep : ∀ v : Fin n, f v ≠ f (v + 1)) : (cycleGraph n).Coloring α :=
  Coloring.mk f fun {u v} hadj ↦ by
    rcases (cycleGraph_adj_iff_pm_one hn).mp hadj with rfl | rfl
    · exact hstep u
    · simpa [sub_add_cancel] using (hstep (u - 1)).symm

private lemma fin2_ne_eq {x y z : Fin 2} (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private lemma fin3_mem_of_ne {x y z a : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a = x ∨ a = y ∨ a = z := by
  have hx : x.1 < 3 := x.isLt; have hy : y.1 < 3 := y.isLt
  have hz : z.1 < 3 := z.isLt; have ha : a.1 < 3 := a.isLt
  have h1 : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have h2 : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
  have h3 : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
  rcases show a.1 = x.1 ∨ a.1 = y.1 ∨ a.1 = z.1 by omega with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma fin3_eq_of_ne_pair {a b x : Fin 3} (hax : x ≠ a) (hbx : x ≠ b)
    (hab : a ≠ b) : ∀ y : Fin 3, y ≠ a → y ≠ b → y = x := by
  intro y hya hyb
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

private lemma cycleGraph_isCDV_of_nbrs_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (c : (cycleGraph n).Coloring (Fin 3)) {v : Fin n} (hne : c (v - 1) ≠ c (v + 1)) :
    IsCDV (cycleGraph n) c v := by
  rw [isCDV_iff]
  intro a _
  have hadj := cycleGraph_adj_step (by omega) v
  rcases fin3_mem_of_ne (c.valid hadj.2) (c.valid hadj.1) hne (a := a) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨v - 1, hadj.2, rfl⟩
  · exact Or.inr ⟨v + 1, hadj.1, rfl⟩

private lemma cycleGraph_cdv_three_neighbors {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : (cycleGraph n).Coloring (Fin 3)} (hsurj : Function.Surjective c) {v : Fin n}
    (hcdv : IsCDV (cycleGraph n) c v) {d : Fin 3} (hd : d ≠ c v) :
    c (v - 1) = d ∨ c (v + 1) = d := by
  rcases (isCDV_iff_of_surjective hsurj).mp hcdv d with rfl | ⟨u, hadj, rfl⟩
  · exact (hd rfl).elim
  · rcases (cycleGraph_adj_iff_pm_one (by omega)).mp hadj with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma cycleGraph_cdv_fin_le_three {n k : ℕ} (hn : 3 ≤ n)
    {c : (cycleGraph n).Coloring (Fin k)} (hsurj : Function.Surjective c) {v : Fin n}
    (hcdv : IsCDV (cycleGraph n) c v) : k ≤ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : Finset.univ.erase (c v) ⊆ ((cycleGraph (m + 3)).neighborFinset v).image c := by
    intro a ha
    rw [Finset.mem_erase] at ha
    rcases (isCDV_iff_of_surjective hsurj).mp hcdv a with hcv | ⟨u, hadj, rfl⟩
    · exact (ha.1 hcv).elim
    · exact Finset.mem_image_of_mem c ((mem_neighborFinset _ _ _).mpr hadj)
  have hcard : k - 1 ≤ (cycleGraph (m + 3)).degree v := by
    calc k - 1 = (Finset.univ.erase (c v)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      _ ≤ (((cycleGraph (m + 3)).neighborFinset v).image c).card := Finset.card_le_card hsub
      _ ≤ ((cycleGraph (m + 3)).neighborFinset v).card := Finset.card_image_le
      _ = (cycleGraph (m + 3)).degree v := rfl
  rw [cycleGraph_degree_three_le] at hcard; omega

/-- Every cycle on `n ≥ 3` vertices has b-chromatic number at most `3`. -/
theorem bChromaticNumber_cycleGraph_le_three {n : ℕ} (hn : 3 ≤ n) :
    bChromaticNumber (cycleGraph n) ≤ 3 := by
  refine bChromaticNumber_le_of_forall fun k hk c hsurj hb ↦ ?_
  have : NeZero k := ⟨by omega⟩
  obtain ⟨v, _, hcdv⟩ := (isBColoring_iff.mp hb) 0 ⟨(hsurj 0).choose, (hsurj 0).choose_spec⟩
  have hle := cycleGraph_cdv_fin_le_three hn hsurj hcdv; omega

private lemma fin4_adj_p (v : Fin 4) : (cycleGraph 4).Adj (v + 1) (v + 2) := by
  fin_cases v <;> decide

private lemma fin4_adj_m (v : Fin 4) : (cycleGraph 4).Adj (v - 1) (v + 2) := by
  fin_cases v <;> decide

private lemma fin4_cases (v w : Fin 4) : w = v ∨ w = v + 1 ∨ w = v + 2 ∨ w = v - 1 := by
  fin_cases v <;> fin_cases w <;> decide

private lemma fin4_nbr_p (v : Fin 4) : (v + 1) + 1 = v + 2 ∧ (v + 1) - 1 = v := by
  fin_cases v <;> decide

private lemma fin4_nbr_m (v : Fin 4) : (v - 1) + 1 = v ∧ (v - 1) - 1 = v + 2 := by
  fin_cases v <;> decide

private lemma cycleGraph_four_not_surj_bColoring (c : (cycleGraph 4).Coloring (Fin 3))
    (hsurj : Function.Surjective c) (hb : IsBColoring (cycleGraph 4) c) : False := by
  obtain ⟨v, hv, hcdv⟩ := (isBColoring_iff.mp hb) 0 ⟨(hsurj 0).choose, (hsurj 0).choose_spec⟩
  have h1 := cycleGraph_cdv_three_neighbors (by decide) hsurj hcdv
    (by rw [hv]; decide : (1 : Fin 3) ≠ _)
  have h2 := cycleGraph_cdv_three_neighbors (by decide) hsurj hcdv
    (by rw [hv]; decide : (2 : Fin 3) ≠ _)
  have hne_p : c (v + 1) ≠ c (v + 2) := c.valid (fin4_adj_p v)
  have hne_m : c (v - 1) ≠ c (v + 2) := c.valid (fin4_adj_m v)
  have hc_v2 : c (v + 2) = 0 := by
    rcases h1 with hm1 | hp1 <;> rcases h2 with hm2 | hp2
    · exact ((by decide : (1 : Fin 3) ≠ 2) (hm1.symm.trans hm2)).elim
    · exact fin3_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide) (c (v + 2)) (by rw [← hm1]; exact hne_m.symm)
        (by rw [← hp2]; exact hne_p.symm)
    · exact fin3_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
        (by decide) (c (v + 2)) (by rw [← hm2]; exact hne_m.symm)
        (by rw [← hp1]; exact hne_p.symm)
    · exact ((by decide : (1 : Fin 3) ≠ 2) (hp1.symm.trans hp2)).elim
  obtain ⟨u, hu1, hucdv⟩ := (isBColoring_iff.mp hb) 1 ⟨(hsurj 1).choose, (hsurj 1).choose_spec⟩
  have hu_case : u = v + 1 ∨ u = v - 1 := by
    rcases fin4_cases v u with rfl | rfl | rfl | rfl
    · simp [hv] at hu1
    · exact Or.inl rfl
    · simp [hc_v2] at hu1
    · exact Or.inr rfl
  have h2_nbr := cycleGraph_cdv_three_neighbors (by decide) hsurj hucdv
    (by rw [hu1]; decide : (2 : Fin 3) ≠ _)
  rcases hu_case with rfl | rfl
  · rw [(fin4_nbr_p v).1, (fin4_nbr_p v).2, hc_v2, hv] at h2_nbr
    rcases h2_nbr with h0 | h0 <;> exact (by decide : (0 : Fin 3) ≠ 2) h0
  · rw [(fin4_nbr_m v).1, (fin4_nbr_m v).2, hc_v2, hv] at h2_nbr
    rcases h2_nbr with h0 | h0 <;> exact (by decide : (0 : Fin 3) ≠ 2) h0

private lemma cdvCount_ge_of_inj {n k m : ℕ} (c : (cycleGraph n).Coloring (Fin k)) (a : Fin k)
    (f : Fin m → Fin n) (hf_inj : Function.Injective f)
    (hf_mem : ∀ x : Fin m, c (f x) = a ∧ IsCDV (cycleGraph n) c (f x)) :
    m ≤ cdvCount (cycleGraph n) c a := by
  classical
  rw [cdvCount_eq_finset_card]
  have hmem : ∀ x ∈ (Finset.univ : Finset (Fin m)),
      f x ∈ Finset.univ.filter fun v ↦ c v = a ∧ IsCDV (cycleGraph n) c v := fun x _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem x⟩
  simpa using Finset.card_le_card_of_injOn f hmem (fun x _ y _ h ↦ hf_inj h)

/-! ### 2. Explicit Three-Color Cycle Constructions -/

private noncomputable def fourThreeColorFn (r s' : ℕ) (i : Fin (4 * r + 3 * s' + 3)) : Fin 3 :=
  if i.1 < 4 * r then
    if i.1 % 4 = 0 then 0 else if i.1 % 4 = 1 then 1 else if i.1 % 4 = 2 then 0 else 2
  else
    ⟨(i.1 - 4 * r) % 3, Nat.mod_lt _ (by decide)⟩

private lemma fourThreeColorFn_val {r s' : ℕ} (x : Fin (4 * r + 3 * s' + 3)) :
    (fourThreeColorFn r s' x).1 =
      if x.1 < 4 * r then
        if x.1 % 4 = 0 then 0 else if x.1 % 4 = 1 then 1 else if x.1 % 4 = 2 then 0 else 2
      else (x.1 - 4 * r) % 3 := by
  dsimp [fourThreeColorFn]; split_ifs <;> rfl

private lemma fourThreeColorFn_step_ne (r s' : ℕ) (i : Fin (4 * r + 3 * s' + 3)) :
    fourThreeColorFn r s' i ≠ fourThreeColorFn r s' (i + 1) := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [fourThreeColorFn_val, fourThreeColorFn_val, fin_add_one_val (by omega)] at hval
  split_ifs at hval <;> omega

private lemma fourThreeColorFn_isCDV_prefix {r s' : ℕ} (i : Fin (4 * r + 3 * s' + 3))
    (hi : i.1 < 4 * r) (heven : i.1 % 2 = 0) :
    IsCDV (cycleGraph (4 * r + 3 * s' + 3))
      (cycleGraph_coloring_of_step_ne (by omega) (fourThreeColorFn r s')
        (fourThreeColorFn_step_ne r s')) i := by
  refine cycleGraph_isCDV_of_nbrs_ne (by omega) _ ?_
  intro heq
  have hval := congrArg Fin.val heq
  change (fourThreeColorFn r s' (i - 1)).1 = (fourThreeColorFn r s' (i + 1)).1 at hval
  rw [fourThreeColorFn_val, fourThreeColorFn_val, fin_sub_one_val (by omega),
    fin_add_one_val (by omega)] at hval
  have hlt1 : i.1 + 1 < 4 * r := by omega
  have hlt2 : i.1 + 1 < 4 * r + 3 * s' + 3 := by omega
  split_ifs at hval <;> omega

private lemma fourThreeColorFn_isCDV_suffix {r s' : ℕ} (i : Fin (4 * r + 3 * s' + 3))
    (hi : 4 * r ≤ i.1) :
    IsCDV (cycleGraph (4 * r + 3 * s' + 3))
      (cycleGraph_coloring_of_step_ne (by omega) (fourThreeColorFn r s')
        (fourThreeColorFn_step_ne r s')) i := by
  refine cycleGraph_isCDV_of_nbrs_ne (by omega) _ ?_
  intro heq
  have hval := congrArg Fin.val heq
  change (fourThreeColorFn r s' (i - 1)).1 = (fourThreeColorFn r s' (i + 1)).1 at hval
  rw [fourThreeColorFn_val, fourThreeColorFn_val, fin_sub_one_val (by omega),
    fin_add_one_val (by omega)] at hval
  split_ifs at hval <;> omega

private lemma realizes_four_three_succ (r s' : ℕ) :
    RealizesFinSeq (cycleGraph (4 * r + 3 * s' + 3))
      (finSeq3 (2 * r + (s' + 1)) (s' + 1) (s' + 1)) := by
  let n := 4 * r + 3 * s' + 3
  let c := cycleGraph_coloring_of_step_ne (n := n) (by omega) (fourThreeColorFn r s')
    (fourThreeColorFn_step_ne r s')
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun a ↦ ?_⟩
  fin_cases a
  · simp only [Fin.zero_eta, finSeq3_zero]
    let f : Fin (2 * r + (s' + 1)) → Fin n := fun m ↦
      if m.1 < 2 * r then ⟨2 * m.1, by omega⟩ else ⟨4 * r + 3 * (m.1 - 2 * r), by omega⟩
    refine cdvCount_ge_of_inj c 0 f (fun x y hxy ↦ ?_) (fun m ↦ ?_)
    · have hval := congrArg Fin.val hxy
      dsimp [f] at hval
      split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
    · dsimp [f]
      split_ifs with hm
      · refine ⟨Fin.ext ?_, fourThreeColorFn_isCDV_prefix ⟨2 * m.1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)⟩
        change (fourThreeColorFn r s' ⟨2 * m.1, by omega⟩).1 = 0
        rw [fourThreeColorFn_val]; dsimp only; split_ifs <;> omega
      · refine ⟨Fin.ext ?_, fourThreeColorFn_isCDV_suffix
            ⟨4 * r + 3 * (m.1 - 2 * r), by omega⟩ (by dsimp only; omega)⟩
        change (fourThreeColorFn r s' ⟨4 * r + 3 * (m.1 - 2 * r), by omega⟩).1 = 0
        rw [fourThreeColorFn_val]; dsimp only; split_ifs <;> omega
  · simp only [Fin.mk_one, finSeq3_one]
    let f : Fin (s' + 1) → Fin n := fun m ↦ ⟨4 * r + 3 * m.1 + 1, by omega⟩
    refine cdvCount_ge_of_inj c 1 f
      (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))
      (fun m ↦ ⟨Fin.ext ?_, fourThreeColorFn_isCDV_suffix (f m) (by dsimp [f]; omega)⟩)
    change (fourThreeColorFn r s' (f m)).1 = 1
    rw [fourThreeColorFn_val]; dsimp [f]; split_ifs <;> omega
  · simp only [Fin.reduceFinMk, finSeq3_two]
    let f : Fin (s' + 1) → Fin n := fun m ↦ ⟨4 * r + 3 * m.1 + 2, by omega⟩
    refine cdvCount_ge_of_inj c 2 f
      (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))
      (fun m ↦ ⟨Fin.ext ?_, fourThreeColorFn_isCDV_suffix (f m) (by dsimp [f]; omega)⟩)
    change (fourThreeColorFn r s' (f m)).1 = 2
    rw [fourThreeColorFn_val]; dsimp [f]; split_ifs <;> omega

/-- If `n = 4 * r + 3 * s` with `1 ≤ s`, then `C_n` realizes `(2 * r + s, s, s)`. -/
theorem realizes_cycleGraph_four_mul_add_three_mul {n r s : ℕ} (hs : 1 ≤ s)
    (hn : n = 4 * r + 3 * s) :
    RealizesFinSeq (cycleGraph n) (finSeq3 (2 * r + s) s s) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  have heq : n = 4 * r + 3 * s' + 3 := by omega
  subst heq
  exact realizes_four_three_succ r s'

private noncomputable def threeAddTwoColorFn (s : ℕ) (i : Fin (3 * s + 2)) : Fin 3 :=
  if i.1 < 3 * s then ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
  else if i.1 = 3 * s then 0
  else 2

private lemma threeAddTwoColorFn_val {s : ℕ} (x : Fin (3 * s + 2)) :
    (threeAddTwoColorFn s x).1 =
      if x.1 < 3 * s then x.1 % 3 else if x.1 = 3 * s then 0 else 2 := by
  dsimp [threeAddTwoColorFn]; split_ifs <;> rfl

private lemma threeAddTwoColorFn_step_ne {s : ℕ} (hs : 1 ≤ s) (i : Fin (3 * s + 2)) :
    threeAddTwoColorFn s i ≠ threeAddTwoColorFn s (i + 1) := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [threeAddTwoColorFn_val, threeAddTwoColorFn_val, fin_add_one_val (by omega)] at hval
  split_ifs at hval <;> omega

private lemma threeAddTwoColorFn_isCDV {s : ℕ} (hs : 1 ≤ s) (i : Fin (3 * s + 2))
    (hi : i.1 < 3 * s) :
    IsCDV (cycleGraph (3 * s + 2))
      (cycleGraph_coloring_of_step_ne (by omega) (threeAddTwoColorFn s)
        (threeAddTwoColorFn_step_ne hs)) i := by
  refine cycleGraph_isCDV_of_nbrs_ne (by omega) _ ?_
  intro heq
  have hval := congrArg Fin.val heq
  change (threeAddTwoColorFn s (i - 1)).1 = (threeAddTwoColorFn s (i + 1)).1 at hval
  rw [threeAddTwoColorFn_val, threeAddTwoColorFn_val, fin_sub_one_val (by omega),
    fin_add_one_val (by omega)] at hval
  split_ifs at hval <;> omega

/-- If `n = 3 * s + 2` with `1 ≤ s`, then `C_n` realizes `(s, s, s)`. -/
theorem realizes_cycleGraph_three_mul_add_two {n s : ℕ} (hs : 1 ≤ s) (hn : n = 3 * s + 2) :
    RealizesFinSeq (cycleGraph n) (finSeq3 s s s) := by
  subst hn
  let c := cycleGraph_coloring_of_step_ne (by omega) (threeAddTwoColorFn s)
    (threeAddTwoColorFn_step_ne hs)
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun a ↦ ?_⟩
  have ha_eq : (finSeq3 s s s) a = s := by fin_cases a <;> simp
  rw [ha_eq]
  let f : Fin s → Fin (3 * s + 2) := fun m ↦ ⟨3 * m.1 + a.1, by omega⟩
  refine cdvCount_ge_of_inj c a f
    (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))
    (fun m ↦ ⟨Fin.ext ?_, threeAddTwoColorFn_isCDV hs (f m) (by dsimp [f]; omega)⟩)
  change (threeAddTwoColorFn s (f m)).1 = a.1
  rw [threeAddTwoColorFn_val]; dsimp [f]; split_ifs <;> omega

private lemma realizes_oneOneOne_cycleGraph {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    RealizesFinSeq (cycleGraph n) (finSeq3 1 1 1) := by
  rcases hn with rfl | hn5
  · exact realizes_cycleGraph_four_mul_add_three_mul (r := 0) (s := 1) le_rfl rfl
  · rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h0 | h1 | h2
    · exact (realizes_cycleGraph_four_mul_add_three_mul (r := 0) (s := n / 3) (by omega)
        (by omega)).mono (by intro i; fin_cases i <;> simp <;> omega)
    · exact (realizes_cycleGraph_four_mul_add_three_mul (r := 1) (s := (n - 4) / 3) (by omega)
        (by omega)).mono (by intro i; fin_cases i <;> simp <;> omega)
    · exact (realizes_cycleGraph_three_mul_add_two (s := (n - 2) / 3) (by omega)
        (by omega)).mono (by intro i; fin_cases i <;> simp <;> omega)

/-! ### 3. Initial Chromatic, b-Chromatic, and Two-Color Cycle Facts -/

/-- Every even cycle `C_n` (`2 ≤ n`) has chromatic number `2`. -/
theorem chromaticNumber_cycleGraph_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (cycleGraph n).chromaticNumber = 2 :=
  chromaticNumber_cycleGraph_of_even n hn heven

/-- The `4`-cycle has b-chromatic number `2`. -/
theorem bChromaticNumber_cycleGraph_four : bChromaticNumber (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · refine bChromaticNumber_le_of_forall fun k hk c hsurj hb ↦ ?_
    have : NeZero k := ⟨by omega⟩
    obtain ⟨v, _, hcdv⟩ := (isBColoring_iff.mp hb) 0 ⟨(hsurj 0).choose, (hsurj 0).choose_spec⟩
    have hle := cycleGraph_cdv_fin_le_three (by decide) hsurj hcdv
    have hk3 : k = 3 := by omega
    subst hk3
    exact cycleGraph_four_not_surj_bColoring c hsurj hb
  · let f : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let c : (cycleGraph 4).Coloring (Fin 2) :=
      cycleGraph_coloring_of_step_ne (by decide) f (by decide)
    have hsurj : Function.Surjective c := fun a ↦ by
      fin_cases a
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    have hb : IsBColoring (cycleGraph 4) c := by
      rw [isBColoring_iff]
      intro a _
      fin_cases a
      · refine ⟨0, by decide, (isCDV_iff_of_surjective hsurj).mpr fun b ↦ ?_⟩
        fin_cases b
        · exact Or.inl (by decide)
        · exact Or.inr ⟨1, (cycleGraph_adj_step (by decide) 0).1, by decide⟩
      · refine ⟨1, by decide, (isCDV_iff_of_surjective hsurj).mpr fun b ↦ ?_⟩
        fin_cases b
        · exact Or.inr ⟨0, (cycleGraph_adj_step (by decide) 1).2, by decide⟩
        · exact Or.inl (by decide)
    exact le_bChromaticNumber (by decide) c hsurj hb

/-- Every even cycle `C_{2r}` with `r ≥ 3` has b-chromatic number `3`. -/
theorem bChromaticNumber_cycleGraph_even_ge_six {r : ℕ} (hr : 3 ≤ r) :
    bChromaticNumber (cycleGraph (2 * r)) = 3 := by
  refine le_antisymm (bChromaticNumber_cycleGraph_le_three (by omega)) ?_
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp
    (realizes_oneOneOne_cycleGraph (n := 2 * r) (Or.inr (by omega)))
  have h1 : ∀ i : Fin 3, 1 ≤ (finSeq3 1 1 1) i := fun i ↦ by fin_cases i <;> simp
  exact le_bChromaticNumber (by decide) c (hc.surjective h1) (hc.isBColoring h1)

/-- Every odd cycle `C_n` (`3 ≤ n`) has chromatic number `3`. -/
theorem chromaticNumber_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd n (by omega) hodd

/-- Every odd cycle `C_n` (`3 ≤ n`) has b-chromatic number `3`. -/
theorem bChromaticNumber_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    bChromaticNumber (cycleGraph n) = 3 := by
  refine le_antisymm (bChromaticNumber_cycleGraph_le_three hn) ?_
  have hcase : n = 3 ∨ 5 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp (realizes_oneOneOne_cycleGraph (n := n) hcase)
  have h1 : ∀ i : Fin 3, 1 ≤ (finSeq3 1 1 1) i := fun i ↦ by fin_cases i <;> simp
  exact le_bChromaticNumber (by decide) c (hc.surjective h1) (hc.isBColoring h1)

/-- Odd cycles do not realize any two-term sequence. -/
theorem not_realizesTwo_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (s : Fin 2 → ℕ) :
    ¬ RealizesFinSeq (cycleGraph n) s := by
  intro hreal
  obtain ⟨c, _⟩ := realizesFinSeq_iff.mp hreal
  have hle : (cycleGraph n).chromaticNumber ≤ 2 := Colorable.chromaticNumber_le ⟨c⟩
  rw [chromaticNumber_cycleGraph_odd hn hodd] at hle
  exact absurd hle (by decide)

private lemma twoColoring_cycleGraph_even_alternates {r : ℕ} (hr : 1 ≤ r)
    (c : (cycleGraph (2 * r)).Coloring (Fin 2)) :
    ∀ k : ℕ, (hk : k < 2 * r) → (c ⟨k, hk⟩ = c ⟨0, by omega⟩ ↔ Even k) := by
  have : NeZero (2 * r) := ⟨by omega⟩
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hlt : k < 2 * r := by omega
    have hadj : (cycleGraph (2 * r)).Adj ⟨k, hlt⟩ ⟨k + 1, hk⟩ := by
      have heq : (⟨k, hlt⟩ : Fin (2 * r)) + 1 = ⟨k + 1, hk⟩ := by
        ext; rw [fin_add_one_val (by omega)]; simp [hk]
      rw [← heq]
      exact (cycleGraph_adj_step (by omega) ⟨k, hlt⟩).1
    have hne : c ⟨k, hlt⟩ ≠ c ⟨k + 1, hk⟩ := c.valid hadj
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → (y = z ↔ x ≠ z) := fun x y z _ ↦ by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    rw [Nat.even_add_one, ← ih hlt, hfin2 (c ⟨k, hlt⟩) (c ⟨k + 1, hk⟩) (c ⟨0, by omega⟩) hne]

/-- In any proper `2`-coloring of `C_{2r}` (`1 ≤ r`), each color class has exactly `r` CDVs. -/
theorem cdvCount_cycleGraph_even_twoColoring {r : ℕ} (hr : 1 ≤ r)
    (c : (cycleGraph (2 * r)).Coloring (Fin 2)) (a : Fin 2) :
    cdvCount (cycleGraph (2 * r)) c a = r := by
  classical
  have : NeZero (2 * r) := ⟨by omega⟩
  have hcdv_all : ∀ v : Fin (2 * r), IsCDV (cycleGraph (2 * r)) c v := fun v ↦ by
    rw [isCDV_iff]
    intro b _
    have hadj := (cycleGraph_adj_step (by omega) v).1
    by_cases hbv : b = c v
    · exact Or.inl hbv
    · exact Or.inr ⟨v + 1, hadj, fin2_ne_eq (c.valid hadj) (Ne.symm hbv)⟩
  rw [cdvCount_eq_finset_card]
  have halt := twoColoring_cycleGraph_even_alternates hr c
  by_cases ha0 : a = c ⟨0, by omega⟩
  · subst ha0
    let f : Fin r → Fin (2 * r) := fun m ↦ ⟨2 * m.1, by omega⟩
    have hfilt : (Finset.univ.filter fun v : Fin (2 * r) ↦
        c v = c ⟨0, by omega⟩ ∧ IsCDV (cycleGraph (2 * r)) c v) = Finset.univ.image f := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hcv, _⟩
        obtain ⟨m, hm⟩ := (halt v.1 v.isLt).mp (by simpa using hcv)
        exact ⟨⟨m, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨(halt (2 * m.1) (by omega)).mpr ⟨m.1, two_mul m.1⟩, hcdv_all _⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun x y h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]
  · let f : Fin r → Fin (2 * r) := fun m ↦ ⟨2 * m.1 + 1, by omega⟩
    have hfilt : (Finset.univ.filter fun v : Fin (2 * r) ↦
        c v = a ∧ IsCDV (cycleGraph (2 * r)) c v) = Finset.univ.image f := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hcv, _⟩
        have hnev : ¬ Even v.1 := by
          rw [← halt v.1 v.isLt]
          exact fun h ↦ ha0 (hcv.symm.trans (by simpa using h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hnev
        exact ⟨⟨m, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨m, rfl⟩
        have hne0 : c ⟨2 * m.1 + 1, by omega⟩ ≠ c ⟨0, by omega⟩ := by
          rw [ne_eq, halt (2 * m.1 + 1) (by omega)]
          exact Nat.not_even_iff_odd.mpr ⟨m.1, rfl⟩
        exact ⟨fin2_ne_eq hne0.symm (Ne.symm ha0), hcdv_all _⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun x y h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]

/-- Every even cycle `C_{2r}` (`2 ≤ r`) realizes `(r, r)`. -/
theorem realizes_rr_cycleGraph_even {r : ℕ} (hr : 2 ≤ r) :
    RealizesFinSeq (cycleGraph (2 * r)) (finSeq2 r r) := by
  have : NeZero (2 * r) := ⟨by omega⟩
  let f : Fin (2 * r) → Fin 2 := fun v ↦ ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩
  let c : (cycleGraph (2 * r)).Coloring (Fin 2) :=
    cycleGraph_coloring_of_step_ne (by omega) f fun v ↦ by
      simp only [ne_eq, Fin.ext_iff]; dsimp [f]; rw [fin_add_one_val (by omega) v]
      split_ifs <;> omega
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun a ↦ ?_⟩
  rw [cdvCount_cycleGraph_even_twoColoring (by omega) c a]
  fin_cases a <;> simp

/-- No even cycle `C_{2r}` (`2 ≤ r`) realizes `(r + 1, 1)`. -/
theorem not_realizes_r_add_one_cycleGraph_even {r : ℕ} (hr : 2 ≤ r) :
    ¬ RealizesFinSeq (cycleGraph (2 * r)) (finSeq2 (r + 1) 1) := by
  intro hreal
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have h0 := (coloringRealizes_iff.mp hc) 0
  rw [cdvCount_cycleGraph_even_twoColoring (by omega) c 0, finSeq2_zero] at h0
  omega

/-! ### 4. Three-Color Necessary Bounds on Cycles -/

/-- If `C_n` admits a surjective `3`-coloring with at least `r` vertices of color `a` and at least
`s` CDVs of another color `b ≠ a`, then `2 * r + s ≤ n`. -/
theorem cycleGraph_two_mul_add_le {n r s : ℕ} {c : (cycleGraph n).Coloring (Fin 3)}
    (hsurj : Function.Surjective c) {a b : Fin 3} (hab : a ≠ b)
    (hr : r ≤ (Finset.univ.filter fun v : Fin n ↦ c v = a).card)
    (hs : s ≤ cdvCount (cycleGraph n) c b) :
    2 * r + s ≤ n := by
  classical
  have hn3 : 3 ≤ n := by simpa using Fintype.card_le_of_surjective c hsurj
  have : NeZero n := ⟨by omega⟩
  let X : Finset (Fin n) := Finset.univ.filter fun v ↦ c v = a
  let X1 : Finset (Fin n) := X.image (· + 1)
  let Y : Finset (Fin n) := Finset.univ.filter fun v ↦ c v = b ∧ IsCDV (cycleGraph n) c v
  let f : Fin n → Fin n := fun y ↦ if c (y - 1) = a then y + 1 else y
  let Z : Finset (Fin n) := Y.image f
  have hX : r ≤ X.card := by convert hr
  have hX1_card : X1.card = X.card :=
    Finset.card_image_of_injective X fun x y h ↦ add_right_cancel h
  have hdisj_XX1 : Disjoint X X1 := by
    rw [Finset.disjoint_left]
    intro v hvX hvX1
    rw [Finset.mem_filter] at hvX
    rcases Finset.mem_image.mp hvX1 with ⟨x, hx, rfl⟩
    exact c.valid (cycleGraph_adj_step (by omega) x).1
      ((Finset.mem_filter.mp hx).2.trans hvX.2.symm)
  have hY_other : ∀ y ∈ Y, c (y - 1) = a → c (y + 1) ≠ b ∧ c (y + 1) ≠ a := by
    intro y hy ha_m
    have hy' : y ∈ Finset.univ ∧ c y = b ∧ IsCDV (cycleGraph n) c y :=
      Finset.mem_filter.mp hy
    obtain ⟨d, hda, hdb⟩ : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
      fin_cases a <;> fin_cases b <;> first
        | exact (hab rfl).elim
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    have hd_nbr := cycleGraph_cdv_three_neighbors hn3 hsurj hy'.2.2
      (by rw [hy'.2.1]; exact hdb)
    have hcp_d : c (y + 1) = d := by
      rcases hd_nbr with hm | hp
      · rw [ha_m] at hm; exact (hda hm.symm).elim
      · exact hp
    rw [hcp_d]; exact ⟨hdb, hda⟩
  have hdisj_XZ : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro v hvX hvZ
    rw [Finset.mem_filter] at hvX
    rcases Finset.mem_image.mp hvZ with ⟨y, hy, rfl⟩
    have hy' : y ∈ Finset.univ ∧ c y = b ∧ IsCDV (cycleGraph n) c y :=
      Finset.mem_filter.mp hy
    dsimp [f] at hvX
    split_ifs at hvX with hm
    · exact (hY_other y hy hm).2 hvX.2
    · exact hab (hvX.2.symm.trans hy'.2.1)
  have hdisj_X1Z : Disjoint X1 Z := by
    rw [Finset.disjoint_left]
    intro v hvX1 hvZ
    rcases Finset.mem_image.mp hvX1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hvZ with ⟨y, hy, hyf⟩
    have hx' : x ∈ Finset.univ ∧ c x = a := Finset.mem_filter.mp hx
    have hy' : y ∈ Finset.univ ∧ c y = b ∧ IsCDV (cycleGraph n) c y :=
      Finset.mem_filter.mp hy
    dsimp [f] at hyf
    split_ifs at hyf with hm
    · rw [add_right_cancel hyf.symm] at hx'; exact hab (hx'.2.symm.trans hy'.2.1)
    · rw [eq_sub_of_add_eq hyf.symm] at hx'; exact hm hx'.2
  have hf_inj : Set.InjOn f Y := by
    intro y₁ hy₁ y₂ hy₂ hfeq
    have hy₁' : y₁ ∈ Finset.univ ∧ c y₁ = b ∧ IsCDV (cycleGraph n) c y₁ :=
      Finset.mem_filter.mp hy₁
    have hy₂' : y₂ ∈ Finset.univ ∧ c y₂ = b ∧ IsCDV (cycleGraph n) c y₂ :=
      Finset.mem_filter.mp hy₂
    dsimp [f] at hfeq
    by_cases h1 : c (y₁ - 1) = a <;> by_cases h2 : c (y₂ - 1) = a <;>
      simp only [h1, h2, ↓reduceIte] at hfeq
    · exact add_right_cancel hfeq
    · exfalso; have hne := (hY_other y₁ hy₁ h1).1; rw [hfeq, hy₂'.2.1] at hne; exact hne rfl
    · exfalso; have hne := (hY_other y₂ hy₂ h2).1; rw [← hfeq, hy₁'.2.1] at hne; exact hne rfl
    · exact hfeq
  have hZ_card : Z.card = Y.card := Finset.card_image_of_injOn hf_inj
  have hY : s ≤ Y.card := by rw [← cdvCount_eq_finset_card _ _ b]; exact hs
  have hunion : (X ∪ X1 ∪ Z).card ≤ n := by simpa using Finset.card_le_univ (X ∪ X1 ∪ Z)
  have hsum : (X ∪ X1 ∪ Z).card = X.card + X1.card + Z.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_XZ, hdisj_X1Z⟩),
      Finset.card_union_of_disjoint hdisj_XX1]
  omega

/-- If `C_n` realizes `(r, s, t)` (with `1 ≤ r, s, t`), then `2 * r + s ≤ n`. -/
theorem realizesFinSeq3_cycleGraph_two_mul_add_le {n r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hreal : RealizesFinSeq (cycleGraph n) (finSeq3 r s t)) :
    2 * r + s ≤ n := by
  classical
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hpos : ∀ i : Fin 3, 1 ≤ finSeq3 r s t i := fun i ↦ by fin_cases i <;> simpa
  have hr' : r ≤ (Finset.univ.filter fun v : Fin n ↦ c v = 0).card := by
    have h0 := (coloringRealizes_iff.mp hc) 0
    rw [cdvCount_eq_finset_card, finSeq3_zero] at h0
    refine h0.trans (Finset.card_le_card fun v hv ↦ ?_)
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1⟩
  exact cycleGraph_two_mul_add_le (hc.surjective hpos) (by decide : (0 : Fin 3) ≠ 1) hr'
    (by simpa using (coloringRealizes_iff.mp hc) 1)

/-- If `C_n` admits a surjective `3`-coloring in which every vertex of color `a` is a CDV,
and there are `r` vertices of color `a`, then `n - r` is even. -/
theorem cycleGraph_even_sub_of_all_cdv {n r : ℕ} {c : (cycleGraph n).Coloring (Fin 3)}
    (hsurj : Function.Surjective c) (a : Fin 3)
    (hr : (Finset.univ.filter fun v : Fin n ↦ c v = a).card = r)
    (hcdv : ∀ v : Fin n, c v = a → IsCDV (cycleGraph n) c v) :
    Even (n - r) := by
  have hn3 : 3 ≤ n := by simpa using Fintype.card_le_of_surjective c hsurj
  have : NeZero n := ⟨by omega⟩
  let sgn : Fin n → Bool := fun u ↦
    if c u = a then !(decide (c (u - 1) = a + 1)) else decide (c u = a + 1)
  have hsgn_step : ∀ u : Fin n, sgn (u + 1) = xor (sgn u) (decide (c u ≠ a)) := by
    intro u
    have hvalid : c u ≠ c (u + 1) := c.valid (cycleGraph_adj_step (by omega) u).1
    by_cases hu : c u = a
    · have hup : c (u + 1) ≠ a := by rw [← hu]; exact hvalid.symm
      have hne1 : a + 1 ≠ c u := by rw [hu]; fin_cases a <;> decide
      have hne2 : a + 2 ≠ c u := by rw [hu]; fin_cases a <;> decide
      have h1 := cycleGraph_cdv_three_neighbors hn3 hsurj (hcdv u hu) hne1
      have h2 := cycleGraph_cdv_three_neighbors hn3 hsurj (hcdv u hu) hne2
      have hne_ap : a + 1 ≠ a + 2 := by fin_cases a <;> decide
      have hiff : c (u - 1) = a + 1 ↔ c (u + 1) ≠ a + 1 := by
        refine ⟨fun hm hp ↦ ?_, fun hnp ↦ h1.elim id (fun h ↦ (hnp h).elim)⟩
        rw [hm] at h2
        exact h2.elim hne_ap (fun hp2 ↦ hne_ap (hp.symm.trans hp2))
      dsimp [sgn]
      simp only [hu, hup, ↓reduceIte, not_true_eq_false, decide_false, Bool.xor_false]
      by_cases hcp : c (u + 1) = a + 1
      · have hcm : c (u - 1) ≠ a + 1 := fun h ↦ (hiff.mp h) hcp
        simp [hcp, hcm]
      · simp [hcp, hiff.mpr hcp]
    · by_cases hup : c (u + 1) = a
      · have hum : (u + 1) - 1 = u := add_sub_cancel_right u 1
        dsimp [sgn]
        simp only [hu, hup, hum, ↓reduceIte, not_false_eq_true, decide_true, Bool.xor_true]
      · have hiff : c (u + 1) = a + 1 ↔ c u ≠ a + 1 := by
          refine ⟨fun hp hu1 ↦ hvalid (hu1.trans hp.symm), fun hu1 ↦ ?_⟩
          exact fin3_eq_of_ne_pair (by fin_cases a <;> decide : a + 1 ≠ a)
            (by fin_cases a <;> decide : a + 1 ≠ a + 2)
            (by fin_cases a <;> decide) (c (u + 1)) hup fun h ↦ by
              have hother : c u = a + 2 := by
                fin_cases a <;>
                  exact fin3_eq_of_ne_pair (by decide) (by decide) (by decide) (c u) hu hu1
              exact hvalid (hother.trans h.symm)
        dsimp [sgn]
        simp only [hu, hup, ↓reduceIte, not_false_eq_true, decide_true, Bool.xor_true]
        by_cases hu1 : c u = a + 1
        · have hcp : c (u + 1) ≠ a + 1 := fun h ↦ (hiff.mp h) hu1
          simp [hu1, hcp]
        · simp [hu1, hiff.mpr hu1]
  have hwalk : ∀ k : ℕ,
      Even ((Finset.range k).filter fun i ↦ c ⟨i % n, Nat.mod_lt i (by omega)⟩ ≠ a).card ↔
        sgn ⟨k % n, Nat.mod_lt k (by omega)⟩ = sgn 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k % n < n := Nat.mod_lt k (by omega)
      have heq_next : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩ : Fin n) =
          ⟨k % n, hlt⟩ + 1 := by
        ext; dsimp only; rw [fin_add_one_val (by omega), Nat.add_mod]
        have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · dsimp only at h; have heq : k % n + 1 = n := by omega
          rw [heq, Nat.mod_self]
      rw [Finset.range_add_one, Finset.filter_insert, heq_next, hsgn_step]
      by_cases hck : c ⟨k % n, hlt⟩ = a
      · have hnot : ¬ (c ⟨k % n, hlt⟩ ≠ a) := not_not.mpr hck
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
        simp only [hnot, decide_false, Bool.xor_false]; exact ih
      · have hmem : k ∉ (Finset.range k).filter fun i ↦
            c ⟨i % n, Nat.mod_lt i (by omega)⟩ ≠ a := by simp
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hck).elim),
          Finset.card_insert_of_notMem hmem, Nat.even_add_one, ih]
        simp only [ne_eq, hck, not_false_eq_true, decide_true, Bool.xor_true]
        cases sgn ⟨k % n, hlt⟩ <;> cases sgn 0 <;> decide
  have hkn := hwalk n
  have hn0 : (⟨n % n, Nat.mod_lt n (by omega)⟩ : Fin n) = 0 := by ext; simp
  rw [hn0] at hkn
  have hev_range : Even ((Finset.range n).filter fun i ↦
      c ⟨i % n, Nat.mod_lt i (by omega)⟩ ≠ a).card := hkn.mpr rfl
  have hcard_eq : ((Finset.range n).filter fun i ↦
      c ⟨i % n, Nat.mod_lt i (by omega)⟩ ≠ a).card =
      (Finset.univ.filter fun u : Fin n ↦ c u ≠ a).card := by
    refine Finset.card_bij (fun i _ ↦ ⟨i % n, Nat.mod_lt i (by omega)⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) ?_ ?_
    · intro i hi j hj hij
      rw [Finset.mem_filter, Finset.mem_range] at hi hj
      have hval := congrArg Fin.val hij; dsimp at hval
      rwa [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at hval
    · intro u hu
      refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, ?_⟩,
        Fin.ext (Nat.mod_eq_of_lt u.isLt)⟩
      simpa [Nat.mod_eq_of_lt u.isLt] using (Finset.mem_filter.mp hu).2
  rw [hcard_eq] at hev_range
  have hcompl : (Finset.univ.filter fun u : Fin n ↦ c u ≠ a).card = n - r := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun u ↦ c u = a)
    have hne_eq : (Finset.univ.filter fun u : Fin n ↦ c u ≠ a) =
        Finset.univ.filter fun u : Fin n ↦ ¬ c u = a := rfl
    rw [hne_eq]
    exact Nat.eq_sub_of_add_eq' (by simpa [hr] using hsplit)
  rwa [hcompl] at hev_range

/-- If `C_n` realizes `(r, s, t)` (with `1 ≤ r, s, t`) and `n - r` is odd, then
`2 * r + s + 2 ≤ n`. -/
theorem realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd {n r s t : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hreal : RealizesFinSeq (cycleGraph n) (finSeq3 r s t)) (hodd : Odd (n - r)) :
    2 * r + s + 2 ≤ n := by
  classical
  by_contra! hlt
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hpos : ∀ i : Fin 3, 1 ≤ finSeq3 r s t i := fun i ↦ by fin_cases i <;> simpa
  have hsurj := hc.surjective hpos
  let r' := (Finset.univ.filter fun v : Fin n ↦ c v = 0).card
  have h0 : r ≤ cdvCount (cycleGraph n) c 0 := by
    simpa using (coloringRealizes_iff.mp hc) 0
  have hcdv_sub : (Finset.univ.filter fun v : Fin n ↦ c v = 0 ∧ IsCDV (cycleGraph n) c v) ⊆
      Finset.univ.filter fun v : Fin n ↦ c v = 0 := fun v hv ↦ by
    simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
  have hr_le : r ≤ r' := by
    rw [cdvCount_eq_finset_card] at h0
    exact h0.trans (Finset.card_le_card hcdv_sub)
  have hbound := cycleGraph_two_mul_add_le hsurj (by decide : (0 : Fin 3) ≠ 1) (le_refl r')
    (by simpa using (coloringRealizes_iff.mp hc) 1)
  have hr_eq : r' = r := by omega
  have hcdv_eq : (Finset.univ.filter fun v : Fin n ↦ c v = 0 ∧ IsCDV (cycleGraph n) c v) =
      Finset.univ.filter fun v : Fin n ↦ c v = 0 :=
    Finset.eq_of_subset_of_card_le hcdv_sub (by rw [← cdvCount_eq_finset_card]; omega)
  have hall_cdv : ∀ v : Fin n, c v = 0 → IsCDV (cycleGraph n) c v := fun v hv ↦ by
    have hv_mem : v ∈ Finset.univ.filter fun v : Fin n ↦ c v = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [← hcdv_eq, Finset.mem_filter] at hv_mem
    exact hv_mem.2.2
  exact (Nat.not_odd_iff_even.mpr (cycleGraph_even_sub_of_all_cdv hsurj 0 hr_eq hall_cdv)) hodd

end Papers.arxiv_2609_08484
