module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.NewColorBipartite

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degree-Equalizing Colored Multigraph Block $G_3$

This module formalizes the parity-dependent multigraph block $G_3$ on
$\mathrm{ZMod}\,(2t_2 - 2t_1)$ equalizing new-color degrees across $Y \setminus \{y_p\}$ in both
the even-$a$ ($B_p$) and odd-$a$ ($B_p \cup D_p$) regimes of Subsection 3.3 of Stacie Baumann,
Mika Olufemi, and Stafford Yerger, *"Embedding equitable $(s,p)$-edge-colorings of $K_n$"*
(`arXiv:2610.07546v1`). All declarations in this module depend only on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.07546».G3Edge`, `Papers.«arxiv-2610.07546».g3Color`,
  `Papers.«arxiv-2610.07546».g3Graph`: edge index type, edge-coloring map, and multigraph block
  $G_3$ on $\mathrm{ZMod}\,(2t_2 - 2t_1)$.
* `Papers.«arxiv-2610.07546».g3Graph_loopSet_of_even`,
  `Papers.«arxiv-2610.07546».g3Graph_ncard_loopSet`: loop-freeness when $a$ is even and exact
  loop count (`0` for even $a$, `1` for odd $a$) at each vertex.
* `Papers.«arxiv-2610.07546».g3Graph_colorDegree_inl`,
  `Papers.«arxiv-2610.07546».g3Graph_colorDegree_inr`,
  `Papers.«arxiv-2610.07546».g2_add_g3_colorDegree_inr`: monochromatic degrees in $G_3$ and the
  combined $G_2 + G_3$ new-color degree equalization identity.
* `Papers.«arxiv-2610.07546».g3Graph_degree`,
  `Papers.«arxiv-2610.07546».g3Graph_edgeMultiplicity_le`: regularity degree formula and pairwise
  multiplicity upper bound (`2` for even $a$, `4` for odd $a$) on $G_3$.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Subsection 3.3 step (iii) in both
parity cases (`L1323–1453` and `L1533–1537`, including Figure `\label{iiiex}`).
-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2610_07546

/-! ### Modular Helpers on $\mathrm{ZMod}\,m$ -/

private theorem neg_natCast_zmod_eq_sub {m k : ℕ} (hk : k ≤ m) :
    -((k : ℕ) : ZMod m) = ((m - k : ℕ) : ZMod m) := by
  rw [eq_comm, eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]

private theorem ncard_two_mul_eq_zmod_le_two {m : ℕ} (hm_even : Even m) (hm_pos : 0 < m)
    (z : ZMod m) : {p : ZMod m | 2 * p = z}.ncard ≤ 2 := by
  have : NeZero m := ⟨by omega⟩
  by_cases hne : ({p : ZMod m | 2 * p = z}).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    rcases hm_even with ⟨k, rfl⟩
    have hsub : {p : ZMod (k + k) | 2 * p = z} ⊆ {p₀, p₀ + ((k : ℕ) : ZMod (k + k))} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp hp₀
      have h2d : 2 * (p - p₀) = 0 := by linear_combination hp - hp₀
      let d := p - p₀
      have hcast : (((2 * d.val : ℕ)) : ZMod (k + k)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        exact h2d
      have hmod : (2 * d.val) % (k + k) = 0 := by
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hd_lt : d.val < k + k := d.val_lt
      have hq_lt : q < 2 := by nlinarith
      have hd_cases : d.val = 0 ∨ d.val = k := by
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hd_cases with h0 | hk
      · left
        have hd0 : d = 0 := by
          rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]
        exact sub_eq_zero.mp hd0
      · right
        have hdk : d = ((k : ℕ) : ZMod (k + k)) := by
          rw [← ZMod.natCast_zmod_val d, hk]
        calc p = p₀ + d := (add_sub_cancel p₀ p).symm
          _ = p₀ + ((k : ℕ) : ZMod (k + k)) := by rw [hdk]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-! ### Block $G_3$: Degree-Equalizing Colored Multigraph on $\mathrm{ZMod}\,m$ -/

/-- Edge index type for block $G_3$ on `ZMod (2 * t₂ - 2 * t₁)`. -/
abbrev G3Edge (t₁ t₂ b : ℕ) : Type :=
  ZMod (2 * t₂ - 2 * t₁) ×
    (Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) / 2) ⊕
      Fin (divRemainderR t₁ t₂ b / 2) ⊕
      (Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) / 2) × Fin 2) ⊕ Unit)

private def g3Active (t₁ t₂ b : ℕ) (e : G3Edge t₁ t₂ b) : Prop :=
  match e.2 with
  | .inl _ => Even (divQuotientA t₁ t₂ b)
  | .inr _ => ¬ Even (divQuotientA t₁ t₂ b)

private def g3Ends (t₁ t₂ b : ℕ) (e : G3Edge t₁ t₂ b) : Sym2 (ZMod (2 * t₂ - 2 * t₁)) :=
  let m := 2 * t₂ - 2 * t₁
  let r := divRemainderR t₁ t₂ b
  let p := e.1
  match e.2 with
  | .inl j => s(p + ((r + (j.1 + 1) : ℕ) : ZMod m), p - ((j.1 + 1 : ℕ) : ZMod m))
  | .inr (.inl j) => s(p + ((1 + j.1 : ℕ) : ZMod m), p + ((r - j.1 : ℕ) : ZMod m))
  | .inr (.inr (.inl (j, _))) =>
      s(p + ((r + (j.1 + 1) : ℕ) : ZMod m), p - ((j.1 + 1 : ℕ) : ZMod m))
  | .inr (.inr (.inr ())) =>
      s(p + (((m + r) / 2 : ℕ) : ZMod m), p + (((m + r) / 2 : ℕ) : ZMod m))

/-- Edge-coloring map of block $G_3$, assigning new color `.inr p` to every edge indexed by $p$. -/
def g3Color (t₁ t₂ b : ℕ) (e : G3Edge t₁ t₂ b) :
    Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) :=
  .inr e.1

/-- Unfolding characterization of `g3Color`. -/
theorem g3Color_def (t₁ t₂ b : ℕ) :
    g3Color t₁ t₂ b = fun e : G3Edge t₁ t₂ b ↦
      (.inr e.1 : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) := by
  rfl

/-- Evaluation of `g3Color` on an edge of $G_3$. -/
@[simp, grind =]
theorem g3Color_apply (t₁ t₂ b : ℕ) (e : G3Edge t₁ t₂ b) :
    g3Color t₁ t₂ b e = .inr e.1 := by
  rfl

/-- Multigraph block $G_3$ on `ZMod (2 * t₂ - 2 * t₁)` equalizing new-color degrees across
$Y \setminus \{y_p\}$ for both even $a$ ($B_p$) and odd $a$ ($B_p \cup D_p$). -/
def g3Graph (t₁ t₂ b : ℕ) : Graph (ZMod (2 * t₂ - 2 * t₁)) (G3Edge t₁ t₂ b) where
  vertexSet := Set.univ
  edgeSet := {e | g3Active t₁ t₂ b e}
  IsLink e u v := g3Active t₁ t₂ b e ∧ g3Ends t₁ t₂ b e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.symm.trans h₂.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    refine Sym2.inductionOn (g3Ends t₁ t₂ b e) fun u v ↦ ?_
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ha ↦ ⟨u, v, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding characterization of `g3Graph` vertex set. -/
theorem g3Graph_def (t₁ t₂ b : ℕ) : V(g3Graph t₁ t₂ b) = Set.univ := by
  rfl

/-- Vertex set of `g3Graph`. -/
@[simp, grind =]
theorem g3Graph_vertexSet (t₁ t₂ b : ℕ) : V(g3Graph t₁ t₂ b) = Set.univ := by
  rfl

/-- Finite edge-set instance for `g3Graph` when `NeZero (2 * t₂ - 2 * t₁)`. -/
instance instFiniteEdgeSetG3Graph (t₁ t₂ b : ℕ) [NeZero (2 * t₂ - 2 * t₁)] :
    Finite E(g3Graph t₁ t₂ b) :=
  Set.Finite.to_subtype (Set.toFinite _)

private theorem g3_not_isLoopAt_nonloop {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) {e : G3Edge t₁ t₂ b} {q : ZMod (2 * t₂ - 2 * t₁)}
    (hloop : (g3Graph t₁ t₂ b).IsLoopAt e q) :
    ¬ Even (divQuotientA t₁ t₂ b) ∧
      ∃ p : ZMod (2 * t₂ - 2 * t₁), e = (p, .inr (.inr (.inr ()))) ∧
        p = q - (((2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2 : ℕ) :
          ZMod (2 * t₂ - 2 * t₁)) := by
  rw [← Graph.isLink_self_iff] at hloop
  change g3Active t₁ t₂ b e ∧ g3Ends t₁ t₂ b e = s(q, q) at hloop
  have hm := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have hr := (divalg_eq_and_lt (b := b) ht₁₂ ht₂₁).2
  rcases e with ⟨p, j | j | ⟨j, copy⟩ | ⟨⟩⟩
  · exfalso
    have ha : Even (divQuotientA t₁ t₂ b) := hloop.1
    have hmr_even := (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.1
    have hj_bound : 2 * (j.1 + 1) ≤ 2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1 := by
      have := j.2; omega
    have hsub_eq : p - ((j.1 + 1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) =
        p + ((2 * t₂ - 2 * t₁ - (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      rw [sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)]
    have hs := hloop.2; dsimp [g3Ends] at hs; rw [hsub_eq, Sym2.eq_iff] at hs
    have heq : p + ((divRemainderR t₁ t₂ b + (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) =
        p + ((2 * t₂ - 2 * t₁ - (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    have hnat := natCast_zmod_inj_of_lt (by omega) (by omega) (add_left_cancel heq)
    omega
  · exfalso
    have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp hloop.1
    have hr_even := (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).1
    have hj_lt : 2 * j.1 < divRemainderR t₁ t₂ b := by
      have := j.2; rcases hr_even with ⟨kr, hkr⟩; omega
    have hs := hloop.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
    have heq : p + ((1 + j.1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) =
        p + ((divRemainderR t₁ t₂ b - j.1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    have hnat := natCast_zmod_inj_of_lt (by omega) (by omega) (add_left_cancel heq)
    omega
  · exfalso
    have hj_bound : 2 * (j.1 + 1) ≤ 2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2 := by
      have := j.2; omega
    have hsub_eq : p - ((j.1 + 1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) =
        p + ((2 * t₂ - 2 * t₁ - (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      rw [sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)]
    have hs := hloop.2; dsimp [g3Ends] at hs; rw [hsub_eq, Sym2.eq_iff] at hs
    have heq : p + ((divRemainderR t₁ t₂ b + (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) =
        p + ((2 * t₂ - 2 * t₁ - (j.1 + 1) : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    have hnat := natCast_zmod_inj_of_lt (by omega) (by omega) (add_left_cancel heq)
    omega
  · refine ⟨hloop.1, p, rfl, ?_⟩
    have hs := hloop.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact eq_sub_of_add_eq h1

/-- When $a$ is even, block $G_3$ is loopless (`loopSet q = ∅`). -/
theorem g3Graph_loopSet_of_even {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (ha : Even (divQuotientA t₁ t₂ b))
    (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g3Graph t₁ t₂ b).loopSet q = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet]
  exact fun hloop ↦ (g3_not_isLoopAt_nonloop ht₁₂ ht₂₁ hb hb_odd hloop).1 ha

/-- Loop count of block $G_3$ at every vertex `q`: `0` when $a$ is even and `1` when $a$ is odd. -/
theorem g3Graph_ncard_loopSet {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g3Graph t₁ t₂ b).loopSet q).ncard = if Even (divQuotientA t₁ t₂ b) then 0 else 1 := by
  split_ifs with ha
  · rw [g3Graph_loopSet_of_even ht₁₂ ht₂₁ hb hb_odd ha q, Set.ncard_empty]
  · let e₀ : G3Edge t₁ t₂ b :=
      (q - (((2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2 : ℕ) : ZMod (2 * t₂ - 2 * t₁)),
        .inr (.inr (.inr ())))
    have hset : (g3Graph t₁ t₂ b).loopSet q = {e₀} := by
      ext e; simp only [Graph.mem_loopSet, Set.mem_singleton_iff]
      refine ⟨fun hloop ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨_, p, rfl, hp⟩ := g3_not_isLoopAt_nonloop ht₁₂ ht₂₁ hb hb_odd hloop
        rw [hp]
      · subst heq; rw [← Graph.isLink_self_iff]; exact ⟨ha, by simp [g3Ends, e₀]⟩
    rw [hset, Set.ncard_singleton]

/-- Old colors `.inl c` have degree `0` everywhere in `g3Graph`. -/
@[simp]
theorem g3Graph_colorDegree_inl (t₁ t₂ b : ℕ) (c : Fin (2 * t₁ + 1))
    (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inl c)).degree q = 0 := by
  let H := (g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inl c)
  have hempty : H.incidenceSet q = ∅ := by ext e; simp [H, g3Color_apply]
  have hloop : H.loopSet q = ∅ := by ext e; simp [H, g3Color_apply]
  have hfin : (H.incidenceSet q).Finite := hempty ▸ Set.finite_empty
  rw [Graph.degree_eq_ncard_add_ncard hfin, hempty, hloop, Set.ncard_empty]

/-- Unified formula for the color-`.inr p` degree of `q` in block $G_3$: `0` at `q = p`,
`if Even a then 0 else 1` when `1 ≤ (q - p).val ≤ r`, and `if Even a then 1 else 2` when
`r < (q - p).val`. -/
theorem g3Graph_colorDegree_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (p q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p)).degree q =
      if q = p then 0
      else if (q - p).val ≤ divRemainderR t₁ t₂ b then
        if Even (divQuotientA t₁ t₂ b) then 0 else 1
      else if Even (divQuotientA t₁ t₂ b) then 1 else 2 := by
  have hm_all := even_m_and_four_le ht₁₂ ht₂₁
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := hm_all.2.1
  have hr_orig : divRemainderR t₁ t₂ b ≤ 2 * t₂ - 2 * t₁ - 2 :=
    (divalg_eq_and_lt (b := b) ht₁₂ ht₂₁).2
  have hneZero : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  let H := (g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p)
  have hmem_inc : ∀ e : G3Edge t₁ t₂ b, e ∈ H.incidenceSet q ↔
      e.1 = p ∧ g3Active t₁ t₂ b e ∧ q ∈ g3Ends t₁ t₂ b e := by
    intro e
    simp only [H, Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff,
      Graph.mem_incidenceSet, Set.mem_preimage, Set.mem_singleton_iff, g3Color_apply,
      Sum.inr.injEq]
    refine ⟨fun ⟨⟨w, ha, hs⟩, hp⟩ ↦ ⟨hp, ha, hs ▸ Sym2.mem_mk_left q w⟩,
      fun ⟨hp, ha, hmem⟩ ↦ ⟨?_, hp⟩⟩
    generalize hs : g3Ends t₁ t₂ b e = s at hmem
    refine Sym2.inductionOn s (fun u v hmem hs ↦ ?_) hmem hs
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨v, ha, hs⟩
    · exact ⟨u, ha, hs.trans Sym2.eq_swap⟩
  set c := (q - p).val with hc_def
  have hc_lt : c < 2 * t₂ - 2 * t₁ := (q - p).val_lt
  have hq_eq : q = p + ((c : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
    rw [hc_def, ZMod.natCast_zmod_val, add_sub_cancel]
  have hqp_iff : q = p ↔ c = 0 :=
    ⟨fun h ↦ by subst h; simp [hc_def], fun h ↦ by rw [hq_eq, h, Nat.cast_zero, add_zero]⟩
  by_cases ha : Even (divQuotientA t₁ t₂ b)
  · have hmr_even := (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.1
    have h2div : 2 * ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) / 2) =
        2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1 :=
      Nat.mul_div_cancel' hmr_even.two_dvd
    have hloop : H.loopSet q = ∅ := by
      rw [Graph.loopSet_edgeColorSubgraph, g3Graph_loopSet_of_even ht₁₂ ht₂₁ hb hb_odd ha q,
        Set.empty_inter]
    rw [H.degree_eq_ncard_add_ncard_of_finite q, hloop, Set.ncard_empty, add_zero]
    have hinc_iff : ∀ e : G3Edge t₁ t₂ b, e ∈ H.incidenceSet q ↔
        ∃ j : Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) / 2), e = (p, .inl j) ∧
          (divRemainderR t₁ t₂ b + (j.1 + 1) = c ∨ 2 * t₂ - 2 * t₁ - (j.1 + 1) = c) := by
      intro ⟨p', tag⟩; rw [hmem_inc]
      rcases tag with j | j | ⟨j, copy⟩ | ⟨⟩
      · simp only [g3Active, g3Ends, Sym2.mem_iff, Prod.mk.injEq, Sum.inl.injEq]
        refine ⟨fun ⟨hp, _, hmem⟩ ↦ ⟨j, ⟨hp, rfl⟩, ?_⟩,
          fun ⟨j', ⟨hp, hj⟩, hcond⟩ ↦ ⟨hp, ha, ?_⟩⟩
        · subst hp
          rcases hmem with h1 | h2
          · exact Or.inl (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h1))).symm
          · rw [sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)] at h2
            exact Or.inr (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h2))).symm
        · subst hp; subst hj
          rcases hcond with h1 | h2
          · exact Or.inl (by rw [hq_eq, ← h1])
          · exact Or.inr (by rw [hq_eq, ← h2, sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)])
      · exact ⟨fun ⟨_, hact, _⟩ ↦ (hact ha).elim, fun ⟨_, he, _⟩ ↦ by cases (Prod.mk.inj he).2⟩
      · exact ⟨fun ⟨_, hact, _⟩ ↦ (hact ha).elim, fun ⟨_, he, _⟩ ↦ by cases (Prod.mk.inj he).2⟩
      · exact ⟨fun ⟨_, hact, _⟩ ↦ (hact ha).elim, fun ⟨_, he, _⟩ ↦ by cases (Prod.mk.inj he).2⟩
    by_cases hcr : c ≤ divRemainderR t₁ t₂ b
    · have hempty : H.incidenceSet q = ∅ := by
        ext e; rw [Set.mem_empty_iff_false, iff_false, hinc_iff]
        rintro ⟨j, _, h1 | h2⟩ <;> have := j.2 <;> omega
      rw [hempty, Set.ncard_empty]
      by_cases hqp : q = p
      · exact (ite_eq_left_iff.mpr fun hc ↦ (hc hqp).elim).symm
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hcr).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc ha).elim]
    · have hqp : q ≠ p := fun h ↦ hcr (by rw [hqp_iff.mp h]; omega)
      by_cases hmid : c ≤ divRemainderR t₁ t₂ b +
          (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) / 2
      · let e₀ : G3Edge t₁ t₂ b := (p, .inl ⟨c - divRemainderR t₁ t₂ b - 1, by omega⟩)
        have hset : H.incidenceSet q = {e₀} := by
          ext e; rw [hinc_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨j, he, hcond⟩ ↦ ?_, fun heq ↦ ?_⟩
          · subst he; rcases hcond with h1 | h2
            · congr 2; exact Fin.ext (by dsimp; omega)
            · have := j.2; omega
          · subst heq
            exact ⟨⟨c - divRemainderR t₁ t₂ b - 1, by omega⟩, rfl, Or.inl (by dsimp; omega)⟩
        rw [hset, Set.ncard_singleton,
          ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc ha).elim]
      · let e₀ : G3Edge t₁ t₂ b := (p, .inl ⟨2 * t₂ - 2 * t₁ - c - 1, by omega⟩)
        have hset : H.incidenceSet q = {e₀} := by
          ext e; rw [hinc_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨j, he, hcond⟩ ↦ ?_, fun heq ↦ ?_⟩
          · subst he; rcases hcond with h1 | h2
            · have := j.2; omega
            · congr 2; exact Fin.ext (by dsimp; omega)
          · subst heq; exact ⟨⟨2 * t₂ - 2 * t₁ - c - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        rw [hset, Set.ncard_singleton,
          ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc ha).elim]
  · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
    have harith := odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd
    have hr_even : Even (divRemainderR t₁ t₂ b) := harith.1
    have hmr2_even : Even (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) := harith.2.1
    have h2r : 2 * (divRemainderR t₁ t₂ b / 2) = divRemainderR t₁ t₂ b :=
      Nat.mul_div_cancel' hr_even.two_dvd
    have h2mr : 2 * ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) / 2) =
        2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2 :=
      Nat.mul_div_cancel' hmr2_even.two_dvd
    have h2sum : 2 * ((2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2) =
        2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b :=
      Nat.mul_div_cancel' (hm_all.1.add hr_even).two_dvd
    have hloop_iff : ∀ e : G3Edge t₁ t₂ b, e ∈ H.loopSet q ↔
        e = (p, .inr (.inr (.inr ()))) ∧
          c = (2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2 := by
      intro e
      simp only [H, Graph.loopSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_loopSet,
        Set.mem_preimage, Set.mem_singleton_iff, g3Color_apply, Sum.inr.injEq]
      refine ⟨fun ⟨hloop, hp⟩ ↦ ?_, fun ⟨he, hc_eq⟩ ↦ ?_⟩
      · obtain ⟨_, p', rfl, hp'⟩ := g3_not_isLoopAt_nonloop ht₁₂ ht₂₁ hb hb_odd hloop
        dsimp at hp; subst hp; refine ⟨rfl, ?_⟩
        have hq' : q = p' + (((2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2 : ℕ) :
            ZMod (2 * t₂ - 2 * t₁)) := eq_add_of_sub_eq hp'.symm
        exact natCast_zmod_inj_of_lt hc_lt (by omega) (add_left_cancel (hq_eq.symm.trans hq'))
      · subst he; refine ⟨?_, rfl⟩; rw [← Graph.isLink_self_iff]
        exact ⟨ha, by dsimp [g3Ends]; rw [hq_eq, hc_eq]⟩
    have hinc_iff : ∀ e : G3Edge t₁ t₂ b, e ∈ H.incidenceSet q ↔
        (∃ j : Fin (divRemainderR t₁ t₂ b / 2),
          e = (p, .inr (.inl j)) ∧ (1 + j.1 = c ∨ divRemainderR t₁ t₂ b - j.1 = c)) ∨
        (∃ (j : Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) / 2)) (copy : Fin 2),
          e = (p, .inr (.inr (.inl (j, copy)))) ∧
          (divRemainderR t₁ t₂ b + (j.1 + 1) = c ∨ 2 * t₂ - 2 * t₁ - (j.1 + 1) = c)) ∨
        (e = (p, .inr (.inr (.inr ()))) ∧
          c = (2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2) := by
      intro ⟨p', tag⟩; rw [hmem_inc]
      rcases tag with j | j | ⟨j, copy⟩ | ⟨⟩
      · refine ⟨fun ⟨_, hact, _⟩ ↦ (ha hact).elim, ?_⟩
        rintro (⟨_, he, _⟩ | ⟨_, _, he, _⟩ | ⟨he, _⟩) <;> cases (Prod.mk.inj he).2
      · refine ⟨fun ⟨hp, _, hmem⟩ ↦ Or.inl ⟨j, by subst hp; rfl, ?_⟩, ?_⟩
        · subst hp
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · exact Or.inl (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h1))).symm
          · have := j.2
            exact Or.inr (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h2))).symm
        · rintro (⟨j', he, hcond⟩ | ⟨_, _, he, _⟩ | ⟨he, _⟩)
          · rcases Prod.mk.inj he with ⟨rfl, htag⟩
            cases Sum.inl.inj (Sum.inr.inj htag)
            refine ⟨rfl, ha, Sym2.mem_iff.mpr ?_⟩; dsimp only [g3Ends]
            rcases hcond with h1 | h2
            · exact Or.inl (by rw [hq_eq, ← h1])
            · exact Or.inr (by rw [hq_eq, ← h2])
          · cases Sum.inr.inj (Prod.mk.inj he).2
          · cases Sum.inr.inj (Prod.mk.inj he).2
      · refine ⟨fun ⟨hp, _, hmem⟩ ↦ Or.inr (Or.inl ⟨j, copy, by subst hp; rfl, ?_⟩), ?_⟩
        · subst hp; have := j.2
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · exact Or.inl (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h1))).symm
          · rw [sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)] at h2
            exact Or.inr (natCast_zmod_inj_of_lt hc_lt (by omega)
              (add_left_cancel (hq_eq.symm.trans h2))).symm
        · rintro (⟨_, he, _⟩ | ⟨j', copy', he, hcond⟩ | ⟨he, _⟩)
          · cases Sum.inr.inj (Prod.mk.inj he).2
          · rcases Prod.mk.inj he with ⟨rfl, htag⟩
            rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj htag))) with ⟨rfl, rfl⟩
            refine ⟨rfl, ha, Sym2.mem_iff.mpr ?_⟩; dsimp only [g3Ends]
            rcases hcond with h1 | h2
            · exact Or.inl (by rw [hq_eq, ← h1])
            · have := j.2
              exact Or.inr (by rw [hq_eq, ← h2, sub_eq_add_neg, neg_natCast_zmod_eq_sub (by omega)])
          · cases Sum.inr.inj (Sum.inr.inj (Prod.mk.inj he).2)
      · refine ⟨fun ⟨hp, _, hmem⟩ ↦ Or.inr (Or.inr ⟨by subst hp; rfl, ?_⟩), ?_⟩
        · subst hp
          have h1 : q = p' + (((2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2 : ℕ) :
              ZMod (2 * t₂ - 2 * t₁)) := by
            rcases Sym2.mem_iff.mp hmem with h1 | h1 <;> exact h1
          exact natCast_zmod_inj_of_lt hc_lt (by omega) (add_left_cancel (hq_eq.symm.trans h1))
        · rintro (⟨_, he, _⟩ | ⟨_, _, he, _⟩ | ⟨he, hc_eq⟩)
          · cases Sum.inr.inj (Prod.mk.inj he).2
          · cases Sum.inr.inj (Sum.inr.inj (Prod.mk.inj he).2)
          · rcases Prod.mk.inj he with ⟨rfl, _⟩
            exact ⟨rfl, ha, Sym2.mem_iff.mpr (Or.inl (by dsimp only [g3Ends]; rw [hq_eq, hc_eq]))⟩
    rw [H.degree_eq_ncard_add_ncard_of_finite q]
    by_cases hc0 : c = 0
    · have hqp : q = p := hqp_iff.mpr hc0
      have hemp_inc : H.incidenceSet q = ∅ := by
        ext e; rw [Set.mem_empty_iff_false, iff_false, hinc_iff]
        rintro (⟨j, _, h1 | h2⟩ | ⟨j, _, _, h1 | h2⟩ | ⟨_, h1⟩)
        · have := j.2; omega
        · have := j.2; omega
        · have := j.2; omega
        · have := j.2; omega
        · omega
      have hemp_loop : H.loopSet q = ∅ := by
        ext e; rw [Set.mem_empty_iff_false, iff_false, hloop_iff]
        rintro ⟨_, h1⟩; omega
      rw [hemp_inc, hemp_loop, Set.ncard_empty,
        ite_eq_left_iff.mpr fun hc ↦ (hc hqp).elim]
    · have hqp : q ≠ p := fun h ↦ hc0 (hqp_iff.mp h)
      by_cases hcr : c ≤ divRemainderR t₁ t₂ b
      · have hemp_loop : H.loopSet q = ∅ := by
          ext e; rw [Set.mem_empty_iff_false, iff_false, hloop_iff]
          rintro ⟨_, h1⟩; omega
        by_cases hhalf : c ≤ divRemainderR t₁ t₂ b / 2
        · let e₀ : G3Edge t₁ t₂ b := (p, .inr (.inl ⟨c - 1, by omega⟩))
          have hset : H.incidenceSet q = {e₀} := by
            ext e; rw [hinc_iff, Set.mem_singleton_iff]
            refine ⟨?_, fun heq ↦ ?_⟩
            · rintro (⟨j, he, h1 | h2⟩ | ⟨j, _, _, h1 | h2⟩ | ⟨_, h1⟩)
              · subst he; congr 3; exact Fin.ext (by dsimp; omega)
              · have := j.2; omega
              · have := j.2; omega
              · have := j.2; omega
              · omega
            · subst heq; exact Or.inl ⟨⟨c - 1, by omega⟩, rfl, Or.inl (by dsimp; omega)⟩
          rw [hset, hemp_loop, Set.ncard_singleton, Set.ncard_empty, add_zero,
            ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
            ite_eq_left_iff.mpr fun hc ↦ (hc hcr).elim,
            ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]
        · let e₀ : G3Edge t₁ t₂ b := (p, .inr (.inl ⟨divRemainderR t₁ t₂ b - c, by omega⟩))
          have hset : H.incidenceSet q = {e₀} := by
            ext e; rw [hinc_iff, Set.mem_singleton_iff]
            refine ⟨?_, fun heq ↦ ?_⟩
            · rintro (⟨j, he, h1 | h2⟩ | ⟨j, _, _, h1 | h2⟩ | ⟨_, h1⟩)
              · have := j.2; omega
              · subst he; congr 3; exact Fin.ext (by dsimp; omega)
              · have := j.2; omega
              · have := j.2; omega
              · omega
            · subst heq
              exact Or.inl ⟨⟨divRemainderR t₁ t₂ b - c, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
          rw [hset, hemp_loop, Set.ncard_singleton, Set.ncard_empty, add_zero,
            ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
            ite_eq_left_iff.mpr fun hc ↦ (hc hcr).elim,
            ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]
      · by_cases hmid_eq : c = (2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2
        · let e₀ : G3Edge t₁ t₂ b := (p, .inr (.inr (.inr ())))
          have hset_inc : H.incidenceSet q = {e₀} := by
            ext e; rw [hinc_iff, Set.mem_singleton_iff]
            refine ⟨?_, fun heq ↦ heq ▸ Or.inr (Or.inr ⟨rfl, hmid_eq⟩)⟩
            rintro (⟨j, _, h1 | h2⟩ | ⟨j, _, _, h1 | h2⟩ | ⟨he, _⟩)
            · have := j.2; omega
            · have := j.2; omega
            · have := j.2; omega
            · have := j.2; omega
            · exact he
          have hset_loop : H.loopSet q = {e₀} := by
            ext e; rw [hloop_iff, Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmid_eq⟩⟩
          rw [hset_inc, hset_loop, Set.ncard_singleton,
            ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]
        · have hemp_loop : H.loopSet q = ∅ := by
            ext e; rw [Set.mem_empty_iff_false, iff_false, hloop_iff]
            exact fun h ↦ hmid_eq h.2
          by_cases hmid_lt : c < (2 * t₂ - 2 * t₁ + divRemainderR t₁ t₂ b) / 2
          · let j₀ : Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) / 2) :=
              ⟨c - divRemainderR t₁ t₂ b - 1, by omega⟩
            let e₀ : G3Edge t₁ t₂ b := (p, .inr (.inr (.inl (j₀, 0))))
            let e₁ : G3Edge t₁ t₂ b := (p, .inr (.inr (.inl (j₀, 1))))
            have hset_inc : H.incidenceSet q = {e₀, e₁} := by
              ext e; rw [hinc_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨?_, ?_⟩
              · rintro (⟨j, _, h1 | h2⟩ | ⟨j, copy, he, h1 | h2⟩ | ⟨_, h1⟩)
                · have := j.2; omega
                · have := j.2; omega
                · subst he
                  have hj : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                  subst hj; fin_cases copy; exacts [Or.inl rfl, Or.inr rfl]
                · have := j.2; omega
                · exact (hmid_eq h1).elim
              · rintro (rfl | rfl)
                · exact Or.inr (Or.inl ⟨j₀, 0, rfl, Or.inl (by dsimp [j₀]; omega)⟩)
                · exact Or.inr (Or.inl ⟨j₀, 1, rfl, Or.inl (by dsimp [j₀]; omega)⟩)
            have hne : e₀ ≠ e₁ := by simp [e₀, e₁]
            rw [hset_inc, hemp_loop, Set.ncard_pair hne, Set.ncard_empty, add_zero,
              ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]
          · let j₀ : Fin ((2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) / 2) :=
              ⟨2 * t₂ - 2 * t₁ - c - 1, by omega⟩
            let e₀ : G3Edge t₁ t₂ b := (p, .inr (.inr (.inl (j₀, 0))))
            let e₁ : G3Edge t₁ t₂ b := (p, .inr (.inr (.inl (j₀, 1))))
            have hset_inc : H.incidenceSet q = {e₀, e₁} := by
              ext e; rw [hinc_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨?_, ?_⟩
              · rintro (⟨j, _, h1 | h2⟩ | ⟨j, copy, he, h1 | h2⟩ | ⟨_, h1⟩)
                · have := j.2; omega
                · have := j.2; omega
                · have := j.2; omega
                · subst he
                  have hj : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                  subst hj; fin_cases copy; exacts [Or.inl rfl, Or.inr rfl]
                · exact (hmid_eq h1).elim
              · rintro (rfl | rfl)
                · exact Or.inr (Or.inl ⟨j₀, 0, rfl, Or.inr (by dsimp [j₀]; omega)⟩)
                · exact Or.inr (Or.inl ⟨j₀, 1, rfl, Or.inr (by dsimp [j₀]; omega)⟩)
            have hne : e₀ ≠ e₁ := by simp [e₀, e₁]
            rw [hset_inc, hemp_loop, Set.ncard_pair hne, Set.ncard_empty, add_zero,
              ite_eq_right_iff.mpr fun hc ↦ (hqp hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]

/-- **Combined $G_2 + G_3$ new-color degree identity**: for every $p, q \in \mathrm{ZMod}\,m$,
the sum of the color-`.inr p` degrees at $y_q$ across $G_2$ and $G_3$ is `0` when `q = p`,
`a + 1` when `q ≠ p` and `Even a`, and `a + 2` when `q ≠ p` and `¬ Even a`. -/
theorem g2_add_g3_colorDegree_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (p q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g2Graph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁) b).edgeColorSubgraph
        (g2Color (2 * t₁ * b + 1) (2 * t₁ + 1) (2 * t₂ - 2 * t₁) b) (.inr p)).degree (.inr q) +
      ((g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p)).degree q =
      if q = p then 0
      else if Even (divQuotientA t₁ t₂ b) then divQuotientA t₁ t₂ b + 1
      else divQuotientA t₁ t₂ b + 2 := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  rw [g3Graph_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd p q]
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      g2Graph_colorDegree_inr_inr_self (by omega) q, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hqp h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hqp h).elim]
    have hc_pos : 0 < (q - p).val := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      apply hqp
      have hsub : q - p = 0 := by
        rw [← ZMod.natCast_zmod_val (q - p), h0, Nat.cast_zero]
      exact sub_eq_zero.mp hsub
    have hc_lt : (q - p).val < 2 * t₂ - 2 * t₁ := (q - p).val_lt
    let h := (q - p).val - 1
    have hq_eq : q = p + ((h + 1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) := by
      have hh1 : h + 1 = (q - p).val := by omega
      rw [hh1, ZMod.natCast_zmod_val, add_sub_cancel]
    by_cases hcr : (q - p).val ≤ divRemainderR t₁ t₂ b
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcr).elim,
        g2Graph_colorDegree_inr_inr_of_lt_rem ht₁₂ ht₂₁ (by omega) ⟨h, by omega, hq_eq⟩]
      split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcr hc).elim,
        g2Graph_colorDegree_inr_inr_of_rem_le ht₁₂ ht₂₁ (by omega)
          ⟨h, by omega, by omega, hq_eq⟩]
      split_ifs <;> omega

/-- Total valency of block $G_3$ at every vertex `q : ZMod m`:
$m - r - 1$ when $a$ is even and $2m - r - 2$ when $a$ is odd. -/
theorem g3Graph_degree {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g3Graph t₁ t₂ b).degree q =
      if Even (divQuotientA t₁ t₂ b) then 2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1
      else 2 * (2 * t₂ - 2 * t₁) - divRemainderR t₁ t₂ b - 2 := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have hr : divRemainderR t₁ t₂ b ≤ 2 * t₂ - 2 * t₁ - 2 :=
    (divalg_eq_and_lt (b := b) ht₁₂ ht₂₁).2
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  rw [degree_eq_sum_edgeColorSubgraph (g3Graph t₁ t₂ b) Prod.fst q]
  have hsub_eq : ∀ p : ZMod (2 * t₂ - 2 * t₁),
      (g3Graph t₁ t₂ b).edgeColorSubgraph Prod.fst p =
        (g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p) := by
    intro p
    apply Graph.ext (by simp) fun e x y ↦ by simp [Graph.edgeColorSubgraph_isLink, g3Color_apply]
  simp_rw [hsub_eq, g3Graph_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd _ q]
  let e₀ : Fin (2 * t₂ - 2 * t₁) ≃ ZMod (2 * t₂ - 2 * t₁) :=
    { toFun := fun x ↦ ((x.1 : ℕ) : ZMod (2 * t₂ - 2 * t₁))
      invFun := fun z ↦ ⟨z.val, z.val_lt⟩
      left_inv := fun x ↦ Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.2])
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  let φ : Fin (2 * t₂ - 2 * t₁) ≃ ZMod (2 * t₂ - 2 * t₁) := e₀.trans (Equiv.subLeft q)
  rw [← Equiv.sum_comp φ]
  have hφ_sub : ∀ x : Fin (2 * t₂ - 2 * t₁),
      q - φ x = ((x.1 : ℕ) : ZMod (2 * t₂ - 2 * t₁)) :=
    fun x ↦ sub_sub_cancel q _
  have hφ_val : ∀ x : Fin (2 * t₂ - 2 * t₁), (q - φ x).val = x.1 := by
    intro x
    rw [hφ_sub, ZMod.val_natCast, Nat.mod_eq_of_lt x.2]
  have hφ_eq : ∀ x : Fin (2 * t₂ - 2 * t₁), (q = φ x) ↔ x.1 = 0 := by
    intro x
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := hφ_val x
      rw [← h, sub_self, ZMod.val_zero] at h0
      exact h0.symm
    · have hsub0 := hφ_sub x
      rw [h, Nat.cast_zero] at hsub0
      exact sub_eq_zero.mp hsub0
  simp_rw [hφ_eq, hφ_val, Fin.sum_univ_eq_sum_range
    (fun k ↦ if k = 0 then 0 else if k ≤ divRemainderR t₁ t₂ b then
      if Even (divQuotientA t₁ t₂ b) then 0 else 1
      else if Even (divQuotientA t₁ t₂ b) then 1 else 2) (2 * t₂ - 2 * t₁)]
  have hsplit₁ : 2 * t₂ - 2 * t₁ =
      (divRemainderR t₁ t₂ b + 1) + (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) := by omega
  rw [hsplit₁, Finset.sum_range_add]
  have hsum_lo : ∑ x ∈ Finset.range (divRemainderR t₁ t₂ b + 1),
      (if x = 0 then 0
        else if x ≤ divRemainderR t₁ t₂ b then if Even (divQuotientA t₁ t₂ b) then 0 else 1
        else if Even (divQuotientA t₁ t₂ b) then 1 else 2) =
      if Even (divQuotientA t₁ t₂ b) then 0 else divRemainderR t₁ t₂ b := by
    rw [Finset.sum_range_succ', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, add_zero]
    have hcongr : ∀ x ∈ Finset.range (divRemainderR t₁ t₂ b),
        (if x + 1 = 0 then 0
          else if x + 1 ≤ divRemainderR t₁ t₂ b then
            if Even (divQuotientA t₁ t₂ b) then 0 else 1
          else if Even (divQuotientA t₁ t₂ b) then 1 else 2) =
        if Even (divQuotientA t₁ t₂ b) then 0 else 1 := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    split_ifs <;> omega
  have hsum_hi : ∑ x ∈ Finset.range (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1),
      (if divRemainderR t₁ t₂ b + 1 + x = 0 then 0
        else if divRemainderR t₁ t₂ b + 1 + x ≤ divRemainderR t₁ t₂ b then
          if Even (divQuotientA t₁ t₂ b) then 0 else 1
        else if Even (divQuotientA t₁ t₂ b) then 1 else 2) =
      (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) *
        (if Even (divQuotientA t₁ t₂ b) then 1 else 2) := by
    have hcongr : ∀ x ∈ Finset.range (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1),
        (if divRemainderR t₁ t₂ b + 1 + x = 0 then 0
          else if divRemainderR t₁ t₂ b + 1 + x ≤ divRemainderR t₁ t₂ b then
            if Even (divQuotientA t₁ t₂ b) then 0 else 1
          else if Even (divQuotientA t₁ t₂ b) then 1 else 2) =
        if Even (divQuotientA t₁ t₂ b) then 1 else 2 := by
      intro x _
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hsum_lo, hsum_hi]
  split_ifs <;> omega

/-- Pairwise edge multiplicity upper bound for block $G_3$: for $q_1 \ne q_2$ in `ZMod m`,
`edgeMultiplicity q₁ q₂ ≤ 2` when $a$ is even and `≤ 4` when $a$ is odd. -/
theorem g3Graph_edgeMultiplicity_le {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) {q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)} (hq : q₁ ≠ q₂) :
    (g3Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ ≤
      if Even (divQuotientA t₁ t₂ b) then 2 else 4 := by
  classical
  let m := 2 * t₂ - 2 * t₁
  let r := divRemainderR t₁ t₂ b
  have hm_all := even_m_and_four_le ht₁₂ ht₂₁
  have hm_even : Even m := hm_all.1
  have hm : 4 ≤ m := hm_all.2.1
  have : NeZero m := ⟨by omega⟩
  let L := (g3Graph t₁ t₂ b).linkEdgeSet q₁ q₂
  have hz_exists : ∃ z : ZMod m, ∀ e ∈ L, 2 * e.1 = z := by
    by_cases ha : Even (divQuotientA t₁ t₂ b)
    · refine ⟨q₁ + q₂ - (r : ZMod m), fun ⟨p, tag⟩ he ↦ ?_⟩
      rw [Graph.mem_linkEdgeSet_iff] at he
      change g3Active t₁ t₂ b (p, tag) ∧ g3Ends t₁ t₂ b (p, tag) = s(q₁, q₂) at he
      rcases tag with j | j | ⟨j, copy⟩ | ⟨⟩
      · have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
      · exact (he.1 ha).elim
      · exact (he.1 ha).elim
      · exact (he.1 ha).elim
    · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
      have hr_even : Even r := (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).1
      let π : ZMod m →+* ZMod 2 := ZMod.castHom hm_even.two_dvd (ZMod 2)
      have hπ2 : ∀ x : ZMod m, π (2 * x) = 0 := fun x ↦ by
        rw [map_mul, show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by rfl, map_natCast,
          show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      have hπr : π (r : ZMod m) = 0 := by
        rcases hr_even with ⟨kr, hkr⟩
        rw [show (r : ZMod m) = 2 * (kr : ZMod m) by rw [hkr]; push_cast; ring, hπ2]
      by_cases hpar : π (q₁ + q₂) = 0
      · refine ⟨q₁ + q₂ - (r : ZMod m), fun ⟨p, tag⟩ he ↦ ?_⟩
        rw [Graph.mem_linkEdgeSet_iff] at he
        change g3Active t₁ t₂ b (p, tag) ∧ g3Ends t₁ t₂ b (p, tag) = s(q₁, q₂) at he
        rcases tag with j | j | ⟨j, copy⟩ | ⟨⟩
        · exact (ha he.1).elim
        · exfalso
          have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          have hcast : ((1 + j.1 : ℕ) : ZMod m) + ((r - j.1 : ℕ) : ZMod m) =
              (r : ZMod m) + 1 := by
            have := j.2
            rw [← Nat.cast_add, show 1 + j.1 + (r - j.1) = r + 1 by omega, Nat.cast_add,
              Nat.cast_one]
          have hsum : q₁ + q₂ = 2 * p + (r : ZMod m) + 1 := by
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination hcast
          have hπ1 : π (q₁ + q₂) = 1 := by
            rw [hsum, map_add, map_add, hπ2, hπr, map_one, add_zero, zero_add]
          exact zero_ne_one (hpar.symm.trans hπ1)
        · have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
        · have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hq (h1.symm.trans h2)).elim
          · exact (hq (h2.symm.trans h1)).elim
      · refine ⟨q₁ + q₂ - ((r : ZMod m) + 1), fun ⟨p, tag⟩ he ↦ ?_⟩
        rw [Graph.mem_linkEdgeSet_iff] at he
        change g3Active t₁ t₂ b (p, tag) ∧ g3Ends t₁ t₂ b (p, tag) = s(q₁, q₂) at he
        rcases tag with j | j | ⟨j, copy⟩ | ⟨⟩
        · exact (ha he.1).elim
        · have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          have hcast : ((1 + j.1 : ℕ) : ZMod m) + ((r - j.1 : ℕ) : ZMod m) =
              (r : ZMod m) + 1 := by
            have := j.2
            rw [← Nat.cast_add, show 1 + j.1 + (r - j.1) = r + 1 by omega, Nat.cast_add,
              Nat.cast_one]
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination -hcast
        · exfalso
          have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          have hsum : q₁ + q₂ = 2 * p + (r : ZMod m) := by
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
          exact hpar (by rw [hsum, map_add, hπ2, hπr, add_zero])
        · have hs := he.2; dsimp [g3Ends] at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hq (h1.symm.trans h2)).elim
          · exact (hq (h2.symm.trans h1)).elim
  obtain ⟨z, hz⟩ := hz_exists
  let cap := if Even (divQuotientA t₁ t₂ b) then 1 else 2
  have hfib_le : ∀ p : ZMod m, (L ∩ Prod.fst ⁻¹' {p}).ncard ≤ if 2 * p = z then cap else 0 := by
    intro p
    split_ifs with hpz
    · let H := (g3Graph t₁ t₂ b).edgeColorSubgraph (g3Color t₁ t₂ b) (.inr p)
      have hsub : L ∩ Prod.fst ⁻¹' {p} ⊆ H.incidenceSet q₁ := by
        intro e ⟨heL, hep⟩
        simp only [H, Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff,
          Graph.mem_incidenceSet, Set.mem_preimage, Set.mem_singleton_iff, g3Color_apply,
          Sum.inr.injEq]
        rw [Graph.mem_linkEdgeSet_iff] at heL
        exact ⟨⟨q₂, heL⟩, hep⟩
      have hdeg := g3Graph_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd p q₁
      have h1 : (L ∩ Prod.fst ⁻¹' {p}).ncard ≤ (H.incidenceSet q₁).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 : (H.incidenceSet q₁).ncard ≤ H.degree q₁ := by
        rw [H.degree_eq_ncard_add_ncard_of_finite q₁]; omega
      have h3 : H.degree q₁ ≤ cap := by
        rw [hdeg]; dsimp [cap]; split_ifs <;> omega
      exact h1.trans (h2.trans h3)
    · have hemp : L ∩ Prod.fst ⁻¹' {p} = ∅ := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro heL hep
        exact hpz (hep ▸ hz e heL)
      rw [hemp, Set.ncard_empty]
  rw [Graph.edgeMultiplicity_def, ncard_eq_sum_fiberwise (Set.toFinite L) Prod.fst]
  have hsum_le : ∑ p : ZMod m, (L ∩ Prod.fst ⁻¹' {p}).ncard ≤
      ∑ p : ZMod m, if 2 * p = z then cap else 0 :=
    Finset.sum_le_sum fun p _ ↦ hfib_le p
  have hsum_eq : (∑ p : ZMod m, if 2 * p = z then cap else 0) =
      {p : ZMod m | 2 * p = z}.ncard * cap := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2
    ext p
    simp
  have hz_le := ncard_two_mul_eq_zmod_le_two hm_even (by omega) z
  calc ∑ p : ZMod m, (L ∩ Prod.fst ⁻¹' {p}).ncard
      ≤ ∑ p : ZMod m, if 2 * p = z then cap else 0 := hsum_le
    _ = {p : ZMod m | 2 * p = z}.ncard * cap := hsum_eq
    _ ≤ 2 * cap := Nat.mul_le_mul_right cap hz_le
    _ = if Even (divQuotientA t₁ t₂ b) then 2 else 4 := by dsimp [cap]; split_ifs <;> omega

end Papers.arxiv_2610_07546
