/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02845.Defs

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Papers.arxiv_2609_02845.StarAndBipartite

/-!
# The Subcubic Bipartite Case and Full Bipartite Bound for $\Delta \ge 3$

Unconditional proof under standard Lean axioms that every finite simple bipartite graph of maximum
degree at most $3$ with no $K_{3,3}$ connected component has $B$-chromatic index at most $6$,
together with the unified bipartite bound $q_B(G) \le \Delta(\Delta - 1)$ for all $\Delta \ge 3$,
following Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap
for $B$-colorings* (`arXiv:2609.02845`).

## Main declarations

- `isBColorable_iff_forall_connectedComponent`: connected-component factorization of
  `IsBColorable` on `SimpleGraph`.
- `thm_bipartite_three`: unconditional $q_B(G) \le 6$ bound for finite simple subcubic bipartite
  graphs with no $K_{3,3}$ component.
- `thm_bipartite_ge_three`: unified $q_B(G) \le \Delta(\Delta - 1)$ bound for finite simple
  bipartite graphs with $\Delta(G) \le \Delta$ ($\Delta \ge 3$) and no $K_{\Delta,\Delta}$
  component.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:bipartite}` and `\label{sec:mainproof}`: bipartite bound extended across $\Delta = 3$
  and $\Delta \ge 4$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-! ### 1. Connected-Component Decomposition of Simple-Graph $B$-Colorability -/

section ComponentFactorization

variable {V : Type*}

private lemma exists_component_edge {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ (C : G.ConnectedComponent) (e' : (G.induce C.supp).edgeSet),
      Sym2.map Subtype.val e'.1 = e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := (G.mem_edgeSet).mp he
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
  have hv : v ∈ C.supp := (C.mem_supp_iff v).mpr (ConnectedComponent.eq.mpr huv.symm.reachable)
  exact ⟨C, ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, rfl⟩

private lemma mem_supp_of_sym2_mem {G : SimpleGraph V} {C : G.ConnectedComponent}
    {e' : (G.induce C.supp).edgeSet} {w : V} (hw : w ∈ Sym2.map Subtype.val e'.1) :
    w ∈ C.supp := by
  rcases e' with ⟨e', _⟩
  induction e' using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact a.2; exact b.2]

private lemma mk_mem_of_sym2_mem {G : SimpleGraph V} {C : G.ConnectedComponent}
    {e' : (G.induce C.supp).edgeSet} {w : V} (hw : w ∈ C.supp)
    (hmap : w ∈ Sym2.map Subtype.val e'.1) : (⟨w, hw⟩ : C.supp) ∈ e'.1 := by
  rcases e' with ⟨s, _⟩
  induction s using Sym2.ind with | _ p q =>
  change w ∈ s(p.1, q.1) at hmap
  rw [Sym2.mem_iff] at hmap
  rcases hmap with rfl | rfl <;> simp

private lemma cast_induce_edge_map {G : SimpleGraph V} {C₁ C₂ : G.ConnectedComponent}
    (hC : C₁ = C₂) (e : (G.induce C₂.supp).edgeSet) :
    Sym2.map Subtype.val (hC ▸ e : (G.induce C₁.supp).edgeSet).1 =
      Sym2.map Subtype.val e.1 := by
  subst hC; rfl

private lemma component_edge_eq_of_eq {G : SimpleGraph V} {k : ℕ}
    (col : ∀ C : G.ConnectedComponent, (G.induce C.supp).edgeSet → Fin k)
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
    (e₁ : (G.induce C₁.supp).edgeSet) (e₂ : (G.induce C₂.supp).edgeSet)
    (he : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1) :
    col C₁ e₁ = col C₂ e₂ := by
  subst hC
  have heq : e₁ = e₂ := Subtype.ext ((Sym2.map.injective Subtype.val_injective) he)
  rw [heq]

/-- A simple graph `G` is `k`-$B$-colorable if and only if each induced connected component
`G.induce C.supp` is `k`-$B$-colorable. -/
theorem isBColorable_iff_forall_connectedComponent {G : SimpleGraph V} {k : ℕ} :
    IsBColorable G k ↔ ∀ C : G.ConnectedComponent, IsBColorable (G.induce C.supp) k := by
  simp only [isBColorable_def]
  refine ⟨fun ⟨c, hc⟩ C ↦
    let emb := Embedding.induce (G := G) C.supp
    ⟨c ∘ emb.toHom.mapEdgeSet, hc.of_hom_injective emb.toHom emb.injective⟩,
    fun hcomp ↦ ?_⟩
  classical
  choose col hcol using hcomp
  let compOf (e : G.edgeSet) : G.ConnectedComponent :=
    Classical.choose (exists_component_edge e)
  let indOf (e : G.edgeSet) : (G.induce (compOf e).supp).edgeSet :=
    Classical.choose (Classical.choose_spec (exists_component_edge e))
  have hind_eq (e : G.edgeSet) : Sym2.map Subtype.val (indOf e).1 = e.1 :=
    Classical.choose_spec (Classical.choose_spec (exists_component_edge e))
  refine ⟨fun e ↦ col (compOf e) (indOf e),
    isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj ↦ ?_⟩
  have mem_e₁ : ∀ {w : V}, w ∈ e₁.1 → w ∈ (compOf e₁).supp := fun hw ↦
    mem_supp_of_sym2_mem (hind_eq e₁ ▸ hw)
  have mem_e₂ : ∀ {w : V}, w ∈ e₂.1 → w ∈ (compOf e₂).supp := fun hw ↦
    mem_supp_of_sym2_mem (hind_eq e₂ ▸ hw)
  rcases bConflictGraph_adj.mp hadj with hl | ho
  · obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hl
    have hCeq : compOf e₁ = compOf e₂ :=
      (((compOf e₁).mem_supp_iff w).mp (mem_e₁ hw₁)).symm.trans
        (((compOf e₂).mem_supp_iff w).mp (mem_e₂ hw₂))
    let f₂ : (G.induce (compOf e₁).supp).edgeSet := hCeq ▸ indOf e₂
    have hf₂_eq : Sym2.map Subtype.val f₂.1 = e₂.1 :=
      (cast_induce_edge_map hCeq (indOf e₂)).trans (hind_eq e₂)
    rw [component_edge_eq_of_eq col hCeq.symm (indOf e₂) f₂ (hf₂_eq.trans (hind_eq e₂).symm).symm]
    refine isBColoring_iff_forall_bConflictGraph.mp (hcol (compOf e₁)) (indOf e₁) f₂
      (bConflictGraph_adj.mpr (Or.inl (lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (Subtype.ext ?_),
        ⟨w, mem_e₁ hw₁⟩, mk_mem_of_sym2_mem (mem_e₁ hw₁) (hind_eq e₁ ▸ hw₁),
        mk_mem_of_sym2_mem (mem_e₁ hw₁) (hf₂_eq ▸ hw₂)⟩)))
    rw [← hind_eq e₁, ← hf₂_eq, h]
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩ :=
      areOppositeInFourCycle_iff.mp ho
    have ha : a ∈ (compOf e₁).supp := mem_e₁ (he₁ ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ (compOf e₁).supp := mem_e₁ (he₁ ▸ Sym2.mem_mk_right a b)
    have hc_mem : c ∈ (compOf e₁).supp := ((compOf e₁).mem_supp_iff c).mpr
      ((ConnectedComponent.eq.mpr h₂.symm.reachable).trans (((compOf e₁).mem_supp_iff b).mp hb))
    have hd : d ∈ (compOf e₁).supp := ((compOf e₁).mem_supp_iff d).mpr
      ((ConnectedComponent.eq.mpr h₄.reachable).trans (((compOf e₁).mem_supp_iff a).mp ha))
    have hc₂ : c ∈ (compOf e₂).supp := mem_e₂ (he₂ ▸ Sym2.mem_mk_left c d)
    have hCeq : compOf e₁ = compOf e₂ :=
      (((compOf e₁).mem_supp_iff c).mp hc_mem).symm.trans (((compOf e₂).mem_supp_iff c).mp hc₂)
    let f₂ : (G.induce (compOf e₁).supp).edgeSet := hCeq ▸ indOf e₂
    have hf₂_eq : Sym2.map Subtype.val f₂.1 = e₂.1 :=
      (cast_induce_edge_map hCeq (indOf e₂)).trans (hind_eq e₂)
    rw [component_edge_eq_of_eq col hCeq.symm (indOf e₂) f₂ (hf₂_eq.trans (hind_eq e₂).symm).symm]
    have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ (compOf e₁).supp)))
    refine isBColoring_iff_forall_bConflictGraph.mp (hcol (compOf e₁)) (indOf e₁) f₂
      (bConflictGraph_adj.mpr (Or.inr (areOppositeInFourCycle_iff.mpr
        ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc_mem⟩, ⟨d, hd⟩,
         fun h ↦ hab (congrArg Subtype.val h), fun h ↦ hac (congrArg Subtype.val h),
         fun h ↦ had (congrArg Subtype.val h), fun h ↦ hbc (congrArg Subtype.val h),
         fun h ↦ hbd (congrArg Subtype.val h), fun h ↦ hcd (congrArg Subtype.val h),
         hinj ((hind_eq e₁).trans he₁), hinj (hf₂_eq.trans he₂), h₁, h₂, h₃, h₄⟩)))

end ComponentFactorization

/-! ### 2. Circulant Cubic Bipartite Graphs and the Unconditional $\Delta = 3$ Bound -/

section SubcubicBipartite

private def nxt {m : ℕ} (hm : 1 ≤ m) (k : Fin m) : Fin m :=
  if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩

private def prv {m : ℕ} (hm : 1 ≤ m) (k : Fin m) : Fin m :=
  if k.1 = 0 then ⟨m - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩

private lemma eq_nxt_iff {m : ℕ} (hm : 1 ≤ m) {a b : Fin m} :
    b = nxt hm a ↔ b.1 = a.1 + 1 ∨ (a.1 = m - 1 ∧ b.1 = 0) := by
  rw [Fin.ext_iff]
  dsimp only [nxt]
  split_ifs with hk <;> simp <;> omega

private lemma eq_prv_iff {m : ℕ} (hm : 1 ≤ m) {a b : Fin m} :
    b = prv hm a ↔ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = m - 1) := by
  rw [Fin.ext_iff]
  dsimp only [prv]
  split_ifs with hk <;> simp <;> omega

private lemma eq_prv_iff_nxt {m : ℕ} (hm : 1 ≤ m) {a b : Fin m} :
    b = prv hm a ↔ a = nxt hm b := by
  rw [eq_prv_iff hm, eq_nxt_iff hm]
  tauto

private lemma prv_nxt_distinct {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    prv (by omega) a ≠ a ∧ nxt (by omega) a ≠ a ∧ prv (by omega) a ≠ nxt (by omega) a := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (eq_prv_iff hm1).mp h.symm; omega
  · have := (eq_nxt_iff hm1).mp h.symm; omega
  · have h1 := (eq_prv_iff hm1).mp (rfl : prv hm1 a = prv hm1 a)
    have h2 := (eq_nxt_iff hm1).mp h
    omega

private def circulantBipartite {m : ℕ} (hm : 1 ≤ m) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inl a, .inr b => b = prv hm a ∨ b = a ∨ b = nxt hm a
    | .inr b, .inl a => b = prv hm a ∨ b = a ∨ b = nxt hm a
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with a | b <;> rcases v with a' | b' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with a | b <;> exact h⟩

private def circulantBipartiteThreeIso {m : ℕ} (hm1 : 1 ≤ m) (hm_eq : m = 3) :
    circulantBipartite hm1 ≃g completeBipartiteGraph (Fin 3) (Fin 3) := by
  subst hm_eq
  have hm_eq_dec : hm1 = (by decide : 1 ≤ 3) := Subsingleton.elim _ _
  rw [hm_eq_dec]
  refine ⟨Equiv.refl _, ?_⟩
  intro u v
  have hall : ∀ a b : Fin 3,
      b = prv (by decide) a ∨ b = a ∨ b = nxt (by decide) a := by decide
  rcases u with a | b <;> rcases v with a' | b' <;> simp [circulantBipartite, hall]

private def circulantPairColor {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) : Fin 5 :=
  if b = a then
    if a.1 = m - 1 then 2 else if a.1 % 2 = 0 then 0 else 1
  else if b = nxt hm a then 3
  else 4

private lemma circulantPairColor_diag_lt {m : ℕ} (hm : 1 ≤ m) (a : Fin m) :
    (circulantPairColor hm a a).1 < 3 := by
  simp only [circulantPairColor, ↓reduceIte]
  split_ifs <;> decide

private lemma circulantPairColor_nxt {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    circulantPairColor (by omega) a (nxt (by omega) a) = 3 := by
  have hne := (prv_nxt_distinct hm a).2.1
  simp [circulantPairColor, hne]

private lemma circulantPairColor_prv {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    circulantPairColor (by omega) a (prv (by omega) a) = 4 := by
  obtain ⟨hne1, _, hne3⟩ := prv_nxt_distinct hm a
  simp [circulantPairColor, hne1, hne3]

private lemma circulantPairColor_diag_ne_nxt {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    circulantPairColor (by omega) a a ≠
      circulantPairColor (by omega) (nxt (by omega) a) (nxt (by omega) a) := by
  have hm1 : 1 ≤ m := by omega
  have hnxt := (eq_nxt_iff hm1).mp (rfl : nxt hm1 a = nxt hm1 a)
  intro heq
  have hval := congrArg Fin.val heq
  simp only [circulantPairColor, ↓reduceIte] at hval
  split_ifs at hval <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hval <;> omega

private lemma four_cycle_cases_of_ge_five {m : ℕ} (hm : 5 ≤ m) {a₁ a₂ b₁ b₂ : Fin m}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : b₁ = prv (by omega) a₁ ∨ b₁ = a₁ ∨ b₁ = nxt (by omega) a₁)
    (h12 : b₂ = prv (by omega) a₁ ∨ b₂ = a₁ ∨ b₂ = nxt (by omega) a₁)
    (h21 : b₁ = prv (by omega) a₂ ∨ b₁ = a₂ ∨ b₁ = nxt (by omega) a₂)
    (h22 : b₂ = prv (by omega) a₂ ∨ b₂ = a₂ ∨ b₂ = nxt (by omega) a₂) :
    (a₂ = nxt (by omega) a₁ ∧ ((b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁))) ∨
    (a₁ = nxt (by omega) a₂ ∧ ((b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁))) := by
  have hm1 : 1 ≤ m := by omega
  simp only [eq_prv_iff hm1, eq_nxt_iff hm1, Fin.ext_iff] at ha hb h11 h12 h21 h22 ⊢
  omega

private lemma isBColorable_circulantBipartite_of_ge_five {m : ℕ} (hm : 5 ≤ m) :
    IsBColorable (circulantBipartite (m := m) (by omega)) 6 := by
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  let G := circulantBipartite (m := m) hm1
  let raw : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Fin 5 := fun u v ↦
    match u, v with
    | .inl a, .inr b => circulantPairColor hm1 a b
    | .inr b, .inl a => circulantPairColor hm1 a b
    | _, _ => 0
  have hsymm : ∀ u v, raw u v = raw v u := fun u v ↦ by cases u <;> cases v <;> rfl
  let c : G.edgeSet → Fin 5 := fun e ↦ Sym2.lift ⟨raw, hsymm⟩ e.1
  have hends : ∀ e : G.edgeSet, ∃ a b : Fin m,
      (b = prv hm1 a ∨ b = a ∨ b = nxt hm1 a) ∧ e.1 = s(.inl a, .inr b) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := (G.mem_edgeSet).mp he
    rcases u with a | b <;> rcases v with a' | b'
    · exact False.elim hadj
    · exact ⟨a, b', hadj, rfl⟩
    · exact ⟨a', b, hadj, Sym2.eq_swap⟩
    · exact False.elim hadj
  have hc_apply : ∀ {e : G.edgeSet} {a b : Fin m}, e.1 = s(.inl a, .inr b) →
      c e = circulantPairColor hm1 a b := fun {e _ _} he ↦ by
    change Sym2.lift ⟨raw, hsymm⟩ e.1 = _
    rw [he]; rfl
  have hinc_inl : ∀ {a b₁ b₂ : Fin m}, b₁ ≠ b₂ →
      (b₁ = prv hm1 a ∨ b₁ = a ∨ b₁ = nxt hm1 a) →
      (b₂ = prv hm1 a ∨ b₂ = a ∨ b₂ = nxt hm1 a) →
      circulantPairColor hm1 a b₁ ≠ circulantPairColor hm1 a b₂ := by
    intro a b₁ b₂ hne h₁ h₂ heq
    have hlt := circulantPairColor_diag_lt hm1 a
    have hn := circulantPairColor_nxt hm3 a
    have hp := circulantPairColor_prv hm3 a
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact hne rfl
    · rw [hp] at heq; rw [← heq] at hlt; exact absurd hlt (by decide)
    · rw [hp, hn] at heq; exact absurd heq (by decide)
    · rw [hp] at heq; rw [heq] at hlt; exact absurd hlt (by decide)
    · exact hne rfl
    · rw [hn] at heq; rw [heq] at hlt; exact absurd hlt (by decide)
    · rw [hp, hn] at heq; exact absurd heq (by decide)
    · rw [hn] at heq; rw [← heq] at hlt; exact absurd hlt (by decide)
    · exact hne rfl
  have hinc_inr : ∀ {a₁ a₂ b : Fin m}, a₁ ≠ a₂ →
      (b = prv hm1 a₁ ∨ b = a₁ ∨ b = nxt hm1 a₁) →
      (b = prv hm1 a₂ ∨ b = a₂ ∨ b = nxt hm1 a₂) →
      circulantPairColor hm1 a₁ b ≠ circulantPairColor hm1 a₂ b := by
    intro a₁ a₂ b hne h₁ h₂ heq
    have hval : ∀ {a : Fin m}, b = prv hm1 a ∨ b = a ∨ b = nxt hm1 a →
        (a = nxt hm1 b ∧ circulantPairColor hm1 a b = 4) ∨
        (a = b ∧ (circulantPairColor hm1 a b).1 < 3) ∨
        (a = prv hm1 b ∧ circulantPairColor hm1 a b = 3) := by
      intro a ha
      rcases ha with hp | rfl | hn
      · exact Or.inl ⟨(eq_prv_iff_nxt hm1).mp hp, hp ▸ circulantPairColor_prv hm3 a⟩
      · exact Or.inr (Or.inl ⟨rfl, circulantPairColor_diag_lt hm1 b⟩)
      · exact Or.inr (Or.inr ⟨(eq_prv_iff_nxt hm1).mpr hn, hn ▸ circulantPairColor_nxt hm3 a⟩)
    rcases hval h₁ with ⟨rfl, hc₁⟩ | ⟨rfl, hc₁⟩ | ⟨rfl, hc₁⟩ <;>
      rcases hval h₂ with ⟨rfl, hc₂⟩ | ⟨rfl, hc₂⟩ | ⟨rfl, hc₂⟩
    · exact hne rfl
    · rw [hc₁] at heq; rw [← heq] at hc₂; exact absurd hc₂ (by decide)
    · rw [hc₁, hc₂] at heq; exact absurd heq (by decide)
    · rw [hc₂] at heq; rw [heq] at hc₁; exact absurd hc₁ (by decide)
    · exact hne rfl
    · rw [hc₂] at heq; rw [heq] at hc₁; exact absurd hc₁ (by decide)
    · rw [hc₁, hc₂] at heq; exact absurd heq (by decide)
    · rw [hc₁] at heq; rw [← heq] at hc₂; exact absurd hc₂ (by decide)
    · exact hne rfl
  have hc_B : IsBColoring G c := isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦ by
    obtain ⟨a₁, b₁, h₁, he₁⟩ := hends e₁
    obtain ⟨a₂, b₂, h₂, he₂⟩ := hends e₂
    rw [hc_apply he₁, hc_apply he₂] at heq
    rcases bConflictGraph_adj.mp hadj with hl | ho
    · obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hl
      rw [he₁, Sym2.mem_iff] at hw₁
      rw [he₂, Sym2.mem_iff] at hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with hw | hw
      · obtain rfl := Sum.inl.inj hw
        exact hinc_inl (fun hb ↦ hne (Subtype.ext (by rw [he₁, he₂, hb]))) h₁ h₂ heq
      · exact absurd hw Sum.inl_ne_inr
      · exact absurd hw Sum.inr_ne_inl
      · obtain rfl := Sum.inr.inj hw
        exact hinc_inr (fun ha ↦ hne (Subtype.ext (by rw [he₁, he₂, ha]))) h₁ h₂ heq
    · obtain ⟨u, v, h1u, hu_ne, h1v, hv_ne, hfeq⟩ :=
        (areOppositeInFourCycle_mk_iff ((G.mem_edgeSet).mp (he₁ ▸ e₁.2)) e₂).mp
          (by convert ho using 2; exact Subtype.ext he₁.symm)
      rcases u with a' | b'
      · exact False.elim h1u
      · rcases v with a'' | b''
        · rcases Sym2.eq_iff.mp (Sym2.eq_swap.trans (hfeq.symm.trans he₂)) with ⟨ha, hb⟩ | ⟨h0, _⟩
          · have ha_eq : a'' = a₂ := Sum.inl.inj ha
            have hb_eq : b' = b₂ := Sum.inr.inj hb
            subst a''; subst b'
            have ha_ne : a₁ ≠ a₂ := fun h ↦ hv_ne (by rw [h])
            have hb_ne : b₁ ≠ b₂ := fun h ↦ hu_ne (by rw [h])
            have hc4 : ∀ a : Fin m, circulantPairColor hm1 (nxt hm1 a) a = 4 := fun a ↦ by
              have hpa : a = prv hm1 (nxt hm1 a) := (eq_prv_iff_nxt hm1).mpr rfl
              conv_lhs => arg 3; rw [hpa]
              exact circulantPairColor_prv hm3 (nxt hm1 a)
            rcases four_cycle_cases_of_ge_five hm ha_ne hb_ne h₁ h1u h1v h₂ with
              ⟨ha₂, ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩⟩ | ⟨ha₁, ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩⟩
            · rw [hb₁, hb₂, ha₂] at heq
              exact circulantPairColor_diag_ne_nxt hm3 a₁ heq
            · rw [hb₁, hb₂, ha₂, circulantPairColor_nxt hm3 a₁, hc4 a₁] at heq
              exact absurd heq (by decide)
            · rw [hb₁, hb₂, ha₁] at heq
              exact circulantPairColor_diag_ne_nxt hm3 a₂ heq.symm
            · rw [hb₁, hb₂, ha₁, circulantPairColor_nxt hm3 a₂, hc4 a₂] at heq
              exact absurd heq (by decide)
          · exact absurd h0 Sum.inl_ne_inr
        · exact False.elim h1v
  exact (hc_B.isBColorable_of_card_le (by decide : Fintype.card (Fin 5) ≤ 6))

private lemma exists_bipartite_endpoints {V : Type*} {G : SimpleGraph V} {L R : Set V}
    (hLR : G.IsBipartiteWith L R) (e : G.edgeSet) :
    ∃ x ∈ L, ∃ y ∈ R, (e : Sym2 V) = s(x, y) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  rcases hLR.mem_of_adj he with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
  · exact ⟨u, huL, v, hvR, rfl⟩
  · exact ⟨v, hvL, u, huR, Sym2.eq_swap⟩

private lemma eq_of_sym2_bipartite {V : Type*} {L R : Set V} (hdisj : Disjoint L R)
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ L) (_hx₂ : x₂ ∈ L) (_hy₁ : y₁ ∈ R) (hy₂ : y₂ ∈ R)
    (heq : s(x₁, y₁) = s(x₂, y₂)) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases Sym2.eq_iff.mp heq with h | ⟨h₁, _⟩
  · exact h
  · exact absurd (h₁ ▸ hx₁) (Set.disjoint_right.mp hdisj hy₂)

private lemma degree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have hsub : Subtype.val '' (G.induce S).neighborSet v ⊆ G.neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma isBColorable_six_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hG : G.IsBipartite) (hmax : G.maxDegree ≤ 3)
    (hno : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    IsBColorable G 6 := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨χ⟩ := hG.colorable_lineGraph_maxDegree.mono hmax
  obtain ⟨L, R, hLR⟩ := isBipartite_iff_exists_isBipartiteWith.mp hG
  let leftEnd (e : G.edgeSet) : V := Classical.choose (exists_bipartite_endpoints hLR e)
  let rightEnd (e : G.edgeSet) : V :=
    Classical.choose (Classical.choose_spec (exists_bipartite_endpoints hLR e)).2
  have hleft : ∀ e, leftEnd e ∈ L := fun e ↦
    (Classical.choose_spec (exists_bipartite_endpoints hLR e)).1
  have hright : ∀ e, rightEnd e ∈ R := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_bipartite_endpoints hLR e)).2).1
  have hend_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s(leftEnd e, rightEnd e) := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_bipartite_endpoints hLR e)).2).2
  have hadj_ends : ∀ e : G.edgeSet, G.Adj (leftEnd e) (rightEnd e) := fun e ↦ by
    have hm : (e : Sym2 V) ∈ G.edgeSet := e.2; rwa [hend_eq e] at hm
  let H (i : Fin 3) : SimpleGraph {e : G.edgeSet // χ e = i} :=
    { Adj := fun e₁ e₂ ↦ AreOppositeInFourCycle G e₁.1 e₂.1
      symm := ⟨fun _ _ h ↦ areOppositeInFourCycle_symm h⟩
      loopless := ⟨fun _ h ↦ areOppositeInFourCycle_ne h rfl⟩ }
  have hmatching : ∀ {i : Fin 3} {e₁ e₂ : {e : G.edgeSet // χ e = i}} {w : V},
      w ∈ e₁.1.1 → w ∈ e₂.1.1 → e₁ = e₂ := by
    intro i e₁ e₂ w hw₁ hw₂; by_contra hne
    exact χ.valid (lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (Subtype.ext h), w, hw₁, hw₂⟩)
      (e₁.2.trans e₂.2.symm)
  have hopp_ends : ∀ {e₁ e₂ : G.edgeSet}, AreOppositeInFourCycle G e₁ e₂ →
      G.Adj (leftEnd e₁) (rightEnd e₂) ∧ G.Adj (rightEnd e₁) (leftEnd e₂) := fun {e₁ e₂} ho ↦ by
    obtain ⟨a, b, hua, _, hvb, _, hfeq⟩ :=
      (areOppositeInFourCycle_mk_iff (hadj_ends e₁) e₂).mp
        (by convert ho using 2; exact Subtype.ext (hend_eq e₁).symm)
    obtain ⟨rfl, rfl⟩ := eq_of_sym2_bipartite hLR.disjoint (hleft e₂)
      (hLR.symm.mem_of_mem_adj (hright e₁) hvb) (hright e₂)
      (hLR.mem_of_mem_adj (hleft e₁) hua) ((hend_eq e₂).symm.trans (hfeq.trans Sym2.eq_swap))
    exact ⟨hua, hvb⟩
  by_cases hall : ∀ i : Fin 3, (H i).Colorable 2
  · let ψ : ∀ i : Fin 3, (H i).Coloring (Fin 2) := fun i ↦ Classical.choice (hall i)
    let ψ' (e : G.edgeSet) : Fin 2 := ψ (χ e) ⟨e, rfl⟩
    have hψ'_eq : ∀ {i} (e : G.edgeSet) (he : χ e = i), ψ' e = ψ i ⟨e, he⟩ := fun e he ↦ by
      subst he; rfl
    let Φ : G.edgeSet → Fin 3 × Fin 2 := fun e ↦ (χ e, ψ' e)
    have hΦ : IsBColoring G Φ := isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦ by
      have hfst : χ e₁ = χ e₂ := congrArg Prod.fst heq
      have hsnd : ψ' e₁ = ψ' e₂ := congrArg Prod.snd heq
      rcases bConflictGraph_adj.mp hadj with hl | ho
      · exact χ.valid hl hfst
      · rw [hψ'_eq e₁ rfl, hψ'_eq e₂ hfst.symm] at hsnd
        exact (ψ (χ e₁)).valid (show (H (χ e₁)).Adj ⟨e₁, rfl⟩ ⟨e₂, hfst.symm⟩ from ho) hsnd
    exact hΦ.isBColorable_of_card_le (by decide)
  · push Not at hall
    obtain ⟨i₀, hnc⟩ := hall
    have hnb : ¬ (H i₀).IsBipartite := hnc
    rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
    push Not at hnb
    obtain ⟨e₀, c, hc, hodd⟩ := hnb
    let m := c.length
    have hm3 : 3 ≤ m := hc.three_le_length
    have hm1 : 1 ≤ m := by omega
    let f (k : Fin m) : {e : G.edgeSet // χ e = i₀} := c.getVert k.1
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext
      (hc.getVert_injOn' (by simp; omega) (by simp; omega) h)
    let x (k : Fin m) : V := leftEnd (f k).1
    let y (k : Fin m) : V := rightEnd (f k).1
    have hx_inj : Function.Injective x := fun k₁ k₂ h ↦ hf_inj <|
      hmatching (w := x k₁) (hend_eq (f k₁).1 ▸ Sym2.mem_mk_left _ _)
        (h ▸ hend_eq (f k₂).1 ▸ Sym2.mem_mk_left _ _)
    have hy_inj : Function.Injective y := fun k₁ k₂ h ↦ hf_inj <|
      hmatching (w := y k₁) (hend_eq (f k₁).1 ▸ Sym2.mem_mk_right _ _)
        (h ▸ hend_eq (f k₂).1 ▸ Sym2.mem_mk_right _ _)
    have hH_nxt : ∀ k : Fin m, (H i₀).Adj (f k) (f (nxt hm1 k)) := fun k ↦ by
      have hadj := c.adj_getVert_succ k.2
      dsimp only [f, nxt]
      split_ifs with hk
      · exact hadj
      · have hlen : k.1 + 1 = c.length := by omega
        have h0 : c.getVert (k.1 + 1) = c.getVert 0 := by
          rw [hlen, Walk.getVert_length, Walk.getVert_zero]
        exact h0 ▸ hadj
    have hxy_diag : ∀ k : Fin m, G.Adj (x k) (y k) := fun k ↦ hadj_ends (f k).1
    have hxy_nxt : ∀ k : Fin m, G.Adj (x k) (y (nxt hm1 k)) :=
      fun k ↦ (hopp_ends (hH_nxt k)).1
    have hyx_nxt : ∀ k : Fin m, G.Adj (x (nxt hm1 k)) (y k) :=
      fun k ↦ ((hopp_ends (hH_nxt k)).2).symm
    have hxy_prv : ∀ k : Fin m, G.Adj (x k) (y (prv hm1 k)) := fun k ↦ by
      have h := hyx_nxt (prv hm1 k)
      rwa [((eq_prv_iff_nxt hm1).mp (rfl : prv hm1 k = prv hm1 k)).symm] at h
    have hyx_prv : ∀ k : Fin m, G.Adj (x (prv hm1 k)) (y k) := fun k ↦ by
      have h := hxy_nxt (prv hm1 k)
      rwa [((eq_prv_iff_nxt hm1).mp (rfl : prv hm1 k = prv hm1 k)).symm] at h
    have hnbr_x : ∀ a : Fin m,
        G.neighborFinset (x a) = {y (prv hm1 a), y a, y (nxt hm1 a)} := fun a ↦ by
      obtain ⟨h1, h2, h3⟩ := prv_nxt_distinct hm3 a
      let S : Finset V := {y (prv hm1 a), y a, y (nxt hm1 a)}
      have hsub : S ⊆ G.neighborFinset (x a) := fun w hw ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact hxy_prv a
        · exact hxy_diag a
        · exact hxy_nxt a
      have hcard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (hy_inj.ne h2.symm)]
        simp [hy_inj.ne h1, hy_inj.ne h3]
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, hcard]
            exact (G.degree_le_maxDegree _).trans hmax)).symm
    have hnbr_y : ∀ b : Fin m,
        G.neighborFinset (y b) = {x (prv hm1 b), x b, x (nxt hm1 b)} := fun b ↦ by
      obtain ⟨h1, h2, h3⟩ := prv_nxt_distinct hm3 b
      let S : Finset V := {x (prv hm1 b), x b, x (nxt hm1 b)}
      have hsub : S ⊆ G.neighborFinset (y b) := fun w hw ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact (hyx_prv b).symm
        · exact (hxy_diag b).symm
        · exact (hyx_nxt b).symm
      have hcard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (hx_inj.ne h2.symm)]
        simp [hx_inj.ne h1, hx_inj.ne h3]
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, hcard]
            exact (G.degree_le_maxDegree _).trans hmax)).symm
    let L₀ : Finset V := Finset.univ.image x
    let R₀ : Finset V := Finset.univ.image y
    have hwalk : ∀ {u v : V}, G.Walk u v → u ∈ L₀ ∪ R₀ → v ∈ L₀ ∪ R₀ := by
      intro u v q hu
      induction q with
      | nil => exact hu
      | @cons u w v huw _ ih =>
        refine ih ?_
        rcases Finset.mem_union.mp hu with huL | huR
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huL
          have hw := hnbr_x a ▸ (mem_neighborFinset G (x a) w).mpr huw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ _))
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp huR
          have hw := hnbr_y b ▸ (mem_neighborFinset G (y b) w).mpr huw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
    have hsurj : ∀ w : V, w ∈ L₀ ∪ R₀ := fun w ↦ by
      obtain ⟨p⟩ := hconn (x ⟨0, hm1⟩) w
      exact hwalk p (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ _)))
    let toV : Fin m ⊕ Fin m → V := fun | .inl a => x a | .inr b => y b
    have hbij : Function.Bijective toV := by
      refine ⟨?_, fun w ↦ ?_⟩
      · rintro (a₁ | b₁) (a₂ | b₂) h
        · exact congrArg Sum.inl (hx_inj h)
        · dsimp only [toV] at h
          have hxL : x a₁ ∈ L := hleft (f a₁).1
          rw [h] at hxL
          exact absurd hxL (Set.disjoint_right.mp hLR.disjoint (hright (f b₂).1))
        · dsimp only [toV] at h
          have hxL : x a₂ ∈ L := hleft (f a₂).1
          rw [← h] at hxL
          exact absurd hxL (Set.disjoint_right.mp hLR.disjoint (hright (f b₁).1))
        · exact congrArg Sum.inr (hy_inj h)
      · rcases Finset.mem_union.mp (hsurj w) with hwL | hwR
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hwL; exact ⟨.inl a, rfl⟩
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hwR; exact ⟨.inr b, rfl⟩
    let hiso : circulantBipartite hm1 ≃g G :=
      { toEquiv := Equiv.ofBijective toV hbij
        map_rel_iff' := fun {u v} ↦ by
          rcases u with a | b <;> rcases v with a' | b'
          · change G.Adj (x a) (x a') ↔ False
            simp only [iff_false]
            exact fun hadj ↦ Set.disjoint_left.mp hLR.disjoint (hleft (f a').1)
              (hLR.mem_of_mem_adj (hleft (f a).1) hadj)
          · change G.Adj (x a) (y b') ↔ b' = prv hm1 a ∨ b' = a ∨ b' = nxt hm1 a
            rw [← mem_neighborFinset, hnbr_x a]
            simp [hy_inj.eq_iff]
          · change G.Adj (y b) (x a') ↔ b = prv hm1 a' ∨ b = a' ∨ b = nxt hm1 a'
            rw [adj_comm, ← mem_neighborFinset, hnbr_x a']
            simp [hy_inj.eq_iff]
          · change G.Adj (y b) (y b') ↔ False
            simp only [iff_false]
            exact fun hadj ↦ Set.disjoint_right.mp hLR.disjoint (hright (f b').1)
              (hLR.symm.mem_of_mem_adj (hright (f b).1) hadj) }
    rcases (show m = 3 ∨ 5 ≤ m by rcases hodd with ⟨t, ht⟩; omega) with hm_eq | hm5
    · exact hno.elim (hiso.symm.trans (circulantBipartiteThreeIso hm1 hm_eq))
    · exact (isBColorable_iff_of_iso hiso).mp (isBColorable_circulantBipartite_of_ge_five hm5)

/-- **Subcubic bipartite $B$-coloring bound**: every finite simple bipartite graph `G` with
`G.maxDegree ≤ 3` and no connected component isomorphic to `K_{3,3}` satisfies
`bChromaticNumber G ≤ 6`. -/
theorem thm_bipartite_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) (hmax : G.maxDegree ≤ 3)
    (hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    bChromaticNumber G ≤ 6 := by
  classical
  refine bChromaticNumber_le_iff_of_finite.mpr
    (isBColorable_iff_forall_connectedComponent.mpr fun C ↦ ?_)
  have hmax_C : (G.induce C.supp).maxDegree ≤ 3 :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦
      (degree_induce_le C.supp v).trans ((G.degree_le_maxDegree v.1).trans hmax)
  exact isBColorable_six_of_connected C.maximal_connected_induce_supp.prop
    (hG.of_hom (Embedding.induce C.supp).toHom) hmax_C (hno C)

/-- **Unified bipartite $B$-coloring theorem for $\Delta \ge 3$**: for every `3 ≤ Δ`, every finite
simple bipartite graph `G` with `G.maxDegree ≤ Δ` and no connected component isomorphic to
`K_{Δ,Δ}` satisfies `bChromaticNumber G ≤ Δ * (Δ - 1)`. -/
theorem thm_bipartite_ge_three {V : Type*} {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (hmax : G.maxDegree ≤ Δ)
    (hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) :
    bChromaticNumber G ≤ Δ * (Δ - 1) := by
  by_cases h4 : 4 ≤ Δ
  · exact thm_bipartite h4 hG hmax hno
  · obtain rfl : Δ = 3 := by omega
    exact thm_bipartite_three hG hmax hno

end SubcubicBipartite

end Papers.arxiv_2609_02845
