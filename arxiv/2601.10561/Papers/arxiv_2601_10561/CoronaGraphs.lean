module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2601_10561.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corona `(0, b)`-Fibonacci-Legendre Cordial Graphs

This module formalizes the corona constructions in Section 3 (Theorems 3.5 and 3.7) of J. D. Andoyo,
*`(a,b)`-Fibonacci-Legendre Cordial Graphs and `k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`),
under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

- Corona graphs `G.corona (SimpleGraph.pathGraph (Int.pisanoHoradam 0 b p - 1))` for connected
  graphs `G` of order `n` and size `n (2k - 1) + ε` when `(F_1 / p) = (F_2 / p) = 1`, instantiated
  both on `K_{47}` (`ε = 0`) and on the non-complete `47`-vertex graph `K_{47} \ {e}` (`ε = -1`)
  modulo `p = 17`.
- General corona graphs `G.corona H` where both `G` and `H` have order
  `Int.pisanoHoradam 0 b p - 1` and `G` has size `(k + 1)(m + π_p(0, b) - 1) + ε`, covering both
  `p ≡ ±1 (mod 8)` and `m = 0`, instantiated on `(wheelGraph 28).corona (pathGraph 29)` (i.e.
  $W_{29} \circ P_{29}$) modulo `p = 31`.

## Main declarations

- `Papers.arxiv_2601_10561.blockRemEquiv`: canonical block-remainder bijection
  `Fin n ⊕ (Fin n × Fin (π - 1)) ≃ Fin (n * π)` shared with join labelings.
- `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_corona_pathGraph`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_top_forty_seven_corona_pathGraph`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_deleteEdge_forty_seven_corona_pathGraph`.
- `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_corona`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_corona_mod_eight`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_corona_edgeless`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_wheelGraph_corona_pathGraph_thirty_one`.

## Source correspondence

Source file: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`).

- Section 3, Theorem 3.5 `\label{thm5}` (L766–830):
  `isFibLegendreCordialGraph_corona_pathGraph`,
  `isFibLegendreCordialGraph_top_forty_seven_corona_pathGraph`,
  `isFibLegendreCordialGraph_deleteEdge_forty_seven_corona_pathGraph`.
- Section 3, Theorem 3.7 `\label{thm7}` (L880–922):
  `isFibLegendreCordialGraph_corona`,
  `isFibLegendreCordialGraph_corona_mod_eight`,
  `isFibLegendreCordialGraph_corona_edgeless`,
  `isFibLegendreCordialGraph_wheelGraph_corona_pathGraph_thirty_one`.
-/

public section

namespace Papers.arxiv_2601_10561

/-! ### 1. Modular Horadam Helpers and Corona Edge-Filter Decomposition -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma sym2_map_mk {α β : Type*} (g : α → β) (x y : α) :
    Sym2.map g s(x, y) = s(g x, g y) :=
  rfl

private lemma legendreSym_eq_of_modEq {p : ℕ} [Fact p.Prime] {x y : ℤ} (h : x ≡ y [ZMOD p]) :
    legendreSym p x = legendreSym p y := by
  rw [legendreSym.mod p x, legendreSym.mod p y, h]

private lemma abFib_zero_mul_period_modEq (b : ℤ) (p q : ℕ) :
    abFib 0 b (q * Int.pisanoHoradam 0 b p) ≡ 0 [ZMOD p] := by
  simpa using Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q 0

private lemma legendreSym_abFib_mul_add_mul (b : ℤ) (p q₁ q₂ : ℕ) [Fact p.Prime] :
    legendreSym p (abFib 0 b (q₁ * Int.pisanoHoradam 0 b p) +
      abFib 0 b (q₂ * Int.pisanoHoradam 0 b p)) = 0 := by
  rw [legendreSym_eq_of_modEq
    ((abFib_zero_mul_period_modEq b p q₁).add (abFib_zero_mul_period_modEq b p q₂))]
  simp

lemma legendreSym_abFib_mul_add_shift (b : ℤ) (p q₁ q₂ s : ℕ) [Fact p.Prime] :
    legendreSym p (abFib 0 b (q₁ * Int.pisanoHoradam 0 b p) +
      abFib 0 b (s + q₂ * Int.pisanoHoradam 0 b p)) = legendreSym p (abFib 0 b s) := by
  rw [legendreSym_eq_of_modEq ((abFib_zero_mul_period_modEq b p q₁).add
    (Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q₂ s)), zero_add]

private lemma legendreSym_abFib_shift_add_same_shift (b : ℤ) (p q₁ q₂ s : ℕ) [Fact p.Prime] :
    legendreSym p (abFib 0 b (s + q₁ * Int.pisanoHoradam 0 b p) +
      abFib 0 b (s + q₂ * Int.pisanoHoradam 0 b p)) = legendreSym p (2 * abFib 0 b s) := by
  rw [legendreSym_eq_of_modEq ((Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q₁ s).add
    (Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q₂ s)), two_mul]

private lemma legendreSym_abFib_consec_shift (b : ℤ) (p q s : ℕ) [Fact p.Prime] :
    legendreSym p (abFib 0 b (s + q * Int.pisanoHoradam 0 b p) +
      abFib 0 b ((s + 1) + q * Int.pisanoHoradam 0 b p)) = legendreSym p (abFib 0 b (s + 2)) := by
  rw [legendreSym_eq_of_modEq ((Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q s).add
    (Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q (s + 1))), ← abFib_add_two]

lemma card_filter_fin_pred_shift_one (b : ℤ) (p : ℕ) [Fact p.Prime] :
    ((Finset.univ : Finset (Fin (Int.pisanoHoradam 0 b p - 1))).filter
        fun i ↦ legendreSym p (abFib 0 b (i.val + 1)) = 1).card =
      (pisanoLegendreSet 0 b p 1).card := by
  have hπ : 0 < Int.pisanoHoradam 0 b p := Int.pisanoHoradam_pos 0 b (Fact.out : p.Prime).pos
  refine Finset.card_bij (fun i _ ↦ i.val + 1)
    (fun i hi ↦ mem_pisanoLegendreSet_iff.mpr ⟨by omega, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (Nat.add_right_cancel heq)) (fun ξ hξ ↦ ?_)
  have hξ0 : ξ ≠ 0 := fun h ↦ by subst h; simp at hξ
  rw [mem_pisanoLegendreSet_iff] at hξ
  refine ⟨⟨ξ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
  dsimp only
  rw [show ξ - 1 + 1 = ξ by omega]
  exact hξ.2

lemma four_le_and_even_pisanoHoradam_of_not_dvd {b k : ℤ} {p : ℕ}
    (hpl : IsPisanoLegendrePrime 0 b p k) (hb : ¬ (p : ℤ) ∣ b) :
    Even (Int.pisanoHoradam 0 b p) ∧ 4 ≤ Int.pisanoHoradam 0 b p := by
  have heven : Even (Int.pisanoHoradam 0 b p) :=
    Int.pisanoHoradam_zero_mul b hpl.prime hb ▸ Nat.even_pisanoFib hpl.three_le
  have hpos := Int.pisanoHoradam_pos 0 b hpl.prime.pos
  have hne2 := Int.pisanoHoradam_ne_two 0 b p
  rcases heven with ⟨t, ht⟩
  exact ⟨⟨t, ht⟩, by omega⟩

/-- Canonical block-remainder bijection partitioning `Fin (n * π)` (`0 < π`) into the `n` multiples
`q * π` and the `n * (π - 1)` nonzero-remainder indices `(r + 1) + q * π`. -/
def blockRemEquiv (n π : ℕ) (hπ : 0 < π) :
    Fin n ⊕ (Fin n × Fin (π - 1)) ≃ Fin (n * π) where
  toFun
    | .inl q => ⟨q.val * π, by nlinarith [q.isLt]⟩
    | .inr ⟨q, r⟩ => ⟨(r.val + 1) + q.val * π, by
        have hq : q.val + 1 ≤ n := q.isLt
        have hr : r.val + 1 < π := by omega
        nlinarith⟩
  invFun x :=
    if h0 : x.val % π = 0 then
      .inl ⟨x.val / π, (Nat.div_lt_iff_lt_mul hπ).mpr x.isLt⟩
    else
      .inr (⟨x.val / π, (Nat.div_lt_iff_lt_mul hπ).mpr x.isLt⟩,
        ⟨x.val % π - 1, by have := Nat.mod_lt x.val hπ; omega⟩)
  left_inv x := by
    rcases x with q | ⟨q, r⟩
    · simp [Nat.mul_div_cancel _ hπ]
    · have hr1 : r.val + 1 < π := by omega
      simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1,
        Nat.add_mul_div_right _ _ hπ, Nat.div_eq_of_lt hr1]
  right_inv x := by
    ext
    have hdiv_mod := Nat.mod_add_div x.val π
    have hmul : (x.val / π) * π = π * (x.val / π) := mul_comm _ _
    by_cases h0 : x.val % π = 0 <;> simp only [h0, ↓reduceDIte]
    · omega
    · have := Nat.pos_of_ne_zero h0; omega

@[simp]
lemma blockRemEquiv_val_inl (n π : ℕ) (hπ : 0 < π) (q : Fin n) :
    (blockRemEquiv n π hπ (Sum.inl q)).val = q.val * π := by
  rfl

@[simp]
lemma blockRemEquiv_val_inr (n π : ℕ) (hπ : 0 < π) (q : Fin n) (r : Fin (π - 1)) :
    (blockRemEquiv n π hπ (Sum.inr (q, r))).val = (r.val + 1) + q.val * π := by
  rfl

lemma two_mul_card_edgeFinset_filter {U : Type*} [Fintype U] (K : SimpleGraph U)
    [DecidableRel K.Adj] (Q : Sym2 U → Prop) [DecidablePred Q] :
    2 * (K.edgeFinset.filter Q).card =
      ((Finset.univ : Finset (U × U)).filter fun xy ↦ K.Adj xy.1 xy.2 ∧ Q s(xy.1, xy.2)).card := by
  let K' : SimpleGraph U :=
    { Adj := fun x y ↦ K.Adj x y ∧ Q s(x, y)
      symm := ⟨fun x y ⟨h1, h2⟩ ↦ ⟨K.adj_symm h1, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x h ↦ K.loopless.irrefl x h.1⟩ }
  have hfeq : K'.edgeFinset = K.edgeFinset.filter Q := by
    ext e; induction e using Sym2.ind; simp [K']
  rw [← hfeq, K'.two_mul_card_edgeFinset]

lemma card_filter_sum_prod_symm {A B : Type*} [Fintype A] [Fintype B]
    (R : A ⊕ B → A ⊕ B → Prop) [∀ x y, Decidable (R x y)] (hsym : ∀ x y, R x y ↔ R y x) :
    ((Finset.univ : Finset ((A ⊕ B) × (A ⊕ B))).filter fun xy ↦ R xy.1 xy.2).card =
      ((Finset.univ : Finset (A × A)).filter fun uv ↦ R (.inl uv.1) (.inl uv.2)).card +
        ((Finset.univ : Finset (B × B)).filter fun wz ↦ R (.inr wz.1) (.inr wz.2)).card +
        2 * ((Finset.univ : Finset (A × B)).filter fun uw ↦ R (.inl uw.1) (.inr uw.2)).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  have hcomm : (∑ b : B, ∑ a : A, if R (.inr b) (.inl a) then 1 else 0) =
      ∑ a : A, ∑ b : B, if R (.inl a) (.inr b) then 1 else 0 := by
    rw [Finset.sum_comm]; simp only [hsym]
  omega

private lemma corona_filter_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G.corona H).Adj]
    (Q : Sym2 (V ⊕ (V × W)) → Prop) [DecidablePred Q] :
    ((G.corona H).edgeFinset.filter Q).card =
      (G.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inl e)).card +
        (∑ u : V, (H.edgeFinset.filter fun e ↦ Q (Sym2.map (fun w ↦ Sum.inr (u, w)) e)).card) +
        ∑ u : V, ((Finset.univ : Finset W).filter fun w ↦ Q s(Sum.inl u, Sum.inr (u, w))).card := by
  have h2 := two_mul_card_edgeFinset_filter (G.corona H) Q
  rw [card_filter_sum_prod_symm (fun x y ↦ (G.corona H).Adj x y ∧ Q s(x, y))
    (fun x y ↦ by rw [(G.corona H).adj_comm, Sym2.eq_swap])] at h2
  have hbase :
      ((Finset.univ : Finset (V × V)).filter
          fun uv ↦ (G.corona H).Adj (.inl uv.1) (.inl uv.2) ∧ Q s(.inl uv.1, .inl uv.2)).card =
        2 * (G.edgeFinset.filter fun e ↦ Q (Sym2.map Sum.inl e)).card := by
    rw [two_mul_card_edgeFinset_filter]
    congr 1
    refine Finset.filter_congr fun ⟨u, v⟩ _ ↦ ?_
    simp [SimpleGraph.corona_adj_inl_inl]
  have hfib :
      ((Finset.univ : Finset ((V × W) × (V × W))).filter
          fun pq ↦ (G.corona H).Adj (.inr pq.1) (.inr pq.2) ∧ Q s(.inr pq.1, .inr pq.2)).card =
        2 * ∑ u : V,
          (H.edgeFinset.filter fun e ↦ Q (Sym2.map (fun w ↦ Sum.inr (u, w)) e)).card := by
    rw [Finset.mul_sum]
    simp_rw [two_mul_card_edgeFinset_filter H]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    · refine Finset.sum_congr rfl fun w₂ _ ↦
        ite_congr (by simp [SimpleGraph.corona_adj_inr_inr]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · exact Finset.sum_eq_zero fun w₂ _ ↦ by simp [SimpleGraph.corona_adj_inr_inr, hvu.symm]
  have hspoke :
      ((Finset.univ : Finset (V × (V × W))).filter
          fun up ↦ (G.corona H).Adj (.inl up.1) (.inr up.2) ∧ Q s(.inl up.1, .inr up.2)).card =
        ∑ u : V,
          ((Finset.univ : Finset W).filter fun w ↦ Q s(Sum.inl u, Sum.inr (u, w))).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, SimpleGraph.corona_adj_inl_inr]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    · simp
    · exact Finset.sum_eq_zero fun w _ ↦ by simp [hvu.symm]
  rw [hbase, hfib, hspoke] at h2
  omega

lemma inducedEdgeLabel_map {U V : Type*} (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V → ℕ)
    (g : U → V) (e : Sym2 U) :
    inducedEdgeLabel a b p f (Sym2.map g e) = inducedEdgeLabel a b p (f ∘ g) e := by
  induction e using Sym2.ind
  simp only [inducedEdgeLabel_apply, sym2_map_mk, edgeWeightSum_mk, Function.comp_apply]

private lemma corona_card_and_edgeLabelCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.corona H).Adj]
    (a b : ℤ) (p : ℕ) [Fact p.Prime]
    (f : V ⊕ (V × W) → ℕ) :
    (G.corona H).edgeFinset.card =
        G.edgeFinset.card + Fintype.card V * H.edgeFinset.card +
          Fintype.card V * Fintype.card W ∧
      edgeLabelCount (G.corona H) a b p f 1 =
        edgeLabelCount G a b p (fun u ↦ f (Sum.inl u)) 1 +
          (∑ u : V, edgeLabelCount H a b p (fun w ↦ f (Sum.inr (u, w))) 1) +
          ∑ u : V, ((Finset.univ : Finset W).filter
            fun w ↦ inducedEdgeLabel a b p f s(Sum.inl u, Sum.inr (u, w)) = 1).card := by
  refine ⟨?_, ?_⟩
  · simpa only [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.sum_const,
      Finset.card_univ, smul_eq_mul] using corona_filter_card G H (fun _ ↦ True)
  · rw [edgeLabelCount_eq_filter_card, corona_filter_card]
    simp only [inducedEdgeLabel_map, Function.comp_def, ← edgeLabelCount_eq_filter_card]

private def pathEdgeEmb (m : ℕ) : Fin (m - 1) ↪ Sym2 (Fin m) where
  toFun i := s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  inj' i₁ i₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj h1)
    · have := Fin.mk.inj h1; have := Fin.mk.inj h2; omega

@[simp]
private lemma pathEdgeEmb_apply (m : ℕ) (i : Fin (m - 1)) :
    pathEdgeEmb m i = s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := rfl

private lemma pathGraph_edgeFinset_eq_map (m : ℕ) :
    (SimpleGraph.pathGraph m).edgeFinset =
      (Finset.univ : Finset (Fin (m - 1))).map (pathEdgeEmb m) := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
    Finset.mem_map, Finset.mem_univ, true_and, pathEdgeEmb_apply, Sym2.eq_iff, Fin.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨_, hi⟩ ↦ ?_⟩
  · rcases h with huv | hvu
    · exact ⟨⟨u.val, by omega⟩, Or.inl ⟨rfl, huv⟩⟩
    · exact ⟨⟨v.val, by omega⟩, Or.inr ⟨rfl, hvu⟩⟩
  · rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

private lemma card_edgeFinset_pathGraph_eq (m : ℕ) :
    (SimpleGraph.pathGraph m).edgeFinset.card = m - 1 := by
  rw [pathGraph_edgeFinset_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma edgeLabelCount_mul_period_eq_zero {U : Type*} [Fintype U] (G : SimpleGraph U)
    (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : U → ℕ) :
    edgeLabelCount G 0 b p (fun u ↦ q u * Int.pisanoHoradam 0 b p) 1 = 0 := by
  classical
  rw [edgeLabelCount_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _; induction e using Sym2.ind
  rw [inducedEdgeLabel_eq_one_iff 0 b hp2, edgeWeightSum_mk, legendreSym_abFib_mul_add_mul]
  decide

lemma edgeLabelCount_const_shift {U : Type*} [Fintype U] (K : SimpleGraph U)
    (b : ℤ) {p m s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : U → ℕ)
    (hK : K.edgeSet.ncard = m)
    (hmod : ((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) ∨ m = 0) :
    edgeLabelCount K 0 b p (fun w ↦ s + q w * Int.pisanoHoradam 0 b p) 1 =
      if legendreSym p (abFib 0 b s) = 1 then m else 0 := by
  classical
  have hK_card : K.edgeFinset.card = m := by rw [← ncard_edgeSet_eq_card_edgeFinset, hK]
  rw [edgeLabelCount_eq_filter_card]
  rcases hmod with h8 | rfl
  · have hconst : ∀ e ∈ K.edgeFinset,
        (inducedEdgeLabel 0 b p (fun w ↦ s + q w * Int.pisanoHoradam 0 b p) e = 1) ↔
          legendreSym p (abFib 0 b s) = 1 := fun e _ ↦ by
      induction e using Sym2.ind
      rw [inducedEdgeLabel_eq_one_iff 0 b hp2, edgeWeightSum_mk,
        legendreSym_abFib_shift_add_same_shift, legendreSym_two_mul_of_modEq_eight hp2 h8]
    by_cases hleg : legendreSym p (abFib 0 b s) = 1
    · simp [Finset.filter_eq_self.mpr fun e he ↦ (hconst e he).mpr hleg, hleg, hK_card]
    · simp [Finset.filter_eq_empty_iff.mpr fun e he ↦ (hconst e he).not.mpr hleg, hleg]
  · rw [Finset.card_eq_zero.mp hK_card]; split_ifs <;> simp

/-! ### 2. Corona with `pathGraph` and `47`-Vertex Witnesses -/

private lemma card_filter_pathGraph_fiber (b : ℤ) (p : ℕ) [Fact p.Prime]
    (hπ4 : 4 ≤ Int.pisanoHoradam 0 b p)
    (hF1 : legendreSym p (abFib 0 b 1) = 1) (hF2 : legendreSym p (abFib 0 b 2) = 1) :
    ((Finset.univ : Finset (Fin (Int.pisanoHoradam 0 b p - 2))).filter
        fun i ↦ legendreSym p (abFib 0 b ((i.val + 1) + 2)) = 1).card =
      (pisanoLegendreSet 0 b p 1).card - 2 := by
  set π := Int.pisanoHoradam 0 b p
  have h1mem : 1 ∈ pisanoLegendreSet 0 b p 1 := mem_pisanoLegendreSet_iff.mpr ⟨by omega, hF1⟩
  have h2mem : 2 ∈ pisanoLegendreSet 0 b p 1 := mem_pisanoLegendreSet_iff.mpr ⟨by omega, hF2⟩
  have hbij :
      ((Finset.univ : Finset (Fin (π - 2))).filter
          fun i ↦ legendreSym p (abFib 0 b ((i.val + 1) + 2)) = 1).card =
        (((pisanoLegendreSet 0 b p 1).erase 1).erase 2).card := by
    refine Finset.card_bij (fun i _ ↦ (i.val + 3) % π) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ heq ↦ ?_) (fun ξ hξ ↦ ?_)
    · rw [Finset.mem_filter] at hi
      have hmod : (i.val + 3) % π = 0 ∨ 3 ≤ (i.val + 3) % π := by
        by_cases hlt : i.val + 3 < π
        · right; rw [Nat.mod_eq_of_lt hlt]; omega
        · left; rw [show i.val + 3 = π by omega, Nat.mod_self]
      rw [Finset.mem_erase, Finset.mem_erase, mem_pisanoLegendreSet_iff]
      refine ⟨by omega, by omega, Nat.mod_lt _ (by omega), ?_⟩
      rw [legendreSym_abFib_mod_period, show i.val + 3 = (i.val + 1) + 2 by omega]; exact hi.2
    · ext
      by_cases h1 : i₁.val + 3 < π <;> by_cases h2 : i₂.val + 3 < π
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · rw [Nat.mod_eq_of_lt h1, show i₂.val + 3 = π by omega, Nat.mod_self] at heq; omega
      · rw [show i₁.val + 3 = π by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
      · omega
    · rw [Finset.mem_erase, Finset.mem_erase, mem_pisanoLegendreSet_iff] at hξ
      rcases hξ with ⟨hne2, hne1, hlt, hleg⟩
      by_cases h0 : ξ = 0
      · subst h0
        refine ⟨⟨π - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          rwa [show (π - 3 + 1) + 2 = π by omega, ← legendreSym_abFib_mod_period 0 b p π,
            Nat.mod_self]
        · dsimp only; rw [show π - 3 + 3 = π by omega, Nat.mod_self]
      · refine ⟨⟨ξ - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rwa [show (ξ - 3 + 1) + 2 = ξ by omega]
        · dsimp only; rw [show ξ - 3 + 3 = ξ by omega, Nat.mod_eq_of_lt hlt]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h2mem⟩),
    Finset.card_erase_of_mem h1mem]
  omega

/-- If `p` is a `k`-Pisano-Legendre prime relative to `(0, b)` with `1 ≤ k` and
`(F_1(0, b) / p) = (F_2(0, b) / p) = 1`, and `G` is a connected finite simple graph of order `n`
and size `n (2k - 1) + ε` for `ε ∈ {-1, 0, 1}`, then the corona graph
`G.corona (SimpleGraph.pathGraph (Int.pisanoHoradam 0 b p - 1))` is a `(0, b)`-FLC graph
modulo `p`. -/
theorem isFibLegendreCordialGraph_corona_pathGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (b k ε : ℤ) (p : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hpl : IsPisanoLegendrePrime 0 b p k)
    (hG : G.Connected) (hε : ε ∈ ({-1, 0, 1} : Set ℤ))
    (hsize : (G.edgeSet.ncard : ℤ) = (Fintype.card V : ℤ) * (2 * k - 1) + ε)
    (hF1 : legendreSym p (abFib 0 b 1) = 1)
    (hF2 : legendreSym p (abFib 0 b 2) = 1) :
    IsFibLegendreCordialGraph
      (G.corona (SimpleGraph.pathGraph (Int.pisanoHoradam 0 b p - 1))) 0 b p := by
  classical
  have hb : ¬ (p : ℤ) ∣ b := fun hdvd ↦ by
    have hb0 : ((b : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hdvd
    have h0 : legendreSym p (abFib 0 b 1) = 0 := by
      rw [abFib_one]; exact (legendreSym.eq_zero_iff p b).mpr hb0
    omega
  have hπ4 : 4 ≤ Int.pisanoHoradam 0 b p := (four_le_and_even_pisanoHoradam_of_not_dvd hpl hb).2
  set π := Int.pisanoHoradam 0 b p
  set n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  have hcard_tot : Fintype.card (V ⊕ (V × Fin (π - 1))) = n * π := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc n + n * (π - 1) = n * (1 + (π - 1)) := by ring
      _ = n * π := by congr 1; omega
  let f : V ⊕ (V × Fin (π - 1)) ≃ Fin (Fintype.card (V ⊕ (V × Fin (π - 1)))) :=
    ((eV.sumCongr (eV.prodCongr (Equiv.refl (Fin (π - 1))))).trans
      (blockRemEquiv n π (by omega))).trans (finCongr hcard_tot.symm)
  have hf_inl : ∀ u : V, (f (Sum.inl u)).val = (eV u).val * π := fun _ ↦ rfl
  have hf_inr : ∀ (u : V) (i : Fin (π - 1)),
      (f (Sum.inr (u, i))).val = (i.val + 1) + (eV u).val * π := fun _ _ ↦ rfl
  rw [isFibLegendreCordialGraph_iff]
  refine ⟨hG.corona _, ⟨f, isFibLegendreCordialLabeling_of_edgeFinset_card _ 0 b hpl.ne_two f ?_⟩⟩
  obtain ⟨htot_card, hcnt1⟩ := corona_card_and_edgeLabelCount G (SimpleGraph.pathGraph (π - 1))
    0 b p (fun x ↦ (f x).val)
  have hbase0 : edgeLabelCount G 0 b p (fun u ↦ (f (Sum.inl u)).val) 1 = 0 :=
    edgeLabelCount_mul_period_eq_zero G b hpl.ne_two (fun u ↦ (eV u).val)
  have hfib_each : ∀ u : V,
      edgeLabelCount (SimpleGraph.pathGraph (π - 1)) 0 b p
          (fun i ↦ (f (Sum.inr (u, i))).val) 1 =
        (pisanoLegendreSet 0 b p 1).card - 2 := fun u ↦ by
    rw [edgeLabelCount_eq_filter_card, pathGraph_edgeFinset_eq_map, Finset.filter_map,
      Finset.card_map, ← card_filter_pathGraph_fiber b p hπ4 hF1 hF2]
    dsimp only [Function.comp_def]
    have hsub : π - 1 - 1 = π - 2 := by omega
    refine Finset.card_bij (fun i _ ↦ Fin.cast hsub i) (fun i hi ↦ ?_)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun j hj ↦ ⟨Fin.cast hsub.symm j, ?_, by ext; simp⟩)
    · rw [Finset.mem_filter] at hi ⊢
      have hi2 := hi.2
      rw [pathEdgeEmb_apply, inducedEdgeLabel_eq_one_iff 0 b hpl.ne_two, edgeWeightSum_mk,
        hf_inr, hf_inr] at hi2
      dsimp only [Fin.val_cast] at hi2 ⊢
      exact ⟨Finset.mem_univ _, by rwa [legendreSym_abFib_consec_shift] at hi2⟩
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [pathEdgeEmb_apply, inducedEdgeLabel_eq_one_iff 0 b hpl.ne_two, edgeWeightSum_mk,
        hf_inr, hf_inr]
      dsimp only [Fin.val_cast]; rw [legendreSym_abFib_consec_shift]; exact hj.2
  have hspoke_each : ∀ u : V,
      ((Finset.univ : Finset (Fin (π - 1))).filter fun i ↦
          inducedEdgeLabel 0 b p (fun x ↦ (f x).val)
            s(Sum.inl u, Sum.inr (u, i)) = 1).card =
        (pisanoLegendreSet 0 b p 1).card := fun u ↦ by
    rw [← card_filter_fin_pred_shift_one b p]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      inducedEdgeLabel_eq_one_iff 0 b hpl.ne_two, edgeWeightSum_mk, hf_inl, hf_inr]
    rw [legendreSym_abFib_mul_add_shift b p (eV u).val (eV u).val (i.val + 1)]
  have hΛ2 : 2 ≤ (pisanoLegendreSet 0 b p 1).card := by
    refine le_trans (by decide : 2 ≤ ({1, 2} : Finset ℕ).card) (Finset.card_le_card fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_pisanoLegendreSet_iff.mpr ⟨by omega, hF1⟩
    · rw [Finset.mem_singleton.mp hx]; exact mem_pisanoLegendreSet_iff.mpr ⟨by omega, hF2⟩
  have htwo := two_mul_card_pisanoLegendreSet_one hpl
  have hk_nat : ((2 * k - 1).toNat : ℤ) = 2 * k - 1 := Int.toNat_of_nonneg (by omega)
  have hGcard : (G.edgeFinset.card : ℤ) = (n : ℤ) * ((2 * k - 1).toNat : ℤ) + ε := by
    rw [hk_nat, ← ncard_edgeSet_eq_card_edgeFinset]; exact hsize
  rw [htot_card, card_edgeFinset_pathGraph_eq, Fintype.card_fin, hcnt1, hbase0]
  simp only [hfib_each, hspoke_each, Finset.sum_const, Finset.card_univ, smul_eq_mul, zero_add]
  rw [show π - 1 - 1 = π - 2 by omega]
  have hdiff :
      ((G.edgeFinset.card + n * (π - 2) + n * (π - 1) : ℕ) : ℤ) -
        2 * ((n * ((pisanoLegendreSet 0 b p 1).card - 2) +
          n * (pisanoLegendreSet 0 b p 1).card : ℕ) : ℤ) = ε := by
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ π), Nat.cast_sub (by omega : 1 ≤ π),
      Nat.cast_sub hΛ2, hGcard, hk_nat]
    linear_combination -(n : ℤ) * (2 * htwo)
  rw [hdiff]; rcases hε with rfl | rfl | rfl <;> norm_num

/-- Concrete witness at `b = 1`, `p = 17` (`12`-Pisano-Legendre prime with `π_17(0, 1) = 36`,
`ε = 0`): the corona of `K_{47}` (`1081 = 47 * 23` edges) with `pathGraph 35` is a `(0, 1)`-FLC
graph modulo `17`. -/
theorem isFibLegendreCordialGraph_top_forty_seven_corona_pathGraph :
    IsFibLegendreCordialGraph
      ((⊤ : SimpleGraph (Fin 47)).corona
        (SimpleGraph.pathGraph (Int.pisanoHoradam 0 1 17 - 1))) 0 1 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hconn : (⊤ : SimpleGraph (Fin 47)).Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ SimpleGraph.Reachable.refl u else SimpleGraph.Adj.reachable h⟩
  have hsize : ((⊤ : SimpleGraph (Fin 47)).edgeSet.ncard : ℤ) =
      (Fintype.card (Fin 47) : ℤ) * (2 * (12 : ℤ) - 1) + 0 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  exact isFibLegendreCordialGraph_corona_pathGraph (⊤ : SimpleGraph (Fin 47)) 1 12 0 17
    (by decide) isPisanoLegendrePrime_zero_one_seventeen hconn (by simp) hsize
    (by decide +revert) (by decide +revert)

/-- Non-complete concrete witness at `b = 1`, `p = 17`, `ε = -1`: deleting one edge `s(0, 1)` from
`K_{47}` yields a connected non-complete `47`-vertex graph of size `1080 = 47 * 23 - 1` whose
corona with `pathGraph 35` is a `(0, 1)`-FLC graph modulo `17`. -/
theorem isFibLegendreCordialGraph_deleteEdge_forty_seven_corona_pathGraph :
    IsFibLegendreCordialGraph
      (((⊤ : SimpleGraph (Fin 47)).deleteEdges {s(0, 1)}).corona
        (SimpleGraph.pathGraph (Int.pisanoHoradam 0 1 17 - 1))) 0 1 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let G := (⊤ : SimpleGraph (Fin 47)).deleteEdges {s(0, 1)}
  have hadj2 : ∀ u : Fin 47, u ≠ 2 → G.Adj u 2 := fun u hu ↦ by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hu, ?_⟩
    rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact absurd h2 (by decide)
  have hreach2 : ∀ u : Fin 47, G.Reachable u 2 := fun u ↦
    if hu : u = 2 then hu ▸ SimpleGraph.Reachable.refl (G := G) 2 else (hadj2 u hu).reachable
  have hconn : G.Connected := ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩
  have hsize : (G.edgeSet.ncard : ℤ) =
      (Fintype.card (Fin 47) : ℤ) * (2 * (12 : ℤ) - 1) + (-1) := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    have hfeq : G.edgeFinset = (⊤ : SimpleGraph (Fin 47)).edgeFinset.erase s(0, 1) := by
      ext e; simp [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
    have hmem : s((0 : Fin 47), 1) ∈ (⊤ : SimpleGraph (Fin 47)).edgeFinset := by decide
    rw [hfeq, Finset.card_erase_of_mem hmem,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  exact isFibLegendreCordialGraph_corona_pathGraph G 1 12 (-1) 17
    (by decide) isPisanoLegendrePrime_zero_one_seventeen hconn (by simp) hsize
    (by decide +revert) (by decide +revert)

/-! ### 3. General Corona `G.corona H` and `(wheelGraph 28).corona (pathGraph 29)` Witness -/

/-- If `p` is a `k`-Pisano-Legendre prime relative to `(0, b)` with `-1 ≤ k`, `H` has order
`r = Int.pisanoHoradam 0 b p - 1` and size `m`, `G` is a connected graph of order `r` and size
`(k + 1)(m + r) + ε` (`ε ∈ {-1, 0, 1}`), and either `p ≡ ±1 (mod 8)` or `m = 0`, then the corona
graph `G.corona H` is a `(0, b)`-FLC graph modulo `p`. -/
theorem isFibLegendreCordialGraph_corona {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (b k ε : ℤ) (p m : ℕ)
    (hk : -1 ≤ k) (hpl : IsPisanoLegendrePrime 0 b p k)
    (hW : Fintype.card W = Int.pisanoHoradam 0 b p - 1)
    (hH : H.edgeSet.ncard = m)
    (hG : G.Connected)
    (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1)
    (hε : ε ∈ ({-1, 0, 1} : Set ℤ))
    (hsize : (G.edgeSet.ncard : ℤ) =
      (k + 1) * ((m : ℤ) + (Int.pisanoHoradam 0 b p - 1 : ℤ)) + ε)
    (hmod : ((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) ∨ m = 0) :
    IsFibLegendreCordialGraph (G.corona H) 0 b p := by
  classical
  have : Fact p.Prime := ⟨hpl.prime⟩
  set π := Int.pisanoHoradam 0 b p
  set r := π - 1
  have hπ : 0 < π := Int.pisanoHoradam_pos 0 b hpl.prime.pos
  let eV : V ≃ Fin r := Fintype.equivFinOfCardEq hV
  let eW : W ≃ Fin r := Fintype.equivFinOfCardEq hW
  have hcard_tot : Fintype.card (V ⊕ (V × W)) = r * π := by
    rw [Fintype.card_sum, Fintype.card_prod, hV, hW]
    calc r + r * r = r * (1 + r) := by ring
      _ = r * π := by congr 1; omega
  let f : V ⊕ (V × W) ≃ Fin (Fintype.card (V ⊕ (V × W))) :=
    ((eV.sumCongr ((eV.prodCongr eW).trans (Equiv.prodComm (Fin r) (Fin r)))).trans
      (blockRemEquiv r π hπ)).trans (finCongr hcard_tot.symm)
  have hf_inl : ∀ u : V, (f (Sum.inl u)).val = (eV u).val * π := fun _ ↦ rfl
  have hf_inr : ∀ (u : V) (w : W),
      (f (Sum.inr (u, w))).val = ((eV u).val + 1) + (eW w).val * π := fun _ _ ↦ rfl
  rw [isFibLegendreCordialGraph_iff]
  refine ⟨hG.corona H, ⟨f, isFibLegendreCordialLabeling_of_edgeFinset_card _ 0 b hpl.ne_two f ?_⟩⟩
  obtain ⟨htot_card, hcnt1⟩ := corona_card_and_edgeLabelCount G H 0 b p (fun x ↦ (f x).val)
  have hH_card : H.edgeFinset.card = m := by rw [← ncard_edgeSet_eq_card_edgeFinset, hH]
  have hk_nat : ((k + 1).toNat : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
  have hG_card : (G.edgeFinset.card : ℤ) = ((k + 1).toNat : ℤ) * ((m : ℤ) + (r : ℤ)) + ε := by
    rw [hk_nat, ← ncard_edgeSet_eq_card_edgeFinset]
    rwa [← show (r : ℤ) = (π : ℤ) - 1 by rw [Nat.cast_sub hπ, Nat.cast_one]] at hsize
  have hbase0 : edgeLabelCount G 0 b p (fun u ↦ (f (Sum.inl u)).val) 1 = 0 :=
    edgeLabelCount_mul_period_eq_zero G b hpl.ne_two (fun u ↦ (eV u).val)
  have hfib_sum :
      (∑ u : V, edgeLabelCount H 0 b p (fun w ↦ (f (Sum.inr (u, w))).val) 1) =
        m * (pisanoLegendreSet 0 b p 1).card := by
    have heach : ∀ u : V,
        edgeLabelCount H 0 b p (fun w ↦ (f (Sum.inr (u, w))).val) 1 =
          if legendreSym p (abFib 0 b ((eV u).val + 1)) = 1 then m else 0 := fun u ↦ by
      rw [funext (hf_inr u)]
      exact edgeLabelCount_const_shift H b hpl.ne_two (fun w ↦ (eW w).val) hH hmod
    simp only [heach]
    rw [Equiv.sum_comp eV (fun j ↦ if legendreSym p (abFib 0 b (j.val + 1)) = 1 then m else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm m,
      card_filter_fin_pred_shift_one]
  have hspoke_sum :
      (∑ u : V, ((Finset.univ : Finset W).filter fun w ↦
          inducedEdgeLabel 0 b p (fun x ↦ (f x).val)
            s(Sum.inl u, Sum.inr (u, w)) = 1).card) =
        r * (pisanoLegendreSet 0 b p 1).card := by
    have heach : ∀ u : V,
        ((Finset.univ : Finset W).filter fun w ↦
            inducedEdgeLabel 0 b p (fun x ↦ (f x).val)
              s(Sum.inl u, Sum.inr (u, w)) = 1).card =
          if legendreSym p (abFib 0 b ((eV u).val + 1)) = 1 then r else 0 := fun u ↦ by
      have hconst : ∀ w : W,
          (inducedEdgeLabel 0 b p (fun x ↦ (f x).val) s(Sum.inl u, Sum.inr (u, w)) = 1) ↔
            legendreSym p (abFib 0 b ((eV u).val + 1)) = 1 := fun w ↦ by
        rw [inducedEdgeLabel_eq_one_iff 0 b hpl.ne_two, edgeWeightSum_mk, hf_inl, hf_inr,
          legendreSym_abFib_mul_add_shift b p (eV u).val (eW w).val ((eV u).val + 1)]
      split_ifs with hleg
      · rw [Finset.filter_eq_self.mpr fun w _ ↦ (hconst w).mpr hleg, Finset.card_univ, hW]
      · rw [Finset.filter_eq_empty_iff.mpr fun w _ ↦ (hconst w).not.mpr hleg, Finset.card_empty]
    simp only [heach]
    rw [Equiv.sum_comp eV (fun j ↦ if legendreSym p (abFib 0 b (j.val + 1)) = 1 then r else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm r,
      card_filter_fin_pred_shift_one]
  have htwo := two_mul_card_pisanoLegendreSet_one hpl
  rw [htot_card, hH_card, hV, hW, hcnt1, hbase0, hfib_sum, hspoke_sum, zero_add]
  have hdiff :
      ((G.edgeFinset.card + r * m + r * r : ℕ) : ℤ) -
        2 * ((m * (pisanoLegendreSet 0 b p 1).card +
          r * (pisanoLegendreSet 0 b p 1).card : ℕ) : ℤ) = ε := by
    push_cast; rw [hG_card, hk_nat, Nat.cast_sub hπ]
    linear_combination -((m : ℤ) + ((π : ℤ) - 1)) * htwo
  rw [hdiff]; rcases hε with rfl | rfl | rfl <;> norm_num

/-- Modulo-`8` branch of the general corona construction: when `p ≡ ±1 (mod 8)`, `G.corona H` is a
`(0, b)`-FLC graph modulo `p` for any graph `H` of order `π_p(0, b) - 1` and size `m`. -/
theorem isFibLegendreCordialGraph_corona_mod_eight {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (b k ε : ℤ) (p m : ℕ)
    (hk : -1 ≤ k) (hpl : IsPisanoLegendrePrime 0 b p k)
    (hW : Fintype.card W = Int.pisanoHoradam 0 b p - 1)
    (hH : H.edgeSet.ncard = m)
    (hG : G.Connected)
    (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1)
    (hε : ε ∈ ({-1, 0, 1} : Set ℤ))
    (hsize : (G.edgeSet.ncard : ℤ) =
      (k + 1) * ((m : ℤ) + (Int.pisanoHoradam 0 b p - 1 : ℤ)) + ε)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) :
    IsFibLegendreCordialGraph (G.corona H) 0 b p :=
  isFibLegendreCordialGraph_corona G H b k ε p m hk hpl hW hH hG hV hε hsize (Or.inl h8)

/-- Edgeless-fiber (`m = 0`) branch of the general corona construction: when `H` has size `0`,
`G.corona H` is a `(0, b)`-FLC graph modulo `p` without any modulo-`8` condition on `p`. -/
theorem isFibLegendreCordialGraph_corona_edgeless {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (b k ε : ℤ) (p : ℕ)
    (hk : -1 ≤ k) (hpl : IsPisanoLegendrePrime 0 b p k)
    (hW : Fintype.card W = Int.pisanoHoradam 0 b p - 1)
    (hH : H.edgeSet.ncard = 0)
    (hG : G.Connected)
    (hV : Fintype.card V = Int.pisanoHoradam 0 b p - 1)
    (hε : ε ∈ ({-1, 0, 1} : Set ℤ))
    (hsize : (G.edgeSet.ncard : ℤ) =
      (k + 1) * (Int.pisanoHoradam 0 b p - 1 : ℤ) + ε) :
    IsFibLegendreCordialGraph (G.corona H) 0 b p :=
  isFibLegendreCordialGraph_corona G H b k ε p 0 hk hpl hW hH hG hV hε (by simpa using hsize)
    (Or.inr rfl)

/-- Non-trivial `m = 28 > 0` witness for `isFibLegendreCordialGraph_corona_mod_eight`: at `b = 1`,
`p = 31` (`0`-Pisano-Legendre prime with `31 ≡ -1 (mod 8)` and `π_31(0, 1) - 1 = 29`), the corona
of `wheelGraph 28` (wheel graph $W_{29}$ of order `29` and size `56 = (0 + 1)(28 + 29) - 1`) with
`pathGraph 29` (order `29`, size `28`) is a `(0, 1)`-FLC graph modulo `31`. -/
theorem isFibLegendreCordialGraph_wheelGraph_corona_pathGraph_thirty_one :
    IsFibLegendreCordialGraph
      ((SimpleGraph.wheelGraph 28).corona (SimpleGraph.pathGraph 29)) 0 1 31 := by
  have hW : Fintype.card (Fin 29) = Int.pisanoHoradam 0 1 31 - 1 := by
    rw [pisanoHoradam_zero_one_thirty_one]; decide
  have hH : (SimpleGraph.pathGraph 29).edgeSet.ncard = 28 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_pathGraph_eq]
  have hV : Fintype.card (Option (Fin 28)) = Int.pisanoHoradam 0 1 31 - 1 := by
    rw [pisanoHoradam_zero_one_thirty_one]; decide
  have hsize : ((SimpleGraph.wheelGraph 28).edgeSet.ncard : ℤ) =
      (0 + 1) * ((28 : ℤ) + (Int.pisanoHoradam 0 1 31 - 1 : ℤ)) + (-1) := by
    rw [ncard_edgeSet_eq_card_edgeFinset, pisanoHoradam_zero_one_thirty_one]; decide
  exact isFibLegendreCordialGraph_corona_mod_eight (SimpleGraph.wheelGraph 28)
    (SimpleGraph.pathGraph 29) 1 0 (-1) 31 28 (by decide)
    isPisanoLegendrePrime_zero_one_thirty_one hW hH (SimpleGraph.connected_wheelGraph 28) hV
    (by simp) hsize (Or.inr (by decide))

end Papers.arxiv_2601_10561
