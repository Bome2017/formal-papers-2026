module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Papers.arxiv_2610_22190.Basic

/-!
# Six-Vertex Matching Index Bound

This module proves the six-vertex case of Theorem `thm:six_eight_vertices` from L. Sunil Chandran
and Rishikesh Gajjala, "Connectivity Bounds for GHZ Graphs" (arXiv:2610.22190v1): every simple
graph on `6` vertices has matching index at most `2`.

## Proof outline

1. Transfer along an equivalence `Fin 6 ≃ V` via `SimpleGraph.Iso.matchingIndex_eq` to reduce to
   `G : SimpleGraph (Fin 6)`.
2. Assuming `3 ≤ G.matchingIndex`, pick a GHZ realization `(c, w)` of `Graph.ofSimpleGraph G`
   with three distinct feasible monochromatic colors `k₁, k₂, k₃`, yielding three pairwise
   edge-disjoint monochromatic perfect matchings represented as fixed-point-free involutions
   `f₁, f₂, f₃ : Fin 6 → Fin 6`.
3. The union of the `k₁`- and `k₂`-matchings forms an alternating `6`-cycle `a-b-c-d-e-f-a`, since
   every alternating cycle in a simple graph has even length at least `4`.
4. The `k₃`-matching uses no cycle edges and therefore must contain an antipodal pair
   `(a, d)`, `(b, e)`, or `(c, f)`, as otherwise it would match the odd-cardinality set `{a, c, e}`
   within itself.
5. Coloring the antipodal pair with `k₃` and the two remaining disjoint pairs of the cycle with
   `k₂` and `k₁` produces a non-monochromatic vertex coloring whose weight factors as the product
   of three nonzero edge weights, contradicting the GHZ property.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u

private theorem ofSimpleGraph_isLink_iff {V : Type u} (G : SimpleGraph V)
    {e : Sym2 V} {x y : V} :
    (Graph.ofSimpleGraph G).IsLink e x y ↔ e = s(x, y) ∧ G.Adj x y := by
  rw [Graph.ofSimpleGraph_isLink]
  exact ⟨fun ⟨h, he⟩ ↦ ⟨h, G.mem_edgeSet.1 (h ▸ he)⟩,
    fun ⟨h, hadj⟩ ↦ ⟨h, h.symm ▸ G.mem_edgeSet.2 hadj⟩⟩

private theorem inducedColoringWeight_pair_ofSimpleGraph {V : Type u} (G : SimpleGraph V)
    [Finite V] (c : Sym2 V → ℕ) (w : Sym2 V → ℂ) {u v : V} (hadj : G.Adj u v) {i : ℕ}
    (hc : c s(u, v) = i) :
    inducedColoringWeight (Graph.ofSimpleGraph G) c w {u, v} i = w s(u, v) :=
  inducedColoringWeight_pair_of_unique (Graph.ofSimpleGraph G) c w hadj.ne
    ((ofSimpleGraph_isLink_iff G).2 ⟨rfl, hadj⟩) hc
    (fun _ hf _ ↦ ((ofSimpleGraph_isLink_iff G).1 hf).1)

private theorem exists_fpf_invol_of_mem_matchingsOfColoring {V : Type u} (G : SimpleGraph V)
    {c : Sym2 V → ℕ} {k : ℕ} {M : Set E(Graph.ofSimpleGraph G)}
    (hM : M ∈ (Graph.ofSimpleGraph G).matchingsOfColoring c (fun _ ↦ k)) :
    ∃ f : V → V, (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
      (∀ x, G.Adj x (f x)) ∧ (∀ x, c s(x, f x) = k) := by
  let H := Graph.ofSimpleGraph G
  have hM' := (H.mem_matchingsOfColoring_iff c (fun _ ↦ k) M).1 hM
  have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
  let e : V → E(H) := fun x ↦ Classical.choose (hM'.2 ⟨x, trivial⟩)
  have heM (x : V) : e x ∈ M := (Classical.choose_spec (hM'.2 ⟨x, trivial⟩)).1
  have heInc (x : V) : H.Inc (e x).1 x := (Classical.choose_spec (hM'.2 ⟨x, trivial⟩)).2.1
  have heCol (x : V) : c (e x).1 = k := (Classical.choose_spec (hM'.2 ⟨x, trivial⟩)).2.2
  let f : V → V := fun x ↦ Classical.choose (heInc x)
  have hlink (x : V) : H.IsLink (e x).1 x (f x) := Classical.choose_spec (heInc x)
  have hpair (x : V) : (e x).1 = s(x, f x) := ((ofSimpleGraph_isLink_iff G).1 (hlink x)).1
  have hadj (x : V) : G.Adj x (f x) := ((ofSimpleGraph_isLink_iff G).1 (hlink x)).2
  refine ⟨f, fun x ↦ ?_, fun x ↦ (hadj x).ne.symm, hadj, fun x ↦ hpair x ▸ heCol x⟩
  have heq : e (f x) = e x := hmatch.eq_of_inc (heM (f x)) (heM x) (hlink (f x)).inc_left
    (hlink x).inc_right
  exact ((hlink x).symm.right_unique (heq ▸ hlink (f x))).symm

private theorem exists_alt_six_cycle {f₁ f₂ : Fin 6 → Fin 6}
    (hf1_inv : ∀ x, f₁ (f₁ x) = x) (hf1_ne : ∀ x, f₁ x ≠ x)
    (hf2_inv : ∀ x, f₂ (f₂ x) = x) (hf2_ne : ∀ x, f₂ x ≠ x)
    (h12 : ∀ x, f₁ x ≠ f₂ x) :
    ∃ a b c d e f : Fin 6,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
       d ≠ e ∧ d ≠ f ∧ e ≠ f) ∧
      (f₁ a = b ∧ f₁ c = d ∧ f₁ e = f) ∧
      (f₂ b = c ∧ f₂ d = e ∧ f₂ f = a) := by
  have hf1_eq {x y : Fin 6} (h : f₁ x = y) : f₁ y = x := h ▸ hf1_inv x
  have hf2_eq {x y : Fin 6} (h : f₂ x = y) : f₂ y = x := h ▸ hf2_inv x
  let a : Fin 6 := 0
  let b : Fin 6 := f₁ a
  let c : Fin 6 := f₂ b
  let d : Fin 6 := f₁ c
  let e : Fin 6 := f₂ d
  let f : Fin 6 := f₁ e
  have hab : a ≠ b := (hf1_ne a).symm
  have hbc : b ≠ c := (hf2_ne b).symm
  have hac : a ≠ c := fun h ↦ h12 a (by rw [show f₁ a = b from rfl, h, hf2_eq rfl])
  have hcd : c ≠ d := (hf1_ne c).symm
  have hbd : b ≠ d := fun h ↦
    hac (by rw [show a = f₁ b from (hf1_inv a).symm, h, show f₁ d = c from hf1_inv c])
  have had : a ≠ d := fun h ↦ hbc (by rw [show b = f₁ a from rfl, h, hf1_eq rfl])
  have hde : d ≠ e := (hf2_ne d).symm
  have hce : c ≠ e := fun h ↦ hbd (by rw [show b = f₂ c from (hf2_eq rfl).symm, h, hf2_eq rfl])
  have hbe : b ≠ e := fun h ↦ hcd (by rw [show c = f₂ b from rfl, h, hf2_eq rfl])
  have hae : a ≠ e := by
    intro hae
    let S : Finset (Fin 6) := {a, b, c, d}
    have hScard : S.card = 4 := by
      simp [S, hab, hac, had, hbc, hbd, hcd]
    have hnot_univ : S ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; simp [hScard] at this
    obtain ⟨u, hu⟩ : ∃ u : Fin 6, u ∉ S := by
      by_contra hall; push Not at hall
      exact hnot_univ (Finset.eq_univ_iff_forall.2 hall)
    have hS_f1 : ∀ x ∈ S, f₁ x ∈ S := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hf1_eq rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (hf1_eq rfl)))
    have hS_f2 : ∀ x ∈ S, f₂ x ∈ S := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (by rw [hae]; exact hf2_eq rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (hf2_eq rfl))
      · exact Or.inl hae.symm
    have huf1 : f₁ u ∉ S := fun h ↦ hu (hf1_inv u ▸ hS_f1 _ h)
    have huf2 : f₂ u ∉ S := fun h ↦ hu (hf2_inv u ▸ hS_f2 _ h)
    let T : Finset (Fin 6) := insert (f₂ u) (insert (f₁ u) (insert u S))
    have hTcard : T.card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem hu, hScard]
      · simp [hf1_ne u, huf1]
      · simp [(h12 u).symm, hf2_ne u, huf2]
    have hle : T.card ≤ 6 := by simpa using Finset.card_le_univ T
    omega
  have hef : e ≠ f := (hf1_ne e).symm
  have hdf : d ≠ f := fun h ↦ hce (by rw [show c = f₁ d from (hf1_eq rfl).symm, h, hf1_eq rfl])
  have hcf : c ≠ f := fun h ↦ hde (by rw [show d = f₁ c from rfl, h, hf1_eq rfl])
  have hbf : b ≠ f := fun h ↦ hae (by rw [show a = f₁ b from (hf1_eq rfl).symm, h, hf1_eq rfl])
  have haf : a ≠ f := fun h ↦ hbe (by rw [show b = f₁ a from rfl, h, hf1_eq rfl])
  have hU : ({a, b, c, d, e, f} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
  have hf2f : f₂ f = a := by
    have hmem : f₂ f ∈ ({a, b, c, d, e, f} : Finset (Fin 6)) := hU ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact h
    · exact absurd (by rw [← hf2_eq h] : c = f) hcf
    · exact absurd (by rw [show b = f₂ c from (hf2_eq rfl).symm, ← h, hf2_inv] : b = f) hbf
    · exact absurd (by rw [← hf2_eq h] : e = f) hef
    · exact absurd (by rw [show d = f₂ e from (hf2_eq rfl).symm, ← h, hf2_inv] : d = f) hdf
    · exact absurd h (hf2_ne f)
  exact ⟨a, b, c, d, e, f,
    ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, hf2f⟩⟩

private theorem exists_antipodal_of_six_cycle {f₁ f₂ f₃ : Fin 6 → Fin 6}
    (hf2_inv : ∀ x, f₂ (f₂ x) = x)
    (hf3_inv : ∀ x, f₃ (f₃ x) = x) (hf3_ne : ∀ x, f₃ x ≠ x)
    (h13 : ∀ x, f₁ x ≠ f₃ x) (h23 : ∀ x, f₂ x ≠ f₃ x)
    {a b c d e f : Fin 6}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f)
    (hf1 : f₁ a = b ∧ f₁ c = d ∧ f₁ e = f)
    (hf2 : f₂ b = c ∧ f₂ d = e ∧ f₂ f = a) :
    f₃ a = d ∨ f₃ b = e ∨ f₃ c = f := by
  rcases hdist with ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩
  have hU : ({a, b, c, d, e, f} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
  have hmem (x : Fin 6) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
    have hx : x ∈ ({a, b, c, d, e, f} : Finset (Fin 6)) := hU ▸ Finset.mem_univ _
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hf2a : f₂ a = f := hf2.2.2 ▸ hf2_inv f
  have hf2c : f₂ c = b := hf2.1 ▸ hf2_inv b
  have hf2e : f₂ e = d := hf2.2.1 ▸ hf2_inv d
  by_contra hno
  push Not at hno
  rcases hno with ⟨had3, hbe3, hcf3⟩
  have heb3 : f₃ e ≠ b := fun h ↦ hbe3 (h ▸ hf3_inv e)
  have ha3 : f₃ a = c ∨ f₃ a = e := by
    rcases hmem (f₃ a) with h | h | h | h | h | h
    · exact absurd h (hf3_ne a)
    · exact absurd (hf1.1.trans h.symm) (h13 a)
    · exact Or.inl h
    · exact absurd h had3
    · exact Or.inr h
    · exact absurd (hf2a.trans h.symm) (h23 a)
  have hc3 : f₃ c = a ∨ f₃ c = e := by
    rcases hmem (f₃ c) with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd (hf2c.trans h.symm) (h23 c)
    · exact absurd h (hf3_ne c)
    · exact absurd (hf1.2.1.trans h.symm) (h13 c)
    · exact Or.inr h
    · exact absurd h hcf3
  have he3 : f₃ e = a ∨ f₃ e = c := by
    rcases hmem (f₃ e) with h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd h heb3
    · exact Or.inr h
    · exact absurd (hf2e.trans h.symm) (h23 e)
    · exact absurd h (hf3_ne e)
    · exact absurd (hf1.2.2.trans h.symm) (h13 e)
  rcases ha3 with h | h
  · rcases he3 with h' | h'
    · exact hce (by rw [← h, ← h', hf3_inv])
    · exact hae (by rw [← hf3_inv a, h, ← h', hf3_inv])
  · rcases hc3 with h' | h'
    · exact hce.symm (by rw [← h, ← h', hf3_inv])
    · exact hac (by rw [← hf3_inv a, h, ← h', hf3_inv])

private theorem false_of_three_colored_pairs (G : SimpleGraph (Fin 6))
    {c : Sym2 (Fin 6) → ℕ} {w : Sym2 (Fin 6) → ℂ}
    (hghz : (Graph.ofSimpleGraph G).IsGhzGraph c w)
    {k₁ k₂ k₃ : ℕ} (hk12 : k₁ ≠ k₂) (hk13 : k₁ ≠ k₃) (hk23 : k₂ ≠ k₃)
    {u₁ v₁ u₂ v₂ u₃ v₃ : Fin 6}
    (hdist : u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ v₃ ∧
      v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ v₁ ≠ u₃ ∧ v₁ ≠ v₃ ∧
      u₂ ≠ v₂ ∧ u₂ ≠ u₃ ∧ u₂ ≠ v₃ ∧
      v₂ ≠ u₃ ∧ v₂ ≠ v₃ ∧ u₃ ≠ v₃)
    (hadj₁ : G.Adj u₁ v₁) (hc₁ : c s(u₁, v₁) = k₃)
    (hadj₂ : G.Adj u₂ v₂) (hc₂ : c s(u₂, v₂) = k₂)
    (hadj₃ : G.Adj u₃ v₃) (hc₃ : c s(u₃, v₃) = k₁) : False := by
  classical
  rcases hdist with ⟨hu1v1, hu1u2, hu1v2, hu1u3, hu1v3, hv1u2, hv1v2, hv1u3, hv1v3,
    hu2v2, hu2u3, hu2v3, hv2u3, hv2v3, hu3v3⟩
  let H := Graph.ofSimpleGraph G
  let S₁ : Set (Fin 6) := {u₁, v₁}
  let S₂ : Set (Fin 6) := {u₂, v₂}
  let vc : V(H) → ℕ := fun v ↦ if v.1 ∈ S₁ then k₃ else if v.1 ∈ S₂ then k₂ else k₁
  have hU : ({u₁, v₁, u₂, v₂, u₃, v₃} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hu1v1, hu1u2, hu1v2, hu1u3, hu1v3, hv1u2, hv1v2, hv1u3, hv1v3,
      hu2v2, hu2u3, hu2v3, hv2u3, hv2v3, hu3v3]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all
  have hrem : V(H) \ (S₁ ∪ S₂) = {u₃, v₃} := by
    ext x
    simp only [H, Graph.vertexSet_ofSimpleGraph, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_union, S₁, S₂, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hx : x ∈ ({u₁, v₁, u₂, v₂, u₃, v₃} : Finset (Fin 6)) := hU ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · rcases h with rfl | rfl <;> simp_all [Ne.symm]
  have hnon : ¬ Graph.IsMonochromaticColoring vc := fun hm ↦ by
    have heq := (Graph.isMonochromaticColoring_def vc).1 hm ⟨u₁, trivial⟩ ⟨u₂, trivial⟩
    have hu1 : u₁ ∈ S₁ := Or.inl rfl
    have hu2_1 : u₂ ∉ S₁ := fun h ↦ by rcases h with h | h <;> simp_all [Ne.symm]
    have hu2_2 : u₂ ∈ S₂ := Or.inl rfl
    simp only [vc, hu1, ↓reduceIte, hu2_1, hu2_2] at heq
    exact hk23 heq.symm
  have hzero : H.coloringWeight c w vc = 0 := hghz.nonmonochromatic_weight_eq_zero hnon
  have hfac := coloringWeight_eq_mul_of_ite_three H c w (S₁ := S₁) (S₂ := S₂)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hdisj hk23.symm hk13.symm hk12.symm
  rw [hrem, inducedColoringWeight_pair_ofSimpleGraph G c w hadj₁ hc₁,
    inducedColoringWeight_pair_ofSimpleGraph G c w hadj₂ hc₂,
    inducedColoringWeight_pair_ofSimpleGraph G c w hadj₃ hc₃] at hfac
  have hw1 : w s(u₁, v₁) ≠ 0 :=
    hghz.weight_ne_zero (((ofSimpleGraph_isLink_iff G).2 ⟨rfl, hadj₁⟩).edge_mem)
  have hw2 : w s(u₂, v₂) ≠ 0 :=
    hghz.weight_ne_zero (((ofSimpleGraph_isLink_iff G).2 ⟨rfl, hadj₂⟩).edge_mem)
  have hw3 : w s(u₃, v₃) ≠ 0 :=
    hghz.weight_ne_zero (((ofSimpleGraph_isLink_iff G).2 ⟨rfl, hadj₃⟩).edge_mem)
  exact mul_ne_zero (mul_ne_zero hw1 hw2) hw3 (hfac.symm.trans hzero)

private theorem matchingIndex_le_two_fin_six (G : SimpleGraph (Fin 6)) :
    G.matchingIndex ≤ 2 := by
  by_contra hgt
  let H := Graph.ofSimpleGraph G
  have hdim_gt : 2 < H.matchingIndex := by
    dsimp only [H]; rw [SimpleGraph.matchingIndex_def] at hgt; omega
  obtain ⟨c, w, hghz, hdim⟩ := H.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  have hncard : 2 < (H.feasibleMonochromaticColorings c).ncard := by
    rw [← Graph.ghzDimension_def, hdim]; exact hdim_gt
  obtain ⟨vc₁, vc₂, vc₃, hm1, hm2, hm3, h12, h13, h23⟩ :=
    (Set.two_lt_ncard_iff (H.finite_feasibleMonochromaticColorings c)).1 hncard
  obtain ⟨⟨M₁, hM1⟩, hmono1⟩ := (H.mem_feasibleMonochromaticColorings_iff c vc₁).1 hm1
  obtain ⟨⟨M₂, hM2⟩, hmono2⟩ := (H.mem_feasibleMonochromaticColorings_iff c vc₂).1 hm2
  obtain ⟨⟨M₃, hM3⟩, hmono3⟩ := (H.mem_feasibleMonochromaticColorings_iff c vc₃).1 hm3
  obtain ⟨k₁, rfl⟩ := (Graph.isMonochromaticColoring_iff_exists_const vc₁).1 hmono1
  obtain ⟨k₂, rfl⟩ := (Graph.isMonochromaticColoring_iff_exists_const vc₂).1 hmono2
  obtain ⟨k₃, rfl⟩ := (Graph.isMonochromaticColoring_iff_exists_const vc₃).1 hmono3
  have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (h ▸ rfl)
  have hk13 : k₁ ≠ k₃ := fun h ↦ h13 (h ▸ rfl)
  have hk23 : k₂ ≠ k₃ := fun h ↦ h23 (h ▸ rfl)
  obtain ⟨f₁, hf1_inv, hf1_ne, hf1_adj, hf1_col⟩ :=
    exists_fpf_invol_of_mem_matchingsOfColoring G hM1
  obtain ⟨f₂, hf2_inv, hf2_ne, hf2_adj, hf2_col⟩ :=
    exists_fpf_invol_of_mem_matchingsOfColoring G hM2
  obtain ⟨f₃, hf3_inv, hf3_ne, hf3_adj, hf3_col⟩ :=
    exists_fpf_invol_of_mem_matchingsOfColoring G hM3
  have hdisj12 (x : Fin 6) : f₁ x ≠ f₂ x := fun h ↦
    hk12 ((hf1_col x).symm.trans (h ▸ hf2_col x))
  have hdisj13 (x : Fin 6) : f₁ x ≠ f₃ x := fun h ↦
    hk13 ((hf1_col x).symm.trans (h ▸ hf3_col x))
  have hdisj23 (x : Fin 6) : f₂ x ≠ f₃ x := fun h ↦
    hk23 ((hf2_col x).symm.trans (h ▸ hf3_col x))
  obtain ⟨a, b, c', d, e, f, hdist, hf1, hf2⟩ :=
    exists_alt_six_cycle hf1_inv hf1_ne hf2_inv hf2_ne hdisj12
  rcases hdist with ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩
  have hantip := exists_antipodal_of_six_cycle hf2_inv hf3_inv hf3_ne hdisj13 hdisj23
    ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ hf1 hf2
  rcases hantip with had3 | hbe3 | hcf3
  · exact false_of_three_colored_pairs G hghz hk12 hk13 hk23
      ⟨had, hab, hac, hae, haf, hbd.symm, hcd.symm, hde, hdf,
        hbc, hbe, hbf, hce, hcf, hef⟩
      (had3 ▸ hf3_adj a) (had3 ▸ hf3_col a)
      (hf2.1 ▸ hf2_adj b) (hf2.1 ▸ hf2_col b)
      (hf1.2.2 ▸ hf1_adj e) (hf1.2.2 ▸ hf1_col e)
  · exact false_of_three_colored_pairs G hghz hk12 hk13 hk23
      ⟨hbe, hbf, hab.symm, hbc, hbd, hef, hae.symm, hce.symm, hde.symm,
        haf.symm, hcf.symm, hdf.symm, hac, had, hcd⟩
      (hbe3 ▸ hf3_adj b) (hbe3 ▸ hf3_col b)
      (hf2.2.2 ▸ hf2_adj f) (hf2.2.2 ▸ hf2_col f)
      (hf1.2.1 ▸ hf1_adj c') (hf1.2.1 ▸ hf1_col c')
  · exact false_of_three_colored_pairs G hghz hk12 hk13 hk23
      ⟨hcf, hcd, hce, hac.symm, hbc.symm, hdf.symm, hef.symm, haf.symm, hbf.symm,
        hde, had.symm, hbd.symm, hae.symm, hbe.symm, hab⟩
      (hcf3 ▸ hf3_adj c') (hcf3 ▸ hf3_col c')
      (hf2.2.1 ▸ hf2_adj d) (hf2.2.1 ▸ hf2_col d)
      (hf1.1 ▸ hf1_adj a) (hf1.1 ▸ hf1_col a)

/-- Every simple graph on `6` vertices has matching index at most `2`. -/
theorem matchingIndex_le_two_of_card_eq_six {V : Type u} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = 6) : G.matchingIndex ≤ 2 := by
  let e : Fin 6 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let G' : SimpleGraph (Fin 6) :=
    { Adj := fun x y ↦ G.Adj (e x) (e y)
      symm := ⟨fun _ _ h ↦ G.symm.symm _ _ h⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩ }
  let φ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  rw [← φ.matchingIndex_eq]
  exact matchingIndex_le_two_fin_six G'

/-- Every finite simple graph with `Nat.card V = 6` has matching index at most `2`. -/
theorem matchingIndex_le_two_of_natCard_eq_six {V : Type u} (G : SimpleGraph V) [Finite V]
    (hcard : Nat.card V = 6) : G.matchingIndex ≤ 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  exact matchingIndex_le_two_of_card_eq_six G (by rwa [← Nat.card_eq_fintype_card])

end Papers.arxiv_2610_22190
