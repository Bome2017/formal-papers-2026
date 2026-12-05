module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.SmallGraphs
public import Papers.arxiv_2604_06818.CycleFive
public import PaperLib.Combinatorics.SimpleGraph.BranchGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-Graph Exact Bounds and Rooted-Product Domination Lemmas

Per-branch lower bounds, explicit branch-wise dominating functions, rooted-product branch-override
gluing lemmas, and exact strong Roman and Roman $k$-domination numbers for `C_5` and `{P_4}`,
`{P_5}`, and `{P_4, P_5}` branch graphs.

## Main declarations

- **Rooted-product neighborhoods and gluing**: `neighborFinset_rootedProduct_ne_root`,
  `isStrongRomanDomFunc_of_le_rootedProduct_override`,
  `isStrongRomanDomFunc_rootedProduct_override`, `isStrongRomanDomFunc_rootedProduct_of_fibers`,
  `isRomanDomFunc_of_le_rootedProduct_override`, `isRomanDomFunc_rootedProduct_override`,
  `isRomanDomFunc_rootedProduct_of_fibers`.
- **Per-branch lower bounds and explicit upper assignments**:
  `sum_fiber_ge_of_isRomanDomFunc_pathGraph_four`,
  `sum_fiber_ge_of_isStrongRomanDomFunc_pathGraph_five`, `p4BranchFun`, `p5EvenBranchFun`,
  `p5EightBranchFun`, `p45EightBranchFun`.
- **Exact branch-graph evaluations**: `strongRomanDominationNumber_cycleGraph_five_eq_bound`,
  `strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six`,
  `strongRomanDominationNumber_eight_eq_of_isP5BranchGraph`,
  `strongRomanDominationNumber_eq_of_isP5BranchGraph`,
  `romanDominationNumber_eq_of_isP4BranchGraph`,
  `strongRomanDominationNumber_eq_of_isP4BranchGraph_even`,
  `strongRomanDominationNumber_eq_of_isP4BranchGraph_odd`,
  `strongRomanDominationNumber_eq_of_isP4BranchGraph`,
  `strongRomanDominationNumber_eight_eq_of_isP45BranchGraph`.

## Source correspondence

Anchored to `manuscript.tex`:
- `\label{3.6}`(1)–(5) (lines 449–488): exact strong Roman $k$-domination numbers on `C_5` and
  `{P_5}`, `{P_4}`, and `{P_4, P_5}` branch graphs.
- `\label{3.9}` `←` (lines 763–771): exact Roman $k$-domination number on `{P_4}`-branch graphs.
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Rooted-Product Neighborhoods and Branch-Override Gluing -/

section RootedProductDomination

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)]

/-- Every neighbor of a non-root vertex `⟨i, x⟩` (`x ≠ r i`) in `rootedProduct H K r` lies in
fiber `i` and corresponds to a neighbor of `x` in `K i`. -/
theorem neighborFinset_rootedProduct_ne_root (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) [DecidableRel (rootedProduct H K r).Adj] [∀ i, DecidableRel (K i).Adj]
    {i : I} {x : V i} (hx : x ≠ r i) :
    (rootedProduct H K r).neighborFinset ⟨i, x⟩ =
      ((K i).neighborFinset x).map ⟨fun y ↦ ⟨i, y⟩, fun _ _ h ↦ by simpa using h⟩ := by
  classical
  ext ⟨j, y⟩; simp only [mem_neighborFinset, Finset.mem_map]
  by_cases hij : i = j
  · subst hij; rw [rootedProduct_adj_mk_same]
    refine ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨y', hy', heq⟩ ↦ ?_⟩
    change (⟨i, y'⟩ : (j : I) × V j) = ⟨i, y⟩ at heq
    obtain rfl : y' = y := by simpa using heq
    exact hy'
  · rw [rootedProduct_adj_of_fst_ne H K r (by simp [hij])]
    exact ⟨fun ⟨_, hxr, _⟩ ↦ absurd hxr hx, fun ⟨_, _, heq⟩ ↦ absurd (congrArg Sigma.fst heq) hij⟩

private theorem sum_fiber_neighborFinset_le {H : SimpleGraph I} {K : ∀ i, SimpleGraph (V i)}
    {r : ∀ i, V i} {G : SimpleGraph ((i : I) × V i)} (hsub : rootedProduct H K r ≤ G)
    [DecidableRel G.Adj] [∀ i, DecidableRel (K i).Adj] (i : I) (x : V i)
    (w : (j : I) × V j → ℕ) :
    ∑ y ∈ (K i).neighborFinset x, w ⟨i, y⟩ ≤ ∑ z ∈ G.neighborFinset ⟨i, x⟩, w z := by
  let emb : V i ↪ (j : I) × V j := ⟨fun y ↦ ⟨i, y⟩, fun _ _ h ↦ by simpa using h⟩
  refine (Finset.sum_map _ emb w).symm.trans_le (Finset.sum_le_sum_of_subset fun z hz ↦ ?_)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  exact (mem_neighborFinset _ _ _).mpr <|
    hsub (rootedProduct_adj_mk_same.mpr ((mem_neighborFinset _ _ _).mp hy))

/-- Gluing a `k`-SRDF on a supergraph `G` of `rootedProduct H K r` from branch-wise `k`-SRDFs off
`S` and finite strong-neighbor covers on `S`. -/
theorem isStrongRomanDomFunc_of_le_rootedProduct_override {H : SimpleGraph I}
    {K : ∀ i, SimpleGraph (V i)} {r : ∀ i, V i} {G : SimpleGraph ((i : I) × V i)}
    (hsub : rootedProduct H K r ≤ G) (S : Finset I) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hrest : ∀ i, i ∉ S → (K i).IsStrongRomanDomFunc k (fun x ↦ f ⟨i, x⟩))
    (hS_le : ∀ i ∈ S, ∀ x : V i, f ⟨i, x⟩ ≤ k)
    (hS_dom : ∀ i ∈ S, ∀ x : V i, 2 * f ⟨i, x⟩ < k → ∃ T : Finset ((j : I) × V j),
      (∀ w ∈ T, G.Adj ⟨i, x⟩ w ∧ k < 2 * f w) ∧ k ≤ f ⟨i, x⟩ + ∑ w ∈ T, f w) :
    G.IsStrongRomanDomFunc k f := by
  classical
  rw [isStrongRomanDomFunc_iff]
  refine ⟨fun ⟨i, x⟩ ↦ if hi : i ∈ S then hS_le i hi x else (hrest i hi).le x,
    fun ⟨i, x⟩ hlt ↦ ?_⟩
  by_cases hi : i ∈ S
  · obtain ⟨T, hTadj, hTsum⟩ := hS_dom i hi x hlt
    exact hTsum.trans (Nat.add_le_add_left ((Finset.sum_le_sum_of_subset fun w hw ↦ by
      rw [Finset.mem_filter, mem_neighborFinset]; exact hTadj w hw).trans_eq
      (Finset.sum_filter _ _)) _)
  · exact ((isStrongRomanDomFunc_iff.mp (hrest i hi)).2 x hlt).trans (Nat.add_le_add_left
      (sum_fiber_neighborFinset_le hsub i x (fun z ↦ if k < 2 * f z then f z else 0)) _)

/-- Branch-override gluing for `IsStrongRomanDomFunc` on `rootedProduct H K r`. -/
theorem isStrongRomanDomFunc_rootedProduct_override (H : SimpleGraph I)
    (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (S : Finset I) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hrest : ∀ i, i ∉ S → (K i).IsStrongRomanDomFunc k (fun x ↦ f ⟨i, x⟩))
    (hS_le : ∀ i ∈ S, ∀ x : V i, f ⟨i, x⟩ ≤ k)
    (hS_dom : ∀ i ∈ S, ∀ x : V i, 2 * f ⟨i, x⟩ < k → ∃ T : Finset ((j : I) × V j),
      (∀ w ∈ T, (rootedProduct H K r).Adj ⟨i, x⟩ w ∧ k < 2 * f w) ∧
        k ≤ f ⟨i, x⟩ + ∑ w ∈ T, f w) :
    (rootedProduct H K r).IsStrongRomanDomFunc k f :=
  isStrongRomanDomFunc_of_le_rootedProduct_override le_rfl S hrest hS_le hS_dom

/-- Any assignment restricting to a `k`-SRDF on each branch `K i` is a `k`-SRDF on
`rootedProduct H K r`. -/
theorem isStrongRomanDomFunc_rootedProduct_of_fibers (H : SimpleGraph I)
    (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hf : ∀ i : I, (K i).IsStrongRomanDomFunc k (fun x ↦ f ⟨i, x⟩)) :
    (rootedProduct H K r).IsStrongRomanDomFunc k f :=
  isStrongRomanDomFunc_rootedProduct_override H K r ∅ (fun i _ ↦ hf i) (by simp) (by simp)

/-- Gluing a `k`-RDF on a supergraph `G` of `rootedProduct H K r` from branch-wise `k`-RDFs off
`S` and finite neighbor covers on `S`. -/
theorem isRomanDomFunc_of_le_rootedProduct_override {H : SimpleGraph I}
    {K : ∀ i, SimpleGraph (V i)} {r : ∀ i, V i} {G : SimpleGraph ((i : I) × V i)}
    (hsub : rootedProduct H K r ≤ G) (S : Finset I) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hrest : ∀ i, i ∉ S → (K i).IsRomanDomFunc k (fun x ↦ f ⟨i, x⟩))
    (hS_le : ∀ i ∈ S, ∀ x : V i, f ⟨i, x⟩ ≤ k)
    (hS_dom : ∀ i ∈ S, ∀ x : V i, 2 * f ⟨i, x⟩ < k →
      ∃ T : Finset ((j : I) × V j), (∀ w ∈ T, G.Adj ⟨i, x⟩ w) ∧ k ≤ f ⟨i, x⟩ + ∑ w ∈ T, f w) :
    G.IsRomanDomFunc k f := by
  classical
  rw [isRomanDomFunc_iff]
  refine ⟨fun ⟨i, x⟩ ↦ if hi : i ∈ S then hS_le i hi x else (hrest i hi).le x,
    fun ⟨i, x⟩ hlt ↦ ?_⟩
  by_cases hi : i ∈ S
  · obtain ⟨T, hTadj, hTsum⟩ := hS_dom i hi x hlt
    exact hTsum.trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun w hw ↦
      (mem_neighborFinset _ _ _).mpr (hTadj w hw)) _)
  · exact ((isRomanDomFunc_iff.mp (hrest i hi)).2 x hlt).trans
      (Nat.add_le_add_left (sum_fiber_neighborFinset_le hsub i x f) _)

/-- Branch-override gluing for `IsRomanDomFunc` on `rootedProduct H K r`. -/
theorem isRomanDomFunc_rootedProduct_override (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) (S : Finset I) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hrest : ∀ i, i ∉ S → (K i).IsRomanDomFunc k (fun x ↦ f ⟨i, x⟩))
    (hS_le : ∀ i ∈ S, ∀ x : V i, f ⟨i, x⟩ ≤ k)
    (hS_dom : ∀ i ∈ S, ∀ x : V i, 2 * f ⟨i, x⟩ < k → ∃ T : Finset ((j : I) × V j),
      (∀ w ∈ T, (rootedProduct H K r).Adj ⟨i, x⟩ w) ∧ k ≤ f ⟨i, x⟩ + ∑ w ∈ T, f w) :
    (rootedProduct H K r).IsRomanDomFunc k f :=
  isRomanDomFunc_of_le_rootedProduct_override le_rfl S hrest hS_le hS_dom

/-- Any assignment restricting to a `k`-RDF on each branch `K i` is a `k`-RDF on
`rootedProduct H K r`. -/
theorem isRomanDomFunc_rootedProduct_of_fibers (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) {k : ℕ} {f : (i : I) × V i → ℕ}
    (hf : ∀ i : I, (K i).IsRomanDomFunc k (fun x ↦ f ⟨i, x⟩)) :
    (rootedProduct H K r).IsRomanDomFunc k f :=
  isRomanDomFunc_rootedProduct_override H K r ∅ (fun i _ ↦ hf i) (by simp) (by simp)

end RootedProductDomination

/-! ### 2. Per-Branch Lower Bounds on Rooted Products -/

section BranchLowerBounds

private theorem p5_side_tri {m a b c : ℕ} (hm : 1 ≤ m) (ha : a = 0 ∨ m ≤ a) (hb : b = 0 ∨ m ≤ b)
    (hda : a < m → 2 * m ≤ a + (if 2 * m < 2 * b then b else 0))
    (hdb : b < m → 2 * m ≤ b + ((if 2 * m < 2 * a then a else 0) +
      (if 2 * m < 2 * c then c else 0))) :
    2 * m ≤ a + b ∨ (m ≤ a ∧ 2 * m ≤ c) ∨ (m + 1 ≤ a ∧ m + 1 ≤ c) := by
  rcases ha with rfl | ham
  · have := hda hm; split_ifs at this <;> omega
  · rcases hb with rfl | hbm
    · have := hdb hm
      by_cases hca : 2 * m < 2 * a <;> by_cases hcc : 2 * m < 2 * c <;>
        simp only [hca, hcc, ↓reduceIte, add_zero, zero_add] at this <;>
        first | exact Or.inl (by omega) | exact Or.inr (Or.inl ⟨ham, by omega⟩) |
          exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl (by omega)

section FiberLower

variable {I : Type*} [Fintype I]

section GeneralFibers

variable {V : I → Type*} [∀ j, Fintype (V j)]

private theorem sum_rp_eq (H : SimpleGraph I) (K : ∀ j, SimpleGraph (V j)) (r : ∀ j, V j)
    [DecidableRel (rootedProduct H K r).Adj] {n : ℕ} {i : I} (e : pathGraph n ≃g K i)
    (u : Fin n) (hne : e u ≠ r i) {s : Finset (Fin n)}
    (hs : ∀ x : Fin n, x ∈ s ↔ (pathGraph n).Adj u x) (φ : (j : I) × V j → ℕ) :
    ∑ w ∈ (rootedProduct H K r).neighborFinset ⟨i, e u⟩, φ w = ∑ x ∈ s, φ ⟨i, e x⟩ := by
  classical
  have hK : (K i).neighborFinset (e u) = s.map e.toEquiv.toEmbedding := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun h ↦ ⟨x, (hs x).mpr (e.map_adj_iff.mp h), rfl⟩,
      fun ⟨x', hx', hxx'⟩ ↦ e.injective hxx' ▸ e.map_adj_iff.mpr ((hs x').mp hx')⟩
  rw [neighborFinset_rootedProduct_ne_root H K r hne, hK, Finset.sum_map, Finset.sum_map]; rfl

/-- Per-branch lower bound on a `P_4` fiber (rooted at center `1`) for any `k`-RDF on
`rootedProduct H K r`: the fiber sum is at least `(3 * k + 1) / 2`. -/
theorem sum_fiber_ge_of_isRomanDomFunc_pathGraph_four {H : SimpleGraph I}
    {K : ∀ j, SimpleGraph (V j)} {r : ∀ j, V j} {k : ℕ} {f : (j : I) × V j → ℕ}
    (hf : (rootedProduct H K r).IsRomanDomFunc k f) (i : I) (e : pathGraph 4 ≃g K i)
    (he : e 1 = r i) : (3 * k + 1) / 2 ≤ ∑ x : V i, f ⟨i, x⟩ := by
  classical
  rw [isRomanDomFunc_iff] at hf
  let g : Fin 4 → ℕ := fun x ↦ f ⟨i, e x⟩
  rw [← Fintype.sum_equiv e.toEquiv g (fun x ↦ f ⟨i, x⟩) (fun _ ↦ rfl), Fin.sum_univ_four]
  have hd0 : 2 * g 0 < k → k ≤ g 0 + g 1 := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 0 (he ▸ e.injective.ne (by decide)) (s := {1})
      (fun x ↦ by fin_cases x <;> decide)] using hf.2 ⟨i, e 0⟩ hlt
  have hd2 : 2 * g 2 < k → k ≤ g 2 + (g 1 + g 3) := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 2 (he ▸ e.injective.ne (by decide)) (s := {1, 3})
      (fun x ↦ by fin_cases x <;> decide), Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
      using hf.2 ⟨i, e 2⟩ hlt
  have hd3 : 2 * g 3 < k → k ≤ g 3 + g 2 := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 3 (he ▸ e.injective.ne (by decide)) (s := {2})
      (fun x ↦ by fin_cases x <;> decide)] using hf.2 ⟨i, e 3⟩ hlt
  by_cases h0 : 2 * g 0 < k <;> by_cases h2 : 2 * g 2 < k <;> by_cases h3 : 2 * g 3 < k <;>
    (try have := hd0 h0) <;> (try have := hd2 h2) <;> (try have := hd3 h3) <;> omega

/-- Per-branch lower bound on a `P_5` fiber (rooted at center `2`) for any normalized `k`-SRDF
(`k ∈ {2, 4, 6, 8}`) on `rootedProduct H K r`. -/
theorem sum_fiber_ge_of_isStrongRomanDomFunc_pathGraph_five {H : SimpleGraph I}
    {K : ∀ j, SimpleGraph (V j)} {r : ∀ j, V j} {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)
    {f : (j : I) × V j → ℕ} (hf : (rootedProduct H K r).IsStrongRomanDomFunc k f) (i : I)
    (hnorm : ∀ x : V i, f ⟨i, x⟩ = 0 ∨ k ≤ 2 * f ⟨i, x⟩) (e : pathGraph 5 ≃g K i)
    (he : e 2 = r i) : (if k = 8 then 15 else 2 * k) ≤ ∑ x : V i, f ⟨i, x⟩ := by
  classical
  obtain ⟨m, rfl, hm1, hm4⟩ : ∃ m : ℕ, k = 2 * m ∧ 1 ≤ m ∧ m ≤ 4 :=
    ⟨k / 2, by omega, by omega, by omega⟩
  have htarget : (if 2 * m = 8 then 15 else 2 * (2 * m)) = if m = 4 then 15 else 4 * m := by
    split_ifs <;> omega
  let g : Fin 5 → ℕ := fun x ↦ f ⟨i, e x⟩
  rw [htarget, ← Fintype.sum_equiv e.toEquiv g (fun x ↦ f ⟨i, x⟩) (fun _ ↦ rfl),
    Fin.sum_univ_five]
  rw [isStrongRomanDomFunc_iff] at hf
  have hg : ∀ x : Fin 5, g x = 0 ∨ m ≤ g x :=
    fun x ↦ (hnorm (e x)).imp_right fun h2 ↦ by dsimp only [g]; omega
  have hd0 : g 0 < m → 2 * m ≤ g 0 + (if 2 * m < 2 * g 1 then g 1 else 0) := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 0 (he ▸ e.injective.ne (by decide)) (s := {1})
      (fun x ↦ by fin_cases x <;> decide)] using hf.2 ⟨i, e 0⟩ (by dsimp only [g] at hlt; omega)
  have hd1 : g 1 < m → 2 * m ≤ g 1 + ((if 2 * m < 2 * g 0 then g 0 else 0) +
      (if 2 * m < 2 * g 2 then g 2 else 0)) := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 1 (he ▸ e.injective.ne (by decide)) (s := {0, 2})
      (fun x ↦ by fin_cases x <;> decide), Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)]
      using hf.2 ⟨i, e 1⟩ (by dsimp only [g] at hlt; omega)
  have hd4 : g 4 < m → 2 * m ≤ g 4 + (if 2 * m < 2 * g 3 then g 3 else 0) := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 4 (he ▸ e.injective.ne (by decide)) (s := {3})
      (fun x ↦ by fin_cases x <;> decide)] using hf.2 ⟨i, e 4⟩ (by dsimp only [g] at hlt; omega)
  have hd3 : g 3 < m → 2 * m ≤ g 3 + ((if 2 * m < 2 * g 4 then g 4 else 0) +
      (if 2 * m < 2 * g 2 then g 2 else 0)) := fun hlt ↦ by
    simpa [g, sum_rp_eq H K r e 3 (he ▸ e.injective.ne (by decide)) (s := {4, 2})
      (fun x ↦ by fin_cases x <;> decide), Finset.sum_pair (by decide : (4 : Fin 5) ≠ 2)]
      using hf.2 ⟨i, e 3⟩ (by dsimp only [g] at hlt; omega)
  rcases p5_side_tri hm1 (hg 0) (hg 1) hd0 hd1 with hL1 | ⟨hL2a, hL2b⟩ | ⟨hL3a, hL3b⟩ <;>
    rcases p5_side_tri hm1 (hg 4) (hg 3) hd4 hd3 with hR1 | ⟨hR2a, hR2b⟩ | ⟨hR3a, hR3b⟩ <;>
    (split_ifs <;> omega)

end GeneralFibers

/-- Per-branch lower bound on any `P_4` branch (`idx i = false`) of a `{P_4, P_5}`-product for
any `k`-RDF. -/
theorem sum_p45_false_fiber_ge_of_isRomanDomFunc {H : SimpleGraph I} {idx : I → Bool} {k : ℕ}
    {f : (j : I) × p45Type (idx j) → ℕ} (hf : (rootedProduct H (fun j ↦ p45Graph (idx j))
      (fun j ↦ p45Root (idx j))).IsRomanDomFunc k f) {i : I} (hi : idx i = false) :
    (3 * k + 1) / 2 ≤ ∑ x : p45Type (idx i), f ⟨i, x⟩ :=
  sum_fiber_ge_of_isRomanDomFunc_pathGraph_four hf i
    (match idx i, hi with | false, rfl => Iso.refl) (match idx i, hi with | false, rfl => rfl)

/-- Per-branch lower bound `3 * card (p45Type (idx i)) ≤ ∑ x, f ⟨i, x⟩` for any normalized
`8`-SRDF on a `{P_4, P_5}`-rooted product. -/
theorem sum_p45_fiber_ge_of_isStrongRomanDomFunc_eight {H : SimpleGraph I} {idx : I → Bool}
    {f : (j : I) × p45Type (idx j) → ℕ} (hf : (rootedProduct H (fun j ↦ p45Graph (idx j))
      (fun j ↦ p45Root (idx j))).IsStrongRomanDomFunc 8 f)
    (hnorm : ∀ p : (j : I) × p45Type (idx j), f p = 0 ∨ 8 ≤ 2 * f p) (i : I) :
    3 * Fintype.card (p45Type (idx i)) ≤ ∑ x : p45Type (idx i), f ⟨i, x⟩ := by
  rcases Bool.eq_false_or_eq_true (idx i) with hidx | hidx
  · have h := sum_fiber_ge_of_isStrongRomanDomFunc_pathGraph_five (k := 8)
      (Or.inr (Or.inr (Or.inr rfl))) hf i (fun x ↦ hnorm ⟨i, x⟩)
      (match idx i, hidx with | true, rfl => Iso.refl) (match idx i, hidx with | true, rfl => rfl)
    have : Fintype.card (p45Type (idx i)) = 5 := by rw [hidx]; decide
    simp only [↓reduceIte] at h; omega
  · have := sum_p45_false_fiber_ge_of_isRomanDomFunc hf.isRomanDomFunc hidx
    have : Fintype.card (p45Type (idx i)) = 4 := by rw [hidx]; decide
    omega

end FiberLower

end BranchLowerBounds

/-! ### 3. Explicit Branch-Wise Upper-Bound Assignments -/

section BranchUpperAssignments

/-- Local `k`-SRDF / `k`-RDF assignment on `P_4`: `0 ↦ (k + 1) / 2`, `1, 3 ↦ 0`, `2 ↦ k`. -/
def p4BranchFun (k : ℕ) : Fin 4 → ℕ :=
  fun i ↦ if i = 0 then (k + 1) / 2 else if i = 2 then k else 0

theorem p4BranchFun_def (k : ℕ) :
    p4BranchFun k = fun i ↦ if i = 0 then (k + 1) / 2 else if i = 2 then k else 0 := by rfl

@[simp]
theorem p4BranchFun_apply (k : ℕ) (i : Fin 4) :
    p4BranchFun k i = if i = 0 then (k + 1) / 2 else if i = 2 then k else 0 := by rfl

/-- Total weight of `p4BranchFun k` on `Fin 4`: `(3 * k + 1) / 2`. -/
theorem sum_p4BranchFun (k : ℕ) : ∑ i : Fin 4, p4BranchFun k i = (3 * k + 1) / 2 := by
  rw [Fin.sum_univ_four]; simp only [p4BranchFun_apply, ↓reduceIte, Fin.isValue]; norm_num; omega

/-- `p4BranchFun k` is a strong Roman $k$-dominating function on `pathGraph 4`. -/
theorem isStrongRomanDomFunc_p4BranchFun (k : ℕ) :
    (pathGraph 4).IsStrongRomanDomFunc k (p4BranchFun k) :=
  isStrongRomanDomFunc_of_single_dom
    (fun v ↦ by simp only [p4BranchFun_apply]; split_ifs <;> omega)
    (fun u ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl (Nat.zero_le _)
      · fin_cases u <;> [left; right; left; right] <;>
          first | (simp; omega) | exact ⟨2, by decide, by simp; omega, by simp⟩)

/-- `p4BranchFun k` is a Roman $k$-dominating function on `pathGraph 4`. -/
theorem isRomanDomFunc_p4BranchFun (k : ℕ) :
    (pathGraph 4).IsRomanDomFunc k (p4BranchFun k) :=
  (isStrongRomanDomFunc_p4BranchFun k).isRomanDomFunc

/-- Local `k`-SRDF assignment on `P_5` for even `k`: `0, 4 ↦ k / 2`, `1, 3 ↦ 0`, `2 ↦ k`. -/
def p5EvenBranchFun (k : ℕ) : Fin 5 → ℕ :=
  fun i ↦ if i = 0 ∨ i = 4 then k / 2 else if i = 2 then k else 0

theorem p5EvenBranchFun_def (k : ℕ) :
    p5EvenBranchFun k =
      fun i ↦ if i = 0 ∨ i = 4 then k / 2 else if i = 2 then k else 0 := by rfl

@[simp]
theorem p5EvenBranchFun_apply (k : ℕ) (i : Fin 5) :
    p5EvenBranchFun k i = if i = 0 ∨ i = 4 then k / 2 else if i = 2 then k else 0 := by rfl

/-- Total weight of `p5EvenBranchFun k` on `Fin 5` for even `k`: `2 * k`. -/
theorem sum_p5EvenBranchFun {k : ℕ} (hk : Even k) : ∑ i : Fin 5, p5EvenBranchFun k i = 2 * k := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk
  rw [Fin.sum_univ_five]; simp only [p5EvenBranchFun_apply, ↓reduceIte, Fin.isValue]; norm_num
  omega

/-- For even `k`, `p5EvenBranchFun k` is a `k`-SRDF on `pathGraph 5`. -/
theorem isStrongRomanDomFunc_p5EvenBranchFun {k : ℕ} (hk : Even k) :
    (pathGraph 5).IsStrongRomanDomFunc k (p5EvenBranchFun k) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk
  refine isStrongRomanDomFunc_of_single_dom
    (fun v ↦ by simp only [p5EvenBranchFun_apply]; split_ifs <;> omega) (fun u ↦ ?_)
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl (Nat.zero_le _)
  · fin_cases u
    · left; simp
    · right; exact ⟨2, by decide, by simp; omega, by simp⟩
    · left; simp; omega
    · right; exact ⟨2, by decide, by simp; omega, by simp⟩
    · left; simp

/-- Local `8`-SRDF assignment on `P_5`: `0, 2, 4 ↦ 5` and `1, 3 ↦ 0`. -/
def p5EightBranchFun : Fin 5 → ℕ := fun i ↦ if i = 0 ∨ i = 2 ∨ i = 4 then 5 else 0

theorem p5EightBranchFun_def :
    p5EightBranchFun = fun i ↦ if i = 0 ∨ i = 2 ∨ i = 4 then 5 else 0 := by rfl

@[simp]
theorem p5EightBranchFun_apply (i : Fin 5) :
    p5EightBranchFun i = if i = 0 ∨ i = 2 ∨ i = 4 then 5 else 0 := by rfl

/-- Total weight of `p5EightBranchFun` on `Fin 5`: `15`. -/
theorem sum_p5EightBranchFun : ∑ i : Fin 5, p5EightBranchFun i = 15 := by
  rw [Fin.sum_univ_five]; simp only [p5EightBranchFun_apply, Fin.isValue]; norm_num

/-- `p5EightBranchFun` is an `8`-SRDF on `pathGraph 5`. -/
theorem isStrongRomanDomFunc_p5EightBranchFun :
    (pathGraph 5).IsStrongRomanDomFunc 8 p5EightBranchFun := by
  classical
  rw [isStrongRomanDomFunc_iff]
  refine ⟨fun v ↦ by fin_cases v <;> simp, fun u hu ↦ ?_⟩
  fin_cases u <;> simp at hu
  · rw [sum_eq_add_of_pair (a := 0) (b := 2) (by decide) (by decide)]; simp
  · rw [sum_eq_add_of_pair (a := 2) (b := 4) (by decide) (by decide)]; simp

/-- Combined local `8`-SRDF assignment on `p45Graph b`: `p4BranchFun 8` on `P_4` and
`p5EightBranchFun` on `P_5`. -/
def p45EightBranchFun : ∀ b : Bool, p45Type b → ℕ
  | false => p4BranchFun 8
  | true => p5EightBranchFun

@[simp] theorem p45EightBranchFun_false : p45EightBranchFun false = p4BranchFun 8 := by rfl
@[simp] theorem p45EightBranchFun_true : p45EightBranchFun true = p5EightBranchFun := by rfl

/-- Total weight of `p45EightBranchFun b` on `p45Type b`: `3 * Fintype.card (p45Type b)`. -/
theorem sum_p45EightBranchFun (b : Bool) :
    ∑ x : p45Type b, p45EightBranchFun b x = 3 * Fintype.card (p45Type b) := by
  cases b <;> [rw [p45EightBranchFun_false, sum_p4BranchFun];
    rw [p45EightBranchFun_true, sum_p5EightBranchFun]] <;> decide

/-- `p45EightBranchFun b` is an `8`-SRDF on `p45Graph b`. -/
theorem isStrongRomanDomFunc_p45EightBranchFun (b : Bool) :
    (p45Graph b).IsStrongRomanDomFunc 8 (p45EightBranchFun b) := by
  cases b
  · exact isStrongRomanDomFunc_p4BranchFun 8
  · exact isStrongRomanDomFunc_p5EightBranchFun

end BranchUpperAssignments

/-! ### 4. Exact Domination Values for `C_5` and Branch Graphs -/

section BranchExactBounds

/-- Exact strong Roman $k$-domination value on `C_5` for `k ∈ {2, 4, 6, 8}`, matching
`strongRomanDen k * γ_k^s(C_5) = strongRomanNumer k * 5`. -/
theorem strongRomanDominationNumber_cycleGraph_five_eq_bound {k : ℕ}
    (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    strongRomanDen k * (cycleGraph 5).strongRomanDominationNumber k = strongRomanNumer k * 5 ∧
      (cycleGraph 5).strongRomanDominationNumber k = if k = 8 then 15 else 2 * k := by
  rcases show (k = 2 ∨ k = 4 ∨ k = 6) ∨ k = 8 from by tauto with hk246 | rfl
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk246
    have hne : k ≠ 8 := by rcases hk246 with rfl | rfl | rfl <;> omega
    rw [hnum, hden, strongRomanDominationNumber_cycleGraph_five_eq_two_mul hk246]
    simp [hne, mul_comm]
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
    rw [hnum, hden, strongRomanDominationNumber_cycleGraph_five_eight,
      romanUpperNum_of_even (by decide)]
    exact ⟨rfl, rfl⟩

section GraphBounds

variable {V : Type*} [Fintype V]

private theorem card_rp_eq {G : SimpleGraph V} {I : Type*} [Fintype I]
    {W : I → Type*} [∀ i, Fintype (W i)] {P : SimpleGraph ((i : I) × W i)} (e : G ≃g P) :
    Fintype.card V = ∑ i : I, Fintype.card (W i) := by
  rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma]

private theorem p5BranchGraph_strongRomanDominationNumber_eq {G : SimpleGraph V}
    (hG : G.IsP5BranchGraph) {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    5 * G.strongRomanDominationNumber k =
      (if k = 8 then 15 else 2 * k) * Fintype.card V := by
  obtain ⟨m, H, _, ⟨e⟩⟩ := (isP5BranchGraph_iff G).mp hG
  have hcard : Fintype.card V = 5 * m := by simp [card_rp_eq e, mul_comm]
  rw [hcard, e.strongRomanDominationNumber_eq k]
  let P := rootedProduct H (fun _ ↦ pathGraph 5) (fun _ ↦ 2)
  suffices hP : P.strongRomanDominationNumber k = m * (if k = 8 then 15 else 2 * k) by
    rw [hP]; ring
  apply le_antisymm
  · rcases show (k = 2 ∨ k = 4 ∨ k = 6) ∨ k = 8 from by tauto with hk246 | rfl
    · have hev : Even k := by rcases hk246 with rfl | rfl | rfl <;> decide
      have hne : k ≠ 8 := by rcases hk246 with rfl | rfl | rfl <;> omega
      simp only [hne, ↓reduceIte]
      refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
        (isStrongRomanDomFunc_rootedProduct_of_fibers H _ _ (f := fun p ↦ p5EvenBranchFun k p.2)
          fun _ ↦ isStrongRomanDomFunc_p5EvenBranchFun hev)).trans_eq ?_
      rw [Fintype.sum_sigma]; simp only [sum_p5EvenBranchFun hev]; simp
    · refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
        (isStrongRomanDomFunc_rootedProduct_of_fibers H _ _ (f := fun p ↦ p5EightBranchFun p.2)
          fun _ ↦ isStrongRomanDomFunc_p5EightBranchFun)).trans_eq ?_
      rw [Fintype.sum_sigma]; simp only [sum_p5EightBranchFun]; simp
  · obtain ⟨f, hf, hsum, hnorm⟩ := P.exists_isStrongRomanDomFunc_zero_or_two_mul_ge k
    rw [← hsum, Fintype.sum_sigma]
    exact (by simp : m * (if k = 8 then 15 else 2 * k) =
      ∑ _i : Fin m, (if k = 8 then 15 else 2 * k)).trans_le (Finset.sum_le_sum fun i _ ↦
      sum_fiber_ge_of_isStrongRomanDomFunc_pathGraph_five hk hf i
        (fun x ↦ hnorm ⟨i, x⟩) Iso.refl rfl)

/-- Exact strong Roman $k$-domination number of a `{P_5}`-branch graph for `k ∈ {2, 4, 6}`:
`5 * G.strongRomanDominationNumber k = 2 * k * Fintype.card V`. -/
theorem strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six {G : SimpleGraph V}
    (hG : G.IsP5BranchGraph) {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    5 * G.strongRomanDominationNumber k = 2 * k * Fintype.card V := by
  have h := p5BranchGraph_strongRomanDominationNumber_eq hG
    (by tauto : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)
  have hne : k ≠ 8 := by rcases hk with rfl | rfl | rfl <;> omega
  simpa [hne] using h

/-- Exact strong Roman `8`-domination number of a `{P_5}`-branch graph:
`G.strongRomanDominationNumber 8 = 3 * Fintype.card V`. -/
theorem strongRomanDominationNumber_eight_eq_of_isP5BranchGraph {G : SimpleGraph V}
    (hG : G.IsP5BranchGraph) : G.strongRomanDominationNumber 8 = 3 * Fintype.card V := by
  have h := p5BranchGraph_strongRomanDominationNumber_eq hG (k := 8) (by tauto)
  simp only [↓reduceIte] at h; omega

/-- Unified strong Roman $k$-domination equality for `{P_5}`-branch graphs when
`k ∈ {2, 4, 6, 8}`: `strongRomanDen k * γ_k^s(G) = strongRomanNumer k * Fintype.card V`. -/
theorem strongRomanDominationNumber_eq_of_isP5BranchGraph {G : SimpleGraph V}
    (hG : G.IsP5BranchGraph) {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    strongRomanDen k * G.strongRomanDominationNumber k = strongRomanNumer k * Fintype.card V := by
  rcases show (k = 2 ∨ k = 4 ∨ k = 6) ∨ k = 8 from by tauto with hk246 | rfl
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk246
    rw [hnum, hden]; exact strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six hG hk246
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
    rw [hnum, hden, romanUpperNum_of_even (by decide),
      strongRomanDominationNumber_eight_eq_of_isP5BranchGraph hG]; ring

private theorem p4BranchGraph_domination_eq {G : SimpleGraph V} (hG : G.IsP4BranchGraph) (k : ℕ) :
    8 * G.romanKDominationNumber k = romanUpperNum k * Fintype.card V ∧
      8 * G.strongRomanDominationNumber k = romanUpperNum k * Fintype.card V := by
  obtain ⟨m, H, _, ⟨e⟩⟩ := (isP4BranchGraph_iff G).mp hG
  let P := rootedProduct H (fun _ ↦ pathGraph 4) (fun _ ↦ 1)
  have hup : P.strongRomanDominationNumber k ≤ m * ((3 * k + 1) / 2) := by
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (isStrongRomanDomFunc_rootedProduct_of_fibers H _ _ (f := fun p ↦ p4BranchFun k p.2)
        fun _ ↦ isStrongRomanDomFunc_p4BranchFun k)).trans_eq ?_
    rw [Fintype.sum_sigma]; simp only [sum_p4BranchFun k]; simp
  have hlo : m * ((3 * k + 1) / 2) ≤ P.romanKDominationNumber k :=
    le_romanKDominationNumber_of_forall fun f hf ↦ by
      rw [Fintype.sum_sigma]
      exact (by simp : m * ((3 * k + 1) / 2) = ∑ _i : Fin m, (3 * k + 1) / 2).trans_le
        (Finset.sum_le_sum fun i _ ↦
          sum_fiber_ge_of_isRomanDomFunc_pathGraph_four hf i Iso.refl rfl)
  have hle := P.romanKDominationNumber_le_strongRomanDominationNumber k
  have hcard : Fintype.card V = 4 * m := by simp [card_rp_eq e, mul_comm]
  have h2 := two_mul_add_one_div_two_eq_romanUpperNum k
  rw [e.romanKDominationNumber_eq k, e.strongRomanDominationNumber_eq k,
    le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle), hcard]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact Roman $k$-domination number of any `{P_4}`-branch graph:
`8 * G.romanKDominationNumber k = romanUpperNum k * Fintype.card V`. -/
theorem romanDominationNumber_eq_of_isP4BranchGraph {G : SimpleGraph V} (hG : G.IsP4BranchGraph)
    (k : ℕ) : 8 * G.romanKDominationNumber k = romanUpperNum k * Fintype.card V :=
  (p4BranchGraph_domination_eq hG k).1

/-- Exact strong Roman $k$-domination number of a `{P_4}`-branch graph for even `k`:
`8 * G.strongRomanDominationNumber k = 3 * k * Fintype.card V`. -/
theorem strongRomanDominationNumber_eq_of_isP4BranchGraph_even {G : SimpleGraph V}
    (hG : G.IsP4BranchGraph) {k : ℕ} (hk : Even k) :
    8 * G.strongRomanDominationNumber k = 3 * k * Fintype.card V := by
  have h := (p4BranchGraph_domination_eq hG k).2; rwa [romanUpperNum_of_even hk] at h

/-- Exact strong Roman $k$-domination number of a `{P_4}`-branch graph for odd `k`:
`8 * G.strongRomanDominationNumber k = (3 * k + 1) * Fintype.card V`. -/
theorem strongRomanDominationNumber_eq_of_isP4BranchGraph_odd {G : SimpleGraph V}
    (hG : G.IsP4BranchGraph) {k : ℕ} (hk : Odd k) :
    8 * G.strongRomanDominationNumber k = (3 * k + 1) * Fintype.card V := by
  have h := (p4BranchGraph_domination_eq hG k).2; rwa [romanUpperNum_of_odd hk] at h

/-- Unified strong Roman $k$-domination equality for `{P_4}`-branch graphs when `k` is odd or
even with `8 ≤ k`: `strongRomanDen k * γ_k^s(G) = strongRomanNumer k * Fintype.card V`. -/
theorem strongRomanDominationNumber_eq_of_isP4BranchGraph {G : SimpleGraph V}
    (hG : G.IsP4BranchGraph) {k : ℕ} (hk : (Even k ∧ 8 ≤ k) ∨ Odd k) :
    strongRomanDen k * G.strongRomanDominationNumber k = strongRomanNumer k * Fintype.card V := by
  have hne : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
    rcases hk with ⟨_, hk8⟩ | ho
    · exact ⟨by omega, by omega, by omega⟩
    · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
  obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne
  rw [hnum, hden]
  rcases hk with ⟨he, _⟩ | ho
  · rw [romanUpperNum_of_even he]
    exact strongRomanDominationNumber_eq_of_isP4BranchGraph_even hG he
  · rw [romanUpperNum_of_odd ho]
    exact strongRomanDominationNumber_eq_of_isP4BranchGraph_odd hG ho

/-- Exact strong Roman `8`-domination number of any `{P_4, P_5}`-branch graph:
`G.strongRomanDominationNumber 8 = 3 * Fintype.card V`. -/
theorem strongRomanDominationNumber_eight_eq_of_isP45BranchGraph {G : SimpleGraph V}
    (hG : G.IsP45BranchGraph) : G.strongRomanDominationNumber 8 = 3 * Fintype.card V := by
  obtain ⟨m, H, idx, _, ⟨e⟩⟩ := (isP45BranchGraph_iff G).mp hG
  let P := rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i))
  rw [e.strongRomanDominationNumber_eq 8, card_rp_eq e]
  apply le_antisymm
  · refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (isStrongRomanDomFunc_rootedProduct_of_fibers H _ _
        (f := fun p ↦ p45EightBranchFun (idx p.1) p.2) fun i ↦
          isStrongRomanDomFunc_p45EightBranchFun (idx i))).trans_eq ?_
    rw [Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ sum_p45EightBranchFun (idx i)
  · obtain ⟨f, hf, hsum, hnorm⟩ := P.exists_isStrongRomanDomFunc_zero_or_two_mul_ge 8
    rw [← hsum, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ sum_p45_fiber_ge_of_isStrongRomanDomFunc_eight hf hnorm i

end GraphBounds

end BranchExactBounds

end Papers.arxiv_2604_06818
