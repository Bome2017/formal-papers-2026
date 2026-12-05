module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import PaperLib.Combinatorics.Graph.Degree

import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Edge-Lifting, Loop-Lifting, and Port Bijections on `triangleDiamondGraph`

This module constructs the canonical graph isomorphisms identifying `replaceEdgeWithDiamonds` and
`addDiamondString` on `triangleDiamondGraph H srcPort tgtPort c` with updating the diamond-count
function `c` at a single nonloop or loop edge `e₀`, proves monotonicity of $\chi_3^d$ under
inserting diamond strings into direct edges, and establishes that in any `3`-regular multigraph `H`
every triangle port `p : V(H) × Fin 3` belongs to a unique edge `e ∈ E(H)`.

## Main declarations

- `Papers.arxiv_2610_09565.liftDiamondNodeEquiv`: vertex equivalence between single-edge diamond
  insertion and `Function.update c e₀ k`.
- `Papers.arxiv_2610_09565.replaceEdgeTriangleDiamondIso`: replacing a direct nonloop edge `e₀`
  (`c e₀ = 0`) with `k` diamonds is isomorphic to `Function.update c e₀ k`.
- `Papers.arxiv_2610_09565.addLoopTriangleDiamondIso`: adding a nonempty string of `k` diamonds
  between the two ports of a loop `e₀` (`c e₀ = 0`) is isomorphic to `Function.update c e₀ k`.
- `Papers.arxiv_2610_09565.dynamicChromaticNumber_triangleDiamondGraph_le_of_zero_to_diamonds`:
  iterated Proposition 2(1) on `triangleDiamondGraph`.
- `Papers.arxiv_2610_09565.exists_unique_port_edge_of_cubic`: every triangle port `V(H) × Fin 3`
  of a finite-edge `3`-regular multigraph `H` is matched to a unique edge `e ∈ E(H)`.

## Source correspondence

Corresponds to the repeated application of Proposition 2 in
`sections/cubic.tex` (lines 257--264, 368--369, 401--403, 466--468).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

/-! ### 1. Edge-Lifting and Loop-Lifting Isomorphisms on `triangleDiamondGraph` -/

section DiamondCountLifting

/-- Equivalence between the vertex type of `replaceEdgeWithDiamonds` (or `addDiamondString`) on
`triangleDiamondGraph H srcPort tgtPort c` and `triangleDiamondGraph H srcPort tgtPort
(Function.update c e₀ k)` when `c e₀ = 0`. -/
def liftDiamondNodeEquiv {α β : Type*} (H : Graph α β) (c : E(H) → ℕ) [DecidableEq E(H)]
    (e₀ : E(H)) (he₀ : c e₀ = 0) (k : ℕ) :
    (((V(H) × Fin 3) ⊕ TriangleDiamondNode H c) ⊕ (Fin k × Fin 4)) ≃
      ((V(H) × Fin 3) ⊕ TriangleDiamondNode H (Function.update c e₀ k)) where
  toFun x := match x with
    | .inl (.inl p) => .inl p
    | .inl (.inr n) =>
      .inr ⟨n.edge, n.idx, n.vert, by
        have hne : n.edge ≠ e₀ := fun h ↦ by have := n.idx_lt; rw [h, he₀] at this; omega
        simpa [Function.update, hne] using n.idx_lt⟩
    | .inr ⟨i, a⟩ =>
      .inr ⟨e₀, i.1, a, by simp [Function.update, i.isLt]⟩
  invFun y := match y with
    | .inl p => .inl (.inl p)
    | .inr m =>
      if h : m.edge = e₀ then
        .inr (⟨m.idx, by have hm := m.idx_lt; simpa [Function.update, h] using hm⟩, m.vert)
      else
        .inl (.inr ⟨m.edge, m.idx, m.vert, by
          have hm := m.idx_lt; simpa [Function.update, h] using hm⟩)
  left_inv x := by
    rcases x with (p | n) | ⟨i, a⟩
    · rfl
    · have hne : n.edge ≠ e₀ := fun h ↦ by have := n.idx_lt; rw [h, he₀] at this; omega
      simp [hne]
    · simp
  right_inv y := by
    rcases y with p | m
    · rfl
    · by_cases h : m.edge = e₀
      · cases m with
        | mk edge idx vert idx_lt =>
          dsimp only at h
          subst h
          simp
      · simp [h]

/-- Replacing the direct edge of a nonloop `e₀` (`c e₀ = 0`) in `triangleDiamondGraph` by a string
of `k` diamonds is isomorphic to updating `c` at `e₀` to `k`. -/
def replaceEdgeTriangleDiamondIso {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) [DecidableEq E(H)]
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (e₀ : E(H)) (he₀ : c e₀ = 0) (hnloop : (srcPort e₀).1 ≠ (tgtPort e₀).1) (k : ℕ) :
    replaceEdgeWithDiamonds (triangleDiamondGraph H srcPort tgtPort c)
      (.inl (srcPort e₀)) (.inl (tgtPort e₀)) k ≃g
      triangleDiamondGraph H srcPort tgtPort (Function.update c e₀ k) where
  toEquiv := liftDiamondNodeEquiv H c e₀ he₀ k
  map_rel_iff' {x y} := by
    have hne_n : ∀ n : TriangleDiamondNode H c, n.edge ≠ e₀ := fun n h ↦ by
      have := n.idx_lt; rw [h, he₀] at this; omega
    rcases x with (p | n) | ⟨i, a⟩ <;> rcases y with (q | m) | ⟨j, b⟩
    · simp only [liftDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inl_inl,
        replaceEdgeWithDiamonds_adj_inl_inl]
      by_cases hk : k = 0
      · subst hk
        have hupd : Function.update c e₀ 0 = c := Function.update_eq_self_iff.mpr he₀.symm
        simp [hupd]
      · simp only [hk, ↓reduceIte, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, triangleDiamondGraph_adj_inl_inl]
        constructor
        · rintro ⟨hpq, (h1 | ⟨e, hec, hpqe⟩)⟩
          · refine ⟨⟨hpq, Or.inl h1⟩, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnloop h1.1
            · exact hnloop h1.1.symm
          · by_cases hee : e = e₀
            · subst hee; exact absurd hec (by simp [Function.update, hk])
            · rw [Function.update_of_ne hee] at hec
              refine ⟨⟨hpq, Or.inr ⟨e, hec, hpqe⟩⟩, ?_⟩
              rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
              · rcases hpqe with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hee (hsrc_inj e₀ e h1).symm
                · exact absurd h1 (hsrc_ne_tgt2 e₀ e)
              · rcases hpqe with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1.symm (hsrc_ne_tgt2 e e₀)
                · exact hee (htgt_inj e₀ e h1).symm
        · rintro ⟨⟨hpq, h1 | ⟨e, hec, hpqe⟩⟩, hnot_del⟩
          · exact ⟨hpq, Or.inl h1⟩
          · have hee : e ≠ e₀ := by
              intro rfl
              rcases hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot_del (Or.inl ⟨rfl, rfl⟩)
              · exact hnot_del (Or.inr ⟨rfl, rfl⟩)
            exact ⟨hpq, Or.inr ⟨e, by simpa [Function.update, hee] using hec, hpqe⟩⟩
    · have hm := hne_n m
      simp [liftDiamondNodeEquiv, hm, Function.update]
    · simp [liftDiamondNodeEquiv, Function.update]
    · have hn := hne_n n
      simp [liftDiamondNodeEquiv, hn, Function.update]
    · simp [liftDiamondNodeEquiv]
    · have hn := hne_n n
      simp [liftDiamondNodeEquiv, hn]
    · simp [liftDiamondNodeEquiv, Function.update]
    · have hm := (hne_n m).symm
      simp [liftDiamondNodeEquiv, hm]
    · simp only [liftDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inr,
        replaceEdgeWithDiamonds_adj_inr_inr, true_and, Fin.ext_iff]

/-- Adding a nonempty string of `k` diamonds between the two ports of a loop `e₀` (`c e₀ = 0` and
`(srcPort e₀).1 = (tgtPort e₀).1`) in `triangleDiamondGraph` is isomorphic to updating `c` at `e₀`
to `k`. -/
def addLoopTriangleDiamondIso {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c : E(H) → ℕ) [DecidableEq E(H)]
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e)
    (e₀ : E(H)) (he₀ : c e₀ = 0) (hloop : (srcPort e₀).1 = (tgtPort e₀).1)
    (k : ℕ) (hk : 1 ≤ k) :
    addDiamondString (triangleDiamondGraph H srcPort tgtPort c)
      (.inl (srcPort e₀)) (.inl (tgtPort e₀)) k ≃g
      triangleDiamondGraph H srcPort tgtPort (Function.update c e₀ k) where
  toEquiv := liftDiamondNodeEquiv H c e₀ he₀ k
  map_rel_iff' {x y} := by
    have hne_n : ∀ n : TriangleDiamondNode H c, n.edge ≠ e₀ := fun n h ↦ by
      have := n.idx_lt; rw [h, he₀] at this; omega
    have hk0 : k ≠ 0 := by omega
    have hport2_ne : (srcPort e₀).2 ≠ (tgtPort e₀).2 := fun h2 ↦
      hsrc_ne_tgt e₀ (Prod.ext hloop h2)
    rcases x with (p | n) | ⟨i, a⟩ <;> rcases y with (q | m) | ⟨j, b⟩
    · simp only [liftDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inl_inl,
        addDiamondString_adj_inl_inl]
      constructor
      · rintro ⟨hpq, h1 | ⟨e, hec, hpqe⟩⟩
        · exact ⟨hpq, Or.inl h1⟩
        · by_cases hee : e = e₀
          · subst hee; exact absurd hec (by simp [Function.update, hk0])
          · exact ⟨hpq, Or.inr ⟨e, by simpa [Function.update, hee] using hec, hpqe⟩⟩
      · rintro ⟨hpq, h1 | ⟨e, hec, hpqe⟩⟩
        · exact ⟨hpq, Or.inl h1⟩
        · by_cases hee : e = e₀
          · subst hee
            rcases hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hpq, Or.inl ⟨hloop, hport2_ne⟩⟩
            · exact ⟨hpq, Or.inl ⟨hloop.symm, hport2_ne.symm⟩⟩
          · exact ⟨hpq, Or.inr ⟨e, by simpa [Function.update, hee] using hec, hpqe⟩⟩
    · have hm := hne_n m
      simp [liftDiamondNodeEquiv, hm, Function.update]
    · simp [liftDiamondNodeEquiv, Function.update]
    · have hn := hne_n n
      simp [liftDiamondNodeEquiv, hn, Function.update]
    · simp [liftDiamondNodeEquiv]
    · have hn := hne_n n
      simp [liftDiamondNodeEquiv, hn]
    · simp [liftDiamondNodeEquiv, Function.update]
    · have hm := (hne_n m).symm
      simp [liftDiamondNodeEquiv, hm]
    · simp only [liftDiamondNodeEquiv, Equiv.coe_fn_mk, triangleDiamondGraph_adj_inr_inr,
        addDiamondString_adj_inr_inr, true_and, Fin.ext_iff]

/-- If `4 ≤ χ_3^d(triangleDiamondGraph H srcPort tgtPort c₁)` and `c₂` differs from `c₁` only on
nonloop edges where `c₁ e = 0`, then `χ_3^d(c₂) ≤ χ_3^d(c₁)`. -/
theorem dynamicChromaticNumber_triangleDiamondGraph_le_of_zero_to_diamonds
    {α β : Type*} {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (c₁ c₂ : E(H) → ℕ)
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (hnonloop_diff : ∀ e : E(H), c₁ e ≠ c₂ e → c₁ e = 0 ∧ (srcPort e).1 ≠ (tgtPort e).1)
    (h4 : 4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3) :
    dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤
      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3 := by
  classical
  let diffSet : Set E(H) := {e | c₁ e ≠ c₂ e}
  suffices ∀ (n : ℕ) (c : E(H) → ℕ),
      {e | c e ≠ c₂ e}.ncard = n →
      (∀ e : E(H), c e ≠ c₂ e → c e = 0 ∧ (srcPort e).1 ≠ (tgtPort e).1) →
      4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 →
      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 from
    this diffSet.ncard c₁ rfl hnonloop_diff h4
  intro n
  induction n with
  | zero =>
    intro c hnc _ _
    have hempty : {e | c e ≠ c₂ e} = ∅ :=
      (Set.ncard_eq_zero (s := {e | c e ≠ c₂ e}) (Set.toFinite _)).mp hnc
    have hc_eq : c = c₂ := by
      funext e
      by_contra hne
      have : e ∈ ({e' | c e' ≠ c₂ e'} : Set E(H)) := hne
      rw [hempty] at this
      exact this
    subst hc_eq
    exact le_rfl
  | succ m ih =>
    intro c hnc hdiff hc4
    have hpos : 0 < {e | c e ≠ c₂ e}.ncard := by omega
    obtain ⟨e₀, he₀_ne⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    obtain ⟨he₀_zero, he₀_nloop⟩ := hdiff e₀ he₀_ne
    let c' := Function.update c e₀ (c₂ e₀)
    have hadj_e₀ :
        (triangleDiamondGraph H srcPort tgtPort c).Adj
          (.inl (srcPort e₀)) (.inl (tgtPort e₀)) :=
      ⟨hsrc_ne_tgt e₀, Or.inr ⟨e₀, he₀_zero, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hiso := replaceEdgeTriangleDiamondIso H srcPort tgtPort c
      hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ he₀_zero he₀_nloop (c₂ e₀)
    have hstep_le :
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c') 3 ≤
          dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 := by
      rw [← dynamicChromaticNumber_congr hiso 3]
      exact dynamicChromaticNumber_replaceEdgeWithDiamonds_le hadj_e₀ hc4 (c₂ e₀)
    have hset_eq : {e | c' e ≠ c₂ e} = {e | c e ≠ c₂ e} \ {e₀} := by
      ext e
      by_cases hee : e = e₀
      · subst hee; simp [c']
      · simp [c', hee]
    have hnc' : {e | c' e ≠ c₂ e}.ncard = m := by
      rw [hset_eq, Set.ncard_sdiff_singleton_of_mem he₀_ne, hnc]
      rfl
    have hdiff' : ∀ e : E(H), c' e ≠ c₂ e → c' e = 0 ∧ (srcPort e).1 ≠ (tgtPort e).1 := by
      intro e he'
      have hee : e ≠ e₀ := fun h ↦ he' (by subst h; simp [c'])
      have hce : c' e = c e := Function.update_of_ne hee _ _
      rw [hce] at he' ⊢
      exact hdiff e he'
    have hc₀_ne_c₂ : c e₀ ≠ c₂ e₀ := he₀_ne
    have hk_pos : 0 < c₂ e₀ := by omega
    have hc'4 : 4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c') 3 := by
      let d1 : (V(H) × Fin 3) ⊕ TriangleDiamondNode H c' :=
        .inr ⟨e₀, 0, 1, by simp [c', hk_pos]⟩
      have hd0 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 0, by simp [c', hk_pos]⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      have hd2 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 2, by simp [c', hk_pos]⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      have hd3 : (triangleDiamondGraph H srcPort tgtPort c').Adj d1
          (.inr ⟨e₀, 0, 3, by simp [c', hk_pos]⟩) := ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      obtain ⟨φ, hφ⟩ := exists_isDynamicColoring_dynamicChromaticNumber
        (triangleDiamondGraph H srcPort tgtPort c') 3
      have h3_le : ((3 : ℕ) : ℕ∞) ≤
          ((triangleDiamondGraph H srcPort tgtPort c').neighborSet d1).encard := by
        have hsub : ({.inr ⟨e₀, 0, 0, by simp [c', hk_pos]⟩,
            .inr ⟨e₀, 0, 2, by simp [c', hk_pos]⟩,
            .inr ⟨e₀, 0, 3, by simp [c', hk_pos]⟩} : Set _) ⊆
            (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1 := by
          rintro z (rfl | rfl | rfl); exacts [hd0, hd2, hd3]
        have hcard3 : ({.inr ⟨e₀, 0, 0, by simp [c', hk_pos]⟩,
            .inr ⟨e₀, 0, 2, by simp [c', hk_pos]⟩,
            .inr ⟨e₀, 0, 3, by simp [c', hk_pos]⟩} : Set
              ((V(H) × Fin 3) ⊕ TriangleDiamondNode H c')).encard = 3 := by
          rw [Set.encard_insert_of_notMem, Set.encard_pair]
          · norm_num
          · intro h
            have hv : (2 : Fin 4) = 3 := congrArg TriangleDiamondNode.vert (Sum.inr.inj h)
            exact absurd hv (by decide)
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, not_or]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have hv : (0 : Fin 4) = 2 := congrArg TriangleDiamondNode.vert h
              exact absurd hv (by decide)
            · have hv : (0 : Fin 4) = 3 := congrArg TriangleDiamondNode.vert h
              exact absurd hv (by decide)
        exact (show ((3 : ℕ) : ℕ∞) = 3 from rfl) ▸ hcard3 ▸ Set.encard_mono hsub
      have hdyn := hφ.2 d1
      rw [min_eq_left h3_le] at hdyn
      have hnot_mem : φ d1 ∉
          φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1 := by
        rintro ⟨z, hz, hφz⟩
        exact hφ.adj_ne hz hφz.symm
      have h4_enat : ((4 : ℕ) : ℕ∞) ≤
          (Set.univ : Set (Fin (dynamicChromaticNumber
            (triangleDiamondGraph H srcPort tgtPort c') 3))).encard := by
        calc ((4 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 := rfl
          _ ≤ (φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1).encard + 1 :=
              add_le_add_left hdyn 1
          _ = (insert (φ d1)
                (φ '' (triangleDiamondGraph H srcPort tgtPort c').neighborSet d1)).encard :=
              (Set.encard_insert_of_notMem hnot_mem).symm
          _ ≤ (Set.univ : Set _).encard := Set.encard_mono (Set.subset_univ _)
      simpa using h4_enat
    exact (ih c' hnc' hdiff' hc'4).trans hstep_le

end DiamondCountLifting

/-! ### 2. Port-Edge Bijection on Cubic Multigraphs -/

section CubicPortBijection

/-- In a `3`-regular multigraph `H` equipped with injective port maps `srcPort, tgtPort`, every
triangle port `p : V(H) × Fin 3` equals `srcPort e` or `tgtPort e` for a unique edge `e ∈ E(H)`. -/
theorem exists_unique_port_edge_of_cubic {α β : Type*} {H : Graph α β} [Finite E(H)]
    {srcPort tgtPort : E(H) → V(H) × Fin 3}
    (hdeg : ∀ x ∈ V(H), H.degree x = 3)
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (p : V(H) × Fin 3) :
    ∃! e : E(H), p = srcPort e ∨ p = tgtPort e := by
  classical
  have huniq : ∀ {e₁ e₂ : E(H)}, (p = srcPort e₁ ∨ p = tgtPort e₁) →
      (p = srcPort e₂ ∨ p = tgtPort e₂) → e₁ = e₂ := by
    intro e₁ e₂ h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact hsrc_inj e₁ e₂ h2
    · exact absurd h2 (hsrc_ne_tgt2 e₁ e₂)
    · exact absurd h2.symm (hsrc_ne_tgt2 e₂ e₁)
    · exact htgt_inj e₁ e₂ h2
  obtain ⟨x, i⟩ := p
  let S_nl : Set E(H) := {e | e.1 ∈ H.incidenceSet x.1 \ H.loopSet x.1}
  let S_lp : Set E(H) := {e | e.1 ∈ H.loopSet x.1}
  have hnl_eq : S_nl.ncard = H.nonloopIncidenceCount x.1 := by
    rw [Graph.nonloopIncidenceCount_def]
    exact Set.ncard_congr (fun (e : E(H)) (_ : e ∈ S_nl) ↦ e.1)
      (fun _ he ↦ he) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, H.incidenceSet_subset_edgeSet x.1 hb.1⟩, hb, rfl⟩)
  have hlp_eq : S_lp.ncard = (H.loopSet x.1).ncard :=
    Set.ncard_congr (fun (e : E(H)) (_ : e ∈ S_lp) ↦ e.1)
      (fun _ he ↦ he) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, H.incidenceSet_subset_edgeSet x.1
        (H.loopSet_subset_incidenceSet x.1 hb)⟩, hb, rfl⟩)
  have hsum3 : S_nl.ncard + 2 * S_lp.ncard = 3 := by
    rw [hnl_eq, hlp_eq, ← H.degree_eq_nonloopIncidenceCount_add_two_mul (H.finite_incidenceSet x.1)]
    exact hdeg x.1 x.2
  let f_in : S_nl ⊕ (S_lp × Bool) → Fin 3 := fun u ↦ match u with
    | .inl ⟨e, _⟩ => if (srcPort e).1 = x then (srcPort e).2 else (tgtPort e).2
    | .inr (⟨e, _⟩, false) => (srcPort e).2
    | .inr (⟨e, _⟩, true) => (tgtPort e).2
  have hf_port : ∀ u, (x, f_in u) = match u with
      | .inl ⟨e, _⟩ => if (srcPort e).1 = x then srcPort e else tgtPort e
      | .inr (⟨e, _⟩, false) => srcPort e
      | .inr (⟨e, _⟩, true) => tgtPort e := by
    rintro (⟨e, he⟩ | ⟨⟨e, he⟩, b⟩)
    · by_cases hs : (srcPort e).1 = x
      · dsimp only [f_in]; simp only [hs, ↓reduceIte]; exact Prod.ext hs.symm rfl
      · have hor := he.1.eq_or_eq_of_isLink (hlink e)
        have ht : (tgtPort e).1 = x := Subtype.ext
          (hor.resolve_left (fun h ↦ hs (Subtype.ext h.symm))).symm
        dsimp only [f_in]; simp only [hs, ↓reduceIte]; exact Prod.ext ht.symm rfl
    · have hl : H.IsLoopAt e.1 x.1 := he
      have hs : (srcPort e).1 = x := Subtype.ext (hl.eq_of_inc (hlink e).inc_left).symm
      have ht : (tgtPort e).1 = x := Subtype.ext (hl.eq_of_inc (hlink e).inc_right).symm
      cases b
      · exact Prod.ext hs.symm rfl
      · exact Prod.ext ht.symm rfl
  have hf_inj : Function.Injective f_in := by
    intro u₁ u₂ h12
    have hp_eq : (x, f_in u₁) = (x, f_in u₂) := congrArg (Prod.mk x) h12
    rw [hf_port u₁, hf_port u₂] at hp_eq
    rcases u₁ with ⟨e₁, he₁⟩ | ⟨⟨e₁, he₁⟩, b₁⟩ <;>
      rcases u₂ with ⟨e₂, he₂⟩ | ⟨⟨e₂, he₂⟩, b₂⟩
    · by_cases hs1 : (srcPort e₁).1 = x <;> by_cases hs2 : (srcPort e₂).1 = x <;>
        simp only [hs1, hs2, ↓reduceIte] at hp_eq
      · exact congrArg Sum.inl (Subtype.ext (hsrc_inj e₁ e₂ hp_eq))
      · exact absurd hp_eq (hsrc_ne_tgt2 e₁ e₂)
      · exact absurd hp_eq.symm (hsrc_ne_tgt2 e₂ e₁)
      · exact congrArg Sum.inl (Subtype.ext (htgt_inj e₁ e₂ hp_eq))
    · exfalso
      have he_eq : e₁ = e₂ := by
        by_cases hs1 : (srcPort e₁).1 = x <;> cases b₂ <;>
          simp only [hs1, ↓reduceIte] at hp_eq
        · exact hsrc_inj e₁ e₂ hp_eq
        · exact absurd hp_eq (hsrc_ne_tgt2 e₁ e₂)
        · exact absurd hp_eq.symm (hsrc_ne_tgt2 e₂ e₁)
        · exact htgt_inj e₁ e₂ hp_eq
      exact he₁.2 (he_eq ▸ he₂)
    · exfalso
      have he_eq : e₁ = e₂ := by
        cases b₁ <;> by_cases hs2 : (srcPort e₂).1 = x <;>
          simp only [hs2, ↓reduceIte] at hp_eq
        · exact hsrc_inj e₁ e₂ hp_eq
        · exact absurd hp_eq (hsrc_ne_tgt2 e₁ e₂)
        · exact absurd hp_eq.symm (hsrc_ne_tgt2 e₂ e₁)
        · exact htgt_inj e₁ e₂ hp_eq
      exact he₂.2 (he_eq ▸ he₁)
    · cases b₁ <;> cases b₂ <;> dsimp only at hp_eq
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (hsrc_inj e₁ e₂ hp_eq)) rfl)
      · exact absurd hp_eq (hsrc_ne_tgt2 e₁ e₂)
      · exact absurd hp_eq.symm (hsrc_ne_tgt2 e₂ e₁)
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (htgt_inj e₁ e₂ hp_eq)) rfl)
  have hcard_dom : Nat.card (S_nl ⊕ (S_lp × Bool)) = 3 := by
    rw [Nat.card_sum, Nat.card_prod]
    have hbool : Nat.card Bool = 2 := by simp
    have hc_nl : Nat.card S_nl = S_nl.ncard := rfl
    have hc_lp : Nat.card S_lp = S_lp.ncard := rfl
    rw [hbool, hc_nl, hc_lp]
    omega
  have : Finite (S_nl ⊕ (S_lp × Bool)) := inferInstance
  cases nonempty_fintype (S_nl ⊕ (S_lp × Bool))
  have hf_surj : Function.Surjective f_in := by
    refine (Fintype.bijective_iff_injective_and_card f_in).mpr ⟨hf_inj, ?_⟩ |>.2
    rw [← Nat.card_eq_fintype_card, hcard_dom, Fintype.card_fin]
  obtain ⟨u, hu⟩ := hf_surj i
  have hp_u := hf_port u
  rw [hu] at hp_u
  rcases u with ⟨e, _⟩ | ⟨⟨e, _⟩, b⟩
  · have hor_e : (x, i) = srcPort e ∨ (x, i) = tgtPort e := by
      dsimp only at hp_u
      by_cases hs : (srcPort e).1 = x
      · simp only [hs, ↓reduceIte] at hp_u; exact Or.inl hp_u
      · simp only [hs, ↓reduceIte] at hp_u; exact Or.inr hp_u
    exact ⟨e, hor_e, fun e' he' ↦ huniq he' hor_e⟩
  · have hor_e : (x, i) = srcPort e ∨ (x, i) = tgtPort e := by
      cases b
      · exact Or.inl hp_u
      · exact Or.inr hp_u
    exact ⟨e, hor_e, fun e' he' ↦ huniq he' hor_e⟩

end CubicPortBijection

end Papers.arxiv_2610_09565
