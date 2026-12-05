module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2602_14241.PenaltyMinimization

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Extremal Family `TT¹_opt(k)` and Penalty-Zero Parameter Characterization

Formalization of the extremal tree family $TT^1_{\mathrm{opt}}(k)$, forward evaluation of
Lemma `\label{lem:TT1opt}`, degree/edge-pair characterization of $P(T) = 0$ for
$n = \Delta k + 1$, and the direct $\sigma$-irregularity maximization theorem for
$n \equiv 1 \pmod{\Delta}$ from Subsection 4.1 of Milan Bašić, *On the maximum
$\sigma$-irregularity of trees with given order and maximum degree*
(`main.tex`, `arXiv:2602.14241v1`).

## Main declarations

- **Construction and forward properties**: `TtOneOptVert`, `ttOneOpt`,
  `instDecidableRelTtOneOptAdj`, `card_ttOneOpt`, `isLeaf_ttOneOpt_inr`, `degree_ttOneOpt_inr`,
  `isTree_ttOneOpt`, `degree_ttOneOpt_inl`, `degree_ttOneOpt_inl_zero`,
  `degree_ttOneOpt_inl_last`, `degree_ttOneOpt_inl_odd`, `degree_ttOneOpt_inl_even_internal`,
  `maxDegree_ttOneOpt`, `ttOneOpt_adj_degree_cases`, `treePenalty_ttOneOpt`, `sigmaIndex_ttOneOpt`,
  `isCaterpillar_ttOneOpt`.
- **Penalty-zero structure and $\sigma$-maximization for $n = \Delta k + 1$**:
  `treePenalty_eq_zero_iff_support`, `treePenalty_eq_zero_degree_structure`,
  `sigmaIndex_le_ttOneOpt_of_card_eq`, `sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Subsection 4.1
(lines 1417–1468):
- Definition of $TT^1_{\mathrm{opt}}(k)$ (lines 1417–1420): `TtOneOptVert`, `ttOneOpt`.
- `\label{lem:TT1opt}` forward evaluation and parameter equations (lines 1423–1468):
  `card_ttOneOpt`, `isTree_ttOneOpt`, `maxDegree_ttOneOpt`, `treePenalty_ttOneOpt`,
  `sigmaIndex_ttOneOpt`, `isCaterpillar_ttOneOpt`, `treePenalty_eq_zero_iff_support`,
  `treePenalty_eq_zero_degree_structure`, `sigmaIndex_le_ttOneOpt_of_card_eq`,
  `sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero`.

## Mathematical notes

None in this module (see `Papers/arxiv-2602.14241/ExtremalOneMod.lean` and
`README.md#formalization-notes` for the $k \ge 4$ converse analysis of `\label{lem:TT1opt}`).
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

private lemma isBridge_of_adj_leaf {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) :=
  isBridge_iff.mpr <| not_reachable_of_neighborSet_right_eq_empty (G.ne_of_adj huv) <| by
    ext w
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hvw
    have hw : w = u := hv.eq_of_adj hvw huv.symm
    subst hw
    exact Sym2.eq_swap

/-! ### 1. Construction of `TT¹_opt(k)` and Forward Evaluation -/

section TtOneOptConstruction

/-- Vertex type of `TT¹_opt(k)`: spine path `Fin (2 * k + 1)` together with `k` clusters of
`Δ - 2` pendant leaves attached to the odd-indexed path vertices `2 * r + 1`. -/
abbrev TtOneOptVert (Δ k : ℕ) : Type :=
  Fin (2 * k + 1) ⊕ (Fin k × Fin (Δ - 2))

/-- The extremal tree `TT¹_opt(k)` obtained from `P_{2k+1}` by attaching `Δ - 2` pendant leaves to
each odd-indexed path vertex `2 * r + 1` (`r : Fin k`). -/
def ttOneOpt (Δ k : ℕ) : SimpleGraph (TtOneOptVert Δ k) where
  Adj
    | .inl i, .inl j => (pathGraph (2 * k + 1)).Adj i j
    | .inl i, .inr (r, _) => i.1 = 2 * r.1 + 1
    | .inr (r, _), .inl j => j.1 = 2 * r.1 + 1
    | .inr _, .inr _ => False
  symm := ⟨fun {x y} h ↦ by
    rcases x with i | ⟨r, l⟩ <;> rcases y with j | ⟨r', l'⟩
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | ⟨r, l⟩
    · exact (pathGraph (2 * k + 1)).loopless.irrefl i h
    · exact h⟩

/-- Decidability of adjacency in `ttOneOpt Δ k`. -/
instance instDecidableRelTtOneOptAdj (Δ k : ℕ) : DecidableRel (ttOneOpt Δ k).Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph (2 * k + 1)).Adj i j)
  | .inl i, .inr (r, _) => inferInstanceAs <| Decidable (i.1 = 2 * r.1 + 1)
  | .inr (r, _), .inl j => inferInstanceAs <| Decidable (j.1 = 2 * r.1 + 1)
  | .inr _, .inr _ => isFalse id

@[simp]
lemma ttOneOpt_adj_inl_inl (Δ k : ℕ) (i j : Fin (2 * k + 1)) :
    (ttOneOpt Δ k).Adj (.inl i) (.inl j) ↔ (pathGraph (2 * k + 1)).Adj i j := Iff.rfl

@[simp]
lemma ttOneOpt_adj_inl_inr (Δ k : ℕ) (i : Fin (2 * k + 1)) (p : Fin k × Fin (Δ - 2)) :
    (ttOneOpt Δ k).Adj (.inl i) (.inr p) ↔ i.1 = 2 * p.1.1 + 1 := Iff.rfl

@[simp]
lemma ttOneOpt_adj_inr_inl (Δ k : ℕ) (p : Fin k × Fin (Δ - 2)) (j : Fin (2 * k + 1)) :
    (ttOneOpt Δ k).Adj (.inr p) (.inl j) ↔ j.1 = 2 * p.1.1 + 1 := Iff.rfl

@[simp]
lemma ttOneOpt_adj_inr_inr (Δ k : ℕ) (p q : Fin k × Fin (Δ - 2)) :
    ¬ (ttOneOpt Δ k).Adj (.inr p) (.inr q) := id

/-- Order of `ttOneOpt Δ k` equals `Δ * k + 1` whenever `2 ≤ Δ`. -/
theorem card_ttOneOpt {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) :
    Fintype.card (TtOneOptVert Δ k) = Δ * k + 1 := by
  simp only [TtOneOptVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have hmul : k * (Δ - 2) + 2 * k = Δ * k := by
    calc k * (Δ - 2) + 2 * k = (Δ - 2) * k + 2 * k := by ring
      _ = (Δ - 2 + 2) * k := by rw [← Nat.add_mul]
      _ = Δ * k := by rw [Nat.sub_add_cancel hΔ]
  omega

/-- Every pendant vertex `.inr p` in `ttOneOpt Δ k` is a leaf. -/
theorem isLeaf_ttOneOpt_inr (Δ k : ℕ) (p : Fin k × Fin (Δ - 2)) :
    (ttOneOpt Δ k).IsLeaf (.inr p) := by
  refine ⟨.inl ⟨2 * p.1.1 + 1, by omega⟩, rfl, fun y hy ↦ ?_⟩
  rcases y with j | q
  · exact congrArg Sum.inl (Fin.ext hy)
  · exact False.elim hy

/-- Every pendant vertex `.inr p` in `ttOneOpt Δ k` has degree `1`. -/
theorem degree_ttOneOpt_inr (Δ k : ℕ) (p : Fin k × Fin (Δ - 2)) :
    (ttOneOpt Δ k).degree (.inr p) = 1 :=
  isLeaf_iff_degree_eq_one.mp (isLeaf_ttOneOpt_inr Δ k p)

/-- Every `ttOneOpt Δ k` is a tree. -/
theorem isTree_ttOneOpt (Δ k : ℕ) : (ttOneOpt Δ k).IsTree := by
  have hpath : (pathGraph (2 * k + 1)).IsTree := isTree_pathGraph_add_one (2 * k)
  have hconn : (ttOneOpt Δ k).Connected := by
    have hreach_inl : ∀ i j : Fin (2 * k + 1),
        (ttOneOpt Δ k).Reachable (.inl i) (.inl j) := by
      intro i j
      obtain ⟨w⟩ := hpath.connected i j
      refine ⟨w.map ⟨Sum.inl, fun {a b} hab ↦ hab⟩⟩
    have hto_inl : ∀ x : TtOneOptVert Δ k, ∃ i : Fin (2 * k + 1),
        (ttOneOpt Δ k).Reachable x (.inl i) := by
      rintro (i | p)
      · exact ⟨i, .refl _⟩
      · exact ⟨⟨2 * p.1.1 + 1, by omega⟩, Adj.reachable rfl⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨i, hi⟩ := hto_inl x
    obtain ⟨j, hj⟩ := hto_inl y
    exact hi.trans ((hreach_inl i j).trans hj.symm)
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rcases x with i | p <;> rcases y with j | q
  · have hbr : (pathGraph (2 * k + 1)).IsBridge s(i, j) :=
      isAcyclic_iff_forall_adj_isBridge.mp hpath.isAcyclic hxy
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ (isBridge_iff.mp hbr) ?_
    let proj : TtOneOptVert Δ k → Fin (2 * k + 1)
      | .inl a => a
      | .inr r => ⟨2 * r.1.1 + 1, by omega⟩
    have hwalk : ∀ {a b : TtOneOptVert Δ k},
        ((ttOneOpt Δ k).deleteEdges {s(Sum.inl i, Sum.inl j)}).Walk a b →
        ((pathGraph (2 * k + 1)).deleteEdges {s(i, j)}).Reachable (proj a) (proj b) := by
      intro a b w'
      induction w' with
      | nil => exact .refl _
      | @cons u v c hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases u with a' | r <;> rcases v with b' | s
        · have hne' : s(a', b') ∉ ({s(i, j)} : Set (Sym2 (Fin (2 * k + 1)))) := by
            intro hmem
            apply hne
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hstep' :
              ((pathGraph (2 * k + 1)).deleteEdges {s(i, j)}).Reachable
                (proj (.inl a')) (proj (.inl b')) :=
            Adj.reachable (deleteEdges_adj.mpr ⟨hadj, hne'⟩)
          exact hstep'.trans ih
        · have hadj' : a'.1 = 2 * s.1.1 + 1 := hadj
          have hproj_eq : proj (.inl a') = proj (.inr s) := Fin.ext hadj'
          rw [hproj_eq]
          exact ih
        · have hadj' : b'.1 = 2 * r.1.1 + 1 := hadj
          have hproj_eq : proj (.inr r) = proj (.inl b') := Fin.ext hadj'.symm
          rw [hproj_eq]
          exact ih
        · exact False.elim hadj
    exact hwalk w
  · exact isBridge_of_adj_leaf hxy (isLeaf_ttOneOpt_inr Δ k q)
  · rw [Sym2.eq_swap]
    exact isBridge_of_adj_leaf hxy.symm (isLeaf_ttOneOpt_inr Δ k p)
  · exact False.elim hxy

/-- Degree of spine vertex `.inl i` in `ttOneOpt Δ k` equals
`(pathGraph (2 * k + 1)).degree i + (if i.1 % 2 = 1 then Δ - 2 else 0)`. -/
theorem degree_ttOneOpt_inl (Δ k : ℕ) (i : Fin (2 * k + 1)) :
    (ttOneOpt Δ k).degree (.inl i) =
      (pathGraph (2 * k + 1)).degree i + if i.1 % 2 = 1 then Δ - 2 else 0 := by
  classical
  have hi_lt := i.2
  have hpart :
      (ttOneOpt Δ k).neighborFinset (.inl i) =
        ((pathGraph (2 * k + 1)).neighborFinset i).image Sum.inl ∪
          ((Finset.univ : Finset (Fin k × Fin (Δ - 2))).filter
            fun p ↦ i.1 = 2 * p.1.1 + 1).image Sum.inr := by
    ext (j | p)
    · simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      rfl
    · simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, reduceCtorEq,
        and_false, exists_false, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        exists_eq_right, false_or]
      rfl
  have hdisj :
      Disjoint (((pathGraph (2 * k + 1)).neighborFinset i).image Sum.inl)
        (((Finset.univ : Finset (Fin k × Fin (Δ - 2))).filter
          fun p ↦ i.1 = 2 * p.1.1 + 1).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, card_neighborFinset_eq_degree]
  congr 1
  by_cases hodd : i.1 % 2 = 1
  · simp only [hodd, ↓reduceIte]
    let r₀ : Fin k := ⟨i.1 / 2, by omega⟩
    have hfilt :
        ((Finset.univ : Finset (Fin k × Fin (Δ - 2))).filter fun p ↦ i.1 = 2 * p.1.1 + 1) =
          Finset.univ.image (fun l : Fin (Δ - 2) ↦ (r₀, l)) := by
      ext ⟨r, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
        Fin.ext_iff, r₀]
      have hr_lt := r.2
      constructor
      · intro h
        exact ⟨l, by omega, rfl⟩
      · rintro ⟨_, hr, _⟩
        omega
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_fin]
  · simp only [hodd, ↓reduceIte]
    have hemp :
        ((Finset.univ : Finset (Fin k × Fin (Δ - 2))).filter fun p ↦ i.1 = 2 * p.1.1 + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _
      omega
    rw [hemp, Finset.card_empty]

private lemma degree_pathGraph_add_one_zero (m : ℕ) (hm : 1 ≤ m) :
    (pathGraph (m + 1)).degree ⟨0, by omega⟩ = 1 := by
  classical
  have hfilt :
      (pathGraph (m + 1)).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hfilt, Finset.card_singleton]

private lemma degree_pathGraph_add_one_last (m : ℕ) (hm : 1 ≤ m) :
    (pathGraph (m + 1)).degree ⟨m, by omega⟩ = 1 := by
  classical
  have hfilt :
      (pathGraph (m + 1)).neighborFinset ⟨m, by omega⟩ = {⟨m - 1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hfilt, Finset.card_singleton]

private lemma degree_pathGraph_add_one_internal (m : ℕ) (i : Fin (m + 1))
    (hi0 : 0 < i.1) (him : i.1 < m) :
    (pathGraph (m + 1)).degree i = 2 := by
  classical
  have hfilt :
      (pathGraph (m + 1)).neighborFinset i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hfilt, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

/-- Endpoint `0` of the spine in `ttOneOpt Δ k` (`1 ≤ k`) has degree `1`. -/
theorem degree_ttOneOpt_inl_zero {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) :
    (ttOneOpt Δ k).degree (.inl ⟨0, by omega⟩) = 1 := by
  rw [degree_ttOneOpt_inl, degree_pathGraph_add_one_zero (2 * k) (by omega)]
  simp

/-- Endpoint `2 * k` of the spine in `ttOneOpt Δ k` (`1 ≤ k`) has degree `1`. -/
theorem degree_ttOneOpt_inl_last {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) :
    (ttOneOpt Δ k).degree (.inl ⟨2 * k, by omega⟩) = 1 := by
  rw [degree_ttOneOpt_inl, degree_pathGraph_add_one_last (2 * k) (by omega)]
  simp

/-- Odd-indexed spine vertices `i` (`i.1 % 2 = 1`) in `ttOneOpt Δ k` (`2 ≤ Δ`) have degree `Δ`. -/
theorem degree_ttOneOpt_inl_odd {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (i : Fin (2 * k + 1))
    (hodd : i.1 % 2 = 1) :
    (ttOneOpt Δ k).degree (.inl i) = Δ := by
  rw [degree_ttOneOpt_inl, degree_pathGraph_add_one_internal (2 * k) i (by omega) (by omega)]
  simp only [hodd, ↓reduceIte]
  omega

/-- Internal even-indexed spine vertices `i` (`0 < i.1 < 2 * k`, `i.1 % 2 = 0`) in `ttOneOpt Δ k`
have degree `2`. -/
theorem degree_ttOneOpt_inl_even_internal (Δ k : ℕ) (i : Fin (2 * k + 1))
    (hi0 : 0 < i.1) (hik : i.1 < 2 * k) (heven : i.1 % 2 = 0) :
    (ttOneOpt Δ k).degree (.inl i) = 2 := by
  rw [degree_ttOneOpt_inl, degree_pathGraph_add_one_internal (2 * k) i hi0 hik]
  simp [heven]

/-- Maximum degree of `ttOneOpt Δ k` equals `Δ` for `4 ≤ Δ` and `1 ≤ k`. -/
theorem maxDegree_ttOneOpt {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) :
    (ttOneOpt Δ k).maxDegree = Δ := by
  refine le_antisymm ((ttOneOpt Δ k).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_) ?_
  · rcases x with i | p
    · by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, degree_ttOneOpt_inl_zero hk]
        omega
      · by_cases hik : i.1 = 2 * k
        · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext hik
          rw [hi_eq, degree_ttOneOpt_inl_last hk]
          omega
        · by_cases hodd : i.1 % 2 = 1
          · rw [degree_ttOneOpt_inl_odd (by omega) k i hodd]
          · rw [degree_ttOneOpt_inl_even_internal Δ k i (by omega) (by omega) (by omega)]
            omega
    · rw [degree_ttOneOpt_inr]
      omega
  · have hle := (ttOneOpt Δ k).degree_le_maxDegree (.inl ⟨1, by omega⟩)
    have h1_odd : (1 : ℕ) % 2 = 1 := by decide
    rw [degree_ttOneOpt_inl_odd (by omega) k ⟨1, by omega⟩ h1_odd] at hle
    exact hle

/-- Every edge of `ttOneOpt Δ k` (`4 ≤ Δ`, `1 ≤ k`) has endpoint degrees `{1, Δ}` or `{2, Δ}`. -/
theorem ttOneOpt_adj_degree_cases {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k)
    {x y : TtOneOptVert Δ k} (hxy : (ttOneOpt Δ k).Adj x y) :
    ((ttOneOpt Δ k).degree x = 1 ∧ (ttOneOpt Δ k).degree y = Δ) ∨
      ((ttOneOpt Δ k).degree x = Δ ∧ (ttOneOpt Δ k).degree y = 1) ∨
      ((ttOneOpt Δ k).degree x = 2 ∧ (ttOneOpt Δ k).degree y = Δ) ∨
      ((ttOneOpt Δ k).degree x = Δ ∧ (ttOneOpt Δ k).degree y = 2) := by
  have heven_deg : ∀ i : Fin (2 * k + 1), i.1 % 2 = 0 →
      (ttOneOpt Δ k).degree (.inl i) = 1 ∨ (ttOneOpt Δ k).degree (.inl i) = 2 := by
    intro i hev
    by_cases hi0 : i.1 = 0
    · exact Or.inl ((congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hi0)).trans
        (degree_ttOneOpt_inl_zero hk Δ))
    · by_cases hik : i.1 = 2 * k
      · exact Or.inl ((congrArg (fun j ↦ (ttOneOpt Δ k).degree (.inl j)) (Fin.ext hik)).trans
          (degree_ttOneOpt_inl_last hk Δ))
      · exact Or.inr (degree_ttOneOpt_inl_even_internal Δ k i (by omega) (by omega) hev)
  rcases x with i | p <;> rcases y with j | q
  · rw [ttOneOpt_adj_inl_inl, pathGraph_adj] at hxy
    have hi_lt := i.2
    have hj_lt := j.2
    by_cases hi_odd : i.1 % 2 = 1
    · have hj_even : j.1 % 2 = 0 := by omega
      have hdi := degree_ttOneOpt_inl_odd (Δ := Δ) (by omega) k i hi_odd
      rcases heven_deg j hj_even with hdj | hdj
      · exact Or.inr (Or.inl ⟨hdi, hdj⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hdi, hdj⟩))
    · have hi_even : i.1 % 2 = 0 := by omega
      have hj_odd : j.1 % 2 = 1 := by omega
      have hdj := degree_ttOneOpt_inl_odd (Δ := Δ) (by omega) k j hj_odd
      rcases heven_deg i hi_even with hdi | hdi
      · exact Or.inl ⟨hdi, hdj⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hdi, hdj⟩))
  · have hodd_i : i.1 % 2 = 1 := by
      change i.1 = 2 * q.1.1 + 1 at hxy
      omega
    exact Or.inr (Or.inl ⟨degree_ttOneOpt_inl_odd (by omega) k i hodd_i,
      degree_ttOneOpt_inr Δ k q⟩)
  · have hodd_j : j.1 % 2 = 1 := by
      change j.1 = 2 * p.1.1 + 1 at hxy
      omega
    exact Or.inl ⟨degree_ttOneOpt_inr Δ k p,
      degree_ttOneOpt_inl_odd (by omega) k j hodd_j⟩
  · exact False.elim hxy

/-- Forward part of Lemma `\label{lem:TT1opt}`: `treePenalty Δ (ttOneOpt Δ k) = 0` for `4 ≤ Δ`
and `1 ≤ k`. -/
theorem treePenalty_ttOneOpt {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) :
    treePenalty Δ (ttOneOpt Δ k) = 0 := by
  have hmax := maxDegree_ttOneOpt hΔ hk
  have hcard := card_ttOneOpt (by omega : 2 ≤ Δ) k
  have hΔk : 1 ≤ Δ * k := Nat.mul_pos (by omega) (by omega)
  have hnt : Nontrivial (TtOneOptVert Δ k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsupp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
      ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) →
        (ttOneOpt Δ k).edgeDegreePairCount i j = 0 := by
    intro i _ j hj h1 h2
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    rw [edgeDegreePairCount_eq_zero_iff]
    rintro x y hxy ⟨hx, hy⟩
    rcases ttOneOpt_adj_degree_cases hΔ hk hxy with
      ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;> omega
  have hsig :
      (ttOneOpt Δ k).sigmaIndex =
        (Fintype.card (TtOneOptVert Δ k) : ℝ) * sigmaDualLambda Δ +
          ((Fintype.card (TtOneOptVert Δ k) : ℝ) - 1) * sigmaDualMu Δ :=
    (sigmaIndex_eq_dual_iff_of_isTree hΔ (isTree_ttOneOpt Δ k) hmax.le).mpr hsupp
  rw [sigmaIndex_eq_dual_sub_treePenalty (isTree_ttOneOpt Δ k) hmax.le] at hsig
  linarith

/-- Exact $\sigma$-irregularity index of `ttOneOpt Δ k` for `4 ≤ Δ` and `1 ≤ k`. -/
theorem sigmaIndex_ttOneOpt {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) :
    (ttOneOpt Δ k).sigmaIndex =
      ((Δ * k + 1 : ℕ) : ℝ) * sigmaDualLambda Δ + ((Δ * k : ℕ) : ℝ) * sigmaDualMu Δ := by
  have hmax := maxDegree_ttOneOpt hΔ hk
  have hcard := card_ttOneOpt (by omega : 2 ≤ Δ) k
  have hΔk : 1 ≤ Δ * k := Nat.mul_pos (by omega) (by omega)
  have hnt : Nontrivial (TtOneOptVert Δ k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [sigmaIndex_eq_dual_sub_treePenalty (isTree_ttOneOpt Δ k) hmax.le,
    treePenalty_ttOneOpt hΔ hk, hcard]
  push_cast
  ring

/-- `ttOneOpt Δ k` (`4 ≤ Δ`, `1 ≤ k`) is a caterpillar. -/
theorem isCaterpillar_ttOneOpt {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) :
    (ttOneOpt Δ k).IsCaterpillar := by
  rw [isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet]
  refine ⟨isTree_ttOneOpt Δ k, ?_⟩
  have hnonleaf_iff : ∀ x : TtOneOptVert Δ k,
      x ∈ (ttOneOpt Δ k).leafSetᶜ ↔
        ∃ i : Fin (2 * k + 1), x = .inl i ∧ 0 < i.1 ∧ i.1 < 2 * k := by
    intro x
    rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]
    rcases x with i | p
    · have hi_lt := i.2
      constructor
      · intro hne
        refine ⟨i, rfl, ?_, ?_⟩
        · by_contra h0
          have hi_zero : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          exact hne (hi_zero ▸ degree_ttOneOpt_inl_zero hk Δ)
        · by_contra h2k
          have hi_last : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
          exact hne (hi_last ▸ degree_ttOneOpt_inl_last hk Δ)
      · rintro ⟨j, hxj, hj0, hjk⟩
        rcases Sum.inl.inj hxj with rfl
        by_cases hodd : i.1 % 2 = 1
        · rw [degree_ttOneOpt_inl_odd (by omega) k i hodd]
          omega
        · rw [degree_ttOneOpt_inl_even_internal Δ k i hj0 hjk (by omega)]
          omega
    · simp [degree_ttOneOpt_inr]
  let emb : Fin (2 * k - 1) ↪ TtOneOptVert Δ k :=
    ⟨fun m ↦ .inl ⟨m.1 + 1, by have := m.2; omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (Sum.inl.inj h)
      dsimp at this
      omega)⟩
  have hrange : Set.range emb = (ttOneOpt Δ k).leafSetᶜ := by
    ext x
    rw [Set.mem_range, hnonleaf_iff]
    constructor
    · rintro ⟨m, rfl⟩
      have hm_lt := m.2
      refine ⟨⟨m.1 + 1, by omega⟩, rfl, ?_, ?_⟩ <;> dsimp <;> omega
    · rintro ⟨i, rfl, hi0, hik⟩
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      change (Sum.inl ⟨(i.1 - 1) + 1, _⟩ : TtOneOptVert Δ k) = .inl i
      congr 1
      ext
      dsimp
      omega
  have hncard : (ttOneOpt Δ k).leafSetᶜ.ncard = 2 * k - 1 := by
    rw [← hrange, Set.ncard_range_of_injective emb.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hncard]
  let toPath : ((ttOneOpt Δ k).leafSetᶜ : Set (TtOneOptVert Δ k)) → Fin (2 * k - 1) :=
    fun x ↦ match h : x.1 with
      | .inl i => ⟨i.1 - 1, by
          have hx : Sum.inl i ∈ (ttOneOpt Δ k).leafSetᶜ := h ▸ x.2
          rcases (hnonleaf_iff (.inl i)).mp hx with ⟨j, hj, hj0, hjk⟩
          have hij := congrArg Fin.val (Sum.inl.inj hj)
          omega⟩
      | .inr p => False.elim (by
          have hx : Sum.inr p ∈ (ttOneOpt Δ k).leafSetᶜ := h ▸ x.2
          rcases (hnonleaf_iff (.inr p)).mp hx with ⟨_, h', _, _⟩
          cases h')
  let fromPath : Fin (2 * k - 1) → ((ttOneOpt Δ k).leafSetᶜ : Set (TtOneOptVert Δ k)) :=
    fun m ↦
      have hm_lt : m.1 < 2 * k - 1 := m.2
      ⟨.inl ⟨m.1 + 1, by omega⟩, (hnonleaf_iff _).mpr
        ⟨⟨m.1 + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩⟩
  refine ⟨{
    toFun := toPath
    invFun := fromPath
    left_inv := fun x ↦ by
      rcases x with ⟨i | p, hx⟩
      · rcases (hnonleaf_iff (.inl i)).mp hx with ⟨j, hj, hj0, hjk⟩
        have hij := congrArg Fin.val (Sum.inl.inj hj)
        ext
        change (Sum.inl ⟨(i.1 - 1) + 1, _⟩ : TtOneOptVert Δ k) = .inl i
        congr 1
        ext
        dsimp
        omega
      · rcases (hnonleaf_iff (.inr p)).mp hx with ⟨_, h, _, _⟩
        cases h
    right_inv := fun m ↦ by
      have hm_lt := m.2
      ext
      dsimp [toPath, fromPath]
    map_rel_iff' := by
      intro x y
      rcases x with ⟨ix | px, hx⟩ <;> rcases y with ⟨iy | py, hy⟩
      · rcases (hnonleaf_iff (.inl ix)).mp hx with ⟨jx, hjx, hjx0, hjxk⟩
        rcases (hnonleaf_iff (.inl iy)).mp hy with ⟨jy, hjy, hjy0, hjyk⟩
        have hix := congrArg Fin.val (Sum.inl.inj hjx)
        have hiy := congrArg Fin.val (Sum.inl.inj hjy)
        change (pathGraph (2 * k - 1)).Adj _ _ ↔ (ttOneOpt Δ k).Adj (.inl ix) (.inl iy)
        rw [ttOneOpt_adj_inl_inl, pathGraph_adj, pathGraph_adj]
        simp only [Equiv.coe_fn_mk, toPath]
        omega
      · rcases (hnonleaf_iff (.inr py)).mp hy with ⟨_, h, _, _⟩
        cases h
      · rcases (hnonleaf_iff (.inr px)).mp hx with ⟨_, h, _, _⟩
        cases h
      · rcases (hnonleaf_iff (.inr px)).mp hx with ⟨_, h, _, _⟩
        cases h
  }⟩

end TtOneOptConstruction

/-! ### 2. Penalty-Zero Parameter Characterization and `σ`-Maximization for `n = Δk + 1` -/

section PenaltyZeroCharacterization

/-- Support and parameter characterization of `treePenalty Δ T = 0` for `4 ≤ Δ`, `1 ≤ k`,
`Fintype.card V = Δ * k + 1`, and `T.maxDegree = Δ`. -/
theorem treePenalty_eq_zero_iff_support {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = 0 ↔
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → T.edgeDegreePairCount i j = 0) ∧
      T.edgeDegreePairCount 1 Δ = k * (Δ - 2) + 2 ∧
      T.edgeDegreePairCount 2 Δ = 2 * k - 2 ∧
      T.degreeCount 1 = k * (Δ - 2) + 2 ∧
      T.degreeCount 2 = k - 1 ∧
      T.degreeCount Δ = k ∧
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ Δ → T.degreeCount i = 0) := by
  have hΔk : 1 ≤ Δ * k := Nat.mul_pos (by omega) (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hpen
    have hsig :
        T.sigmaIndex =
          (Fintype.card V : ℝ) * sigmaDualLambda Δ +
            ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ := by
      rw [sigmaIndex_eq_dual_sub_treePenalty hT hmax.le, hpen, sub_zero]
    have hsupp := (sigmaIndex_eq_dual_iff_of_isTree hΔ hT hmax.le).mp hsig
    have hopt := (sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree hΔ hT hmax.le).mp
      (hsig.trans (sigmaPairObjective_optimalEdgePairLP hΔ (Fintype.card V)).symm)
    have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1Δ_real : (T.edgeDegreePairCount 1 Δ : ℝ) = ((k * (Δ - 2) + 2 : ℕ) : ℝ) := by
      have h1 := hopt 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [optimalEdgePairLP_one_delta, optimalOneDeltaCount_def, hcard] at h1
      have hcast : ((k * (Δ - 2) + 2 : ℕ) : ℝ) =
          (((Δ : ℝ) - 2) * ((Δ * k + 1 : ℕ) : ℝ) + ((Δ : ℝ) + 2)) / (Δ : ℝ) := by
        have hsub : ((Δ - 2 : ℕ) : ℝ) = (Δ : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ Δ), Nat.cast_two]
        push_cast
        rw [hsub]
        field_simp
        ring
      exact h1.trans hcast.symm
    have h2Δ_real : (T.edgeDegreePairCount 2 Δ : ℝ) = ((2 * k - 2 : ℕ) : ℝ) := by
      have h2 := hopt 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [optimalEdgePairLP_two_delta, optimalTwoDeltaCount_def, hcard] at h2
      have hcast : ((2 * k - 2 : ℕ) : ℝ) =
          2 * (((Δ * k + 1 : ℕ) : ℝ) - (Δ : ℝ) - 1) / (Δ : ℝ) := by
        have hsub : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]
          push_cast
          ring
        push_cast
        rw [hsub]
        field_simp
        ring
      exact h2.trans hcast.symm
    have hm1 : T.edgeDegreePairCount 1 Δ = k * (Δ - 2) + 2 := Nat.cast_injective h1Δ_real
    have hm2 : T.edgeDegreePairCount 2 Δ = 2 * k - 2 := Nat.cast_injective h2Δ_real
    have hn1 : T.degreeCount 1 = k * (Δ - 2) + 2 := by
      have hcard3 : 3 ≤ Fintype.card V := by
        have : 4 ≤ Δ * k := Nat.mul_le_mul hΔ hk
        omega
      have hrow := tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount
        (T := T) hT hcard3 (by omega : 1 ≤ Δ) hmax.le
      rw [← hrow, ← hm1]
      refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) ?_
      intro j hj hne
      have hj' := Finset.mem_Ioc.mp hj
      exact hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j
        (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩) (fun h ↦ hne h.2) (fun h ↦ by omega)
    have hn2 : T.degreeCount 2 = k - 1 := by
      have hrow := tree_edgeDegreePairCount_split_eq_mul_degreeCount (T := T) hmax.le
        (by omega : 1 ≤ 2) (by omega : 2 ≤ Δ)
      have h12 : T.edgeDegreePairCount 1 2 = 0 :=
        hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 2
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun h ↦ by omega) (fun h ↦ by omega)
      have h22 : T.edgeDegreePairCount 2 2 = 0 :=
        hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 2
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (fun h ↦ by omega) (fun h ↦ by omega)
      have hIco : Finset.Ico 1 2 = {1} := by decide
      have hIoc : ∑ j ∈ Finset.Ioc 2 Δ, T.edgeDegreePairCount 2 j = T.edgeDegreePairCount 2 Δ := by
        refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) ?_
        intro j hj hne
        have hj' := Finset.mem_Ioc.mp hj
        exact hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j
          (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩) (fun h ↦ by omega) (fun h ↦ hne h.2)
      rw [hIco, Finset.sum_singleton, h12, h22, hIoc, hm2, mul_zero, zero_add, zero_add] at hrow
      omega
    have hnΔ : T.degreeCount Δ = k := by
      have hrow := tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount
        (T := T) (by omega : 1 ≤ Δ) hmax.le
      have hΔΔ : T.edgeDegreePairCount Δ Δ = 0 :=
        hsupp Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) Δ
          (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (fun h ↦ by omega) (fun h ↦ by omega)
      have hsum_top :
          (∑ j ∈ Finset.Ico 1 Δ, T.edgeDegreePairCount j Δ) =
            T.edgeDegreePairCount 1 Δ + T.edgeDegreePairCount 2 Δ := by
        have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 Δ := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
        intro j hj hnj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnj
        have hj' := Finset.mem_Ico.mp hj
        exact hsupp j (Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩) Δ
          (Finset.mem_Icc.mpr ⟨hj'.2.le, le_rfl⟩)
          (fun h ↦ hnj.1 h.1) (fun h ↦ hnj.2 h.1)
      rw [hsum_top, hΔΔ, hm1, hm2, mul_zero, add_zero] at hrow
      have hΔ2 : k * (Δ - 2) + 2 * k = Δ * k := by
        calc k * (Δ - 2) + 2 * k = (Δ - 2) * k + 2 * k := by ring
          _ = (Δ - 2 + 2) * k := by rw [← Nat.add_mul]
          _ = Δ * k := by rw [Nat.sub_add_cancel (by omega : 2 ≤ Δ)]
      have hmul : k * (Δ - 2) + 2 + (2 * k - 2) = Δ * k := by omega
      rw [hmul] at hrow
      exact Nat.mul_left_cancel (by omega : 0 < Δ) hrow.symm
    have hn_other : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ Δ → T.degreeCount i = 0 := by
      intro i hi1 hi2 hiΔ
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact degreeCount_eq_zero_of_lt_one_of_isTree hT
      · by_cases hi_gt : Δ < i
        · exact T.degreeCount_eq_zero_of_maxDegree_lt (hmax.symm ▸ hi_gt)
        · have hi3 : 3 ≤ i := by omega
          have hi_lt : i < Δ := by omega
          have hrow := tree_edgeDegreePairCount_split_eq_mul_degreeCount (T := T) hmax.le
            (by omega : 1 ≤ i) hi_lt.le
          have h1 : ∑ j ∈ Finset.Ico 1 i, T.edgeDegreePairCount j i = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj' := Finset.mem_Ico.mp hj
            exact hsupp j (Finset.mem_Icc.mpr ⟨hj'.1, (hj'.2.trans hi_lt).le⟩) i
              (Finset.mem_Icc.mpr ⟨hj'.2.le, hi_lt.le⟩)
              (fun h ↦ hi_lt.ne h.2) (fun h ↦ hi_lt.ne h.2)
          have h2 : T.edgeDegreePairCount i i = 0 :=
            hsupp i (Finset.mem_Icc.mpr ⟨by omega, hi_lt.le⟩) i
              (Finset.mem_Icc.mpr ⟨le_rfl, hi_lt.le⟩) (fun h ↦ by omega) (fun h ↦ by omega)
          have h3 : ∑ j ∈ Finset.Ioc i Δ, T.edgeDegreePairCount i j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj' := Finset.mem_Ioc.mp hj
            exact hsupp i (Finset.mem_Icc.mpr ⟨by omega, hi_lt.le⟩) j
              (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩) (fun h ↦ by omega) (fun h ↦ by omega)
          rw [h1, h2, h3, mul_zero, add_zero, add_zero] at hrow
          exact (Nat.mul_eq_zero.mp hrow.symm).resolve_left (by omega)
    exact ⟨hsupp, hm1, hm2, hn1, hn2, hnΔ, hn_other⟩
  · rintro ⟨hsupp, _, _, _, _, _, _⟩
    have hsig := (sigmaIndex_eq_dual_iff_of_isTree hΔ hT hmax.le).mpr hsupp
    rw [sigmaIndex_eq_dual_sub_treePenalty hT hmax.le] at hsig
    linarith

/-- Local degree and adjacency structure of any tree `T` with `treePenalty Δ T = 0` (`4 ≤ Δ`):
every vertex has degree `1`, `2`, or `Δ`; every edge joins a vertex of degree `1` or `2` to a
vertex of degree `Δ`; and every non-leaf vertex has degree `2` or `Δ`. -/
theorem treePenalty_eq_zero_degree_structure {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ)
    (hpen : treePenalty Δ T = 0) :
    (∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = Δ) ∧
      (∀ u v : V, T.Adj u v →
        ((T.degree u = 1 ∨ T.degree u = 2) ∧ T.degree v = Δ) ∨
          (T.degree u = Δ ∧ (T.degree v = 1 ∨ T.degree v = 2))) ∧
      (∀ v : V, T.IsNonLeaf v ↔ T.degree v = 2 ∨ T.degree v = Δ) := by
  have ⟨hsupp, _, _, _, _, _, hn_other⟩ :=
    (treePenalty_eq_zero_iff_support hΔ hk hT hcard hmax).mp hpen
  have hdeg : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = Δ := by
    intro v
    by_contra hnot
    push Not at hnot
    have hpos : 0 < T.degreeCount (T.degree v) :=
      (T.degreeCount_pos_iff_mem_degreeSet (T.degree v)).mpr
        ((T.mem_degreeSet_iff (T.degree v)).mpr ⟨v, rfl⟩)
    have hzero := hn_other (T.degree v) hnot.1 hnot.2.1 hnot.2.2
    omega
  have hadj : ∀ u v : V, T.Adj u v →
      ((T.degree u = 1 ∨ T.degree u = 2) ∧ T.degree v = Δ) ∨
        (T.degree u = Δ ∧ (T.degree v = 1 ∨ T.degree v = 2)) := by
    intro u v huv
    have hdu := hdeg u
    have hdv := hdeg v
    have hno : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ Δ → ¬ (a = 1 ∧ b = Δ) → ¬ (a = 2 ∧ b = Δ) →
        ¬ (T.degree u = a ∧ T.degree v = b) := by
      intro a b ha hab hb h1 h2
      have hc := hsupp a (Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩) b
        (Finset.mem_Icc.mpr ⟨hab, hb⟩) h1 h2
      exact (T.edgeDegreePairCount_eq_zero_iff a b).mp hc u v huv
    rcases hdu with hu1 | hu2 | huΔ <;> rcases hdv with hv1 | hv2 | hvΔ
    · exact False.elim (hno 1 1 le_rfl le_rfl (by omega) (by omega) (by omega) ⟨hu1, hv1⟩)
    · exact False.elim (hno 1 2 le_rfl (by omega) (by omega) (by omega) (by omega) ⟨hu1, hv2⟩)
    · exact Or.inl ⟨Or.inl hu1, hvΔ⟩
    · have hc := hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 2
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega)
      exact False.elim ((T.edgeDegreePairCount_eq_zero_iff 1 2).mp hc v u huv.symm ⟨hv1, hu2⟩)
    · exact False.elim (hno 2 2 (by omega) le_rfl (by omega) (by omega) (by omega) ⟨hu2, hv2⟩)
    · exact Or.inl ⟨Or.inr hu2, hvΔ⟩
    · exact Or.inr ⟨huΔ, Or.inl hv1⟩
    · exact Or.inr ⟨huΔ, Or.inr hv2⟩
    · exact False.elim (hno Δ Δ (by omega) le_rfl le_rfl (by omega) (by omega) ⟨huΔ, hvΔ⟩)
  have hnl : ∀ v : V, T.IsNonLeaf v ↔ T.degree v = 2 ∨ T.degree v = Δ := by
    intro v
    rw [isNonLeaf_iff_two_le_degree]
    rcases hdeg v with h1 | h2 | hΔ' <;> omega
  exact ⟨hdeg, hadj, hnl⟩

/-- Sharp $\sigma$-irregularity upper bound for finite trees of order `n = Δ * k + 1` (`4 ≤ Δ`,
`1 ≤ k`): `T.sigmaIndex ≤ (ttOneOpt Δ k).sigmaIndex`. -/
theorem sigmaIndex_le_ttOneOpt_of_card_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex ≤ (ttOneOpt Δ k).sigmaIndex := by
  have hΔk : 1 ≤ Δ * k := Nat.mul_pos (by omega) (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdual :
      ((ttOneOpt Δ k).sigmaIndex) =
        (Fintype.card V : ℝ) * sigmaDualLambda Δ +
          ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ := by
    rw [sigmaIndex_ttOneOpt hΔ hk, hcard]
    push_cast
    ring
  rw [hdual]
  exact sigmaIndex_le_dual_of_isTree hΔ hT hmax.le

/-- Equality in `sigmaIndex_le_ttOneOpt_of_card_eq` holds if and only if `treePenalty Δ T = 0`. -/
theorem sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 1 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * k + 1) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex = (ttOneOpt Δ k).sigmaIndex ↔ treePenalty Δ T = 0 := by
  have hΔk : 1 ≤ Δ * k := Nat.mul_pos (by omega) (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdual :
      ((ttOneOpt Δ k).sigmaIndex) =
        (Fintype.card V : ℝ) * sigmaDualLambda Δ +
          ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ := by
    rw [sigmaIndex_ttOneOpt hΔ hk, hcard]
    push_cast
    ring
  rw [hdual, sigmaIndex_eq_dual_sub_treePenalty hT hmax.le]
  constructor <;> intro h <;> linarith

end PenaltyZeroCharacterization

end Papers.arxiv_2602_14241
