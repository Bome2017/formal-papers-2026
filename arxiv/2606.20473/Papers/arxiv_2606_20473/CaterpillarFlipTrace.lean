module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.ColoredBraidGroupoid
public import Papers.arxiv_2606_20473.FlipGroupoid
public import Papers.arxiv_2606_20473.RationalRepresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Caterpillar Triangulations, Permutations, and Global Quad Traces

Formalization of the standard caterpillar base triangulations (`stdBaseStrictTriangulation`,
`stdBaseFlipTriangulation`), coloring permutation action (`coloringPerm`, `permFlipFunctor`,
`baseFlipTriangulation`), and global quad traces (`GlobalQuadTrace`, `commute_disjoint_quad_traces`)
supporting Section 2.1 (`main-en.tex` L256--305, Theorem 2.1) of `arXiv:2606.20473`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry

/-! ### 1. Standard Caterpillar Base Triangulations -/

/-- Spine vertex chain $v_0, \dots, v_n$ in `Fin (n + 3)`: $v_k = k + 3$ for $0 \le k < n$, and
$v_n = 2$ (closing onto the third outer boundary vertex `2`). -/
@[expose] def vChain (n : ℕ) (k : Fin (n + 1)) : Fin (n + 3) :=
  if h : k.1 < n then ⟨k.1 + 3, by omega⟩ else ⟨2, by omega⟩

theorem vChain_def (n : ℕ) (k : Fin (n + 1)) :
    vChain n k = if h : k.1 < n then ⟨k.1 + 3, by omega⟩ else ⟨2, by omega⟩ := rfl

theorem vChain_injective (n : ℕ) : Function.Injective (vChain n) := by
  intro a b hab
  unfold vChain at hab
  split_ifs at hab with ha hb hb
  · simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)
  · simp only [Fin.ext_iff] at hab; omega
  · simp only [Fin.ext_iff] at hab; omega
  · exact Fin.ext (by omega)

private lemma val_zero_fin3 (n : ℕ) : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl

private lemma val_one_fin3 (n : ℕ) : ((1 : Fin (n + 3)) : ℕ) = 1 := by
  change 1 % (n + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem zero_ne_one_fin (n : ℕ) : (0 : Fin (n + 3)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_one_fin3] at hv
  simp at hv

theorem fin_castSucc_ne_succ {n : ℕ} (j : Fin n) : j.castSucc ≠ j.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

theorem vChain_ne_zero (n : ℕ) (k : Fin (n + 1)) : vChain n k ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  unfold vChain at hv
  split_ifs at hv <;> simp at hv

theorem vChain_ne_one (n : ℕ) (k : Fin (n + 1)) : vChain n k ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_one_fin3] at hv
  unfold vChain at hv
  split_ifs at hv <;> simp at hv

private lemma val_vChain (n : ℕ) (k : Fin (n + 1)) :
    (vChain n k).1 = if k.1 < n then k.1 + 3 else 2 := by
  unfold vChain; split_ifs <;> rfl

theorem vChain_eq_two_iff (n : ℕ) (k : Fin (n + 1)) :
    vChain n k = ⟨2, by omega⟩ ↔ k = Fin.last n := by
  unfold vChain
  split_ifs with hk
  · simp only [Fin.ext_iff, Fin.val_last]; omega
  · simp only [true_iff, Fin.ext_iff, Fin.val_last]; omega

theorem vChain_last (n : ℕ) : vChain n (Fin.last n) = ⟨2, by omega⟩ :=
  (vChain_eq_two_iff n (Fin.last n)).mpr rfl

theorem vChain_castSucc (n : ℕ) (j : Fin n) :
    vChain n j.castSucc = ⟨j.1 + 3, by omega⟩ := by
  unfold vChain
  simp [j.2]

/-- Index type for the $2n + 1$ interior triangles of `stdBaseStrictTriangulation n`. -/
abbrev StdTriIdx (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n

/-- Index type for the $3n + 3$ edges of `stdBaseStrictTriangulation n`. -/
abbrev StdEdgeIdx (n : ℕ) := Unit ⊕ Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n

/-- Indexing of the $2n + 1$ interior triangles of the standard caterpillar triangulation on
`Fin (n + 3)`. -/
@[expose] def stdBaseTriAt (n : ℕ) : StdTriIdx n → OrientedTriangle (Fin (n + 3))
  | .inl () =>
      OrientedTriangle.mk 0 1 (vChain n 0)
        (zero_ne_one_fin n) (vChain_ne_one n 0).symm (vChain_ne_zero n 0)
  | .inr (.inl j) =>
      OrientedTriangle.mk 0 (vChain n j.castSucc) (vChain n j.succ)
        (vChain_ne_zero n _).symm
        ((vChain_injective n).ne (fin_castSucc_ne_succ j))
        (vChain_ne_zero n _)
  | .inr (.inr j) =>
      OrientedTriangle.mk 1 (vChain n j.succ) (vChain n j.castSucc)
        (vChain_ne_one n _).symm
        ((vChain_injective n).ne (fin_castSucc_ne_succ j).symm)
        (vChain_ne_one n _)

theorem stdBaseTriAt_inl (n : ℕ) :
    stdBaseTriAt n (.inl ()) =
      OrientedTriangle.mk 0 1 (vChain n 0)
        (zero_ne_one_fin n) (vChain_ne_one n 0).symm (vChain_ne_zero n 0) := rfl

theorem stdBaseTriAt_inr_inl (n : ℕ) (j : Fin n) :
    stdBaseTriAt n (.inr (.inl j)) =
      OrientedTriangle.mk 0 (vChain n j.castSucc) (vChain n j.succ)
        (vChain_ne_zero n _).symm
        ((vChain_injective n).ne (fin_castSucc_ne_succ j))
        (vChain_ne_zero n _) := rfl

theorem stdBaseTriAt_inr_inr (n : ℕ) (j : Fin n) :
    stdBaseTriAt n (.inr (.inr j)) =
      OrientedTriangle.mk 1 (vChain n j.succ) (vChain n j.castSucc)
        (vChain_ne_one n _).symm
        ((vChain_injective n).ne (fin_castSucc_ne_succ j).symm)
        (vChain_ne_one n _) := rfl

theorem stdBaseTriAt_injective (n : ℕ) : Function.Injective (stdBaseTriAt n) := by
  have h01 := zero_ne_one_fin n
  intro x y hxy
  rcases x with ⟨⟩ | j₁ | j₁ <;> rcases y with ⟨⟩ | j₂ | j₂
  · rfl
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact vChain_ne_one n _ h.symm
    · exact vChain_ne_zero n _ h.symm
    · exact vChain_ne_zero n _ h.symm
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h01 h
    · exact vChain_ne_zero n _ h.symm
    · exact vChain_ne_zero n _ h.symm
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact vChain_ne_one n _ h
    · exact h01 h
    · exact vChain_ne_zero n _ h
  · dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.castSucc_injective n (vChain_injective n h))
    · exact absurd h.symm (vChain_ne_zero n _)
    · exact absurd h.symm (vChain_ne_zero n _)
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h01 h
    · exact vChain_ne_zero n _ h.symm
    · exact vChain_ne_zero n _ h.symm
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact h01 h.symm
    · exact vChain_ne_zero n _ h
    · exact vChain_ne_zero n _ h
  · exfalso
    dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact h01 h.symm
    · exact vChain_ne_zero n _ h
    · exact vChain_ne_zero n _ h
  · dsimp only [stdBaseTriAt] at hxy; rw [orientedTriangle_mk_eq_mk_iff] at hxy
    rcases hxy with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.succ_injective n (vChain_injective n h))
    · exact absurd h.symm (vChain_ne_one n _)
    · exact absurd h.symm (vChain_ne_one n _)

/-- Indexing of the $3n + 3$ undirected edges of the standard caterpillar triangulation on
`Fin (n + 3)`. -/
@[expose] def stdBaseEdgeAt (n : ℕ) : StdEdgeIdx n → Sym2 (Fin (n + 3))
  | .inl () => s(0, 1)
  | .inr (.inl k) => s(0, vChain n k)
  | .inr (.inr (.inl k)) => s(1, vChain n k)
  | .inr (.inr (.inr j)) => s(vChain n j.castSucc, vChain n j.succ)

theorem stdBaseEdgeAt_inl (n : ℕ) : stdBaseEdgeAt n (.inl ()) = s(0, 1) := rfl
theorem stdBaseEdgeAt_inr_inl (n : ℕ) (k : Fin (n + 1)) :
    stdBaseEdgeAt n (.inr (.inl k)) = s(0, vChain n k) := rfl
theorem stdBaseEdgeAt_inr_inr_inl (n : ℕ) (k : Fin (n + 1)) :
    stdBaseEdgeAt n (.inr (.inr (.inl k))) = s(1, vChain n k) := rfl
theorem stdBaseEdgeAt_inr_inr_inr (n : ℕ) (j : Fin n) :
    stdBaseEdgeAt n (.inr (.inr (.inr j))) = s(vChain n j.castSucc, vChain n j.succ) := rfl

theorem stdBaseEdgeAt_injective (n : ℕ) : Function.Injective (stdBaseEdgeAt n) := by
  have h0 := val_zero_fin3 n
  have h1 := val_one_fin3 n
  have hv : ∀ k : Fin (n + 1),
      (k.1 < n ∧ (vChain n k).1 = k.1 + 3) ∨ (k.1 = n ∧ (vChain n k).1 = 2) := fun k ↦ by
    by_cases hk : k.1 < n
    · exact Or.inl ⟨hk, by rw [val_vChain, ite_eq_left hk]⟩
    · exact Or.inr ⟨by omega, by rw [val_vChain, ite_eq_right hk]⟩
  intro x y hxy
  rcases x with ⟨⟩ | k₁ | k₁ | j₁ <;> rcases y with ⟨⟩ | k₂ | k₂ | j₂
  · rfl
  all_goals
    dsimp only [stdBaseEdgeAt] at hxy
    rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff] at hxy
    repeat rw [h0] at hxy
    repeat rw [h1] at hxy
  · exfalso; have := hv k₂; omega
  · exfalso; have := hv k₂; omega
  · exfalso; have := hv j₂.castSucc; have := hv j₂.succ; omega
  · exfalso; have := hv k₁; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by have := hv k₁; have := hv k₂; omega))
  · exfalso; have := hv k₁; have := hv k₂; omega
  · exfalso; have := hv k₁; have := hv j₂.castSucc; have := hv j₂.succ; omega
  · exfalso; have := hv k₁; omega
  · exfalso; have := hv k₁; have := hv k₂; omega
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (Fin.ext (by have := hv k₁; have := hv k₂; omega))
  · exfalso; have := hv k₁; have := hv j₂.castSucc; have := hv j₂.succ; omega
  · exfalso; have := hv j₁.castSucc; have := hv j₁.succ; omega
  · exfalso; have := hv j₁.castSucc; have := hv j₁.succ; have := hv k₂; omega
  · exfalso; have := hv j₁.castSucc; have := hv j₁.succ; have := hv k₂; omega
  · refine congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext ?_)
    have h1c := hv j₁.castSucc; have h1s := hv j₁.succ
    have h2c := hv j₂.castSucc; have h2s := hv j₂.succ
    rw [Fin.val_castSucc] at h1c h2c
    rw [Fin.val_succ] at h1s h2s
    omega

private lemma card_filter_map_univ_one {α β : Type*} [Fintype α]
    (f : α ↪ β) (p : β → Prop) [DecidablePred p] (a₀ : α) (hiff : ∀ a, p (f.toFun a) ↔ a = a₀) :
    ((Finset.univ.map f).filter p).card = 1 := by
  classical
  rw [Finset.filter_map, Finset.card_map]
  have heq : Finset.univ.filter (p ∘ f) = {a₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Function.Embedding.toFun_eq_coe, Finset.mem_singleton] at hiff ⊢
    exact hiff a
  rw [heq, Finset.card_singleton]

private lemma card_filter_map_univ_zero {α β : Type*} [Fintype α]
    (f : α ↪ β) (p : β → Prop) [DecidablePred p] (h : ∀ a, ¬p (f.toFun a)) :
    ((Finset.univ.map f).filter p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  exact h a

private lemma stdOuter_zero (n : ℕ) : stdOuter n 0 = 0 := rfl

private lemma stdOuter_one (n : ℕ) : stdOuter n 1 = 1 :=
  Fin.ext (val_one_fin3 n).symm

private lemma stdOuter_two (n : ℕ) : stdOuter n 2 = ⟨2, by omega⟩ := rfl

private lemma stdOuter_mem_edges_iff (n : ℕ) (e : Sym2 (Fin (n + 3))) :
    e ∈ (OrientedTriangle.ofVec (stdOuter n) (stdOuter_injective n)).edges ↔
      e = s(0, 1) ∨ e = s(1, ⟨2, by omega⟩) ∨ e = s(⟨2, by omega⟩, 0) := by
  have h0 := stdOuter_zero n
  have h1 := stdOuter_one n
  have h2 := stdOuter_two n
  rcases e with ⟨u, v⟩
  rw [OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_ofVec,
    OrientedTriangle.hasDirectedEdge_ofVec]
  constructor
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (by rw [h0]; change s(0, stdOuter n 1) = _; rw [h1])
      · exact Or.inr (Or.inl (by rw [h1]; change s(1, stdOuter n 2) = _; rw [h2]))
      · exact Or.inr (Or.inr (by rw [h2]; change s(_, stdOuter n 0) = _; rw [h0]))
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (by rw [h0]; change s(stdOuter n 1, 0) = _; rw [h1, Sym2.eq_swap])
      · exact Or.inr (Or.inl (by rw [h1]; change s(stdOuter n 2, 1) = _; rw [h2, Sym2.eq_swap]))
      · exact Or.inr (Or.inr (by rw [h2]; change s(stdOuter n 0, _) = _; rw [h0, Sym2.eq_swap]))
  · rintro (heq | heq | heq) <;> rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨0, h0, h1⟩
    · exact Or.inr ⟨0, h0, h1⟩
    · exact Or.inl ⟨1, h1, h2⟩
    · exact Or.inr ⟨1, h1, h2⟩
    · exact Or.inl ⟨2, h2, h0⟩
    · exact Or.inr ⟨2, h2, h0⟩

private lemma hasDirEdge_stdBaseTriAt_iff (n : ℕ) (a : StdTriIdx n) (x y : Fin (n + 3)) :
    (stdBaseTriAt n a).hasDirectedEdge x y ↔
      match a with
      | .inl () =>
          (x.1 = 0 ∧ y.1 = 1) ∨
          (x.1 = 1 ∧ ((0 < n ∧ y.1 = 3) ∨ (n = 0 ∧ y.1 = 2))) ∨
          (((0 < n ∧ x.1 = 3) ∨ (n = 0 ∧ x.1 = 2)) ∧ y.1 = 0)
      | .inr (.inl j) =>
          (x.1 = 0 ∧ y.1 = j.1 + 3) ∨
          (x.1 = j.1 + 3 ∧ ((j.1 + 1 < n ∧ y.1 = j.1 + 4) ∨ (j.1 + 1 = n ∧ y.1 = 2))) ∨
          (((j.1 + 1 < n ∧ x.1 = j.1 + 4) ∨ (j.1 + 1 = n ∧ x.1 = 2)) ∧ y.1 = 0)
      | .inr (.inr j) =>
          (x.1 = 1 ∧ ((j.1 + 1 < n ∧ y.1 = j.1 + 4) ∨ (j.1 + 1 = n ∧ y.1 = 2))) ∨
          (((j.1 + 1 < n ∧ x.1 = j.1 + 4) ∨ (j.1 + 1 = n ∧ x.1 = 2)) ∧ y.1 = j.1 + 3) ∨
          (x.1 = j.1 + 3 ∧ y.1 = 1) := by
  have h0 := val_zero_fin3 n
  have h1 := val_one_fin3 n
  rcases a with ⟨⟩ | j | j
  · dsimp only [stdBaseTriAt]
    rw [OrientedTriangle.hasDirectedEdge_mk]
    simp only [Fin.ext_iff, h0, h1, val_vChain, Fin.val_zero, Nat.zero_add]
    by_cases hn : 0 < n <;> simp [hn] <;> omega
  · dsimp only [stdBaseTriAt]
    rw [OrientedTriangle.hasDirectedEdge_mk]
    have hcs : (vChain n j.castSucc).1 = j.1 + 3 := by rw [vChain_castSucc]
    simp only [Fin.ext_iff, h0, hcs, val_vChain, Fin.val_succ,
      show j.1 + 1 + 3 = j.1 + 4 by omega]
    have hj_lt := j.2
    by_cases hj : j.1 + 1 < n <;> simp [hj] <;> omega
  · dsimp only [stdBaseTriAt]
    rw [OrientedTriangle.hasDirectedEdge_mk]
    have hcs : (vChain n j.castSucc).1 = j.1 + 3 := by rw [vChain_castSucc]
    simp only [Fin.ext_iff, h1, hcs, val_vChain, Fin.val_succ,
      show j.1 + 1 + 3 = j.1 + 4 by omega]
    have hj_lt := j.2
    by_cases hj : j.1 + 1 < n <;> simp [hj] <;> omega

/-- The standard caterpillar `StrictTriangulation (Fin (n + 3))` with outer boundary
`stdOuter n = ![0, 1, 2]` (`main-en.tex` Section 2.1 & Figure 13). -/
@[expose] def stdBaseStrictTriangulation (n : ℕ) : StrictTriangulation (Fin (n + 3)) where
  outer := stdOuter n
  outer_inj := stdOuter_injective n
  edges := Finset.univ.map ⟨stdBaseEdgeAt n, stdBaseEdgeAt_injective n⟩
  tris := Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩
  outer_edges_subset := by
    intro e he
    rw [stdOuter_mem_edges_iff] at he
    rw [Finset.mem_map]
    rcases he with rfl | rfl | rfl
    · exact ⟨.inl (), Finset.mem_univ _, rfl⟩
    · exact ⟨.inr (.inr (.inl (Fin.last n))), Finset.mem_univ _, by
        simp [stdBaseEdgeAt, vChain_last]⟩
    · exact ⟨.inr (.inl (Fin.last n)), Finset.mem_univ _, by
        simp [stdBaseEdgeAt, vChain_last, Sym2.eq_swap]⟩
  tri_edges_subset := by
    intro t ht e he
    rcases Finset.mem_map.mp ht with ⟨idx, _, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk] at he
    rcases e with ⟨u, v⟩
    rw [OrientedTriangle.mk_mem_edges_iff] at he
    rw [Finset.mem_map]
    rcases idx with ⟨⟩ | j | j <;>
      simp only [stdBaseTriAt, OrientedTriangle.hasDirectedEdge_mk] at he
    · rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.inl (), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inr (.inl 0)), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inl 0), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inl (), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inr (.inl 0)), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inl 0), Finset.mem_univ _, rfl⟩
    · rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.inr (.inl j.castSucc), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inr (.inr j)), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inl j.succ), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inl j.castSucc), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inr (.inr j)), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inl j.succ), Finset.mem_univ _, rfl⟩
    · rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.inr (.inr (.inl j.succ)), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inr (.inr j)), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inr (.inl j.castSucc)), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inr (.inl j.succ)), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr (.inr (.inr j)), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (.inr (.inl j.castSucc)), Finset.mem_univ _, rfl⟩
  outer_edge_count := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [stdOuter_zero n, show stdOuter n (0 + 1) = 1 from stdOuter_one n]
      have h0 := val_zero_fin3 n
      have h1 := val_one_fin3 n
      refine ⟨card_filter_map_univ_one _ _ (.inl ()) fun a ↦ ?_,
        card_filter_map_univ_zero _ _ fun a ↦ ?_⟩
      · rw [hasDirEdge_stdBaseTriAt_iff]
        rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0, h1]
        · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
        · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
      · rw [hasDirEdge_stdBaseTriAt_iff]
        rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0, h1] <;> (intro h; omega)
    · rw [stdOuter_one n, show stdOuter n (1 + 1) = ⟨2, by omega⟩ from stdOuter_two n]
      cases n with
      | zero =>
        have h1 := val_one_fin3 0
        refine ⟨card_filter_map_univ_one _ _ (.inl ()) fun a ↦ ?_,
          card_filter_map_univ_zero _ _ fun a ↦ ?_⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j
          · dsimp only; rw [h1]; exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
          · exact Fin.elim0 j
          · exact Fin.elim0 j
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j
          · dsimp only; rw [h1]; intro h; omega
          · exact Fin.elim0 j
          · exact Fin.elim0 j
      | succ m =>
        have h1 := val_one_fin3 (m + 1)
        refine ⟨card_filter_map_univ_one _ _ (.inr (.inr (Fin.last m))) fun a ↦ ?_,
          card_filter_map_univ_zero _ _ fun a ↦ ?_⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h1]
          · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
          · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
          · rw [Sum.inr.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_last]
            have := j.2; constructor <;> (intro h; omega)
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h1]
          · intro h; omega
          · intro h; have := j.2; omega
          · intro h; have := j.2; omega
    · rw [stdOuter_two n, show stdOuter n (2 + 1) = 0 from stdOuter_zero n]
      cases n with
      | zero =>
        have h0 := val_zero_fin3 0
        refine ⟨card_filter_map_univ_one _ _ (.inl ()) fun a ↦ ?_,
          card_filter_map_univ_zero _ _ fun a ↦ ?_⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j
          · dsimp only; rw [h0]; exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
          · exact Fin.elim0 j
          · exact Fin.elim0 j
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j
          · dsimp only; rw [h0]; intro h; omega
          · exact Fin.elim0 j
          · exact Fin.elim0 j
      | succ m =>
        have h0 := val_zero_fin3 (m + 1)
        refine ⟨card_filter_map_univ_one _ _ (.inr (.inl (Fin.last m))) fun a ↦ ?_,
          card_filter_map_univ_zero _ _ fun a ↦ ?_⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0]
          · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
          · rw [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
            have := j.2; constructor <;> (intro h; omega)
          · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0]
          · intro h; omega
          · intro h; have := j.2; omega
          · intro h; have := j.2; omega
  interior_edge_count := by
    have h0 := val_zero_fin3 n
    have h1 := val_one_fin3 n
    intro e he hout
    rw [stdOuter_mem_edges_iff, not_or, not_or] at hout
    rcases Finset.mem_map.mp he with ⟨eidx, _, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk] at hout ⊢
    have hcnt_pair : ∀ (x y : Fin (n + 3)),
        stdBaseEdgeAt n eidx = s(x, y) → x ≠ y ∧
          ((Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩).filter
              (fun t ↦ t.hasDirectedEdge x y)).card = 1 ∧
          ((Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩).filter
              (fun t ↦ t.hasDirectedEdge y x)).card = 1 := by
      suffices hmain : ∃ a b : Fin (n + 3), stdBaseEdgeAt n eidx = s(a, b) ∧ a ≠ b ∧
          ((Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩).filter
              (fun t ↦ t.hasDirectedEdge a b)).card = 1 ∧
          ((Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩).filter
              (fun t ↦ t.hasDirectedEdge b a)).card = 1 by
        obtain ⟨a, b, hab_eq, hne, hc1, hc2⟩ := hmain
        intro x y hxy
        rcases Sym2.eq_iff.mp (hab_eq.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, hc1, hc2⟩
        · exact ⟨hne.symm, hc2, hc1⟩
      rcases eidx with ⟨⟩ | k | k | j
      · exact absurd rfl hout.1
      · have hk_ne : k ≠ Fin.last n := fun hk ↦ hout.2.2 (by
          simp [stdBaseEdgeAt, hk, vChain_last, Sym2.eq_swap])
        have hk_lt : k.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
          (fun h ↦ hk_ne (Fin.ext h))
        clear hout hk_ne
        have hvk : (vChain n k).1 = k.1 + 3 := by rw [val_vChain, ite_eq_left hk_lt]
        refine ⟨0, vChain n k, rfl, (vChain_ne_zero n k).symm,
          card_filter_map_univ_one _ _ (.inr (.inl ⟨k.1, hk_lt⟩)) fun a ↦ ?_, ?_⟩
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0, hvk]
          · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
          · rw [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; dsimp only
            have := j.2; constructor <;> (intro h; omega)
          · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
        · by_cases hk0 : k.1 = 0
          · refine card_filter_map_univ_one _ _ (.inl ()) fun a ↦ ?_
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0, hvk]
            · exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
          · refine card_filter_map_univ_one _ _ (.inr (.inl ⟨k.1 - 1, by omega⟩)) fun a ↦ ?_
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h0, hvk]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; dsimp only
              have := j.2; constructor <;> (intro h; omega)
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
      · have hk_ne : k ≠ Fin.last n := fun hk ↦ hout.2.1 (by
          simp [stdBaseEdgeAt, hk, vChain_last])
        have hk_lt : k.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
          (fun h ↦ hk_ne (Fin.ext h))
        clear hout hk_ne
        have hvk : (vChain n k).1 = k.1 + 3 := by rw [val_vChain, ite_eq_left hk_lt]
        refine ⟨1, vChain n k, rfl, (vChain_ne_one n k).symm, ?_,
          card_filter_map_univ_one _ _ (.inr (.inr ⟨k.1, hk_lt⟩)) fun a ↦ ?_⟩
        · by_cases hk0 : k.1 = 0
          · refine card_filter_map_univ_one _ _ (.inl ()) fun a ↦ ?_
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h1, hvk]
            · exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
          · refine card_filter_map_univ_one _ _ (.inr (.inr ⟨k.1 - 1, by omega⟩)) fun a ↦ ?_
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h1, hvk]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inr.injEq, Fin.ext_iff]; dsimp only
              have := j.2; constructor <;> (intro h; omega)
        · rw [hasDirEdge_stdBaseTriAt_iff]
          rcases a with ⟨⟩ | j | j <;> dsimp only <;> rw [h1, hvk]
          · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
          · exact ⟨fun h ↦ False.elim (by have := j.2; omega), fun h ↦ nomatch h⟩
          · rw [Sum.inr.injEq, Sum.inr.injEq, Fin.ext_iff]; dsimp only
            have := j.2; constructor <;> (intro h; omega)
      · clear hout
        have hj_lt := j.2
        have hcs : (vChain n j.castSucc).1 = j.1 + 3 := by rw [vChain_castSucc]
        refine ⟨vChain n j.castSucc, vChain n j.succ, rfl,
          (vChain_injective n).ne (fin_castSucc_ne_succ j),
          card_filter_map_univ_one _ _ (.inr (.inl j)) fun a ↦ ?_,
          card_filter_map_univ_one _ _ (.inr (.inr j)) fun a ↦ ?_⟩
        · by_cases hjs : j.1 + 1 < n
          · have hsu : (vChain n j.succ).1 = j.1 + 4 := by
              rw [val_vChain, Fin.val_succ, ite_eq_left hjs]
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j' | j' <;> dsimp only <;> rw [hcs, hsu]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
              have := j'.2; constructor <;> (intro h; omega)
            · exact ⟨fun h ↦ False.elim (by have := j'.2; omega), fun h ↦ nomatch h⟩
          · have hsu : (vChain n j.succ).1 = 2 := by
              rw [val_vChain, Fin.val_succ, ite_eq_right hjs]
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j' | j' <;> dsimp only <;> rw [hcs, hsu]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
              have := j'.2; constructor <;> (intro h; omega)
            · exact ⟨fun h ↦ False.elim (by have := j'.2; omega), fun h ↦ nomatch h⟩
        · by_cases hjs : j.1 + 1 < n
          · have hsu : (vChain n j.succ).1 = j.1 + 4 := by
              rw [val_vChain, Fin.val_succ, ite_eq_left hjs]
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j' | j' <;> dsimp only <;> rw [hcs, hsu]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · exact ⟨fun h ↦ False.elim (by have := j'.2; omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inr.injEq, Fin.ext_iff]
              have := j'.2; constructor <;> (intro h; omega)
          · have hsu : (vChain n j.succ).1 = 2 := by
              rw [val_vChain, Fin.val_succ, ite_eq_right hjs]
            rw [hasDirEdge_stdBaseTriAt_iff]
            rcases a with ⟨⟩ | j' | j' <;> dsimp only <;> rw [hcs, hsu]
            · exact ⟨fun h ↦ False.elim (by omega), fun h ↦ nomatch h⟩
            · exact ⟨fun h ↦ False.elim (by have := j'.2; omega), fun h ↦ nomatch h⟩
            · rw [Sum.inr.injEq, Sum.inr.injEq, Fin.ext_iff]
              have := j'.2; constructor <;> (intro h; omega)
    refine ⟨?_, fun u v huv ↦ (hcnt_pair u v huv).2⟩
    rcases hx : stdBaseEdgeAt n eidx with ⟨u, v⟩
    rw [Sym2.mk_isDiag_iff]
    exact (hcnt_pair u v hx).1
  euler_rel := by
    dsimp only [StdTriIdx, StdEdgeIdx]
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin]
    omega

/-- The standard caterpillar `FlipTriangulation n (stdOuter n)`. -/
@[expose] def stdBaseFlipTriangulation (n : ℕ) : FlipTriangulation n (stdOuter n) :=
  ⟨stdBaseStrictTriangulation n, rfl⟩

theorem stdBaseStrictTriangulation_tris (n : ℕ) :
    (stdBaseStrictTriangulation n).tris =
      Finset.univ.map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩ := rfl

theorem stdBaseStrictTriangulation_edges (n : ℕ) :
    (stdBaseStrictTriangulation n).edges =
      Finset.univ.map ⟨stdBaseEdgeAt n, stdBaseEdgeAt_injective n⟩ := rfl

theorem stdBaseFlipTriangulation_tri (n : ℕ) :
    (stdBaseFlipTriangulation n).tri = stdBaseStrictTriangulation n := rfl

/-! ### 2. Coloring Permutation Action on `AbstractFlipGroupoid n (stdOuter n)` -/

/-- Extension of an interior strand permutation `σ : Equiv.Perm (Fin n)` to `Fin (n + 3)`, fixing
the outer vertices `0, 1, 2` and sending `3 + k` to `3 + σ k`. -/
@[expose] def coloringPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 3)) where
  toFun x := if h : x.1 < 3 then x else ⟨(σ ⟨x.1 - 3, by omega⟩).1 + 3, by omega⟩
  invFun x := if h : x.1 < 3 then x else ⟨(σ.symm ⟨x.1 - 3, by omega⟩).1 + 3, by omega⟩
  left_inv x := by
    dsimp only
    split_ifs with h h'
    · rfl
    · dsimp only at h'; omega
    · apply Fin.ext
      dsimp only
      have hsub : (⟨(σ ⟨x.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin n) =
          σ ⟨x.1 - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.symm_apply_apply]
      dsimp; omega
  right_inv x := by
    dsimp only
    split_ifs with h h'
    · rfl
    · dsimp only at h'; omega
    · apply Fin.ext
      dsimp only
      have hsub : (⟨(σ.symm ⟨x.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin n) =
          σ.symm ⟨x.1 - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.apply_symm_apply]
      dsimp; omega

@[simp] theorem coloringPerm_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    coloringPerm n σ 0 = 0 := by simp [coloringPerm]

@[simp] theorem coloringPerm_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    coloringPerm n σ 1 = 1 := by
  change (if h : (1 : Fin (n + 3)).1 < 3 then (1 : Fin (n + 3)) else
    ⟨(σ ⟨(1 : Fin (n + 3)).1 - 3, by omega⟩).1 + 3, by omega⟩) = 1
  split_ifs with h1
  · rfl
  · exfalso; have := val_one_fin3 n; omega

@[simp] theorem coloringPerm_two (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    coloringPerm n σ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by simp [coloringPerm]

@[simp] theorem coloringPerm_add_three (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    coloringPerm n σ ⟨k.1 + 3, by omega⟩ = ⟨(σ k).1 + 3, by omega⟩ := by
  have h : ¬ (k.1 + 3 < 3) := by omega
  simp [coloringPerm, h]

theorem coloringPerm_stdOuter (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    coloringPerm n σ ∘ stdOuter n = stdOuter n := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;> simp [stdOuter_apply, coloringPerm]

@[simp] theorem coloringPerm_one_perm (n : ℕ) :
    coloringPerm n 1 = 1 := by
  ext x
  by_cases h : x.1 < 3
  · simp [coloringPerm, h]
  · simp [coloringPerm, h]; omega

@[simp] theorem coloringPerm_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    coloringPerm n (σ * τ) = coloringPerm n σ * coloringPerm n τ := by
  ext x
  by_cases h : x.1 < 3
  · simp [coloringPerm, h]
  · have h' : ¬ ((τ ⟨x.1 - 3, by omega⟩).1 + 3 < 3) := by omega
    simp [coloringPerm, h, h']

/-- Action of `σ : Equiv.Perm (Fin n)` on `FlipTriangulation n (stdOuter n)`. -/
@[expose] noncomputable def mapPermFlipTriangulation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) : FlipTriangulation n (stdOuter n) :=
  ⟨mapStrictTriangulation (coloringPerm n σ) H.tri,
    by rw [mapStrictTriangulation_outer, H.outer_eq, coloringPerm_stdOuter]⟩

theorem mapPermFlipTriangulation_tri {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) :
    (mapPermFlipTriangulation σ H).tri = mapStrictTriangulation (coloringPerm n σ) H.tri := rfl

private lemma mapOrientedTriangle_id {V : Type*} (t : OrientedTriangle V) :
    mapOrientedTriangle (1 : Equiv.Perm V) t = t := by
  ext u v; simp [Equiv.Perm.one_def]

private lemma mapOrientedTriangle_mul {V : Type*} (φ ψ : Equiv.Perm V) (t : OrientedTriangle V) :
    mapOrientedTriangle (φ * ψ) t = mapOrientedTriangle φ (mapOrientedTriangle ψ t) := by
  ext u v; simp [Equiv.Perm.mul_def]

@[simp] theorem mapPermFlipTriangulation_one {n : ℕ} (H : FlipTriangulation n (stdOuter n)) :
    mapPermFlipTriangulation 1 H = H := by
  apply FlipTriangulation.ext
  apply extStrictTriangulation
  · rw [mapPermFlipTriangulation, mapStrictTriangulation_outer, H.outer_eq, coloringPerm_stdOuter]
  · ext t
    simp only [mapPermFlipTriangulation, mapStrictTriangulation_tris, Finset.mem_map,
      Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply, coloringPerm_one_perm,
      mapOrientedTriangle_id]
    exact ⟨fun ⟨_, ht, heq⟩ ↦ heq ▸ ht, fun ht ↦ ⟨t, ht, rfl⟩⟩

@[simp] theorem mapPermFlipTriangulation_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) :
    mapPermFlipTriangulation (σ * τ) H =
      mapPermFlipTriangulation σ (mapPermFlipTriangulation τ H) := by
  apply FlipTriangulation.ext
  apply extStrictTriangulation ((mapPermFlipTriangulation (σ * τ) H).outer_eq.trans
    (mapPermFlipTriangulation σ (mapPermFlipTriangulation τ H)).outer_eq.symm)
  ext t
  simp only [mapPermFlipTriangulation, mapStrictTriangulation_tris, Finset.mem_map,
    Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply, coloringPerm_mul,
    mapOrientedTriangle_mul]
  exact ⟨fun ⟨t₀, ht₀, heq⟩ ↦ ⟨_, ⟨t₀, ht₀, rfl⟩, heq⟩,
    fun ⟨_, ⟨t₀, ht₀, rfl⟩, heq⟩ ↦ ⟨t₀, ht₀, heq⟩⟩

/-- Base `FlipTriangulation` associated to a coloring `c : ColoredBraidGroupoid n`. -/
@[expose] noncomputable def baseFlipTriangulation (n : ℕ) (c : ColoredBraidGroupoid n) :
    FlipTriangulation n (stdOuter n) :=
  mapPermFlipTriangulation c.coloring (stdBaseFlipTriangulation n)

theorem baseFlipTriangulation_def (n : ℕ) (c : ColoredBraidGroupoid n) :
    baseFlipTriangulation n c =
      mapPermFlipTriangulation c.coloring (stdBaseFlipTriangulation n) := rfl

theorem baseFlipTriangulation_one_eq (n : ℕ) :
    baseFlipTriangulation n 1 = stdBaseFlipTriangulation n :=
  mapPermFlipTriangulation_one (stdBaseFlipTriangulation n)

/-- Canonical `eqToHom` wrapper in `AbstractFlipGroupoid`. -/
@[expose] def eqToHomFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {H₁ H₂ : FlipTriangulation n outer}
    (h : H₁ = H₂) : (⟨H₁⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₂⟩ :=
  eqToHom (congrArg AbstractFlipGroupoid.mk h)

theorem eqToHomFlip_def {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {H₁ H₂ : FlipTriangulation n outer}
    (h : H₁ = H₂) : eqToHomFlip h = eqToHom (congrArg AbstractFlipGroupoid.mk h) := rfl

@[simp] theorem eqToHomFlip_refl {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) :
    eqToHomFlip (rfl : H = H) = 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer) := rfl

@[simp] theorem eqToHomFlip_trans {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} (h₁ : H₁ = H₂) (h₂ : H₂ = H₃) :
    eqToHomFlip h₁ ≫ eqToHomFlip h₂ = eqToHomFlip (h₁.trans h₂) := by
  subst h₁ h₂; simp

/-- Functorial action of `σ : Equiv.Perm (Fin n)` on `AbstractFlipGroupoid n (stdOuter n)`. -/
@[expose] noncomputable def permFlipFunctor (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    AbstractFlipGroupoid n (stdOuter n) ⥤ AbstractFlipGroupoid n (stdOuter n) :=
  AbstractFlipGroupoid.mapPermFunctor (coloringPerm n σ) (coloringPerm_stdOuter n σ)

@[simp] theorem permFlipFunctor_obj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) :
    (permFlipFunctor n σ).obj ⟨H⟩ = ⟨mapPermFlipTriangulation σ H⟩ := rfl

theorem permFlipFunctor_map_flipGen {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} (h : IsSingleFlip H₁ H₂)
    (h' : IsSingleFlip (mapPermFlipTriangulation σ H₁) (mapPermFlipTriangulation σ H₂)) :
    (permFlipFunctor n σ).map (AbstractFlipGroupoid.flipGen h) =
      AbstractFlipGroupoid.flipGen h' :=
  AbstractFlipGroupoid.mapPermFunctor_map_flipGen (coloringPerm n σ) (coloringPerm_stdOuter n σ)
    h h'

private lemma flipGen_congr_eq {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {X Y A B : FlipTriangulation n outer} (ex : X = A) (ey : Y = B)
    (hxy : IsSingleFlip X Y) (hab : IsSingleFlip A B) :
    AbstractFlipGroupoid.flipGen hxy =
      eqToHomFlip ex ≫ AbstractFlipGroupoid.flipGen hab ≫ eqToHomFlip ey.symm := by
  subst ex ey
  simp only [eqToHomFlip_refl, Category.id_comp, Category.comp_id]

private lemma permFlipFunctor_one_ofWord {n : ℕ} {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (w : FlipWord H₁ H₂) :
    (permFlipFunctor n 1).map (AbstractFlipGroupoid.ofWord w) =
      eqToHomFlip (mapPermFlipTriangulation_one H₁) ≫ AbstractFlipGroupoid.ofWord w ≫
        eqToHomFlip (mapPermFlipTriangulation_one H₂).symm := by
  induction w with
  | nil H =>
    simp
  | @cons Ha Hb Hc h rest ih =>
    rw [AbstractFlipGroupoid.ofWord_cons, Functor.map_comp, ih]
    dsimp only [permFlipFunctor_obj]
    have e1 := mapPermFlipTriangulation_one Ha
    have e2 := mapPermFlipTriangulation_one Hb
    have h1 : IsSingleFlip (mapPermFlipTriangulation 1 Ha) (mapPermFlipTriangulation 1 Hb) :=
      e1.symm ▸ e2.symm ▸ h
    rw [permFlipFunctor_map_flipGen 1 h h1, flipGen_congr_eq e1 e2 h1 h]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHomFlip e2.symm), eqToHomFlip_trans, eqToHomFlip_refl,
      Category.id_comp]

theorem permFlipFunctor_one_map {n : ℕ} {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    (permFlipFunctor n 1).map g =
      eqToHomFlip (mapPermFlipTriangulation_one H₁) ≫ g ≫
        eqToHomFlip (mapPermFlipTriangulation_one H₂).symm :=
  Quotient.inductionOn g fun w ↦ permFlipFunctor_one_ofWord w

private lemma permFlipFunctor_mul_ofWord {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} (w : FlipWord H₁ H₂) :
    (permFlipFunctor n (σ * τ)).map (AbstractFlipGroupoid.ofWord w) =
      eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₁) ≫
        (permFlipFunctor n τ ⋙ permFlipFunctor n σ).map (AbstractFlipGroupoid.ofWord w) ≫
        eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₂).symm := by
  induction w with
  | nil H =>
    let e := mapPermFlipTriangulation_mul σ τ H
    exact ((permFlipFunctor n (σ * τ)).map_id ⟨H⟩).trans
      ((eqToHomFlip_refl _).symm.trans
        ((eqToHomFlip_trans e e.symm).symm.trans
          (congrArg (fun k ↦ eqToHomFlip e ≫ k)
            ((Category.id_comp (eqToHomFlip e.symm)).symm.trans
              (congrArg (fun m ↦ m ≫ eqToHomFlip e.symm)
                ((permFlipFunctor n τ ⋙ permFlipFunctor n σ).map_id ⟨H⟩).symm)))))
  | @cons Ha Hb Hc h rest ih =>
    rw [AbstractFlipGroupoid.ofWord_cons, (permFlipFunctor n (σ * τ)).map_comp,
      (permFlipFunctor n τ ⋙ permFlipFunctor n σ).map_comp, ih]
    dsimp only [Functor.comp_obj, Functor.comp_map, permFlipFunctor_obj]
    rcases h with ⟨u, v, x, z, hp⟩
    have hτ : IsSingleFlip (mapPermFlipTriangulation τ Ha) (mapPermFlipTriangulation τ Hb) :=
      ⟨_, _, _, _, mapStrictTriangulation_isFlipPair (coloringPerm n τ) hp⟩
    have hστ' : IsSingleFlip
        (mapPermFlipTriangulation σ (mapPermFlipTriangulation τ Ha))
        (mapPermFlipTriangulation σ (mapPermFlipTriangulation τ Hb)) :=
      ⟨_, _, _, _, mapStrictTriangulation_isFlipPair (coloringPerm n σ)
        (mapStrictTriangulation_isFlipPair (coloringPerm n τ) hp)⟩
    have e1 := mapPermFlipTriangulation_mul σ τ Ha
    have e2 := mapPermFlipTriangulation_mul σ τ Hb
    have hmul : IsSingleFlip
        (mapPermFlipTriangulation (σ * τ) Ha) (mapPermFlipTriangulation (σ * τ) Hb) :=
      e1.symm ▸ e2.symm ▸ hστ'
    rw [permFlipFunctor_map_flipGen (σ * τ) ⟨u, v, x, z, hp⟩ hmul,
      permFlipFunctor_map_flipGen τ ⟨u, v, x, z, hp⟩ hτ,
      permFlipFunctor_map_flipGen σ hτ hστ', flipGen_congr_eq e1 e2 hmul hστ']
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHomFlip e2.symm), eqToHomFlip_trans, eqToHomFlip_refl,
      Category.id_comp]
    exact congrArg (fun k ↦ eqToHomFlip e1 ≫ k) (Category.assoc _ _ _).symm

theorem permFlipFunctor_mul_map {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    (permFlipFunctor n (σ * τ)).map g =
      eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₁) ≫
        (permFlipFunctor n σ).map ((permFlipFunctor n τ).map g) ≫
        eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₂).symm :=
  Quotient.inductionOn g fun w ↦ permFlipFunctor_mul_ofWord σ τ w

/-! ### 3. Global Quad Traces and Disjoint-Support Far Commutation -/

/-- A 4-tuple of vertices `(u, v, w, z)` in `Fin m` specifying a diagonal flip `(u, w) → (v, z)`. -/
abbrev Quad (m : ℕ) := Fin m × Fin m × Fin m × Fin m

/-- `180°` cyclic rotation `(u, v, w, z) ↦ (w, z, u, v)` (inducing the same flip). -/
@[expose] def rotQuad {m : ℕ} (q : Quad m) : Quad m := (q.2.2.1, q.2.2.2, q.1, q.2.1)
theorem rotQuad_def {m : ℕ} (q : Quad m) : rotQuad q = (q.2.2.1, q.2.2.2, q.1, q.2.1) := rfl

/-- `90°` cyclic shift `(u, v, w, z) ↦ (v, w, z, u)` (inducing the inverse flip). -/
@[expose] def revQuad {m : ℕ} (q : Quad m) : Quad m := (q.2.1, q.2.2.1, q.2.2.2, q.1)

/-- Equality of quads up to `180°` rotation. -/
@[expose] def sameQuad {m : ℕ} (q₁ q₂ : Quad m) : Bool := (q₁ == q₂) || (q₁ == rotQuad q₂)
theorem sameQuad_def {m : ℕ} (q₁ q₂ : Quad m) :
    sameQuad q₁ q₂ = ((q₁ == q₂) || (q₁ == rotQuad q₂)) := rfl

/-- Push a quad forward along `emb : Fin m → Fin k`. -/
@[expose] def mapQuad {m k : ℕ} (emb : Fin m → Fin k) (q : Quad m) : Quad k :=
  (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2)
theorem mapQuad_def {m k : ℕ} (emb : Fin m → Fin k) (q : Quad m) :
    mapQuad emb q = (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) := rfl

/-- Validity of flipping `(u, v, w, z)` inside `H : FlipTriangulation n outer`. -/
@[expose] def ValidGlobalFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) : Prop :=
  ∃ (huv : q.1 ≠ q.2.1) (hvw : q.2.1 ≠ q.2.2.1) (hwu : q.2.2.1 ≠ q.1)
    (hwz : q.2.2.1 ≠ q.2.2.2) (hzu : q.2.2.2 ≠ q.1) (_hvz : q.2.1 ≠ q.2.2.2),
    OrientedTriangle.mk q.1 q.2.1 q.2.2.1 huv hvw hwu ∈ H.tri.tris ∧
    OrientedTriangle.mk q.1 q.2.2.1 q.2.2.2 hwu.symm hwz hzu ∈ H.tri.tris ∧
    s(q.2.1, q.2.2.2) ∉ H.tri.edges

/-- Resulting `FlipTriangulation` after a `ValidGlobalFlip`. -/
@[expose] noncomputable def stepGlobalFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    FlipTriangulation n outer :=
  let huv := hq.choose
  let hvw := hq.choose_spec.choose
  let hwu := hq.choose_spec.choose_spec.choose
  let hwz := hq.choose_spec.choose_spec.choose_spec.choose
  let hzu := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hvz := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hm := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  ⟨flipStrictTriangulation H.tri q.1 q.2.1 q.2.2.1 q.2.2.2 huv hvw hwu hwz hzu hvz
      hm.1 hm.2.1 hm.2.2,
    (flipStrictTriangulation_outer _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans H.outer_eq⟩

theorem stepGlobalFlip_tri {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    (stepGlobalFlip H q hq).tri =
      flipStrictTriangulation H.tri q.1 q.2.1 q.2.2.1 q.2.2.2
        hq.choose hq.choose_spec.choose hq.choose_spec.choose_spec.choose
        hq.choose_spec.choose_spec.choose_spec.choose
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2 := rfl

theorem isFlipPair_stepGlobalFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    IsFlipPair H.tri (stepGlobalFlip H q hq).tri q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  isFlipPair_flipStrictTriangulation _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem isSingleFlip_stepGlobalFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    IsSingleFlip H (stepGlobalFlip H q hq) :=
  ⟨_, _, _, _, isFlipPair_stepGlobalFlip H q hq⟩

theorem validGlobalFlip_of_sameQuad {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H : FlipTriangulation n outer} {q₁ q₂ : Quad (n + 3)}
    (hs : sameQuad q₁ q₂ = true) (h1 : ValidGlobalFlip H q₁) :
    ValidGlobalFlip H q₂ := by
  simp only [sameQuad, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | hrot
  · exact h1
  · rcases q₁ with ⟨w, z, u, v⟩
    rcases q₂ with ⟨u', v', w', z'⟩
    simp only [rotQuad, Prod.mk.injEq] at hrot
    rcases hrot with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [ValidGlobalFlip] at h1 ⊢
    obtain ⟨hwz, hzu, huv_s, huv, hvw, hzv, ht1, ht2, hnot⟩ := h1
    refine ⟨huv, hvw, huv_s.symm, hwz, hzu, hzv.symm,
      (OrientedTriangle.mk_cyclic w u v huv_s.symm huv hvw).symm ▸ ht2,
      (OrientedTriangle.mk_cyclic u w z huv_s hwz hzu).symm ▸ ht1, ?_⟩
    simpa [Sym2.eq_swap] using hnot

private lemma mk_proof_irrel {V : Type*} (a b c : V)
    (p1 p1' : a ≠ b) (p2 p2' : b ≠ c) (p3 p3' : c ≠ a) :
    OrientedTriangle.mk a b c p1 p2 p3 = OrientedTriangle.mk a b c p1' p2' p3' := rfl

theorem eq_of_isFlipPair_same {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ T₂' : StrictTriangulation V} {a b c d : V}
    (hp₁ : IsFlipPair T₁ T₂ a b c d) (hp₂ : IsFlipPair T₁ T₂' a b c d) :
    T₂ = T₂' := by
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp₁ with
    ⟨hab, hbc, hca, hcd, hda, hbd, hout1, -, -, ha1, ha2, hrest1⟩
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp₂ with
    ⟨hab', hbc', hca', hcd', hda', hbd', hout2, -, -, hb1, hb2, hrest2⟩
  rw [mk_proof_irrel a b c hab' hab hbc' hbc hca' hca,
    mk_proof_irrel a c d hca'.symm hca.symm hcd' hcd hda' hda] at hrest2
  rw [mk_proof_irrel a b d hab' hab hbd' hbd hda' hda] at hb1 hrest2
  rw [mk_proof_irrel b c d hbc' hbc hcd' hcd hbd'.symm hbd.symm] at hb2 hrest2
  apply extStrictTriangulation (hout1.symm.trans hout2)
  ext t
  by_cases h1 : t = OrientedTriangle.mk a b d hab hbd hda
  · subst h1; exact ⟨fun _ ↦ hb1, fun _ ↦ ha1⟩
  · by_cases h2 : t = OrientedTriangle.mk b c d hbc hcd hbd.symm
    · subst h2; exact ⟨fun _ ↦ hb2, fun _ ↦ ha2⟩
    · have hm := Finset.ext_iff.mp (hrest1.symm.trans hrest2) t
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hm
      exact ⟨fun ht ↦ (hm.mp ⟨h2, h1, ht⟩).2.2, fun ht ↦ (hm.mpr ⟨h2, h1, ht⟩).2.2⟩

theorem stepGlobalFlip_eq_of_sameQuad {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H : FlipTriangulation n outer} {q₁ q₂ : Quad (n + 3)}
    (hs : sameQuad q₁ q₂ = true) (h1 : ValidGlobalFlip H q₁) (h2 : ValidGlobalFlip H q₂) :
    stepGlobalFlip H q₁ h1 = stepGlobalFlip H q₂ h2 := by
  simp only [sameQuad, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | hrot
  · rfl
  · rcases q₁ with ⟨w, z, u, v⟩
    rcases q₂ with ⟨u', v', w', z'⟩
    simp only [rotQuad, Prod.mk.injEq] at hrot
    rcases hrot with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hwz, hzu, hwu, huv, hvw, hzv, -, -, -⟩ := id h1
    dsimp only at hwz hzu hwu huv hvw hzv
    apply FlipTriangulation.ext
    apply extStrictTriangulation ((stepGlobalFlip H _ h1).outer_eq.trans
      (stepGlobalFlip H _ h2).outer_eq.symm)
    ext t
    simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
    rw [← OrientedTriangle.mk_cyclic v w z hvw hwz hzv,
      OrientedTriangle.mk_cyclic z u v hzu huv hzv.symm,
      OrientedTriangle.mk_cyclic w u v hwu.symm huv hvw,
      ← OrientedTriangle.mk_cyclic u w z hwu hwz hzu]
    tauto

theorem validGlobalFlip_revQuad {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    ValidGlobalFlip (stepGlobalFlip H q hq) (revQuad q) ∧
      ∀ hr : ValidGlobalFlip (stepGlobalFlip H q hq) (revQuad q),
        stepGlobalFlip (stepGlobalFlip H q hq) (revQuad q) hr = H := by
  have hp := (isFlipPair_stepGlobalFlip H q hq).symm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨h1, h2, h3, h4, h5, h6, -, ht1, ht2, -, -, -⟩
  have hnot : s(q.2.2.1, q.1) ∉ (stepGlobalFlip H q hq).tri.edges :=
    isFlipPair_notMem_edges_and_tris hp
  refine ⟨⟨h1, h2, h3, h4, h5, h6, ht1, ht2, hnot⟩, fun hr ↦ ?_⟩
  exact FlipTriangulation.ext
    (eq_of_isFlipPair_same (isFlipPair_stepGlobalFlip _ _ hr) hp)

/-- Verified multi-step trace of diagonal flips along a list of global quads `qs`. -/
inductive GlobalQuadTrace {n : ℕ} {outer : Fin 3 → Fin (n + 3)} :
    FlipTriangulation n outer → List (Quad (n + 3)) → FlipTriangulation n outer → Type
  | nil (H : FlipTriangulation n outer) : GlobalQuadTrace H [] H
  | cons {H₁ H₂ : FlipTriangulation n outer} {q : Quad (n + 3)} {qs : List (Quad (n + 3))}
      (hq : ValidGlobalFlip H₁ q)
      (rest : GlobalQuadTrace (stepGlobalFlip H₁ q hq) qs H₂) :
      GlobalQuadTrace H₁ (q :: qs) H₂

namespace GlobalQuadTrace

/-- Morphism in `AbstractFlipGroupoid n outer` induced by a `GlobalQuadTrace`. -/
@[expose] noncomputable def toHom {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} {qs : List (Quad (n + 3))} :
    GlobalQuadTrace H₁ qs H₂ → ((⟨H₁⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₂⟩)
  | .nil H => 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer)
  | .cons hq rest =>
      AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip _ _ hq) ≫ rest.toHom

theorem toHom_nil {n : ℕ} {outer : Fin 3 → Fin (n + 3)} (H : FlipTriangulation n outer) :
    (GlobalQuadTrace.nil H).toHom = 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer) := rfl

theorem toHom_cons {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ : FlipTriangulation n outer} {q : Quad (n + 3)} {qs : List (Quad (n + 3))}
    {H₃ : FlipTriangulation n outer} (hq : ValidGlobalFlip H₁ q)
    (rest : GlobalQuadTrace (stepGlobalFlip H₁ q hq) qs H₃) :
    (GlobalQuadTrace.cons hq rest).toHom =
      AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip _ _ hq) ≫ rest.toHom := rfl

theorem unique_end {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H H₁ H₂ : FlipTriangulation n outer} {qs : List (Quad (n + 3))}
    (tr₁ : GlobalQuadTrace H qs H₁) (tr₂ : GlobalQuadTrace H qs H₂) :
    ∃ h : H₁ = H₂, tr₁.toHom = tr₂.toHom ≫ eqToHomFlip h.symm := by
  induction tr₁ generalizing H₂ with
  | nil H =>
    cases tr₂
    exact ⟨rfl, by simp [toHom]⟩
  | @cons Ha Hb q qs hq₁ rest₁ ih =>
    cases tr₂ with
    | cons hq₂ rest₂ =>
      obtain ⟨hend, hhom⟩ := ih rest₂
      refine ⟨hend, ?_⟩
      simp only [toHom, hhom, Category.assoc]

/-- Concatenation of two `GlobalQuadTrace`s. -/
@[expose] noncomputable def append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))} :
    GlobalQuadTrace H₁ qs₁ H₂ → GlobalQuadTrace H₂ qs₂ H₃ →
      GlobalQuadTrace H₁ (qs₁ ++ qs₂) H₃
  | .nil _, tr₂ => tr₂
  | .cons hq rest, tr₂ => .cons hq (rest.append tr₂)

@[simp] theorem toHom_append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))}
    (tr₁ : GlobalQuadTrace H₁ qs₁ H₂) (tr₂ : GlobalQuadTrace H₂ qs₂ H₃) :
    (tr₁.append tr₂).toHom = tr₁.toHom ≫ tr₂.toHom := by
  induction tr₁ with
  | nil _ => simp [append, toHom]
  | cons _ _ ih => simp [append, toHom, ih, Category.assoc]

/-- Cast the terminal triangulation of a `GlobalQuadTrace` along an equality. -/
@[expose] noncomputable def castEnd {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₂' : FlipTriangulation n outer} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) (h : H₂ = H₂') : GlobalQuadTrace H₁ qs H₂' :=
  h ▸ tr

@[simp] theorem toHom_castEnd {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₂' : FlipTriangulation n outer} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) (h : H₂ = H₂') :
    (tr.castEnd h).toHom = tr.toHom ≫ eqToHomFlip h := by
  subst h; simp [castEnd]

theorem reverse_map_cons {m : ℕ} (q : Quad m) (qs : List (Quad m)) :
    (q :: qs).reverse.map revQuad = qs.reverse.map revQuad ++ [revQuad q] := by simp

/-- Reversal of a `GlobalQuadTrace`. -/
@[expose] noncomputable def reverse {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} {qs : List (Quad (n + 3))} :
    GlobalQuadTrace H₁ qs H₂ → GlobalQuadTrace H₂ (qs.reverse.map revQuad) H₁
  | .nil H => .nil H
  | @cons _ _ Ha _ q rest_qs hq rest =>
      let vr := validGlobalFlip_revQuad Ha q hq
      (reverse_map_cons q rest_qs).symm ▸
        rest.reverse.append ((GlobalQuadTrace.cons vr.1 (.nil _)).castEnd (vr.2 vr.1))

theorem toHom_reverse {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) :
    tr.reverse.toHom = Groupoid.inv tr.toHom := by
  induction tr with
  | nil H =>
    simp [reverse, toHom]
  | @cons Ha Hb q rest_qs hq rest ih =>
    have hinv_comp : ∀ {X Y Z : AbstractFlipGroupoid n outer} (f : X ⟶ Y) (g : Y ⟶ Z),
        Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
      intro X Y Z f g
      apply (cancel_epi (f ≫ g)).mp
      simp [Category.assoc]
    simp only [toHom, hinv_comp, AbstractFlipGroupoid.inv_flipGen, ← ih]
    dsimp only [reverse]
    have hrec : ∀ {l₁ l₂ : List (Quad (n + 3))} (hl : l₂ = l₁)
        (t : GlobalQuadTrace Hb l₂ Ha), (hl ▸ t).toHom = t.toHom := by
      rintro _ _ rfl _; rfl
    rw [hrec (reverse_map_cons q rest_qs).symm, toHom_append, toHom_castEnd]
    congr 1
    simp only [toHom, Category.comp_id]
    let vr := validGlobalFlip_revQuad Ha q hq
    have hflip_eq : ∀ {X : FlipTriangulation n outer} (hx : X = Ha)
        (hs : IsSingleFlip (stepGlobalFlip Ha q hq) X),
        AbstractFlipGroupoid.flipGen hs ≫ eqToHomFlip hx =
          AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip Ha q hq).symm := by
      rintro _ rfl hs
      simp only [eqToHomFlip_refl, Category.comp_id]
    exact hflip_eq (vr.2 vr.1) _

/-- Transport a `GlobalQuadTrace` along `sameQuad` pointwise equivalence. -/
@[expose] noncomputable def congrSameWalk {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs₁ H₂) (hs : List.Forall₂ (fun a b ↦ sameQuad a b = true) qs₁ qs₂) :
    { tr₂ : GlobalQuadTrace H₁ qs₂ H₂ // tr₂.toHom = tr.toHom } := by
  induction tr generalizing qs₂ with
  | nil H =>
    rcases qs₂ with _ | ⟨q₂, rqs₂⟩
    · exact ⟨.nil H, rfl⟩
    · exact False.elim (by cases hs)
  | @cons Ha Hb q₁ rqs₁ hq₁ rest ih =>
    rcases qs₂ with _ | ⟨q₂, rqs₂⟩
    · exact False.elim (by cases hs)
    · have hpair : sameQuad q₁ q₂ = true ∧
          List.Forall₂ (fun a b ↦ sameQuad a b = true) rqs₁ rqs₂ := by
        cases hs with | cons h1 h2 => exact ⟨h1, h2⟩
      let hq₂ := validGlobalFlip_of_sameQuad hpair.1 hq₁
      have hstep := stepGlobalFlip_eq_of_sameQuad hpair.1 hq₁ hq₂
      obtain ⟨rest₂, hhom⟩ := ih hpair.2
      refine ⟨.cons hq₂ (hstep ▸ rest₂), ?_⟩
      change AbstractFlipGroupoid.flipGen _ ≫ _ = AbstractFlipGroupoid.flipGen _ ≫ _
      have hcast : ∀ {X Y : FlipTriangulation n outer} (hxy : X = Y)
          (t : GlobalQuadTrace X rqs₂ Hb) (h1 : IsSingleFlip Ha X) (h2 : IsSingleFlip Ha Y),
          AbstractFlipGroupoid.flipGen h2 ≫ (hxy ▸ t).toHom =
            AbstractFlipGroupoid.flipGen h1 ≫ t.toHom := by
        rintro _ _ rfl t h1 h2; rfl
      rw [hcast hstep rest₂ (isSingleFlip_stepGlobalFlip Ha q₁ hq₁) _, hhom]

end GlobalQuadTrace

theorem validGlobalFlip_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) (q : Quad (n + 3)) (hq : ValidGlobalFlip H q) :
    ValidGlobalFlip (mapPermFlipTriangulation σ H) (mapQuad (coloringPerm n σ) q) ∧
      ∀ hq' : ValidGlobalFlip (mapPermFlipTriangulation σ H) (mapQuad (coloringPerm n σ) q),
        stepGlobalFlip (mapPermFlipTriangulation σ H) (mapQuad (coloringPerm n σ) q) hq' =
          mapPermFlipTriangulation σ (stepGlobalFlip H q hq) := by
  have hp := mapStrictTriangulation_isFlipPair (coloringPerm n σ)
    (isFlipPair_stepGlobalFlip H q hq)
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨h1, h2, h3, h4, h5, h6, -, ht1, ht2, -, -, -⟩
  have hnot : s(coloringPerm n σ q.2.1, coloringPerm n σ q.2.2.2) ∉
      (mapPermFlipTriangulation σ H).tri.edges :=
    isFlipPair_notMem_edges_and_tris hp
  refine ⟨⟨h1, h2, h3, h4, h5, h6, ht1, ht2, hnot⟩, fun hq' ↦ ?_⟩
  exact FlipTriangulation.ext
    (eq_of_isFlipPair_same (isFlipPair_stepGlobalFlip _ _ hq') hp)

/-- Push a `GlobalQuadTrace` forward under `coloringPerm n σ`. -/
@[expose] noncomputable def GlobalQuadTrace.mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} {qs : List (Quad (n + 3))} :
    GlobalQuadTrace H₁ qs H₂ →
      GlobalQuadTrace (mapPermFlipTriangulation σ H₁)
        (qs.map (mapQuad (coloringPerm n σ))) (mapPermFlipTriangulation σ H₂)
  | .nil H => .nil (mapPermFlipTriangulation σ H)
  | @GlobalQuadTrace.cons _ _ Ha _ q _ hq rest =>
      let vp := validGlobalFlip_mapPerm σ Ha q hq
      .cons vp.1 ((vp.2 vp.1).symm ▸ rest.mapPerm σ)

theorem GlobalQuadTrace.toHom_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) :
    (tr.mapPerm σ).toHom = (permFlipFunctor n σ).map tr.toHom := by
  induction tr with
  | nil H =>
    simp [GlobalQuadTrace.mapPerm, GlobalQuadTrace.toHom]
  | @cons Ha Hb q rqs hq rest ih =>
    simp only [GlobalQuadTrace.toHom, Functor.map_comp, ← ih]
    let vp := validGlobalFlip_mapPerm σ Ha q hq
    change AbstractFlipGroupoid.flipGen _ ≫ ((vp.2 vp.1).symm ▸ rest.mapPerm σ).toHom = _
    have he := vp.2 vp.1
    have hstep : ∀ {X : FlipTriangulation n (stdOuter n)}
        (hx : X = mapPermFlipTriangulation σ (stepGlobalFlip Ha q hq))
        (hs : IsSingleFlip (mapPermFlipTriangulation σ Ha) X)
        (tr_r : GlobalQuadTrace (mapPermFlipTriangulation σ (stepGlobalFlip Ha q hq))
          (rqs.map (mapQuad (coloringPerm n σ))) (mapPermFlipTriangulation σ Hb)),
        AbstractFlipGroupoid.flipGen hs ≫ (hx.symm ▸ tr_r).toHom =
          (permFlipFunctor n σ).map
            (AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip Ha q hq)) ≫ tr_r.toHom := by
      rintro _ rfl hs tr_r
      rw [permFlipFunctor_map_flipGen σ (isSingleFlip_stepGlobalFlip Ha q hq) hs]
      rfl
    exact hstep he _ _

/-- Support condition for a global quad `q`: all four vertices lie in `A`, and both diagonals
`(q.1, q.2.2.1)` and `(q.2.1, q.2.2.2)` touch the core subset `C`. -/
@[expose] def QuadSupportedOn {m : ℕ} (C A : Set (Fin m)) (q : Quad m) : Prop :=
  q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧
    (q.1 ∈ C ∨ q.2.2.1 ∈ C) ∧ (q.2.1 ∈ C ∨ q.2.2.2 ∈ C)

private lemma mk_ne_of_core_disjoint {m : ℕ} {C₁ A₂ : Set (Fin m)} (hdisj : Disjoint C₁ A₂)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin m}
    (h1 : a₁ ≠ b₁) (h2 : b₁ ≠ c₁) (h3 : c₁ ≠ a₁)
    (h4 : a₂ ≠ b₂) (h5 : b₂ ≠ c₂) (h6 : c₂ ≠ a₂)
    (hc : a₁ ∈ C₁ ∨ b₁ ∈ C₁ ∨ c₁ ∈ C₁) (ha : a₂ ∈ A₂ ∧ b₂ ∈ A₂ ∧ c₂ ∈ A₂) :
    OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3 ≠ OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6 := by
  intro heq
  rw [orientedTriangle_mk_eq_mk_iff] at heq
  have hd := Set.disjoint_left.mp hdisj
  rcases heq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hc with h | h | h
  exacts [hd h ha.1, hd h ha.2.1, hd h ha.2.2,
    hd h ha.2.1, hd h ha.2.2, hd h ha.1,
    hd h ha.2.2, hd h ha.1, hd h ha.2.1]

private lemma sym2_ne_of_core_disjoint {m : ℕ} {C₁ A₂ : Set (Fin m)} (hdisj : Disjoint C₁ A₂)
    {x₁ y₁ x₂ y₂ : Fin m} (hc : x₁ ∈ C₁ ∨ y₁ ∈ C₁) (ha : x₂ ∈ A₂ ∧ y₂ ∈ A₂) :
    s(x₁, y₁) ≠ s(x₂, y₂) := by
  intro heq
  have hd := Set.disjoint_left.mp hdisj
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with h | h
  exacts [hd h ha.1, hd h ha.2, hd h ha.2, hd h ha.1]

theorem commute_disjoint_flips {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {C₁ A₁ C₂ A₂ : Set (Fin (n + 3))} (hdisj : Disjoint C₁ A₂)
    {H : FlipTriangulation n outer} {q₁ q₂ : Quad (n + 3)}
    (hs₁ : QuadSupportedOn C₁ A₁ q₁) (hs₂ : QuadSupportedOn C₂ A₂ q₂)
    (hq₁ : ValidGlobalFlip H q₁) (hq₂ : ValidGlobalFlip H q₂) :
    ∃ (hq₂' : ValidGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂)
      (hq₁' : ValidGlobalFlip (stepGlobalFlip H q₂ hq₂) q₁)
      (hend : stepGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂ hq₂' =
        stepGlobalFlip (stepGlobalFlip H q₂ hq₂) q₁ hq₁'),
      AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip H q₁ hq₁) ≫
        AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip _ q₂ hq₂') =
      AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip H q₂ hq₂) ≫
        AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip _ q₁ hq₁') ≫
        eqToHomFlip hend.symm := by
  obtain ⟨_, _, _, _, hc1_uw, hc1_vz⟩ := hs₁
  obtain ⟨ha2_u, ha2_v, ha2_w, ha2_z, _, _⟩ := hs₂
  obtain ⟨huv1, hvw1, hwu1, hwz1, hzu1, hvz1, ht1_a, ht1_b, hnot1⟩ := id hq₁
  obtain ⟨huv2, hvw2, hwu2, hwz2, hzu2, hvz2, ht2_a, ht2_b, hnot2⟩ := id hq₂
  have ne_aa : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.1 huv1 hvw1 hwu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.1 huv2 hvw2 hwu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_v, ha2_w⟩
  have ne_ab : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.1 huv1 hvw1 hwu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.2.1 q₂.2.2.2 hwu2.symm hwz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_w, ha2_z⟩
  have ne_ba : OrientedTriangle.mk q₁.1 q₁.2.2.1 q₁.2.2.2 hwu1.symm hwz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.1 huv2 hvw2 hwu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inl)) ⟨ha2_u, ha2_v, ha2_w⟩
  have ne_bb : OrientedTriangle.mk q₁.1 q₁.2.2.1 q₁.2.2.2 hwu1.symm hwz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.2.1 q₂.2.2.2 hwu2.symm hwz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inl)) ⟨ha2_u, ha2_w, ha2_z⟩
  have ne_a'a' : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.2 huv1 hvz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.2 huv2 hvz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _ (Or.inr hc1_vz) ⟨ha2_u, ha2_v, ha2_z⟩
  have ne_a'b' : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.2 huv1 hvz1 hzu1 ≠
      OrientedTriangle.mk q₂.2.1 q₂.2.2.1 q₂.2.2.2 hvw2 hwz2 hvz2.symm :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _ (Or.inr hc1_vz) ⟨ha2_v, ha2_w, ha2_z⟩
  have ne_b'a' : OrientedTriangle.mk q₁.2.1 q₁.2.2.1 q₁.2.2.2 hvw1 hwz1 hvz1.symm ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.2 huv2 hvz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_vz.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_v, ha2_z⟩
  have ne_b'b' : OrientedTriangle.mk q₁.2.1 q₁.2.2.1 q₁.2.2.2 hvw1 hwz1 hvz1.symm ≠
      OrientedTriangle.mk q₂.2.1 q₂.2.2.1 q₂.2.2.2 hvw2 hwz2 hvz2.symm :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_vz.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_v, ha2_w, ha2_z⟩
  have ne_a'a : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.2 huv1 hvz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.1 huv2 hvw2 hwu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _ (Or.inr hc1_vz) ⟨ha2_u, ha2_v, ha2_w⟩
  have ne_a'b : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.2 huv1 hvz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.2.1 q₂.2.2.2 hwu2.symm hwz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _ (Or.inr hc1_vz) ⟨ha2_u, ha2_w, ha2_z⟩
  have ne_b'a : OrientedTriangle.mk q₁.2.1 q₁.2.2.1 q₁.2.2.2 hvw1 hwz1 hvz1.symm ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.1 huv2 hvw2 hwu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_vz.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_v, ha2_w⟩
  have ne_b'b : OrientedTriangle.mk q₁.2.1 q₁.2.2.1 q₁.2.2.2 hvw1 hwz1 hvz1.symm ≠
      OrientedTriangle.mk q₂.1 q₂.2.2.1 q₂.2.2.2 hwu2.symm hwz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_vz.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_w, ha2_z⟩
  have ne_aa' : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.1 huv1 hvw1 hwu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.2 huv2 hvz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_u, ha2_v, ha2_z⟩
  have ne_ab' : OrientedTriangle.mk q₁.1 q₁.2.1 q₁.2.2.1 huv1 hvw1 hwu1 ≠
      OrientedTriangle.mk q₂.2.1 q₂.2.2.1 q₂.2.2.2 hvw2 hwz2 hvz2.symm :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inr)) ⟨ha2_v, ha2_w, ha2_z⟩
  have ne_ba' : OrientedTriangle.mk q₁.1 q₁.2.2.1 q₁.2.2.2 hwu1.symm hwz1 hzu1 ≠
      OrientedTriangle.mk q₂.1 q₂.2.1 q₂.2.2.2 huv2 hvz2 hzu2 :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inl)) ⟨ha2_u, ha2_v, ha2_z⟩
  have ne_bb' : OrientedTriangle.mk q₁.1 q₁.2.2.1 q₁.2.2.2 hwu1.symm hwz1 hzu1 ≠
      OrientedTriangle.mk q₂.2.1 q₂.2.2.1 q₂.2.2.2 hvw2 hwz2 hvz2.symm :=
    mk_ne_of_core_disjoint hdisj _ _ _ _ _ _
      (hc1_uw.elim Or.inl (Or.inr ∘ Or.inl)) ⟨ha2_v, ha2_w, ha2_z⟩
  have ne_e_vz1_vz2 : s(q₁.2.1, q₁.2.2.2) ≠ s(q₂.2.1, q₂.2.2.2) :=
    sym2_ne_of_core_disjoint hdisj hc1_vz ⟨ha2_v, ha2_z⟩
  have hq₂' : ValidGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂ := by
    refine ⟨huv2, hvw2, hwu2, hwz2, hzu2, hvz2, ?_, ?_, ?_⟩
    · simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨ne_ba.symm, ne_aa.symm, ht2_a⟩)
    · simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨ne_bb.symm, ne_ab.symm, ht2_b⟩)
    · simp only [stepGlobalFlip, flipStrictTriangulation_edges, Finset.mem_insert, Finset.mem_erase,
        not_or, not_and]
      exact ⟨ne_e_vz1_vz2.symm, fun _ ↦ hnot2⟩
  have hq₁' : ValidGlobalFlip (stepGlobalFlip H q₂ hq₂) q₁ := by
    refine ⟨huv1, hvw1, hwu1, hwz1, hzu1, hvz1, ?_, ?_, ?_⟩
    · simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨ne_ab, ne_aa, ht1_a⟩)
    · simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr (Or.inr ⟨ne_bb, ne_ba, ht1_b⟩)
    · simp only [stepGlobalFlip, flipStrictTriangulation_edges, Finset.mem_insert, Finset.mem_erase,
        not_or, not_and]
      exact ⟨ne_e_vz1_vz2, fun _ ↦ hnot1⟩
  have hend : stepGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂ hq₂' =
      stepGlobalFlip (stepGlobalFlip H q₂ hq₂) q₁ hq₁' := by
    apply FlipTriangulation.ext
    apply extStrictTriangulation ((stepGlobalFlip _ _ hq₂').outer_eq.trans
      (stepGlobalFlip _ _ hq₁').outer_eq.symm)
    ext t
    simp only [stepGlobalFlip, flipStrictTriangulation_tris, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨hn2b, hn2a, rfl | rfl | ⟨hn1b, hn1a, ht⟩⟩)
      · exact Or.inr (Or.inr ⟨ne_ba'.symm, ne_aa'.symm, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨ne_bb'.symm, ne_ab'.symm, Or.inr (Or.inl rfl)⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hn1b, hn1a, Or.inr (Or.inr ⟨hn2b, hn2a, ht⟩)⟩)
    · rintro (rfl | rfl | ⟨hn1b, hn1a, rfl | rfl | ⟨hn2b, hn2a, ht⟩⟩)
      · exact Or.inr (Or.inr ⟨ne_a'b, ne_a'a, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨ne_b'b, ne_b'a, Or.inr (Or.inl rfl)⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hn2b, hn2a, Or.inr (Or.inr ⟨hn1b, hn1a, ht⟩)⟩)
  refine ⟨hq₂', hq₁', hend, ?_⟩
  have hp1 := isFlipPair_stepGlobalFlip H q₁ hq₁
  have hp2 := isFlipPair_stepGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂ hq₂'
  have hp3 := isFlipPair_stepGlobalFlip H q₂ hq₂
  have hp4_raw := isFlipPair_stepGlobalFlip (stepGlobalFlip H q₂ hq₂) q₁ hq₁'
  have hsq : IsDisjointFlipSquare H (stepGlobalFlip H q₁ hq₁) (stepGlobalFlip H q₂ hq₂)
      (stepGlobalFlip (stepGlobalFlip H q₁ hq₁) q₂ hq₂') := by
    refine ⟨q₁.1, q₁.2.1, q₁.2.2.1, q₁.2.2.2, q₂.1, q₂.2.1, q₂.2.2.1, q₂.2.2.2,
      huv1, hvw1, hwu1, hwz1, hzu1, huv2, hvw2, hwu2, hwz2, hzu2, ?_,
      hp1, hp2, hp3, hend ▸ hp4_raw⟩
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [ne_aa, ne_ab, ne_ba, ne_bb]
  have hcomm := AbstractFlipGroupoid.rel_far_commute
    (isSingleFlip_stepGlobalFlip H q₁ hq₁)
    (isSingleFlip_stepGlobalFlip _ q₂ hq₂')
    (isSingleFlip_stepGlobalFlip H q₂ hq₂)
    (hend ▸ isSingleFlip_stepGlobalFlip _ q₁ hq₁')
    hsq
  rw [hcomm]
  congr 1
  have hcast : ∀ {X Y : FlipTriangulation n outer} (hxy : X = Y)
      (hs : IsSingleFlip (stepGlobalFlip H q₂ hq₂) Y),
      AbstractFlipGroupoid.flipGen (hxy ▸ hs) =
        AbstractFlipGroupoid.flipGen hs ≫ eqToHomFlip hxy.symm := by
    rintro _ _ rfl hs; simp
  exact hcast hend _

private theorem commute_single_with_trace {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {C₁ A₁ C₂ A₂ : Set (Fin (n + 3))} (hdisj : Disjoint C₁ A₂)
    {H H₂ : FlipTriangulation n outer} {q₁ : Quad (n + 3)} {qs₂ : List (Quad (n + 3))}
    (hs₁ : QuadSupportedOn C₁ A₁ q₁) (hs₂ : ∀ q ∈ qs₂, QuadSupportedOn C₂ A₂ q)
    (hq₁ : ValidGlobalFlip H q₁) (tr₂ : GlobalQuadTrace H qs₂ H₂) :
    ∃ (H₃ : FlipTriangulation n outer)
      (tr₂' : GlobalQuadTrace (stepGlobalFlip H q₁ hq₁) qs₂ H₃)
      (hq₁' : ValidGlobalFlip H₂ q₁)
      (hend : H₃ = stepGlobalFlip H₂ q₁ hq₁'),
      AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip H q₁ hq₁) ≫ tr₂'.toHom =
        tr₂.toHom ≫ AbstractFlipGroupoid.flipGen (isSingleFlip_stepGlobalFlip H₂ q₁ hq₁') ≫
          eqToHomFlip hend.symm := by
  induction tr₂ with
  | nil H =>
    exact ⟨stepGlobalFlip H q₁ hq₁, .nil _, hq₁, rfl, by simp [GlobalQuadTrace.toHom]⟩
  | @cons Ha Hb q₂ rqs₂ hq₂ rest ih =>
    have hq2_supp := hs₂ q₂ List.mem_cons_self
    have hrqs_supp := fun q hq ↦ hs₂ q (List.mem_cons_of_mem _ hq)
    obtain ⟨hq₂', hq₁_mid, hend_mid, hcomm_step⟩ :=
      commute_disjoint_flips hdisj hs₁ hq2_supp hq₁ hq₂
    obtain ⟨H₃, tr_rest, hq₁_end, hend_end, ih_hom⟩ := ih hrqs_supp hq₁_mid
    let tr_cast : GlobalQuadTrace (stepGlobalFlip (stepGlobalFlip Ha q₁ hq₁) q₂ hq₂') rqs₂ H₃ :=
      hend_mid ▸ tr_rest
    refine ⟨H₃, .cons hq₂' tr_cast, hq₁_end, hend_end, ?_⟩
    have htr_hom : ∀ {X Y : FlipTriangulation n outer} (hxy : X = Y)
        (t : GlobalQuadTrace Y rqs₂ H₃),
        (hxy ▸ t : GlobalQuadTrace X rqs₂ H₃).toHom = eqToHomFlip hxy ≫ t.toHom := by
      rintro _ _ rfl _; simp
    simp only [GlobalQuadTrace.toHom, ← Category.assoc]
    rw [hcomm_step, htr_hom hend_mid tr_rest]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHomFlip hend_mid.symm), eqToHomFlip_trans, eqToHomFlip_refl,
      Category.id_comp, ih_hom]

/-- Two `GlobalQuadTrace`s whose flip quads satisfy disjoint support (`Disjoint C₁ A₂`) commute in
`AbstractFlipGroupoid`. -/
theorem commute_disjoint_quad_traces {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {C₁ A₁ C₂ A₂ : Set (Fin (n + 3))} (hdisj : Disjoint C₁ A₂)
    {H H₁ H₂ H₁₂ H₂₁ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))}
    (hs₁ : ∀ q ∈ qs₁, QuadSupportedOn C₁ A₁ q)
    (hs₂ : ∀ q ∈ qs₂, QuadSupportedOn C₂ A₂ q)
    (tr₁ : GlobalQuadTrace H qs₁ H₁)
    (tr₂' : GlobalQuadTrace H₁ qs₂ H₁₂)
    (tr₂ : GlobalQuadTrace H qs₂ H₂)
    (tr₁' : GlobalQuadTrace H₂ qs₁ H₂₁) :
    ∃ hend : H₁₂ = H₂₁,
      (tr₁.append tr₂').toHom = (tr₂.append tr₁').toHom ≫ eqToHomFlip hend.symm := by
  have hex : ∀ {Ha Hb Hc : FlipTriangulation n outer} {l₁ : List (Quad (n + 3))}
      (t₁ : GlobalQuadTrace Ha l₁ Hb),
      (∀ q ∈ l₁, QuadSupportedOn C₁ A₁ q) →
      ∀ (t₂ : GlobalQuadTrace Ha qs₂ Hc),
      ∃ (H_end : FlipTriangulation n outer)
        (u₂ : GlobalQuadTrace Hb qs₂ H_end) (u₁ : GlobalQuadTrace Hc l₁ H_end),
        (t₁.append u₂).toHom = (t₂.append u₁).toHom := by
    intro Ha Hb Hc l₁ t₁ ht₁_supp
    induction t₁ generalizing Hc with
    | nil H =>
      intro t₂
      exact ⟨Hc, t₂, .nil Hc, by simp [GlobalQuadTrace.append, GlobalQuadTrace.toHom]⟩
    | @cons H_cur H_end1 q₁ rqs₁ hq₁ rest₁ ih =>
      intro t₂
      have hq1_supp := ht₁_supp q₁ List.mem_cons_self
      have hrqs1_supp := fun q hq ↦ ht₁_supp q (List.mem_cons_of_mem _ hq)
      obtain ⟨H_mid, tr₂_mid, hq₁_after, hend_mid, hcomm1⟩ :=
        commute_single_with_trace hdisj hq1_supp hs₂ hq₁ t₂
      obtain ⟨H_end, u₂, u₁_rest, ih_hom⟩ := ih hrqs1_supp tr₂_mid
      let u₁_cast : GlobalQuadTrace (stepGlobalFlip Hc q₁ hq₁_after) rqs₁ H_end :=
        hend_mid ▸ u₁_rest
      refine ⟨H_end, u₂, .cons hq₁_after u₁_cast, ?_⟩
      have htr_hom : ∀ {X Y : FlipTriangulation n outer} (hxy : X = Y)
          (t : GlobalQuadTrace X rqs₁ H_end),
          (hxy ▸ t : GlobalQuadTrace Y rqs₁ H_end).toHom = eqToHomFlip hxy.symm ≫ t.toHom := by
        rintro _ _ rfl _; simp
      rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append] at ih_hom ⊢
      simp only [GlobalQuadTrace.toHom, Category.assoc]
      rw [ih_hom, ← Category.assoc (AbstractFlipGroupoid.flipGen _), hcomm1,
        htr_hom hend_mid u₁_rest]
      simp [Category.assoc]
  obtain ⟨H_end, u₂, u₁, hhom⟩ := hex tr₁ hs₁ tr₂
  obtain ⟨e12, h12⟩ := tr₂'.unique_end u₂
  obtain ⟨e21, h21⟩ := tr₁'.unique_end u₁
  refine ⟨e12.trans e21.symm, ?_⟩
  rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append, h12, h21]
  have hh := hhom
  rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append] at hh
  rw [← Category.assoc, hh]
  cases e12; cases e21; simp

end Papers.arxiv_2606_20473

end
