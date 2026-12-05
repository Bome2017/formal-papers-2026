module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Bartłomiej Bosek, Yann
   Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna
   Zych-Pawlewicz, "Online and Incremental Fractional Vertex Cover on Trees", arXiv:2608.24630,
   https://arxiv.org/abs/2608.24630, DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24630.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1: The `3/2`-Competitive Half-Integral Algorithm `TwoChildRule`

This module formalizes Section 3.1 (lines 422–544) of `arXiv:2608.24630`
("Online and Incremental Fractional Vertex Cover on Trees"):

- `twoChildCover` / `twoChildTreeCover`: Algorithm 2 (`alg:leftfirst`, lines 436–453),
  defined on any rooted forest and specialized to any rooted tree.
- `twoChildCover_isHalfIntegral`, `twoChildCover_isIncrementalFracVertexCover`:
  Observation 1 (lines 455–464) — `TwoChildRule` produces a valid increasing half-integral
  fractional vertex cover.
- `twoChildCover_leaf_eq_half`, `twoChildCover_one_child_eq_zero`:
  Observation 2 (`obs:upper_bound`, `obs:leaf`, `obs:one_child`, lines 469–489).
- `twoChild_competitive` / `twoChildTree_competitive`: Theorem (lines 493–535) —
  `TwoChildRule` is `3/2`-competitive on forests and trees, proved via the paper's `3/2` budget
  redistribution from an optimal integral vertex cover `C*`.
- `IntegralThreeHalvesConjecture`: Conjecture (lines 541–543) on the existence of an integral
  `3/2`-competitive incremental vertex cover algorithm on forests.
-/

public section

namespace Papers.arxiv_2608_24630

open SimpleGraph

section TwoChild

variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

/-! ### Parent-Child Orientation of Arriving Edges -/

private lemma exists_oriented_endpoints (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (i : Fin m) :
    ∃ pc : V × V, ord.edge i = s(pc.1, pc.2) ∧ IsForestParent G roots pc.1 pc.2 := by
  have he : ord.edge i ∈ G.edgeSet := ord.mem_edgeSet i
  rcases h : ord.edge i with ⟨u, v⟩
  rw [h] at he
  have hadj : G.Adj u v := he
  rcases (adj_iff_isForestParent_or hG hroots).mp hadj with hpc | hpc
  · exact ⟨(u, v), rfl, hpc⟩
  · exact ⟨(v, u), Sym2.eq_swap, hpc⟩

/-- The parent endpoint `p` of the `i`-th arriving edge `e_i = (p, c)` in a rooted forest. -/
noncomputable def edgeParent (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (i : Fin m) : V :=
  (Classical.choose (exists_oriented_endpoints hG hroots ord i)).1

/-- The child endpoint `c` of the `i`-th arriving edge `e_i = (p, c)` in a rooted forest. -/
noncomputable def edgeChild (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (i : Fin m) : V :=
  (Classical.choose (exists_oriented_endpoints hG hroots ord i)).2

/-- Specification of `edgeParent` and `edgeChild`: `ord.edge i = s(p, c)` with `p` parent of `c`. -/
theorem edgeParent_edgeChild_spec (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (i : Fin m) :
    ord.edge i = s(edgeParent hG hroots ord i, edgeChild hG hroots ord i) ∧
    IsForestParent G roots (edgeParent hG hroots ord i) (edgeChild hG hroots ord i) :=
  Classical.choose_spec (exists_oriented_endpoints hG hroots ord i)

/-- Uniqueness of the `(parent, child)` orientation of edge `i`. -/
theorem edgeParent_edgeChild_eq (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {i : Fin m} {p c : V}
    (he : ord.edge i = s(p, c)) (hpc : IsForestParent G roots p c) :
    edgeParent hG hroots ord i = p ∧ edgeChild hG hroots ord i = c := by
  obtain ⟨he', hpc'⟩ := edgeParent_edgeChild_spec hG hroots ord i
  have hsym : s(edgeParent hG hroots ord i, edgeChild hG hroots ord i) = s(p, c) :=
    he'.symm.trans he
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1, h2] at hpc'
    exact hpc.not_symm hpc'

/-- Distinct edges in a rooted forest have distinct child endpoints. -/
theorem edgeChild_injective (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) :
    Function.Injective (edgeChild hG hroots ord) := by
  intro i₁ i₂ hEq
  obtain ⟨he1, hpc1⟩ := edgeParent_edgeChild_spec hG hroots ord i₁
  obtain ⟨he2, hpc2⟩ := edgeParent_edgeChild_spec hG hroots ord i₂
  rw [hEq] at hpc1 he1
  have hp : edgeParent hG hroots ord i₁ = edgeParent hG hroots ord i₂ :=
    hpc1.unique hG hroots hpc2
  rw [hp] at he1
  exact ord.injective (he1.trans he2.symm)

/-! ### Definition of `TwoChildRule` (Algorithm 2, `alg:leftfirst`, lines 436–453) -/

/-- Predicate asserting that vertex `v` has at least two children in `G_t = ord.prefixGraph t`. -/
def hasTwoChildrenAt (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (t : ℕ) (v : V) : Prop :=
  ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ i₁.val < t ∧ i₂.val < t ∧
    edgeParent hG hroots ord i₁ = v ∧ edgeParent hG hroots ord i₂ = v

/-- Lookahead predicate (Algorithm 2, line 6): starting at step index `t`, vertex `p` receives
another child strictly before vertex `c` receives any child (treating "never" as `+∞`). -/
def getsChildBefore (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (t : ℕ) (p c : V) : Prop :=
  ∃ j : Fin m, t ≤ j.val ∧ edgeParent hG hroots ord j = p ∧
    ∀ k : Fin m, t ≤ k.val → edgeParent hG hroots ord k = c → j.val < k.val

/-- Single-step weight update of `TwoChildRule` (Algorithm 2, lines 5–10). -/
noncomputable def twoChildStep (p c : V) (cond : Bool) (y : V → ℝ) (v : V) : ℝ := by
  classical
  exact
    if y p + y c < 1 then
      if cond then (if v = p then 1 else y v)
      else (if v = c then 1 / 2 else if v = p then 1 / 2 else y v)
    else y v

private lemma twoChildStep_of_not_lt {p c : V} {cond : Bool} {y : V → ℝ}
    (hge : ¬ (y p + y c < 1)) (v : V) : twoChildStep p c cond y v = y v := by
  classical
  unfold twoChildStep
  simp [hge]

private lemma twoChildStep_true [DecidableEq V] {p c : V} {y : V → ℝ}
    (hlt : y p + y c < 1) (v : V) :
    twoChildStep p c true y v = if v = p then 1 else y v := by
  classical
  unfold twoChildStep
  simp only [hlt, ↓reduceIte]
  split_ifs <;> rfl

private lemma twoChildStep_false [DecidableEq V] {p c : V} {y : V → ℝ}
    (hlt : y p + y c < 1) (v : V) :
    twoChildStep p c false y v = if v = c then 1 / 2 else if v = p then 1 / 2 else y v := by
  classical
  unfold twoChildStep
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- Recursive auxiliary definition of `TwoChildRule` at step `t ≤ m`. -/
noncomputable def twoChildCoverAux (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) : (t : ℕ) → t ≤ m → V → ℝ
  | 0, _ => fun _ ↦ 0
  | t + 1, ht => by
      classical
      let yPrev := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
      let i : Fin m := ⟨t, ht⟩
      let p := edgeParent hG hroots ord i
      let c := edgeChild hG hroots ord i
      let cond :=
        hasTwoChildrenAt hG hroots ord (t + 1) p ∨
        (getsChildBefore hG hroots ord (t + 1) p c ∧ yPrev c = 0)
      exact twoChildStep p c (decide cond) yPrev

/-- The sequence of half-integral vertex covers produced by `TwoChildRule` on a rooted forest
(Algorithm 2, `alg:leftfirst`, lines 436–453). -/
noncomputable def twoChildCover (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (t : Fin (m + 1)) (v : V) : ℝ :=
  twoChildCoverAux hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v

/-- Tree specialization of `TwoChildRule`: root the tree `T` at an arbitrary vertex `root`
(Algorithm 2, line 1). -/
noncomputable def twoChildTreeCover {T : SimpleGraph V} (hT : T.IsTree) (root : V)
    (ord : EdgeOrder T m) (t : Fin (m + 1)) (v : V) : ℝ :=
  twoChildCover hT.isAcyclic (roots := fun _ ↦ root)
    (fun C ↦ C.ind (fun w ↦ ConnectedComponent.sound (hT.connected root w))) ord t v

/-! ### Step Equations and Half-Integrality -/

private lemma twoChildCoverAux_zero (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (v : V) :
    twoChildCoverAux hG hroots ord 0 (Nat.zero_le m) v = 0 :=
  rfl

private lemma twoChildCoverAux_halfIntegral (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) :
    ∀ (t : ℕ) (ht : t ≤ m) (v : V),
      twoChildCoverAux hG hroots ord t ht v = 0 ∨
      twoChildCoverAux hG hroots ord t ht v = 1 / 2 ∨
      twoChildCoverAux hG hroots ord t ht v = 1 := by
  classical
  intro t
  induction t with
  | zero => intro _ v; exact Or.inl rfl
  | succ t ih =>
    intro ht v
    have hprev := ih (Nat.le_of_succ_le ht)
    set y := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
    set p := edgeParent hG hroots ord ⟨t, ht⟩
    set c := edgeChild hG hroots ord ⟨t, ht⟩
    change twoChildStep p c _ y v = 0 ∨ twoChildStep p c _ y v = 1 / 2 ∨
      twoChildStep p c _ y v = 1
    by_cases hlt : y p + y c < 1
    · cases hcond : decide (hasTwoChildrenAt hG hroots ord (t + 1) p ∨
        (getsChildBefore hG hroots ord (t + 1) p c ∧ y c = 0))
      · rw [twoChildStep_false hlt]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact hprev v
      · rw [twoChildStep_true hlt]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact hprev v
    · rw [twoChildStep_of_not_lt hlt]
      exact hprev v

/-- `TwoChildRule` produces half-integral vertex weights in `{0, 1/2, 1}`. -/
theorem twoChildCover_isHalfIntegral (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) :
    IsHalfIntegralCover (twoChildCover hG hroots ord) :=
  isHalfIntegralCover_iff.mpr fun t v ↦
    twoChildCoverAux_halfIntegral hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v

private lemma twoChildCoverAux_step_mono (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t + 1 ≤ m) (v : V) :
    twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht) v ≤
      twoChildCoverAux hG hroots ord (t + 1) ht v := by
  classical
  set y := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
  set p := edgeParent hG hroots ord ⟨t, ht⟩
  set c := edgeChild hG hroots ord ⟨t, ht⟩
  have hy_half : ∀ x, y x = 0 ∨ y x = 1 / 2 ∨ y x = 1 :=
    twoChildCoverAux_halfIntegral hG hroots ord t (Nat.le_of_succ_le ht)
  have hy_bounds : ∀ x, 0 ≤ y x ∧ y x ≤ 1 := by
    intro x
    rcases hy_half x with h | h | h <;> rw [h] <;> constructor <;> norm_num
  change y v ≤ twoChildStep p c _ y v
  by_cases hlt : y p + y c < 1
  · cases decide (hasTwoChildrenAt hG hroots ord (t + 1) p ∨
      (getsChildBefore hG hroots ord (t + 1) p c ∧ y c = 0))
    · rw [twoChildStep_false hlt]
      have hyp_le : y p ≤ 1 / 2 := by
        rcases hy_half p with h | h | h
        · linarith
        · linarith
        · linarith [(hy_bounds c).1]
      have hyc_le : y c ≤ 1 / 2 := by
        rcases hy_half c with h | h | h
        · linarith
        · linarith
        · linarith [(hy_bounds p).1]
      split_ifs with hvc hvp
      · subst hvc; exact hyc_le
      · subst hvp; exact hyp_le
      · exact le_rfl
    · rw [twoChildStep_true hlt]
      split_ifs with hvp
      · exact (hy_bounds v).2
      · exact le_rfl
  · rw [twoChildStep_of_not_lt hlt]

private lemma twoChildCoverAux_mono (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) (v : V) :
    twoChildCoverAux hG hroots ord s (hst.trans ht) v ≤
      twoChildCoverAux hG hroots ord t ht v := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs; exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le ht)).trans
        (twoChildCoverAux_step_mono hG hroots ord ht v)

private lemma twoChildCoverAux_step_covers (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t + 1 ≤ m) :
    1 ≤ twoChildCoverAux hG hroots ord (t + 1) ht (edgeParent hG hroots ord ⟨t, ht⟩) +
      twoChildCoverAux hG hroots ord (t + 1) ht (edgeChild hG hroots ord ⟨t, ht⟩) := by
  classical
  set y := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
  set p := edgeParent hG hroots ord ⟨t, ht⟩
  set c := edgeChild hG hroots ord ⟨t, ht⟩
  have hpc : p ≠ c := (edgeParent_edgeChild_spec hG hroots ord ⟨t, ht⟩).2.ne
  have hyc_nn : 0 ≤ y c := by
    rcases twoChildCoverAux_halfIntegral hG hroots ord t (Nat.le_of_succ_le ht) c with h | h | h
    · change y c = 0 at h; linarith
    · change y c = 1 / 2 at h; linarith
    · change y c = 1 at h; linarith
  change 1 ≤ twoChildStep p c _ y p + twoChildStep p c _ y c
  by_cases hlt : y p + y c < 1
  · cases decide (hasTwoChildrenAt hG hroots ord (t + 1) p ∨
      (getsChildBefore hG hroots ord (t + 1) p c ∧ y c = 0))
    · rw [twoChildStep_false hlt, twoChildStep_false hlt]
      simp only [hpc, ↓reduceIte]
      norm_num
    · rw [twoChildStep_true hlt, twoChildStep_true hlt]
      simp only [hpc.symm, ↓reduceIte]
      linarith
  · rw [twoChildStep_of_not_lt hlt, twoChildStep_of_not_lt hlt]
    linarith

/-- **Section 3.1, Observation 1 (lines 455–464)**: `TwoChildRule` is correct, i.e.,
it produces a valid increasing fractional vertex cover sequence for `(G, ord)`. -/
theorem twoChildCover_isIncrementalFracVertexCover (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) :
    IsIncrementalFracVertexCover ord (twoChildCover hG hroots ord) := by
  rw [isIncrementalFracVertexCover_iff]
  refine ⟨fun t ↦ isFracVertexCover_iff.mpr ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩, fun s t hst v ↦ ?_⟩
  · change 0 ≤ twoChildCoverAux hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v ∧
      twoChildCoverAux hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v ≤ 1
    rcases twoChildCoverAux_halfIntegral hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v with
      h | h | h <;> rw [h] <;> constructor <;> norm_num
  · rw [ord.prefixGraph_adj_iff] at hadj
    obtain ⟨i, hit, hei⟩ := hadj
    have hcov := twoChildCoverAux_step_covers hG hroots ord i.isLt
    have hmono1 := twoChildCoverAux_mono hG hroots ord (Nat.succ_le_of_lt hit)
      (Nat.lt_succ_iff.mp t.isLt) (edgeParent hG hroots ord i)
    have hmono2 := twoChildCoverAux_mono hG hroots ord (Nat.succ_le_of_lt hit)
      (Nat.lt_succ_iff.mp t.isLt) (edgeChild hG hroots ord i)
    have hsym : s(edgeParent hG hroots ord i, edgeChild hG hroots ord i) = s(u, v) :=
      (edgeParent_edgeChild_spec hG hroots ord i).1.symm.trans hei
    change 1 ≤ twoChildCoverAux hG hroots ord t.val _ u +
      twoChildCoverAux hG hroots ord t.val _ v
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; linarith
    · rw [← h1, ← h2]; linarith
  · exact twoChildCoverAux_mono hG hroots ord hst (Nat.lt_succ_iff.mp t.isLt) v

/-- Tree specialization of Observation 1. -/
theorem twoChildTreeCover_isIncrementalFracVertexCover {T : SimpleGraph V} (hT : T.IsTree)
    (root : V) (ord : EdgeOrder T m) :
    IsIncrementalFracVertexCover ord (twoChildTreeCover hT root ord) :=
  twoChildCover_isIncrementalFracVertexCover hT.isAcyclic _ ord

/-! ### Structural Analysis for Observation 2 (`obs:upper_bound`, lines 469–489) -/

private lemma twoChildCoverAux_unchanged_of_ne (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t + 1 ≤ m) {v : V}
    (hp : v ≠ edgeParent hG hroots ord ⟨t, ht⟩) (hc : v ≠ edgeChild hG hroots ord ⟨t, ht⟩) :
    twoChildCoverAux hG hroots ord (t + 1) ht v =
      twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht) v := by
  classical
  set y := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
  change twoChildStep _ _ _ y v = y v
  by_cases hlt : y (edgeParent hG hroots ord ⟨t, ht⟩) + y (edgeChild hG hroots ord ⟨t, ht⟩) < 1
  · cases decide (hasTwoChildrenAt hG hroots ord (t + 1) (edgeParent hG hroots ord ⟨t, ht⟩) ∨
      (getsChildBefore hG hroots ord (t + 1) (edgeParent hG hroots ord ⟨t, ht⟩)
        (edgeChild hG hroots ord ⟨t, ht⟩) ∧ y (edgeChild hG hroots ord ⟨t, ht⟩) = 0))
    · rw [twoChildStep_false hlt]; simp [hc, hp]
    · rw [twoChildStep_true hlt]; simp [hp]
  · rw [twoChildStep_of_not_lt hlt]

private lemma twoChildCoverAux_eq_one_unchanged_of_ne_parent (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t + 1 ≤ m) {v : V}
    (hp : v ≠ edgeParent hG hroots ord ⟨t, ht⟩)
    (h1 : twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht) v = 1 / 2) :
    twoChildCoverAux hG hroots ord (t + 1) ht v = 1 / 2 := by
  classical
  set y := twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht)
  change twoChildStep _ _ _ y v = 1 / 2
  by_cases hlt : y (edgeParent hG hroots ord ⟨t, ht⟩) + y (edgeChild hG hroots ord ⟨t, ht⟩) < 1
  · cases decide (hasTwoChildrenAt hG hroots ord (t + 1) (edgeParent hG hroots ord ⟨t, ht⟩) ∨
      (getsChildBefore hG hroots ord (t + 1) (edgeParent hG hroots ord ⟨t, ht⟩)
        (edgeChild hG hroots ord ⟨t, ht⟩) ∧ y (edgeChild hG hroots ord ⟨t, ht⟩) = 0))
    · rw [twoChildStep_false hlt]
      by_cases hvc : v = edgeChild hG hroots ord ⟨t, ht⟩ <;> simp [hvc, hp, h1]
    · rw [twoChildStep_true hlt]
      simp [hp, h1]
  · rw [twoChildStep_of_not_lt hlt]
    exact h1

private lemma twoChildCoverAux_eq_zero_of_no_edge (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t ≤ m) {v : V}
    (hno : ∀ i : Fin m, i.val < t →
      edgeParent hG hroots ord i ≠ v ∧ edgeChild hG hroots ord i ≠ v) :
    twoChildCoverAux hG hroots ord t ht v = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlast := hno ⟨t, ht⟩ (Nat.lt_succ_self t)
    rw [twoChildCoverAux_unchanged_of_ne hG hroots ord ht hlast.1.symm hlast.2.symm]
    exact ih (Nat.le_of_succ_le ht) (fun i hi ↦ hno i (Nat.lt_succ_of_lt hi))

private lemma exists_step_became_pos (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t ≤ m) {v : V}
    (hpos : twoChildCoverAux hG hroots ord t ht v ≠ 0) :
    ∃ s : Fin m, s.val < t ∧
      twoChildCoverAux hG hroots ord s.val (Nat.le_of_lt s.isLt) v = 0 ∧
      twoChildCoverAux hG hroots ord (s.val + 1) s.isLt v ≠ 0 := by
  induction t with
  | zero => exact absurd rfl hpos
  | succ t ih =>
    by_cases hprev : twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht) v = 0
    · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, hprev, hpos⟩
    · obtain ⟨s, hst, hs0, hs1⟩ := ih (Nat.le_of_succ_le ht) hprev
      exact ⟨s, Nat.lt_succ_of_lt hst, hs0, hs1⟩

private lemma exists_step_became_one (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) {t : ℕ} (ht : t ≤ m) {v : V}
    (hone : twoChildCoverAux hG hroots ord t ht v = 1) :
    ∃ s : Fin m, s.val < t ∧
      twoChildCoverAux hG hroots ord s.val (Nat.le_of_lt s.isLt) v ≠ 1 ∧
      twoChildCoverAux hG hroots ord (s.val + 1) s.isLt v = 1 := by
  induction t with
  | zero =>
    rw [twoChildCoverAux_zero] at hone
    norm_num at hone
  | succ t ih =>
    by_cases hprev : twoChildCoverAux hG hroots ord t (Nat.le_of_succ_le ht) v = 1
    · obtain ⟨s, hst, hs0, hs1⟩ := ih (Nat.le_of_succ_le ht) hprev
      exact ⟨s, Nat.lt_succ_of_lt hst, hs0, hs1⟩
    · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, hprev, hone⟩

/-- **Section 3.1, Observation 2(a) (`obs:leaf`, line 472)**:
If vertex `u` has no children in `G_t` and `y_u^(t) ≠ 0`, then `y_u^(t) = 1/2`, `u` has a parent
`p` in `G_t`, `u` has no siblings in `G_t`, and `y_p^(t) = 1/2`. -/
theorem twoChildCover_leaf_eq_half (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (t : Fin (m + 1)) {u : V}
    (hleaf : ∀ c : V, ¬ ((ord.prefixGraph t.val).Adj u c ∧ IsForestParent G roots u c))
    (hpos : twoChildCover hG hroots ord t u ≠ 0) :
    twoChildCover hG hroots ord t u = 1 / 2 ∧
    ∃ p : V, (ord.prefixGraph t.val).Adj p u ∧ IsForestParent G roots p u ∧
      (∀ c' : V, (ord.prefixGraph t.val).Adj p c' → IsForestParent G roots p c' → c' = u) ∧
      twoChildCover hG hroots ord t p = 1 / 2 := by
  classical
  have ht : t.val ≤ m := Nat.lt_succ_iff.mp t.isLt
  have hno_parent_u : ∀ i : Fin m, i.val < t.val → edgeParent hG hroots ord i ≠ u := by
    intro i hi hpu
    obtain ⟨hei, hpci⟩ := edgeParent_edgeChild_spec hG hroots ord i
    rw [hpu] at hei hpci
    have hadj : (ord.prefixGraph t.val).Adj u (edgeChild hG hroots ord i) :=
      (ord.prefixGraph_adj_iff t.val).mpr ⟨i, hi, hei⟩
    exact hleaf (edgeChild hG hroots ord i) ⟨hadj, hpci⟩
  obtain ⟨s, hst, hs0, hs1⟩ := exists_step_became_pos hG hroots ord ht hpos
  -- At step s, u cannot be edgeParent s, so u must be edgeChild s
  have hpu_ne : u ≠ edgeParent hG hroots ord s := (hno_parent_u s hst).symm
  have hcu : u = edgeChild hG hroots ord s := by
    by_contra hne
    have heq := twoChildCoverAux_unchanged_of_ne hG hroots ord s.isLt hpu_ne hne
    exact hs1 (heq.trans hs0)
  set p := edgeParent hG hroots ord s
  have hpc : IsForestParent G roots p u := by
    rw [hcu]; exact (edgeParent_edgeChild_spec hG hroots ord s).2
  have hp_ne_u : p ≠ u := hpc.ne
  -- Analyze step s: since u = edgeChild s changed from 0 to ≠ 0, line 5 was true and line 6 false
  have hstep_branch :
      twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = 1 / 2 ∧
      twoChildCoverAux hG hroots ord (s.val + 1) s.isLt p = 1 / 2 ∧
      ¬ hasTwoChildrenAt hG hroots ord (s.val + 1) p ∧
      ¬ getsChildBefore hG hroots ord (s.val + 1) p u := by
    set y0 := twoChildCoverAux hG hroots ord s.val (Nat.le_of_lt s.isLt)
    let cond :=
      hasTwoChildrenAt hG hroots ord (s.val + 1) p ∨
      (getsChildBefore hG hroots ord (s.val + 1) p u ∧ y0 u = 0)
    have hstep_eq : ∀ v, twoChildCoverAux hG hroots ord (s.val + 1) s.isLt v =
        twoChildStep p u (decide cond) y0 v := by
      intro v
      change twoChildStep (edgeParent hG hroots ord ⟨s.val, s.isLt⟩)
        (edgeChild hG hroots ord ⟨s.val, s.isLt⟩) _ y0 v = _
      have hs_eta : (⟨s.val, s.isLt⟩ : Fin m) = s := Fin.eta s s.isLt
      simp only [hs_eta]
      congr 1
      · exact hcu.symm
      · apply decide_eq_decide.mpr
        simp only [p, ← hcu, cond, y0]
    have hlt : y0 p + y0 u < 1 := by
      by_contra hge
      have : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = y0 u := by
        rw [hstep_eq, twoChildStep_of_not_lt hge]
      exact hs1 (this.trans hs0)
    have hnotcond : ¬ cond := by
      intro hc
      have : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = y0 u := by
        rw [hstep_eq, decide_eq_true hc, twoChildStep_true hlt]
        simp [hp_ne_u.symm]
      exact hs1 (this.trans hs0)
    have hu_half : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = 1 / 2 := by
      rw [hstep_eq, decide_eq_false hnotcond, twoChildStep_false hlt]
      simp
    have hp_half : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt p = 1 / 2 := by
      rw [hstep_eq, decide_eq_false hnotcond, twoChildStep_false hlt]
      simp [hp_ne_u]
    refine ⟨hu_half, hp_half, fun h2 ↦ hnotcond (Or.inl h2), fun hg ↦ hnotcond (Or.inr ⟨hg, hs0⟩)⟩
  obtain ⟨hu_s, hp_s, hnot2, hnotbef⟩ := hstep_branch
  -- No edge with parent p arrives strictly after s and before t
  have hno_p_after : ∀ j : Fin m, s.val + 1 ≤ j.val → j.val < t.val →
      edgeParent hG hroots ord j ≠ p := by
    intro j hj1 hjt hjp
    apply hnotbef
    refine ⟨j, hj1, hjp, fun k hk1 hku ↦ ?_⟩
    by_contra hle
    have hkt : k.val < t.val := lt_of_le_of_lt (Nat.le_of_not_lt hle) hjt
    exact hno_parent_u k hkt hku
  -- No edge with parent p arrives before s either (since ¬ hasTwoChildrenAt (s+1) p)
  have hno_p_before : ∀ j : Fin m, j.val < s.val → edgeParent hG hroots ord j ≠ p := by
    intro j hjs hjp
    apply hnot2
    refine ⟨j, s, fun heq ↦ by rw [heq] at hjs; exact Nat.lt_irrefl _ hjs,
      Nat.lt_succ_of_lt hjs, Nat.lt_succ_self s.val, hjp, rfl⟩
  -- Therefore y u = 1/2 and y p = 1/2 persist from s+1 to t!
  have hpersist : ∀ (k : ℕ) (hk : k ≤ m), s.val + 1 ≤ k → k ≤ t.val →
      twoChildCoverAux hG hroots ord k hk u = 1 / 2 ∧
      twoChildCoverAux hG hroots ord k hk p = 1 / 2 := by
    intro k
    induction k with
    | zero => intro _ h1 _; omega
    | succ k ih =>
      intro hk hsk hkt
      rcases Nat.eq_or_lt_of_le hsk with heq | hlt
      · cases heq
        exact ⟨hu_s, hp_s⟩
      · have ih' := ih (Nat.le_of_succ_le hk) (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hkt)
        have hku : u ≠ edgeParent hG hroots ord ⟨k, hk⟩ :=
          (hno_parent_u ⟨k, hk⟩ (lt_of_lt_of_le (Nat.lt_succ_self k) hkt)).symm
        have hkp : p ≠ edgeParent hG hroots ord ⟨k, hk⟩ :=
          (hno_p_after ⟨k, hk⟩ (Nat.lt_succ_iff.mp hlt)
            (lt_of_lt_of_le (Nat.lt_succ_self k) hkt)).symm
        exact ⟨twoChildCoverAux_eq_one_unchanged_of_ne_parent hG hroots ord hk hku ih'.1,
          twoChildCoverAux_eq_one_unchanged_of_ne_parent hG hroots ord hk hkp ih'.2⟩
  obtain ⟨hu_t, hp_t⟩ := hpersist t.val ht (Nat.succ_le_of_lt hst) le_rfl
  refine ⟨hu_t, p, ?_, hpc, ?_, hp_t⟩
  · rw [ord.prefixGraph_adj_iff]
    refine ⟨s, hst, ?_⟩
    rw [hcu]
    exact (edgeParent_edgeChild_spec hG hroots ord s).1
  · intro c' hadj' hpc'
    rw [ord.prefixGraph_adj_iff] at hadj'
    obtain ⟨j, hjt, hej⟩ := hadj'
    obtain ⟨hjp, hjc⟩ := edgeParent_edgeChild_eq hG hroots ord hej hpc'
    have hjs : j = s := by
      rcases lt_trichotomy j.val s.val with hlt | heq | hgt
      · exact absurd hjp (hno_p_before j hlt)
      · exact Fin.ext heq
      · exact absurd hjp (hno_p_after j (Nat.succ_le_of_lt hgt) hjt)
    rw [← hjc, hjs, ← hcu]

/-- **Section 3.1, Observation 2(b) (`obs:one_child`, line 473)**:
If vertex `u` has exactly one child `c` in `G_t` and `y_u^(t) = 1`, then `y_c^(t) = 0`. -/
theorem twoChildCover_one_child_eq_zero (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) (t : Fin (m + 1)) {u c : V}
    (hpc : IsForestParent G roots u c)
    (huniq : ∀ c' : V, (ord.prefixGraph t.val).Adj u c' → IsForestParent G roots u c' → c' = c)
    (hone : twoChildCover hG hroots ord t u = 1) :
    twoChildCover hG hroots ord t c = 0 := by
  classical
  have ht : t.val ≤ m := Nat.lt_succ_iff.mp t.isLt
  obtain ⟨s, hst, hs_ne1, hs_eq1⟩ := exists_step_became_one hG hroots ord ht hone
  -- Only edgeParent s can be raised to 1 at step s
  have hpu : edgeParent hG hroots ord s = u := by
    by_contra hne
    have hy0 := twoChildCoverAux_halfIntegral hG hroots ord s.val (Nat.le_of_lt s.isLt) u
    rcases hy0 with h0 | hhalf | h1
    · have hle : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u ≤ 1 / 2 := by
        set y0' := twoChildCoverAux hG hroots ord s.val (Nat.le_of_lt s.isLt)
        change twoChildStep (edgeParent hG hroots ord s) (edgeChild hG hroots ord s) _ y0' u ≤ 1 / 2
        by_cases hlt : y0' (edgeParent hG hroots ord s) + y0' (edgeChild hG hroots ord s) < 1
        · cases decide (hasTwoChildrenAt hG hroots ord (s.val + 1) (edgeParent hG hroots ord s) ∨
            (getsChildBefore hG hroots ord (s.val + 1) (edgeParent hG hroots ord s)
              (edgeChild hG hroots ord s) ∧ y0' (edgeChild hG hroots ord s) = 0))
          · rw [twoChildStep_false hlt]
            split_ifs
            · norm_num
            · exact absurd ‹_› (Ne.symm hne)
            · change y0' u = 0 at h0; rw [h0]; norm_num
          · rw [twoChildStep_true hlt]
            simp only [Ne.symm hne, ↓reduceIte]
            change y0' u = 0 at h0; rw [h0]; norm_num
        · rw [twoChildStep_of_not_lt hlt]
          change y0' u = 0 at h0; rw [h0]; norm_num
      linarith
    · have := twoChildCoverAux_eq_one_unchanged_of_ne_parent hG hroots ord s.isLt
        (Ne.symm hne) hhalf
      linarith
    · exact hs_ne1 h1
  -- Since u has only one child c in G_t, edgeChild s must be c!
  have hcs : edgeChild hG hroots ord s = c := by
    obtain ⟨hes, hpcs⟩ := edgeParent_edgeChild_spec hG hroots ord s
    rw [hpu] at hes hpcs
    have hadjs : (ord.prefixGraph t.val).Adj u (edgeChild hG hroots ord s) :=
      (ord.prefixGraph_adj_iff t.val).mpr ⟨s, hst, hes⟩
    exact huniq _ hadjs hpcs
  -- At step s, hasTwoChildrenAt (s+1) u is FALSE (otherwise u has 2 children in G_t!)
  have hnot2 : ¬ hasTwoChildrenAt hG hroots ord (s.val + 1) u := by
    rintro ⟨i₁, i₂, hne, hi₁, hi₂, hp₁, hp₂⟩
    have hc1 : edgeChild hG hroots ord i₁ = c := by
      obtain ⟨he1, hpc1⟩ := edgeParent_edgeChild_spec hG hroots ord i₁
      rw [hp₁] at he1 hpc1
      exact huniq _ ((ord.prefixGraph_adj_iff t.val).mpr
        ⟨i₁, lt_of_lt_of_le hi₁ (Nat.succ_le_of_lt hst), he1⟩) hpc1
    have hc2 : edgeChild hG hroots ord i₂ = c := by
      obtain ⟨he2, hpc2⟩ := edgeParent_edgeChild_spec hG hroots ord i₂
      rw [hp₂] at he2 hpc2
      exact huniq _ ((ord.prefixGraph_adj_iff t.val).mpr
        ⟨i₂, lt_of_lt_of_le hi₂ (Nat.succ_le_of_lt hst), he2⟩) hpc2
    exact hne (edgeChild_injective hG hroots ord (hc1.trans hc2.symm))
  -- Since u changed from ≠ 1 to = 1 at step s, line 5 AND line 6 must have triggered
  set y0 := twoChildCoverAux hG hroots ord s.val (Nat.le_of_lt s.isLt)
  let cond :=
    hasTwoChildrenAt hG hroots ord (s.val + 1) u ∨
    (getsChildBefore hG hroots ord (s.val + 1) u c ∧ y0 c = 0)
  have hstep_eq : ∀ v, twoChildCoverAux hG hroots ord (s.val + 1) s.isLt v =
      twoChildStep u c (decide cond) y0 v := by
    intro v
    change twoChildStep (edgeParent hG hroots ord ⟨s.val, s.isLt⟩)
      (edgeChild hG hroots ord ⟨s.val, s.isLt⟩) _ y0 v = _
    have hs_eta : (⟨s.val, s.isLt⟩ : Fin m) = s := Fin.eta s s.isLt
    simp only [hs_eta, hpu, hcs, cond, y0]
  have hlt : y0 u + y0 c < 1 := by
    by_contra hge
    have : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = y0 u := by
      rw [hstep_eq, twoChildStep_of_not_lt hge]
    exact hs_ne1 (this.symm.trans hs_eq1)
  have hcond : cond := by
    by_contra hnc
    have hu_eq : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt u = 1 / 2 := by
      rw [hstep_eq, decide_eq_false hnc, twoChildStep_false hlt]
      simp [hpc.ne]
    linarith
  rcases hcond with h2 | ⟨hbef, hy0c⟩
  · exact absurd h2 hnot2
  · -- At step s+1, y c stays 0!
    have hyc_s1 : twoChildCoverAux hG hroots ord (s.val + 1) s.isLt c = 0 := by
      have hc_true : cond := Or.inr ⟨hbef, hy0c⟩
      rw [hstep_eq, decide_eq_true hc_true, twoChildStep_true hlt]
      simp [hpc.ne.symm, hy0c]
    -- Between s+1 and t, no edge incident to c arrives!
    have hno_inc_after : ∀ k : Fin m, s.val + 1 ≤ k.val → k.val < t.val →
        edgeParent hG hroots ord k ≠ c ∧ edgeChild hG hroots ord k ≠ c := by
      intro k hk1 hkt
      refine ⟨?_, ?_⟩
      · intro hkp
        obtain ⟨j, hj1, hjp, hjlt⟩ := hbef
        have hjk : j.val < k.val := hjlt k hk1 hkp
        have hjt : j.val < t.val := lt_trans hjk hkt
        obtain ⟨hej, hpcj⟩ := edgeParent_edgeChild_spec hG hroots ord j
        rw [hjp] at hej hpcj
        have hcj : edgeChild hG hroots ord j = c :=
          huniq _ ((ord.prefixGraph_adj_iff t.val).mpr ⟨j, hjt, hej⟩) hpcj
        have hjs : j = s := edgeChild_injective hG hroots ord (hcj.trans hcs.symm)
        rw [hjs] at hj1
        omega
      · intro hkc
        have hks : k = s := edgeChild_injective hG hroots ord (hkc.trans hcs.symm)
        rw [hks] at hk1
        omega
    -- Hence y c remains 0 from s+1 to t!
    have hpersist : ∀ (k : ℕ) (hk : k ≤ m), s.val + 1 ≤ k → k ≤ t.val →
        twoChildCoverAux hG hroots ord k hk c = 0 := by
      intro k
      induction k with
      | zero => intro _ h1 _; omega
      | succ k ih =>
        intro hk hsk hkt
        rcases Nat.eq_or_lt_of_le hsk with heq | hlt'
        · cases heq; exact hyc_s1
        · have hno := hno_inc_after ⟨k, hk⟩ (Nat.lt_succ_iff.mp hlt')
            (lt_of_lt_of_le (Nat.lt_succ_self k) hkt)
          rw [twoChildCoverAux_unchanged_of_ne hG hroots ord hk hno.1.symm hno.2.symm]
          exact ih (Nat.le_of_succ_le hk) (Nat.lt_succ_iff.mp hlt') (Nat.le_of_succ_le hkt)
    exact hpersist t.val ht (Nat.succ_le_of_lt hst) le_rfl

/-! ### `3/2`-Competitiveness of `TwoChildRule` (Section 3.1, Theorem @ lines 493–535) -/

/-- **Section 3.1, Theorem (lines 493–535)**: `TwoChildRule` is `3/2`-competitive on forests. -/
theorem twoChild_competitive [Fintype V] (hG : G.IsAcyclic)
    {roots : G.ConnectedComponent → V} (hroots : ∀ C, G.connectedComponentMk (roots C) = C)
    (ord : EdgeOrder G m) :
    IsCompetitive ord (twoChildCover hG hroots ord) (3 / 2) := by
  classical
  rw [isCompetitive_iff]
  intro t _ht
  set H := ord.prefixGraph t.val
  have hH : H.IsAcyclic := ord.isAcyclic_prefixGraph hG t.val
  obtain ⟨C, hC_cov, hC_opt, _⟩ := exists_minVertexCover_of_isAcyclic hH
  set y : V → ℝ := twoChildCover hG hroots ord t
  have hy_half : ∀ v, y v = 0 ∨ y v = 1 / 2 ∨ y v = 1 :=
    fun v ↦ twoChildCoverAux_halfIntegral hG hroots ord t.val (Nat.lt_succ_iff.mp t.isLt) v
  -- Parent of v in H (if any) and chosen first child of v in H (if any)
  let hasParentH (v : V) : Prop := ∃ p, H.Adj p v ∧ IsForestParent G roots p v
  let hasChildH (v : V) : Prop := ∃ c, H.Adj v c ∧ IsForestParent G roots v c
  let parentH (v : V) : Option V :=
    if h : hasParentH v then some (Classical.choose h) else none
  let childH (v : V) : Option V :=
    if h : hasChildH v then some (Classical.choose h) else none
  have parentH_spec : ∀ {v p : V}, parentH v = some p →
      H.Adj p v ∧ IsForestParent G roots p v := by
    intro v p hp; dsimp only [parentH] at hp
    split_ifs at hp with hv
    cases hp; exact Classical.choose_spec hv
  have parentH_eq : ∀ {v p : V}, H.Adj p v → IsForestParent G roots p v →
      parentH v = some p := by
    intro v p hadj hpc
    have hv : hasParentH v := ⟨p, hadj, hpc⟩
    dsimp only [parentH]
    simp only [hv, ↓reduceDIte]
    congr 1
    exact (Classical.choose_spec hv).2.unique hG hroots hpc
  have childH_spec : ∀ {v c : V}, childH v = some c →
      H.Adj v c ∧ IsForestParent G roots v c := by
    intro v c hc; dsimp only [childH] at hc
    split_ifs at hc with hv
    cases hc; exact Classical.choose_spec hv
  have childH_eq_of_unique : ∀ {v c : V}, H.Adj v c → IsForestParent G roots v c →
      (∀ c', H.Adj v c' → IsForestParent G roots v c' → c' = c) →
      childH v = some c := by
    intro v c hadj hpc huniq
    have hv : hasChildH v := ⟨c, hadj, hpc⟩
    dsimp only [childH]
    simp only [hv, ↓reduceDIte]
    congr 1
    exact huniq _ (Classical.choose_spec hv).1 (Classical.choose_spec hv).2
  -- Redistribution rule from v ∈ C to u ∈ V (lines 509–513):
  let amtParent (v : V) : ℝ := if y v = 0 then 1 else 1 / 2
  let amtChild (v : V) : ℝ := if y v = 1 then 0 else 1 / 2
  let giveToParent (v u : V) : ℝ :=
    match parentH v with | some p => if u = p then amtParent v else 0 | none => 0
  let giveToChild (v u : V) : ℝ :=
    match childH v with | some c => if u = c then amtChild v else 0 | none => 0
  let kept (v : V) : ℝ :=
    3 / 2 - (if (parentH v).isSome then amtParent v else 0) -
      (if (childH v).isSome then amtChild v else 0)
  let give (v u : V) : ℝ := (if u = v then kept v else 0) + giveToParent v u + giveToChild v u
  have hkept_ge : ∀ v, y v ≤ kept v := by
    intro v
    dsimp only [kept, amtParent, amtChild]
    rcases hy_half v with h | h | h <;> rw [h] <;>
      cases parentH v <;> cases childH v <;> norm_num
  have hgiveToParent_nn : ∀ v u, 0 ≤ giveToParent v u := by
    intro v u; dsimp only [giveToParent, amtParent]
    cases parentH v with | none => exact le_rfl | some p => dsimp only; split_ifs <;> norm_num
  have hgiveToChild_nn : ∀ v u, 0 ≤ giveToChild v u := by
    intro v u; dsimp only [giveToChild, amtChild]
    cases childH v with | none => exact le_rfl | some c => dsimp only; split_ifs <;> norm_num
  have hkept_nn : ∀ v, 0 ≤ kept v := fun v ↦ by
    have hy_nn : 0 ≤ y v := by rcases hy_half v with h | h | h <;> rw [h] <;> norm_num
    exact hy_nn.trans (hkept_ge v)
  have hgive_nn : ∀ v u, 0 ≤ give v u := fun v u ↦ by
    dsimp only [give]
    have h1 : 0 ≤ if u = v then kept v else 0 := by split_ifs <;> [exact hkept_nn v; exact le_rfl]
    linarith [hgiveToParent_nn v u, hgiveToChild_nn v u]
  have hgive_sum : ∀ v, ∑ u : V, give v u = 3 / 2 := by
    intro v
    dsimp only [give]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ u : V, if u = v then kept v else 0) = kept v := by simp
    have h2 : ∑ u : V, giveToParent v u = if (parentH v).isSome then amtParent v else 0 := by
      cases hp : parentH v with
      | none => simp [giveToParent, hp]
      | some p => simp [giveToParent, hp]
    have h3 : ∑ u : V, giveToChild v u = if (childH v).isSome then amtChild v else 0 := by
      cases hc : childH v with
      | none => simp [giveToChild, hc]
      | some c => simp [giveToChild, hc]
    rw [h1, h2, h3]
    dsimp only [kept]
    ring
  -- Show every vertex u receives at least y u from C (lines 515–534)
  have hrecv_ge : ∀ u : V, y u ≤ ∑ v ∈ C, give v u := by
    intro u
    by_cases huC : u ∈ C
    · -- Case 0: u ∈ C keeps at least y u (line 516)
      have hsingle : give u u ≤ ∑ v ∈ C, give v u :=
        Finset.single_le_sum (fun v _ ↦ hgive_nn v u) huC
      have hself : y u ≤ give u u := by
        dsimp only [give]
        simp only [↓reduceIte]
        linarith [hkept_ge u, hgiveToParent_nn u u, hgiveToChild_nn u u]
      exact hself.trans hsingle
    · -- Case u ∉ C: all neighbors of u in H belong to C (line 517)
      have hnbrC : ∀ w : V, H.Adj u w → w ∈ C := by
        intro w hadj
        rcases hC_cov hadj with hu | hw
        · exact absurd hu huC
        · exact hw
      by_cases hhasChild : hasChildH u
      · obtain ⟨c₁, hadj₁, hpc₁⟩ := hhasChild
        by_cases htwo : ∃ c₂, c₂ ≠ c₁ ∧ H.Adj u c₂ ∧ IsForestParent G roots u c₂
        · -- Case (1): u has at least two children c₁, c₂ (lines 520–521)
          obtain ⟨c₂, hne, hadj₂, hpc₂⟩ := htwo
          have hc₁C : c₁ ∈ C := hnbrC c₁ hadj₁
          have hc₂C : c₂ ∈ C := hnbrC c₂ hadj₂
          have hsub : ({c₁, c₂} : Finset V) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair : ∑ v ∈ ({c₁, c₂} : Finset V), give v u ≤ ∑ v ∈ C, give v u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hgive_nn v u
          rw [Finset.sum_pair hne.symm] at hpair
          have hg1 : 1 / 2 ≤ give c₁ u := by
            have hp1 : parentH c₁ = some u := parentH_eq hadj₁ hpc₁
            have hgp : 1 / 2 ≤ giveToParent c₁ u := by
              dsimp only [giveToParent, amtParent]
              rw [hp1]; dsimp only; simp only [↓reduceIte]; split_ifs <;> norm_num
            dsimp only [give]
            have hk1 : 0 ≤ if u = c₁ then kept c₁ else 0 := by
              split_ifs <;> [exact hkept_nn c₁; exact le_rfl]
            linarith [hgiveToChild_nn c₁ u]
          have hg2 : 1 / 2 ≤ give c₂ u := by
            have hp2 : parentH c₂ = some u := parentH_eq hadj₂ hpc₂
            have hgp : 1 / 2 ≤ giveToParent c₂ u := by
              dsimp only [giveToParent, amtParent]
              rw [hp2]; dsimp only; simp only [↓reduceIte]; split_ifs <;> norm_num
            dsimp only [give]
            have hk2 : 0 ≤ if u = c₂ then kept c₂ else 0 := by
              split_ifs <;> [exact hkept_nn c₂; exact le_rfl]
            linarith [hgiveToChild_nn c₂ u]
          have hy_le1 : y u ≤ 1 := by
            rcases hy_half u with h | h | h <;> rw [h] <;> norm_num
          linarith
        · -- Case (3): u has precisely one child c₁ (lines 530–532)
          push Not at htwo
          have huniq : ∀ c', H.Adj u c' → IsForestParent G roots u c' → c' = c₁ := by
            intro c' hadj' hpc'
            by_contra hne
            exact htwo c' hne hadj' hpc'
          have hc₁C : c₁ ∈ C := hnbrC c₁ hadj₁
          have hsingle : give c₁ u ≤ ∑ v ∈ C, give v u :=
            Finset.single_le_sum (fun v _ ↦ hgive_nn v u) hc₁C
          have hp1 : parentH c₁ = some u := parentH_eq hadj₁ hpc₁
          have hk1 : 0 ≤ if u = c₁ then kept c₁ else 0 := by
            split_ifs <;> [exact hkept_nn c₁; exact le_rfl]
          rcases hy_half u with hu0 | huhalf | hu1
          · rw [hu0]; exact Finset.sum_nonneg fun v _ ↦ hgive_nn v u
          · have hgp : 1 / 2 ≤ giveToParent c₁ u := by
              dsimp only [giveToParent, amtParent]
              rw [hp1]; dsimp only; simp only [↓reduceIte]; split_ifs <;> norm_num
            have hge : 1 / 2 ≤ give c₁ u := by
              dsimp only [give]; linarith [hgiveToChild_nn c₁ u]
            rw [huhalf]; exact hge.trans hsingle
          · have hyc0 : y c₁ = 0 :=
              twoChildCover_one_child_eq_zero hG hroots ord t hpc₁ huniq hu1
            have hgp : giveToParent c₁ u = 1 := by
              dsimp only [giveToParent, amtParent]
              rw [hp1]; dsimp only; simp [hyc0]
            have hge : 1 ≤ give c₁ u := by
              dsimp only [give]; linarith [hgiveToChild_nn c₁ u]
            rw [hu1]; exact hge.trans hsingle
      · -- Case (2): u has no children in H (lines 523–528)
        by_cases hyu0 : y u = 0
        · rw [hyu0]; exact Finset.sum_nonneg fun v _ ↦ hgive_nn v u
        · have hleaf : ∀ c : V, ¬ (H.Adj u c ∧ IsForestParent G roots u c) := fun c hc ↦
            hhasChild ⟨c, hc.1, hc.2⟩
          obtain ⟨hyu_half, p, hadj_pu, hpc_pu, hnosib, hyp_half⟩ :=
            twoChildCover_leaf_eq_half hG hroots ord t hleaf hyu0
          have hpC : p ∈ C := hnbrC p hadj_pu.symm
          have hsingle : give p u ≤ ∑ v ∈ C, give v u :=
            Finset.single_le_sum (fun v _ ↦ hgive_nn v u) hpC
          have hch_p : childH p = some u := childH_eq_of_unique hadj_pu hpc_pu hnosib
          have hyp_half' : y p = 1 / 2 := hyp_half
          have hyu_half' : y u = 1 / 2 := hyu_half
          have hgc : giveToChild p u = 1 / 2 := by
            dsimp only [giveToChild, amtChild]
            rw [hch_p]; dsimp only
            have hne1 : y p ≠ 1 := by rw [hyp_half']; norm_num
            simp [hne1]
          have hkp : 0 ≤ if u = p then kept p else 0 := by
            split_ifs <;> [exact hkept_nn p; exact le_rfl]
          have hge : 1 / 2 ≤ give p u := by
            dsimp only [give]; linarith [hgiveToParent_nn p u]
          rw [hyu_half']; exact hge.trans hsingle
  -- Sum over all vertices u ∈ V
  rw [fracVertexCoverWeight_eq_sum, ← hC_opt]
  calc
    ∑ u : V, y u ≤ ∑ u : V, ∑ v ∈ C, give v u := Finset.sum_le_sum fun u _ ↦ hrecv_ge u
    _ = ∑ v ∈ C, ∑ u : V, give v u := Finset.sum_comm
    _ = ∑ _v ∈ C, (3 / 2 : ℝ) := Finset.sum_congr rfl fun v _ ↦ hgive_sum v
    _ = (3 / 2 : ℝ) * (C.card : ℝ) := by simp [mul_comm]

/-- Tree specialization of Section 3.1 Theorem: `TwoChildRule` is `3/2`-competitive on trees. -/
theorem twoChildTree_competitive [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (root : V)
    (ord : EdgeOrder T m) :
    IsCompetitive ord (twoChildTreeCover hT root ord) (3 / 2) :=
  twoChild_competitive hT.isAcyclic _ ord

/-! ### Open Conjecture (Section 3.1, Conjecture @ lines 541–543) -/

/-- **Section 3.1, Conjecture (lines 541–543)**: There exists an integral `3/2`-competitive
algorithm for incremental vertex cover on forests (i.e., every finite forest and edge arrival
order admits a `3/2`-competitive integral incremental vertex cover). -/
def IntegralThreeHalvesConjecture : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) (m : ℕ),
    F.IsAcyclic → ∀ (ord : EdgeOrder F m),
      ∃ f : Fin (m + 1) → Fin n → ℝ,
        IsIncrementalFracVertexCover ord f ∧
        IsIntegralCover f ∧
        IsCompetitive ord f (3 / 2)

/-- Characterization of `IntegralThreeHalvesConjecture`. -/
theorem integralThreeHalvesConjecture_iff :
    IntegralThreeHalvesConjecture ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) (m : ℕ),
        F.IsAcyclic → ∀ (ord : EdgeOrder F m),
          ∃ f : Fin (m + 1) → Fin n → ℝ,
            IsIncrementalFracVertexCover ord f ∧
            IsIntegralCover f ∧
            IsCompetitive ord f (3 / 2) :=
  Iff.rfl

/-! ### Non-Degenerate Witness for `TwoChildRule` -/

private def witnessTree4Parent : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

private lemma witnessTree4Parent_lt : ∀ i : Fin 4, i ≠ 0 → witnessTree4Parent i < i := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  all_goals decide

private def witnessTree4 : SimpleGraph (Fin 4) :=
  SimpleGraph.parentTree witnessTree4Parent

private lemma witnessTree4_isTree : witnessTree4.IsTree :=
  SimpleGraph.parentTree_isTree witnessTree4Parent_lt

private def witnessTree4Order : EdgeOrder witnessTree4 3 where
  edge t := s(witnessTree4Parent ⟨t.val + 1, by omega⟩, ⟨t.val + 1, by omega⟩)
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [witnessTree4Parent]
  mem_edgeSet := by
    intro t
    have hne : (⟨t.val + 1, by omega⟩ : Fin 4) ≠ 0 :=
      fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)
    exact (SimpleGraph.parentTree_adj_self witnessTree4Parent_lt hne).symm
  surj_edgeSet := by
    intro e he
    rcases e with ⟨u, v⟩
    have hadj : witnessTree4.Adj u v := he
    rw [witnessTree4, SimpleGraph.parentTree_adj witnessTree4Parent_lt] at hadj
    fin_cases u <;> fin_cases v
    all_goals simp [witnessTree4Parent] at hadj
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

/-- Non-degenerate witness on a 4-vertex rooted tree (`0—1—3`, `0—2`) confirming that
`TwoChildRule` produces a valid, half-integral, `3/2`-competitive incremental fractional vertex
cover exercising the lookahead branch (`y 0 = 1`), the split branch (`y 1 = y 3 = 1/2`), and a
zero-weight vertex (`y 2 = 0`). -/
theorem twoChild_witness_tree4 :
    ∃ (T : SimpleGraph (Fin 4)) (hT : T.IsTree) (r : Fin 4) (ord : EdgeOrder T 3),
      IsIncrementalFracVertexCover ord (twoChildTreeCover hT r ord) ∧
      IsHalfIntegralCover (twoChildTreeCover hT r ord) ∧
      IsCompetitive ord (twoChildTreeCover hT r ord) (3 / 2) ∧
      twoChildTreeCover hT r ord ⟨3, by omega⟩ 0 = 1 ∧
      twoChildTreeCover hT r ord ⟨3, by omega⟩ 1 = 1 / 2 ∧
      twoChildTreeCover hT r ord ⟨3, by omega⟩ 2 = 0 ∧
      twoChildTreeCover hT r ord ⟨3, by omega⟩ 3 = 1 / 2 := by
  classical
  refine ⟨witnessTree4, witnessTree4_isTree, 0, witnessTree4Order,
    twoChildCover_isIncrementalFracVertexCover _ _ _,
    twoChildCover_isHalfIntegral _ _ _,
    twoChildTree_competitive witnessTree4_isTree 0 witnessTree4Order, ?_⟩
  let hA := witnessTree4_isTree.isAcyclic
  let roots : witnessTree4.ConnectedComponent → Fin 4 := fun _ ↦ 0
  have hroots : ∀ C, witnessTree4.connectedComponentMk (roots C) = C := fun C ↦ by
    obtain ⟨v, rfl⟩ := Quot.exists_rep C
    exact Quot.sound (witnessTree4_isTree.1 0 v)
  have hadj01 : witnessTree4.Adj 0 1 := by
    rw [witnessTree4, SimpleGraph.parentTree_adj witnessTree4Parent_lt]; decide
  have hadj02 : witnessTree4.Adj 0 2 := by
    rw [witnessTree4, SimpleGraph.parentTree_adj witnessTree4Parent_lt]; decide
  have hadj13 : witnessTree4.Adj 1 3 := by
    rw [witnessTree4, SimpleGraph.parentTree_adj witnessTree4Parent_lt]; decide
  have hnot03 : ¬ witnessTree4.Adj 0 3 := by
    rw [witnessTree4, SimpleGraph.parentTree_adj witnessTree4Parent_lt]; decide
  have hdist0 : witnessTree4.dist 0 0 = 0 := SimpleGraph.dist_self
  have hdist1 : witnessTree4.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj01
  have hdist2 : witnessTree4.dist 0 2 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj02
  have hdist3 : witnessTree4.dist 0 3 = 2 := by
    have hle : witnessTree4.dist 0 3 ≤ 2 :=
      witnessTree4.dist_le (SimpleGraph.Walk.cons hadj01
        (SimpleGraph.Walk.cons hadj13 SimpleGraph.Walk.nil))
    have hne0 : witnessTree4.dist 0 3 ≠ 0 := by
      intro h0
      have := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (witnessTree4_isTree.1 0 3))
      exact absurd this (by decide)
    have hne1 : witnessTree4.dist 0 3 ≠ 1 :=
      fun h1 ↦ hnot03 (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    omega
  have hp01 : IsForestParent witnessTree4 roots 0 1 := by
    rw [isForestParent_const_iff_isChild witnessTree4_isTree 0,
      witnessTree4_isTree.isChild_iff_adj_and_dist_eq]
    exact ⟨hadj01, by omega⟩
  have hp02 : IsForestParent witnessTree4 roots 0 2 := by
    rw [isForestParent_const_iff_isChild witnessTree4_isTree 0,
      witnessTree4_isTree.isChild_iff_adj_and_dist_eq]
    exact ⟨hadj02, by omega⟩
  have hp13 : IsForestParent witnessTree4 roots 1 3 := by
    rw [isForestParent_const_iff_isChild witnessTree4_isTree 0,
      witnessTree4_isTree.isChild_iff_adj_and_dist_eq]
    exact ⟨hadj13, by omega⟩
  have he0 : edgeParent hA hroots witnessTree4Order ⟨0, by omega⟩ = 0 ∧
      edgeChild hA hroots witnessTree4Order ⟨0, by omega⟩ = 1 :=
    edgeParent_edgeChild_eq hA hroots witnessTree4Order (i := ⟨0, by omega⟩) rfl hp01
  have he1 : edgeParent hA hroots witnessTree4Order ⟨1, by omega⟩ = 0 ∧
      edgeChild hA hroots witnessTree4Order ⟨1, by omega⟩ = 2 :=
    edgeParent_edgeChild_eq hA hroots witnessTree4Order (i := ⟨1, by omega⟩) rfl hp02
  have he2 : edgeParent hA hroots witnessTree4Order ⟨2, by omega⟩ = 1 ∧
      edgeChild hA hroots witnessTree4Order ⟨2, by omega⟩ = 3 :=
    edgeParent_edgeChild_eq hA hroots witnessTree4Order (i := ⟨2, by omega⟩) rfl hp13
  -- Step 1: edge 0 = (0, 1) triggers getsChildBefore (j = 1 < k = 2) → y_1 = (1, 0, 0, 0)
  have hy1 : ∀ v : Fin 4, twoChildCoverAux hA hroots witnessTree4Order 1 (by omega) v =
      if v = 0 then 1 else 0 := by
    intro v
    change twoChildStep (edgeParent hA hroots witnessTree4Order ⟨0, by omega⟩)
      (edgeChild hA hroots witnessTree4Order ⟨0, by omega⟩) _
      (twoChildCoverAux hA hroots witnessTree4Order 0 (by omega)) v = _
    have hlt : twoChildCoverAux hA hroots witnessTree4Order 0 (by omega)
        (edgeParent hA hroots witnessTree4Order ⟨0, by omega⟩) +
        twoChildCoverAux hA hroots witnessTree4Order 0 (by omega)
        (edgeChild hA hroots witnessTree4Order ⟨0, by omega⟩) < 1 := by
      simp [twoChildCoverAux_zero]
    have hcond : hasTwoChildrenAt hA hroots witnessTree4Order 1
        (edgeParent hA hroots witnessTree4Order ⟨0, by omega⟩) ∨
        (getsChildBefore hA hroots witnessTree4Order 1
          (edgeParent hA hroots witnessTree4Order ⟨0, by omega⟩)
          (edgeChild hA hroots witnessTree4Order ⟨0, by omega⟩) ∧
          twoChildCoverAux hA hroots witnessTree4Order 0 (by omega)
            (edgeChild hA hroots witnessTree4Order ⟨0, by omega⟩) = 0) := by
      right
      refine ⟨?_, twoChildCoverAux_zero _ _ _ _⟩
      rw [he0.1, he0.2]
      refine ⟨⟨1, by omega⟩, by simp, he1.1, fun k hk1 hkp ↦ ?_⟩
      fin_cases k
      · dsimp only at hk1; omega
      · dsimp only at hkp; rw [he1.1] at hkp; exact absurd hkp (by decide)
      · dsimp only; omega
    rw [decide_eq_true hcond, twoChildStep_true hlt, he0.1, twoChildCoverAux_zero]
  -- Step 2: edge 1 = (0, 2) is already covered (y_1 0 + y_1 2 = 1) → y_2 = y_1
  have hy2 : ∀ v : Fin 4, twoChildCoverAux hA hroots witnessTree4Order 2 (by omega) v =
      if v = 0 then 1 else 0 := by
    intro v
    change twoChildStep (edgeParent hA hroots witnessTree4Order ⟨1, by omega⟩)
      (edgeChild hA hroots witnessTree4Order ⟨1, by omega⟩) _
      (twoChildCoverAux hA hroots witnessTree4Order 1 (by omega)) v = _
    have hnotlt : ¬ (twoChildCoverAux hA hroots witnessTree4Order 1 (by omega)
        (edgeParent hA hroots witnessTree4Order ⟨1, by omega⟩) +
        twoChildCoverAux hA hroots witnessTree4Order 1 (by omega)
        (edgeChild hA hroots witnessTree4Order ⟨1, by omega⟩) < 1) := by
      rw [he1.1, he1.2, hy1 0, hy1 2]; norm_num
    rw [twoChildStep_of_not_lt hnotlt, hy1 v]
  -- Step 3: edge 2 = (1, 3) takes the else branch → y_3 = (1, 1/2, 0, 1/2)
  have hy3 : ∀ v : Fin 4, twoChildCoverAux hA hroots witnessTree4Order 3 (by omega) v =
      if v = 3 then 1 / 2 else if v = 1 then 1 / 2 else if v = 0 then 1 else 0 := by
    intro v
    change twoChildStep (edgeParent hA hroots witnessTree4Order ⟨2, by omega⟩)
      (edgeChild hA hroots witnessTree4Order ⟨2, by omega⟩) _
      (twoChildCoverAux hA hroots witnessTree4Order 2 (by omega)) v = _
    have hlt : twoChildCoverAux hA hroots witnessTree4Order 2 (by omega)
        (edgeParent hA hroots witnessTree4Order ⟨2, by omega⟩) +
        twoChildCoverAux hA hroots witnessTree4Order 2 (by omega)
        (edgeChild hA hroots witnessTree4Order ⟨2, by omega⟩) < 1 := by
      rw [he2.1, he2.2, hy2 1, hy2 3]; norm_num
    have hnotcond : ¬ (hasTwoChildrenAt hA hroots witnessTree4Order 3
        (edgeParent hA hroots witnessTree4Order ⟨2, by omega⟩) ∨
        (getsChildBefore hA hroots witnessTree4Order 3
          (edgeParent hA hroots witnessTree4Order ⟨2, by omega⟩)
          (edgeChild hA hroots witnessTree4Order ⟨2, by omega⟩) ∧
          twoChildCoverAux hA hroots witnessTree4Order 2 (by omega)
            (edgeChild hA hroots witnessTree4Order ⟨2, by omega⟩) = 0)) := by
      rw [he2.1, he2.2]
      rintro (⟨i₁, i₂, hne, _, _, hp₁, hp₂⟩ | ⟨⟨j, hj, _, _⟩, _⟩)
      · fin_cases i₁ <;> fin_cases i₂
        all_goals
          dsimp only at hne hp₁ hp₂
          first
          | exact hne rfl
          | (rw [he0.1] at hp₁; exact absurd hp₁ (by decide))
          | (rw [he1.1] at hp₁; exact absurd hp₁ (by decide))
          | (rw [he0.1] at hp₂; exact absurd hp₂ (by decide))
          | (rw [he1.1] at hp₂; exact absurd hp₂ (by decide))
      · omega
    rw [decide_eq_false hnotcond, twoChildStep_false hlt, he2.1, he2.2, hy2 v]
  have heq : ∀ v : Fin 4,
      twoChildTreeCover witnessTree4_isTree 0 witnessTree4Order ⟨3, by omega⟩ v =
        twoChildCoverAux hA hroots witnessTree4Order 3 (by omega) v := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [heq, hy3] <;> simp

end TwoChild

end Papers.arxiv_2608_24630
