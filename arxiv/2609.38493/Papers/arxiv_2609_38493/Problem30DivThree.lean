module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedMatching.Basic
public import Papers.arxiv_2609_38493.Defs

import PaperLib.Combinatorics.WeightedMatching.Reductions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38493.MatchingPeeling

/-!
# Problem 30: Divisibility by Three for $V_n \setminus S$

This module formalizes the enumerative core of Section 2 of Dunkelberg's *One and Seven-Eighths
Divisibility Problems of Propp* (`arXiv:2609.38493`), establishing the exact perfect matching count
and `3`-divisibility for bottom-row vertex-deleted subgraphs $V_n \setminus S$ of $V_n$.

## Main declarations
- `HGraphDeleteVertex`, `hGraphDelete`, `hGraphShiftedBottom`, `HGraphShiftedDeleteVertex`,
  `hGraphShiftedDelete`, `hGraphShiftedDelete_perfectMatchingCount_eq`: bottom-deleted subgraphs of
  $H_n$ and matching-count equality with `topThreeRowsGraphDelete n S` (Eq. `(1)`).
- `topThreeRowsGraphDelete_perfectMatchingCount`, `topThreeRowsGraphDelete_three_dvd`: exact count
  `3 * 6 ^ ((n - #S - 1) / 2)` for `1 ≤ n` and `Odd (n - #S)`, and `3`-divisibility for all `n, S`
  (Section 2 Lemma, lines 178–233). Boundary decomposition is in `Problem30Boundary`.

## Formalization Notes
None.
-/
@[expose] public section
open Finset
namespace Papers.arxiv_2609_38493
private lemma iso_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectMatchingCount = H.perfectMatchingCount := by
  rw [SimpleGraph.perfectMatchingCount_def, SimpleGraph.perfectMatchingCount_def,
    Fintype.card_congr e.toEquiv]
  split_ifs <;> [exact e.edgeMatchingCount_eq _; rfl]
private lemma induce_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (P : V → Prop) [DecidablePred P] (H : SimpleGraph W)
    (e : {x : V // P x} ≃ W)
    (hadj : ∀ u v : {x : V // P x}, G.Adj u.1 v.1 ↔ H.Adj (e u) (e v)) :
    (G.induce {x : V | P x}).perfectMatchingCount = H.perfectMatchingCount :=
  iso_perfectMatchingCount_eq ⟨e, fun {a b} ↦ (hadj a b).symm⟩
/-! ### 1. Equivalence of $H_n$ and $V_n$ Under Bottom-Vertex Deletions -/
section HGraphEquivalence
/-- Vertex type of $H_n \setminus S$, deleting `hGraphBottom n i` for `i ∈ S`. -/
abbrev HGraphDeleteVertex (n : ℕ) (S : Finset (Fin n)) : Type :=
  {v : HVertex n // ∀ i ∈ S, v ≠ hGraphBottom n i}
/-- The vertex-deleted graph $H_n \setminus S$, induced from `hGraph n`. -/
def hGraphDelete (n : ℕ) (S : Finset (Fin n)) : SimpleGraph (HGraphDeleteVertex n S) where
  Adj u v := (hGraph n).Adj u.1 v.1; symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (hGraph n).loopless.irrefl _ h⟩
/-- Adjacency characterization for `hGraphDelete`. -/
@[simp, grind =] theorem hGraphDelete_adj (n : ℕ) (S : Finset (Fin n))
    (u v : HGraphDeleteVertex n S) : (hGraphDelete n S).Adj u v ↔ (hGraph n).Adj u.1 v.1 := Iff.rfl
/-- Decidable adjacency instance for `hGraphDelete`. -/
instance instDecidableRelHGraphDeleteAdj (n : ℕ) (S : Finset (Fin n)) :
    DecidableRel (hGraphDelete n S).Adj :=
  fun u v ↦ decidable_of_iff ((hGraph n).Adj u.1 v.1) (hGraphDelete_adj n S u v).symm
/-- The `i`-th shifted bottom vertex `(i + 1, i + 3)` of $H_n$. -/
def hGraphShiftedBottom (n : ℕ) (i : Fin n) : HVertex n := ⟨⟨(⟨i.1 + 1, by omega⟩,
  ⟨i.1 + 3, by omega⟩), Fin.mk_le_mk.mpr (by omega), by dsimp; omega⟩, by dsimp; omega⟩
/-- First coordinate of `hGraphShiftedBottom n i`. -/
@[simp, grind =] theorem hGraphShiftedBottom_apply_fst (n : ℕ) (i : Fin n) :
    (hGraphShiftedBottom n i).1.1.1.1 = i.1 + 1 := rfl
/-- Second coordinate of `hGraphShiftedBottom n i`. -/
@[simp, grind =] theorem hGraphShiftedBottom_apply_snd (n : ℕ) (i : Fin n) :
    (hGraphShiftedBottom n i).1.1.2.1 = i.1 + 3 := rfl
/-- The shifted bottom-vertex indexing map `hGraphShiftedBottom n` is injective. -/
theorem hGraphShiftedBottom_injective (n : ℕ) : Function.Injective (hGraphShiftedBottom n) :=
  fun _ _ hij ↦ Fin.ext (by have := congrArg (fun v : HVertex n ↦ v.1.1.1.1) hij; dsimp at *; omega)
/-- Vertex type of $H_n$ with shifted bottom vertices `hGraphShiftedBottom n i` (`i ∈ S`) out. -/
abbrev HGraphShiftedDeleteVertex (n : ℕ) (S : Finset (Fin n)) : Type :=
  {v : HVertex n // ∀ i ∈ S, v ≠ hGraphShiftedBottom n i}
/-- The shifted bottom-vertex-deleted subgraph of $H_n$. -/
def hGraphShiftedDelete (n : ℕ) (S : Finset (Fin n)) :
    SimpleGraph (HGraphShiftedDeleteVertex n S) where
  Adj u v := (hGraph n).Adj u.1 v.1; symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (hGraph n).loopless.irrefl _ h⟩
/-- Adjacency characterization for `hGraphShiftedDelete`. -/
@[simp, grind =] theorem hGraphShiftedDelete_adj (n : ℕ) (S : Finset (Fin n))
    (u v : HGraphShiftedDeleteVertex n S) :
    (hGraphShiftedDelete n S).Adj u v ↔ (hGraph n).Adj u.1 v.1 := Iff.rfl
/-- Decidable adjacency instance for `hGraphShiftedDelete`. -/
instance instDecidableRelHGraphShiftedDeleteAdj (n : ℕ) (S : Finset (Fin n)) :
    DecidableRel (hGraphShiftedDelete n S).Adj :=
  fun u v ↦ decidable_of_iff ((hGraph n).Adj u.1 v.1) (hGraphShiftedDelete_adj n S u v).symm
private def mkVVertex {n : ℕ} (x y : ℕ) (hx : x < n + 2 := by omega) (hy : y < n + 2 := by omega)
    (hxy : x ≤ y := by omega) (hd : y - x ≤ 2 := by omega) : TopThreeRowsVertex n :=
  ⟨(⟨x, hx⟩, ⟨y, hy⟩), Fin.mk_le_mk.mpr hxy, hd⟩
@[simp] private lemma mkVVertex_fst {n x y : ℕ} (hx : x < n + 2) (hy : y < n + 2) (hxy : x ≤ y)
    (hd : y - x ≤ 2) : (mkVVertex x y hx hy hxy hd).1.1.1 = x := rfl
@[simp] private lemma mkVVertex_snd {n x y : ℕ} (hx : x < n + 2) (hy : y < n + 2) (hxy : x ≤ y)
    (hd : y - x ≤ 2) : (mkVVertex x y hx hy hxy hd).1.2.1 = y := rfl
private def mkHVertex {n : ℕ} (x y : ℕ) (hx : x < n + 1 + 2 := by omega)
    (hy : y < n + 1 + 2 := by omega) (hxy : x ≤ y := by omega) (hd : y - x ≤ 2 := by omega)
    (hy2 : 2 ≤ y := by omega) : HVertex n := ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), Fin.mk_le_mk.mpr hxy, hd⟩, hy2⟩
@[simp] private lemma mkHVertex_fst {n x y : ℕ} (hx : x < n + 1 + 2) (hy : y < n + 1 + 2)
    (hxy : x ≤ y) (hd : y - x ≤ 2) (hy2 : 2 ≤ y) :
    (mkHVertex x y hx hy hxy hd hy2).1.1.1.1 = x := rfl
@[simp] private lemma mkHVertex_snd {n x y : ℕ} (hx : x < n + 1 + 2) (hy : y < n + 1 + 2)
    (hxy : x ≤ y) (hd : y - x ≤ 2) (hy2 : 2 ≤ y) :
    (mkHVertex x y hx hy hxy hd hy2).1.1.2.1 = y := rfl
private lemma vVertex_eq_iff {n : ℕ} (u v : TopThreeRowsVertex n) :
    u = v ↔ u.1.1.1 = v.1.1.1 ∧ u.1.2.1 = v.1.2.1 := by
  rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
private lemma vVertex_ne {n : ℕ} (u v : TopThreeRowsVertex n)
    (h : u.1.1.1 ≠ v.1.1.1 ∨ u.1.2.1 ≠ v.1.2.1 := by simp) : u ≠ v := by
  rw [ne_eq, vVertex_eq_iff]; tauto
private lemma subtype_vVertex_ne {n : ℕ} {P : TopThreeRowsVertex n → Prop}
    (u v : {x : TopThreeRowsVertex n // P x})
    (h : u.1.1.1.1 ≠ v.1.1.1.1 ∨ u.1.1.2.1 ≠ v.1.1.2.1 := by simp) : u ≠ v :=
  fun heq ↦ vVertex_ne u.1 v.1 h (congrArg Subtype.val heq)
private lemma sub_ne_of_fst {n : ℕ} {P : TopThreeRowsVertex n → Prop}
    {u v : {x : TopThreeRowsVertex n // P x}} (h : u.1.1.1.1 ≠ v.1.1.1.1) : u ≠ v :=
  subtype_vVertex_ne u v (Or.inl h)
private lemma sub_ne_of_snd {n : ℕ} {P : TopThreeRowsVertex n → Prop}
    {u v : {x : TopThreeRowsVertex n // P x}} (h : u.1.1.2.1 ≠ v.1.1.2.1) : u ≠ v :=
  subtype_vVertex_ne u v (Or.inr h)
private lemma hVertex_eq_iff {n : ℕ} (u v : HVertex n) :
    u = v ↔ u.1.1.1.1 = v.1.1.1.1 ∧ u.1.1.2.1 = v.1.1.2.1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
private lemma isoscelesVertex_mk_eq_iff {m : ℕ} (p q : Fin m × Fin m)
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) :
    (⟨p, hp⟩ : IsoscelesVertex m) = ⟨q, hq⟩ ↔ p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 := by
  rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
private abbrev vPt00 (n : ℕ) : TopThreeRowsVertex n := mkVVertex 0 0
private abbrev vPt01 (n : ℕ) : TopThreeRowsVertex n := mkVVertex 0 1
private abbrev vPt02 (m : ℕ) : TopThreeRowsVertex (m + 1) := mkVVertex 0 2
private abbrev vPt11 (n : ℕ) : TopThreeRowsVertex n := mkVVertex 1 1
private abbrev vPt12 (m : ℕ) : TopThreeRowsVertex (m + 1) := mkVVertex 1 2
private abbrev vPt13 (m : ℕ) : TopThreeRowsVertex (m + 2) := mkVVertex 1 3
private abbrev vPt22 (m : ℕ) : TopThreeRowsVertex (m + 1) := mkVVertex 2 2
private abbrev hCorner02 (n : ℕ) (hn : 1 ≤ n) : HVertex n := mkHVertex 0 2
private abbrev hCorner12 (n : ℕ) (hn : 1 ≤ n) : HVertex n := mkHVertex 1 2
private abbrev hCorner13 (n : ℕ) (hn : 1 ≤ n) : HVertex n := mkHVertex 1 3
private def vToHVertex (n : ℕ) (hn : 1 ≤ n) (v : TopThreeRowsVertex n) : HVertex n :=
  if _ : v.1.1.1 = 0 ∧ v.1.2.1 = 0 then hCorner12 n hn
  else if _ : v.1.1.1 = 0 ∧ v.1.2.1 = 1 then hCorner02 n hn
  else mkHVertex (v.1.1.1 + 1) (v.1.2.1 + 1) (by have := v.1.2.isLt; omega)
    (by have := v.1.2.isLt; omega) (by have h : v.1.1.1 ≤ v.1.2.1 := v.2.1; omega)
    (by have := v.2.2; omega) (by have h : v.1.1.1 ≤ v.1.2.1 := v.2.1; omega)
private def hToVVertex (n : ℕ) (w : HVertex n) : TopThreeRowsVertex n :=
  if _ : w.1.1.1.1 = 1 ∧ w.1.1.2.1 = 2 then vPt00 n
  else if _ : w.1.1.1.1 = 0 ∧ w.1.1.2.1 = 2 then vPt01 n
  else mkVVertex (w.1.1.1.1 - 1) (w.1.1.2.1 - 1) (by have := w.1.1.2.isLt; omega)
    (by have := w.1.1.2.isLt; omega) (by have h : w.1.1.1.1 ≤ w.1.1.2.1 := w.1.2.1; omega)
    (by have := w.1.2.2; omega)
private lemma vToHVertex_fst (n : ℕ) (hn : 1 ≤ n) (v : TopThreeRowsVertex n) :
    (vToHVertex n hn v).1.1.1.1 = if v.1.1.1 = 0 ∧ v.1.2.1 = 0 then 1
      else if v.1.1.1 = 0 ∧ v.1.2.1 = 1 then 0 else v.1.1.1 + 1 := by
  dsimp only [vToHVertex]; split_ifs <;> simp
private lemma vToHVertex_snd (n : ℕ) (hn : 1 ≤ n) (v : TopThreeRowsVertex n) :
    (vToHVertex n hn v).1.1.2.1 = if v.1.1.1 = 0 ∧ v.1.2.1 = 0 then 2
      else if v.1.1.1 = 0 ∧ v.1.2.1 = 1 then 2 else v.1.2.1 + 1 := by
  dsimp only [vToHVertex]; split_ifs <;> simp
private lemma hToVVertex_fst (n : ℕ) (w : HVertex n) :
    (hToVVertex n w).1.1.1 = if w.1.1.1.1 = 1 ∧ w.1.1.2.1 = 2 then 0
      else if w.1.1.1.1 = 0 ∧ w.1.1.2.1 = 2 then 0 else w.1.1.1.1 - 1 := by
  dsimp only [hToVVertex]; split_ifs <;> simp
private lemma hToVVertex_snd (n : ℕ) (w : HVertex n) :
    (hToVVertex n w).1.2.1 = if w.1.1.1.1 = 1 ∧ w.1.1.2.1 = 2 then 0
      else if w.1.1.1.1 = 0 ∧ w.1.1.2.1 = 2 then 1 else w.1.1.2.1 - 1 := by
  dsimp only [hToVVertex]; split_ifs <;> simp
private def vToHEquiv (n : ℕ) (hn : 1 ≤ n) : TopThreeRowsVertex n ≃ HVertex n where
  toFun := vToHVertex n hn; invFun := hToVVertex n
  left_inv v := by
    have hle : v.1.1.1 ≤ v.1.2.1 := v.2.1; have := v.2.2; rw [vVertex_eq_iff]
    simp only [hToVVertex_fst, hToVVertex_snd, vToHVertex_fst, vToHVertex_snd]
    generalize v.1.1.1 = vx at *; generalize v.1.2.1 = vy at *; repeat' split_ifs at *
    all_goals simp_all
  right_inv w := by
    have hle : w.1.1.1.1 ≤ w.1.1.2.1 := w.1.2.1; have := w.1.2.2; have := w.2; rw [hVertex_eq_iff]
    simp only [vToHVertex_fst, vToHVertex_snd, hToVVertex_fst, hToVVertex_snd]
    generalize w.1.1.1.1 = wx at *; generalize w.1.1.2.1 = wy at *; repeat' split_ifs at *
    all_goals first | simp_all; done | (simp_all; omega)
private lemma vToHEquiv_bottom (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    vToHEquiv n hn (topThreeBottom n i) = hGraphShiftedBottom n i := by
  rw [hVertex_eq_iff]; dsimp only [vToHEquiv]
  simp only [Equiv.coe_fn_mk, vToHVertex_fst, vToHVertex_snd]; split_ifs with h0 h1
  · exfalso; have := h0.2; rw [topThreeBottom_apply_snd] at this; omega
  · exfalso; have := h1.2; rw [topThreeBottom_apply_snd] at this; omega
  · simp [topThreeBottom_apply_fst, topThreeBottom_apply_snd]
private lemma even_add_one_add_one (a b : ℕ) : Even (a + 1 + (b + 1)) ↔ Even (a + b) := by
  simp only [Nat.even_iff]; omega
private lemma vToHEquiv_adj_iff (n : ℕ) (hn : 1 ≤ n) (u v : TopThreeRowsVertex n) :
    ((topThreeRowsGraph n).Adj u v ∧ s(u, v) ≠ s(vPt01 n, vPt11 n)) ↔
      ((hGraph n).Adj (vToHEquiv n hn u) (vToHEquiv n hn v) ∧
        s(vToHEquiv n hn u, vToHEquiv n hn v) ≠ s(hCorner12 n hn, hCorner13 n hn)) := by
  have huxy : u.1.1.1 ≤ u.1.2.1 := u.2.1; have := u.2.2
  have hvxy : v.1.1.1 ≤ v.1.2.1 := v.2.1; have := v.2.2; dsimp only [vToHEquiv]
  simp only [Equiv.coe_fn_mk, topThreeRowsGraph_adj, hGraph_adj, isoscelesTriangleGraph_adj,
    isoscelesVertex_mk_eq_iff, ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, not_or, not_and, Fin.ext_iff]
  rw [vVertex_eq_iff u (vPt01 n), vVertex_eq_iff v (vPt11 n), vVertex_eq_iff u (vPt11 n),
    vVertex_eq_iff v (vPt01 n), hVertex_eq_iff (vToHVertex n hn u) (hCorner12 n hn),
    hVertex_eq_iff (vToHVertex n hn v) (hCorner13 n hn),
    hVertex_eq_iff (vToHVertex n hn u) (hCorner13 n hn),
    hVertex_eq_iff (vToHVertex n hn v) (hCorner12 n hn)]
  simp only [vToHVertex_fst, vToHVertex_snd, mkVVertex_fst, mkVVertex_snd, mkHVertex_fst,
    mkHVertex_snd]; generalize u.1.1.1 = ux at *; generalize u.1.2.1 = uy at *
  generalize v.1.1.1 = vx at *; generalize v.1.2.1 = vy at *; repeat' split_ifs at *
  all_goals first | (simp only [even_add_one_add_one] at *; simp_all [Nat.even_iff]; done)
                  | (simp only [even_add_one_add_one] at *; simp_all [Nat.even_iff]; omega)
private lemma vPt00_adj_only (n : ℕ) (z : TopThreeRowsVertex n)
    (hz1 : z ≠ vPt01 n) (hz2 : z ≠ vPt11 n) : ¬ (topThreeRowsGraph n).Adj (vPt00 n) z := by
  intro hadj; have hle : z.1.1.1 ≤ z.1.2.1 := z.2.1; rw [ne_eq, vVertex_eq_iff] at hz1 hz2
  simp only [topThreeRowsGraph_adj, isoscelesTriangleGraph_adj, isoscelesVertex_mk_eq_iff, ne_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, mkVVertex_fst, mkVVertex_snd] at *
  omega
private lemma hCorner02_adj_only (n : ℕ) (hn : 1 ≤ n) (z : HVertex n) (hz1 : z ≠ hCorner12 n hn)
    (hz2 : z ≠ hCorner13 n hn) : ¬ (hGraph n).Adj (hCorner02 n hn) z := by
  intro hadj; have hle : z.1.1.1.1 ≤ z.1.1.2.1 := z.1.2.1; have := z.1.2.2; have := z.2
  rw [ne_eq, hVertex_eq_iff] at hz1 hz2
  simp only [hGraph_adj, topThreeRowsGraph_adj, isoscelesTriangleGraph_adj,
    isoscelesVertex_mk_eq_iff, ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.ext_iff, mkHVertex_fst, mkHVertex_snd] at hadj hz1 hz2; omega
private def vToHDeleteEquiv (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) :
    TopThreeRowsDeleteVertex n S ≃ HGraphShiftedDeleteVertex n S where
  toFun u := ⟨vToHEquiv n hn u.1, fun i hi heq ↦ u.2 i hi ((vToHEquiv n hn).injective
    (heq.trans (vToHEquiv_bottom n hn i).symm))⟩
  invFun w := ⟨(vToHEquiv n hn).symm w.1, fun i hi heq ↦ w.2 i hi (by
    have h1 := congrArg (vToHEquiv n hn) heq
    rwa [(vToHEquiv n hn).apply_symm_apply, vToHEquiv_bottom] at h1)⟩
  left_inv u := Subtype.ext ((vToHEquiv n hn).left_inv u.1)
  right_inv w := Subtype.ext ((vToHEquiv n hn).right_inv w.1)
private lemma ne_topThreeBottom_of_diff {n : ℕ} {v : TopThreeRowsVertex n}
    (h : v.1.2.1 - v.1.1.1 < 2) (j : Fin n) : v ≠ topThreeBottom n j := by
  intro heq; rw [vVertex_eq_iff, topThreeBottom_apply_fst, topThreeBottom_apply_snd] at heq; omega
private def mkDelVPt {n : ℕ} (v : TopThreeRowsVertex n) (h : v.1.2.1 - v.1.1.1 < 2 := by simp)
    (S : Finset (Fin n)) : TopThreeRowsDeleteVertex n S :=
  ⟨v, fun j _ ↦ ne_topThreeBottom_of_diff h j⟩

/-- Deleting the shifted bottom vertices `hGraphShiftedBottom n i` (`i ∈ S`) from $H_n$ leaves the
exact same number of perfect matchings as deleting `topThreeBottom n i` (`i ∈ S`) from $V_n$. -/
theorem hGraphShiftedDelete_perfectMatchingCount_eq (n : ℕ) (S : Finset (Fin n)) :
    (hGraphShiftedDelete n S).perfectMatchingCount =
      (topThreeRowsGraphDelete n S).perfectMatchingCount := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hH : Fintype.card (HGraphShiftedDeleteVertex 0 S) = 3 := by
      rw [Fintype.card_congr (⟨Subtype.val, fun v ↦ ⟨v, fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩ : HGraphShiftedDeleteVertex 0 S ≃ HVertex 0), card_hVertex]
    have hV : Fintype.card (TopThreeRowsDeleteVertex 0 S) = 3 := by
      rw [Fintype.card_congr (⟨Subtype.val, fun v ↦ ⟨v, fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩ : TopThreeRowsDeleteVertex 0 S ≃ TopThreeRowsVertex 0),
        card_topThreeRowsVertex]
    rw [SimpleGraph.perfectMatchingCount_of_odd _ (by rw [hH]; exact ⟨1, rfl⟩),
      SimpleGraph.perfectMatchingCount_of_odd _ (by rw [hV]; exact ⟨1, rfl⟩)]
  · let vt0 := mkDelVPt (vPt00 n) (S := S); let vm0 := mkDelVPt (vPt01 n) (S := S)
    let vt1 := mkDelVPt (vPt11 n) (S := S)
    rw [← deleteEdgeGraph_perfectMatchingCount (topThreeRowsGraphDelete n S) vt0 vm0 vt1
      (sub_ne_of_snd (by simp [vt0, vm0, mkDelVPt])) (sub_ne_of_snd (by simp [vt0, vt1, mkDelVPt]))
      (fun z hz1 hz2 ↦ vPt00_adj_only n z.1 (fun h ↦ hz1 (Subtype.ext h))
        (fun h ↦ hz2 (Subtype.ext h)))]
    have hsymV (u v : TopThreeRowsDeleteVertex n S) :
        (s(u, v) ≠ s(vm0, vt1)) ↔ (s(u.1, v.1) ≠ s(vPt01 n, vPt11 n)) := by
      simp only [ne_eq, Sym2.eq_iff, Subtype.ext_iff]; rfl
    by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
    · refine (iso_perfectMatchingCount_eq ⟨vToHDeleteEquiv n hn S, fun {u v} ↦ ?_⟩).symm
      rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj, hGraphShiftedDelete_adj]
      have hne (x : TopThreeRowsDeleteVertex n S) : vToHEquiv n hn x.1 ≠ hCorner13 n hn :=
        fun heq ↦ x.2 ⟨0, hn⟩ h0 ((vToHEquiv n hn).injective (by
          rw [vToHEquiv_bottom n hn ⟨0, hn⟩, heq, hVertex_eq_iff, hGraphShiftedBottom_apply_fst,
            hGraphShiftedBottom_apply_snd]; exact ⟨rfl, rfl⟩))
      have hsym : s(vToHEquiv n hn u.1, vToHEquiv n hn v.1) ≠ s(hCorner12 n hn, hCorner13 n hn) :=
        fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hne v h; exact hne u h]
      dsimp only [vToHDeleteEquiv]; rw [hsymV, vToHEquiv_adj_iff n hn u.1 v.1, and_iff_left hsym]
      rfl
    · let hb0 : HGraphShiftedDeleteVertex n S := ⟨hCorner02 n hn, fun i _ h ↦ by
        rw [hVertex_eq_iff, hGraphShiftedBottom_apply_fst] at h; simp at h⟩
      let hm0 : HGraphShiftedDeleteVertex n S := ⟨hCorner12 n hn, fun i _ h ↦ by
        rw [hVertex_eq_iff, hGraphShiftedBottom_apply_snd] at h; simp at h⟩
      let hb1 : HGraphShiftedDeleteVertex n S := ⟨hCorner13 n hn, fun i hi h ↦ h0 ((Fin.ext (by
        rw [hVertex_eq_iff, hGraphShiftedBottom_apply_fst, mkHVertex_fst] at h
        exact (Nat.succ_inj.mp h.1).symm) : i = ⟨0, hn⟩) ▸ hi)⟩
      rw [← deleteEdgeGraph_perfectMatchingCount (hGraphShiftedDelete n S) hb0 hm0 hb1
        (fun h ↦ by have := (hVertex_eq_iff _ _).mp (congrArg Subtype.val h); simp [hb0, hm0] at *)
        (fun h ↦ by have := (hVertex_eq_iff _ _).mp (congrArg Subtype.val h); simp [hb0, hb1] at *)
        (fun z hz1 hz2 ↦ hCorner02_adj_only n hn z.1 (fun h ↦ hz1 (Subtype.ext h))
          (fun h ↦ hz2 (Subtype.ext h)))]
      refine (iso_perfectMatchingCount_eq ⟨vToHDeleteEquiv n hn S, fun {u v} ↦ ?_⟩).symm
      rw [deleteEdgeGraph_adj, deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj,
        hGraphShiftedDelete_adj]
      have hsymH : (s(vToHDeleteEquiv n hn S u, vToHDeleteEquiv n hn S v) ≠ s(hm0, hb1)) ↔
          (s(vToHEquiv n hn u.1, vToHEquiv n hn v.1) ≠ s(hCorner12 n hn, hCorner13 n hn)) := by
        simp only [ne_eq, Sym2.eq_iff, Subtype.ext_iff]; rfl
      dsimp only [vToHDeleteEquiv] at hsymH ⊢; rw [hsymV, hsymH]
      exact (vToHEquiv_adj_iff n hn u.1 v.1).symm
end HGraphEquivalence
/-! ### 2. Exact Matching Count of $V_n \setminus S$ -/
section TopThreeRowsCounting
private lemma topThreeRowsGraph_adj_iff (n : ℕ) (u v : TopThreeRowsVertex n) :
    (topThreeRowsGraph n).Adj u v ↔ ¬(u.1.1.1 = v.1.1.1 ∧ u.1.2.1 = v.1.2.1) ∧
      ((u.1.1.1 : ℤ) - v.1.1.1 = -1 ∨ (u.1.1.1 : ℤ) - v.1.1.1 = 0 ∨ (u.1.1.1 : ℤ) - v.1.1.1 = 1) ∧
      ((u.1.2.1 : ℤ) - v.1.2.1 = -1 ∨ (u.1.2.1 : ℤ) - v.1.2.1 = 0 ∨ (u.1.2.1 : ℤ) - v.1.2.1 = 1) ∧
      (u.1.1.1 = v.1.1.1 ∨ u.1.2.1 = v.1.2.1 ∨ Even (u.1.1.1 + u.1.2.1)) := by
  simp only [topThreeRowsGraph_adj, isoscelesTriangleGraph_adj, isoscelesVertex_mk_eq_iff,
    ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
private lemma topThreeRowsGraph_adj_of_coords {n : ℕ} (u v : TopThreeRowsVertex n)
    (hne : ¬(u.1.1.1 = v.1.1.1 ∧ u.1.2.1 = v.1.2.1) := by simp <;> omega)
    (hx : (u.1.1.1 : ℤ) - v.1.1.1 = -1 ∨ (u.1.1.1 : ℤ) - v.1.1.1 = 0 ∨
      (u.1.1.1 : ℤ) - v.1.1.1 = 1 := by simp <;> omega)
    (hy : (u.1.2.1 : ℤ) - v.1.2.1 = -1 ∨ (u.1.2.1 : ℤ) - v.1.2.1 = 0 ∨
      (u.1.2.1 : ℤ) - v.1.2.1 = 1 := by simp <;> omega)
    (hdiag : u.1.1.1 = v.1.1.1 ∨ u.1.2.1 = v.1.2.1 ∨
      (u.1.1.1 + u.1.2.1) % 2 = 0 := by simp <;> omega) : (topThreeRowsGraph n).Adj u v := by
  rw [topThreeRowsGraph_adj_iff, Nat.even_iff]; exact ⟨hne, hx, hy, hdiag⟩
private lemma hGraph_adj_iff (n : ℕ) (u v : HVertex n) :
    (hGraph n).Adj u v ↔ ¬(u.1.1.1.1 = v.1.1.1.1 ∧ u.1.1.2.1 = v.1.1.2.1) ∧
      ((u.1.1.1.1 : ℤ) - v.1.1.1.1 = -1 ∨ (u.1.1.1.1 : ℤ) - v.1.1.1.1 = 0 ∨
        (u.1.1.1.1 : ℤ) - v.1.1.1.1 = 1) ∧
      ((u.1.1.2.1 : ℤ) - v.1.1.2.1 = -1 ∨ (u.1.1.2.1 : ℤ) - v.1.1.2.1 = 0 ∨
        (u.1.1.2.1 : ℤ) - v.1.1.2.1 = 1) ∧
      (u.1.1.1.1 = v.1.1.1.1 ∨ u.1.1.2.1 = v.1.1.2.1 ∨ Even (u.1.1.1.1 + u.1.1.2.1)) := by
  simp only [hGraph_adj, topThreeRowsGraph_adj, isoscelesTriangleGraph_adj,
    isoscelesVertex_mk_eq_iff, ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
private lemma topThreeRowsGraph_one_perfectMatchingCount :
    (topThreeRowsGraph 1).perfectMatchingCount = 3 := by
  have hpeel := two_neighbor_peel_perfectMatchingCount (topThreeRowsGraph 1) (vPt00 1) (vPt01 1)
    (vPt11 1) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _)
    (topThreeRowsGraph_adj_of_coords _ _) (topThreeRowsGraph_adj_of_coords _ _) (vPt00_adj_only 1)
  have hterm1 : ((topThreeRowsGraph 1).induce
      {x : TopThreeRowsVertex 1 | x ≠ vPt00 1 ∧ x ≠ vPt01 1}).perfectMatchingCount = 2 :=
    four_cycle_perfectMatchingCount (topThreeRowsGraph 1) (fun x ↦ x ≠ vPt00 1 ∧ x ≠ vPt01 1)
      (vPt22 0) (vPt12 0) (vPt11 1) (vPt02 0) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _)
      (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (topThreeRowsGraph_adj_of_coords _ _)
      (topThreeRowsGraph_adj_of_coords _ _) (topThreeRowsGraph_adj_of_coords _ _)
      (topThreeRowsGraph_adj_of_coords _ _) (fun z _ hz1 hz2 hadj ↦ by
        have hle : z.1.1.1 ≤ z.1.2.1 := z.2.1; rw [ne_eq, vVertex_eq_iff] at hz1 hz2
        rw [topThreeRowsGraph_adj_iff] at hadj
        simp only [mkVVertex_fst, mkVVertex_snd] at *; omega)
      (fun x ↦ by have := x.1.2.isLt; have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1
                  simp only [ne_eq, vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd]; omega)
  let P2 : TopThreeRowsVertex 1 → Prop := fun x ↦ x ≠ vPt00 1 ∧ x ≠ vPt11 1
  let G2 := (topThreeRowsGraph 1).induce {x | P2 x}
  have hmem (v : TopThreeRowsVertex 1) (hv : v.1.2.1 = 2 ∨ (v.1.1.1 = 0 ∧ v.1.2.1 = 1)) : P2 v :=
    ⟨vVertex_ne _ _ (by simp; omega), vVertex_ne _ _ (by simp; omega)⟩
  let w01 : {x // P2 x} := ⟨vPt01 1, hmem _ (Or.inr ⟨rfl, rfl⟩)⟩
  let w02 : {x // P2 x} := ⟨vPt02 0, hmem _ (Or.inl rfl)⟩
  let w12 : {x // P2 x} := ⟨vPt12 0, hmem _ (Or.inl rfl)⟩
  let w22 : {x // P2 x} := ⟨vPt22 0, hmem _ (Or.inl rfl)⟩
  have hterm2 : G2.perfectMatchingCount = 1 :=
    (one_neighbor_peel_perfectMatchingCount G2 w01 w02 (subtype_vVertex_ne _ _ (by simp [w01, w02]))
      (topThreeRowsGraph_adj_of_coords (vPt01 1) (vPt02 0)) (fun ⟨z, hz⟩ hzne hadj ↦ by
        have := z.1.2.isLt; have hle : z.1.1.1 ≤ z.1.2.1 := z.2.1
        rw [ne_eq, Subtype.ext_iff, vVertex_eq_iff] at hzne
        have hz1 := (vVertex_eq_iff _ _).not.mp hz.1; have hz2 := (vVertex_eq_iff _ _).not.mp hz.2
        rw [SimpleGraph.induce_adj, topThreeRowsGraph_adj_iff] at hadj
        simp only [w01, w02, mkVVertex_fst, mkVVertex_snd, Nat.even_iff] at *; omega)).trans
    (single_edge_perfectMatchingCount G2 (fun x ↦ x ≠ w01 ∧ x ≠ w02) w12 w22
      (subtype_vVertex_ne _ _ (by simp [w12, w22]))
      (topThreeRowsGraph_adj_of_coords (vPt12 0) (vPt22 0)) (fun ⟨x, hx⟩ ↦ by
        have := x.1.2.isLt; have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1
        have hx1 := (vVertex_eq_iff _ _).not.mp hx.1; have hx2 := (vVertex_eq_iff _ _).not.mp hx.2
        simp only [ne_eq, Subtype.mk.injEq, vVertex_eq_iff, w01, w02, w12, w22,
          mkVVertex_fst, mkVVertex_snd] at hx1 hx2 ⊢; omega))
  rw [hpeel, hterm1, hterm2]
private lemma topThreeRowsGraphDelete_empty_perfectMatchingCount (n : ℕ) :
    (topThreeRowsGraphDelete n ∅).perfectMatchingCount =
      (topThreeRowsGraph n).perfectMatchingCount :=
  iso_perfectMatchingCount_eq (G := topThreeRowsGraphDelete n ∅) (H := topThreeRowsGraph n)
    ⟨⟨Subtype.val, fun v ↦ ⟨v, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ topThreeRowsGraphDelete_adj n ∅ _ _⟩
private lemma hGraph_empty_perfectMatchingCount (m : ℕ) :
    (hGraph m).perfectMatchingCount = (topThreeRowsGraph m).perfectMatchingCount := by
  rw [iso_perfectMatchingCount_eq (G := hGraph m) (H := hGraphShiftedDelete m ∅)
      ⟨⟨fun v ↦ ⟨v, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩, fun {_ _} ↦ (hGraphShiftedDelete_adj m ∅ _ _).symm⟩,
    hGraphShiftedDelete_perfectMatchingCount_eq m ∅,
    topThreeRowsGraphDelete_empty_perfectMatchingCount m]
private lemma topThreeRows_shift_perfectMatchingCount (m k : ℕ) :
    ((topThreeRowsGraph (m + k)).induce
      {v : TopThreeRowsVertex (m + k) | k ≤ v.1.1.1}).perfectMatchingCount =
      (topThreeRowsGraph m).perfectMatchingCount :=
  induce_perfectMatchingCount_eq (topThreeRowsGraph (m + k)) (fun v ↦ k ≤ v.1.1.1)
    (topThreeRowsGraph m) ⟨fun v ↦ mkVVertex (v.1.1.1.1 - k) (v.1.1.2.1 - k)
        (by have := v.1.1.2.isLt; have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega)
        (by have := v.1.1.2.isLt; omega) (by have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega)
        (by have := v.1.2.2; have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega),
      fun w ↦ ⟨mkVVertex (w.1.1.1 + k) (w.1.2.1 + k) (by have := w.1.2.isLt; omega)
        (by have := w.1.2.isLt; omega) (by have h : w.1.1.1 ≤ w.1.2.1 := w.2.1; omega)
        (by have := w.2.2; omega), by simp⟩, fun v ↦ Subtype.ext ((vVertex_eq_iff _ _).mpr
        (by have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; have := v.2; simp; omega)),
      fun w ↦ (vVertex_eq_iff _ _).mpr (by simp)⟩ (fun u v ↦ by
      have := u.2; have hu : u.1.1.1.1 ≤ u.1.1.2.1 := u.1.2.1
      have := v.2; have hv : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1
      rw [topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [Equiv.coe_fn_mk, mkVVertex_fst, mkVVertex_snd, Nat.even_iff]; omega)
private def hShiftEquiv (m k : ℕ) :
    {v : TopThreeRowsVertex (m + 1 + k) // k ≤ v.1.1.1 ∧ k + 2 ≤ v.1.2.1} ≃ HVertex m where
  toFun v := mkHVertex (v.1.1.1.1 - k) (v.1.1.2.1 - k)
    (by have := v.1.1.2.isLt; have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega)
    (by have := v.1.1.2.isLt; omega) (by have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega)
    (by have := v.1.2.2; have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1; omega) (by have := v.2.2; omega)
  invFun w := ⟨mkVVertex (w.1.1.1.1 + k) (w.1.1.2.1 + k) (by have := w.1.1.2.isLt; omega)
    (by have := w.1.1.2.isLt; omega) (by have h : w.1.1.1.1 ≤ w.1.1.2.1 := w.1.2.1; omega)
    (by have := w.1.2.2; omega), ⟨by simp, by have := w.2; simp; omega⟩⟩
  left_inv v := Subtype.ext ((vVertex_eq_iff _ _).mpr (by
    have := v.2.1; have h : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1
    simp only [mkVVertex_fst, mkVVertex_snd, mkHVertex_fst, mkHVertex_snd]; omega))
  right_inv w := (hVertex_eq_iff _ _).mpr
    (by simp only [mkVVertex_fst, mkVVertex_snd, mkHVertex_fst, mkHVertex_snd]; omega)
private lemma hGraph_shift_perfectMatchingCount (m k : ℕ) :
    ((topThreeRowsGraph (m + 1 + k)).induce
      {v : TopThreeRowsVertex (m + 1 + k) | k ≤ v.1.1.1 ∧ k + 2 ≤ v.1.2.1}).perfectMatchingCount =
      (topThreeRowsGraph m).perfectMatchingCount := by
  rw [← hGraph_empty_perfectMatchingCount m]
  refine iso_perfectMatchingCount_eq ⟨hShiftEquiv m k, fun {u v} ↦ ?_⟩
  have := u.2.1; have hu : u.1.1.1.1 ≤ u.1.1.2.1 := u.1.2.1
  have := v.2.1; have hv : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1
  have huf : (hShiftEquiv m k u).1.1.1.1 = u.1.1.1.1 - k := rfl
  have hus : (hShiftEquiv m k u).1.1.2.1 = u.1.1.2.1 - k := rfl
  have hvf : (hShiftEquiv m k v).1.1.1.1 = v.1.1.1.1 - k := rfl
  have hvs : (hShiftEquiv m k v).1.1.2.1 = v.1.1.2.1 - k := rfl
  rw [SimpleGraph.induce_adj, topThreeRowsGraph_adj_iff, hGraph_adj_iff]
  simp only [huf, hus, hvf, hvs, Nat.even_iff]; omega
private def L4Pred (n : ℕ) (x : TopThreeRowsVertex n) : Prop :=
  x.1.1.1 ≤ 1 ∧ x.1.2.1 ≤ 2 ∧ ¬ (x.1.1.1 = 1 ∧ x.1.2.1 = 2)
private instance instDecidablePredL4Pred (n : ℕ) : DecidablePred (L4Pred n) :=
  fun x ↦ inferInstanceAs (Decidable (x.1.1.1 ≤ 1 ∧ x.1.2.1 ≤ 2 ∧ ¬ (x.1.1.1 = 1 ∧ x.1.2.1 = 2)))
private lemma leftFour_perfectMatchingCount (m : ℕ) :
    ((topThreeRowsGraph (m + 2)).induce {x | L4Pred (m + 2) x}).perfectMatchingCount = 2 :=
  four_cycle_perfectMatchingCount (topThreeRowsGraph (m + 2)) (L4Pred (m + 2))
    (vPt00 (m + 2)) (vPt01 (m + 2)) (vPt11 (m + 2)) (vPt02 (m + 1))
    (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _)
    (vVertex_ne _ _) (topThreeRowsGraph_adj_of_coords _ _) (topThreeRowsGraph_adj_of_coords _ _)
    (topThreeRowsGraph_adj_of_coords _ _) (topThreeRowsGraph_adj_of_coords _ _)
    (fun z _ hz1 hz2 hadj ↦ by
      have hle : z.1.1.1 ≤ z.1.2.1 := z.2.1; rw [ne_eq, vVertex_eq_iff] at hz1 hz2
      rw [topThreeRowsGraph_adj_iff] at hadj; simp only [mkVVertex_fst, mkVVertex_snd] at *; omega)
    (fun x ↦ by have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1
                simp only [L4Pred, vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd]; omega)
private lemma leftFour_card (m : ℕ) :
    Fintype.card {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x} = 4 :=
  Fintype.card_congr (α := {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x}) (β := Fin 4)
    ⟨fun x ↦ if x.1.1.1.1 = 0 ∧ x.1.1.2.1 = 0 then 0 else if x.1.1.1.1 = 0 ∧ x.1.1.2.1 = 1 then 1
        else if x.1.1.1.1 = 1 ∧ x.1.1.2.1 = 1 then 2 else 3,
      fun | 0 => ⟨vPt00 (m + 2), by simp [L4Pred]⟩ | 1 => ⟨vPt01 (m + 2), by simp [L4Pred]⟩
          | 2 => ⟨vPt11 (m + 2), by simp [L4Pred]⟩ | 3 => ⟨vPt02 (m + 1), by simp [L4Pred]⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1; rw [vVertex_eq_iff]; dsimp only [L4Pred] at hx
        dsimp only; split_ifs <;> simp only [mkVVertex_fst, mkVVertex_snd] <;> omega),
      fun k ↦ by fin_cases k <;> rfl⟩
private def partSumEquiv {α : Type*} (P Q R : α → Prop) [DecidablePred Q]
    (hpart : ∀ x, P x ↔ Q x ∨ R x) (hdisj : ∀ x, ¬ (Q x ∧ R x)) :
    {x // P x} ≃ {x // Q x} ⊕ {x // R x} where
  toFun := fun ⟨x, hx⟩ ↦
    if hQ : Q x then .inl ⟨x, hQ⟩ else .inr ⟨x, ((hpart x).mp hx).resolve_left hQ⟩
  invFun | .inl ⟨x, hx⟩ => ⟨x, (hpart x).mpr (Or.inl hx)⟩
         | .inr ⟨x, hx⟩ => ⟨x, (hpart x).mpr (Or.inr hx)⟩
  left_inv := fun ⟨x, _⟩ ↦ by by_cases hQ : Q x <;> simp [hQ]
  right_inv | .inl ⟨x, hx⟩ => by simp [hx]
            | .inr ⟨x, hx⟩ => by dsimp only; rw [dite_eq_right (fun hQ ↦ (hdisj x ⟨hQ, hx⟩).elim)]
private lemma succ_succ_even_term (m : ℕ) (u₀ : TopThreeRowsVertex (m + 2))
    (RP : TopThreeRowsVertex (m + 2) → Prop) [DecidablePred RP]
    (a₀ : {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x})
    (b₀ : {x : TopThreeRowsVertex (m + 2) // RP x})
    (hpart : ∀ x, (x ≠ vPt12 (m + 1) ∧ x ≠ u₀) ↔ (L4Pred (m + 2) x ∨ RP x))
    (hdisj : ∀ x, ¬ (L4Pred (m + 2) x ∧ RP x))
    (hcross : ∀ a : {x // L4Pred (m + 2) x}, ∀ b : {x // RP x},
      (a ≠ a₀ ∨ b ≠ b₀) → ¬ (topThreeRowsGraph (m + 2)).Adj a.1 b.1)
    (hR : ((topThreeRowsGraph (m + 2)).induce {x | RP x}).perfectMatchingCount =
      (topThreeRowsGraph m).perfectMatchingCount) :
    ((topThreeRowsGraph (m + 2)).induce {x | x ≠ vPt12 (m + 1) ∧ x ≠ u₀}).perfectMatchingCount =
      2 * (topThreeRowsGraph m).perfectMatchingCount := by
  classical
  let G := (topThreeRowsGraph (m + 2)).induce {x | x ≠ vPt12 (m + 1) ∧ x ≠ u₀}
  let G_A := (topThreeRowsGraph (m + 2)).induce {x | L4Pred (m + 2) x}
  let G_B := (topThreeRowsGraph (m + 2)).induce {x | RP x}
  let e := partSumEquiv _ _ RP hpart hdisj; let w := (G.toEdgeWeight ℕ).comap e.symm
  have hw := WeightedGraph.matchingGenFun_congr e (G.toEdgeWeight ℕ)
  have hcut := WeightedGraph.EdgeWeight.matchingGenFun_cutBridge_of_even w a₀ b₀
    (fun a b hab ↦ by
      simp only [w, WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
      exact ite_eq_right (hcross a b hab))
    (by convert (by rw [leftFour_card m]; exact ⟨2, rfl⟩ : Even (Fintype.card _)))
  have hAeq : w.restrictInl = G_A.toEdgeWeight ℕ := by ext a₁ a₂; rfl
  have hBeq : w.restrictInr = G_B.toEdgeWeight ℕ := by ext b₁ b₂; rfl
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G, ← hw, hcut, hAeq, hBeq,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, ← Nat.cast_mul, Nat.cast_id,
    leftFour_perfectMatchingCount m, hR]
private lemma succ_succ_odd_term (m : ℕ) (u₀ : TopThreeRowsVertex (m + 2))
    (RP : TopThreeRowsVertex (m + 2) → Prop) [DecidablePred RP]
    (a₀ : {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x ∧ x ≠ u₀})
    (b₀ : {x : TopThreeRowsVertex (m + 2) // RP x})
    (hpart : ∀ x, (x ≠ vPt12 (m + 1) ∧ x ≠ u₀) ↔ ((L4Pred (m + 2) x ∧ x ≠ u₀) ∨ RP x))
    (hdisj : ∀ x, ¬ ((L4Pred (m + 2) x ∧ x ≠ u₀) ∧ RP x))
    (hadj : (topThreeRowsGraph (m + 2)).Adj a₀.1 b₀.1)
    (hcross : ∀ a : {x // L4Pred (m + 2) x ∧ x ≠ u₀}, ∀ b : {x // RP x},
      (a ≠ a₀ ∨ b ≠ b₀) → ¬ (topThreeRowsGraph (m + 2)).Adj a.1 b.1)
    (hcard : Fintype.card {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x ∧ x ≠ u₀} = 3)
    (hLrem : (((topThreeRowsGraph (m + 2)).induce {x | L4Pred (m + 2) x ∧ x ≠ u₀}).induce
      {a | a ≠ a₀}).perfectMatchingCount = 1)
    (hRrem : (((topThreeRowsGraph (m + 2)).induce {x | RP x}).induce
      {b | b ≠ b₀}).perfectMatchingCount = (topThreeRowsGraph m).perfectMatchingCount) :
    ((topThreeRowsGraph (m + 2)).induce {x | x ≠ vPt12 (m + 1) ∧ x ≠ u₀}).perfectMatchingCount =
      (topThreeRowsGraph m).perfectMatchingCount := by
  classical
  let G := (topThreeRowsGraph (m + 2)).induce {x | x ≠ vPt12 (m + 1) ∧ x ≠ u₀}
  let G_A := (topThreeRowsGraph (m + 2)).induce {x | L4Pred (m + 2) x ∧ x ≠ u₀}
  let G_B := (topThreeRowsGraph (m + 2)).induce {x | RP x}
  let e := partSumEquiv _ _ RP hpart hdisj; let w := (G.toEdgeWeight ℕ).comap e.symm
  have hw := WeightedGraph.matchingGenFun_congr e (G.toEdgeWeight ℕ)
  have hcut := WeightedGraph.EdgeWeight.matchingGenFun_cutBridge_of_odd w a₀ b₀
    (fun a b hab ↦ by
      simp only [w, WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
      exact ite_eq_right (hcross a b hab))
    (by convert (by rw [hcard]; exact ⟨1, rfl⟩ : Odd (Fintype.card _)))
  have hwt0 : w.weight (.inl a₀) (.inr b₀) = 1 := by
    simp only [w, WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
    exact ite_eq_left hadj
  have hAeq : w.restrictInlSubtype {a // a ≠ a₀} =
      (G_A.induce {a : _ | a ≠ a₀}).toEdgeWeight ℕ := by ext a₁ a₂; rfl
  have hBeq : w.restrictInrSubtype {b // b ≠ b₀} =
      (G_B.induce {b : _ | b ≠ b₀}).toEdgeWeight ℕ := by ext b₁ b₂; rfl
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G, ← hw, hcut, hwt0,
    one_mul, hAeq, hBeq, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, ← Nat.cast_mul, Nat.cast_id,
    hLrem, hRrem, one_mul]
private abbrev Rt1Pred (n : ℕ) (x : TopThreeRowsVertex n) : Prop :=
  (x.1.1.1 = 1 ∧ x.1.2.1 = 3) ∨ 2 ≤ x.1.1.1
private abbrev Rt2Pred (n : ℕ) (x : TopThreeRowsVertex n) : Prop := 1 ≤ x.1.1.1 ∧ 3 ≤ x.1.2.1
private abbrev Rb1Pred (n : ℕ) (x : TopThreeRowsVertex n) : Prop := 2 ≤ x.1.1.1
private lemma l4_rt1_adj_only {m : ℕ} {a b : TopThreeRowsVertex (m + 2)}
    (ha : L4Pred (m + 2) a) (hb : Rt1Pred (m + 2) b) (hadj : (topThreeRowsGraph (m + 2)).Adj a b) :
    (a = vPt02 (m + 1) ∧ b = vPt13 m) ∨ (a = vPt11 (m + 2) ∧ b = vPt22 (m + 1)) := by
  have ha1 : a.1.1.1 ≤ a.1.2.1 := a.2.1; have hb1 : b.1.1.1 ≤ b.1.2.1 := b.2.1
  rw [topThreeRowsGraph_adj_iff, Nat.even_iff] at hadj; dsimp only [L4Pred, Rt1Pred] at ha hb
  rw [vVertex_eq_iff, vVertex_eq_iff, vVertex_eq_iff, vVertex_eq_iff]
  simp only [mkVVertex_fst, mkVVertex_snd]; omega
private lemma succ_succ_L4_rem_card (m : ℕ) (u₀ : TopThreeRowsVertex (m + 2))
    (hu₀ : L4Pred (m + 2) u₀) :
    Fintype.card {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x ∧ x ≠ u₀} = 3 := by
  rw [Fintype.card_congr (⟨fun ⟨x, hx, hne⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hne (congrArg Subtype.val h)⟩,
    fun ⟨⟨x, hx⟩, hne⟩ ↦ ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩, fun ⟨_, _, _⟩ ↦ rfl,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ : {x // L4Pred (m + 2) x ∧ x ≠ u₀} ≃
      {x : {y : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) y} // x ≠ ⟨u₀, hu₀⟩}),
    Fintype.card_subtype_compl, leftFour_card m, Fintype.card_subtype_eq]
private lemma succ_succ_L4_rem_matching (m : ℕ) (u₀ : TopThreeRowsVertex (m + 2))
    (hu₀ : u₀ = vPt11 (m + 2) ∨ u₀ = vPt02 (m + 1))
    (a₀ : {x : TopThreeRowsVertex (m + 2) // L4Pred (m + 2) x ∧ x ≠ u₀})
    (ha₀ : a₀.1 = vPt02 (m + 1) ∨ a₀.1 = vPt11 (m + 2)) :
    (((topThreeRowsGraph (m + 2)).induce {x | L4Pred (m + 2) x ∧ x ≠ u₀}).induce
      {a | a ≠ a₀}).perfectMatchingCount = 1 := by
  have hne0 (v : TopThreeRowsVertex (m + 2)) (hv : v.1.2.1 ≤ 1 ∧ v.1.1.1 = 0) : v ≠ u₀ := fun h ↦ by
    rw [vVertex_eq_iff] at h; rcases hu₀ with rfl | rfl <;>
      simp only [mkVVertex_fst, mkVVertex_snd] at h <;> omega
  refine single_edge_perfectMatchingCount _ (fun a ↦ a ≠ a₀)
    ⟨vPt00 (m + 2), by simp [L4Pred], hne0 _ (by simp)⟩
    ⟨vPt01 (m + 2), by simp [L4Pred], hne0 _ (by simp)⟩ (subtype_vVertex_ne _ _)
    (topThreeRowsGraph_adj_of_coords _ _ (hdiag := Or.inl rfl)) fun ⟨x, hxL, hxne⟩ ↦ ?_
  have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1
  have hxL' : x.1.1.1 ≤ 1 ∧ x.1.2.1 ≤ 2 ∧ ¬(x.1.1.1 = 1 ∧ x.1.2.1 = 2) := hxL
  have := (vVertex_eq_iff x u₀).not.mp hxne; have := (vVertex_eq_iff a₀.1 u₀).not.mp a₀.2.2
  have : (a₀.1.1.1.1 = 0 ∧ a₀.1.1.2.1 = 2) ∨ (a₀.1.1.1.1 = 1 ∧ a₀.1.1.2.1 = 1) := by
    rcases ha₀ with h | h <;> rw [h] <;> simp
  have : (u₀.1.1.1 = 1 ∧ u₀.1.2.1 = 1) ∨ (u₀.1.1.1 = 0 ∧ u₀.1.2.1 = 2) := by
    rcases hu₀ with rfl | rfl <;> simp
  simp only [ne_eq, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, mkVVertex_fst, mkVVertex_snd]; omega
private lemma topThreeRowsGraph_succ_succ (m : ℕ) :
    (topThreeRowsGraph (m + 2)).perfectMatchingCount =
      6 * (topThreeRowsGraph m).perfectMatchingCount := by
  have hp_expand := four_neighbor_expand_perfectMatchingCount (topThreeRowsGraph (m + 2))
    (vPt12 (m + 1)) (vPt22 (m + 1)) (vPt13 m) (vPt11 (m + 2)) (vPt02 (m + 1))
    (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _)
    (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _) (vVertex_ne _ _)
    (topThreeRowsGraph_adj_of_coords _ _ (hdiag := Or.inr (Or.inl rfl)))
    (topThreeRowsGraph_adj_of_coords _ _) (topThreeRowsGraph_adj_of_coords _ _)
    (topThreeRowsGraph_adj_of_coords _ _ (hdiag := Or.inr (Or.inl rfl)))
    (fun z hz1 hz2 hz3 hz4 hadj ↦ by
      have hle : z.1.1.1 ≤ z.1.2.1 := z.2.1; rw [ne_eq, vVertex_eq_iff] at hz1 hz2 hz3 hz4
      rw [topThreeRowsGraph_adj_iff] at hadj
      simp only [mkVVertex_fst, mkVVertex_snd, Nat.even_iff] at hz1 hz2 hz3 hz4 hadj; omega)
  let G_Rt1 := (topThreeRowsGraph (m + 2)).induce {x | Rt1Pred (m + 2) x}
  let G_Rt2 := (topThreeRowsGraph (m + 2)).induce {x | Rt2Pred (m + 2) x}
  let G_Rb1 := (topThreeRowsGraph (m + 2)).induce {x | Rb1Pred (m + 2) x}
  have hRt2_cnt := hGraph_shift_perfectMatchingCount m 1
  have hRb1_cnt := topThreeRows_shift_perfectMatchingCount m 2
  have hGt2 := succ_succ_even_term m (vPt22 (m + 1)) (Rt2Pred (m + 2))
    ⟨vPt02 (m + 1), by simp [L4Pred]⟩ ⟨vPt13 m, ⟨by simp, by simp⟩⟩
    (fun x ↦ by have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1; simp only [ne_eq, vVertex_eq_iff,
      L4Pred, mkVVertex_fst, mkVVertex_snd]; omega)
    (fun x ⟨h1, _⟩ ↦ by dsimp [L4Pred] at h1; omega) (fun ⟨a, ha⟩ ⟨b, _, hb2⟩ hab hadj ↦ by
      have hRt1 : Rt1Pred (m + 2) b := by have := b.2.2; dsimp [Rt1Pred]; omega
      rcases l4_rt1_adj_only ha hRt1 hadj with ⟨h1, h2⟩ | ⟨_, h2⟩
      · rcases hab with hab | hab <;> [exact hab (Subtype.ext h1); exact hab (Subtype.ext h2)]
      · rw [h2] at hb2; simp at hb2) hRt2_cnt
  have hGb1 := succ_succ_even_term m (vPt13 m) (Rb1Pred (m + 2))
    ⟨vPt11 (m + 2), by simp [L4Pred]⟩ ⟨vPt22 (m + 1), by simp⟩
    (fun x ↦ by have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1; simp only [ne_eq, vVertex_eq_iff,
      L4Pred, mkVVertex_fst, mkVVertex_snd]; omega)
    (fun x ⟨h1, _⟩ ↦ by dsimp [L4Pred] at h1; omega) (fun ⟨a, ha⟩ ⟨b, hb⟩ hab hadj ↦ by
      rcases l4_rt1_adj_only ha (Or.inr hb) hadj with ⟨_, h2⟩ | ⟨h1, h2⟩
      · dsimp [Rb1Pred] at hb; rw [h2] at hb; simp at hb
      · rcases hab with hab | hab <;> [exact hab (Subtype.ext h1); exact hab (Subtype.ext h2)])
    hRb1_cnt
  let a02' : {x // L4Pred (m + 2) x ∧ x ≠ vPt11 (m + 2)} :=
    ⟨vPt02 (m + 1), ⟨by simp [L4Pred], vVertex_ne _ _⟩⟩
  let b13_1 : {x // Rt1Pred (m + 2) x} := ⟨vPt13 m, Or.inl ⟨by simp, by simp⟩⟩
  have hGt1 := succ_succ_odd_term m (vPt11 (m + 2)) (Rt1Pred (m + 2)) a02' b13_1
    (fun x ↦ by have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1; have := x.2.2; simp only [ne_eq,
      vVertex_eq_iff, L4Pred, Rt1Pred, mkVVertex_fst, mkVVertex_snd]; omega)
    (fun x ⟨⟨h1, _⟩, h2⟩ ↦ by dsimp [L4Pred, Rt1Pred] at h1 h2; omega)
    (topThreeRowsGraph_adj_of_coords (vPt02 (m + 1)) (vPt13 m)) (fun a b hab hadj ↦ by
      rcases l4_rt1_adj_only a.2.1 b.2 hadj with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rcases hab with hab | hab <;> [exact hab (Subtype.ext h1); exact hab (Subtype.ext h2)]
      · exact a.2.2 h1) (succ_succ_L4_rem_card m _ (by simp [L4Pred]))
    (succ_succ_L4_rem_matching m _ (Or.inl rfl) a02' (Or.inl rfl))
    ((induce_perfectMatchingCount_eq G_Rt1 (fun b ↦ b ≠ b13_1) G_Rb1 ⟨fun ⟨⟨b, hbR⟩, hne⟩ ↦ ⟨b, by
        have := (vVertex_eq_iff _ _).not.mp (hne ∘ Subtype.ext)
        simp only [b13_1, mkVVertex_fst, mkVVertex_snd] at this
        dsimp [Rt1Pred, Rb1Pred] at hbR ⊢; omega⟩,
      fun ⟨b, hbB⟩ ↦ ⟨⟨b, Or.inr hbB⟩,
        sub_ne_of_fst (by dsimp [Rb1Pred] at hbB; simp [b13_1]; omega)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ Iff.rfl)).trans
      hRb1_cnt)
  let a11' : {x // L4Pred (m + 2) x ∧ x ≠ vPt02 (m + 1)} :=
    ⟨vPt11 (m + 2), ⟨by simp [L4Pred], vVertex_ne _ _⟩⟩
  let b22_1 : {x // Rt1Pred (m + 2) x} := ⟨vPt22 (m + 1), Or.inr (by simp)⟩
  have hGb0 := succ_succ_odd_term m (vPt02 (m + 1)) (Rt1Pred (m + 2)) a11' b22_1
    (fun x ↦ by have hle : x.1.1.1 ≤ x.1.2.1 := x.2.1; have := x.2.2; simp only [ne_eq,
      vVertex_eq_iff, L4Pred, Rt1Pred, mkVVertex_fst, mkVVertex_snd]; omega)
    (fun x ⟨⟨h1, _⟩, h2⟩ ↦ by dsimp [L4Pred, Rt1Pred] at h1 h2; omega)
    (topThreeRowsGraph_adj_of_coords (vPt11 (m + 2)) (vPt22 (m + 1))) (fun a b hab hadj ↦ by
      rcases l4_rt1_adj_only a.2.1 b.2 hadj with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact a.2.2 h1
      · rcases hab with hab | hab <;> [exact hab (Subtype.ext h1); exact hab (Subtype.ext h2)])
    (succ_succ_L4_rem_card m _ (by simp [L4Pred]))
    (succ_succ_L4_rem_matching m _ (Or.inr rfl) a11' (Or.inr rfl))
    ((induce_perfectMatchingCount_eq G_Rt1 (fun b ↦ b ≠ b22_1) G_Rt2 ⟨fun ⟨⟨b, hbR⟩, hne⟩ ↦ ⟨b, by
        have hle : b.1.1.1 ≤ b.1.2.1 := b.2.1
        have := (vVertex_eq_iff _ _).not.mp (hne ∘ Subtype.ext)
        simp only [b22_1, mkVVertex_fst, mkVVertex_snd] at this
        dsimp [Rt1Pred, Rt2Pred] at hbR ⊢; omega⟩,
      fun ⟨b, hb2⟩ ↦ ⟨⟨b, by have hle : b.1.1.1 ≤ b.1.2.1 := b.2.1; have := b.2.2
                             dsimp [Rt1Pred, Rt2Pred] at *; omega⟩,
        sub_ne_of_snd (by dsimp [Rt2Pred] at hb2; simp [b22_1]; omega)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ Iff.rfl)).trans
      hRt2_cnt)
  rw [hp_expand, hGt2, hGb1, hGt1, hGb0]; ring
private lemma topThreeRowsGraph_empty_perfectMatchingCount (n : ℕ) (hodd : Odd n) :
    (topThreeRowsGraph n).perfectMatchingCount = 3 * 6 ^ ((n - 1) / 2) := by
  refine Nat.strong_induction_on n (fun n ih hodd ↦ ?_) hodd; obtain ⟨k, rfl⟩ := hodd
  rcases k with _ | k
  · simpa using topThreeRowsGraph_one_perfectMatchingCount
  · rw [(by omega : 2 * (k + 1) + 1 = (2 * k + 1) + 2), topThreeRowsGraph_succ_succ (2 * k + 1),
      ih (2 * k + 1) (by omega) ⟨k, rfl⟩, (by omega : ((2 * k + 1) - 1) / 2 = k),
      (by omega : (((2 * k + 1) + 2) - 1) / 2 = k + 1), pow_succ]; ring
private lemma subtype_val_ne {α : Type*} {P : α → Prop} {x : {a // P a}} {y : α}
    {hy : P y} (h : x ≠ ⟨y, hy⟩) : x.1 ≠ y := fun heq ↦ h (Subtype.ext heq)
private lemma perfectMatchingCount_eq_zero_of_isolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hv : ∀ u, ¬ G.Adj v u) : G.perfectMatchingCount = 0 := by
  classical
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G]
  exact WeightedGraph.EdgeWeight.matchingGenFun_eq_zero_of_isolated (G.toEdgeWeight ℕ) v
    (fun u ↦ by simp [hv u])
private lemma topThreeRowsGraph_mid_adj {n : ℕ} {u v : TopThreeRowsVertex n}
    (hmid : u.1.2.1 = u.1.1.1 + 1) (hadj : (topThreeRowsGraph n).Adj u v) :
    (v.1.1.1 = u.1.1.1 ∧ v.1.2.1 = u.1.1.1) ∨ (v.1.1.1 = u.1.1.1 + 1 ∧ v.1.2.1 = u.1.1.1 + 1) ∨
    (v.1.1.1 + 1 = u.1.1.1 ∧ v.1.2.1 = u.1.1.1 + 1) ∨
    (v.1.1.1 = u.1.1.1 ∧ v.1.2.1 = u.1.1.1 + 2) := by
  have hv1 : v.1.1.1 ≤ v.1.2.1 := v.2.1; have := v.2.2
  rw [topThreeRowsGraph_adj_iff, Nat.even_iff] at hadj; omega
private lemma topThreeRowsGraph_no_cross {n : ℕ} (t : ℕ) {a b : TopThreeRowsVertex n}
    (ha1 : a.1.1.1 ≤ t) (ha2 : ¬(a.1.1.1 = t ∧ a.1.2.1 = t + 2))
    (hb1 : t + 1 ≤ b.1.1.1) (hb2 : ¬(b.1.1.1 = t + 1 ∧ b.1.2.1 = t + 1)) :
    ¬ (topThreeRowsGraph n).Adj a b := by
  have h1 : a.1.1.1 ≤ a.1.2.1 := a.2.1; have := a.2.2
  have h2 : b.1.1.1 ≤ b.1.2.1 := b.2.1; have := b.2.2
  intro hadj; rw [topThreeRowsGraph_adj_iff, Nat.even_iff] at hadj; omega
private lemma card_filter_of_inj {α β : Type*} [Fintype α] [DecidableEq β]
    (S : Finset β) (f : α → β) (hf : Function.Injective f) (hsurj : ∀ b ∈ S, ∃ a, f a = b) :
    #(Finset.univ.filter fun a ↦ f a ∈ S) = #S := by
  rw [← Finset.card_image_of_injective _ hf]; refine congrArg Finset.card (Finset.ext fun b ↦ ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ ha, fun hb ↦ let ⟨a, ha⟩ := hsurj b hb; ⟨a, ha ▸ hb, ha⟩⟩
private lemma card_topThreeRowsDeleteVertex (n : ℕ) (S : Finset (Fin n)) :
    Fintype.card (TopThreeRowsDeleteVertex n S) = 3 * n + 3 - #S := by
  rw [Fintype.card_congr (⟨fun ⟨v, hv⟩ ↦ ⟨v, by simpa [eq_comm] using hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, by simpa [eq_comm] using hv⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ :
      TopThreeRowsDeleteVertex n S ≃ {v : TopThreeRowsVertex n // v ∉ S.image (topThreeBottom n)}),
    Fintype.card_subtype_compl, card_topThreeRowsVertex, Fintype.card_coe,
    Finset.card_image_of_injective S (topThreeBottom_injective n)]
private lemma vVertex_ne_bottom_coords {n : ℕ} {v : TopThreeRowsVertex n} {j : Fin n}
    (h : v ≠ topThreeBottom n j) : ¬(v.1.1.1 = j.1 ∧ v.1.2.1 = j.1 + 2) := by
  rwa [ne_eq, vVertex_eq_iff, topThreeBottom_apply_fst, topThreeBottom_apply_snd] at h
private lemma sg_wt_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (c d : W) (h : G.Adj a b ↔ H.Adj c d) :
    (G.toEdgeWeight ℕ).weight a b = (H.toEdgeWeight ℕ).weight c d := by
  classical simp only [SimpleGraph.toEdgeWeight_weight, h]
private lemma sg_wt_zero {V : Type*} (G : SimpleGraph V) {a b : V} (h : ¬ G.Adj a b) :
    (G.toEdgeWeight ℕ).weight a b = 0 := by classical simp [SimpleGraph.toEdgeWeight_weight, h]
private lemma sg_wt_one {V : Type*} (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    (G.toEdgeWeight ℕ).weight a b = 1 := by classical simp [SimpleGraph.toEdgeWeight_weight, h]
private lemma topThreeRowsGraph_delete_zero_succ (s : ℕ) :
    ((topThreeRowsGraph (s + 1)).induce
      {w : TopThreeRowsVertex (s + 1) | w ≠ vPt00 (s + 1)}).perfectMatchingCount =
      2 * (topThreeRowsGraph s).perfectMatchingCount := by
  let G := (topThreeRowsGraph (s + 1)).induce {w : TopThreeRowsVertex (s + 1) | w ≠ vPt00 (s + 1)}
  let v01 : {w : TopThreeRowsVertex (s + 1) // w ≠ vPt00 (s + 1)} := ⟨vPt01 (s + 1), vVertex_ne _ _⟩
  let v11 : {w : TopThreeRowsVertex (s + 1) // w ≠ vPt00 (s + 1)} := ⟨vPt11 (s + 1), vVertex_ne _ _⟩
  let v02 : {w : TopThreeRowsVertex (s + 1) // w ≠ vPt00 (s + 1)} := ⟨vPt02 s, vVertex_ne _ _⟩
  have hpeel := two_neighbor_peel_perfectMatchingCount G v01 v11 v02
    (subtype_vVertex_ne _ _ (by simp [v01, v11])) (subtype_vVertex_ne _ _ (by simp [v01, v02]))
    (subtype_vVertex_ne _ _ (by simp [v11, v02]))
    (topThreeRowsGraph_adj_of_coords (vPt01 (s + 1)) (vPt11 (s + 1)))
    (topThreeRowsGraph_adj_of_coords (vPt01 (s + 1)) (vPt02 s)) (fun z hz1 hz2 hadj ↦ by
      rw [SimpleGraph.induce_adj] at hadj
      rcases topThreeRowsGraph_mid_adj (by simp only [v01, mkVVertex_fst, mkVVertex_snd]) hadj with
        h | h | h | h
      · exact z.2 ((vVertex_eq_iff _ _).mpr (by simpa [v01] using h))
      · exact hz1 (Subtype.ext ((vVertex_eq_iff _ _).mpr (by simpa [v01, v11] using h)))
      · simp only [v01, mkVVertex_fst] at h; omega
      · exact hz2 (Subtype.ext ((vVertex_eq_iff _ _).mpr (by simpa [v01, v02] using h))))
  have h1 := (induce_perfectMatchingCount_eq G (fun x ↦ x ≠ v01 ∧ x ≠ v11) (hGraph s)
    ⟨fun ⟨⟨w, hw0⟩, hw1, hw2⟩ ↦ ⟨w, by
        have hle : w.1.1.1 ≤ w.1.2.1 := w.2.1; have := (vVertex_eq_iff _ _).not.mp hw0
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw1)
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw2)
        simp only [v01, v11, mkVVertex_fst, mkVVertex_snd] at *; omega⟩,
      fun w ↦ ⟨⟨w.1, vVertex_ne _ _ (Or.inr (by have := w.2; simp only [mkVVertex_snd]; omega))⟩,
        sub_ne_of_snd (by have := w.2; simp only [v01, mkVVertex_snd]; omega),
        sub_ne_of_snd (by have := w.2; simp only [v11, mkVVertex_snd]; omega)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ Iff.rfl)).trans (hGraph_empty_perfectMatchingCount s)
  have h2 := (induce_perfectMatchingCount_eq G (fun x ↦ x ≠ v01 ∧ x ≠ v02)
    ((topThreeRowsGraph (s + 1)).induce {w | 1 ≤ w.1.1.1}) ⟨fun ⟨⟨w, hw0⟩, hw1, hw2⟩ ↦ ⟨w, by
        change 1 ≤ w.1.1.1; have hle : w.1.1.1 ≤ w.1.2.1 := w.2.1; have := w.2.2
        have := (vVertex_eq_iff _ _).not.mp hw0
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw1)
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw2)
        simp only [v01, v02, mkVVertex_fst, mkVVertex_snd] at *; omega⟩,
      fun w ↦ have hw : 1 ≤ w.1.1.1.1 := w.2
        ⟨⟨w.1, vVertex_ne _ _ (Or.inl (by simp only [mkVVertex_fst]; omega))⟩,
          sub_ne_of_fst (by simp only [v01, mkVVertex_fst]; omega),
          sub_ne_of_fst (by simp only [v02, mkVVertex_fst]; omega)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ Iff.rfl)).trans
    (topThreeRows_shift_perfectMatchingCount s 1)
  rw [hpeel]; exact (congrArg₂ (· + ·) ((iso_perfectMatchingCount_eq ⟨Equiv.refl _,
    fun {_ _} ↦ Iff.rfl⟩).trans h1) ((iso_perfectMatchingCount_eq ⟨Equiv.refl _,
      fun {_ _} ↦ Iff.rfl⟩).trans h2)).trans (two_mul _).symm
private lemma topThreeRowsGraph_delete_zero_perfectMatchingCount (r : ℕ) (heven : Even r) :
    ((topThreeRowsGraph r).induce {w : TopThreeRowsVertex r | w ≠ vPt00 r}).perfectMatchingCount =
      6 ^ (r / 2) := by
  obtain ⟨k, rfl⟩ := heven; rcases k with _ | k
  · refine single_edge_perfectMatchingCount (topThreeRowsGraph 0) (fun w ↦ w ≠ vPt00 0)
      (vPt01 0) (vPt11 0) (vVertex_ne _ _) (topThreeRowsGraph_adj_of_coords _ _) (fun w ↦ by
        have := w.1.2.isLt; have hle : w.1.1.1 ≤ w.1.2.1 := w.2.1
        rw [ne_eq, vVertex_eq_iff, vVertex_eq_iff, vVertex_eq_iff]
        simp only [mkVVertex_fst, mkVVertex_snd]; omega)
  · rw [(by omega : (k + 1) + (k + 1) = (2 * k + 1) + 1), topThreeRowsGraph_delete_zero_succ _,
      topThreeRowsGraph_empty_perfectMatchingCount (2 * k + 1) ⟨k, rfl⟩,
      (by omega : ((2 * k + 1) - 1) / 2 = k), (by omega : ((2 * k + 1) + 1) / 2 = k + 1),
      pow_succ]; ring
private lemma topThreeRowsGraphDelete_singleton_zero (m : ℕ) (S : Finset (Fin (m + 1)))
    (hS : ∀ j : Fin (m + 1), j ∈ S ↔ j = 0) :
    (topThreeRowsGraphDelete (m + 1) S).perfectMatchingCount =
      (topThreeRowsGraph m).perfectMatchingCount := by
  let G := topThreeRowsGraphDelete (m + 1) S; let p00 := mkDelVPt (vPt00 (m + 1)) (S := S)
  let p01 := mkDelVPt (vPt01 (m + 1)) (S := S); let p11 := mkDelVPt (vPt11 (m + 1)) (S := S)
  have hpeel := two_neighbor_peel_perfectMatchingCount G p00 p01 p11
    (sub_ne_of_snd (by simp only [p00, p01, mkDelVPt, mkVVertex_snd]; omega))
    (sub_ne_of_snd (by simp only [p00, p11, mkDelVPt, mkVVertex_snd]; omega))
    (sub_ne_of_fst (by simp only [p01, p11, mkDelVPt, mkVVertex_fst]; omega))
    (topThreeRowsGraph_adj_of_coords (vPt00 (m + 1)) (vPt01 (m + 1)))
    (topThreeRowsGraph_adj_of_coords (vPt00 (m + 1)) (vPt11 (m + 1)))
    (fun z hz1 hz2 ↦ vPt00_adj_only (m + 1) z.1 (fun h ↦ hz1 (Subtype.ext h))
      (fun h ↦ hz2 (Subtype.ext h)))
  have h1 := (induce_perfectMatchingCount_eq G (fun x ↦ x ≠ p00 ∧ x ≠ p01)
    ((topThreeRowsGraph (m + 1)).induce {w | 1 ≤ w.1.1.1}) ⟨fun ⟨⟨w, hwS⟩, hw0, hw1⟩ ↦ ⟨w, by
        change 1 ≤ w.1.1.1; have hle : w.1.1.1 ≤ w.1.2.1 := w.2.1; have := w.2.2
        have := vVertex_ne_bottom_coords (hwS 0 ((hS 0).mpr rfl))
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw0)
        have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hw1)
        simp only [Fin.val_zero, p00, p01, mkDelVPt, mkVVertex_fst, mkVVertex_snd] at *; omega⟩,
      fun w ↦ have hw : 1 ≤ w.1.1.1.1 := w.2
        ⟨⟨w.1, fun j hj ↦ by obtain rfl := (hS j).mp hj; exact vVertex_ne _ _ (Or.inl (by
          simp only [topThreeBottom_apply_fst, Fin.val_zero]; omega))⟩,
        sub_ne_of_fst (by simp only [p00, mkDelVPt, mkVVertex_fst]; omega),
        sub_ne_of_fst (by simp only [p01, mkDelVPt, mkVVertex_fst]; omega)⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun _ ↦ rfl⟩ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ Iff.rfl)).trans
    (topThreeRows_shift_perfectMatchingCount m 1)
  have h2 : (G.induce {x | x ≠ p00 ∧ x ≠ p11}).perfectMatchingCount = 0 := by
    refine perfectMatchingCount_eq_zero_of_isolated _ ⟨p01,
      sub_ne_of_snd (by simp only [p01, p00, mkDelVPt, mkVVertex_snd]; omega),
      sub_ne_of_fst (by simp only [p01, p11, mkDelVPt, mkVVertex_fst]; omega)⟩
      (fun ⟨⟨z, hzS⟩, hz0, hz1⟩ hadj ↦ ?_)
    rw [SimpleGraph.induce_adj, topThreeRowsGraphDelete_adj] at hadj
    have := vVertex_ne_bottom_coords (hzS 0 ((hS 0).mpr rfl))
    have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hz0)
    have := (vVertex_eq_iff _ _).not.mp (subtype_val_ne hz1)
    rcases topThreeRowsGraph_mid_adj (by simp only [p01, mkDelVPt, mkVVertex_fst, mkVVertex_snd])
      hadj with h | h | h | h <;>
      simp only [Fin.val_zero, p00, p01, p11, mkDelVPt, mkVVertex_fst, mkVVertex_snd] at * <;> omega
  rw [hpeel]; exact (congrArg₂ (· + ·) ((iso_perfectMatchingCount_eq ⟨Equiv.refl _,
    fun {_ _} ↦ Iff.rfl⟩).trans h1) ((iso_perfectMatchingCount_eq ⟨Equiv.refl _,
      fun {_ _} ↦ Iff.rfl⟩).trans h2)).trans (add_zero _)
private def splitVtx (m x y : ℕ) (hx : x < m + 2 := by omega) (hy : y < m + 2 := by omega)
    (hxy : x ≤ y := by omega) (hdiff : y - x < 2 := by omega) (S : Finset (Fin m)) :
    TopThreeRowsDeleteVertex m S :=
  ⟨mkVVertex x y hx hy hxy (by omega), fun j _ ↦ ne_topThreeBottom_of_diff (by simp; omega) j⟩
@[simp] private lemma splitVtx_fst {m x y : ℕ} (hx : x < m + 2) (hy : y < m + 2) (hxy : x ≤ y)
    (hdiff : y - x < 2) (S : Finset (Fin m)) : (splitVtx m x y hx hy hxy hdiff S).1.1.1.1 = x := rfl
@[simp] private lemma splitVtx_snd {m x y : ℕ} (hx : x < m + 2) (hy : y < m + 2) (hxy : x ≤ y)
    (hdiff : y - x < 2) (S : Finset (Fin m)) : (splitVtx m x y hx hy hxy hdiff S).1.1.2.1 = y := rfl
private def splitRawFwd (m k : ℕ) (u : TopThreeRowsVertex (m + 1)) : TopThreeRowsVertex (m + 2) :=
  if _ : u.1.2.1 ≤ k + 1 then
    mkVVertex u.1.1.1 u.1.2.1 (by have h : u.1.1.1 ≤ u.1.2.1 := u.2.1; omega) (by omega) u.2.1 u.2.2
  else mkVVertex (u.1.1.1 + 1) (u.1.2.1 + 1) (by have := u.1.2.isLt; omega)
    (by have := u.1.2.isLt; omega) (by have h : u.1.1.1 ≤ u.1.2.1 := u.2.1; omega)
    (by have := u.2.2; omega)
@[simp] private lemma splitRawFwd_fst {m k : ℕ} (u : TopThreeRowsVertex (m + 1)) :
    (splitRawFwd m k u).1.1.1 = if u.1.2.1 ≤ k + 1 then u.1.1.1 else u.1.1.1 + 1 := by
  dsimp only [splitRawFwd]; split_ifs <;> rfl
@[simp] private lemma splitRawFwd_snd {m k : ℕ} (u : TopThreeRowsVertex (m + 1)) :
    (splitRawFwd m k u).1.2.1 = if u.1.2.1 ≤ k + 1 then u.1.2.1 else u.1.2.1 + 1 := by
  dsimp only [splitRawFwd]; split_ifs <;> rfl
private lemma split_tail_ge {m k : ℕ} {S' : Finset (Fin (m + 1))} (hk_lt : k < m + 1)
    (hk0' : (⟨k, hk_lt⟩ : Fin (m + 1)) ∈ S') (u : TopThreeRowsDeleteVertex (m + 1) S')
    (hu : ¬ u.1.1.2.1 ≤ k + 1) : k + 1 ≤ u.1.1.1.1 := by
  have hle : u.1.1.1.1 ≤ u.1.1.2.1 := u.1.2.1; have := u.1.2.2
  have hbot := vVertex_ne_bottom_coords (u.2 ⟨k, hk_lt⟩ hk0'); dsimp only at hbot; omega
private lemma vBottom_eq_of_coords {n : ℕ} {v : TopThreeRowsVertex n} {j : Fin n}
    (h1 : v.1.1.1 = j.1) (h2 : v.1.2.1 = j.1 + 2) : v = topThreeBottom n j :=
  (vVertex_eq_iff _ _).mpr ⟨by rwa [topThreeBottom_apply_fst], by rwa [topThreeBottom_apply_snd]⟩
private def splitFwd (m k : ℕ) (S : Finset (Fin (m + 2))) (S' : Finset (Fin (m + 1)))
    (hk_lt : k < m + 1) (hk0' : (⟨k, hk_lt⟩ : Fin (m + 1)) ∈ S') (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSb : ∀ j : Fin (m + 1), (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S → j.1 ≠ k + 1 → j ∈ S') :
    ({u : TopThreeRowsDeleteVertex (m + 1) S' //
        u ≠ splitVtx (m + 1) (k + 1) (k + 1) (S := S')} ⊕ Bool ⊕ Unit) →
      TopThreeRowsDeleteVertex (m + 2) S
  | .inl u => ⟨splitRawFwd m k u.1.1, fun j hj h ↦ by
      rw [vVertex_eq_iff, splitRawFwd_fst, splitRawFwd_snd, topThreeBottom_apply_fst,
        topThreeBottom_apply_snd] at h; by_cases hu : u.1.1.1.2.1 ≤ k + 1
      · simp only [hu, ↓reduceIte] at h; have hle : u.1.1.1.1.1 ≤ u.1.1.1.2.1 := u.1.1.2.1
        exact u.1.2 ⟨j.1, by omega⟩ (hSb ⟨j.1, by omega⟩ (by convert hj) (by dsimp; omega))
          (vBottom_eq_of_coords h.1 h.2)
      · have := split_tail_ge hk_lt hk0' u.1 hu; have := hmax j hj
        simp only [hu, ↓reduceIte] at h; omega⟩
  | .inr (.inl b) => if b then splitVtx (m + 2) (k + 1) (k + 1) (S := S)
      else splitVtx (m + 2) (k + 2) (k + 2) (S := S)
  | .inr (.inr _) => splitVtx (m + 2) (k + 1) (k + 2) (S := S)
private def splitBwd (m k : ℕ) (S : Finset (Fin (m + 2))) (S' : Finset (Fin (m + 1)))
    (hk : k + 1 < m + 2) (hk1 : ⟨k + 1, hk⟩ ∈ S) (hk0 : (⟨k, by omega⟩ : Fin (m + 2)) ∈ S)
    (hS' : ∀ j ∈ S', j.1 ≤ k ∧ (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S)
    (z : TopThreeRowsDeleteVertex (m + 2) S) : {u : TopThreeRowsDeleteVertex (m + 1) S' //
        u ≠ splitVtx (m + 1) (k + 1) (k + 1) (S := S')} ⊕ Bool ⊕ Unit :=
  have hzle : z.1.1.1.1 ≤ z.1.1.2.1 := z.1.2.1; have hzlt : z.1.1.2.1 < m + 4 := z.1.1.2.isLt
  if hz1 : z.1.1.2.1 ≤ k + 1 then
    if hz2 : z.1.1.1.1 = k + 1 ∧ z.1.1.2.1 = k + 1 then .inr (.inl true)
    else .inl ⟨⟨mkVVertex z.1.1.1.1 z.1.1.2.1 (by omega) (by omega) z.1.2.1 z.1.2.2, fun j hj h ↦ by
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h
        exact z.2 ⟨j.1, by omega⟩ (hS' j hj).2 (vBottom_eq_of_coords h.1 h.2)⟩,
      fun heq ↦ hz2 ((vVertex_eq_iff _ _).mp (congrArg Subtype.val heq))⟩
  else if _ : z.1.1.1.1 = k + 1 ∧ z.1.1.2.1 = k + 2 then .inr (.inr ())
  else if _ : z.1.1.1.1 = k + 2 ∧ z.1.1.2.1 = k + 2 then .inr (.inl false)
  else .inl ⟨⟨mkVVertex (z.1.1.1.1 - 1) (z.1.1.2.1 - 1) (by omega) (by omega) (by omega)
        (by have := z.1.2.2; omega), fun j hj h ↦ by
        have := (hS' j hj).1; have := z.1.2.2
        have hzk1 := vVertex_ne_bottom_coords (z.2 ⟨k + 1, hk⟩ hk1); dsimp only at hzk1
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h
        exact z.2 ⟨k, by omega⟩ hk0 (vBottom_eq_of_coords (by dsimp; omega) (by dsimp; omega))⟩,
      sub_ne_of_snd (by
        have hzk := vVertex_ne_bottom_coords (z.2 ⟨k, by omega⟩ hk0); dsimp only at hzk
        have hzk1 := vVertex_ne_bottom_coords (z.2 ⟨k + 1, hk⟩ hk1); dsimp only at hzk1
        have := z.1.2.2; simp only [mkVVertex_snd, splitVtx_snd]; omega)⟩
private def splitEquiv (m k : ℕ) (S : Finset (Fin (m + 2))) (S' : Finset (Fin (m + 1)))
    (hk : k + 1 < m + 2) (hk_lt : k < m + 1) (hk1 : ⟨k + 1, hk⟩ ∈ S)
    (hk0 : (⟨k, by omega⟩ : Fin (m + 2)) ∈ S) (hk0' : (⟨k, hk_lt⟩ : Fin (m + 1)) ∈ S')
    (hmax : ∀ j ∈ S, j.1 ≤ k + 1) (hS' : ∀ j ∈ S', j.1 ≤ k ∧ (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S)
    (hSb : ∀ j : Fin (m + 1), (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S → j.1 ≠ k + 1 → j ∈ S') :
    ({u : TopThreeRowsDeleteVertex (m + 1) S' //
        u ≠ splitVtx (m + 1) (k + 1) (k + 1) (S := S')} ⊕ Bool ⊕ Unit) ≃
      TopThreeRowsDeleteVertex (m + 2) S where
  toFun := splitFwd m k S S' hk_lt hk0' hmax hSb
  invFun := splitBwd m k S S' hk hk1 hk0 hS'
  left_inv x := by
    rcases x with u | (b | ⟨⟨⟩⟩)
    · have hu_ne := (vVertex_eq_iff _ _).not.mp (Subtype.coe_ne_coe.mpr u.2)
      simp only [splitVtx_fst, splitVtx_snd] at hu_ne
      set z := splitFwd m k S S' hk_lt hk0' hmax hSb (.inl u)
      have zf : z.1.1.1.1 = _ := splitRawFwd_fst u.1.1
      have zs : z.1.1.2.1 = _ := splitRawFwd_snd u.1.1
      dsimp only [splitBwd]; by_cases hu : u.1.1.1.2.1 ≤ k + 1
      · simp only [hu, ↓reduceIte] at zf zs
        rw [dite_eq_left (by omega : z.1.1.2.1 ≤ k + 1),
          dite_eq_right (by omega : ¬(z.1.1.1.1 = k + 1 ∧ z.1.1.2.1 = k + 1))]
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext ((vVertex_eq_iff _ _).mpr ⟨zf, zs⟩)))
      · have := split_tail_ge hk_lt hk0' u.1 hu; simp only [hu, ↓reduceIte] at zf zs
        rw [dite_eq_right (by omega : ¬(z.1.1.2.1 ≤ k + 1)),
          dite_eq_right (by omega : ¬(z.1.1.1.1 = k + 1 ∧ z.1.1.2.1 = k + 2)),
          dite_eq_right (by omega : ¬(z.1.1.1.1 = k + 2 ∧ z.1.1.2.1 = k + 2))]
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext ((vVertex_eq_iff _ _).mpr
          ⟨by simp only [mkVVertex_fst]; omega, by simp only [mkVVertex_snd]; omega⟩)))
    · cases b <;> dsimp only [splitFwd, splitBwd] <;>
        simp only [↓reduceIte, Bool.false_eq_true, splitVtx_fst, splitVtx_snd] <;> split_ifs <;>
        simp_all
    · dsimp only [splitFwd, splitBwd]; simp only [splitVtx_fst, splitVtx_snd]
      split_ifs <;> simp_all
  right_inv z := Subtype.ext ((vVertex_eq_iff _ _).mpr (by
    have hzle : z.1.1.1.1 ≤ z.1.1.2.1 := z.1.2.1; have := z.1.2.2
    have hzk := vVertex_ne_bottom_coords (z.2 ⟨k, by omega⟩ hk0); dsimp only at hzk
    dsimp only [splitBwd]; split_ifs with h1
    · dsimp only [splitFwd]; simp only [↓reduceIte, splitVtx_fst, splitVtx_snd]; omega
    · dsimp only [splitFwd]; simp [splitRawFwd_fst, splitRawFwd_snd, h1]
    · dsimp only [splitFwd]; simp only [splitVtx_fst, splitVtx_snd]; omega
    · dsimp only [splitFwd]; simp only [Bool.false_eq_true, ↓reduceIte, splitVtx_fst, splitVtx_snd]
      omega
    · have hnot : ¬(z.1.1.2.1 - 1 ≤ k + 1) := by omega
      dsimp only [splitFwd]
      simp only [splitRawFwd_fst, splitRawFwd_snd, mkVVertex_fst, mkVVertex_snd, hnot, ↓reduceIte]
      omega))
private lemma fin_filter_erase_card {N M : ℕ} (S : Finset (Fin N)) (k : ℕ) (hk : k + 1 < N)
    (hkM : k < M) (hMN : M ≤ N) (hk1 : ⟨k + 1, hk⟩ ∈ S) (hmax : ∀ j ∈ S, j.1 ≤ k + 1) :
    #(Finset.univ.filter fun j : Fin M ↦ (⟨j.1, by omega⟩ : Fin N) ∈ S.erase ⟨k + 1, hk⟩) =
      #S - 1 := by
  rw [← Finset.card_erase_of_mem hk1]
  exact card_filter_of_inj (S.erase ⟨k + 1, hk⟩) (fun j : Fin M ↦ (⟨j.1, by omega⟩ : Fin N))
    (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := N)) h))
    (fun b hb ↦ ⟨⟨b.1, by have : b.1 ≠ k + 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
                          have := hmax b (Finset.mem_erase.mp hb).2; omega⟩, Fin.ext rfl⟩)
private lemma topThreeRowsGraphDelete_split_case (m k : ℕ) (S : Finset (Fin (m + 2)))
    (hk : k + 1 < m + 2) (hk1 : ⟨k + 1, hk⟩ ∈ S) (hk0 : ⟨k, by omega⟩ ∈ S)
    (hmax : ∀ j ∈ S, j.1 ≤ k + 1) : ∃ S' : Finset (Fin (m + 1)), #S' = #S - 1 ∧
      (topThreeRowsGraphDelete (m + 2) S).perfectMatchingCount =
        (topThreeRowsGraphDelete (m + 1) S').perfectMatchingCount := by
  have hk_lt : k < m + 1 := by omega
  let S' : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦ (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S.erase ⟨k + 1, hk⟩
  have hcard : #S' = #S - 1 := fin_filter_erase_card S k hk hk_lt (by omega) hk1 hmax
  have hk0' : (⟨k, hk_lt⟩ : Fin (m + 1)) ∈ S' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], hk0⟩⟩
  have hS' : ∀ j ∈ S', j.1 ≤ k ∧ (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S := fun j hj ↦ by
    have hm := Finset.mem_erase.mp (Finset.mem_filter.mp hj).2
    have hle : (⟨j.1, by omega⟩ : Fin (m + 2)).1 ≤ k + 1 := hmax ⟨j.1, by omega⟩ hm.2
    exact ⟨by have : j.1 ≠ k + 1 := fun h ↦ hm.1 (Fin.ext h); dsimp at hle; omega, hm.2⟩
  have hSb : ∀ j : Fin (m + 1), (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S → j.1 ≠ k + 1 → j ∈ S' :=
    fun j hj hne ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Fin.val h), hj⟩⟩
  let H := topThreeRowsGraphDelete (m + 2) S; let wL := splitVtx (m + 2) (k + 1) (k + 1) (S := S)
  let wR := splitVtx (m + 2) (k + 2) (k + 2) (S := S)
  let wM := splitVtx (m + 2) (k + 1) (k + 2) (S := S)
  have hwM : ∀ z, z ≠ wL → z ≠ wR → ¬ H.Adj wM z := fun z hzL hzR hadj ↦ by
    rcases topThreeRowsGraph_mid_adj (by simp [wM]) hadj with h | h | h | h
    · exact hzL (Subtype.ext ((vVertex_eq_iff _ _).mpr (by simpa [wM, wL] using h)))
    · exact hzR (Subtype.ext ((vVertex_eq_iff _ _).mpr (by simpa [wM, wR] using h)))
    · exact z.2 ⟨k, by omega⟩ hk0 (vBottom_eq_of_coords (by simpa [wM] using h.1)
        (by simp [wM] at h; dsimp; omega))
    · exact z.2 ⟨k + 1, hk⟩ hk1 (vBottom_eq_of_coords (by simpa [wM] using h.1)
        (by simp [wM] at h; dsimp; omega))
  let H' := deleteEdgeGraph H wL wR; let G := topThreeRowsGraphDelete (m + 1) S'
  have hdel := deleteEdgeGraph_perfectMatchingCount H wM wL wR
    (sub_ne_of_snd (by simp [wM, wL])) (sub_ne_of_fst (by simp [wM, wR])) hwM
  let v₀ := splitVtx (m + 1) (k + 1) (k + 1) (S := S')
  let part : TopThreeRowsDeleteVertex (m + 1) S' → Bool := fun u ↦ decide (u.1.1.2.1 ≤ k + 1)
  let e := splitEquiv m k S S' hk hk_lt hk1 hk0 hk0' hmax hS' hSb
  have he_inl (u : {u : TopThreeRowsDeleteVertex (m + 1) S' // u ≠ v₀}) :
      (e (.inl u)).1 = splitRawFwd m k u.1.1 := rfl
  have ewT : (e (.inr (.inl true))).1 = wL.1 := rfl
  have ewF : (e (.inr (.inl false))).1 = wR.1 := rfl
  have he_ne (u : {u : TopThreeRowsDeleteVertex (m + 1) S' // u ≠ v₀}) :
      e (.inl u) ≠ wL ∧ e (.inl u) ≠ wR ∧ e (.inl u) ≠ wM := by
    have := (vVertex_eq_iff _ _).not.mp (Subtype.coe_ne_coe.mpr u.2)
    have := fun h ↦ split_tail_ge hk_lt hk0' u.1 h; simp only [v₀, splitVtx_fst, splitVtx_snd] at *
    have hne (w : TopThreeRowsDeleteVertex (m + 2) S)
        (hw : ¬(splitRawFwd m k u.1.1).1.1.1 = w.1.1.1.1 ∨
          ¬(splitRawFwd m k u.1.1).1.2.1 = w.1.1.2.1) : e (.inl u) ≠ w := fun heq ↦ by
      have h' := (vVertex_eq_iff _ _).mp (congrArg Subtype.val heq); rw [he_inl] at h'; tauto
    refine ⟨hne wL ?_, hne wR ?_, hne wM ?_⟩ <;>
      simp only [splitRawFwd_fst, splitRawFwd_snd, wL, wR, wM, splitVtx_fst, splitVtx_snd] <;>
      split_ifs <;> omega
  have hs_ne (z t) (hzL : z ≠ wL) (hzR : z ≠ wR) : s(z, t) ≠ s(wL, wR) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hzL h1; exact hzR h1]
  have hub (u : {u : TopThreeRowsDeleteVertex (m + 1) S' // u ≠ v₀}) (b : Bool) :
      ((G.toEdgeWeight ℕ).splitVertex v₀ part).weight (.inl u) (.inr (.inl b)) =
        ((H'.toEdgeWeight ℕ).comap e).weight (.inl u) (.inr (.inl b)) := by
    have hune := (vVertex_eq_iff _ _).not.mp (Subtype.coe_ne_coe.mpr u.2)
    simp only [v₀, splitVtx_fst, splitVtx_snd] at hune
    have hu1 : u.1.1.1.1.1 ≤ u.1.1.1.2.1 := u.1.1.2.1; have hu2 := u.1.1.2.2
    simp only [WeightedGraph.EdgeWeight.splitVertex_weight_inl_bool,
      WeightedGraph.EdgeWeight.comap_weight]; cases b <;> by_cases hu : u.1.1.1.2.1 ≤ k + 1
    · simp only [part, hu, decide_true, Bool.true_eq_false, ↓reduceIte]
      refine (sg_wt_zero H' ?_).symm; rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj,
        he_inl, ewF, topThreeRowsGraph_adj_iff]
      simp only [splitRawFwd_fst, splitRawFwd_snd, hu, ↓reduceIte, wR, splitVtx_fst, splitVtx_snd]
      omega
    · simp only [part, hu, decide_false, ↓reduceIte]; have := split_tail_ge hk_lt hk0' u.1 hu
      refine sg_wt_iff G H' _ _ _ _ ?_; rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj,
        topThreeRowsGraphDelete_adj, and_iff_left (hs_ne _ _ (he_ne u).1 (he_ne u).2.1), he_inl,
        ewF, topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [splitRawFwd_fst, splitRawFwd_snd, hu, ↓reduceIte, wR, v₀, splitVtx_fst,
        splitVtx_snd, Nat.even_iff]; omega
    · simp only [part, hu, decide_true, ↓reduceIte]; refine sg_wt_iff G H' _ _ _ _ ?_
      rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj, topThreeRowsGraphDelete_adj,
        and_iff_left (hs_ne _ _ (he_ne u).1 (he_ne u).2.1), he_inl, ewT,
        topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [splitRawFwd_fst, splitRawFwd_snd, hu, ↓reduceIte, wL, v₀, splitVtx_fst,
        splitVtx_snd]
    · simp only [part, hu, decide_false, Bool.false_eq_true, ↓reduceIte]
      have := split_tail_ge hk_lt hk0' u.1 hu; refine (sg_wt_zero H' ?_).symm
      rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj, he_inl, ewT,
        topThreeRowsGraph_adj_iff]
      simp only [splitRawFwd_fst, splitRawFwd_snd, hu, ↓reduceIte, wL, splitVtx_fst, splitVtx_snd]
      omega
  have hum (u : {u : TopThreeRowsDeleteVertex (m + 1) S' // u ≠ v₀}) :
      ((G.toEdgeWeight ℕ).splitVertex v₀ part).weight (.inl u) (.inr (.inr ())) =
        ((H'.toEdgeWeight ℕ).comap e).weight (.inl u) (.inr (.inr ())) := by
    simp only [WeightedGraph.EdgeWeight.splitVertex_weight_inl_unit,
      WeightedGraph.EdgeWeight.comap_weight]
    exact (sg_wt_zero H' (fun ⟨hadj, _⟩ ↦ hwM _ (he_ne u).1 (he_ne u).2.1 hadj.symm)).symm
  have hbm (b : Bool) :
      ((G.toEdgeWeight ℕ).splitVertex v₀ part).weight (.inr (.inl b)) (.inr (.inr ())) =
        ((H'.toEdgeWeight ℕ).comap e).weight (.inr (.inl b)) (.inr (.inr ())) := by
    simp only [WeightedGraph.EdgeWeight.splitVertex_weight_bool_unit,
      WeightedGraph.EdgeWeight.comap_weight]
    have hMne (t) := hs_ne wM t (sub_ne_of_snd (by simp [wM, wL]))
      (sub_ne_of_fst (by simp [wM, wR])); cases b
    · exact (sg_wt_one H' ⟨topThreeRowsGraph_adj_of_coords wR.1 wM.1 (hne := by simp [wR, wM])
        (hx := by simp [wR, wM]) (hy := by simp [wR, wM]) (hdiag := Or.inr (Or.inl rfl)),
        hMne _ ∘ Sym2.eq_swap.trans⟩).symm
    · exact (sg_wt_one H' ⟨topThreeRowsGraph_adj_of_coords wL.1 wM.1 (hne := by simp [wL, wM])
        (hx := by simp [wL, wM]) (hy := by simp [wL, wM]) (hdiag := Or.inl rfl),
        hMne _ ∘ Sym2.eq_swap.trans⟩).symm
  have hinl_cross {u₁ u₂ : {u : TopThreeRowsDeleteVertex (m + 1) S' // u ≠ v₀}}
      (h1 : u₁.1.1.1.2.1 ≤ k + 1) (h2 : ¬ u₂.1.1.1.2.1 ≤ k + 1) :
      (G.toEdgeWeight ℕ).weight u₁.1 u₂.1 =
        (H'.toEdgeWeight ℕ).weight (e (.inl u₁)) (e (.inl u₂)) := by
    have h1ne := (vVertex_eq_iff _ _).not.mp (Subtype.coe_ne_coe.mpr u₁.2)
    have hu1le : u₁.1.1.1.1.1 ≤ u₁.1.1.1.2.1 := u₁.1.1.2.1
    have hu2le : u₂.1.1.1.1.1 ≤ u₂.1.1.1.2.1 := u₂.1.1.2.1
    have := split_tail_ge hk_lt hk0' u₂.1 h2; simp only [v₀, splitVtx_fst, splitVtx_snd] at h1ne
    rw [sg_wt_zero G (by rw [topThreeRowsGraphDelete_adj, topThreeRowsGraph_adj_iff, Nat.even_iff]
                         omega), sg_wt_zero H' (fun ⟨h, _⟩ ↦ by
        rw [topThreeRowsGraphDelete_adj, he_inl, he_inl, topThreeRowsGraph_adj_iff] at h
        simp only [splitRawFwd_fst, splitRawFwd_snd, h1, h2, ↓reduceIte, Nat.even_iff] at h; omega)]
  have hadj (x y) : ((G.toEdgeWeight ℕ).splitVertex v₀ part).weight x y =
      ((H'.toEdgeWeight ℕ).comap e).weight x y := by
    rcases x with u₁ | (b₁ | ⟨⟨⟩⟩) <;> rcases y with u₂ | (b₂ | ⟨⟨⟩⟩)
    · simp only [WeightedGraph.EdgeWeight.splitVertex_weight_inl_inl,
        WeightedGraph.EdgeWeight.comap_weight]
      by_cases h1 : u₁.1.1.1.2.1 ≤ k + 1 <;> by_cases h2 : u₂.1.1.1.2.1 ≤ k + 1
      · refine sg_wt_iff G H' _ _ _ _ ?_; rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj,
          topThreeRowsGraphDelete_adj, and_iff_left (hs_ne _ _ (he_ne u₁).1 (he_ne u₁).2.1),
          he_inl, he_inl, topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
        simp only [splitRawFwd_fst, splitRawFwd_snd, h1, h2, ↓reduceIte]
      · exact hinl_cross h1 h2
      · rw [WeightedGraph.EdgeWeight.weight_symm,
          WeightedGraph.EdgeWeight.weight_symm (H'.toEdgeWeight ℕ)]; exact hinl_cross h2 h1
      · refine sg_wt_iff G H' _ _ _ _ ?_; rw [deleteEdgeGraph_adj, topThreeRowsGraphDelete_adj,
          topThreeRowsGraphDelete_adj, and_iff_left (hs_ne _ _ (he_ne u₁).1 (he_ne u₁).2.1),
          he_inl, he_inl, topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
        simp only [splitRawFwd_fst, splitRawFwd_snd, h1, h2, ↓reduceIte, Nat.even_iff]; omega
    · exact hub u₁ b₂
    · exact hum u₁
    · rw [WeightedGraph.EdgeWeight.weight_symm,
        WeightedGraph.EdgeWeight.weight_symm ((H'.toEdgeWeight ℕ).comap e)]; exact hub u₂ b₁
    · simp only [WeightedGraph.EdgeWeight.splitVertex_weight_bool_bool,
        WeightedGraph.EdgeWeight.comap_weight]
      cases b₁ <;> cases b₂ <;> [exact (sg_wt_zero H' (fun ⟨h, _⟩ ↦ H.loopless.irrefl _ h)).symm;
        exact (sg_wt_zero H' (fun ⟨_, h⟩ ↦ h Sym2.eq_swap)).symm;
        exact (sg_wt_zero H' (fun ⟨_, h⟩ ↦ h rfl)).symm;
        exact (sg_wt_zero H' (fun ⟨h, _⟩ ↦ H.loopless.irrefl _ h)).symm]
    · exact hbm b₁
    · rw [WeightedGraph.EdgeWeight.weight_symm,
        WeightedGraph.EdgeWeight.weight_symm ((H'.toEdgeWeight ℕ).comap e)]; exact hum u₂
    · rw [WeightedGraph.EdgeWeight.weight_symm,
        WeightedGraph.EdgeWeight.weight_symm ((H'.toEdgeWeight ℕ).comap e)]; exact hbm b₂
    · simp only [WeightedGraph.EdgeWeight.weight_diag]
  classical
  have h1 := WeightedGraph.EdgeWeight.matchingGenFun_splitVertex (G.toEdgeWeight ℕ) v₀ part
  rw [WeightedGraph.EdgeWeight.ext (funext fun x ↦ funext fun y ↦ hadj x y)] at h1
  have h2 := WeightedGraph.matchingGenFun_congr e.symm (H'.toEdgeWeight ℕ)
  rw [Equiv.symm_symm, h1, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
    SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount] at h2
  exact ⟨S', hcard, hdel.symm.trans (Nat.cast_injective h2.symm)⟩
private abbrev LeftCutV (k : ℕ) (S_L : Finset (Fin (k + 1))) : Type :=
  {v : TopThreeRowsVertex (k + 1) // (∀ i ∈ S_L, v ≠ topThreeBottom (k + 1) i) ∧ v.1.1.1 ≤ k + 1}
private abbrev RightCutV (r : ℕ) : Type := {w : TopThreeRowsVertex r // w ≠ vPt00 r}
private def leftCutPlusUnitEquiv (k : ℕ) (S_L : Finset (Fin (k + 1))) :
    LeftCutV k S_L ⊕ Unit ≃ TopThreeRowsDeleteVertex (k + 1) S_L where
  toFun := Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun _ ↦ splitVtx (k + 1) (k + 2) (k + 2) (S := S_L))
  invFun w := if h : w.1.1.1.1 ≤ k + 1 then .inl ⟨w.1, w.2, h⟩ else .inr ()
  left_inv | .inl a => by simp [a.2.2]
           | .inr () => by dsimp only; split_ifs with h <;>
               [exact False.elim (by simp only [Sum.elim_inr, splitVtx_fst] at h; omega); rfl]
  right_inv w := by
    have := w.1.1.2.isLt; have hle : w.1.1.1.1 ≤ w.1.1.2.1 := w.1.2.1; dsimp only
    split_ifs with h; · rfl
    exact Subtype.ext ((vVertex_eq_iff _ _).mpr
      (by simp only [Sum.elim_inr, splitVtx_fst, splitVtx_snd]; omega))
private lemma card_leftCutV (k : ℕ) (S_L : Finset (Fin (k + 1))) :
    Fintype.card (LeftCutV k S_L) + 1 = 3 * (k + 1) + 3 - #S_L := by
  have hc := Fintype.card_congr (leftCutPlusUnitEquiv k S_L)
  rw [Fintype.card_sum, Fintype.card_unit, card_topThreeRowsDeleteVertex] at hc; exact hc
private lemma card_sL_le (k : ℕ) (S_L : Finset (Fin (k + 1)))
    (hk_not : ⟨k, Nat.lt_succ_self k⟩ ∉ S_L) : #S_L ≤ k := by
  simpa using Finset.card_le_card (show S_L ⊆ Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩ from
    fun x hx ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hk_not (heq ▸ hx), Finset.mem_univ _⟩)
private def cutVertexFwd (k r : ℕ) (S : Finset (Fin (k + 2 + r))) (S_L : Finset (Fin (k + 1)))
    (hk1 : ⟨k + 1, by omega⟩ ∈ S)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S)
    (z : TopThreeRowsDeleteVertex (k + 2 + r) S) : LeftCutV k S_L ⊕ Unit ⊕ RightCutV r :=
  have hzle : z.1.1.1.1 ≤ z.1.1.2.1 := z.1.2.1; if hz1 : z.1.1.1.1 ≤ k + 1 then
    have hzk1 := vVertex_ne_bottom_coords (z.2 ⟨k + 1, by omega⟩ hk1)
    have hzy : z.1.1.2.1 < k + 3 := by have := z.1.2.2; dsimp only at hzk1; omega
    .inl ⟨mkVVertex z.1.1.1.1 z.1.1.2.1 (by omega) hzy z.1.2.1 z.1.2.2, ⟨fun j hj h ↦ by
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h
        exact z.2 ⟨j.1, by omega⟩ ((hSL j).mp hj) (vBottom_eq_of_coords h.1 h.2), hz1⟩⟩
  else if _ : z.1.1.1.1 = k + 2 ∧ z.1.1.2.1 = k + 2 then .inr (.inl ())
  else .inr (.inr ⟨mkVVertex (z.1.1.1.1 - (k + 2)) (z.1.1.2.1 - (k + 2))
      (by have := z.1.1.2.isLt; omega) (by have := z.1.1.2.isLt; omega) (by omega)
      (by have := z.1.2.2; omega),
    vVertex_ne _ _ (by simp only [mkVVertex_fst, mkVVertex_snd]; omega)⟩)
private def cutVertexBwd (k r : ℕ) (S : Finset (Fin (k + 2 + r))) (S_L : Finset (Fin (k + 1)))
    (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S) :
    LeftCutV k S_L ⊕ Unit ⊕ RightCutV r → TopThreeRowsDeleteVertex (k + 2 + r) S
  | .inl a => ⟨mkVVertex a.1.1.1.1 a.1.1.2.1 (by have := a.1.1.2.isLt; omega)
      (by have := a.1.1.2.isLt; omega) a.1.2.1 a.1.2.2, fun j hj h ↦ by
        have := a.1.1.2.isLt; have := hmax j hj
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h; exact a.2.1 ⟨j.1, by omega⟩
          ((hSL ⟨j.1, by omega⟩).mpr ((Fin.ext rfl : (⟨j.1, by omega⟩ : Fin (k + 2 + r)) = j) ▸ hj))
          (vBottom_eq_of_coords h.1 h.2)⟩
  | .inr (.inl _) => splitVtx (k + 2 + r) (k + 2) (k + 2) (by omega) (by omega) le_rfl (by omega) S
  | .inr (.inr b) => ⟨mkVVertex (b.1.1.1.1 + (k + 2)) (b.1.1.2.1 + (k + 2))
      (by have := b.1.1.2.isLt; omega) (by have := b.1.1.2.isLt; omega)
      (by have hle : b.1.1.1.1 ≤ b.1.1.2.1 := b.1.2.1; omega) (by have := b.1.2.2; omega),
    fun j hj h ↦ by
      have := hmax j hj; rw [vVertex_eq_iff, mkVVertex_fst, topThreeBottom_apply_fst] at h; omega⟩
private def cutVertexEquiv (k r : ℕ) (S : Finset (Fin (k + 2 + r))) (S_L : Finset (Fin (k + 1)))
    (hk1 : ⟨k + 1, by omega⟩ ∈ S) (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S) :
    TopThreeRowsDeleteVertex (k + 2 + r) S ≃ LeftCutV k S_L ⊕ Unit ⊕ RightCutV r where
  toFun := cutVertexFwd k r S S_L hk1 hSL; invFun := cutVertexBwd k r S S_L hmax hSL
  left_inv z := Subtype.ext ((vVertex_eq_iff _ _).mpr (by
    have hzle : z.1.1.1.1 ≤ z.1.1.2.1 := z.1.2.1; dsimp only [cutVertexFwd]; split_ifs with h1 h2
    · exact ⟨rfl, rfl⟩
    · dsimp only [cutVertexBwd]; simp only [splitVtx_fst, splitVtx_snd]; omega
    · dsimp only [cutVertexBwd]; simp only [mkVVertex_fst, mkVVertex_snd]; omega))
  right_inv x := by
    rcases x with a | (⟨⟨⟩⟩ | b)
    · set z := cutVertexBwd k r S S_L hmax hSL (.inl a)
      have zf : z.1.1.1.1 = a.1.1.1.1 := rfl; have zs : z.1.1.2.1 = a.1.1.2.1 := rfl
      dsimp only [cutVertexFwd]; rw [dite_eq_left (by rw [zf]; exact a.2.2)]
      exact congrArg Sum.inl (Subtype.ext ((vVertex_eq_iff _ _).mpr ⟨zf, zs⟩))
    · dsimp only [cutVertexFwd, cutVertexBwd]; simp only [splitVtx_fst, splitVtx_snd]
      split_ifs <;> simp_all
    · have hle : b.1.1.1.1 ≤ b.1.1.2.1 := b.1.2.1; have hne := (vVertex_eq_iff _ _).not.mp b.2
      simp only [mkVVertex_fst, mkVVertex_snd] at hne; dsimp only [cutVertexFwd]
      set z := cutVertexBwd k r S S_L hmax hSL (.inr (.inr b))
      have zf : z.1.1.1.1 = b.1.1.1.1 + (k + 2) := rfl
      have zs : z.1.1.2.1 = b.1.1.2.1 + (k + 2) := rfl
      rw [dite_eq_right (by omega : ¬(z.1.1.1.1 ≤ k + 1)),
        dite_eq_right (by omega : ¬(z.1.1.1.1 = k + 2 ∧ z.1.1.2.1 = k + 2))]
      exact congrArg (fun t ↦ Sum.inr (Sum.inr t)) (Subtype.ext ((vVertex_eq_iff _ _).mpr
        ⟨by simp only [mkVVertex_fst]; omega, by simp only [mkVVertex_snd]; omega⟩))
private def rightCutToVEquiv (r : ℕ) : Unit ⊕ RightCutV r ≃ TopThreeRowsVertex r where
  toFun := Sum.elim (fun _ ↦ vPt00 r) (fun b ↦ b.1)
  invFun w := if h : w = vPt00 r then .inl () else .inr ⟨w, h⟩
  left_inv | .inl () => by simp | .inr b => by simp [b.2]
  right_inv w := by dsimp only; split_ifs with h <;> simp [h]
private lemma cutVertex_no_cross (k r : ℕ) (S : Finset (Fin (k + 2 + r)))
    (S_L : Finset (Fin (k + 1))) (hk1 : ⟨k + 1, by omega⟩ ∈ S) (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S)
    (a : LeftCutV k S_L) (b : RightCutV r) : ¬ (topThreeRowsGraphDelete (k + 2 + r) S).Adj
      ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inl a))
      ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inr (.inr b))) := by
  have ha1 : a.1.1.1.1 ≤ k + 1 := a.2.2; have ha2 : a.1.1.2.1 < k + 3 := a.1.1.2.isLt
  have hbne := (vVertex_eq_iff _ _).not.mp b.2; simp only [mkVVertex_fst, mkVVertex_snd] at hbne
  have haf : ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inl a)).1.1.1.1 = a.1.1.1.1 := rfl
  have has : ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inl a)).1.1.2.1 = a.1.1.2.1 := rfl
  have hbf : ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inr (.inr b))).1.1.1.1 =
    b.1.1.1.1 + (k + 2) := rfl
  have hbs : ((cutVertexEquiv k r S S_L hk1 hmax hSL).symm (.inr (.inr b))).1.1.2.1 =
    b.1.1.2.1 + (k + 2) := rfl
  exact topThreeRowsGraph_no_cross (k + 1) (by rw [haf]; exact ha1)
    (by rw [haf, has]; omega) (by rw [hbf]; omega) (by rw [hbf, hbs]; omega)
private def leftCutPeel1Equiv (k : ℕ) (S_L : Finset (Fin (k + 1))) (S' : Finset (Fin k))
    (hS' : ∀ j : Fin k, j ∈ S' ↔ (⟨j.1, by omega⟩ : Fin (k + 1)) ∈ S_L) (u₀ u₁ : LeftCutV k S_L)
    (hP1 : ∀ x : LeftCutV k S_L, (x ≠ u₀ ∧ x ≠ u₁) ↔ x.1.1.2.1 < k + 2) :
    {x : LeftCutV k S_L | x ≠ u₀ ∧ x ≠ u₁} ≃ TopThreeRowsDeleteVertex k S' where
  toFun a := have ha : a.1.1.1.2.1 < k + 2 := (hP1 a.1).mp a.2
    ⟨mkVVertex a.1.1.1.1.1 a.1.1.1.2.1
        (by have hle : a.1.1.1.1.1 ≤ a.1.1.1.2.1 := a.1.1.2.1; omega) ha a.1.1.2.1 a.1.1.2.2,
      fun j hj h ↦ by
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h
        exact a.1.2.1 ⟨j.1, by omega⟩ ((hS' j).mp hj) (vBottom_eq_of_coords h.1 h.2)⟩
  invFun w := have hwle : w.1.1.1.1 ≤ k + 1 :=
      (by have hle : w.1.1.1.1 ≤ w.1.1.2.1 := w.1.2.1; have := w.1.1.2.isLt; omega)
    let x : LeftCutV k S_L := ⟨mkVVertex w.1.1.1.1 w.1.1.2.1 (by omega)
        (by have := w.1.1.2.isLt; omega) w.1.2.1 w.1.2.2,
      ⟨fun j hj h ↦ by
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h; exact w.2 ⟨j.1, by omega⟩
          ((hS' ⟨j.1, by omega⟩).mpr ((Fin.ext rfl : (⟨j.1, by omega⟩ : Fin (k + 1)) = j) ▸ hj))
          (vBottom_eq_of_coords h.1 h.2), hwle⟩⟩
    ⟨x, (hP1 x).mpr w.1.1.2.isLt⟩
  left_inv _ := Subtype.ext (Subtype.ext ((vVertex_eq_iff _ _).mpr ⟨rfl, rfl⟩))
  right_inv _ := Subtype.ext ((vVertex_eq_iff _ _).mpr ⟨rfl, rfl⟩)
private lemma leftCut_peel1_pmCount (k : ℕ) (S_L : Finset (Fin (k + 1))) (S' : Finset (Fin k))
    (hS' : ∀ j : Fin k, j ∈ S' ↔ (⟨j.1, by omega⟩ : Fin (k + 1)) ∈ S_L)
    (G_A : SimpleGraph (LeftCutV k S_L))
    (hGA : ∀ a b : LeftCutV k S_L, G_A.Adj a b ↔ (topThreeRowsGraph (k + 1)).Adj a.1 b.1)
    (u₀ u₁ : LeftCutV k S_L) (hP1 : ∀ x : LeftCutV k S_L, (x ≠ u₀ ∧ x ≠ u₁) ↔ x.1.1.2.1 < k + 2) :
    (G_A.induce {x | x ≠ u₀ ∧ x ≠ u₁}).perfectMatchingCount =
      (topThreeRowsGraphDelete k S').perfectMatchingCount := by
  refine iso_perfectMatchingCount_eq ⟨leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1, fun {a b} ↦ ?_⟩
  have af : (leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 a).1.1.1.1 = a.1.1.1.1.1 := rfl
  have as : (leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 a).1.1.2.1 = a.1.1.1.2.1 := rfl
  have bf : (leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 b).1.1.1.1 = b.1.1.1.1.1 := rfl
  have bs : (leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 b).1.1.2.1 = b.1.1.1.2.1 := rfl
  generalize leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 a = wa at af as ⊢
  generalize leftCutPeel1Equiv k S_L S' hS' u₀ u₁ hP1 b = wb at bf bs ⊢
  rw [SimpleGraph.induce_adj, hGA, topThreeRowsGraphDelete_adj,
    topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]; simp only [af, as, bf, bs]
private def leftCutPeel2Equiv (k : ℕ) (S_L : Finset (Fin (k + 1)))
    (hk_not : ⟨k, Nat.lt_succ_self k⟩ ∉ S_L) (S_rev : Finset (Fin k))
    (hSrev : ∀ r : Fin k, r ∈ S_rev ↔ (⟨k - 1 - r.1, by omega⟩ : Fin (k + 1)) ∈ S_L)
    (u₀ u₂ : LeftCutV k S_L) (hP2 : ∀ x : LeftCutV k S_L, (x ≠ u₀ ∧ x ≠ u₂) ↔ x.1.1.1.1 ≤ k) :
    {x : LeftCutV k S_L | x ≠ u₀ ∧ x ≠ u₂} ≃ HGraphShiftedDeleteVertex k S_rev where
  toFun x := have hx : x.1.1.1.1.1 ≤ k := (hP2 x.1).mp x.2
    ⟨mkHVertex (k + 2 - x.1.1.1.2.1) (k + 2 - x.1.1.1.1.1)
        (by have hle : x.1.1.1.1.1 ≤ x.1.1.1.2.1 := x.1.1.2.1; omega) (by omega)
        (by have hle : x.1.1.1.1.1 ≤ x.1.1.1.2.1 := x.1.1.2.1; omega)
        (by have := x.1.1.2.2; have hle : x.1.1.1.1.1 ≤ x.1.1.1.2.1 := x.1.1.2.1; omega)
        (by omega), fun r hr h ↦ by
      rw [hVertex_eq_iff, mkHVertex_fst, mkHVertex_snd, hGraphShiftedBottom_apply_fst,
        hGraphShiftedBottom_apply_snd] at h
      refine x.1.2.1 ⟨k - 1 - r.1, by omega⟩ ((hSrev r).mp hr) ((vVertex_eq_iff _ _).mpr ?_)
      simp only [topThreeBottom_apply_fst, topThreeBottom_apply_snd]
      have hle : x.1.1.1.1.1 ≤ x.1.1.1.2.1 := x.1.1.2.1; have := x.1.1.2.2; omega⟩
  invFun y := let x : LeftCutV k S_L := ⟨mkVVertex (k + 2 - y.1.1.1.2.1) (k + 2 - y.1.1.1.1.1)
        (by have := y.1.2; omega)
        (by have hle : y.1.1.1.1.1 ≤ y.1.1.1.2.1 := y.1.1.2.1; have := y.1.2; omega)
        (by have hle : y.1.1.1.1.1 ≤ y.1.1.1.2.1 := y.1.1.2.1; have := y.1.2; omega)
        (by have := y.1.1.2.2; have hle : y.1.1.1.1.1 ≤ y.1.1.1.2.1 := y.1.1.2.1; omega),
      ⟨fun j hj h ↦ by
        have hjne : j.1 ≠ k := fun heq ↦ hk_not ((Fin.ext heq : j = ⟨k, Nat.lt_succ_self k⟩) ▸ hj)
        refine y.2 ⟨k - 1 - j.1, by omega⟩ ((hSrev ⟨k - 1 - j.1, by omega⟩).mpr
          ((Fin.ext (by dsimp; omega) :
            (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin (k + 1)) = j) ▸ hj))
          ((hVertex_eq_iff _ _).mpr ?_)
        rw [vVertex_eq_iff, mkVVertex_fst, mkVVertex_snd, topThreeBottom_apply_fst,
          topThreeBottom_apply_snd] at h
        simp only [hGraphShiftedBottom_apply_fst, hGraphShiftedBottom_apply_snd]
        have hle : y.1.1.1.1.1 ≤ y.1.1.1.2.1 := y.1.1.2.1; have := y.1.1.2.2; have := y.1.2
        omega, by simp only [mkVVertex_fst]; have := y.1.2; omega⟩⟩
    ⟨x, (hP2 x).mpr (by simp only [x, mkVVertex_fst]; have := y.1.2; omega)⟩
  left_inv x := Subtype.ext (Subtype.ext ((vVertex_eq_iff _ _).mpr (by
    have hle : x.1.1.1.1.1 ≤ x.1.1.1.2.1 := x.1.1.2.1; have := (hP2 x.1).mp x.2
    simp only [mkVVertex_fst, mkVVertex_snd, mkHVertex_fst, mkHVertex_snd]; omega)))
  right_inv y := Subtype.ext ((hVertex_eq_iff _ _).mpr (by
    have hle : y.1.1.1.1.1 ≤ y.1.1.1.2.1 := y.1.1.2.1; have := y.1.2
    simp only [mkHVertex_fst, mkHVertex_snd, mkVVertex_fst, mkVVertex_snd]; omega))
private lemma leftCut_peel2_pmCount (k : ℕ) (S_L : Finset (Fin (k + 1)))
    (hk_not : ⟨k, Nat.lt_succ_self k⟩ ∉ S_L) (S_rev : Finset (Fin k))
    (hSrev : ∀ r : Fin k, r ∈ S_rev ↔ (⟨k - 1 - r.1, by omega⟩ : Fin (k + 1)) ∈ S_L)
    (G_A : SimpleGraph (LeftCutV k S_L))
    (hGA : ∀ a b : LeftCutV k S_L, G_A.Adj a b ↔ (topThreeRowsGraph (k + 1)).Adj a.1 b.1)
    (u₀ u₂ : LeftCutV k S_L) (hP2 : ∀ x : LeftCutV k S_L, (x ≠ u₀ ∧ x ≠ u₂) ↔ x.1.1.1.1 ≤ k) :
    (G_A.induce {x | x ≠ u₀ ∧ x ≠ u₂}).perfectMatchingCount =
      (topThreeRowsGraphDelete k S_rev).perfectMatchingCount := by
  let e := leftCutPeel2Equiv k S_L hk_not S_rev hSrev u₀ u₂ hP2
  rw [← hGraphShiftedDelete_perfectMatchingCount_eq k S_rev]
  refine iso_perfectMatchingCount_eq ⟨e, fun {a b} ↦ ?_⟩
  have href (x : {x : LeftCutV k S_L | x ≠ u₀ ∧ x ≠ u₂}) :
      (⟨(e x).1.1.1, (e x).1.1.2.1⟩ : IsoscelesVertex (k + 1 + 2)) =
        isoscelesReflect (k + 1 + 2) ⟨x.1.1.1, x.1.1.2.1⟩ :=
    Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  rw [SimpleGraph.induce_adj, hGA, hGraphShiftedDelete_adj, hGraph_adj,
    topThreeRowsGraph_adj, topThreeRowsGraph_adj, href a, href b, isoscelesReflect_adj]
private lemma topThreeRowsGraphDelete_cut_case_even (k r : ℕ)
    (S : Finset (Fin (k + 2 + r))) (S_L : Finset (Fin (k + 1)))
    (hk1 : ⟨k + 1, by omega⟩ ∈ S) (hk_not : ⟨k, by omega⟩ ∉ S) (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S)
    (hcardS : #S = #S_L + 1) (hoddL : Odd (k - #S_L)) (hr_odd : Odd r)
    (hIH : ∀ S₀ : Finset (Fin k), #S₀ = #S_L →
      (topThreeRowsGraphDelete k S₀).perfectMatchingCount = 3 * 6 ^ ((k - #S₀ - 1) / 2)) :
    (topThreeRowsGraphDelete (k + 2 + r) S).perfectMatchingCount =
      3 * 6 ^ (((k + 2 + r) - #S - 1) / 2) := by
  have hk_not_L : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ S_L := fun h ↦ hk_not ((hSL _).mp h)
  have hSLe := card_sL_le k S_L hk_not_L; have hA_even : Even (Fintype.card (LeftCutV k S_L)) := by
    have hc := card_leftCutV k S_L; obtain ⟨a, _⟩ := hoddL; exact ⟨k + 3 + a, by omega⟩
  let e := cutVertexEquiv k r S S_L hk1 hmax hSL; let G_A : SimpleGraph (LeftCutV k S_L) :=
    ⟨fun a b ↦ (topThreeRowsGraph (k + 1)).Adj a.1 b.1, ⟨fun _ _ h ↦ h.symm⟩,
      ⟨fun _ h ↦ (topThreeRowsGraph (k + 1)).loopless.irrefl _ h⟩⟩
  let G_R : SimpleGraph (Unit ⊕ RightCutV r) :=
    ⟨fun r₁ r₂ ↦ (topThreeRowsGraph r).Adj (rightCutToVEquiv r r₁) (rightCutToVEquiv r r₂),
      ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ h ↦ (topThreeRowsGraph r).loopless.irrefl _ h⟩⟩
  have hr_fst (s) : (e.symm (.inr s)).1.1.1.1 = (rightCutToVEquiv r s).1.1.1 + (k + 2) := by
    rcases s with ⟨⟨⟩⟩ | b <;> [simp [e, cutVertexEquiv, cutVertexBwd, rightCutToVEquiv]; rfl]
  have hr_snd (s) : (e.symm (.inr s)).1.1.2.1 = (rightCutToVEquiv r s).1.2.1 + (k + 2) := by
    rcases s with ⟨⟨⟩⟩ | b <;> [simp [e, cutVertexEquiv, cutVertexBwd, rightCutToVEquiv]; rfl]
  have hcut := cut_vertex_even_perfectMatchingCount (topThreeRowsGraphDelete (k + 2 + r) S)
    G_A G_R e (fun a₁ a₂ ↦ by
      have f1 : (e.symm (.inl a₁)).1.1.1.1 = a₁.1.1.1.1 := rfl
      have s1 : (e.symm (.inl a₁)).1.1.2.1 = a₁.1.1.2.1 := rfl
      have f2 : (e.symm (.inl a₂)).1.1.1.1 = a₂.1.1.1.1 := rfl
      have s2 : (e.symm (.inl a₂)).1.1.2.1 = a₂.1.1.2.1 := rfl
      generalize e.symm (.inl a₁) = z₁ at f1 s1 ⊢; generalize e.symm (.inl a₂) = z₂ at f2 s2 ⊢
      change (topThreeRowsGraph (k + 1)).Adj a₁.1 a₂.1 ↔ _
      rw [topThreeRowsGraphDelete_adj, topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [f1, s1, f2, s2]) (fun r₁ r₂ ↦ by
      have f1 := hr_fst r₁; have s1 := hr_snd r₁; have f2 := hr_fst r₂; have s2 := hr_snd r₂
      generalize e.symm (.inr r₁) = z₁ at f1 s1 ⊢; generalize e.symm (.inr r₂) = z₂ at f2 s2 ⊢
      rw [topThreeRowsGraphDelete_adj, topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [f1, s1, f2, s2, Nat.even_iff]; omega)
    (fun a b ↦ cutVertex_no_cross k r S S_L hk1 hmax hSL a b) hA_even
  have hR_cnt := (iso_perfectMatchingCount_eq (G := G_R) (H := topThreeRowsGraph r)
    ⟨rightCutToVEquiv r, fun {_ _} ↦ Iff.rfl⟩).trans
    (topThreeRowsGraph_empty_perfectMatchingCount r hr_odd)
  let s₀ := splitVtx (k + 1) (k + 1) (k + 2) (S := S_L)
  let s₂ := splitVtx (k + 1) (k + 1) (k + 1) (S := S_L)
  let u₀ : LeftCutV k S_L := ⟨s₀.1, s₀.2, by simp [s₀]⟩
  let u₁ : LeftCutV k S_L := ⟨mkVVertex k (k + 2) (by omega) (by omega) (by omega) (by simp),
    ⟨fun j hj h ↦ hk_not_L ((Fin.ext (by
      rw [vVertex_eq_iff, mkVVertex_fst, topThreeBottom_apply_fst] at h
      exact h.1.symm) : j = ⟨k, Nat.lt_succ_self k⟩) ▸ hj), by simp⟩⟩
  let u₂ : LeftCutV k S_L := ⟨s₂.1, s₂.2, by simp [s₂]⟩
  have hu0f : u₀.1.1.1.1 = k + 1 := rfl; have hu0s : u₀.1.1.2.1 = k + 2 := rfl
  have hu1f : u₁.1.1.1.1 = k := rfl;     have hu1s : u₁.1.1.2.1 = k + 2 := rfl
  have hu2f : u₂.1.1.1.1 = k + 1 := rfl; have hu2s : u₂.1.1.2.1 = k + 1 := rfl
  have hpeel := two_neighbor_peel_perfectMatchingCount G_A u₀ u₁ u₂
    (sub_ne_of_fst (by rw [hu0f, hu1f]; omega)) (sub_ne_of_snd (by rw [hu0s, hu2s]; omega))
    (sub_ne_of_fst (by rw [hu1f, hu2f]; omega))
    (topThreeRowsGraph_adj_of_coords u₀.1 u₁.1 (hne := by rw [hu0f, hu1f]; omega)
      (hx := by rw [hu0f, hu1f]; omega) (hy := by rw [hu0s, hu1s]; omega)
      (hdiag := Or.inr (Or.inl (by rw [hu0s, hu1s]))))
    (topThreeRowsGraph_adj_of_coords u₀.1 u₂.1 (hne := by rw [hu0s, hu2s]; omega)
      (hx := by rw [hu0f, hu2f]; omega) (hy := by rw [hu0s, hu2s]; omega)
      (hdiag := Or.inl (by rw [hu0f, hu2f]))) (fun z hz1 hz2 hadj ↦ by
      have hzle : z.1.1.1.1 ≤ k + 1 := z.2.2; have := z.1.1.2.isLt
      rcases topThreeRowsGraph_mid_adj (by rw [hu0f, hu0s]) hadj with h | h | h | h
      · exact hz2 (Subtype.ext ((vVertex_eq_iff _ _).mpr (by rw [hu0f] at h; rwa [hu2f, hu2s])))
      · rw [hu0f] at h; omega
      · exact hz1 (Subtype.ext
          ((vVertex_eq_iff _ _).mpr (by rw [hu0f] at h; rw [hu1f, hu1s]; omega)))
      · rw [hu0f] at h; omega)
  let S' : Finset (Fin k) := Finset.univ.filter fun j ↦ (⟨j.1, by omega⟩ : Fin (k + 1)) ∈ S_L
  have hbk {b : Fin (k + 1)} (hb : b ∈ S_L) : b.1 < k := Nat.lt_of_le_of_ne
    (Nat.lt_succ_iff.mp b.isLt) (fun h ↦ hk_not_L ((Fin.ext h : b = ⟨k, Nat.lt_succ_self k⟩) ▸ hb))
  have hS' : #S' = #S_L := card_filter_of_inj S_L (fun j : Fin k ↦ (⟨j.1, by omega⟩ : Fin (k + 1)))
    (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k + 1)) h))
    (fun b hb ↦ ⟨⟨b.1, hbk hb⟩, Fin.ext rfl⟩)
  let S_rev : Finset (Fin k) :=
    Finset.univ.filter fun r ↦ (⟨k - 1 - r.1, by omega⟩ : Fin (k + 1)) ∈ S_L
  have hSrev : #S_rev = #S_L := card_filter_of_inj S_L
    (fun r : Fin k ↦ (⟨k - 1 - r.1, by omega⟩ : Fin (k + 1)))
    (fun _ _ h ↦ Fin.ext (by have := congrArg (Fin.val (n := k + 1)) h; dsimp at this; omega))
    (fun b hb ↦ have := hbk hb; ⟨⟨k - 1 - b.1, by omega⟩, Fin.ext (by dsimp; omega)⟩)
  have hP1 (x : LeftCutV k S_L) : (x ≠ u₀ ∧ x ≠ u₁) ↔ x.1.1.2.1 < k + 2 := by
    have := x.2.2; have := x.1.1.2.isLt; have := x.1.2.2; have : x.1.1.1.1 ≤ x.1.1.2.1 := x.1.2.1
    rw [ne_eq, Subtype.ext_iff, vVertex_eq_iff, ne_eq, Subtype.ext_iff, vVertex_eq_iff,
      hu0f, hu0s, hu1f, hu1s]; omega
  have hP2 (x : LeftCutV k S_L) : (x ≠ u₀ ∧ x ≠ u₂) ↔ x.1.1.1.1 ≤ k := by
    have := x.2.2; have := x.1.1.2.isLt; have hle : x.1.1.1.1 ≤ x.1.1.2.1 := x.1.2.1
    rw [ne_eq, Subtype.ext_iff, vVertex_eq_iff, ne_eq, Subtype.ext_iff, vVertex_eq_iff,
      hu0f, hu0s, hu2f, hu2s]; omega
  have hGA_cnt := hpeel.trans (congrArg₂ (· + ·)
    (leftCut_peel1_pmCount k S_L S' (fun _ ↦ by simp [S']) G_A (fun _ _ ↦ Iff.rfl) u₀ u₁ hP1)
    (leftCut_peel2_pmCount k S_L hk_not_L S_rev (fun _ ↦ by simp [S_rev]) G_A
      (fun _ _ ↦ Iff.rfl) u₀ u₂ hP2))
  rw [hcut, hGA_cnt, hIH S' hS', hIH S_rev hSrev, hR_cnt]
  obtain ⟨a, _⟩ := hoddL; obtain ⟨b, _⟩ := hr_odd
  rw [(by omega : (k - #S' - 1) / 2 = a), (by omega : (k - #S_rev - 1) / 2 = a),
    (by omega : (r - 1) / 2 = b), (by omega : ((k + 2 + r) - #S - 1) / 2 = a + b + 1),
    pow_add, pow_add, pow_one]; ring
private lemma topThreeRowsGraphDelete_cut_case_odd (k r : ℕ)
    (S : Finset (Fin (k + 2 + r))) (S_L : Finset (Fin (k + 1)))
    (hk1 : ⟨k + 1, by omega⟩ ∈ S) (hk_not : ⟨k, by omega⟩ ∉ S) (hmax : ∀ j ∈ S, j.1 ≤ k + 1)
    (hSL : ∀ j : Fin (k + 1), j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S)
    (hcardS : #S = #S_L + 1) (hevenL : Even (k - #S_L)) (hr_even : Even r)
    (hIHL : (topThreeRowsGraphDelete (k + 1) S_L).perfectMatchingCount =
      3 * 6 ^ (((k + 1) - #S_L - 1) / 2)) :
    (topThreeRowsGraphDelete (k + 2 + r) S).perfectMatchingCount =
      3 * 6 ^ (((k + 2 + r) - #S - 1) / 2) := by
  have hk_not_L : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ S_L := fun h ↦ hk_not ((hSL _).mp h)
  have hSLe := card_sL_le k S_L hk_not_L; have hA_odd : Odd (Fintype.card (LeftCutV k S_L)) := by
    have hc := card_leftCutV k S_L; obtain ⟨a, _⟩ := hevenL; exact ⟨k + 2 + a, by omega⟩
  let e := (cutVertexEquiv k r S S_L hk1 hmax hSL).trans (Equiv.sumAssoc _ _ _).symm
  let G_L : SimpleGraph (LeftCutV k S_L ⊕ Unit) :=
    ⟨fun l₁ l₂ ↦ (topThreeRowsGraphDelete (k + 1) S_L).Adj
        (leftCutPlusUnitEquiv k S_L l₁) (leftCutPlusUnitEquiv k S_L l₂),
      ⟨fun _ _ h ↦ h.symm⟩, ⟨fun _ h ↦ (topThreeRowsGraphDelete (k + 1) S_L).loopless.irrefl _ h⟩⟩
  let G_B := (topThreeRowsGraph r).induce {w : TopThreeRowsVertex r | w ≠ vPt00 r}
  have hl_fst (l) : (e.symm (.inl l)).1.1.1.1 = (leftCutPlusUnitEquiv k S_L l).1.1.1.1 := by
    rcases l with a | ⟨⟨⟩⟩ <;> rfl
  have hl_snd (l) : (e.symm (.inl l)).1.1.2.1 = (leftCutPlusUnitEquiv k S_L l).1.1.2.1 := by
    rcases l with a | ⟨⟨⟩⟩ <;> rfl
  have hb_fst (b) : (e.symm (.inr b)).1.1.1.1 = b.1.1.1.1 + (k + 2) := rfl
  have hb_snd (b) : (e.symm (.inr b)).1.1.2.1 = b.1.1.2.1 + (k + 2) := rfl
  have hcut := cut_vertex_odd_perfectMatchingCount (topThreeRowsGraphDelete (k + 2 + r) S) G_L G_B e
    (fun l₁ l₂ ↦ by
      have f1 := hl_fst l₁; have s1 := hl_snd l₁; have f2 := hl_fst l₂; have s2 := hl_snd l₂
      generalize e.symm (.inl l₁) = z₁ at f1 s1 ⊢; generalize e.symm (.inl l₂) = z₂ at f2 s2 ⊢
      rw [topThreeRowsGraphDelete_adj, topThreeRowsGraphDelete_adj,
        topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]; simp only [f1, s1, f2, s2])
    (fun b₁ b₂ ↦ by
      have f1 := hb_fst b₁; have s1 := hb_snd b₁; have f2 := hb_fst b₂; have s2 := hb_snd b₂
      generalize e.symm (.inr b₁) = z₁ at f1 s1 ⊢; generalize e.symm (.inr b₂) = z₂ at f2 s2 ⊢
      rw [SimpleGraph.induce_adj, topThreeRowsGraphDelete_adj,
        topThreeRowsGraph_adj_iff, topThreeRowsGraph_adj_iff]
      simp only [f1, s1, f2, s2, Nat.even_iff]; omega)
    (fun a b ↦ cutVertex_no_cross k r S S_L hk1 hmax hSL a b) hA_odd
  rw [hcut, (iso_perfectMatchingCount_eq (G := G_L) ⟨leftCutPlusUnitEquiv k S_L,
    fun {_ _} ↦ Iff.rfl⟩).trans hIHL, topThreeRowsGraph_delete_zero_perfectMatchingCount r hr_even]
  obtain ⟨a, _⟩ := hevenL; obtain ⟨b, _⟩ := hr_even; rw [(by omega : ((k + 1) - #S_L - 1) / 2 = a),
    (by omega : r / 2 = b), (by omega : ((k + 2 + r) - #S - 1) / 2 = a + b), pow_add]; ring

/-- For every `n ≥ 1` and every `S : Finset (Fin n)` with `n - #S` odd, the number of perfect
matchings of $V_n \setminus S$ equals `3 * 6 ^ ((n - #S - 1) / 2)`. -/
theorem topThreeRowsGraphDelete_perfectMatchingCount (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (Fin n)) (hodd : Odd (n - #S)) :
    (topThreeRowsGraphDelete n S).perfectMatchingCount = 3 * 6 ^ ((n - #S - 1) / 2) := by
  revert S hodd hn; refine Nat.strong_induction_on n fun n ih hn S hodd ↦ ?_
  by_cases hSne : S.Nonempty
  · let i := S.max' hSne; have hi_mem : i ∈ S := Finset.max'_mem S hSne
    have hi_max : ∀ j ∈ S, j.1 ≤ i.1 := fun j hj ↦ Finset.le_max' S j hj
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hS0 (j : Fin (m + 1)) : j ∈ S ↔ j = 0 :=
        ⟨fun hj ↦ Fin.ext (by have := hi_max j hj; rw [Fin.val_zero]; omega),
         fun hj ↦ hj ▸ (Fin.ext hi0 : i = 0) ▸ hi_mem⟩
      have hcard : #S = 1 := Finset.card_eq_one.mpr ⟨0, Finset.ext fun j ↦ by simp [hS0 j]⟩
      rw [hcard] at hodd ⊢; rw [topThreeRowsGraphDelete_singleton_zero m S hS0,
        topThreeRowsGraph_empty_perfectMatchingCount m (by simpa using hodd)]; congr 2
    · obtain ⟨k, hk_eq⟩ : ∃ k, i.1 = k + 1 := ⟨i.1 - 1, by omega⟩
      have hk : k + 1 < n := hk_eq ▸ i.isLt
      have hk1 : (⟨k + 1, hk⟩ : Fin n) ∈ S := (Fin.ext hk_eq.symm : ⟨k + 1, hk⟩ = i) ▸ hi_mem
      have hmax : ∀ j ∈ S, j.1 ≤ k + 1 := fun j hj ↦ hk_eq ▸ hi_max j hj
      by_cases hk0 : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ∈ S
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨S', hS', hcnt⟩ := topThreeRowsGraphDelete_split_case m k S hk hk1 hk0 hmax
        have : 1 ≤ #S := Finset.card_pos.mpr ⟨_, hk1⟩
        rw [hcnt, ih (m + 1) (by omega) (by omega) S' (by convert hodd using 1; omega)]; congr 2
        omega
      · obtain ⟨r, hr⟩ : ∃ r, n = k + 2 + r := ⟨n - (k + 2), by omega⟩
        clear hi_mem hi_max hk_eq hipos hSne i; subst hr
        let S_L : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun j ↦ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S.erase ⟨k + 1, hk⟩
        have hSL (j : Fin (k + 1)) : j ∈ S_L ↔ (⟨j.1, by omega⟩ : Fin (k + 2 + r)) ∈ S := by
          simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff]; exact ⟨fun h ↦ h.2, fun hj ↦ ⟨by have := j.isLt; omega, hj⟩⟩
        have hcardSL : #S_L = #S - 1 :=
          fin_filter_erase_card S k hk (Nat.lt_succ_self k) (by omega) hk1 hmax
        have : 1 ≤ #S := Finset.card_pos.mpr ⟨_, hk1⟩; have hcardS : #S = #S_L + 1 := by omega
        have hSLe := card_sL_le k S_L (fun h ↦ hk0 ((hSL _).mp h))
        rcases Nat.even_or_odd (k - #S_L) with hevenL | hoddL
        · exact topThreeRowsGraphDelete_cut_case_odd k r S S_L hk1 hk0 hmax hSL hcardS hevenL
            (by obtain ⟨a, _⟩ := hevenL; obtain ⟨c, _⟩ := hodd; exact ⟨c - a, by omega⟩)
            (ih (k + 1) (by omega) (by omega) S_L (by obtain ⟨a, _⟩ := hevenL; exact ⟨a, by omega⟩))
        · exact topThreeRowsGraphDelete_cut_case_even k r S S_L hk1 hk0 hmax hSL hcardS hoddL
            (by obtain ⟨a, _⟩ := hoddL; obtain ⟨c, _⟩ := hodd; exact ⟨c - a - 1, by omega⟩)
            (fun S₀ hS₀ ↦ ih k (by omega) (by obtain ⟨a, _⟩ := hoddL; omega) S₀ (by rwa [hS₀]))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
    simp only [Finset.card_empty, Nat.sub_zero] at hodd ⊢
    rw [topThreeRowsGraphDelete_empty_perfectMatchingCount,
      topThreeRowsGraph_empty_perfectMatchingCount n hodd]

/-- For every `n : ℕ` and every `S : Finset (Fin n)`, the number of perfect matchings of
$V_n \setminus S$ is divisible by `3`. -/
theorem topThreeRowsGraphDelete_three_dvd (n : ℕ) (S : Finset (Fin n)) :
    3 ∣ (topThreeRowsGraphDelete n S).perfectMatchingCount := by
  rcases Nat.even_or_odd (n - #S) with heven | hodd
  · rw [SimpleGraph.perfectMatchingCount_of_odd _ (by
      rw [card_topThreeRowsDeleteVertex]; have : #S ≤ n := by simpa using Finset.card_le_univ S
      obtain ⟨m, _⟩ := heven; exact ⟨n + 1 + m, by omega⟩)]; exact dvd_zero 3
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso; rw [Nat.zero_sub] at hodd; exact Nat.not_odd_zero hodd
    · rw [topThreeRowsGraphDelete_perfectMatchingCount n hn S hodd]; exact dvd_mul_right 3 _
end TopThreeRowsCounting
end Papers.arxiv_2609_38493
