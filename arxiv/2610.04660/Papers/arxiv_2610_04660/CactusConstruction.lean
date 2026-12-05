module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.Defs
public import PaperLib.Combinatorics.CactusGraph.Attach

/-!
# Recursive Rooted Cactus Construction

Quotient-free recursive definition of the Chvátal–Thomassen / Kwok–Liu–West rooted cactus `B_r`,
together with its canonical left, right, and central-cycle embeddings, cactus proof, connectedness,
explicit strong orientation, and `2`-edge-connectivity.

## Main declarations

- `Papers.arxiv_2610_04660.BVertOther`, `Papers.arxiv_2610_04660.BVert`: vertex types of `B_r`
  with `none` as the root `z_r`.
- `Papers.arxiv_2610_04660.aSeq`: the sequence `a_r = r * (r + 1)`.
- `Papers.arxiv_2610_04660.cactusBlock`: the recursive rooted cactus `B_r`.
- `Papers.arxiv_2610_04660.cactusLeftEmb`, `Papers.arxiv_2610_04660.cactusRightEmb`,
  `Papers.arxiv_2610_04660.cactusCycEmb`: canonical graph embeddings of the two `B_r` branches
  and the central `(2r+3)`-cycle into `B_{r+1}`.
- `Papers.arxiv_2610_04660.cactusBlock_isCactus`,
  `Papers.arxiv_2610_04660.cactusBlock_connected`,
  `Papers.arxiv_2610_04660.cactusBlock_exists_strong_orientation`,
  `Papers.arxiv_2610_04660.cactusBlock_isEdgeConnected_two`: structural and orientability
  properties of `B_r`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:lower}`, definition of $B_r$ and $a_r$,
`new4__2_.tex:525-533`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Relation

section CactusBlockConstruction

/-! ### Recursive Rooted Cactus `B_r` -/

/-- Non-root vertices of the recursive rooted cactus `B_r`. -/
@[expose] def BVertOther : ℕ → Type
  | 0 => Empty
  | r + 1 => Fin (2 * r + 2) ⊕ BVertOther r ⊕ BVertOther r

/-- Vertex type of `B_r`, with `none` representing the root `z_r`. -/
abbrev BVert (r : ℕ) : Type := Option (BVertOther r)

/-- Fintype instance for `BVertOther r`. -/
instance instFintypeBVertOther : (r : ℕ) → Fintype (BVertOther r)
  | 0 => inferInstanceAs (Fintype Empty)
  | r + 1 =>
    let _ : Fintype (BVertOther r) := instFintypeBVertOther r
    inferInstanceAs (Fintype (Fin (2 * r + 2) ⊕ BVertOther r ⊕ BVertOther r))

/-- Decidable equality instance for `BVertOther r`. -/
instance instDecidableEqBVertOther : (r : ℕ) → DecidableEq (BVertOther r)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | r + 1 =>
    let _ : DecidableEq (BVertOther r) := instDecidableEqBVertOther r
    inferInstanceAs (DecidableEq (Fin (2 * r + 2) ⊕ BVertOther r ⊕ BVertOther r))

/-- Every vertex of `B_0` equals the root `none`. -/
theorem bvert_zero_eq_none (x : BVert 0) : x = none :=
  match x with
  | none => rfl
  | some e => Empty.elim e

/-- The quadratic sequence `a_r = r * (r + 1)`. -/
def aSeq (r : ℕ) : ℕ := r * (r + 1)

/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (r : ℕ) : aSeq r = r * (r + 1) := by rw [aSeq]

/-- Base value `a_0 = 0`. -/
@[simp] theorem aSeq_zero : aSeq 0 = 0 := by rw [aSeq_def]

/-- Recurrence `a_{r+1} = a_r + 2 * (r + 1)`. -/
@[simp] theorem aSeq_succ (r : ℕ) : aSeq (r + 1) = aSeq r + 2 * (r + 1) := by
  simp only [aSeq_def]; ring

private def cactusBlockAdj : ∀ (r : ℕ), BVert r → BVert r → Prop
  | 0, _, _ => False
  | r + 1, none, some (.inl k) => k = 0 ∨ k = Fin.last (2 * r + 1)
  | r + 1, some (.inl k), none => k = 0 ∨ k = Fin.last (2 * r + 1)
  | r + 1, some (.inl j), some (.inl k) => (pathGraph (2 * r + 2)).Adj j k
  | r + 1, some (.inl k), some (.inr (.inl y)) => k = 0 ∧ cactusBlockAdj r none (some y)
  | r + 1, some (.inr (.inl x)), some (.inl k) => k = 0 ∧ cactusBlockAdj r none (some x)
  | r + 1, some (.inr (.inl x)), some (.inr (.inl y)) => cactusBlockAdj r (some x) (some y)
  | r + 1, some (.inl k), some (.inr (.inr y)) =>
      k = Fin.last (2 * r + 1) ∧ cactusBlockAdj r none (some y)
  | r + 1, some (.inr (.inr x)), some (.inl k) =>
      k = Fin.last (2 * r + 1) ∧ cactusBlockAdj r none (some x)
  | r + 1, some (.inr (.inr x)), some (.inr (.inr y)) => cactusBlockAdj r (some x) (some y)
  | _ + 1, _, _ => False

private lemma cactusBlockAdj_symm :
    ∀ (r : ℕ) {u v : BVert r}, cactusBlockAdj r u v → cactusBlockAdj r v u
  | 0, _, _, h => False.elim h
  | _ + 1, none, some (.inl _), h | _ + 1, some (.inl _), none, h => h
  | _ + 1, some (.inl _), some (.inl _), h => h.symm
  | _ + 1, some (.inl _), some (.inr (.inl _)), h
  | _ + 1, some (.inr (.inl _)), some (.inl _), h => h
  | r + 1, some (.inr (.inl _)), some (.inr (.inl _)), h => cactusBlockAdj_symm r h
  | _ + 1, some (.inl _), some (.inr (.inr _)), h
  | _ + 1, some (.inr (.inr _)), some (.inl _), h => h
  | r + 1, some (.inr (.inr _)), some (.inr (.inr _)), h => cactusBlockAdj_symm r h
  | _ + 1, none, none, h | _ + 1, none, some (.inr (.inl _)), h
  | _ + 1, none, some (.inr (.inr _)), h | _ + 1, some (.inr (.inl _)), none, h
  | _ + 1, some (.inr (.inr _)), none, h | _ + 1, some (.inr (.inl _)), some (.inr (.inr _)), h
  | _ + 1, some (.inr (.inr _)), some (.inr (.inl _)), h => False.elim h

private lemma cactusBlockAdj_loopless :
    ∀ (r : ℕ) (u : BVert r), ¬ cactusBlockAdj r u u
  | 0, _ => fun h ↦ h
  | _ + 1, none => fun h ↦ h
  | r + 1, some (.inl j) => (pathGraph (2 * r + 2)).loopless.irrefl j
  | r + 1, some (.inr (.inl x)) => cactusBlockAdj_loopless r (some x)
  | r + 1, some (.inr (.inr x)) => cactusBlockAdj_loopless r (some x)

/-- The recursive rooted cactus graph `B_r` on `BVert r` (`B_0` is a single root; `B_{r+1}`
attaches two copies of `B_r` to the two neighbors of the root on a `(2r+3)`-cycle). -/
def cactusBlock : (r : ℕ) → SimpleGraph (BVert r)
  | 0 => ⊥
  | r + 1 =>
    { Adj := cactusBlockAdj (r + 1)
      symm := ⟨fun _ _ h ↦ cactusBlockAdj_symm (r + 1) h⟩
      loopless := ⟨fun _ h ↦ cactusBlockAdj_loopless (r + 1) _ h⟩ }

/-- `cactusBlock 0` is the empty graph on the singleton `BVert 0`. -/
@[simp] theorem cactusBlock_zero : cactusBlock 0 = ⊥ := by rw [cactusBlock]

private lemma cactusBlock_adj_eq_cactusBlockAdj :
    ∀ (r : ℕ) (u v : BVert r), (cactusBlock r).Adj u v ↔ cactusBlockAdj r u v
  | 0, _, _ => by simp [cactusBlock, cactusBlockAdj]
  | _ + 1, _, _ => by rw [cactusBlock]

/-- Adjacency between `none` and `none` in `cactusBlock (r + 1)` is false. -/
theorem cactusBlock_adj_none_none (r : ℕ) : ¬ (cactusBlock (r + 1)).Adj none none := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; exact id

/-- Adjacency between `none` and `some (.inl k)` in `cactusBlock (r + 1)`. -/
@[simp] theorem cactusBlock_adj_none_inl (r : ℕ) (k : Fin (2 * r + 2)) :
    (cactusBlock (r + 1)).Adj none (some (.inl k)) ↔ k = 0 ∨ k = Fin.last (2 * r + 1) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between `some (.inl k)` and `none` in `cactusBlock (r + 1)`. -/
@[simp] theorem cactusBlock_adj_inl_none (r : ℕ) (k : Fin (2 * r + 2)) :
    (cactusBlock (r + 1)).Adj (some (.inl k)) none ↔ k = 0 ∨ k = Fin.last (2 * r + 1) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between cycle vertices in `cactusBlock (r + 1)`. -/
@[simp] theorem cactusBlock_adj_inl_inl (r : ℕ) (j k : Fin (2 * r + 2)) :
    (cactusBlock (r + 1)).Adj (some (.inl j)) (some (.inl k)) ↔
      (pathGraph (2 * r + 2)).Adj j k := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between `none` and `some (.inr y)` in `cactusBlock (r + 1)` is false. -/
@[simp] theorem cactusBlock_adj_none_inr (r : ℕ) (y : BVertOther r ⊕ BVertOther r) :
    ¬ (cactusBlock (r + 1)).Adj none (some (.inr y)) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; rcases y with y | y <;> exact id

/-- Adjacency between `some (.inr x)` and `none` in `cactusBlock (r + 1)` is false. -/
@[simp] theorem cactusBlock_adj_inr_none (r : ℕ) (x : BVertOther r ⊕ BVertOther r) :
    ¬ (cactusBlock (r + 1)).Adj (some (.inr x)) none := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; rcases x with x | x <;> exact id

/-- Adjacency between `some (.inl k)` and left-copy non-root `some (.inr (.inl y))`. -/
@[simp] theorem cactusBlock_adj_inl_inr_inl (r : ℕ) (k : Fin (2 * r + 2)) (y : BVertOther r) :
    (cactusBlock (r + 1)).Adj (some (.inl k)) (some (.inr (.inl y))) ↔
      k = 0 ∧ (cactusBlock r).Adj none (some y) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between left-copy non-root `some (.inr (.inl x))` and `some (.inl k)`. -/
@[simp] theorem cactusBlock_adj_inr_inl_inl (r : ℕ) (x : BVertOther r) (k : Fin (2 * r + 2)) :
    (cactusBlock (r + 1)).Adj (some (.inr (.inl x))) (some (.inl k)) ↔
      k = 0 ∧ (cactusBlock r).Adj none (some x) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency within left-copy non-root vertices in `cactusBlock (r + 1)`. -/
@[simp] theorem cactusBlock_adj_inr_inl_inr_inl (r : ℕ) (x y : BVertOther r) :
    (cactusBlock (r + 1)).Adj (some (.inr (.inl x))) (some (.inr (.inl y))) ↔
      (cactusBlock r).Adj (some x) (some y) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between `some (.inl k)` and right-copy non-root `some (.inr (.inr y))`. -/
@[simp] theorem cactusBlock_adj_inl_inr_inr (r : ℕ) (k : Fin (2 * r + 2)) (y : BVertOther r) :
    (cactusBlock (r + 1)).Adj (some (.inl k)) (some (.inr (.inr y))) ↔
      k = Fin.last (2 * r + 1) ∧ (cactusBlock r).Adj none (some y) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency between right-copy non-root `some (.inr (.inr x))` and `some (.inl k)`. -/
@[simp] theorem cactusBlock_adj_inr_inr_inl (r : ℕ) (x : BVertOther r) (k : Fin (2 * r + 2)) :
    (cactusBlock (r + 1)).Adj (some (.inr (.inr x))) (some (.inl k)) ↔
      k = Fin.last (2 * r + 1) ∧ (cactusBlock r).Adj none (some x) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Adjacency within right-copy non-root vertices in `cactusBlock (r + 1)`. -/
@[simp] theorem cactusBlock_adj_inr_inr_inr_inr (r : ℕ) (x y : BVertOther r) :
    (cactusBlock (r + 1)).Adj (some (.inr (.inr x))) (some (.inr (.inr y))) ↔
      (cactusBlock r).Adj (some x) (some y) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj, cactusBlock_adj_eq_cactusBlockAdj]; rfl

/-- Left-copy and right-copy non-root vertices are non-adjacent. -/
@[simp] theorem cactusBlock_adj_inr_inl_inr_inr (r : ℕ) (x y : BVertOther r) :
    ¬ (cactusBlock (r + 1)).Adj (some (.inr (.inl x))) (some (.inr (.inr y))) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; exact id

/-- Right-copy and left-copy non-root vertices are non-adjacent. -/
@[simp] theorem cactusBlock_adj_inr_inr_inr_inl (r : ℕ) (x y : BVertOther r) :
    ¬ (cactusBlock (r + 1)).Adj (some (.inr (.inr x))) (some (.inr (.inl y))) := by
  rw [cactusBlock_adj_eq_cactusBlockAdj]; exact id

/-! #### Canonical Left, Right, and Cycle Embeddings -/

/-- Canonical embedding of the left `B_r` copy into `B_{r+1}` rooted at `some (.inl 0)`. -/
def cactusLeftEmb (r : ℕ) : cactusBlock r ↪g cactusBlock (r + 1) where
  toFun u := Option.casesOn u (some (.inl 0)) (fun x ↦ some (.inr (.inl x)))
  inj' := by rintro (_ | x) (_ | y) h <;> cases h <;> rfl
  map_rel_iff' {u v} := by
    rcases u with _ | x <;> rcases v with _ | y
    · change (cactusBlock (r + 1)).Adj (some (.inl 0)) (some (.inl 0)) ↔
        (cactusBlock r).Adj none none
      rw [cactusBlock_adj_inl_inl]
      exact ⟨fun h ↦ absurd h ((pathGraph (2 * r + 2)).loopless.irrefl 0),
        fun h ↦ absurd h ((cactusBlock r).loopless.irrefl none)⟩
    · change (cactusBlock (r + 1)).Adj (some (.inl 0)) (some (.inr (.inl y))) ↔
        (cactusBlock r).Adj none (some y)
      rw [cactusBlock_adj_inl_inr_inl]
      exact and_iff_right rfl
    · change (cactusBlock (r + 1)).Adj (some (.inr (.inl x))) (some (.inl 0)) ↔
        (cactusBlock r).Adj (some x) none
      rw [cactusBlock_adj_inr_inl_inl]
      exact (and_iff_right rfl).trans (@SimpleGraph.adj_comm _ (cactusBlock r) none (some x))
    · change (cactusBlock (r + 1)).Adj (some (.inr (.inl x))) (some (.inr (.inl y))) ↔
        (cactusBlock r).Adj (some x) (some y)
      exact cactusBlock_adj_inr_inl_inr_inl r x y

/-- Value of `cactusLeftEmb r` at `none`. -/
@[simp] theorem cactusLeftEmb_apply_none (r : ℕ) : cactusLeftEmb r none = some (.inl 0) := by
  rw [cactusLeftEmb]; rfl

/-- Value of `cactusLeftEmb r` at `some x`. -/
@[simp] theorem cactusLeftEmb_apply_some (r : ℕ) (x : BVertOther r) :
    cactusLeftEmb r (some x) = some (.inr (.inl x)) := by
  rw [cactusLeftEmb]; rfl

/-- `none : BVert (r + 1)` does not lie in the image of `cactusLeftEmb r`. -/
theorem none_notMem_range_cactusLeftEmb (r : ℕ) :
    (none : BVert (r + 1)) ∉ Set.range (cactusLeftEmb r) := by
  rintro ⟨_ | x, h⟩ <;> simp at h

/-- `some (.inl 0)` is the unique boundary vertex of `Set.range (cactusLeftEmb r)`. -/
theorem cactusLeftEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (cactusLeftEmb r), ∀ w ∉ Set.range (cactusLeftEmb r),
      (cactusBlock (r + 1)).Adj u w → u = cactusLeftEmb r none := by
  rintro u ⟨_ | x, rfl⟩ w hw hadj
  · rfl
  · exfalso; rcases w with _ | (k | (y | y))
    · exact cactusBlock_adj_inr_none r (.inl x) hadj
    · simp only [cactusLeftEmb_apply_some, cactusBlock_adj_inr_inl_inl] at hadj
      rw [hadj.1] at hw; exact hw ⟨none, by simp⟩
    · exact hw ⟨some y, by simp⟩
    · exact cactusBlock_adj_inr_inl_inr_inr r x y hadj

/-- Canonical embedding of the right `B_r` copy into `B_{r+1}` rooted at
`some (.inl (Fin.last (2 * r + 1)))`. -/
def cactusRightEmb (r : ℕ) : cactusBlock r ↪g cactusBlock (r + 1) where
  toFun u := Option.casesOn u (some (.inl (Fin.last (2 * r + 1)))) (fun x ↦ some (.inr (.inr x)))
  inj' := by rintro (_ | x) (_ | y) h <;> cases h <;> rfl
  map_rel_iff' {u v} := by
    rcases u with _ | x <;> rcases v with _ | y
    · change (cactusBlock (r + 1)).Adj (some (.inl (Fin.last (2 * r + 1))))
          (some (.inl (Fin.last (2 * r + 1)))) ↔
        (cactusBlock r).Adj none none
      rw [cactusBlock_adj_inl_inl]
      exact ⟨fun h ↦ absurd h ((pathGraph (2 * r + 2)).loopless.irrefl _),
        fun h ↦ absurd h ((cactusBlock r).loopless.irrefl none)⟩
    · change (cactusBlock (r + 1)).Adj (some (.inl (Fin.last (2 * r + 1))))
          (some (.inr (.inr y))) ↔
        (cactusBlock r).Adj none (some y)
      rw [cactusBlock_adj_inl_inr_inr]
      exact and_iff_right rfl
    · change (cactusBlock (r + 1)).Adj (some (.inr (.inr x)))
          (some (.inl (Fin.last (2 * r + 1)))) ↔
        (cactusBlock r).Adj (some x) none
      rw [cactusBlock_adj_inr_inr_inl]
      exact (and_iff_right rfl).trans (@SimpleGraph.adj_comm _ (cactusBlock r) none (some x))
    · change (cactusBlock (r + 1)).Adj (some (.inr (.inr x))) (some (.inr (.inr y))) ↔
        (cactusBlock r).Adj (some x) (some y)
      exact cactusBlock_adj_inr_inr_inr_inr r x y

/-- Value of `cactusRightEmb r` at `none`. -/
@[simp] theorem cactusRightEmb_apply_none (r : ℕ) :
    cactusRightEmb r none = some (.inl (Fin.last (2 * r + 1))) := by
  rw [cactusRightEmb]; rfl

/-- Value of `cactusRightEmb r` at `some x`. -/
@[simp] theorem cactusRightEmb_apply_some (r : ℕ) (x : BVertOther r) :
    cactusRightEmb r (some x) = some (.inr (.inr x)) := by
  rw [cactusRightEmb]; rfl

/-- `none : BVert (r + 1)` does not lie in the image of `cactusRightEmb r`. -/
theorem none_notMem_range_cactusRightEmb (r : ℕ) :
    (none : BVert (r + 1)) ∉ Set.range (cactusRightEmb r) := by
  rintro ⟨_ | x, h⟩ <;> simp at h

/-- `some (.inl (Fin.last (2 * r + 1)))` is the boundary of `Set.range (cactusRightEmb r)`. -/
theorem cactusRightEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (cactusRightEmb r), ∀ w ∉ Set.range (cactusRightEmb r),
      (cactusBlock (r + 1)).Adj u w → u = cactusRightEmb r none := by
  rintro u ⟨_ | x, rfl⟩ w hw hadj
  · rfl
  · exfalso; rcases w with _ | (k | (y | y))
    · exact cactusBlock_adj_inr_none r (.inr x) hadj
    · simp only [cactusRightEmb_apply_some, cactusBlock_adj_inr_inr_inl] at hadj
      rw [hadj.1] at hw; exact hw ⟨none, by simp⟩
    · exact cactusBlock_adj_inr_inr_inr_inl r x y hadj
    · exact hw ⟨some y, by simp⟩

/-- Adjacency between `0` and `Fin.succ j` in `cycleGraph (2 * r + 3)`. -/
theorem cycleGraph_adj_zero_succ (r : ℕ) (j : Fin (2 * r + 2)) :
    (cycleGraph (2 * r + 3)).Adj 0 (Fin.succ j) ↔ j = 0 ∨ j = Fin.last (2 * r + 1) := by
  have hmod1 : (1 : Fin (2 * r + 3)).val = 1 := Fin.val_one _
  have h1 : (Fin.succ j - 0 : Fin (2 * r + 3)) = 1 ↔ j = 0 := by
    rw [sub_zero, Fin.ext_iff, Fin.ext_iff (a := j), Fin.val_succ, Fin.val_zero, hmod1]; omega
  have h2 : (0 - Fin.succ j : Fin (2 * r + 3)) = 1 ↔ j = Fin.last (2 * r + 1) := by
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.ext_iff (a := j), Fin.val_zero, Fin.val_add,
      Fin.val_succ, hmod1, Fin.val_last]
    have hj := j.isLt
    by_cases hjmax : j.val = 2 * r + 1
    · rw [hjmax, show 1 + (2 * r + 1 + 1) = 2 * r + 3 by omega, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 + (j.val + 1) < 2 * r + 2 + 1)]; omega
  rw [show (cycleGraph (2 * r + 3)).Adj 0 (Fin.succ j) ↔
      (0 - Fin.succ j : Fin (2 * r + 3)) = 1 ∨ (Fin.succ j - 0 : Fin (2 * r + 3)) = 1 from
    cycleGraph_adj, h1, h2, or_comm]

private lemma cycleGraph_adj_succ_succ (r : ℕ) (i j : Fin (2 * r + 2)) :
    (cycleGraph (2 * r + 3)).Adj (Fin.succ i) (Fin.succ j) ↔
      (pathGraph (2 * r + 2)).Adj i j := by
  have hmod1 : (1 : Fin (2 * r + 3)).val = 1 := Fin.val_one _
  have hstep : ∀ a b : Fin (2 * r + 2),
      (Fin.succ b - Fin.succ a : Fin (2 * r + 3)) = 1 ↔ a.val + 1 = b.val := fun a b ↦ by
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_succ, Fin.val_succ, hmod1]
    have ha := a.isLt; have hb := b.isLt
    by_cases hamax : a.val = 2 * r + 1
    · rw [hamax, show 1 + (2 * r + 1 + 1) = 2 * r + 3 by omega, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 + (a.val + 1) < 2 * r + 2 + 1)]; omega
  rw [show (cycleGraph (2 * r + 3)).Adj (Fin.succ i) (Fin.succ j) ↔
      (Fin.succ i - Fin.succ j : Fin (2 * r + 3)) = 1 ∨
        (Fin.succ j - Fin.succ i : Fin (2 * r + 3)) = 1 from cycleGraph_adj,
    hstep j i, hstep i j, pathGraph_adj, or_comm]

/-- Canonical embedding of the central `(2r+3)`-cycle into `cactusBlock (r + 1)`. -/
def cactusCycEmb (r : ℕ) : cycleGraph (2 * r + 3) ↪g cactusBlock (r + 1) where
  toFun := Fin.cases (motive := fun _ ↦ BVert (r + 1)) none (fun k ↦ some (.inl k))
  inj' := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_zero, Fin.cases_succ] at hab; cases hab
    | succ i =>
      cases b using Fin.cases with
      | zero => simp only [Fin.cases_succ, Fin.cases_zero] at hab; cases hab
      | succ j =>
        simp only [Fin.cases_succ] at hab
        cases hab
        rfl
  map_rel_iff' {a b} := by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        change (cactusBlock (r + 1)).Adj none none ↔ (cycleGraph (2 * r + 3)).Adj 0 0
        exact ⟨fun h ↦ absurd h (cactusBlock_adj_none_none r),
          fun h ↦ absurd h ((cycleGraph (2 * r + 3)).loopless.irrefl 0)⟩
      | succ j =>
        change (cactusBlock (r + 1)).Adj none (some (.inl j)) ↔
          (cycleGraph (2 * r + 3)).Adj 0 (Fin.succ j)
        rw [cactusBlock_adj_none_inl]
        exact (cycleGraph_adj_zero_succ r j).symm
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        change (cactusBlock (r + 1)).Adj (some (.inl i)) none ↔
          (cycleGraph (2 * r + 3)).Adj (Fin.succ i) 0
        rw [cactusBlock_adj_inl_none, SimpleGraph.adj_comm (G := cycleGraph (2 * r + 3))]
        exact (cycleGraph_adj_zero_succ r i).symm
      | succ j =>
        change (cactusBlock (r + 1)).Adj (some (.inl i)) (some (.inl j)) ↔
          (cycleGraph (2 * r + 3)).Adj (Fin.succ i) (Fin.succ j)
        rw [cactusBlock_adj_inl_inl]
        exact (cycleGraph_adj_succ_succ r i j).symm

/-- Value of `cactusCycEmb r` at `0`. -/
@[simp] theorem cactusCycEmb_apply_zero (r : ℕ) : cactusCycEmb r 0 = none := by
  rw [cactusCycEmb]; rfl

/-- Value of `cactusCycEmb r` at `Fin.succ k`. -/
@[simp] theorem cactusCycEmb_apply_succ (r : ℕ) (k : Fin (2 * r + 2)) :
    cactusCycEmb r (Fin.succ k) = some (.inl k) := by
  rw [cactusCycEmb]; rfl

/-- Value of `cactusCycEmb r` at `1`. -/
theorem cactusCycEmb_apply_one (r : ℕ) : cactusCycEmb r 1 = some (.inl 0) := by
  have h1 : (1 : Fin (2 * r + 3)) = Fin.succ 0 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * r + 3)]
  rw [h1, cactusCycEmb_apply_succ]

/-- Value of `cactusCycEmb r` at `Fin.last (2 * r + 2)`. -/
theorem cactusCycEmb_apply_last (r : ℕ) :
    cactusCycEmb r (Fin.last (2 * r + 2)) = some (.inl (Fin.last (2 * r + 1))) := by
  rw [← Fin.succ_last, cactusCycEmb_apply_succ]

/-- Vertices of `B_{r+1}` outside the non-root vertices of the left `B_r` copy. -/
def cactusNonLeftSet (r : ℕ) : Set (BVert (r + 1)) :=
  {v | ∀ x : BVertOther r, v ≠ some (.inr (.inl x))}

/-- Definitional unfolding of `cactusNonLeftSet`. -/
theorem cactusNonLeftSet_def (r : ℕ) :
    cactusNonLeftSet r = {v | ∀ x : BVertOther r, v ≠ some (.inr (.inl x))} := by
  rw [cactusNonLeftSet]

/-- Membership characterization for `cactusNonLeftSet`. -/
@[simp, grind =]
theorem mem_cactusNonLeftSet_iff {r : ℕ} {v : BVert (r + 1)} :
    v ∈ cactusNonLeftSet r ↔ ∀ x : BVertOther r, v ≠ some (.inr (.inl x)) := by
  rw [cactusNonLeftSet_def]; rfl

/-- `cactusCycEmb r 1` belongs to `cactusNonLeftSet r`. -/
theorem cactusCycEmb_one_mem_cactusNonLeftSet (r : ℕ) :
    cactusCycEmb r 1 ∈ cactusNonLeftSet r := by
  rw [cactusCycEmb_apply_one, mem_cactusNonLeftSet_iff]
  intro _ h; cases h

/-- Vertices of `B_{r+1}` outside the non-root vertices of the right `B_r` copy. -/
def cactusNonRightSet (r : ℕ) : Set (BVert (r + 1)) :=
  {v | ∀ x : BVertOther r, v ≠ some (.inr (.inr x))}

/-- Definitional unfolding of `cactusNonRightSet`. -/
theorem cactusNonRightSet_def (r : ℕ) :
    cactusNonRightSet r = {v | ∀ x : BVertOther r, v ≠ some (.inr (.inr x))} := by
  rw [cactusNonRightSet]

/-- Membership characterization for `cactusNonRightSet`. -/
@[simp, grind =]
theorem mem_cactusNonRightSet_iff {r : ℕ} {v : BVert (r + 1)} :
    v ∈ cactusNonRightSet r ↔ ∀ x : BVertOther r, v ≠ some (.inr (.inr x)) := by
  rw [cactusNonRightSet_def]; rfl

/-- The central cycle image equals `cactusNonLeftSet r ∩ cactusNonRightSet r`. -/
theorem range_cactusCycEmb_eq_inter (r : ℕ) :
    Set.range (cactusCycEmb r) = cactusNonLeftSet r ∩ cactusNonRightSet r := by
  ext v
  simp only [Set.mem_range, Set.mem_inter_iff, cactusNonLeftSet, cactusNonRightSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl⟩
    cases a using Fin.cases with
    | zero =>
      rw [cactusCycEmb_apply_zero]
      constructor <;> · intro _ h; cases h
    | succ k =>
      rw [cactusCycEmb_apply_succ]
      constructor <;> · intro _ h; cases h
  · rintro ⟨hL, hR⟩
    rcases v with _ | (k | (x | x))
    · exact ⟨0, cactusCycEmb_apply_zero r⟩
    · exact ⟨Fin.succ k, cactusCycEmb_apply_succ r k⟩
    · exact (hL x rfl).elim
    · exact (hR x rfl).elim

/-- `cactusCycEmb r 1` is the unique boundary vertex of `cactusNonLeftSet r`. -/
theorem cactusNonLeftSet_boundary (r : ℕ) :
    ∀ u ∈ cactusNonLeftSet r, ∀ w ∉ cactusNonLeftSet r,
      (cactusBlock (r + 1)).Adj u w → u = cactusCycEmb r 1 := by
  intro u hu w hw hadj
  simp only [cactusNonLeftSet, Set.mem_ofPred_eq, not_forall, not_not] at hu hw
  obtain ⟨y, rfl⟩ := hw
  rcases u with _ | (k | (x | x))
  · exact (cactusBlock_adj_none_inr r (.inl y) hadj).elim
  · simp only [cactusBlock_adj_inl_inr_inl] at hadj; rw [hadj.1, cactusCycEmb_apply_one]
  · exact (hu x rfl).elim
  · exact (cactusBlock_adj_inr_inr_inr_inl r x y hadj).elim

/-- `cactusCycEmb r (Fin.last (2 * r + 2))` is the unique boundary of `cactusNonRightSet r`. -/
theorem cactusNonRightSet_boundary (r : ℕ) :
    ∀ u ∈ cactusNonRightSet r, ∀ w ∉ cactusNonRightSet r,
      (cactusBlock (r + 1)).Adj u w → u = cactusCycEmb r (Fin.last (2 * r + 2)) := by
  intro u hu w hw hadj
  simp only [cactusNonRightSet, Set.mem_ofPred_eq, not_forall, not_not] at hu hw
  obtain ⟨y, rfl⟩ := hw
  rcases u with _ | (k | (x | x))
  · exact (cactusBlock_adj_none_inr r (.inr y) hadj).elim
  · simp only [cactusBlock_adj_inl_inr_inr] at hadj; rw [hadj.1, cactusCycEmb_apply_last]
  · exact (cactusBlock_adj_inr_inl_inr_inr r x y hadj).elim
  · exact (hu x rfl).elim

/-! #### Cactus Structure, Connectedness, Strong Orientation, and Bridgelessness -/

private def cactusOtherGraph (r : ℕ) : SimpleGraph (BVertOther r) :=
  (cactusBlock r).comap some

private def cactusAttachNbr (r : ℕ) : Set (BVertOther r) :=
  {x | (cactusBlock r).Adj none (some x)}

private def attachBlockIso (r : ℕ) :
    attachGraph (⊥ : SimpleGraph Unit) () (cactusAttachNbr r) (cactusOtherGraph r) ≃g
      cactusBlock r where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun | none => Sum.inl () | some x => Sum.inr x
  left_inv x := by rcases x with ⟨⟩ | x <;> rfl
  right_inv x := by rcases x with _ | x <;> rfl
  map_rel_iff' {a b} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases a with ⟨⟩ | x <;> rcases b with ⟨⟩ | y
    · simp only [Sum.elim_inl, attachGraph_adj_inl_inl, SimpleGraph.bot_adj]
      exact iff_false_intro ((cactusBlock r).loopless.irrefl none)
    · simp only [Sum.elim_inl, Sum.elim_inr, attachGraph_adj_inl_inr, true_and,
        cactusAttachNbr, Set.mem_ofPred_eq]
    · simp only [Sum.elim_inr, Sum.elim_inl, attachGraph_adj_inr_inl, true_and,
        cactusAttachNbr, Set.mem_ofPred_eq]
      exact @SimpleGraph.adj_comm _ (cactusBlock r) (some x) none
    · simp only [Sum.elim_inr, attachGraph_adj_inr_inr, cactusOtherGraph, SimpleGraph.comap_adj]

private def cactusStepIso (r : ℕ) :
    attachGraph (attachGraph (cycleGraph (2 * r + 3)) (1 : Fin (2 * r + 3))
        (cactusAttachNbr r) (cactusOtherGraph r))
      (Sum.inl (Fin.last (2 * r + 2))) (cactusAttachNbr r) (cactusOtherGraph r) ≃g
      cactusBlock (r + 1) where
  toFun := Sum.elim
    (Sum.elim (Fin.cases (motive := fun _ ↦ BVert (r + 1)) none (fun k ↦ some (.inl k)))
      (fun x ↦ some (.inr (.inl x))))
    (fun y ↦ some (.inr (.inr y)))
  invFun
    | none => .inl (.inl 0)
    | some (.inl k) => .inl (.inl (Fin.succ k))
    | some (.inr (.inl x)) => .inl (.inr x)
    | some (.inr (.inr y)) => .inr y
  left_inv := by
    rintro ((k | x) | y)
    · cases k using Fin.cases <;> rfl
    · rfl
    · rfl
  right_inv := by rintro (_ | (k | (x | y))) <;> rfl
  map_rel_iff' {a b} := by
    have h1_iff : ∀ k : Fin (2 * r + 2), Fin.succ k = (1 : Fin (2 * r + 3)) ↔ k = 0 := fun k ↦ by
      rw [Fin.ext_iff, Fin.ext_iff (a := k), Fin.val_succ, Fin.val_zero, Fin.val_one]; omega
    have hlast_iff : ∀ k : Fin (2 * r + 2),
        Fin.succ k = Fin.last (2 * r + 2) ↔ k = Fin.last (2 * r + 1) := fun k ↦ by
      rw [Fin.ext_iff, Fin.ext_iff (a := k), Fin.val_succ, Fin.val_last, Fin.val_last]; omega
    have h01 : (0 : Fin (2 * r + 3)) ≠ 1 := by simp
    have h0L : (0 : Fin (2 * r + 3)) ≠ Fin.last (2 * r + 2) := by simp
    dsimp only [Equiv.coe_fn_mk]
    rcases a with (k₁ | x₁) | y₁ <;> rcases b with (k₂ | x₂) | y₂
    · cases k₁ using Fin.cases <;> cases k₂ using Fin.cases
      · simp
      · simp only [Sum.elim_inl, Fin.cases_zero, Fin.cases_succ, cactusBlock_adj_none_inl,
          attachGraph_adj_inl_inl]
        exact (cycleGraph_adj_zero_succ r _).symm
      · simp only [Sum.elim_inl, Fin.cases_succ, Fin.cases_zero, cactusBlock_adj_inl_none,
          attachGraph_adj_inl_inl]
        rw [SimpleGraph.adj_comm (G := cycleGraph (2 * r + 3))]
        exact (cycleGraph_adj_zero_succ r _).symm
      · simp only [Sum.elim_inl, Fin.cases_succ, cactusBlock_adj_inl_inl,
          attachGraph_adj_inl_inl]
        exact (cycleGraph_adj_succ_succ r _ _).symm
    · cases k₁ using Fin.cases
      · simp [h01]
      · simp [h1_iff, cactusAttachNbr]
    · cases k₁ using Fin.cases
      · simp [h0L]
      · simp [hlast_iff, cactusAttachNbr]
    · cases k₂ using Fin.cases
      · simp [h01]
      · simp [h1_iff, cactusAttachNbr]
    · simp [cactusOtherGraph]
    · simp
    · cases k₂ using Fin.cases
      · simp [h0L]
      · simp [hlast_iff, cactusAttachNbr]
    · simp
    · simp [cactusOtherGraph]

/-- Every `cactusBlock r` is a cactus graph. -/
theorem cactusBlock_isCactus (r : ℕ) : (cactusBlock r).IsCactus := by
  induction r with
  | zero =>
    have : Subsingleton (BVert 0) :=
      ⟨fun a b ↦ (bvert_zero_eq_none a).trans (bvert_zero_eq_none b).symm⟩
    exact ⟨Connected.mk fun u v ↦ by rw [Subsingleton.elim u v],
      fun _ _ ↦ Or.inl Set.subsingleton_of_subsingleton⟩
  | succ r ih =>
    let G₀ := cycleGraph (2 * r + 3)
    let G₁ := attachGraph G₀ (1 : Fin (2 * r + 3)) (cactusAttachNbr r) (cactusOtherGraph r)
    let G₂ := attachGraph G₁ (Sum.inl (Fin.last (2 * r + 2)))
      (cactusAttachNbr r) (cactusOtherGraph r)
    have hK₁ : (G₁.induce (attachRightSet (1 : Fin (2 * r + 3)) (BVertOther r))).IsCactus :=
      (SimpleGraph.Iso.isCactus_iff
        ((attachRightIso G₀ 1 (cactusAttachNbr r) (cactusOtherGraph r)).symm.trans
          (attachBlockIso r))).mp ih
    have hG₁ : G₁.IsCactus := (isCactus_cycleGraph (by omega)).attachGraph hK₁
    have hK₂ :
        (G₂.induce (attachRightSet (Sum.inl (Fin.last (2 * r + 2))) (BVertOther r))).IsCactus :=
      (SimpleGraph.Iso.isCactus_iff
        ((attachRightIso G₁ (Sum.inl (Fin.last (2 * r + 2))) (cactusAttachNbr r)
          (cactusOtherGraph r)).symm.trans (attachBlockIso r))).mp ih
    exact (SimpleGraph.Iso.isCactus_iff (cactusStepIso r)).mpr (hG₁.attachGraph hK₂)

/-- Every `cactusBlock r` is connected. -/
theorem cactusBlock_connected (r : ℕ) : (cactusBlock r).Connected :=
  (cactusBlock_isCactus r).1

private def stepStrongOrientation (r : ℕ) (D₀ : Digraph (BVert r)) :
    Digraph (BVert (r + 1)) where
  Adj u v :=
    match u, v with
    | none, some (.inl k) => k = 0
    | some (.inl k), none => k = Fin.last (2 * r + 1)
    | some (.inl j), some (.inl k) => j.val + 1 = k.val
    | some (.inl k), some (.inr (.inl y)) => k = 0 ∧ D₀.Adj none (some y)
    | some (.inr (.inl x)), some (.inl k) => k = 0 ∧ D₀.Adj (some x) none
    | some (.inr (.inl x)), some (.inr (.inl y)) => D₀.Adj (some x) (some y)
    | some (.inl k), some (.inr (.inr y)) =>
        k = Fin.last (2 * r + 1) ∧ D₀.Adj none (some y)
    | some (.inr (.inr x)), some (.inl k) =>
        k = Fin.last (2 * r + 1) ∧ D₀.Adj (some x) none
    | some (.inr (.inr x)), some (.inr (.inr y)) => D₀.Adj (some x) (some y)
    | _, _ => False

private lemma stepStrongOrientation_adj_of {r : ℕ} {D₀ : Digraph (BVert r)}
    (hor₀ : D₀.IsOrientationOf (cactusBlock r)) {u v : BVert (r + 1)}
    (h : (stepStrongOrientation r D₀).Adj u v) : (cactusBlock (r + 1)).Adj u v := by
  rcases u with _ | (j | (x | x)) <;> rcases v with _ | (k | (y | y))
  · exact False.elim h
  · rw [cactusBlock_adj_none_inl]; exact Or.inl h
  · exact False.elim h
  · exact False.elim h
  · rw [cactusBlock_adj_inl_none]; exact Or.inr h
  · rw [cactusBlock_adj_inl_inl, pathGraph_adj]; exact Or.inl h
  · rw [cactusBlock_adj_inl_inr_inl]; exact ⟨h.1, hor₀.adj_of_adj h.2⟩
  · rw [cactusBlock_adj_inl_inr_inr]; exact ⟨h.1, hor₀.adj_of_adj h.2⟩
  · exact False.elim h
  · rw [cactusBlock_adj_inr_inl_inl]; exact ⟨h.1, (hor₀.adj_of_adj h.2).symm⟩
  · rw [cactusBlock_adj_inr_inl_inr_inl]; exact hor₀.adj_of_adj h
  · exact False.elim h
  · exact False.elim h
  · rw [cactusBlock_adj_inr_inr_inl]; exact ⟨h.1, (hor₀.adj_of_adj h.2).symm⟩
  · exact False.elim h
  · rw [cactusBlock_adj_inr_inr_inr_inr]; exact hor₀.adj_of_adj h

private lemma isOrientationOf_stepStrongOrientation (r : ℕ) {D₀ : Digraph (BVert r)}
    (hor₀ : D₀.IsOrientationOf (cactusBlock r)) :
    (stepStrongOrientation r D₀).IsOrientationOf (cactusBlock (r + 1)) := by
  rw [Digraph.isOrientationOf_iff]
  have h0last : (0 : Fin (2 * r + 2)) ≠ Fin.last (2 * r + 1) := by simp [Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro u v h1 h2
    rcases u with _ | (j | (x | x)) <;> rcases v with _ | (k | (y | y))
    · exact False.elim h1
    · exact h0last (h1.symm.trans h2)
    · exact False.elim h1
    · exact False.elim h1
    · exact h0last (h2.symm.trans h1)
    · dsimp only [stepStrongOrientation] at h1 h2; omega
    · exact hor₀.isOriented.not_adj_symm h1.2 h2.2
    · exact hor₀.isOriented.not_adj_symm h1.2 h2.2
    · exact False.elim h1
    · exact hor₀.isOriented.not_adj_symm h1.2 h2.2
    · exact hor₀.isOriented.not_adj_symm h1 h2
    · exact False.elim h1
    · exact False.elim h1
    · exact hor₀.isOriented.not_adj_symm h1.2 h2.2
    · exact False.elim h1
    · exact hor₀.isOriented.not_adj_symm h1 h2
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (stepStrongOrientation_adj_of hor₀)
        (fun h' ↦ (stepStrongOrientation_adj_of hor₀ h').symm),
      fun h ↦ ⟨h.ne, ?_⟩⟩
    rcases u with _ | (j | (x | x)) <;> rcases v with _ | (k | (y | y))
    · exact absurd h (cactusBlock_adj_none_none r)
    · rw [cactusBlock_adj_none_inl] at h; simpa [stepStrongOrientation, or_comm] using h
    · exact absurd h (cactusBlock_adj_none_inr r (.inl y))
    · exact absurd h (cactusBlock_adj_none_inr r (.inr y))
    · rw [cactusBlock_adj_inl_none] at h; simpa [stepStrongOrientation, or_comm] using h
    · rw [cactusBlock_adj_inl_inl, pathGraph_adj] at h; exact h
    · rw [cactusBlock_adj_inl_inr_inl] at h
      rcases hor₀.adj_or_adj_of_adj h.2 with hd | hd; exacts [.inl ⟨h.1, hd⟩, .inr ⟨h.1, hd⟩]
    · rw [cactusBlock_adj_inl_inr_inr] at h
      rcases hor₀.adj_or_adj_of_adj h.2 with hd | hd; exacts [.inl ⟨h.1, hd⟩, .inr ⟨h.1, hd⟩]
    · exact absurd h (cactusBlock_adj_inr_none r (.inl x))
    · rw [cactusBlock_adj_inr_inl_inl] at h
      rcases hor₀.adj_or_adj_of_adj h.2 with hd | hd; exacts [.inr ⟨h.1, hd⟩, .inl ⟨h.1, hd⟩]
    · rw [cactusBlock_adj_inr_inl_inr_inl] at h; exact hor₀.adj_or_adj_of_adj h
    · exact absurd h (cactusBlock_adj_inr_inl_inr_inr r x y)
    · exact absurd h (cactusBlock_adj_inr_none r (.inr x))
    · rw [cactusBlock_adj_inr_inr_inl] at h
      rcases hor₀.adj_or_adj_of_adj h.2 with hd | hd; exacts [.inr ⟨h.1, hd⟩, .inl ⟨h.1, hd⟩]
    · exact absurd h (cactusBlock_adj_inr_inr_inr_inl r x y)
    · rw [cactusBlock_adj_inr_inr_inr_inr] at h; exact hor₀.adj_or_adj_of_adj h

private lemma isStronglyConnected_stepStrongOrientation (r : ℕ) {D₀ : Digraph (BVert r)}
    (hor₀ : D₀.IsOrientationOf (cactusBlock r)) (hsc₀ : D₀.IsStronglyConnected) :
    (stepStrongOrientation r D₀).IsStronglyConnected := by
  let D := stepStrongOrientation r D₀
  have hcyc_from : ∀ k : Fin (2 * r + 2), ReflTransGen D.Adj none (some (.inl k)) := fun k ↦ by
    have hk : ∀ m : ℕ, (hm : m < 2 * r + 2) → ReflTransGen D.Adj none (some (.inl ⟨m, hm⟩)) := by
      intro m; induction m with
      | zero => intro _; exact .single rfl
      | succ m ih => intro hm; exact (ih (by omega)).tail (by simp [D, stepStrongOrientation])
    simpa using hk k.val k.isLt
  have hcyc_to : ∀ k : Fin (2 * r + 2), ReflTransGen D.Adj (some (.inl k)) none := fun k ↦ by
    have hk : ∀ d m : ℕ, (hm : m < 2 * r + 2) → 2 * r + 1 - m = d →
        ReflTransGen D.Adj (some (.inl ⟨m, hm⟩)) none := by
      intro d; induction d with
      | zero =>
        intro m hm h0
        have hm_last : (⟨m, hm⟩ : Fin (2 * r + 2)) = Fin.last (2 * r + 1) := by ext; simp; omega
        exact hm_last ▸ .single rfl
      | succ d ih =>
        intro m hm hd
        exact .head (by simp [D, stepStrongOrientation] :
          D.Adj (some (.inl ⟨m, hm⟩)) (some (.inl ⟨m + 1, by omega⟩)))
          (ih (m + 1) (by omega) (by omega))
    simpa using hk (2 * r + 1 - k.val) k.val k.isLt rfl
  have hL : ∀ u v : BVert r,
      ReflTransGen D₀.Adj u v → ReflTransGen D.Adj (cactusLeftEmb r u) (cactusLeftEmb r v) := by
    intro u v huv; induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_; rcases b with _ | x <;> rcases c with _ | y
      · exact absurd hbc (hor₀.isOriented.not_adj_symm hbc)
      · simpa [D, stepStrongOrientation] using hbc
      · simpa [D, stepStrongOrientation] using hbc
      · simpa [D, stepStrongOrientation] using hbc
  have hR : ∀ u v : BVert r,
      ReflTransGen D₀.Adj u v → ReflTransGen D.Adj (cactusRightEmb r u) (cactusRightEmb r v) := by
    intro u v huv; induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_; rcases b with _ | x <;> rcases c with _ | y
      · exact absurd hbc (hor₀.isOriented.not_adj_symm hbc)
      · simpa [D, stepStrongOrientation] using hbc
      · simpa [D, stepStrongOrientation] using hbc
      · simpa [D, stepStrongOrientation] using hbc
  have hroot : ∀ v : BVert (r + 1), ReflTransGen D.Adj none v ∧ ReflTransGen D.Adj v none := by
    rintro (_ | (k | (x | x)))
    · exact ⟨.refl, .refl⟩
    · exact ⟨hcyc_from k, hcyc_to k⟩
    · refine ⟨(hcyc_from 0).trans (by simpa using hL none (some x) (hsc₀ none (some x))), ?_⟩
      have h := hL (some x) none (hsc₀ (some x) none)
      rw [cactusLeftEmb_apply_none, cactusLeftEmb_apply_some] at h; exact h.trans (hcyc_to 0)
    · refine ⟨(hcyc_from (Fin.last (2 * r + 1))).trans
        (by simpa using hR none (some x) (hsc₀ none (some x))), ?_⟩
      have h := hR (some x) none (hsc₀ (some x) none)
      rw [cactusRightEmb_apply_none, cactusRightEmb_apply_some] at h
      exact h.trans (hcyc_to (Fin.last (2 * r + 1)))
  intro u v; exact (hroot u).2.trans (hroot v).1

/-- Every `cactusBlock r` admits a strongly connected orientation. -/
theorem cactusBlock_exists_strong_orientation (r : ℕ) :
    ∃ D : Digraph (BVert r), D.IsOrientationOf (cactusBlock r) ∧ D.IsStronglyConnected := by
  induction r with
  | zero =>
    have : Subsingleton (BVert 0) :=
      ⟨fun a b ↦ (bvert_zero_eq_none a).trans (bvert_zero_eq_none b).symm⟩
    refine ⟨⊥, cactusBlock_zero ▸ Digraph.isOrientationOf_bot_iff.mpr rfl, fun u v ↦ ?_⟩
    rw [Subsingleton.elim u v]
  | succ r ih =>
    obtain ⟨D₀, hor₀, hsc₀⟩ := ih
    exact ⟨stepStrongOrientation r D₀, isOrientationOf_stepStrongOrientation r hor₀,
      isStronglyConnected_stepStrongOrientation r hor₀ hsc₀⟩

/-- Every `cactusBlock r` is `2`-edge-connected (bridgeless). -/
theorem cactusBlock_isEdgeConnected_two (r : ℕ) : (cactusBlock r).IsEdgeConnected 2 := by
  obtain ⟨D, hor, hsc⟩ := cactusBlock_exists_strong_orientation r
  exact hor.isEdgeConnected_two hsc

end CactusBlockConstruction

end Papers.arxiv_2610_04660

end
