module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.FullBinaryTrees
public import Papers.arxiv_2605_02839.MarkedBinaryTrees

/-!
# Marked Backslash Codes, Lemma 7.2, and Corollary 7.1

This module formalizes marked backslash codes for marked full binary trees (`MFBT`) from
Section 2.5 and Section 7.2 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2):

- Marked backslash codes `backslashCodeM`, non-emptiness of each code tuple
  (`all_ne_nil_backslashCodeM`), agreement of tuple sums with `backslashCode`
  (`backslashCodeM_map_sum`), and specialization to unmarked trees (`backslashCodeM_toMFBT`).
- Equivalence of `backslashCodeM` with vertex-position mark differences along the $s$ backslash
  lines (`backslashCodeM_eq_map_markDiffCode`) and the 6-leaf example
  (`backslashCodeM_exampleCodeTree`).
- Run-length tuples of ordinary vs. $\circ$-products (`rightMarkRuns`), Lemma 7.2
  (`\label{lem:composition}`, eq. `\label{rf}`, `lem_exp_code`), and Corollary 7.1
  (`cor_backslashCodeM_injective`).
-/

namespace Papers.arxiv_2605_02839

public section

/-! ## Section 2.5 & Section 7.2: Marked Backslash Codes, Lemma 7.2, and Corollary 7.1 -/

/-- Apply `f` to the last element of a list, leaving all earlier elements unchanged. -/
def mapLast {α : Type*} (f : α → α) : List α → List α
  | [] => []
  | [x] => [f x]
  | x :: y :: xs => x :: mapLast f (y :: xs)

@[simp] theorem mapLast_nil {α : Type*} (f : α → α) : mapLast f [] = [] := by rfl
@[simp] theorem mapLast_singleton {α : Type*} (f : α → α) (x : α) :
    mapLast f [x] = [f x] := by rfl
@[simp] theorem mapLast_cons_cons {α : Type*} (f : α → α) (x y : α) (xs : List α) :
    mapLast f (x :: y :: xs) = x :: mapLast f (y :: xs) := by rfl

@[simp] theorem length_mapLast {α : Type*} (f : α → α) (l : List α) :
    (mapLast f l).length = l.length := by
  induction l with | nil => rfl | cons _ l ih => cases l with | nil => rfl | cons _ _ => simp [ih]

theorem mapLast_append_singleton {α : Type*} (f : α → α) (xs : List α) (x : α) :
    mapLast f (xs ++ [x]) = xs ++ [f x] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons _ _ =>
      simp only [List.cons_append, mapLast_cons_cons]
      exact congrArg (a :: ·) ih

private theorem map_mapLast {α β : Type*} (g : α → β) (f₁ : α → α) (f₂ : β → β)
    (hf : ∀ x, g (f₁ x) = f₂ (g x)) (l : List α) :
    (mapLast f₁ l).map g = mapLast f₂ (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [hf]
    | cons _ _ => simp only [mapLast_cons_cons, List.map_cons]; exact congrArg (g a :: ·) ih

/-- Increment the head of a non-empty list of natural numbers by $1$. -/
def incHead : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + 1) :: xs

@[simp] theorem incHead_nil : incHead [] = [] := by rfl
@[simp] theorem incHead_cons (x : ℕ) (xs : List ℕ) :
    incHead (x :: xs) = (x + 1) :: xs := by rfl

@[simp] theorem sum_incHead {l : List ℕ} (hl : l ≠ []) : (incHead l).sum = l.sum + 1 := by
  cases l with | nil => contradiction | cons _ _ => simp; omega

/-- Marked backslash code $b(t)$ of $t \in \mathcal{T}_s^\circ$
(Section 2.5, eq. `\label{code}`). -/
def backslashCodeM : MFBT → List (List ℕ)
  | .nil => [[1]]
  | .node false t₁ t₂ => backslashCodeM t₁ ++ mapLast incHead (backslashCodeM t₂)
  | .node true t₁ t₂ => backslashCodeM t₁ ++ mapLast (1 :: ·) (backslashCodeM t₂)

@[simp] theorem backslashCodeM_nil : backslashCodeM .nil = [[1]] := by rfl
@[simp] theorem backslashCodeM_node_false (t₁ t₂ : MFBT) :
    backslashCodeM (.node false t₁ t₂) =
      backslashCodeM t₁ ++ mapLast incHead (backslashCodeM t₂) := by rfl
@[simp] theorem backslashCodeM_node_true (t₁ t₂ : MFBT) :
    backslashCodeM (.node true t₁ t₂) =
      backslashCodeM t₁ ++ mapLast (1 :: ·) (backslashCodeM t₂) := by rfl

@[simp] theorem length_backslashCodeM (t : MFBT) : (backslashCodeM t).length = t.numLeaves := by
  induction t with | nil => rfl | node b _ _ ih₁ ih₂ => cases b <;> simp [ih₁, ih₂]

theorem backslashCodeM_ne_nil (t : MFBT) : backslashCodeM t ≠ [] := by
  intro h; have hlen := congrArg List.length h
  rw [length_backslashCodeM] at hlen; exact t.numLeaves_pos.ne' hlen

/-- Every tuple in the marked backslash code `backslashCodeM t` is non-empty. -/
theorem all_ne_nil_backslashCodeM (t : MFBT) : ∀ l ∈ backslashCodeM t, l ≠ [] := by
  have hmap : ∀ f : List ℕ → List ℕ, (∀ l ≠ [], f l ≠ []) →
      ∀ L : List (List ℕ), (∀ l ∈ L, l ≠ []) → ∀ l ∈ mapLast f L, l ≠ [] := by
    intro f hf L hL l hl
    induction L with
    | nil => simp at hl
    | cons a L ihL =>
      cases L with
      | nil =>
        simp only [mapLast_singleton,
          List.mem_singleton] at hl; subst hl; exact hf a (hL a (by simp))
      | cons _ _ =>
        simp only [mapLast_cons_cons, List.mem_cons] at hl
        rcases hl with hEq | hl
        · rw [hEq]; exact hL a (by simp)
        · exact ihL (fun x hx => hL x (List.mem_cons_of_mem a hx)) hl
  induction t with
  | nil => intro l hl; simp only [backslashCodeM_nil, List.mem_singleton] at hl; subst hl; simp
  | node b t₁ t₂ ih₁ ih₂ =>
    cases b <;> intro l hl <;> simp only [backslashCodeM_node_false, backslashCodeM_node_true,
      List.mem_append] at hl
    · rcases hl with hl | hl
      · exact ih₁ l hl
      · exact hmap incHead (fun x hx => by cases x with | nil => contradiction | cons _ _ => simp)
          (backslashCodeM t₂) ih₂ l hl
    · rcases hl with hl | hl
      · exact ih₁ l hl
      · exact hmap (1 :: ·) (fun _ _ => by simp) (backslashCodeM t₂) ih₂ l hl

private theorem map_sum_mapLast_incHead (L : List (List ℕ)) (hL : ∀ l ∈ L, l ≠ []) :
    (mapLast incHead L).map List.sum = incLast (L.map List.sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil =>
      rw [mapLast_singleton, List.map_singleton, List.map_singleton, incLast_singleton,
        sum_incHead (hL a (by simp))]
    | cons _ _ =>
      simp only [mapLast_cons_cons, List.map_cons, incLast_cons_cons]
      exact congrArg (a.sum :: ·) (ih fun x hx => hL x (List.mem_cons_of_mem a hx))

private theorem map_sum_mapLast_cons_one (L : List (List ℕ)) :
    (mapLast (1 :: ·) L).map List.sum = incLast (L.map List.sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil =>
      rw [mapLast_singleton, List.map_singleton, List.map_singleton, incLast_singleton,
        List.sum_cons, Nat.add_comm 1 a.sum]
    | cons _ _ =>
      simp only [mapLast_cons_cons, List.map_cons, incLast_cons_cons]
      exact congrArg (a.sum :: ·) ih

/-- Summing each tuple in `backslashCodeM t` yields the underlying unmarked
`backslashCode (toFBT t)`. -/
theorem backslashCodeM_map_sum (t : MFBT) :
    (backslashCodeM t).map List.sum = backslashCode (toFBT t) := by
  induction t with
  | nil => simp
  | node b t₁ t₂ ih₁ ih₂ =>
    cases b
    · simp only [backslashCodeM_node_false, List.map_append, toFBT_node, backslashCode_node,
        ih₁, ← ih₂]
      exact congrArg (backslashCode (toFBT t₁) ++ ·)
        (map_sum_mapLast_incHead (backslashCodeM t₂) (all_ne_nil_backslashCodeM t₂))
    · simp only [backslashCodeM_node_true, List.map_append, toFBT_node, backslashCode_node,
        ih₁, ← ih₂]
      exact congrArg (backslashCode (toFBT t₁) ++ ·)
        (map_sum_mapLast_cons_one (backslashCodeM t₂))

/-- For an unmarked tree `t.toMFBT`, `backslashCodeM t.toMFBT` consists of singletons `[k_i]`. -/
theorem backslashCodeM_toMFBT (t : FBT) :
    backslashCodeM t.toMFBT = (backslashCode t).map ([·]) := by
  induction t with
  | nil => simp
  | node u _ t₂ ih₁ ih₂ =>
    cases u
    simp only [FBT.toMFBT_node, backslashCodeM_node_false, ih₁, ih₂, backslashCode_node,
      List.map_append]
    congr 1; clear ih₁ ih₂
    induction backslashCode t₂ with
    | nil => simp
    | cons a L ihL =>
      cases L with
      | nil => simp
      | cons _ _ =>
        simp only [List.map_cons, mapLast_cons_cons, incLast_cons_cons]
        exact congrArg ([a] :: ·) ihL

/-- Left-to-right list of leaf paths of `t`. -/
def leafPaths : MFBT → List (List Bool)
  | .nil => [[]]
  | .node _ t₁ t₂ => (leafPaths t₁).map (false :: ·) ++ (leafPaths t₂).map (true :: ·)

/-- Strip trailing `true` steps from a path, locating the top vertex of its backslash line. -/
def stripTrailingTrues : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let rest := stripTrailingTrues bs
    if b && rest.isEmpty then [] else b :: rest

/-- Mark at internal vertex path `p` in `t` (`false` for leaves or out-of-bounds paths). -/
def vertexMarkAt : MFBT → List Bool → Bool
  | .nil, _ => false
  | .node b _ _, [] => b
  | .node _ l _, false :: p => vertexMarkAt l p
  | .node _ _ r, true :: p => vertexMarkAt r p

/-- Vertex marks from top-left to bottom-right along the backslash line ending at `leafPath`. -/
def backslashLineMarks (t : MFBT) (leafPath : List Bool) : List Bool :=
  let top := stripTrailingTrues leafPath
  (List.range (leafPath.length - top.length + 1)).map fun k =>
    vertexMarkAt t (top ++ List.replicate k true)

/-- 1-indexed positions of marked (`true`) vertices in a backslash-line vertex list. -/
def markPositions1 (v : List Bool) : List ℕ :=
  (v.zipIdx 1).filterMap fun p => if p.1 then some p.2 else none

/-- Vertex-position mark differences (`hamcomb05.tex:512-518`). -/
def diffFromPositions (prev total : ℕ) : List ℕ → List ℕ
  | [] => [total - prev]
  | s :: rest => (s - prev) :: diffFromPositions s total rest

/-- Backslash code tuple of a vertex mark list `v` (`hamcomb05.tex:512-518`). -/
def markDiffCode (v : List Bool) : List ℕ :=
  diffFromPositions 0 v.length (markPositions1 v)

private theorem stripTrailingTrues_eq_nil_iff (q : List Bool) :
    stripTrailingTrues q = [] ↔ ∀ x ∈ q, x = true := by
  induction q with
  | nil => simp [stripTrailingTrues]
  | cons a q ih =>
    cases a
    · simp [stripTrailingTrues]
    · simp only [stripTrailingTrues, Bool.true_and]
      cases h : stripTrailingTrues q with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.mem_cons, forall_eq_or_imp, true_and]
        exact iff_of_true trivial (ih.mp h)
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
          not_forall]
        have hne : stripTrailingTrues q ≠ [] := by rw [h]; simp
        rw [ne_eq, ih] at hne; push Not at hne; rcases hne with ⟨x, hx, hxne⟩
        exact ⟨x, List.mem_cons_of_mem true hx, hxne⟩

private theorem leafPaths_split (t : MFBT) :
    ∃ init, leafPaths t = init ++ [rightmostLeafPath t] ∧
      (∀ q ∈ init, ∃ a b, q = a ++ false :: b) ∧ ∀ x ∈ rightmostLeafPath t, x = true := by
  induction t with
  | nil =>
    exact ⟨[], by simp [leafPaths], fun _ h => by simp at h, fun _ h => by simp at h⟩
  | node _ t₁ t₂ _ ih₂ =>
    rcases ih₂ with ⟨init₂, hl₂, ha₂, hr₂⟩
    refine ⟨(leafPaths t₁).map (false :: ·) ++ init₂.map (true :: ·),
      by simp [leafPaths, hl₂], ?_, ?_⟩
    · intro q hq; simp only [List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q₁, _, rfl⟩ | ⟨q₂, hq₂, rfl⟩
      · exact ⟨[], q₁, rfl⟩
      · rcases ha₂ q₂ hq₂ with ⟨a, b, rfl⟩; exact ⟨true :: a, b, rfl⟩
    · intro x hx; simp only [rightmostLeafPath_node, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact hr₂ x hx

private theorem backslashLineMarks_node_true_nonempty (b : Bool) (t₁ t₂ : MFBT) {q : List Bool}
    (hq : stripTrailingTrues q ≠ []) :
    backslashLineMarks (.node b t₁ t₂) (true :: q) = backslashLineMarks t₂ q := by
  have hne : (stripTrailingTrues q).isEmpty = false := by
    cases h : stripTrailingTrues q <;> simp_all
  simp only [backslashLineMarks, stripTrailingTrues, hne, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, List.length_cons, Nat.add_sub_add_right, List.cons_append, vertexMarkAt]

private theorem backslashLineMarks_node_true_empty (b : Bool) (t₁ t₂ : MFBT) {q : List Bool}
    (hq : stripTrailingTrues q = []) :
    backslashLineMarks (.node b t₁ t₂) (true :: q) = b :: backslashLineMarks t₂ q := by
  have htop : stripTrailingTrues (true :: q) = [] := by simp [stripTrailingTrues, hq]
  rw [backslashLineMarks, htop]
  simp only [List.length_nil, Nat.sub_zero, List.length_cons, List.nil_append]
  rw [List.range_succ_eq_map]
  simp [backslashLineMarks, hq, Function.comp_def, vertexMarkAt, List.replicate_succ]

private theorem markPositions1_cons_false (v : List Bool) :
    markPositions1 (false :: v) = (markPositions1 v).map (· + 1) := by
  have h : ∀ (n : ℕ) (w : List Bool),
      ((w.zipIdx (n + 1)).filterMap fun p => if p.1 then some p.2 else none) =
        ((w.zipIdx n).filterMap fun p => if p.1 then some p.2 else none).map (· + 1) := by
    intro n w; induction w generalizing n with
    | nil => rfl | cons a w ih => cases a <;> simp [List.zipIdx_cons, ih (n + 1)]
  simp only [markPositions1, List.zipIdx_cons, Bool.false_eq_true, ↓reduceIte,
    List.filterMap_cons]
  exact h 1 v

private theorem diffFromPositions_map_succ (prev total : ℕ) (ps : List ℕ) :
    diffFromPositions (prev + 1) (total + 1) (ps.map (· + 1)) =
      diffFromPositions prev total ps := by
  induction ps generalizing prev with
  | nil => simp [diffFromPositions]
  | cons s rest ih =>
    simp only [List.map_cons, diffFromPositions, Nat.add_sub_add_right]
    exact congrArg ((s - prev) :: ·) (ih s)

private theorem markDiffCode_cons_false (v : List Bool) :
    markDiffCode (false :: v) = incHead (markDiffCode v) := by
  simp only [markDiffCode, List.length_cons, markPositions1_cons_false]
  cases h : markPositions1 v with
  | nil => simp [diffFromPositions]
  | cons s rest =>
    simp only [List.map_cons, diffFromPositions, Nat.sub_zero, incHead_cons]
    exact congrArg ((s + 1) :: ·) (diffFromPositions_map_succ s v.length rest)

private theorem markDiffCode_cons_true (v : List Bool) :
    markDiffCode (true :: v) = 1 :: markDiffCode v := by
  have h : markPositions1 (true :: v) = 1 :: (markPositions1 v).map (· + 1) := by
    have hf := markPositions1_cons_false v
    simp only [markPositions1, List.zipIdx_cons, ↓reduceIte, List.filterMap_cons] at hf ⊢
    exact congrArg (1 :: ·) hf
  simp only [markDiffCode, List.length_cons, h, diffFromPositions, Nat.sub_zero]
  exact congrArg (1 :: ·) (diffFromPositions_map_succ 0 v.length (markPositions1 v))

/-- Equivalence of `backslashCodeM` with the vertex-position mark differences
(`hamcomb05.tex:512-525`) read along the $s$ backslash lines of `t`. -/
theorem backslashCodeM_eq_map_markDiffCode (t : MFBT) :
    backslashCodeM t = ((leafPaths t).map (backslashLineMarks t)).map markDiffCode := by
  suffices h : ∀ u : MFBT, (leafPaths u).map (backslashLineMarks u) =
      match u with
      | .nil => [[false]]
      | .node b t₁ t₂ => (leafPaths t₁).map (backslashLineMarks t₁) ++
          mapLast (b :: ·) ((leafPaths t₂).map (backslashLineMarks t₂)) by
    induction t with
    | nil => rfl
    | node b t₁ t₂ ih₁ ih₂ =>
      rw [h (.node b t₁ t₂), List.map_append, ← ih₁]
      cases b
      · rw [backslashCodeM_node_false, ih₂]
        exact congrArg (backslashCodeM t₁ ++ ·)
          (map_mapLast markDiffCode (false :: ·) incHead markDiffCode_cons_false _).symm
      · rw [backslashCodeM_node_true, ih₂]
        exact congrArg (backslashCodeM t₁ ++ ·)
          (map_mapLast markDiffCode (true :: ·) (1 :: ·) markDiffCode_cons_true _).symm
  intro u; cases u with
  | nil => rfl
  | node b t₁ t₂ =>
    rcases leafPaths_split t₂ with ⟨init₂, hl₂, ha₂, hr₂⟩
    simp only [leafPaths, List.map_append, List.map_map, Function.comp_def]
    congr 1
    · refine List.map_congr_left fun q _ => ?_
      simp [backslashLineMarks, stripTrailingTrues, vertexMarkAt]
    · rw [hl₂, List.map_append, List.map_singleton]
      symm
      rw [List.map_append, List.map_singleton, mapLast_append_singleton]
      symm
      congr 1
      · refine List.map_congr_left fun q hq => ?_
        rcases ha₂ q hq with ⟨a, c, rfl⟩
        have hne : stripTrailingTrues (a ++ false :: c) ≠ [] := by
          intro he; rw [stripTrailingTrues_eq_nil_iff] at he
          exact Bool.false_ne_true (he false (by simp))
        exact backslashLineMarks_node_true_nonempty b t₁ t₂ hne
      · rw [backslashLineMarks_node_true_empty b t₁ t₂ ((stripTrailingTrues_eq_nil_iff _).mpr hr₂)]

/-- The 6-leaf marked tree from the backslash-code example (`hamcomb05.tex:527-543`). -/
def exampleCodeTree : MFBT :=
  mulMFBT (cmulMFBT tauMFBT (mulMFBT tauMFBT tauMFBT))
    (cmulMFBT tauMFBT (cmulMFBT tauMFBT tauMFBT))

/-- Backslash-code example (`hamcomb05.tex:527-543`):
$b(t) = (1)(1)(1,2)(1)(1)(2,1,1)$. -/
theorem backslashCodeM_exampleCodeTree :
    backslashCodeM exampleCodeTree = [[1], [1], [1, 2], [1], [1], [2, 1, 1]] := by
  simp [exampleCodeTree, tauMFBT_def]

/-- Block lengths $(j_1, j_2, \ldots, j_{s+1})$ of consecutive ordinary products separated by
$\circ$-products in Equation (`\ref{rf}`). -/
def rightMarkRuns : List Bool → List ℕ
  | [] => [1]
  | false :: bs => incHead (rightMarkRuns bs)
  | true :: bs => 1 :: rightMarkRuns bs

@[simp] theorem rightMarkRuns_nil : rightMarkRuns [] = [1] := by rfl
@[simp] theorem rightMarkRuns_false (bs : List Bool) :
    rightMarkRuns (false :: bs) = incHead (rightMarkRuns bs) := by rfl
@[simp] theorem rightMarkRuns_true (bs : List Bool) :
    rightMarkRuns (true :: bs) = 1 :: rightMarkRuns bs := by rfl

private theorem rightMarkRuns_cons (bs : List Bool) :
    ∃ x xs, rightMarkRuns bs = x :: xs ∧ 1 ≤ x := by
  induction bs with
  | nil => exact ⟨1, [], rfl, le_rfl⟩
  | cons b _ ih =>
    rcases ih with ⟨x, xs, hxs, _⟩
    cases b with
    | false => exact ⟨x + 1, xs, by simp [hxs], by omega⟩
    | true => exact ⟨1, x :: xs, by simp [hxs], le_rfl⟩

theorem rightMarkRuns_ne_nil (bs : List Bool) : rightMarkRuns bs ≠ [] := by
  rcases rightMarkRuns_cons bs with ⟨x, xs, h, _⟩; simp [h]

theorem sum_rightMarkRuns (bs : List Bool) : (rightMarkRuns bs).sum = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rw [rightMarkRuns_false, sum_incHead (rightMarkRuns_ne_nil bs), ih]; simp
    | true => simp [ih]; omega

theorem rightMarkRuns_injective : Function.Injective rightMarkRuns := by
  intro bs₁
  induction bs₁ with
  | nil =>
    intro bs₂ h; cases bs₂ with
    | nil => rfl
    | cons b₂ bs₂ =>
      rcases rightMarkRuns_cons bs₂ with ⟨x, xs, hx, hx1⟩
      cases b₂ <;> simp only [rightMarkRuns_nil, rightMarkRuns_false, rightMarkRuns_true, hx,
        incHead_cons, List.cons.injEq] at h
      · omega
      · exact absurd (congrArg List.length h.2) (by simp)
  | cons b₁ bs₁ ih =>
    intro bs₂ h; cases bs₂ with
    | nil =>
      rcases rightMarkRuns_cons bs₁ with ⟨x, xs, hx, hx1⟩
      cases b₁ <;> simp only [rightMarkRuns_nil, rightMarkRuns_false, rightMarkRuns_true, hx,
        incHead_cons, List.cons.injEq] at h
      · omega
      · exact absurd (congrArg List.length h.2) (by simp)
    | cons b₂ bs₂ =>
      rcases rightMarkRuns_cons bs₁ with ⟨x₁, xs₁, hx₁, hx₁'⟩
      rcases rightMarkRuns_cons bs₂ with ⟨x₂, xs₂, hx₂, hx₂'⟩
      cases b₁ <;> cases b₂ <;> simp only [rightMarkRuns_false, rightMarkRuns_true, hx₁, hx₂,
        incHead_cons, List.cons.injEq] at h
      · exact congrArg (false :: ·) (ih (by rw [hx₁, hx₂, show x₁ = x₂ by omega, h.2]))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by rw [hx₁, hx₂, h.2.1, h.2.2]))

/-- Lemma 7.2 (`\label{lem:composition}`, eq. `\label{rf}`, `hamcomb05.tex:1083-1093`):
the marked backslash code of $t$ is the concatenation of the backslash codes of the non-$\tau$
left factors in `basicRightFactorsM t` followed by the run-length tuple $(j_1, \ldots, j_{s+1})$. -/
theorem lem_exp_code (t : MFBT) :
    backslashCodeM t =
      ((basicRightFactorsM t).map fun p => backslashCodeM p.1).flatten ++
        [rightMarkRuns ((basicRightFactorsM t).map Prod.snd)] := by
  induction t with
  | nil => simp
  | node b _ _ _ ih₂ =>
    cases b <;> simp only [backslashCodeM_node_false, backslashCodeM_node_true,
      basicRightFactorsM_node, List.map_cons, List.flatten_cons, rightMarkRuns_false,
      rightMarkRuns_true] <;> rw [ih₂, mapLast_append_singleton, List.append_assoc]

/-- The last tuple of `backslashCodeM t` equals
`rightMarkRuns ((basicRightFactorsM t).map Prod.snd)`. -/
theorem getLast_backslashCodeM (t : MFBT) :
    (backslashCodeM t).getLast (backslashCodeM_ne_nil t) =
      rightMarkRuns ((basicRightFactorsM t).map Prod.snd) := by
  have h := lem_exp_code t
  have hne : ((basicRightFactorsM t).map fun p => backslashCodeM p.1).flatten ++
      [rightMarkRuns ((basicRightFactorsM t).map Prod.snd)] ≠ [] := by simp
  rw [List.getLast_congr (backslashCodeM_ne_nil t) hne h, List.getLast_append_singleton]

private theorem mapLast_inj {α : Type*} {f : α → α} (hf : Function.Injective f) :
    Function.Injective (mapLast f) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ l₂ => cases l₂ <;> simp at h
  | cons a₁ l₁ ih =>
    intro l₂ h; cases l₂ with
    | nil => cases l₁ <;> simp at h
    | cons a₂ l₂ =>
      cases l₁ <;> cases l₂
      · simp only [mapLast_singleton, List.cons.injEq] at h; exact congrArg ([·]) (hf h.1)
      · simp only [mapLast_singleton, mapLast_cons_cons] at h
        exact absurd (congrArg List.length h) (by simp)
      · simp only [mapLast_singleton, mapLast_cons_cons] at h
        exact absurd (congrArg List.length h) (by simp)
      · simp only [mapLast_cons_cons, List.cons.injEq] at h
        rw [h.1]; exact congrArg (a₂ :: ·) (ih h.2)

private theorem incHead_injective : Function.Injective incHead := by
  intro l₁ l₂ h
  cases l₁ with
  | nil => cases l₂ <;> simp_all
  | cons x xs =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [incHead_cons, List.cons.injEq] at h ⊢
      exact ⟨by omega, h.2⟩

/-- Corollary 7.1 (`hamcomb05.tex:1107-1109`): by induction via Lemma 7.2 (`lem_exp_code`),
distinct marked full binary trees have distinct backslash codes. -/
theorem cor_backslashCodeM_injective : Function.Injective backslashCodeM := by
  intro t
  induction t with
  | nil =>
    intro u h
    have hlen := congrArg List.length h
    simp only [backslashCodeM_nil, List.length_singleton, length_backslashCodeM] at hlen
    exact ((numLeaves_eq_one_iff_MFBT u).mp hlen.symm).symm
  | node b₁ t₁ t₂ ih₁ ih₂ =>
    intro u h
    have hfbt : toFBT (.node b₁ t₁ t₂) = toFBT u := by
      apply backslashCode_injective; rw [← backslashCodeM_map_sum, h, backslashCodeM_map_sum]
    cases u with
    | nil => simp at hfbt
    | node b₂ u₁ u₂ =>
      have hlast : rightMarkRuns ((basicRightFactorsM (.node b₁ t₁ t₂)).map Prod.snd) =
          rightMarkRuns ((basicRightFactorsM (.node b₂ u₁ u₂)).map Prod.snd) := by
        rw [← getLast_backslashCodeM (.node b₁ t₁ t₂),
          List.getLast_congr (backslashCodeM_ne_nil _) (backslashCodeM_ne_nil _) h,
          getLast_backslashCodeM (.node b₂ u₁ u₂)]
      have hsnd := rightMarkRuns_injective hlast
      simp only [basicRightFactorsM_node, List.map_cons, List.cons.injEq] at hsnd
      rcases hsnd with ⟨rfl, _⟩
      have hleaves : t₁.numLeaves = u₁.numLeaves := by
        have h1' := congrArg
          (fun x => match x with | .nil => 0 | .node _ a _ => a.numLeaves) hfbt
        simp only [toFBT_node, numLeaves_toFBT] at h1'
        exact h1'
      cases b₁ with
      | false =>
        have htake₁ : (backslashCodeM (.node false t₁ t₂)).take t₁.numLeaves =
            backslashCodeM t₁ := by
          rw [backslashCodeM_node_false, ← length_backslashCodeM t₁, List.take_left]
        have htake₂ : (backslashCodeM (.node false u₁ u₂)).take u₁.numLeaves =
            backslashCodeM u₁ := by
          rw [backslashCodeM_node_false, ← length_backslashCodeM u₁, List.take_left]
        have htake' : backslashCodeM t₁ = backslashCodeM u₁ := by
          rw [← htake₁, h, hleaves, htake₂]
        have hdrop₁ : (backslashCodeM (.node false t₁ t₂)).drop t₁.numLeaves =
            mapLast incHead (backslashCodeM t₂) := by
          rw [backslashCodeM_node_false, ← length_backslashCodeM t₁, List.drop_left]
        have hdrop₂ : (backslashCodeM (.node false u₁ u₂)).drop u₁.numLeaves =
            mapLast incHead (backslashCodeM u₂) := by
          rw [backslashCodeM_node_false, ← length_backslashCodeM u₁, List.drop_left]
        have hdrop' : mapLast incHead (backslashCodeM t₂) =
            mapLast incHead (backslashCodeM u₂) := by
          rw [← hdrop₁, h, hleaves, hdrop₂]
        rw [ih₁ htake', ih₂ (mapLast_inj incHead_injective hdrop')]
      | true =>
        have htake₁ : (backslashCodeM (.node true t₁ t₂)).take t₁.numLeaves =
            backslashCodeM t₁ := by
          rw [backslashCodeM_node_true, ← length_backslashCodeM t₁, List.take_left]
        have htake₂ : (backslashCodeM (.node true u₁ u₂)).take u₁.numLeaves =
            backslashCodeM u₁ := by
          rw [backslashCodeM_node_true, ← length_backslashCodeM u₁, List.take_left]
        have htake' : backslashCodeM t₁ = backslashCodeM u₁ := by
          rw [← htake₁, h, hleaves, htake₂]
        have hdrop₁ : (backslashCodeM (.node true t₁ t₂)).drop t₁.numLeaves =
            mapLast (1 :: ·) (backslashCodeM t₂) := by
          rw [backslashCodeM_node_true, ← length_backslashCodeM t₁, List.drop_left]
        have hdrop₂ : (backslashCodeM (.node true u₁ u₂)).drop u₁.numLeaves =
            mapLast (1 :: ·) (backslashCodeM u₂) := by
          rw [backslashCodeM_node_true, ← length_backslashCodeM u₁, List.drop_left]
        have hdrop' : mapLast (1 :: ·) (backslashCodeM t₂) =
            mapLast (1 :: ·) (backslashCodeM u₂) := by
          rw [← hdrop₁, h, hleaves, hdrop₂]
        rw [ih₁ htake', ih₂ (mapLast_inj (by intro _ _ he; exact (List.cons.inj he).2) hdrop')]

end

end Papers.arxiv_2605_02839
