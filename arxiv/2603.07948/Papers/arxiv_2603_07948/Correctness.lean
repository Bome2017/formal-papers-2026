module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Li, "The Li-Chao Tree: Algorithm
   Specification and Analysis", arXiv:2603.07948, https://arxiv.org/abs/2603.07948. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2603_07948.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Li-Chao Tree: Correctness Proofs

Formal correctness proofs for Chao Li, *"The Li-Chao Tree: Algorithm Specification and Analysis"*
(`arXiv:2603.07948`, Section 3.3.1).

## Main results

* `Papers.arxiv_2603_07948.line_intersection_formula`: Unique intersection coordinate
  `(b₂ - b₁) / (k₁ - k₂)` for non-parallel lines (Section 2.3).
* `Papers.arxiv_2603_07948.exists_half_domination`: Interval-halving dominance property
  (Section 3.1, Core Insight).
* `Papers.arxiv_2603_07948.linear_domination`: Lemma 1 (`lem:linear-dom`, Linear Domination)
  over any strictly ordered commutative ring `R`, plus the exact convex-combination identity
  `linear_domination_convex_comb` over any ordered field `K`.
* `Papers.arxiv_2603_07948.routing_domination_left`, `routing_domination_right`, and
  `routing_domination_step`: Lemma 2 (`lem:routing-dom`, Routing Dominance).
* `Papers.arxiv_2603_07948.midpoint_min_invariant`: Definition 1 (`def:lict`) midpoint-minimum
  invariant across all lines ever routed through any node.
* `Papers.arxiv_2603_07948.query_insert`, `query_insertList`, and `query_insertList_min_spec`:
  Theorem 1 (`thm:query-correct`, Query Correctness), together with tie-breaking, duplicate-line
  invariance, maximum-query negation duality, and non-integer `GridDomain` rescaling.
* `Papers.arxiv_2603_07948.query_segmentInsert` and `query_segmentInsertList`:
  Lemma 3 (`lem:segment-correct`, Segment Insertion Correctness).
-/

public section

namespace Papers.arxiv_2603_07948

universe u

/-! ### Intersection Formula and Lemma 1 (Linear Domination) -/

/-- Two lines with distinct slopes over a field `K` intersect at the unique coordinate
`x = (b₂ - b₁) / (k₁ - k₂)` (Section 2.3). -/
theorem line_intersection_formula {K : Type u} [Field K] (f g : Line K)
    (hslope : f.slope ≠ g.slope) (x : K) :
    f.eval x = g.eval x ↔ x = (g.intercept - f.intercept) / (f.slope - g.slope) := by
  have hne : f.slope - g.slope ≠ 0 := sub_ne_zero.mpr hslope
  simp only [Line.eval_eq]
  constructor
  · intro h
    apply eq_div_of_mul_eq hne
    linear_combination h
  · intro h
    have hmul : x * (f.slope - g.slope) = g.intercept - f.intercept := by
      rw [h, div_mul_cancel₀ _ hne]
    linear_combination hmul

/-- Two lines over an integral domain that agree at two distinct points are identical
(Section 3.1: two distinct lines intersect at most once). -/
theorem line_eq_of_eval_eq_of_ne {R : Type u} [CommRing R] [IsDomain R] {f g : Line R}
    {a b : R} (hab : a ≠ b) (ha : f.eval a = g.eval a) (hb : f.eval b = g.eval b) :
    f = g := by
  simp only [Line.eval_eq] at ha hb
  have hdiff : (f.slope - g.slope) * (a - b) = 0 := by linear_combination ha - hb
  have hslope : f.slope = g.slope :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab))
  have hint : f.intercept = g.intercept := by
    rw [hslope] at ha
    linear_combination ha
  exact Line.ext hslope hint

/-- Exact convex-combination identity from the proof of Lemma 1 (`lem:linear-dom`) over any field
`K`: for `a ≠ b`, the difference `h = f - g` satisfies
`h(x) = h(a) * ((b - x) / (b - a)) + h(b) * ((x - a) / (b - a))`. -/
theorem linear_domination_convex_comb {K : Type u} [Field K] (f g : Line K) {a b : K}
    (hab : a ≠ b) (x : K) :
    f.eval x - g.eval x =
      (f.eval a - g.eval a) * ((b - x) / (b - a)) +
        (f.eval b - g.eval b) * ((x - a) / (b - a)) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [Line.eval_eq]
  field_simp [hne]
  ring

/-- **Lemma 1 (`lem:linear-dom`, Linear Domination)**: Let `f(x) = k₁ x + b₁` and
`g(x) = k₂ x + b₂` be linear functions over a strictly ordered commutative ring `R`. If
`f(a) ≤ g(a)` and `f(b) ≤ g(b)` for `a ≤ b`, then `f(x) ≤ g(x)` for all `x ∈ [a, b]`. -/
theorem linear_domination {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f g : Line R) {a b x : R} (ha : f.eval a ≤ g.eval a) (hb : f.eval b ≤ g.eval b)
    (hx : x ∈ Set.Icc a b) : f.eval x ≤ g.eval x := by
  rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with rfl | hab
  · have hxa : x = a := le_antisymm hx.2 hx.1
    simpa only [hxa] using ha
  · have hba : 0 < b - a := sub_pos.mpr hab
    have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hfa : f.eval a - g.eval a ≤ 0 := sub_nonpos.mpr ha
    have hfb : f.eval b - g.eval b ≤ 0 := sub_nonpos.mpr hb
    have hident :
        (b - a) * (f.eval x - g.eval x) =
          (b - x) * (f.eval a - g.eval a) + (x - a) * (f.eval b - g.eval b) := by
      simp only [Line.eval_eq]
      ring
    have hprod : (b - a) * (f.eval x - g.eval x) ≤ 0 := by
      rw [hident]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hbx hfa)
        (mul_nonpos_of_nonneg_of_nonpos hxa hfb)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hba)

/-! ### Lemma 2 (Routing Dominance) and Core Insight -/

/-- Left-half dominance case of **Lemma 2 (`lem:routing-dom`)**: if `A(l) ≤ B(l)` and
`A(m) ≤ B(m)` with `l ≤ m`, then `A` dominates `B` on `[l, m]`. -/
theorem routing_domination_left {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Line R) {l m x : R} (hl : A.eval l ≤ B.eval l) (hm : A.eval m ≤ B.eval m)
    (hx : x ∈ Set.Icc l m) : A.eval x ≤ B.eval x :=
  linear_domination A B hl hm hx

/-- Right-half dominance case of **Lemma 2 (`lem:routing-dom`)**: if `l < m`, `B(l) ≤ A(l)`, and
`A(m) ≤ B(m)`, then `A` dominates `B` for all `x ≥ m` (in particular on `[m, r]`). -/
theorem routing_domination_right {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Line R) {l m x : R} (hlm : l < m) (hl : B.eval l ≤ A.eval l)
    (hm : A.eval m ≤ B.eval m) (hx : m ≤ x) : A.eval x ≤ B.eval x := by
  have hml : 0 < m - l := sub_pos.mpr hlm
  have hxl : 0 ≤ x - l := sub_nonneg.mpr (le_trans hlm.le hx)
  have hxm : 0 ≤ x - m := sub_nonneg.mpr hx
  have hdiffm : A.eval m - B.eval m ≤ 0 := sub_nonpos.mpr hm
  have hdiffl : 0 ≤ A.eval l - B.eval l := sub_nonneg.mpr hl
  have hident :
      (m - l) * (A.eval x - B.eval x) =
        (x - l) * (A.eval m - B.eval m) - (x - m) * (A.eval l - B.eval l) := by
    simp only [Line.eval_eq]
    ring
  have hprod : (m - l) * (A.eval x - B.eval x) ≤ 0 := by
    rw [hident]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hxl hdiffm)
      (mul_nonneg hxm hdiffl))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hml)

/-- **Core Insight** (Section 3.1): Given two lines `f` and `g` on `[l, r]` with `l < m ≤ r`,
if `A` is the winner at `m` (`A(m) ≤ B(m)`), then `A` dominates `B` on at least one of the two
halves `[l, m]` or `[m, r]`. -/
theorem exists_half_domination {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Line R) {l m r : R} (hlm : l < m) (hm : A.eval m ≤ B.eval m) :
    (∀ x ∈ Set.Icc l m, A.eval x ≤ B.eval x) ∨ (∀ x ∈ Set.Icc m r, A.eval x ≤ B.eval x) := by
  rcases le_total (A.eval l) (B.eval l) with hl | hl
  · exact Or.inl (fun _ hx ↦ routing_domination_left A B hl hm hx)
  · exact Or.inr (fun _ hx ↦ routing_domination_right A B hlm hl hm hx.1)

/-- **Lemma 2 (`lem:routing-dom`, Routing Dominance)** matched directly to Algorithm 1's `lef`
and `midf` flags at a node with closed integer interval `[l, r]` (`l < r`) and midpoint
`m = mid l r`:
* if `lef != midf` (loser routed left to `[l, m]`), then `winner` dominates `loser` on `[m, r]`
  (hence on the right child `[m + 1, r]`);
* if `lef == midf` (loser routed right to `[m + 1, r]`), then `winner` dominates `loser` on the
  left child `[l, m]`. -/
theorem routing_domination_step {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (cur newLine : Line R) {l r : ℤ} (hlt : l < r) :
    let m := mid l r
    let lef : Bool := decide (newLine.eval (l : R) < cur.eval (l : R))
    let midf : Bool := decide (newLine.eval (m : R) < cur.eval (m : R))
    let winner := if midf then newLine else cur
    let loser := if midf then cur else newLine
    (lef != midf → ∀ x : ℤ, m ≤ x → winner.eval (x : R) ≤ loser.eval (x : R)) ∧
      ((lef != midf) = false → ∀ x : ℤ, l ≤ x → x ≤ m → winner.eval (x : R) ≤ loser.eval (x : R))
    := by
  intro m lef midf winner loser
  constructor
  · intro hdir x hx
    have hlm_int : l < m := by
      by_contra hle
      have heq : l = m := le_antisymm (left_le_mid hlt.le) (not_lt.mp hle)
      have hlm_eq : lef = midf := by
        simp only [lef, midf, heq]
      simp [hlm_eq] at hdir
    have hlm : (l : R) < (m : R) := Int.cast_lt.mpr hlm_int
    have hmx : (m : R) ≤ (x : R) := Int.cast_le.mpr hx
    by_cases hmid : newLine.eval (m : R) < cur.eval (m : R)
    · have hmidf : midf = true := decide_eq_true hmid
      have hlef : lef = false := by
        cases h : lef <;> simp_all
      have hlefl : cur.eval (l : R) ≤ newLine.eval (l : R) :=
        not_lt.mp (of_decide_eq_false hlef)
      simpa only [winner, loser, hmidf, ↓reduceIte] using
        routing_domination_right newLine cur hlm hlefl hmid.le hmx
    · have hmidf : midf = false := decide_eq_false hmid
      have hlef : lef = true := by
        cases h : lef <;> simp_all
      have hlefl : newLine.eval (l : R) ≤ cur.eval (l : R) :=
        (of_decide_eq_true hlef).le
      simpa only [winner, loser, hmidf, Bool.false_eq_true, ↓reduceIte] using
        routing_domination_right cur newLine hlm hlefl (not_lt.mp hmid) hmx
  · intro hdir x hlx hxm
    have hxl : (l : R) ≤ (x : R) := Int.cast_le.mpr hlx
    have hxr : (x : R) ≤ (m : R) := Int.cast_le.mpr hxm
    by_cases hmid : newLine.eval (m : R) < cur.eval (m : R)
    · have hmidf : midf = true := decide_eq_true hmid
      have hlef : lef = true := by
        cases h : lef <;> simp_all
      have hlefl : newLine.eval (l : R) ≤ cur.eval (l : R) :=
        (of_decide_eq_true hlef).le
      simpa only [winner, loser, hmidf, ↓reduceIte] using
        routing_domination_left newLine cur hlefl hmid.le ⟨hxl, hxr⟩
    · have hmidf : midf = false := decide_eq_false hmid
      have hlef : lef = false := by
        cases h : lef <;> simp_all
      have hlefl : cur.eval (l : R) ≤ newLine.eval (l : R) :=
        not_lt.mp (of_decide_eq_false hlef)
      simpa only [winner, loser, hmidf, Bool.false_eq_true, ↓reduceIte] using
        routing_domination_left cur newLine hlefl (not_lt.mp hmid) ⟨hxl, hxr⟩

/-! ### Definition 1 Midpoint-Minimum Invariant (`def:lict`) -/

/-- The subinterval owned by the tree node at binary path `p` (`false` = left, `true` = right)
below root interval `[l, r]`. -/
@[expose]
def subInterval (l r : ℤ) : List Bool → ℤ × ℤ
  | [] => (l, r)
  | false :: rest => subInterval l (mid l r) rest
  | true :: rest => subInterval (mid l r + 1) r rest

/-- The subtree rooted at binary path `p` (`false` = left, `true` = right). -/
@[expose]
def subtreeAt {R : Type u} : LiChaoTree R → List Bool → LiChaoTree R
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node _ left _, false :: rest => subtreeAt left rest
  | .node _ _ right, true :: rest => subtreeAt right rest

@[simp]
theorem subtreeAt_nil {R : Type u} (p : List Bool) : subtreeAt (R := R) .nil p = .nil := by
  cases p <;> rfl

/-- The line (if any) routed into the node at binary path `p` during a single call to
`insert t newLine l r`. -/
@[expose]
def routedLineAt {R : Type u} [Ring R] [LinearOrder R] (t : LiChaoTree R) (newLine : Line R)
    (l r : ℤ) : List Bool → Option (Line R)
  | [] => some newLine
  | dir :: rest =>
    match t with
    | .nil => none
    | .node none _ _ => none
    | .node (some cur) left right =>
      if l < r then
        let m := mid l r
        let lef : Bool := decide (newLine.eval (l : R) < cur.eval (l : R))
        let midf : Bool := decide (newLine.eval (m : R) < cur.eval (m : R))
        let loser := if midf then cur else newLine
        if lef != midf then
          match dir with
          | false => routedLineAt left loser l m rest
          | true => none
        else
          match dir with
          | false => none
          | true => routedLineAt right loser (m + 1) r rest
      else
        none

/-- Update the per-path routing log `H` with the lines routed during `insert t newLine l r`. -/
@[expose]
def recordRouted {R : Type u} [Ring R] [LinearOrder R] (t : LiChaoTree R) (newLine : Line R)
    (l r : ℤ) (H : List Bool → List (Line R)) (p : List Bool) : List (Line R) :=
  match routedLineAt t newLine l r p with
  | none => H p
  | some f => f :: H p

/-- Helper accumulating the routing log `H` along a list of full-line insertions starting from
tree `t` over `[lo, hi]`. -/
@[expose]
def routedHistoryAux {R : Type u} [Ring R] [LinearOrder R] (lo hi : ℤ)
    (t : LiChaoTree R) (H : List Bool → List (Line R)) :
    List (Line R) → (List Bool → List (Line R))
  | [] => H
  | g :: gs => routedHistoryAux lo hi (insert t g lo hi) (recordRouted t g lo hi H) gs

/-- The exact list of lines ever routed through path `p` when building `insertList lo hi ls`. -/
@[expose]
def routedHistory {R : Type u} [Ring R] [LinearOrder R] (lo hi : ℤ) :
    List (Line R) → (List Bool → List (Line R))
  | [] => fun _ ↦ []
  | f :: fs =>
    routedHistoryAux lo hi (insert emptyTree f lo hi)
      (recordRouted emptyTree f lo hi (fun _ ↦ [])) fs

/-- Definition 1 (`def:lict`) node invariant with respect to a routing log `H`:
every non-null node stores a line that belongs to the lines routed through that node and achieves
the minimum value at its interval midpoint, while null nodes have no routed lines yet and every
existing node carries a line. -/
def MidpointMinInv {R : Type u} [Ring R] [LinearOrder R] (t : LiChaoTree R) (l r : ℤ)
    (H : List Bool → List (Line R)) : Prop :=
  ∀ p : List Bool,
    match subtreeAt t p with
    | .nil => H p = []
    | .node none _ _ => False
    | .node (some g) _ _ =>
      let iv := subInterval l r p
      let m := mid iv.1 iv.2
      g ∈ H p ∧ ∀ f ∈ H p, g.eval (m : R) ≤ f.eval (m : R)

private theorem midpointMinInv_empty {R : Type u} [Ring R] [LinearOrder R] (l r : ℤ) :
    MidpointMinInv (emptyTree (R := R)) l r (fun _ ↦ []) := by
  intro p
  cases p <;> rfl

private theorem midpointMinInv_insert {R : Type u} [Ring R] [LinearOrder R]
    (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) (H : List Bool → List (Line R))
    (hinv : MidpointMinInv t l r H) :
    MidpointMinInv (insert t newLine l r) l r (recordRouted t newLine l r H) := by
  fun_induction insert t newLine l r generalizing H with
  | case1 newLine l r =>
    intro p
    cases p with
    | nil =>
      have hnil : H [] = [] := hinv []
      simp [subtreeAt, subInterval, recordRouted, routedLineAt, hnil]
    | cons d rest =>
      have hnil : H (d :: rest) = [] := hinv (d :: rest)
      cases d <;> simp [subtreeAt, recordRouted, routedLineAt, hnil]
  | case2 newLine l r left right =>
    exfalso
    exact hinv []
  | case3 newLine l r cur left right hlt m lef midf winner loser hdir ih =>
    have hroot := hinv []
    simp only [subtreeAt, subInterval] at hroot
    intro p
    cases p with
    | nil =>
      simp only [subtreeAt, subInterval, recordRouted, routedLineAt]
      by_cases hmid : newLine.eval (m : R) < cur.eval (m : R)
      · have hmidf : midf = true := decide_eq_true hmid
        simp only [winner, hmidf, List.mem_cons, forall_eq_or_imp, ↓reduceDIte]
        exact ⟨Or.inl trivial, le_rfl, fun f hf ↦ le_trans hmid.le (hroot.2 f hf)⟩
      · have hmidf : midf = false := decide_eq_false hmid
        simp only [winner, hmidf, Bool.false_eq_true, List.mem_cons, forall_eq_or_imp, ↓reduceDIte]
        exact ⟨Or.inr hroot.1, not_lt.mp hmid, hroot.2⟩
    | cons d rest =>
      have hdir' :
          (decide (newLine.eval (l : R) < cur.eval (l : R)) !=
            decide (newLine.eval (mid l r : R) < cur.eval (mid l r : R))) = true := hdir
      cases d with
      | false =>
        have hleftInv : MidpointMinInv left l m (fun q ↦ H (false :: q)) :=
          fun q ↦ hinv (false :: q)
        have hstep := ih (fun q ↦ H (false :: q)) hleftInv rest
        simpa only [subtreeAt, subInterval, recordRouted, routedLineAt, hlt, ↓reduceIte, hdir',
          m, loser, midf, dite_eq_ite] using hstep
      | true =>
        have hright := hinv (true :: rest)
        simpa only [subtreeAt, subInterval, recordRouted, routedLineAt, hlt, ↓reduceIte, hdir']
          using hright
  | case4 newLine l r cur left right hlt m lef midf winner loser hdir ih =>
    have hroot := hinv []
    simp only [subtreeAt, subInterval] at hroot
    intro p
    cases p with
    | nil =>
      simp only [subtreeAt, subInterval, recordRouted, routedLineAt]
      by_cases hmid : newLine.eval (m : R) < cur.eval (m : R)
      · have hmidf : midf = true := decide_eq_true hmid
        simp only [winner, hmidf, List.mem_cons, forall_eq_or_imp, ↓reduceDIte]
        exact ⟨Or.inl trivial, le_rfl, fun f hf ↦ le_trans hmid.le (hroot.2 f hf)⟩
      · have hmidf : midf = false := decide_eq_false hmid
        simp only [winner, hmidf, Bool.false_eq_true, List.mem_cons, forall_eq_or_imp, ↓reduceDIte]
        exact ⟨Or.inr hroot.1, not_lt.mp hmid, hroot.2⟩
    | cons d rest =>
      have hdir' :
          (decide (newLine.eval (l : R) < cur.eval (l : R)) !=
            decide (newLine.eval (mid l r : R) < cur.eval (mid l r : R))) = false :=
        Bool.eq_false_iff.mpr hdir
      cases d with
      | false =>
        have hleft := hinv (false :: rest)
        simpa only [subtreeAt, subInterval, recordRouted, routedLineAt, hlt, ↓reduceIte, hdir',
          Bool.false_eq_true] using hleft
      | true =>
        have hrightInv : MidpointMinInv right (m + 1) r (fun q ↦ H (true :: q)) :=
          fun q ↦ hinv (true :: q)
        have hstep := ih (fun q ↦ H (true :: q)) hrightInv rest
        simpa only [subtreeAt, subInterval, recordRouted, routedLineAt, hlt, ↓reduceIte, hdir',
          Bool.false_eq_true, m, loser, midf, dite_eq_ite] using hstep
  | case5 newLine l r cur left right hlt m winner =>
    have hroot := hinv []
    simp only [subtreeAt, subInterval] at hroot
    intro p
    cases p with
    | nil =>
      simp only [subtreeAt, subInterval, recordRouted, routedLineAt, winner, m, dite_eq_ite]
      by_cases hmid : newLine.eval (mid l r : R) < cur.eval (mid l r : R)
      · simp only [hmid, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
        exact ⟨Or.inl trivial, le_rfl, fun f hf ↦ le_trans hmid.le (hroot.2 f hf)⟩
      · simp only [hmid, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
        exact ⟨Or.inr hroot.1, not_lt.mp hmid, hroot.2⟩
    | cons d rest =>
      have hchild := hinv (d :: rest)
      cases d <;>
        simpa only [subtreeAt, subInterval, recordRouted, routedLineAt, hlt, ↓reduceIte]
          using hchild

private theorem midpointMinInv_go {R : Type u} [Ring R] [LinearOrder R] (lo hi : ℤ)
    (t : LiChaoTree R) (H : List Bool → List (Line R)) (ls : List (Line R))
    (hinv : MidpointMinInv t lo hi H) :
    MidpointMinInv (ls.foldl (fun acc f ↦ insert acc f lo hi) t) lo hi
      (routedHistoryAux lo hi t H ls) := by
  induction ls generalizing t H with
  | nil => exact hinv
  | cons g gs ih =>
    exact ih (insert t g lo hi) (recordRouted t g lo hi H) (midpointMinInv_insert t g lo hi H hinv)

/-- **Definition 1 (`def:lict`) Midpoint-Minimum Invariant**: After inserting any sequence of
lines `ls` over `[lo, hi]`, every non-null node at path `p` stores a line routed through `p`
that achieves the minimum value at the midpoint of `subInterval lo hi p` among all lines ever
routed through `p`. -/
theorem midpoint_min_invariant {R : Type u} [Ring R] [LinearOrder R] (lo hi : ℤ)
    (ls : List (Line R)) :
    MidpointMinInv (insertList lo hi ls) lo hi (routedHistory lo hi ls) := by
  cases ls with
  | nil => exact midpointMinInv_empty lo hi
  | cons f fs =>
    exact midpointMinInv_go lo hi (insert emptyTree f lo hi)
      (recordRouted emptyTree f lo hi (fun _ ↦ [])) fs
      (midpointMinInv_insert emptyTree f lo hi (fun _ ↦ []) (midpointMinInv_empty lo hi))

/-! ### Theorem 1 (Query Correctness) -/

/-- Exact lower envelope of a list of lines at integer coordinate `x`, returning `⊤` (`+∞`) when
the list is empty. -/
@[expose]
def listLowerEnvelope {R : Type u} [Ring R] [LinearOrder R] (ls : List (Line R)) (x : ℤ) :
    WithTop R :=
  ls.foldr (fun f acc ↦ min (f.eval (x : R) : WithTop R) acc) ⊤

@[simp]
theorem listLowerEnvelope_nil {R : Type u} [Ring R] [LinearOrder R] (x : ℤ) :
    listLowerEnvelope (R := R) [] x = ⊤ :=
  rfl

@[simp]
theorem listLowerEnvelope_cons {R : Type u} [Ring R] [LinearOrder R] (f : Line R)
    (ls : List (Line R)) (x : ℤ) :
    listLowerEnvelope (f :: ls) x = min (f.eval (x : R) : WithTop R) (listLowerEnvelope ls x) :=
  rfl

theorem listLowerEnvelope_append {R : Type u} [Ring R] [LinearOrder R] (ls₁ ls₂ : List (Line R))
    (x : ℤ) :
    listLowerEnvelope (ls₁ ++ ls₂) x =
      min (listLowerEnvelope ls₁ x) (listLowerEnvelope ls₂ x) := by
  induction ls₁ with
  | nil => simp [listLowerEnvelope]
  | cons f fs ih =>
    simp only [List.cons_append, listLowerEnvelope_cons, ih, min_assoc]

theorem listLowerEnvelope_le_of_mem {R : Type u} [Ring R] [LinearOrder R] {ls : List (Line R)}
    {f : Line R} (hf : f ∈ ls) (x : ℤ) :
    listLowerEnvelope ls x ≤ (f.eval (x : R) : WithTop R) := by
  induction ls with
  | nil => cases hf
  | cons g gs ih =>
    simp only [listLowerEnvelope_cons]
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hmem)

theorem exists_mem_listLowerEnvelope_eq {R : Type u} [Ring R] [LinearOrder R]
    {ls : List (Line R)} (hne : ls ≠ []) (x : ℤ) :
    ∃ f ∈ ls, listLowerEnvelope ls x = (f.eval (x : R) : WithTop R) := by
  induction ls with
  | nil => exact (hne rfl).elim
  | cons g gs ih =>
    cases gs with
    | nil =>
      refine ⟨g, List.mem_cons_self, ?_⟩
      simp [listLowerEnvelope]
    | cons h hs =>
      obtain ⟨f, hf, hfeq⟩ := ih (List.cons_ne_nil h hs)
      simp only [listLowerEnvelope_cons, hfeq]
      rcases le_total (g.eval (x : R) : WithTop R) (f.eval (x : R) : WithTop R) with hle | hle
      · exact ⟨g, List.mem_cons_self, min_eq_left hle⟩
      · exact ⟨f, List.mem_cons_of_mem g hf, min_eq_right hle⟩

theorem listLowerEnvelope_eq_finset_inf {R : Type u} [Ring R] [LinearOrder R] [DecidableEq R]
    (ls : List (Line R)) (x : ℤ) :
    listLowerEnvelope ls x = ls.toFinset.inf (fun f ↦ (f.eval (x : R) : WithTop R)) := by
  induction ls with
  | nil => simp [listLowerEnvelope]
  | cons f fs ih =>
    simp only [listLowerEnvelope_cons, List.toFinset_cons, Finset.inf_insert, ih]

private theorem min_winner_loser_eq {R : Type u} [Ring R] [LinearOrder R]
    (cur newLine : Line R) (b : Bool) (x : ℤ) :
    min ((if b = true then newLine else cur).eval (x : R) : WithTop R)
      ((if b = true then cur else newLine).eval (x : R) : WithTop R) =
      min (cur.eval (x : R) : WithTop R) (newLine.eval (x : R) : WithTop R) := by
  cases b
  · rfl
  · exact min_comm _ _

/-- Compositional single-insertion correctness: inserting `newLine` into ANY Li-Chao tree `t`
over `[l, r]` updates the query result at every integer `x ∈ [l, r]` to
`min (query t l r x) (newLine.eval x)`. -/
theorem query_insert {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (t : LiChaoTree R) (newLine : Line R) (l r x : ℤ) (hlx : l ≤ x) (hxr : x ≤ r) :
    query (insert t newLine l r) l r x =
      min (query t l r x) (newLine.eval (x : R) : WithTop R) := by
  fun_induction insert t newLine l r with
  | case1 newLine l r =>
    by_cases hlt : l < r
    · rw [query_node_of_lt _ _ _ hlt, query_nil]
      by_cases hx : x ≤ mid l r <;> simp [hx]
    · rw [query_node_of_not_lt _ _ _ hlt, query_nil]
      simp
  | case2 newLine l r left right =>
    by_cases hlt : l < r
    · rw [query_node_of_lt _ _ _ hlt, query_node_of_lt _ _ _ hlt]
      by_cases hx : x ≤ mid l r <;> simp [hx, min_comm]
    · rw [query_node_of_not_lt _ _ _ hlt, query_node_of_not_lt _ _ _ hlt]
      simp
  | case3 newLine l r cur left right hlt m lef midf winner loser hdir ih =>
    have hdom := (routing_domination_step cur newLine hlt).1 hdir
    have hwl := min_winner_loser_eq cur newLine midf x
    rw [query_node_of_lt _ _ _ hlt, query_node_of_lt _ _ _ hlt]
    simp only [evalOpt_some]
    by_cases hx : x ≤ mid l r
    · simp only [hx, ↓reduceIte]
      rw [ih hlx hx]
      calc
        min (winner.eval (x : R) : WithTop R)
            (min (query left l m x) (loser.eval (x : R) : WithTop R))
          = min (min (winner.eval (x : R) : WithTop R) (loser.eval (x : R) : WithTop R))
              (query left l m x) := by
            rw [min_comm (query left l m x), ← min_assoc]
        _ = min (min (cur.eval (x : R) : WithTop R) (newLine.eval (x : R) : WithTop R))
              (query left l m x) := by
            simp only [winner, loser, dite_eq_ite]
            rw [hwl]
        _ = min (min (cur.eval (x : R) : WithTop R) (query left l m x))
              (newLine.eval (x : R) : WithTop R) := by
            rw [min_assoc, min_comm (newLine.eval (x : R) : WithTop R), ← min_assoc]
    · simp only [hx, ↓reduceIte]
      have hmx : m ≤ x := le_of_lt (not_le.mp hx)
      have hle : (winner.eval (x : R) : WithTop R) ≤ (loser.eval (x : R) : WithTop R) :=
        WithTop.coe_le_coe.mpr (hdom x hmx)
      calc
        min (winner.eval (x : R) : WithTop R) (query right (m + 1) r x)
          = min (min (winner.eval (x : R) : WithTop R) (loser.eval (x : R) : WithTop R))
              (query right (m + 1) r x) := by
            rw [min_eq_left hle]
        _ = min (min (cur.eval (x : R) : WithTop R) (newLine.eval (x : R) : WithTop R))
              (query right (m + 1) r x) := by
            simp only [winner, loser, dite_eq_ite]
            rw [hwl]
        _ = min (min (cur.eval (x : R) : WithTop R) (query right (m + 1) r x))
              (newLine.eval (x : R) : WithTop R) := by
            rw [min_assoc, min_comm (newLine.eval (x : R) : WithTop R), ← min_assoc]
  | case4 newLine l r cur left right hlt m lef midf winner loser hdir ih =>
    have hdir' : (lef != midf) = false := Bool.eq_false_iff.mpr hdir
    have hdom := (routing_domination_step cur newLine hlt).2 hdir'
    have hwl := min_winner_loser_eq cur newLine midf x
    rw [query_node_of_lt _ _ _ hlt, query_node_of_lt _ _ _ hlt]
    simp only [evalOpt_some]
    by_cases hx : x ≤ mid l r
    · simp only [hx, ↓reduceIte]
      have hle : (winner.eval (x : R) : WithTop R) ≤ (loser.eval (x : R) : WithTop R) :=
        WithTop.coe_le_coe.mpr (hdom x hlx hx)
      calc
        min (winner.eval (x : R) : WithTop R) (query left l m x)
          = min (min (winner.eval (x : R) : WithTop R) (loser.eval (x : R) : WithTop R))
              (query left l m x) := by
            rw [min_eq_left hle]
        _ = min (min (cur.eval (x : R) : WithTop R) (newLine.eval (x : R) : WithTop R))
              (query left l m x) := by
            simp only [winner, loser, dite_eq_ite]
            rw [hwl]
        _ = min (min (cur.eval (x : R) : WithTop R) (query left l m x))
              (newLine.eval (x : R) : WithTop R) := by
            rw [min_assoc, min_comm (newLine.eval (x : R) : WithTop R), ← min_assoc]
    · simp only [hx, ↓reduceIte]
      have hm1x : m + 1 ≤ x := by omega
      rw [ih hm1x hxr]
      calc
        min (winner.eval (x : R) : WithTop R)
            (min (query right (m + 1) r x) (loser.eval (x : R) : WithTop R))
          = min (min (winner.eval (x : R) : WithTop R) (loser.eval (x : R) : WithTop R))
              (query right (m + 1) r x) := by
            rw [min_comm (query right (m + 1) r x), ← min_assoc]
        _ = min (min (cur.eval (x : R) : WithTop R) (newLine.eval (x : R) : WithTop R))
              (query right (m + 1) r x) := by
            simp only [winner, loser, dite_eq_ite]
            rw [hwl]
        _ = min (min (cur.eval (x : R) : WithTop R) (query right (m + 1) r x))
              (newLine.eval (x : R) : WithTop R) := by
            rw [min_assoc, min_comm (newLine.eval (x : R) : WithTop R), ← min_assoc]
  | case5 newLine l r cur left right hlt m winner =>
    have heq : l = r := le_antisymm (le_trans hlx hxr) (not_lt.mp hlt)
    have hxl : x = l := le_antisymm (heq ▸ hxr) hlx
    have hm : mid l r = x := by
      rw [← heq, mid_self, hxl]
    rw [query_node_of_not_lt _ _ _ hlt, query_node_of_not_lt _ _ _ hlt]
    simp only [evalOpt_some, winner, m, hm, dite_eq_ite]
    by_cases hcmp : newLine.eval (x : R) < cur.eval (x : R)
    · simp only [hcmp, ↓reduceIte]
      exact (min_eq_right (WithTop.coe_le_coe.mpr hcmp.le)).symm
    · simp only [hcmp, ↓reduceIte]
      exact (min_eq_left (WithTop.coe_le_coe.mpr (not_lt.mp hcmp))).symm

private theorem query_foldl_insert {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (t : LiChaoTree R) (lo hi x : ℤ) (ls : List (Line R))
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (ls.foldl (fun acc f ↦ insert acc f lo hi) t) lo hi x =
      min (query t lo hi x) (listLowerEnvelope ls x) := by
  induction ls generalizing t with
  | nil => simp [listLowerEnvelope]
  | cons f fs ih =>
    simp only [List.foldl_cons, listLowerEnvelope_cons]
    rw [ih, query_insert t f lo hi x hlo hhi, min_assoc]

/-- **Theorem 1 (`thm:query-correct`, Query Correctness)**: For any list of lines `ls` inserted
over `[lo, hi]` and any integer query coordinate `x ∈ [lo, hi]`, the value returned by `query`
equals the exact lower envelope `min_{f ∈ ls} f(x)` (or `⊤` if `ls` is empty). -/
theorem query_insertList {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (lo hi x : ℤ) (ls : List (Line R)) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (insertList lo hi ls) lo hi x = listLowerEnvelope ls x := by
  rw [insertList_eq_foldl, query_foldl_insert emptyTree lo hi x ls hlo hhi, query_emptyTree,
    min_top_left]

/-- Nonempty concrete specification of **Theorem 1 (`thm:query-correct`)**: for any nonempty list
`ls` and `x ∈ [lo, hi]`, `query` equals `f*(x)` for a minimizing line `f* ∈ ls`. -/
theorem query_insertList_min_spec {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (lo hi x : ℤ) {ls : List (Line R)} (hne : ls ≠ []) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ f ∈ ls,
      query (insertList lo hi ls) lo hi x = (f.eval (x : R) : WithTop R) ∧
        ∀ g ∈ ls, f.eval (x : R) ≤ g.eval (x : R) := by
  obtain ⟨f, hf, hfeq⟩ := exists_mem_listLowerEnvelope_eq hne x
  refine ⟨f, hf, ?_, ?_⟩
  · rw [query_insertList lo hi x ls hlo hhi, hfeq]
  · intro g hg
    have hle := listLowerEnvelope_le_of_mem hg x
    rw [hfeq] at hle
    exact WithTop.coe_le_coe.mp hle

/-- Non-emptiness of the image of evaluated line values for a nonempty list of lines. -/
theorem image_eval_nonempty {R : Type u} [Ring R] [DecidableEq R]
    {ls : List (Line R)} (hne : ls ≠ []) (x : ℤ) :
    (ls.toFinset.image (fun f ↦ f.eval (x : R))).Nonempty := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil ls hne
  exact ⟨f.eval (x : R), Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr hf, rfl⟩⟩

/-- **Theorem 1 (`thm:query-correct`)** expressed directly via `Finset.min'` of `{k_i x + b_i}`. -/
theorem query_insertList_eq_finset_min' {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq R] (lo hi x : ℤ) {ls : List (Line R)} (hne : ls ≠ [])
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (insertList lo hi ls) lo hi x =
      (((ls.toFinset.image (fun f ↦ f.eval (x : R))).min' (image_eval_nonempty hne x) : R) :
        WithTop R) := by
  obtain ⟨f, hf, hq, hmin⟩ := query_insertList_min_spec lo hi x hne hlo hhi
  rw [hq]
  congr 1
  apply le_antisymm
  · exact Finset.le_min' _ _ _ (fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
      exact hmin g (List.mem_toFinset.mp hg))
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr hf, rfl⟩)

/-- **Remark (duplicate lines)**: Inserting a line already present in `ls` does not change any
query answer over `[lo, hi]`. -/
theorem query_insert_duplicate {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (lo hi x : ℤ) {ls : List (Line R)} {f : Line R} (hf : f ∈ ls) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (insert (insertList lo hi ls) f lo hi) lo hi x =
      query (insertList lo hi ls) lo hi x := by
  rw [query_insert _ f lo hi x hlo hhi, query_insertList lo hi x ls hlo hhi]
  exact min_eq_left (listLowerEnvelope_le_of_mem hf x)

/-- **Introduction (maximum queries by negation)**: Negating all line parameters turns a minimum
Li-Chao query into the negative of the maximum value `max_{f ∈ ls} f(x)`. -/
theorem max_query_via_negation {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (lo hi x : ℤ) {ls : List (Line R)} (hne : ls ≠ []) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ f ∈ ls,
      query (insertList lo hi (ls.map Neg.neg)) lo hi x = (((-f.eval (x : R)) : R) : WithTop R) ∧
        ∀ g ∈ ls, g.eval (x : R) ≤ f.eval (x : R) := by
  have hne' : ls.map Neg.neg ≠ [] := by simp [hne]
  obtain ⟨h, hh, hq, hmin⟩ := query_insertList_min_spec lo hi x hne' hlo hhi
  rcases List.mem_map.mp hh with ⟨f, hf, rfl⟩
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [Line.eval_neg] using hq
  · intro g hg
    have hle := hmin (-g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    simp only [Line.eval_neg] at hle
    exact neg_le_neg_iff.mp hle

/-- **Remark (non-integer queries)**: Rescaling real lines onto a `GridDomain` `D` of precision
`ε > 0` computes the exact lower envelope at every grid coordinate `D.point u` (`0 ≤ u < C`). -/
theorem grid_query_correct (D : GridDomain) (ls : List (Line ℝ)) {u : ℤ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ D.maxIdx) :
    D.queryAt (ls.foldl (fun t f ↦ D.insertLine t f) emptyTree) u =
      ls.foldr (fun f acc ↦ min (f.eval (D.point u) : WithTop ℝ) acc) ⊤ := by
  have hfold :
      ls.foldl (fun t f ↦ D.insertLine t f) emptyTree =
        insertList 0 D.maxIdx (ls.map D.rescaleLine) := by
    rw [insertList_eq_foldl, List.foldl_map]
    simp only [GridDomain.insertLine_eq]
  rw [GridDomain.queryAt_eq, hfold, query_insertList 0 D.maxIdx u (ls.map D.rescaleLine) hu0 hu1]
  clear hfold
  induction ls with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, listLowerEnvelope_cons, GridDomain.rescaleLine_eval, List.foldr_cons]
    rw [ih]

/-! ### Lemma 3 (Segment Insertion Correctness) -/

/-- Exact lower envelope at integer coordinate `x` over all line segments in `segs` active at `x`,
returning `⊤` (`+∞`) when no segment covers `x`. -/
@[expose]
def segmentLowerEnvelope {R : Type u} [Ring R] [LinearOrder R] (segs : List (LineSegment R))
    (x : ℤ) : WithTop R :=
  segs.foldr
    (fun s acc ↦ if s.activeAt x then min (s.line.eval (x : R) : WithTop R) acc else acc) ⊤

@[simp]
theorem segmentLowerEnvelope_nil {R : Type u} [Ring R] [LinearOrder R] (x : ℤ) :
    segmentLowerEnvelope (R := R) [] x = ⊤ :=
  rfl

@[simp]
theorem segmentLowerEnvelope_cons {R : Type u} [Ring R] [LinearOrder R] (s : LineSegment R)
    (segs : List (LineSegment R)) (x : ℤ) :
    segmentLowerEnvelope (s :: segs) x =
      if s.activeAt x then
        min (s.line.eval (x : R) : WithTop R) (segmentLowerEnvelope segs x)
      else
        segmentLowerEnvelope segs x :=
  rfl

theorem segmentLowerEnvelope_le_of_mem {R : Type u} [Ring R] [LinearOrder R]
    {segs : List (LineSegment R)} {s : LineSegment R} (hs : s ∈ segs) {x : ℤ}
    (hact : s.activeAt x) :
    segmentLowerEnvelope segs x ≤ (s.line.eval (x : R) : WithTop R) := by
  induction segs with
  | nil => cases hs
  | cons s₀ ss ih =>
    simp only [segmentLowerEnvelope_cons]
    rcases List.mem_cons.mp hs with rfl | hmem
    · simp only [hact, ↓reduceIte]
      exact min_le_left _ _
    · by_cases h0 : s₀.activeAt x
      · simp only [h0, ↓reduceIte]
        exact le_trans (min_le_right _ _) (ih hmem)
      · simp only [h0, ↓reduceIte]
        exact ih hmem

theorem segmentLowerEnvelope_eq_top_of_none_active {R : Type u} [Ring R] [LinearOrder R]
    {segs : List (LineSegment R)} {x : ℤ} (hnone : ∀ s ∈ segs, ¬ s.activeAt x) :
    segmentLowerEnvelope segs x = ⊤ := by
  induction segs with
  | nil => rfl
  | cons s₀ ss ih =>
    have h0 : ¬ s₀.activeAt x := hnone s₀ List.mem_cons_self
    simp only [segmentLowerEnvelope_cons, h0, ↓reduceIte]
    exact ih (fun s hs ↦ hnone s (List.mem_cons_of_mem s₀ hs))

theorem exists_mem_segmentLowerEnvelope_eq {R : Type u} [Ring R] [LinearOrder R]
    {segs : List (LineSegment R)} {x : ℤ} (hact : ∃ s ∈ segs, s.activeAt x) :
    ∃ s ∈ segs, s.activeAt x ∧ segmentLowerEnvelope segs x = (s.line.eval (x : R) : WithTop R) := by
  induction segs with
  | nil =>
    rcases hact with ⟨_, hmem, _⟩
    cases hmem
  | cons s₀ ss ih =>
    by_cases hrest : ∃ s ∈ ss, s.activeAt x
    · obtain ⟨s, hs, hsact, hseq⟩ := ih hrest
      by_cases h0 : s₀.activeAt x
      · simp only [segmentLowerEnvelope_cons, h0, ↓reduceIte, hseq]
        rcases le_total (s₀.line.eval (x : R) : WithTop R)
            (s.line.eval (x : R) : WithTop R) with hle | hle
        · exact ⟨s₀, List.mem_cons_self, h0, min_eq_left hle⟩
        · exact ⟨s, List.mem_cons_of_mem s₀ hs, hsact, min_eq_right hle⟩
      · simp only [segmentLowerEnvelope_cons, h0, ↓reduceIte, hseq]
        exact ⟨s, List.mem_cons_of_mem s₀ hs, hsact, rfl⟩
    · have h0 : s₀.activeAt x := by
        rcases hact with ⟨s, hs, hsact⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hsact
        · exact (hrest ⟨s, hmem, hsact⟩).elim
      have hss_top : segmentLowerEnvelope ss x = ⊤ :=
        segmentLowerEnvelope_eq_top_of_none_active (fun s hs ha ↦ hrest ⟨s, hs, ha⟩)
      refine ⟨s₀, List.mem_cons_self, h0, ?_⟩
      simp [segmentLowerEnvelope_cons, h0, hss_top]

/-- Compositional single-segment insertion correctness: inserting a line segment `(f, [xl, xr])`
into ANY Li-Chao tree `t` over `[l, r]` updates the query result at `x ∈ [l, r]` to
`min (query t l r x) (f.eval x)` when `xl ≤ x ≤ xr`, and leaves it unchanged outside `[xl, xr]`. -/
theorem query_segmentInsert {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (t : LiChaoTree R) (f : Line R) (l r xl xr x : ℤ) (hlx : l ≤ x) (hxr : x ≤ r) :
    query (segmentInsert t f l r xl xr) l r x =
      if xl ≤ x ∧ x ≤ xr then
        min (query t l r x) (f.eval (x : R) : WithTop R)
      else
        query t l r x := by
  fun_induction segmentInsert t f l r xl xr with
  | case1 t l r hdisj =>
    have hnot : ¬ (xl ≤ x ∧ x ≤ xr) := by omega
    simp [hnot]
  | case2 t l r hdisj hcov =>
    have hin : xl ≤ x ∧ x ≤ xr := by omega
    simp only [hin, and_self, ↓reduceIte]
    exact query_insert t f l r x hlx hxr
  | case3 l r hdisj hcov hlt m ihL ihR =>
    rw [query_node_of_lt _ _ _ hlt, query_nil]
    simp only [evalOpt_none]
    by_cases hx : x ≤ mid l r
    · simp only [hx, ↓reduceIte]
      rw [ihL hlx hx]
      by_cases hin : xl ≤ x ∧ x ≤ xr <;> simp [hin]
    · simp only [hx, ↓reduceIte]
      have hm1x : m + 1 ≤ x := by omega
      rw [ihR hm1x hxr]
      by_cases hin : xl ≤ x ∧ x ≤ xr <;> simp [hin]
  | case4 l r hdisj hcov hlt m ol left right ihL ihR =>
    rw [query_node_of_lt _ _ _ hlt, query_node_of_lt _ _ _ hlt]
    by_cases hx : x ≤ mid l r
    · simp only [hx, ↓reduceIte]
      rw [ihL hlx hx]
      by_cases hin : xl ≤ x ∧ x ≤ xr
      · simp only [hin, and_self, ↓reduceIte, min_assoc, m]
      · simp only [hin, ↓reduceIte, m]
    · simp only [hx, ↓reduceIte]
      have hm1x : m + 1 ≤ x := by omega
      rw [ihR hm1x hxr]
      by_cases hin : xl ≤ x ∧ x ≤ xr
      · simp only [hin, and_self, ↓reduceIte, min_assoc, m]
      · simp only [hin, ↓reduceIte, m]
  | case5 t l r hdisj hcov hlt =>
    exfalso
    omega

private theorem query_foldl_segmentInsert {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (t : LiChaoTree R) (lo hi x : ℤ) (segs : List (LineSegment R))
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (segs.foldl (fun acc s ↦ segmentInsert acc s.line lo hi s.left s.right) t) lo hi x =
      min (query t lo hi x) (segmentLowerEnvelope segs x) := by
  induction segs generalizing t with
  | nil => simp [segmentLowerEnvelope]
  | cons s ss ih =>
    simp only [List.foldl_cons, segmentLowerEnvelope_cons]
    rw [ih, query_segmentInsert t s.line lo hi s.left s.right x hlo hhi]
    by_cases hact : s.activeAt x
    · have h1 : s.left ≤ x := hact.1
      have h2 : x ≤ s.right := hact.2
      simp only [hact, h1, h2, and_self, ↓reduceIte, min_assoc]
    · have hact' : ¬ (s.left ≤ x ∧ x ≤ s.right) := hact
      simp only [hact, hact', ↓reduceIte]

/-- **Lemma 3 (`lem:segment-correct`, Segment Insertion Correctness)**: Algorithm 3 correctly
maintains the exact lower envelope over any sequence of line segments `segs` at every integer
coordinate `x ∈ [lo, hi]`. -/
theorem query_segmentInsertList {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (lo hi x : ℤ) (segs : List (LineSegment R)) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    query (segmentInsertList lo hi segs) lo hi x = segmentLowerEnvelope segs x := by
  rw [segmentInsertList_eq_foldl, query_foldl_segmentInsert emptyTree lo hi x segs hlo hhi,
    query_emptyTree, min_top_left]

/-- Concrete witness specification of **Lemma 3 (`lem:segment-correct`)**: whenever at least one
segment in `segs` is active at `x ∈ [lo, hi]`, `query` equals `s*.line.eval x` for an active
minimizing segment `s* ∈ segs`. -/
theorem query_segmentInsertList_min_spec {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (lo hi x : ℤ) {segs : List (LineSegment R)}
    (hact : ∃ s ∈ segs, s.activeAt x) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ s ∈ segs, s.activeAt x ∧
      query (segmentInsertList lo hi segs) lo hi x = (s.line.eval (x : R) : WithTop R) ∧
        ∀ s' ∈ segs, s'.activeAt x → s.line.eval (x : R) ≤ s'.line.eval (x : R) := by
  obtain ⟨s, hs, hsact, hseq⟩ := exists_mem_segmentLowerEnvelope_eq hact
  refine ⟨s, hs, hsact, ?_, ?_⟩
  · rw [query_segmentInsertList lo hi x segs hlo hhi, hseq]
  · intro s' hs' hs'act
    have hle := segmentLowerEnvelope_le_of_mem hs' hs'act
    rw [hseq] at hle
    exact WithTop.coe_le_coe.mp hle

/-- Precision-`ε` segment insertion correctness on a `GridDomain` `D`. -/
theorem grid_segment_query_correct (D : GridDomain) (segs : List (LineSegment ℝ)) {u : ℤ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ D.maxIdx) :
    D.queryAt (segs.foldl (fun t s ↦ D.insertSegment t s.line s.left s.right) emptyTree) u =
      segs.foldr
        (fun s acc ↦ if s.activeAt u then min (s.line.eval (D.point u) : WithTop ℝ) acc else acc)
        ⊤ := by
  let fMap : LineSegment ℝ → LineSegment ℝ := fun s ↦ ⟨D.rescaleLine s.line, s.left, s.right⟩
  have hfold :
      segs.foldl (fun t s ↦ D.insertSegment t s.line s.left s.right) emptyTree =
        segmentInsertList 0 D.maxIdx (segs.map fMap) := by
    rw [segmentInsertList_eq_foldl, List.foldl_map]
    simp only [GridDomain.insertSegment_eq, fMap]
  rw [GridDomain.queryAt_eq, hfold, query_segmentInsertList 0 D.maxIdx u (segs.map fMap) hu0 hu1]
  clear hfold
  induction segs with
  | nil => rfl
  | cons s ss ih =>
    have hact : (fMap s).activeAt u ↔ s.activeAt u := Iff.rfl
    simp only [List.map_cons, segmentLowerEnvelope_cons, hact, fMap, GridDomain.rescaleLine_eval,
      List.foldr_cons]
    rw [ih]

end Papers.arxiv_2603_07948
