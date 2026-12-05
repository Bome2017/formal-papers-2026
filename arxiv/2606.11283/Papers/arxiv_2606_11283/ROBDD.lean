module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Reduced Ordered Binary Decision Diagrams (rOBDD) (arXiv:2606.11283)

Formalization of reduced ordered binary decision diagrams (Appendix A.2, `main.tex:970-1088`) and
Lemma 3 (`lem:scope_computation`, `main.tex:370-372`) from Ghazi et al. (`arXiv:2606.11283`).

## Main definitions

* `OBDD`: ordered binary decision diagram over `Domain d` with variable ordering `order`.
* `OBDD.evalNode`, `OBDD.eval`: Boolean function evaluation of an OBDD.
* `OBDD.IsReduced`: reducedness (all internal nodes reachable, no redundant tests, no duplicate
  nonterminals).
* `OBDD.usedVars`, `OBDD.size`: variables appearing in an OBDD and total node count.
* `monotoneDisj`, `marginalQuery`, `rangeQuery`: the three benchmark query classes from
  Appendix A.2 (`main.tex:1083-1087`) and their `O(d)`-size OBDD constructions.

## Main results

* `OBDD.evalNode_injective_of_isReduced`: distinct nodes in a reduced OBDD compute distinct
  Boolean functions.
* `scope_eq_usedVars_of_isReduced` (`lem:scope_computation`): the scope of `f` equals the set of
  variables appearing in any reduced OBDD computing `f`.
* `exists_robdd_monotoneDisj`, `exists_robdd_marginalQuery`, `exists_obdd_rangeQuery`: `O(d)` OBDD
  size bounds for monotone disjunctions, marginals, and lexicographic range queries.
* `majority3_robdd_witness`: non-vacuity witness formalizing the 3-variable Majority rOBDD from
  Figure 1 (`main.tex:973-1069`).
-/

public section

namespace Papers.arxiv_2606_11283

/-! ### Ordered Binary Decision Diagrams -/

/-- An Ordered Binary Decision Diagram (OBDD) over `d` Boolean variables with variable ordering
`order : Equiv.Perm (Fin d)`. Internal nodes are indexed by `Fin numInternal` and terminals by
`Bool` (`Sum.inr false` = `0`, `Sum.inr true` = `1`). -/
structure OBDD (d : ℕ) where
  /-- Variable permutation `π`; rank of variable `i` is `order.symm i`. -/
  order : Equiv.Perm (Fin d)
  /-- Number of internal decision nodes. -/
  numInternal : ℕ
  /-- Root node (internal or terminal). -/
  root : Fin numInternal ⊕ Bool
  /-- Variable index tested at each internal node. -/
  var : Fin numInternal → Fin d
  /-- Low (`0`-branch) child of each internal node. -/
  lo : Fin numInternal → Fin numInternal ⊕ Bool
  /-- High (`1`-branch) child of each internal node. -/
  hi : Fin numInternal → Fin numInternal ⊕ Bool
  /-- Low edges strictly increase variable rank under `order`. -/
  lo_ordered : ∀ u v, lo u = Sum.inl v → order.symm (var u) < order.symm (var v)
  /-- High edges strictly increase variable rank under `order`. -/
  hi_ordered : ∀ u v, hi u = Sum.inl v → order.symm (var u) < order.symm (var v)

namespace OBDD

variable {d : ℕ}

/-- Rank (level) of a node in an OBDD: `order.symm (var u)` for internal nodes, `d` for
terminals. -/
@[expose] def level (B : OBDD d) : Fin B.numInternal ⊕ Bool → ℕ
  | Sum.inl u => (B.order.symm (B.var u)).val
  | Sum.inr _ => d

theorem level_le (B : OBDD d) (p : Fin B.numInternal ⊕ Bool) : B.level p ≤ d := by
  cases p with
  | inl u => exact (B.order.symm (B.var u)).isLt.le
  | inr _ => exact le_rfl

theorem level_lt_lo (B : OBDD d) (u : Fin B.numInternal) :
    B.level (Sum.inl u) < B.level (B.lo u) := by
  cases h : B.lo u with
  | inl v => exact B.lo_ordered u v h
  | inr _ => exact (B.order.symm (B.var u)).isLt

theorem level_lt_hi (B : OBDD d) (u : Fin B.numInternal) :
    B.level (Sum.inl u) < B.level (B.hi u) := by
  cases h : B.hi u with
  | inl v => exact B.hi_ordered u v h
  | inr _ => exact (B.order.symm (B.var u)).isLt

/-- Total node size of an OBDD (`numInternal + 2`, counting the two terminals `0` and `1`). -/
@[expose] def size (B : OBDD d) : ℕ := B.numInternal + 2

/-- Evaluate an OBDD starting from node `p` on input `x : Domain d`. -/
def evalNode (B : OBDD d) (x : Domain d) : Fin B.numInternal ⊕ Bool → Bool
  | Sum.inr b => b
  | Sum.inl u =>
    if x (B.var u) then B.evalNode x (B.hi u) else B.evalNode x (B.lo u)
termination_by p => d - B.level p
decreasing_by
  · have h1 := B.level_lt_hi u
    have h2 := B.level_le (B.hi u)
    omega
  · have h1 := B.level_lt_lo u
    have h2 := B.level_le (B.lo u)
    omega

@[simp] theorem evalNode_inr (B : OBDD d) (x : Domain d) (b : Bool) :
    B.evalNode x (Sum.inr b) = b := by
  rw [evalNode]

theorem evalNode_inl (B : OBDD d) (x : Domain d) (u : Fin B.numInternal) :
    B.evalNode x (Sum.inl u) =
      if x (B.var u) then B.evalNode x (B.hi u) else B.evalNode x (B.lo u) := by
  rw [evalNode]

/-- Boolean function computed by an OBDD. -/
def eval (B : OBDD d) (x : Domain d) : Bool :=
  B.evalNode x B.root

/-- Reachability from the root of an OBDD. -/
inductive Reachable (B : OBDD d) : Fin B.numInternal ⊕ Bool → Prop
  | root : Reachable B B.root
  | lo {u : Fin B.numInternal} : Reachable B (Sum.inl u) → Reachable B (B.lo u)
  | hi {u : Fin B.numInternal} : Reachable B (Sum.inl u) → Reachable B (B.hi u)

/-- An OBDD is reduced if all internal nodes are reachable from the root, no internal node is a
redundant test (`lo u = hi u`), and no two distinct internal nodes share `(var, lo, hi)`
(Appendix A.2, `main.tex:1073-1077`). -/
structure IsReduced (B : OBDD d) : Prop where
  /-- Every internal node is reachable from the root. -/
  all_reachable : ∀ u : Fin B.numInternal, B.Reachable (Sum.inl u)
  /-- No redundant tests (`lo u ≠ hi u`). -/
  no_redundant : ∀ u : Fin B.numInternal, B.lo u ≠ B.hi u
  /-- No duplicate nonterminals. -/
  no_duplicate : ∀ u v : Fin B.numInternal,
    B.var u = B.var v → B.lo u = B.lo v → B.hi u = B.hi v → u = v

/-- Set of variable indices appearing at internal nodes of `B`. -/
def usedVars (B : OBDD d) : Finset (Fin d) :=
  Finset.univ.image B.var

theorem mem_usedVars {B : OBDD d} {i : Fin d} :
    i ∈ B.usedVars ↔ ∃ u : Fin B.numInternal, B.var u = i := by
  simp [usedVars]

/-- Evaluating from node `p` depends only on variables with rank at least `level p`. -/
theorem evalNode_congr_ge_level (B : OBDD d) {x y : Domain d}
    (p : Fin B.numInternal ⊕ Bool)
    (h : ∀ i : Fin d, B.level p ≤ (B.order.symm i).val → x i = y i) :
    B.evalNode x p = B.evalNode y p := by
  induction hk : d - B.level p using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    cases p with
    | inr b => simp
    | inl u =>
      rw [evalNode_inl, evalNode_inl]
      have hvar : x (B.var u) = y (B.var u) := h (B.var u) le_rfl
      rw [hvar]
      split_ifs
      · refine ih (d - B.level (B.hi u)) ?_ (B.hi u) ?_ rfl
        · have h1 := B.level_lt_hi u
          have h2 := B.level_le (B.hi u)
          omega
        · intro i hi
          exact h i (le_trans (B.level_lt_hi u).le hi)
      · refine ih (d - B.level (B.lo u)) ?_ (B.lo u) ?_ rfl
        · have h1 := B.level_lt_lo u
          have h2 := B.level_le (B.lo u)
          omega
        · intro i hi
          exact h i (le_trans (B.level_lt_lo u).le hi)

private theorem evalNode_update_of_level_lt (B : OBDD d) (u : Fin B.numInternal)
    (x : Domain d) (b : Bool) (w : Fin B.numInternal ⊕ Bool)
    (hw : B.level (Sum.inl u) < B.level w) :
    B.evalNode (Function.update x (B.var u) b) w = B.evalNode x w := by
  refine B.evalNode_congr_ge_level w fun i hi ↦ ?_
  have hne : i ≠ B.var u := by
    intro heq
    subst heq
    change (B.order.symm (B.var u)).val < B.level w at hw
    omega
  exact Function.update_of_ne hne b x

/-- In a reduced OBDD, distinct nodes evaluate to distinct Boolean functions. -/
theorem evalNode_injective_of_isReduced {B : OBDD d} (hred : B.IsReduced)
    {p q : Fin B.numInternal ⊕ Bool} (hpq : p ≠ q) :
    ∃ x : Domain d, B.evalNode x p ≠ B.evalNode x q := by
  induction hk : d - min (B.level p) (B.level q) using Nat.strong_induction_on
      generalizing p q with
  | ind k ih =>
    cases p with
    | inr b₁ =>
      cases q with
      | inr b₂ =>
        refine ⟨fun _ ↦ false, ?_⟩
        simpa using hpq
      | inl v =>
        obtain ⟨x, hx⟩ := ih (d - min (B.level (B.lo v)) (B.level (B.hi v))) (by
          have h1 := B.level_lt_lo v
          have h2 := B.level_lt_hi v
          have h3 : B.level (Sum.inl v) < d := (B.order.symm (B.var v)).isLt
          have h5 : B.level (Sum.inr b₁) = d := rfl
          omega) (hred.no_redundant v) rfl
        by_cases hlo : b₁ = B.evalNode x (B.lo v)
        · refine ⟨Function.update x (B.var v) true, ?_⟩
          rw [evalNode_inr, evalNode_inl, Function.update_self]
          simp only [↓reduceIte]
          rw [B.evalNode_update_of_level_lt v x true (B.hi v) (B.level_lt_hi v)]
          intro hEq
          exact hx (hlo.symm.trans hEq)
        · refine ⟨Function.update x (B.var v) false, ?_⟩
          rw [evalNode_inr, evalNode_inl, Function.update_self]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [B.evalNode_update_of_level_lt v x false (B.lo v) (B.level_lt_lo v)]
          exact hlo
    | inl u =>
      cases q with
      | inr b₂ =>
        obtain ⟨x, hx⟩ := ih (d - min (B.level (B.lo u)) (B.level (B.hi u))) (by
          have h1 := B.level_lt_lo u
          have h2 := B.level_lt_hi u
          have h3 : B.level (Sum.inl u) < d := (B.order.symm (B.var u)).isLt
          have h5 : B.level (Sum.inr b₂) = d := rfl
          omega) (hred.no_redundant u) rfl
        by_cases hlo : B.evalNode x (B.lo u) = b₂
        · refine ⟨Function.update x (B.var u) true, ?_⟩
          rw [evalNode_inl, evalNode_inr, Function.update_self]
          simp only [↓reduceIte]
          rw [B.evalNode_update_of_level_lt u x true (B.hi u) (B.level_lt_hi u)]
          intro hEq
          exact hx (hlo.trans hEq.symm)
        · refine ⟨Function.update x (B.var u) false, ?_⟩
          rw [evalNode_inl, evalNode_inr, Function.update_self]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [B.evalNode_update_of_level_lt u x false (B.lo u) (B.level_lt_lo u)]
          exact hlo
      | inl v =>
        rcases lt_trichotomy (B.level (Sum.inl u)) (B.level (Sum.inl v)) with hlt | heq | hgt
        · obtain ⟨x, hx⟩ := ih (d - min (B.level (B.lo u)) (B.level (B.hi u))) (by
            have h1 := B.level_lt_lo u
            have h2 := B.level_lt_hi u
            have h3 : B.level (Sum.inl u) < d := (B.order.symm (B.var u)).isLt
            omega) (hred.no_redundant u) rfl
          by_cases hlo : B.evalNode x (B.lo u) = B.evalNode x (Sum.inl v)
          · refine ⟨Function.update x (B.var u) true, ?_⟩
            rw [evalNode_inl, Function.update_self]
            simp only [↓reduceIte]
            rw [B.evalNode_update_of_level_lt u x true (B.hi u) (B.level_lt_hi u),
              B.evalNode_update_of_level_lt u x true (Sum.inl v) hlt]
            intro hEq
            exact hx (hlo.trans hEq.symm)
          · refine ⟨Function.update x (B.var u) false, ?_⟩
            rw [evalNode_inl, Function.update_self]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [B.evalNode_update_of_level_lt u x false (B.lo u) (B.level_lt_lo u),
              B.evalNode_update_of_level_lt u x false (Sum.inl v) hlt]
            exact hlo
        · have hvar : B.var u = B.var v := B.order.symm.injective (Fin.ext heq)
          have huv : u ≠ v := fun h ↦ hpq (congrArg Sum.inl h)
          by_cases hlo : B.lo u = B.lo v
          · have hhi : B.hi u ≠ B.hi v := fun h ↦ huv (hred.no_duplicate u v hvar hlo h)
            obtain ⟨x, hx⟩ := ih (d - min (B.level (B.hi u)) (B.level (B.hi v))) (by
              have h1 := B.level_lt_hi u
              have h2 := B.level_lt_hi v
              have h3 : B.level (Sum.inl u) < d := (B.order.symm (B.var u)).isLt
              omega) hhi rfl
            refine ⟨Function.update x (B.var u) true, ?_⟩
            rw [evalNode_inl, evalNode_inl, ← hvar, Function.update_self]
            simp only [↓reduceIte]
            rw [B.evalNode_update_of_level_lt u x true (B.hi u) (B.level_lt_hi u),
              B.evalNode_update_of_level_lt u x true (B.hi v) (heq ▸ B.level_lt_hi v)]
            exact hx
          · obtain ⟨x, hx⟩ := ih (d - min (B.level (B.lo u)) (B.level (B.lo v))) (by
              have h1 := B.level_lt_lo u
              have h2 := B.level_lt_lo v
              have h3 : B.level (Sum.inl u) < d := (B.order.symm (B.var u)).isLt
              omega) hlo rfl
            refine ⟨Function.update x (B.var u) false, ?_⟩
            rw [evalNode_inl, evalNode_inl, ← hvar, Function.update_self]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [B.evalNode_update_of_level_lt u x false (B.lo u) (B.level_lt_lo u),
              B.evalNode_update_of_level_lt u x false (B.lo v) (heq ▸ B.level_lt_lo v)]
            exact hx
        · obtain ⟨x, hx⟩ := ih (d - min (B.level (B.lo v)) (B.level (B.hi v))) (by
            have h1 := B.level_lt_lo v
            have h2 := B.level_lt_hi v
            have h3 : B.level (Sum.inl v) < d := (B.order.symm (B.var v)).isLt
            omega) (hred.no_redundant v) rfl
          by_cases hlo : B.evalNode x (Sum.inl u) = B.evalNode x (B.lo v)
          · refine ⟨Function.update x (B.var v) true, ?_⟩
            rw [evalNode_inl (u := v), Function.update_self]
            simp only [↓reduceIte]
            rw [B.evalNode_update_of_level_lt v x true (B.hi v) (B.level_lt_hi v),
              B.evalNode_update_of_level_lt v x true (Sum.inl u) hgt]
            intro hEq
            exact hx (hlo.symm.trans hEq)
          · refine ⟨Function.update x (B.var v) false, ?_⟩
            rw [evalNode_inl (u := v), Function.update_self]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [B.evalNode_update_of_level_lt v x false (B.lo v) (B.level_lt_lo v),
              B.evalNode_update_of_level_lt v x false (Sum.inl u) hgt]
            exact hlo

/-- Any reachable node `p` can be reached from `root` by setting only variables of rank strictly
smaller than `level p`. -/
private theorem exists_steer_of_reachable (B : OBDD d) {p : Fin B.numInternal ⊕ Bool}
    (hp : B.Reachable p) :
    ∃ x : Domain d, ∀ y : Domain d,
      (∀ i : Fin d, (B.order.symm i).val < B.level p → y i = x i) →
      B.eval y = B.evalNode y p := by
  induction hp with
  | root =>
    exact ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
  | @lo u hu ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨Function.update x (B.var u) false, fun y hy ↦ ?_⟩
    have hlt := B.level_lt_lo u
    have hsub : ∀ i : Fin d, (B.order.symm i).val < B.level (Sum.inl u) → y i = x i := by
      intro i hi
      have hne : i ≠ B.var u := by
        intro h'; subst h'
        change (B.order.symm (B.var u)).val < (B.order.symm (B.var u)).val at hi
        omega
      rw [hy i (lt_trans hi hlt), Function.update_of_ne hne]
    rw [hx y hsub, evalNode_inl]
    have hval : y (B.var u) = false := by
      rw [hy (B.var u) hlt, Function.update_self]
    simp [hval]
  | @hi u hu ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨Function.update x (B.var u) true, fun y hy ↦ ?_⟩
    have hlt := B.level_lt_hi u
    have hsub : ∀ i : Fin d, (B.order.symm i).val < B.level (Sum.inl u) → y i = x i := by
      intro i hi
      have hne : i ≠ B.var u := by
        intro h'; subst h'
        change (B.order.symm (B.var u)).val < (B.order.symm (B.var u)).val at hi
        omega
      rw [hy i (lt_trans hi hlt), Function.update_of_ne hne]
    rw [hx y hsub, evalNode_inl]
    have hval : y (B.var u) = true := by
      rw [hy (B.var u) hlt, Function.update_self]
    simp [hval]

/-- If variable `i` does not appear in `B`, flipping coordinate `i` does not change `evalNode`. -/
private theorem evalNode_flipCoord_of_notMem_usedVars (B : OBDD d) {i : Fin d}
    (hi : i ∉ B.usedVars) (x : Domain d) (p : Fin B.numInternal ⊕ Bool) :
    B.evalNode (flipCoord x i) p = B.evalNode x p := by
  induction hk : d - B.level p using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    cases p with
    | inr b => simp
    | inl u =>
      rw [evalNode_inl, evalNode_inl]
      have hne : B.var u ≠ i := fun h ↦ hi (mem_usedVars.mpr ⟨u, h⟩)
      rw [flipCoord_of_ne x hne]
      split_ifs
      · refine ih (d - B.level (B.hi u)) ?_ (B.hi u) rfl
        have h1 := B.level_lt_hi u
        have h2 := B.level_le (B.hi u)
        omega
      · refine ih (d - B.level (B.lo u)) ?_ (B.lo u) rfl
        have h1 := B.level_lt_lo u
        have h2 := B.level_le (B.lo u)
        omega

end OBDD

/-- **Lemma 3 (`lem:scope_computation`, `main.tex:370-372`)**: For a Boolean function `f`
represented by a reduced OBDD `B`, `scope f` equals the set of variables appearing in `B`. -/
theorem scope_eq_usedVars_of_isReduced {d : ℕ} {f : BoolQuery d} (B : OBDD d)
    (hred : B.IsReduced) (heval : ∀ x : Domain d, B.eval x = f x) :
    scope f = B.usedVars := by
  ext i
  rw [mem_scope, OBDD.mem_usedVars]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hnot
    have hni : i ∉ B.usedVars := fun h ↦ hnot (OBDD.mem_usedVars.mp h)
    have hEq := B.evalNode_flipCoord_of_notMem_usedVars hni x B.root
    have hfx : f x = f (flipCoord x i) := by
      rw [← heval x, ← heval (flipCoord x i)]
      exact hEq.symm
    exact hx hfx
  · rintro ⟨u, hu⟩
    obtain ⟨xPre, hPre⟩ := B.exists_steer_of_reachable (hred.all_reachable u)
    obtain ⟨xSuf, hSuf⟩ := B.evalNode_injective_of_isReduced hred (hred.no_redundant u)
    let y : Domain d := fun j ↦
      if (B.order.symm j).val < B.level (Sum.inl u) then xPre j
      else if j = i then false
      else xSuf j
    refine ⟨y, ?_⟩
    rw [← heval y, ← heval (flipCoord y i)]
    have hyPre : ∀ j : Fin d, (B.order.symm j).val < B.level (Sum.inl u) → y j = xPre j := by
      intro j hj
      simp [y, hj]
    have hfyPre : ∀ j : Fin d,
        (B.order.symm j).val < B.level (Sum.inl u) → flipCoord y i j = xPre j := by
      intro j hj
      have hne : j ≠ i := by
        intro h'; subst h'; rw [← hu] at hj
        change (B.order.symm (B.var u)).val < (B.order.symm (B.var u)).val at hj; omega
      rw [flipCoord_of_ne y hne]
      exact hyPre j hj
    rw [hPre y hyPre, hPre (flipCoord y i) hfyPre, OBDD.evalNode_inl, OBDD.evalNode_inl]
    have hyi : y (B.var u) = false := by
      rw [hu]
      have hnotlt : ¬ (B.order.symm i).val < B.level (Sum.inl u) := by
        rw [← hu]; exact lt_irrefl _
      simp [y, hnotlt]
    have hfyi : flipCoord y i (B.var u) = true := by
      rw [hu, flipCoord_self, ← hu, hyi]
      rfl
    rw [hyi, hfyi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlo : B.evalNode y (B.lo u) = B.evalNode xSuf (B.lo u) := by
      refine B.evalNode_congr_ge_level (B.lo u) fun j hj ↦ ?_
      have hlt := B.level_lt_lo u
      have hnotlt : ¬ (B.order.symm j).val < B.level (Sum.inl u) := by omega
      have hne : j ≠ i := by
        intro h'; subst h'; rw [← hu] at hj
        change B.level (B.lo u) ≤ B.level (Sum.inl u) at hj; omega
      simp [y, hnotlt, hne]
    have hhi : B.evalNode (flipCoord y i) (B.hi u) = B.evalNode xSuf (B.hi u) := by
      refine B.evalNode_congr_ge_level (B.hi u) fun j hj ↦ ?_
      have hlt := B.level_lt_hi u
      have hnotlt : ¬ (B.order.symm j).val < B.level (Sum.inl u) := by omega
      have hne : j ≠ i := by
        intro h'; subst h'; rw [← hu] at hj
        change B.level (B.hi u) ≤ B.level (Sum.inl u) at hj; omega
      rw [flipCoord_of_ne y hne]
      simp [y, hnotlt, hne]
    rw [hlo, hhi]
    exact hSuf

/-! ### Appendix A.2 Benchmark Query Classes and `O(d)` OBDD Constructions -/

/-- Monotone disjunction `f_S(x) = ⋁_{i ∈ S} x_i` (`main.tex:1084`). -/
def monotoneDisj {d : ℕ} (S : Finset (Fin d)) (x : Domain d) : Bool :=
  decide (∃ i ∈ S, x i = true)

/-- Marginal query `f_{S, l}(x) = ⋀_{i ∈ S} (x_i = l_i)` (`main.tex:1085`). -/
def marginalQuery {d : ℕ} (S : Finset (Fin d)) (lit : Fin d → Bool) (x : Domain d) : Bool :=
  decide (∀ i ∈ S, x i = lit i)

theorem monotoneDisj_eq_true_iff {d : ℕ} (S : Finset (Fin d)) (x : Domain d) :
    monotoneDisj S x = true ↔ ∃ i ∈ S, x i = true := by
  simp [monotoneDisj]

theorem marginalQuery_eq_true_iff {d : ℕ} (S : Finset (Fin d)) (lit : Fin d → Bool)
    (x : Domain d) :
    marginalQuery S lit x = true ↔ ∀ i ∈ S, x i = lit i := by
  simp [marginalQuery]

/-- Scope of a monotone disjunction `⋁_{i ∈ S} x_i` is exactly `S` (`main.tex:820`). -/
theorem scope_monotoneDisj {d : ℕ} (S : Finset (Fin d)) :
    scope (monotoneDisj S) = S := by
  ext i
  rw [mem_scope]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hi
    apply hx
    apply Bool.eq_iff_iff.mpr
    simp only [monotoneDisj_eq_true_iff]
    refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [flipCoord_of_ne x hne]
  · intro hi
    refine ⟨fun _ ↦ false, ?_⟩
    have h0 : monotoneDisj S (fun _ ↦ false) = false := by
      simp [monotoneDisj]
    have h1 : monotoneDisj S (flipCoord (fun _ ↦ false) i) = true :=
      (monotoneDisj_eq_true_iff S _).mpr ⟨i, hi, by simp⟩
    rw [h0, h1]
    decide

/-- Scope of a marginal query `⋀_{i ∈ S} (x_i = lit i)` is exactly `S`. -/
theorem scope_marginalQuery {d : ℕ} (S : Finset (Fin d)) (lit : Fin d → Bool) :
    scope (marginalQuery S lit) = S := by
  ext i
  rw [mem_scope]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hi
    apply hx
    apply Bool.eq_iff_iff.mpr
    simp only [marginalQuery_eq_true_iff]
    refine forall₂_congr fun j hj ↦ ?_
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [flipCoord_of_ne x hne]
  · intro hi
    refine ⟨lit, ?_⟩
    have h1 : marginalQuery S lit lit = true :=
      (marginalQuery_eq_true_iff S lit lit).mpr fun _ _ ↦ rfl
    have h2 : marginalQuery S lit (flipCoord lit i) = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have := (marginalQuery_eq_true_iff S lit _).mp hall i hi
      simp [flipCoord_self] at this
    rw [h1, h2]
    decide

private theorem sort_getElem_lt_next {d : ℕ} (S : Finset (Fin d))
    {k : ℕ} (hk : k + 1 < (S.sort (· ≤ ·)).length) :
    (S.sort (· ≤ ·))[k]'(by omega) < (S.sort (· ≤ ·))[k + 1]'hk := by
  have hle : (S.sort (· ≤ ·))[k]'(by omega) ≤ (S.sort (· ≤ ·))[k + 1]'hk :=
    List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) k (k + 1) (by omega) hk (by omega)
  have hne : (S.sort (· ≤ ·))[k]'(by omega) ≠ (S.sort (· ≤ ·))[k + 1]'hk := by
    intro hEq
    have := (List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp hEq
    omega
  exact lt_of_le_of_ne hle hne

/-- Explicit reduced OBDD of size `|S| + 2` for a monotone disjunction `⋁_{i ∈ S} x_i`
(Appendix A.2 item 1, `main.tex:1084`). -/
theorem exists_robdd_monotoneDisj {d : ℕ} (S : Finset (Fin d)) :
    ∃ B : OBDD d, B.IsReduced ∧ B.size = S.card + 2 ∧
      ∀ x : Domain d, B.eval x = monotoneDisj S x := by
  let L : List (Fin d) := S.sort (· ≤ ·)
  have hlen : L.length = S.card := S.length_sort (· ≤ ·)
  let B : OBDD d :=
    { order := Equiv.refl (Fin d)
      numInternal := L.length
      root := if h : 0 < L.length then Sum.inl ⟨0, h⟩ else Sum.inr false
      var := fun u ↦ L[u.val]
      lo := fun u ↦ if h : u.val + 1 < L.length then Sum.inl ⟨u.val + 1, h⟩ else Sum.inr false
      hi := fun _ ↦ Sum.inr true
      lo_ordered := by
        intro u v h
        split_ifs at h with hlt
        cases h
        exact sort_getElem_lt_next S hlt
      hi_ordered := by intro u v h; cases h }
  have hreach : ∀ k (hk : k < L.length), B.Reachable (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hr : B.root = Sum.inl ⟨0, hk⟩ := by simp [B, hk]
      rw [← hr]
      exact OBDD.Reachable.root
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      have hlo : B.lo ⟨k, hk'⟩ = Sum.inl ⟨k + 1, hk⟩ := by simp [B, hk]
      rw [← hlo]
      exact OBDD.Reachable.lo (ih hk')
  have hred : B.IsReduced :=
    { all_reachable := fun u ↦ hreach u.val u.isLt
      no_redundant := by
        intro u h
        dsimp [B] at h
        split_ifs at h; cases h
      no_duplicate := by
        intro u v hvar _ _
        dsimp [B] at hvar
        exact Fin.ext ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp hvar) }
  have hevalNode : ∀ (k : ℕ) (hk : k ≤ L.length) (x : Domain d),
      B.evalNode x (if h : k < L.length then Sum.inl ⟨k, h⟩ else Sum.inr false) =
        (L.drop k).any (fun i ↦ x i) := by
    intro k
    induction hrem : L.length - k generalizing k with
    | zero =>
      intro hk x
      have hkEq : k = L.length := by omega
      subst hkEq
      simp
    | succ r ih =>
      intro hk x
      have hlt : k < L.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt), OBDD.evalNode_inl]
      have hdrop : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.any_cons]
      have hvar : B.var ⟨k, hlt⟩ = L[k] := rfl
      have hhi : B.hi ⟨k, hlt⟩ = Sum.inr true := rfl
      have hlo : B.lo ⟨k, hlt⟩ =
          if h : k + 1 < L.length then Sum.inl ⟨k + 1, h⟩ else Sum.inr false := rfl
      rw [hvar, hhi, hlo]
      by_cases hx : x L[k] = true
      · simp [hx]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ih (k + 1) (by omega) (by omega) x
  refine ⟨B, hred, by simp [OBDD.size, B, hlen], fun x ↦ ?_⟩
  have h0 := hevalNode 0 (Nat.zero_le _) x
  rw [List.drop_zero] at h0
  change B.evalNode x B.root = monotoneDisj S x
  have hroot : B.root = if h : 0 < L.length then Sum.inl ⟨0, h⟩ else Sum.inr false := rfl
  rw [hroot, h0]
  apply Bool.eq_iff_iff.mpr
  simp [monotoneDisj_eq_true_iff, L]

/-- Explicit reduced OBDD of size `|S| + 2` for a marginal query `⋀_{i ∈ S} (x_i = lit i)`
(Appendix A.2 item 2, `main.tex:1085`). -/
theorem exists_robdd_marginalQuery {d : ℕ} (S : Finset (Fin d)) (lit : Fin d → Bool) :
    ∃ B : OBDD d, B.IsReduced ∧ B.size = S.card + 2 ∧
      ∀ x : Domain d, B.eval x = marginalQuery S lit x := by
  let L : List (Fin d) := S.sort (· ≤ ·)
  have hlen : L.length = S.card := S.length_sort (· ≤ ·)
  let nextNode : Fin L.length → Fin L.length ⊕ Bool := fun u ↦
    if h : u.val + 1 < L.length then Sum.inl ⟨u.val + 1, h⟩ else Sum.inr true
  let B : OBDD d :=
    { order := Equiv.refl (Fin d)
      numInternal := L.length
      root := if h : 0 < L.length then Sum.inl ⟨0, h⟩ else Sum.inr true
      var := fun u ↦ L[u.val]
      lo := fun u ↦ if lit L[u.val] then Sum.inr false else nextNode u
      hi := fun u ↦ if lit L[u.val] then nextNode u else Sum.inr false
      lo_ordered := by
        intro u v h
        dsimp [nextNode] at h
        split_ifs at h with h1 h2
        cases h
        exact sort_getElem_lt_next S h2
      hi_ordered := by
        intro u v h
        dsimp [nextNode] at h
        split_ifs at h with h1 h2
        cases h
        exact sort_getElem_lt_next S h2 }
  have hreach : ∀ k (hk : k < L.length), B.Reachable (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hr : B.root = Sum.inl ⟨0, hk⟩ := by simp [B, hk]
      rw [← hr]
      exact OBDD.Reachable.root
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      cases hlit : lit L[k]
      · have hlo : B.lo ⟨k, hk'⟩ = Sum.inl ⟨k + 1, hk⟩ := by
          simp [B, nextNode, hlit, hk]
        rw [← hlo]
        exact OBDD.Reachable.lo (ih hk')
      · have hhi : B.hi ⟨k, hk'⟩ = Sum.inl ⟨k + 1, hk⟩ := by
          simp [B, nextNode, hlit, hk]
        rw [← hhi]
        exact OBDD.Reachable.hi (ih hk')
  have hred : B.IsReduced :=
    { all_reachable := fun u ↦ hreach u.val u.isLt
      no_redundant := by
        intro u h
        dsimp [B, nextNode] at h
        cases hlit : lit L[u.val] <;>
          simp only [hlit, Bool.false_eq_true, ↓reduceIte] at h <;>
          split_ifs at h <;> cases h
      no_duplicate := by
        intro u v hvar _ _
        dsimp [B] at hvar
        exact Fin.ext ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp hvar) }
  have hevalNode : ∀ (k : ℕ) (hk : k ≤ L.length) (x : Domain d),
      B.evalNode x (if h : k < L.length then Sum.inl ⟨k, h⟩ else Sum.inr true) =
        (L.drop k).all (fun i ↦ x i == lit i) := by
    intro k
    induction hrem : L.length - k generalizing k with
    | zero =>
      intro hk x
      have hkEq : k = L.length := by omega
      subst hkEq
      simp
    | succ r ih =>
      intro hk x
      have hlt : k < L.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt), OBDD.evalNode_inl]
      have hdrop : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.all_cons]
      have hvar : B.var ⟨k, hlt⟩ = L[k] := rfl
      have hlo : B.lo ⟨k, hlt⟩ = if lit L[k] then Sum.inr false else nextNode ⟨k, hlt⟩ := rfl
      have hhi : B.hi ⟨k, hlt⟩ = if lit L[k] then nextNode ⟨k, hlt⟩ else Sum.inr false := rfl
      rw [hvar, hlo, hhi]
      cases hx : x L[k] <;> cases hlit : lit L[k]
      · simpa [nextNode] using ih (k + 1) (by omega) (by omega) x
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_true, Bool.false_and]
        exact OBDD.evalNode_inr B x false
      · simp only [↓reduceIte, Bool.false_eq_true, beq_false, Bool.not_true, Bool.false_and]
        exact OBDD.evalNode_inr B x false
      · simpa [nextNode] using ih (k + 1) (by omega) (by omega) x
  refine ⟨B, hred, by simp [OBDD.size, B, hlen], fun x ↦ ?_⟩
  have h0 := hevalNode 0 (Nat.zero_le _) x
  rw [List.drop_zero] at h0
  change B.evalNode x B.root = marginalQuery S lit x
  have hroot : B.root = if h : 0 < L.length then Sum.inl ⟨0, h⟩ else Sum.inr true := rfl
  rw [hroot, h0]
  apply Bool.eq_iff_iff.mpr
  simp [marginalQuery_eq_true_iff, L]

/-- Lexicographic order on `{0, 1}^d` (most-significant bit at index `0`). -/
def lexLe {d : ℕ} (a b : Domain d) : Bool :=
  (List.finRange d).foldr (fun i acc ↦ if a i == b i then acc else !a i) true

/-- Lexicographic range query `f_{a, b}(x) = 1(a ≤_lex x ≤_lex b)`
(Appendix A.2 item 3, `main.tex:1086`). -/
def rangeQuery {d : ℕ} (a b : Domain d) (x : Domain d) : Bool :=
  lexLe a x && lexLe x b

private theorem lexLe_tail {d : ℕ} (a b : Domain d) (k : ℕ) (hk : k < d) :
    ((List.finRange d).drop k).foldr (fun i acc ↦ if a i == b i then acc else !a i) true =
      if a ⟨k, hk⟩ == b ⟨k, hk⟩ then
        ((List.finRange d).drop (k + 1)).foldr (fun i acc ↦ if a i == b i then acc else !a i) true
      else !a ⟨k, hk⟩ := by
  have hlen : (List.finRange d).length = d := List.length_finRange
  have hlt : k < (List.finRange d).length := by omega
  rw [List.drop_eq_getElem_cons hlt, List.foldr_cons]
  simp [List.getElem_finRange]

private def boolPairCode (tl th : Bool) : ℕ :=
  match tl, th with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private theorem boolPairCode_lt (tl th : Bool) : boolPairCode tl th < 4 := by
  cases tl <;> cases th <;> decide

private theorem boolPairCode_div (k : ℕ) (tl th : Bool) :
    (4 * k + boolPairCode tl th) / 4 = k := by
  have h := boolPairCode_lt tl th
  omega

private theorem boolPairCode_tl (k : ℕ) (tl th : Bool) :
    ((4 * k + boolPairCode tl th) % 4 / 2 == 1) = tl := by
  have hmod : (4 * k + boolPairCode tl th) % 4 = boolPairCode tl th := by
    have h := boolPairCode_lt tl th; omega
  rw [hmod]
  cases tl <;> cases th <;> decide

private theorem boolPairCode_th (k : ℕ) (tl th : Bool) :
    ((4 * k + boolPairCode tl th) % 4 % 2 == 1) = th := by
  have hmod : (4 * k + boolPairCode tl th) % 4 = boolPairCode tl th := by
    have h := boolPairCode_lt tl th; omega
  rw [hmod]
  cases tl <;> cases th <;> decide

/-- Explicit OBDD of size `4d + 2` (i.e. `O(d)`) for any lexicographic range query
`f_{a, b}(x) = 1(a ≤_lex x ≤_lex b)` (Appendix A.2 item 3, `main.tex:1086`). -/
theorem exists_obdd_rangeQuery {d : ℕ} (a b : Domain d) :
    ∃ B : OBDD d, B.size = 4 * d + 2 ∧ ∀ x : Domain d, B.eval x = rangeQuery a b x := by
  let stepNode (k : ℕ) (tl th : Bool) : Fin (4 * d) ⊕ Bool :=
    if h : k < d then
      Sum.inl ⟨4 * k + boolPairCode tl th, by have := boolPairCode_lt tl th; omega⟩
    else Sum.inr true
  let trans (u : Fin (4 * d)) (bit : Bool) : Fin (4 * d) ⊕ Bool :=
    let k : ℕ := u.val / 4
    let hk : k < d := by omega
    let tl : Bool := (u.val % 4) / 2 == 1
    let th : Bool := (u.val % 4) % 2 == 1
    let okLo : Bool := !tl || !a ⟨k, hk⟩ || bit
    let okHi : Bool := !th || !bit || b ⟨k, hk⟩
    if okLo && okHi then
      stepNode (k + 1) (tl && (bit == a ⟨k, hk⟩)) (th && (bit == b ⟨k, hk⟩))
    else Sum.inr false
  have htrans_ord : ∀ (u : Fin (4 * d)) (bit : Bool) (v : Fin (4 * d)),
      trans u bit = Sum.inl v → u.val / 4 < v.val / 4 := by
    intro u bit v h
    dsimp only [trans, stepNode] at h
    split_ifs at h with h1 h2
    cases h
    rw [boolPairCode_div]
    omega
  let B : OBDD d :=
    { order := Equiv.refl (Fin d)
      numInternal := 4 * d
      root := stepNode 0 true true
      var := fun u ↦ ⟨u.val / 4, by omega⟩
      lo := fun u ↦ trans u false
      hi := fun u ↦ trans u true
      lo_ordered := fun u v h ↦ htrans_ord u false v h
      hi_ordered := fun u v h ↦ htrans_ord u true v h }
  let tailLex (p q : Domain d) (k : ℕ) : Bool :=
    ((List.finRange d).drop k).foldr (fun i acc ↦ if p i == q i then acc else !p i) true
  have hevalNode : ∀ (r : ℕ) (k : ℕ), d - k = r → k ≤ d →
      ∀ (tl th : Bool) (x : Domain d),
        B.evalNode x (stepNode k tl th) =
          ((!tl || tailLex a x k) && (!th || tailLex x b k)) := by
    intro r
    induction r with
    | zero =>
      intro k hrem hk tl th x
      have hkEq : k = d := by omega
      subst hkEq
      have hdrop : (List.finRange k).drop k = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]
      have hstep : stepNode k tl th = Sum.inr true := by simp [stepNode]
      rw [hstep, OBDD.evalNode_inr]
      simp [tailLex, hdrop]
    | succ r ih =>
      intro k hrem hk tl th x
      have hlt : k < d := by omega
      set u : Fin (4 * d) := ⟨4 * k + boolPairCode tl th, by have := boolPairCode_lt tl th; omega⟩
      have hstep : stepNode k tl th = Sum.inl u := by
        simp [stepNode, hlt, u]
      rw [hstep, OBDD.evalNode_inl]
      have hdiv : u.val / 4 = k := boolPairCode_div k tl th
      have htl : ((u.val % 4) / 2 == 1) = tl := boolPairCode_tl k tl th
      have hth : ((u.val % 4) % 2 == 1) = th := boolPairCode_th k tl th
      have hvar : B.var u = ⟨k, hlt⟩ := Fin.ext hdiv
      have hlo : B.lo u = trans u false := rfl
      have hhi : B.hi u = trans u true := rfl
      rw [hvar, hlo, hhi]
      have htail1 : tailLex a x k =
          if a ⟨k, hlt⟩ == x ⟨k, hlt⟩ then tailLex a x (k + 1) else !a ⟨k, hlt⟩ :=
        lexLe_tail a x k hlt
      have htail2 : tailLex x b k =
          if x ⟨k, hlt⟩ == b ⟨k, hlt⟩ then tailLex x b (k + 1) else !x ⟨k, hlt⟩ :=
        lexLe_tail x b k hlt
      rw [htail1, htail2]
      have htrans_eq : ∀ bit : Bool, trans u bit =
          if (!tl || !a ⟨k, hlt⟩ || bit) && (!th || !bit || b ⟨k, hlt⟩) then
            stepNode (k + 1) (tl && (bit == a ⟨k, hlt⟩)) (th && (bit == b ⟨k, hlt⟩))
          else Sum.inr false := by
        intro bit
        dsimp only [trans]
        have hidx : (⟨u.val / 4, by omega⟩ : Fin d) = ⟨k, hlt⟩ := Fin.ext hdiv
        simp only [hdiv, htl, hth]
      rw [htrans_eq false, htrans_eq true]
      have hfalse : B.evalNode x (Sum.inr false) = false := OBDD.evalNode_inr B x false
      cases hx : x ⟨k, hlt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases tl <;> cases th <;> cases ha : a ⟨k, hlt⟩ <;> cases hb : b ⟨k, hlt⟩ <;>
          simp [ih (k + 1) (by omega) (by omega), hfalse]
      · simp only [↓reduceIte]
        cases tl <;> cases th <;> cases ha : a ⟨k, hlt⟩ <;> cases hb : b ⟨k, hlt⟩ <;>
          simp [ih (k + 1) (by omega) (by omega), hfalse]
  refine ⟨B, rfl, fun x ↦ ?_⟩
  have h0 := hevalNode d 0 (Nat.sub_zero d) (Nat.zero_le d) true true x
  simpa [OBDD.eval, B, rangeQuery, tailLex, lexLe] using h0

/-! ### Non-Vacuity Witness: 3-Variable Majority rOBDD (Figure 1, `main.tex:973-1069`) -/

/-- Non-vacuity witness: the 4-internal-node reduced OBDD for the 3-variable Majority function
`(x₀ ∧ x₁) ∨ (x₁ ∧ x₂) ∨ (x₀ ∧ x₂)` from Figure 1 (`main.tex:973-1069`). -/
theorem majority3_robdd_witness :
    ∃ B : OBDD 3, B.IsReduced ∧ B.size = 6 ∧
      (∀ x : Domain 3, B.eval x =
        ((x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2))) ∧
      B.usedVars = Finset.univ := by
  let B : OBDD 3 :=
    { order := Equiv.refl (Fin 3)
      numInternal := 4
      root := Sum.inl 0
      var := ![0, 1, 1, 2]
      lo := ![Sum.inl 1, Sum.inr false, Sum.inl 3, Sum.inr false]
      hi := ![Sum.inl 2, Sum.inl 3, Sum.inr true, Sum.inr true]
      lo_ordered := by decide
      hi_ordered := by decide }
  have hreach : ∀ u : Fin 4, B.Reachable (Sum.inl u) := by
    intro u
    have h0 : B.Reachable (Sum.inl 0) := OBDD.Reachable.root
    have h1 : B.Reachable (Sum.inl 1) := OBDD.Reachable.lo h0
    have h2 : B.Reachable (Sum.inl 2) := OBDD.Reachable.hi h0
    have h3 : B.Reachable (Sum.inl 3) := OBDD.Reachable.hi h1
    fin_cases u <;> assumption
  have hred : B.IsReduced :=
    { all_reachable := hreach
      no_redundant := by decide
      no_duplicate := by decide }
  refine ⟨B, hred, rfl, ?_, by decide⟩
  intro x
  have hstep : B.eval x =
      if x 0 then
        if x 1 then true
        else if x 2 then true else false
      else
        if x 1 then if x 2 then true else false
        else false := by
    change B.evalNode x (Sum.inl 0) = _
    rw [OBDD.evalNode_inl]
    change (if x 0 then B.evalNode x (Sum.inl 2) else B.evalNode x (Sum.inl 1)) = _
    rw [OBDD.evalNode_inl (u := 2), OBDD.evalNode_inl (u := 1)]
    change (if x 0 then if x 1 then B.evalNode x (Sum.inr true) else B.evalNode x (Sum.inl 3)
      else if x 1 then B.evalNode x (Sum.inl 3) else B.evalNode x (Sum.inr false)) = _
    rw [OBDD.evalNode_inr, OBDD.evalNode_inr, OBDD.evalNode_inl (u := 3)]
    change (if x 0 then if x 1 then true
      else if x 2 then B.evalNode x (Sum.inr true) else B.evalNode x (Sum.inr false)
      else if x 1 then if x 2 then B.evalNode x (Sum.inr true) else B.evalNode x (Sum.inr false)
      else false) = _
    simp only [OBDD.evalNode_inr]
  rw [hstep]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

end Papers.arxiv_2606_11283
