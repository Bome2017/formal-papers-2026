module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.Defs
public import Papers.arxiv_2607_16078.TreeLPTime

/-!
# Section 5 Single-Edge Base Case and Pseudopolynomial DP Definitions

This module defines the `Option ℕ` tropical arithmetic, the repaired single-edge base case
`edgeRev`, the literal `main.tex:885` formula `paperEdgeRev` with its single-edge counterexample
`paperEdgeRev_edge_counterexample`, and the Section 5 pseudopolynomial DP definitions
(`combinePseudoChild`, `pseudoDPBase`, `pseudoDPRec`, `pseudoDPPrefix`, `pseudoDPVal`) from
Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and
join* (`arXiv:2607.16078`, Section 5, lines 874–963).

## Main definitions

* `Papers.arxiv_2607_16078.optNatToWithBot`, `addOptNat`, `maxOptNat`, `effWeight`.
* `Papers.arxiv_2607_16078.EdgeRevFn`, `edgeRev`, `paperEdgeRev`, `K2Graph`, `commitBoolPair`.
* `Papers.arxiv_2607_16078.combinePseudoChild`, `pseudoDPBase`, `pseudoDPRec`,
  `pseudoDPPrefix`, `pseudoDPVal`.

## Main results

* `Papers.arxiv_2607_16078.edgeRev_eq_optRev`.
* `Papers.arxiv_2607_16078.paperEdgeRev_edge_counterexample`.
* `Papers.arxiv_2607_16078.optNatToWithBot_combinePseudoChild`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph

section OptNatHelpers

/-- Embed `Option ℕ` (`none` = `-∞`, `some n` = `n`) into `WithBot ℝ≥0∞`. -/
def optNatToWithBot : Option ℕ → WithBot ℝ≥0∞
  | none => ⊥
  | some n => WithBot.some (n : ℝ≥0∞)

@[simp]
theorem optNatToWithBot_none : optNatToWithBot none = ⊥ := by rfl

@[simp]
theorem optNatToWithBot_some (n : ℕ) : optNatToWithBot (some n) = WithBot.some (n : ℝ≥0∞) := by rfl

/-- Addition in `Option ℕ` with `none` acting as `-∞`. -/
@[expose] def addOptNat (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Maximum in `Option ℕ` with `none` acting as `-∞`. -/
@[expose] def maxOptNat (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

@[simp]
theorem addOptNat_none_left (b : Option ℕ) : addOptNat none b = none := by
  cases b <;> rfl

@[simp]
theorem addOptNat_none_right (a : Option ℕ) : addOptNat a none = none := by
  cases a <;> rfl

@[simp]
theorem addOptNat_some (x y : ℕ) : addOptNat (some x) (some y) = some (x + y) := by rfl

@[simp]
theorem maxOptNat_none_left (b : Option ℕ) : maxOptNat none b = b := by
  cases b <;> rfl

@[simp]
theorem maxOptNat_none_right (a : Option ℕ) : maxOptNat a none = a := by
  cases a <;> rfl

@[simp]
theorem maxOptNat_some (x y : ℕ) : maxOptNat (some x) (some y) = some (max x y) := by rfl

theorem optNatToWithBot_addOptNat (a b : Option ℕ) :
    optNatToWithBot (addOptNat a b) = optNatToWithBot a + optNatToWithBot b := by
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      simp only [addOptNat_some, optNatToWithBot_some, ← WithBot.coe_add, Nat.cast_add]

theorem optNatToWithBot_maxOptNat (a b : Option ℕ) :
    optNatToWithBot (maxOptNat a b) = max (optNatToWithBot a) (optNatToWithBot b) := by
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      simp only [maxOptNat_some, optNatToWithBot_some]
      by_cases h : x ≤ y
      · have h' : (x : ℝ≥0∞) ≤ (y : ℝ≥0∞) := Nat.cast_le.mpr h
        rw [max_eq_right h, max_eq_right (WithBot.coe_le_coe.mpr h')]
      · have hlt : y ≤ x := Nat.le_of_not_ge h
        have h' : (y : ℝ≥0∞) ≤ (x : ℝ≥0∞) := Nat.cast_le.mpr hlt
        rw [max_eq_left hlt, max_eq_left (WithBot.coe_le_coe.mpr h')]

theorem optNatToWithBot_foldl_maxOptNat {α : Type*} (l : List α) (f : α → Option ℕ)
    (init : Option ℕ) :
    optNatToWithBot (l.foldl (fun acc x => maxOptNat acc (f x)) init) =
      max (optNatToWithBot init) (⨆ (x : α) (_ : x ∈ l), optNatToWithBot (f x)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, optNatToWithBot_maxOptNat]
    apply le_antisymm
    · refine max_le (max_le (le_max_left _ _) ?_) ?_
      · exact le_trans (le_iSup₂_of_le a List.mem_cons_self le_rfl) (le_max_right _ _)
      · refine iSup₂_le fun x hx => ?_
        exact le_trans (le_iSup₂_of_le x (List.mem_cons_of_mem _ hx) le_rfl) (le_max_right _ _)
    · refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (iSup₂_le fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_iSup₂_of_le x hrest le_rfl) (le_max_right _ _)

theorem optNatToWithBot_foldl_range_maxOptNat (m : ℕ) (f : ℕ → Option ℕ) :
    optNatToWithBot ((List.range (m + 1)).foldl (fun acc x => maxOptNat acc (f x)) none) =
      ⨆ (x : ℕ) (_ : x ≤ m), optNatToWithBot (f x) := by
  rw [optNatToWithBot_foldl_maxOptNat, optNatToWithBot_none, max_eq_right bot_le]
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    rw [List.mem_range] at hx
    exact le_iSup₂_of_le x (by omega) le_rfl
  · refine iSup₂_le fun x hx => ?_
    exact le_iSup₂_of_le x (List.mem_range.mpr (by omega)) le_rfl

/-- Effective fixed-price weight: `0` for priceable vertices and `w v` for fixed-price vertices. -/
@[expose] def effWeight {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ) (v : V) : ℕ :=
  if v ∈ P then 0 else w v

theorem effWeight_of_mem {V : Type*} [DecidableEq V] {P : Finset V} {w : V → ℕ} {v : V}
    (hv : v ∈ P) : effWeight P w v = 0 := by
  simp [effWeight, hv]

theorem effWeight_of_notMem {V : Type*} [DecidableEq V] {P : Finset V} {w : V → ℕ} {v : V}
    (hv : v ∉ P) : effWeight P w v = w v := by
  simp [effWeight, hv]

theorem effWeight_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ) (v : V) :
    effWeight P w v ≤ w v := by
  by_cases hv : v ∈ P
  · rw [effWeight_of_mem hv]; exact Nat.zero_le _
  · rw [effWeight_of_notMem hv]

end OptNatHelpers

section EdgeBaseCase

/-- Single-edge revenue signature `(isP1 isP2 : Bool) → (w1 w2 : ℕ) → (b1 b2 : Bool) → Option ℕ`. -/
abbrev EdgeRevFn := Bool → Bool → ℕ → ℕ → Bool → Bool → Option ℕ

/-- Sharp repaired single-edge optimal revenue `f(w₁, w₂, c₁, c₂)` for an edge `{u, v}` where not
both endpoints are priceable (`!(isP1 && isP2)`).

In contrast to `arXiv:2607.16078` Section 5 (line 885), under `(true, true)` when one endpoint is
priceable and the other is fixed-price, selling both vertices is feasible iff the fixed-price
endpoint has weight `0` (in which case the optimal revenue is `0`). -/
@[expose] def edgeRev : EdgeRevFn := fun isP1 isP2 w1 w2 b1 b2 =>
  match b1, b2 with
  | false, false => none
  | true, true =>
      if isP1 && isP2 then none
      else if isP1 then if w2 == 0 then some 0 else none
      else if isP2 then if w1 == 0 then some 0 else none
      else if w1 == 0 && w2 == 0 then some 0 else none
  | true, false =>
      if isP1 then some w2
      else if isP2 then some 0
      else if w1 ≤ w2 then some 0 else none
  | false, true =>
      if isP1 then some 0
      else if isP2 then some w1
      else if w2 ≤ w1 then some 0 else none

theorem edgeRev_false_false (isP1 isP2 : Bool) (w1 w2 : ℕ) :
    edgeRev isP1 isP2 w1 w2 false false = none := by rfl

theorem edgeRev_true_true (isP1 isP2 : Bool) (w1 w2 : ℕ) :
    edgeRev isP1 isP2 w1 w2 true true =
      if isP1 && isP2 then none
      else if isP1 then if w2 == 0 then some 0 else none
      else if isP2 then if w1 == 0 then some 0 else none
      else if w1 == 0 && w2 == 0 then some 0 else none := by rfl

theorem edgeRev_true_false (isP1 isP2 : Bool) (w1 w2 : ℕ) :
    edgeRev isP1 isP2 w1 w2 true false =
      if isP1 then some w2
      else if isP2 then some 0
      else if w1 ≤ w2 then some 0 else none := by rfl

theorem edgeRev_false_true (isP1 isP2 : Bool) (w1 w2 : ℕ) :
    edgeRev isP1 isP2 w1 w2 false true =
      if isP1 then some 0
      else if isP2 then some w1
      else if w2 ≤ w1 then some 0 else none := by rfl

theorem edgeRev_le_of_eq_some {isP1 isP2 : Bool} {w1 w2 : ℕ} {b1 b2 : Bool} {r : ℕ}
    (h : edgeRev isP1 isP2 w1 w2 b1 b2 = some r) : r ≤ max w1 w2 := by
  cases b1 <;> cases b2 <;> simp only [edgeRev] at h
  · exact nomatch h
  · split_ifs at h <;> cases h <;> omega
  · split_ifs at h <;> cases h <;> omega
  · split_ifs at h <;> cases h <;> omega

/-- Literal single-edge function of `arXiv:2607.16078` Section 5 (line 885): under `(true, true)`,
returns `some 0` whenever either endpoint is priceable, omitting the requirement that the
fixed-price endpoint have weight `0`. -/
@[expose] def paperEdgeRev : EdgeRevFn := fun isP1 isP2 w1 w2 b1 b2 =>
  match b1, b2 with
  | false, false => none
  | true, true =>
      if isP1 || isP2 || (w1 == 0 && w2 == 0) then some 0 else none
  | _, _ => edgeRev isP1 isP2 w1 w2 b1 b2

/-- The 2-vertex complete graph `K₂` on `Bool` (`false` adjacent to `true`). -/
def K2Graph : SimpleGraph Bool where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K2Graph.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))

theorem K2Graph_adj (a b : Bool) : K2Graph.Adj a b ↔ a ≠ b := by rfl

/-- Exact commitment on `Bool` assigning `false ↦ b1` and `true ↦ b2`. -/
def commitBoolPair (b1 b2 : Bool) : Commitment Bool where
  yes := (if b1 then {false} else ∅) ∪ (if b2 then {true} else ∅)
  no := (if b1 then ∅ else {false}) ∪ (if b2 then ∅ else {true})
  disjoint := by cases b1 <;> cases b2 <;> decide

theorem mem_commitBoolPair_yes (b1 b2 x : Bool) :
    x ∈ (commitBoolPair b1 b2).yes ↔ (x = false ∧ b1 = true) ∨ (x = true ∧ b2 = true) := by
  cases b1 <;> cases b2 <;> cases x <;> simp [commitBoolPair]

theorem mem_commitBoolPair_no (b1 b2 x : Bool) :
    x ∈ (commitBoolPair b1 b2).no ↔ (x = false ∧ b1 = false) ∨ (x = true ∧ b2 = false) := by
  cases b1 <;> cases b2 <;> cases x <;> simp [commitBoolPair]

private lemma k2_isVertexCover_iff (S : Finset Bool) :
    K2Graph.IsVertexCover S ↔ false ∈ S ∨ true ∈ S := by
  constructor
  · intro hS; exact hS (show K2Graph.Adj false true by decide)
  · intro h a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab

private lemma k2_satisfies_commitBoolPair_iff (b1 b2 : Bool) (S : Finset Bool) :
    (commitBoolPair b1 b2).Satisfies S ↔
      (false ∈ S ↔ b1 = true) ∧ (true ∈ S ↔ b2 = true) := by
  rw [Commitment.satisfies_iff]
  cases b1 <;> cases b2 <;> simp [commitBoolPair, Finset.insert_subset_iff, and_comm]

private lemma k2_vcWeight (f : Bool → ℝ≥0∞) (S : Finset Bool) :
    vcWeight f S = (if false ∈ S then f false else 0) + (if true ∈ S then f true else 0) := by
  rw [vcWeight_eq_sum]
  have hS : S = S.filter (· = false) ∪ S.filter (· = true) := by
    ext x; cases x <;> simp
  have hdisj : Disjoint (S.filter (· = false)) (S.filter (· = true)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    rw [hx1.2] at hx2
    exact Bool.false_ne_true hx2.2
  rw [hS, Finset.sum_union hdisj]
  congr 1
  · by_cases h : false ∈ S
    · have : S.filter (· = false) = {false} := by ext x; cases x <;> simp [h]
      rw [this, Finset.sum_singleton]; simp [h]
    · have : S.filter (· = false) = ∅ := by ext x; cases x <;> simp [h]
      rw [this, Finset.sum_empty]; simp [h]
  · by_cases h : true ∈ S
    · have : S.filter (· = true) = {true} := by ext x; cases x <;> simp [h]
      rw [this, Finset.sum_singleton]; simp [h]
    · have : S.filter (· = true) = ∅ := by ext x; cases x <;> simp [h]
      rw [this, Finset.sum_empty]; simp [h]

private lemma k2_isMinVC_iff (f : Bool → ℝ≥0∞) (S : Finset Bool) :
    IsMinVertexCover K2Graph f S ↔
      (false ∈ S ∨ true ∈ S) ∧
      vcWeight f S ≤ f false ∧ vcWeight f S ≤ f true ∧ vcWeight f S ≤ f false + f true := by
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨(k2_isVertexCover_iff S).mp hcov, ?_, ?_, ?_⟩
    · simpa [k2_vcWeight] using hmin {false} ((k2_isVertexCover_iff _).mpr (Or.inl (by simp)))
    · simpa [k2_vcWeight] using hmin {true} ((k2_isVertexCover_iff _).mpr (Or.inr (by simp)))
    · simpa [k2_vcWeight] using hmin {false, true} ((k2_isVertexCover_iff _).mpr (Or.inl (by simp)))
  · rintro ⟨hcov, h0, h1, h01⟩
    refine ⟨(k2_isVertexCover_iff S).mpr hcov, fun T hT => ?_⟩
    rcases (k2_isVertexCover_iff T).mp hT with hTf | hTt
    · by_cases hTt' : true ∈ T
      · simpa [k2_vcWeight, hTf, hTt'] using h01
      · simpa [k2_vcWeight, hTf, hTt'] using h0
    · by_cases hTf' : false ∈ T
      · simpa [k2_vcWeight, hTf', hTt] using h01
      · simpa [k2_vcWeight, hTf', hTt] using h1

private lemma k2_rev_le_of_notMem_both {P : Finset Bool} (h0 : false ∉ P) (h1 : true ∉ P)
    (p : Pricing Bool) : revenue P p = 0 := by
  have hPe : P = ∅ := by ext x; cases x <;> simp [h0, h1]
  simp [revenue_eq_sum, hPe]

private lemma k2_rev_singleton {b : Bool} {P : Finset Bool} (hb : b ∈ P) (hnb : (!b) ∉ P)
    (p : Pricing Bool) : revenue P p = (p b).toNNReal := by
  have hPe : P = {b} := by
    ext x
    cases b <;> cases x <;> simp_all
  simp [revenue_eq_sum, hPe]

/-- **Exact single-edge base case**: whenever not both endpoints of `K₂` are priceable,
`edgeRev` computes `optRev K2Graph P (fun x => (w x : ℝ≥0)) (commitBoolPair b1 b2)` exactly. -/
theorem edgeRev_eq_optRev (P : Finset Bool) (hnotBoth : ¬(false ∈ P ∧ true ∈ P))
    (w : Bool → ℕ) (b1 b2 : Bool) :
    optNatToWithBot (edgeRev (decide (false ∈ P)) (decide (true ∈ P)) (w false) (w true) b1 b2) =
      optRev K2Graph P (fun x => (w x : ℝ≥0)) (commitBoolPair b1 b2) := by
  have hS_unique : ∀ (S : Finset Bool), (commitBoolPair b1 b2).Satisfies S →
      S = (if b1 then {false} else ∅) ∪ (if b2 then {true} else ∅) := by
    intro S hS
    rw [k2_satisfies_commitBoolPair_iff] at hS
    ext x; cases x <;> cases b1 <;> cases b2 <;> simp_all
  cases b1 <;> cases b2
  · -- (false, false): impossible
    simp only [edgeRev, optNatToWithBot_none]
    symm
    refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
    obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
    have hSe := hS_unique S hsat
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at hSe
    subst hSe
    have := (k2_isVertexCover_iff ∅).mp hmin.1
    simp at this
  · -- (false, true): S = {true}
    by_cases hP0 : false ∈ P
    · have hP1 : true ∉ P := fun h => hnotBoth ⟨hP0, h⟩
      simp only [edgeRev, hP0, decide_true, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
      apply le_antisymm
      · let p : Pricing Bool := fun _ => ⊤
        have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
            (commitBoolPair false true) p := by
          refine isFeasiblePricing_of_witness (X := {true}) ?_ ?_ ?_ ?_
          · rw [k2_isMinVC_iff]
            simp [k2_vcWeight, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1, p]
          · simp [k2_vcWeight, combinedWeight_of_notMem hP1]
          · intro u _ hlt; simp [p] at hlt
          · rw [k2_satisfies_commitBoolPair_iff]; simp
        have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP0 hP1]; simp [p]
        simpa [hrev] using le_optRev_of_isFeasible hp
      · rw [optRev_le_iff]
        intro p hp
        obtain ⟨S, _, _, hsell, hsat⟩ := hp.exists_witness
        have hSe : S = {true} := by simpa using hS_unique S hsat
        subst hSe
        have htop : p false = ⊤ := by
          by_contra hne
          have hmem := hsell false hP0 (lt_top_iff_ne_top.mpr hne)
          simp at hmem
        have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP0 hP1, htop]; simp
        simp [hrev]
    · by_cases hP1 : true ∈ P
      · simp only [edgeRev, hP0, hP1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          optNatToWithBot_some]
        apply le_antisymm
        · let p : Pricing Bool := fun x => if x = true then ((w false : ℝ≥0) : ℝ≥0∞) else ⊤
          have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
              (commitBoolPair false true) p := by
            refine isFeasiblePricing_of_witness (X := {true}) ?_ ?_ ?_ ?_
            · rw [k2_isMinVC_iff]
              simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1, p]
            · simp [k2_vcWeight, combinedWeight_of_mem hP1, p]
            · intro u hu hlt
              have hut : u = true := by cases u <;> simp_all
              subst hut; simp
            · rw [k2_satisfies_commitBoolPair_iff]; simp
          have hrev : revenue P p = (w false : ℝ≥0) := by
            rw [k2_rev_singleton hP1 hP0]; simp [p]
          simpa [hrev] using le_optRev_of_isFeasible hp
        · rw [optRev_le_iff]
          intro p hp
          obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
          have hSe : S = {true} := by simpa using hS_unique S hsat
          subst hSe
          have hle := ((k2_isMinVC_iff _ _).mp hmin).2.1
          simp only [k2_vcWeight, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte, zero_add,
            combinedWeight_of_mem hP1, combinedWeight_of_notMem hP0] at hle
          have hrev : revenue P p = (p true).toNNReal := k2_rev_singleton hP1 hP0 p
          rw [WithBot.coe_le_coe, hrev]
          calc ((p true).toNNReal : ℝ≥0∞) ≤ p true := ENNReal.coe_toNNReal_le_self
            _ ≤ ((w false : ℝ≥0) : ℝ≥0∞) := hle
            _ = (w false : ℝ≥0∞) := by push_cast; rfl
      · simp only [edgeRev, hP0, hP1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : w true ≤ w false
        · simp only [hle, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
          apply le_antisymm
          · let p : Pricing Bool := fun _ => ⊤
            have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
                (commitBoolPair false true) p := by
              refine isFeasiblePricing_of_witness (X := {true}) ?_ ?_ ?_ ?_
              · rw [k2_isMinVC_iff]
                simp only [Finset.mem_singleton, Bool.false_eq_true, or_true, k2_vcWeight,
                  ↓reduceIte, zero_add, combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1,
                  le_refl, true_and]
                exact ⟨ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hle), le_add_self⟩
              · simp [k2_vcWeight, combinedWeight_of_notMem hP1]
              · intro u hu; cases u <;> simp_all
              · rw [k2_satisfies_commitBoolPair_iff]; simp
            have hrev : revenue P p = 0 := k2_rev_le_of_notMem_both hP0 hP1 p
            simpa [hrev] using le_optRev_of_isFeasible hp
          · rw [optRev_le_iff]; intro p _
            simp [k2_rev_le_of_notMem_both hP0 hP1 p]
        · simp only [hle, ↓reduceIte, optNatToWithBot_none]
          symm
          refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
          obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
          have hSe : S = {true} := by simpa using hS_unique S hsat
          subst hSe
          have h1 := ((k2_isMinVC_iff _ _).mp hmin).2.1
          simp only [k2_vcWeight, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte, zero_add,
            combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1] at h1
          exact hle (Nat.cast_le.mp (ENNReal.coe_le_coe.mp h1))
  · -- (true, false): S = {false}
    by_cases hP0 : false ∈ P
    · have hP1 : true ∉ P := fun h => hnotBoth ⟨hP0, h⟩
      simp only [edgeRev, hP0, decide_true, ↓reduceIte, optNatToWithBot_some]
      apply le_antisymm
      · let p : Pricing Bool := fun x => if x = false then ((w true : ℝ≥0) : ℝ≥0∞) else ⊤
        have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
            (commitBoolPair true false) p := by
          refine isFeasiblePricing_of_witness (X := {false}) ?_ ?_ ?_ ?_
          · rw [k2_isMinVC_iff]
            simp [k2_vcWeight, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1, p]
          · simp [k2_vcWeight, combinedWeight_of_mem hP0, p]
          · intro u hu hlt
            have huf : u = false := by cases u <;> simp_all
            subst huf; simp
          · rw [k2_satisfies_commitBoolPair_iff]; simp
        have hrev : revenue P p = (w true : ℝ≥0) := by
          rw [k2_rev_singleton hP0 hP1]; simp [p]
        simpa [hrev] using le_optRev_of_isFeasible hp
      · rw [optRev_le_iff]
        intro p hp
        obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
        have hSe : S = {false} := by simpa using hS_unique S hsat
        subst hSe
        have hle := ((k2_isMinVC_iff _ _).mp hmin).2.2.1
        simp only [k2_vcWeight, Finset.mem_singleton, Bool.true_eq_false, ↓reduceIte, add_zero,
          combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1] at hle
        have hrev : revenue P p = (p false).toNNReal := k2_rev_singleton hP0 hP1 p
        rw [WithBot.coe_le_coe, hrev]
        calc ((p false).toNNReal : ℝ≥0∞) ≤ p false := ENNReal.coe_toNNReal_le_self
          _ ≤ ((w true : ℝ≥0) : ℝ≥0∞) := hle
          _ = (w true : ℝ≥0∞) := by push_cast; rfl
    · by_cases hP1 : true ∈ P
      · simp only [edgeRev, hP0, hP1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          optNatToWithBot_some, Nat.cast_zero]
        apply le_antisymm
        · let p : Pricing Bool := fun _ => ⊤
          have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
              (commitBoolPair true false) p := by
            refine isFeasiblePricing_of_witness (X := {false}) ?_ ?_ ?_ ?_
            · rw [k2_isMinVC_iff]
              simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1, p]
            · simp [k2_vcWeight, combinedWeight_of_notMem hP0]
            · intro u _ hlt; simp [p] at hlt
            · rw [k2_satisfies_commitBoolPair_iff]; simp
          have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP1 hP0]; simp [p]
          simpa [hrev] using le_optRev_of_isFeasible hp
        · rw [optRev_le_iff]
          intro p hp
          obtain ⟨S, _, _, hsell, hsat⟩ := hp.exists_witness
          have hSe : S = {false} := by simpa using hS_unique S hsat
          subst hSe
          have htop : p true = ⊤ := by
            by_contra hne
            have hmem := hsell true hP1 (lt_top_iff_ne_top.mpr hne)
            simp at hmem
          have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP1 hP0, htop]; simp
          simp [hrev]
      · simp only [edgeRev, hP0, hP1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : w false ≤ w true
        · simp only [hle, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
          apply le_antisymm
          · let p : Pricing Bool := fun _ => ⊤
            have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
                (commitBoolPair true false) p := by
              refine isFeasiblePricing_of_witness (X := {false}) ?_ ?_ ?_ ?_
              · rw [k2_isMinVC_iff]
                simp only [Finset.mem_singleton, Bool.true_eq_false, true_or, k2_vcWeight,
                  ↓reduceIte, add_zero, combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1,
                  le_refl, true_and]
                exact ⟨ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hle), le_self_add⟩
              · simp [k2_vcWeight, combinedWeight_of_notMem hP0]
              · intro u hu; cases u <;> simp_all
              · rw [k2_satisfies_commitBoolPair_iff]; simp
            have hrev : revenue P p = 0 := k2_rev_le_of_notMem_both hP0 hP1 p
            simpa [hrev] using le_optRev_of_isFeasible hp
          · rw [optRev_le_iff]; intro p _
            simp [k2_rev_le_of_notMem_both hP0 hP1 p]
        · simp only [hle, ↓reduceIte, optNatToWithBot_none]
          symm
          refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
          obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
          have hSe : S = {false} := by simpa using hS_unique S hsat
          subst hSe
          have h1 := ((k2_isMinVC_iff _ _).mp hmin).2.2.1
          simp only [k2_vcWeight, Finset.mem_singleton, Bool.true_eq_false, ↓reduceIte, add_zero,
            combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1] at h1
          exact hle (Nat.cast_le.mp (ENNReal.coe_le_coe.mp h1))
  · -- (true, true): S = {false, true}
    by_cases hP0 : false ∈ P
    · have hP1 : true ∉ P := fun h => hnotBoth ⟨hP0, h⟩
      simp only [edgeRev, hP0, hP1, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq]
      by_cases hw1 : w true = 0
      · simp only [hw1, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
        apply le_antisymm
        · let p : Pricing Bool := fun _ => 0
          have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
              (commitBoolPair true true) p := by
            refine isFeasiblePricing_of_witness (X := {false, true}) ?_ ?_ ?_ ?_
            · rw [k2_isMinVC_iff]
              simp [k2_vcWeight, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1, hw1, p]
            · simp [k2_vcWeight, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1, hw1, p]
            · intro u _ _; cases u <;> simp
            · rw [k2_satisfies_commitBoolPair_iff]; simp
          have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP0 hP1]; simp [p]
          simpa [hrev] using le_optRev_of_isFeasible hp
        · rw [optRev_le_iff]
          intro p hp
          obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
          have hSe : S = {false, true} := by simpa using hS_unique S hsat
          subst hSe
          have hle := ((k2_isMinVC_iff _ _).mp hmin).2.2.1
          simp only [k2_vcWeight, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
            ↓reduceIte, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1, hw1,
            Nat.cast_zero, ENNReal.coe_zero, add_zero, nonpos_iff_eq_zero] at hle
          have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP0 hP1, hle]; simp
          simp [hrev]
      · simp only [hw1, ↓reduceIte, optNatToWithBot_none]
        symm
        refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
        obtain ⟨S, hmin, hfin, _, hsat⟩ := hp.exists_witness
        have hSe : S = {false, true} := by simpa using hS_unique S hsat
        subst hSe
        have hle := ((k2_isMinVC_iff _ _).mp hmin).2.1
        simp only [k2_vcWeight, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
          ↓reduceIte, combinedWeight_of_mem hP0, combinedWeight_of_notMem hP1] at hle hfin
        have hpNeTop : p false ≠ ⊤ := fun htop => by simp [htop] at hfin
        have hw0 : ((w true : ℝ≥0) : ℝ≥0∞) = 0 := by
          have hle' : p false + ((w true : ℝ≥0) : ℝ≥0∞) ≤ p false + 0 := by simpa using hle
          exact le_antisymm ((ENNReal.add_le_add_iff_left hpNeTop).mp hle') bot_le
        exact hw1 (Nat.cast_eq_zero.mp (ENNReal.coe_eq_zero.mp hw0))
    · by_cases hP1 : true ∈ P
      · simp only [edgeRev, hP0, hP1, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, beq_iff_eq]
        by_cases hw0 : w false = 0
        · simp only [hw0, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
          apply le_antisymm
          · let p : Pricing Bool := fun _ => 0
            have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
                (commitBoolPair true true) p := by
              refine isFeasiblePricing_of_witness (X := {false, true}) ?_ ?_ ?_ ?_
              · rw [k2_isMinVC_iff]
                simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1, hw0, p]
              · simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1, hw0, p]
              · intro u _ _; cases u <;> simp
              · rw [k2_satisfies_commitBoolPair_iff]; simp
            have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP1 hP0]; simp [p]
            simpa [hrev] using le_optRev_of_isFeasible hp
          · rw [optRev_le_iff]
            intro p hp
            obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
            have hSe : S = {false, true} := by simpa using hS_unique S hsat
            subst hSe
            have hle := ((k2_isMinVC_iff _ _).mp hmin).2.1
            simp only [k2_vcWeight, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
              ↓reduceIte, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1, hw0,
              Nat.cast_zero, ENNReal.coe_zero, zero_add, nonpos_iff_eq_zero] at hle
            have hrev : revenue P p = 0 := by rw [k2_rev_singleton hP1 hP0, hle]; simp
            simp [hrev]
        · simp only [hw0, ↓reduceIte, optNatToWithBot_none]
          symm
          refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
          obtain ⟨S, hmin, hfin, _, hsat⟩ := hp.exists_witness
          have hSe : S = {false, true} := by simpa using hS_unique S hsat
          subst hSe
          have hle := ((k2_isMinVC_iff _ _).mp hmin).2.2.1
          simp only [k2_vcWeight, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
            ↓reduceIte, combinedWeight_of_notMem hP0, combinedWeight_of_mem hP1] at hle hfin
          have hpNeTop : p true ≠ ⊤ := fun htop => by simp [htop] at hfin
          have hwf : ((w false : ℝ≥0) : ℝ≥0∞) = 0 := by
            have hle' : ((w false : ℝ≥0) : ℝ≥0∞) + p true ≤ 0 + p true := by simpa using hle
            exact le_antisymm ((ENNReal.add_le_add_iff_right hpNeTop).mp hle') bot_le
          exact hw0 (Nat.cast_eq_zero.mp (ENNReal.coe_eq_zero.mp hwf))
      · simp only [edgeRev, hP0, hP1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq]
        by_cases h00 : w false = 0 ∧ w true = 0
        · simp only [h00, and_self, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
          apply le_antisymm
          · let p : Pricing Bool := fun _ => ⊤
            have hp : IsFeasiblePricing K2Graph P (fun x => (w x : ℝ≥0))
                (commitBoolPair true true) p := by
              refine isFeasiblePricing_of_witness (X := {false, true}) ?_ ?_ ?_ ?_
              · rw [k2_isMinVC_iff]
                simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1,
                  h00.1, h00.2]
              · simp [k2_vcWeight, combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1,
                  h00.1, h00.2]
              · intro u hu; cases u <;> simp_all
              · rw [k2_satisfies_commitBoolPair_iff]; simp
            have hrev : revenue P p = 0 := k2_rev_le_of_notMem_both hP0 hP1 p
            simpa [hrev] using le_optRev_of_isFeasible hp
          · rw [optRev_le_iff]; intro p _
            simp [k2_rev_le_of_notMem_both hP0 hP1 p]
        · simp only [h00, ↓reduceIte, optNatToWithBot_none]
          symm
          refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
          obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
          have hSe : S = {false, true} := by simpa using hS_unique S hsat
          subst hSe
          have h1 := ((k2_isMinVC_iff _ _).mp hmin).2.1
          have h2 := ((k2_isMinVC_iff _ _).mp hmin).2.2.1
          simp only [k2_vcWeight, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
            ↓reduceIte, combinedWeight_of_notMem hP0, combinedWeight_of_notMem hP1] at h1 h2
          have h1' : w false + w true ≤ w false :=
            Nat.cast_le.mp (ENNReal.coe_le_coe.mp (by rw [Nat.cast_add, ENNReal.coe_add]; exact h1))
          have h2' : w false + w true ≤ w true :=
            Nat.cast_le.mp (ENNReal.coe_le_coe.mp (by rw [Nat.cast_add, ENNReal.coe_add]; exact h2))
          exact h00 ⟨by omega, by omega⟩

/-- **Case-1 single-edge counterexample to `arXiv:2607.16078` Section 5 (`main.tex:885`)**:
on a single edge `{false, true}` with `false ∈ P` priceable, `true ∉ P` fixed-price of weight `5`,
and commitment selling both vertices, the true optimal revenue is `⊥` (infeasible), whereas the
literal `main.tex:885` formula `paperEdgeRev` returns `some 0`. -/
theorem paperEdgeRev_edge_counterexample :
    optRev K2Graph ({false} : Finset Bool)
      (fun b => ((if b then 5 else 0 : ℕ) : ℝ≥0)) (commitBoolPair true true) = ⊥ ∧
      paperEdgeRev true false 0 5 true true = some 0 := by
  refine ⟨?_, rfl⟩
  have h := edgeRev_eq_optRev ({false} : Finset Bool) (by decide)
    (fun b => if b then 5 else 0) true true
  simpa [edgeRev] using h.symm

end EdgeBaseCase

section PseudoDPDefs

/-- One child transition of the Section 5 DP recurrence (`main.tex:933–943`), parameterized by an
edge revenue function `f : EdgeRevFn`. -/
@[expose] def combinePseudoChild (f : EdgeRevFn) (isPu isPc : Bool) (wc : ℕ)
    (acc cTab : ℕ → Bool → Option ℕ) (x : ℕ) (bu : Bool) : Option ℕ :=
  (List.range (x + 1)).foldl (fun best y =>
    (List.range (wc + 1)).foldl (fun best2 z =>
      let rT := addOptNat (acc y bu)
        (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab z true))
      let rF := addOptNat (acc y bu)
        (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab z false))
      maxOptNat best2 (maxOptNat rT rF)) best) none

theorem combinePseudoChild_eq_foldl (f : EdgeRevFn) (isPu isPc : Bool) (wc : ℕ)
    (acc cTab : ℕ → Bool → Option ℕ) (x : ℕ) (bu : Bool) :
    combinePseudoChild f isPu isPc wc acc cTab x bu =
      (List.range (x + 1)).foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let rT := addOptNat (acc y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab z true))
          let rF := addOptNat (acc y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab z false))
          maxOptNat best2 (maxOptNat rT rF)) best) none := by rfl

/-- Base-case table `rev[u, x, 0, bu]` (`main.tex:956–959`). -/
@[expose] def pseudoDPBase (x : ℕ) (bu : Bool) : Option ℕ :=
  if bu && (x != 0) then none else some 0

theorem pseudoDPBase_false (x : ℕ) : pseudoDPBase x false = some 0 := by
  simp [pseudoDPBase]

theorem pseudoDPBase_true_zero : pseudoDPBase 0 true = some 0 := by
  simp [pseudoDPBase]

theorem pseudoDPBase_true_of_ne_zero {x : ℕ} (hx : x ≠ 0) : pseudoDPBase x true = none := by
  simp [pseudoDPBase, hx]

theorem pseudoDPBase_eq_ite (x : ℕ) (bu : Bool) :
    pseudoDPBase x bu = if bu && (x != 0) then none else some 0 := by rfl

/-- Recursive Section 5 DP table `rev[u, x, |Children(u)|, bu]` on a `RootedTree V`. -/
@[expose] def pseudoDPRec {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ) :
    RootedTree V → (ℕ → Bool → Option ℕ)
  | .node u cs =>
      cs.foldl (fun acc c =>
        combinePseudoChild f (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
          acc (pseudoDPRec f P w c)) pseudoDPBase

theorem pseudoDPRec_node {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (u : V) (cs : List (RootedTree V)) :
    pseudoDPRec f P w (.node u cs) =
      cs.foldl (fun acc c =>
        combinePseudoChild f (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
          acc (pseudoDPRec f P w c)) pseudoDPBase := by
  rw [pseudoDPRec]

/-- Prefix DP table `rev[u, x, i, bu]` over the first `i` children of `u`. -/
def pseudoDPPrefix {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (u : V) (cs : List (RootedTree V)) (i : ℕ) : ℕ → Bool → Option ℕ :=
  (cs.take i).foldl (fun acc c =>
    combinePseudoChild f (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
      acc (pseudoDPRec f P w c)) pseudoDPBase

@[simp]
theorem pseudoDPPrefix_zero {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (u : V) (cs : List (RootedTree V)) :
    pseudoDPPrefix f P w u cs 0 = pseudoDPBase := by
  simp [pseudoDPPrefix]

theorem pseudoDPPrefix_succ {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (u : V) (cs : List (RootedTree V)) {i : ℕ} (hi : i < cs.length) :
    pseudoDPPrefix f P w u cs (i + 1) =
      combinePseudoChild f (decide (u ∈ P)) (decide (cs[i].root ∈ P)) (effWeight P w cs[i].root)
        (pseudoDPPrefix f P w u cs i) (pseudoDPRec f P w cs[i]) := by
  unfold pseudoDPPrefix
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem pseudoDPRec_eq_prefix {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V)
    (w : V → ℕ) (u : V) (cs : List (RootedTree V)) :
    pseudoDPRec f P w (.node u cs) = pseudoDPPrefix f P w u cs cs.length := by
  unfold pseudoDPPrefix
  rw [List.take_length, pseudoDPRec]

/-- Root optimal revenue produced by the Section 5 DP (`max` over root commitment `true`/`false`
at effective weight `effWeight P w t.root`). -/
@[expose] def pseudoDPVal {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (t : RootedTree V) : Option ℕ :=
  let tab := pseudoDPRec f P w t
  let wr := effWeight P w t.root
  maxOptNat (tab wr true) (tab wr false)

theorem pseudoDPVal_eq_max {V : Type*} [DecidableEq V] (f : EdgeRevFn) (P : Finset V) (w : V → ℕ)
    (t : RootedTree V) :
    pseudoDPVal f P w t =
      maxOptNat (pseudoDPRec f P w t (effWeight P w t.root) true)
        (pseudoDPRec f P w t (effWeight P w t.root) false) := by rfl

theorem optNatToWithBot_combinePseudoChild (f : EdgeRevFn) (isPu isPc : Bool) (wc : ℕ)
    (acc cTab : ℕ → Bool → Option ℕ) (x : ℕ) (bu : Bool) :
    optNatToWithBot (combinePseudoChild f isPu isPc wc acc cTab x bu) =
      ⨆ (y : ℕ) (_ : y ≤ x), ⨆ (z : ℕ) (_ : z ≤ wc),
        max (optNatToWithBot (acc y bu) +
              (optNatToWithBot (f isPu isPc (x - y) (wc - z) bu true) +
               optNatToWithBot (cTab z true)))
            (optNatToWithBot (acc y bu) +
              (optNatToWithBot (f isPu isPc (x - y) (wc - z) bu false) +
               optNatToWithBot (cTab z false))) := by
  unfold combinePseudoChild
  let stepOpt (y z : ℕ) : Option ℕ :=
    maxOptNat
      (addOptNat (acc y bu) (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab z true)))
      (addOptNat (acc y bu) (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab z false)))
  let val (y z : ℕ) : WithBot ℝ≥0∞ :=
    max (optNatToWithBot (acc y bu) +
          (optNatToWithBot (f isPu isPc (x - y) (wc - z) bu true) +
           optNatToWithBot (cTab z true)))
        (optNatToWithBot (acc y bu) +
          (optNatToWithBot (f isPu isPc (x - y) (wc - z) bu false) +
           optNatToWithBot (cTab z false)))
  have hval (y z : ℕ) : optNatToWithBot (stepOpt y z) = val y z := by
    simp [stepOpt, val, optNatToWithBot_maxOptNat, optNatToWithBot_addOptNat]
  have hfold : ∀ (l : List ℕ) (init : Option ℕ),
      optNatToWithBot (l.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z => maxOptNat best2 (stepOpt y z)) best) init) =
      max (optNatToWithBot init)
        (⨆ (y : ℕ) (_ : y ∈ l), ⨆ (z : ℕ) (_ : z ≤ wc), val y z) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      rw [List.foldl_cons, ih]
      have hinner : optNatToWithBot ((List.range (wc + 1)).foldl
          (fun best2 z => maxOptNat best2 (stepOpt a z)) init) =
        max (optNatToWithBot init) (⨆ (z : ℕ) (_ : z ≤ wc), val a z) := by
        rw [optNatToWithBot_foldl_maxOptNat]
        congr 1
        apply le_antisymm
        · refine iSup₂_le fun z hz => ?_
          rw [List.mem_range] at hz
          rw [hval]
          exact le_iSup₂_of_le z (by omega) le_rfl
        · refine iSup₂_le fun z hz => ?_
          refine le_iSup₂_of_le z (List.mem_range.mpr (by omega)) ?_
          rw [hval]
      rw [hinner]
      apply le_antisymm
      · refine max_le (max_le (le_max_left _ _) ?_) ?_
        · exact le_trans (le_iSup₂_of_le a List.mem_cons_self le_rfl) (le_max_right _ _)
        · refine iSup₂_le fun y hy => ?_
          exact le_trans (le_iSup₂_of_le y (List.mem_cons_of_mem _ hy) le_rfl) (le_max_right _ _)
      · refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (iSup₂_le fun y hy => ?_)
        rcases List.mem_cons.mp hy with rfl | hrest
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_trans (le_iSup₂_of_le y hrest le_rfl) (le_max_right _ _)
  change optNatToWithBot ((List.range (x + 1)).foldl (fun best y =>
    (List.range (wc + 1)).foldl (fun best2 z => maxOptNat best2 (stepOpt y z)) best) none) = _
  rw [hfold, optNatToWithBot_none, max_eq_right bot_le]
  apply le_antisymm
  · refine iSup₂_le fun y hy => ?_
    rw [List.mem_range] at hy
    exact le_iSup₂_of_le y (by omega) le_rfl
  · refine iSup₂_le fun y hy => ?_
    exact le_iSup₂_of_le y (List.mem_range.mpr (by omega)) le_rfl

end PseudoDPDefs

end Papers.arxiv_2607_16078
