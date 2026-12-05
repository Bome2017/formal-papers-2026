module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Duc Nguyen, Tuyen Van Kieu, Khanh Van
   To, "Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with
   Idle-Time Balancing", arXiv:2608.00614, https://arxiv.org/abs/2608.00614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_00614.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.TakeDrop

/-!
# Core Feasibility CNF, Sinz Sequential Counter, and Precedence Encodings (Proposition 3)

This module formalizes Sections 4.2 and 4.3 of `arXiv:2608.00614` on top of
`Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.CNF.ExactlyOne`:

* Tseitin CNF helpers (`iffOrCNF`, `iffAndCNF`) for disjunction and conjunction equivalences.
* Sinz's sequential counter CNF (`seqCounterCNF`, Sinz 2005) encoding `∑_{x ∈ xs} x ≤ K`.
* Core feasibility CNF (`coreFeasCNF`, `eq:core-cnf`) and `Full`-domain exclusion unit clauses
  (`fullDomainUnitCNF`, `main.tex:141`).
* `Pairwise` (`eq:pairwise-precedence`) and `SparseSuffix` (`eq:sparse-suffix`, `eq:suffix-link`)
  precedence CNF encodings.

## Main results

* `eval_seqCounterCNF_sound`, `exists_seqCounterCNF_iff`: exact soundness and completeness of the
  Sinz sequential counter cardinality encoding.
* `suffix_equivalence`, `B2BInstance.suffix_equivalence_direct`,
  `B2BInstance.suffix_equivalence_closure`: **Proposition 3 (`prop:suffix-equivalence`)**, proving
  that `Pairwise` and `SparseSuffix` represent the exact same meeting-slot assignments for any
  precedence relation set (in particular `Direct-E` and `Closure-E*`), with unique auxiliary
  suffix assignments.
* `length_interiorCuts_le`, `length_sparseSuffixDefCNF_le`, `length_sparseSuffixLinkCNF_le`:
  variable and clause size bounds from the proof sketch of Proposition 3 (`main.tex:189`).
* `B2BInstance.exists_coreFeasCNF_iff`: exact equivalence between `coreFeasCNF` models and
  conflict-free, capacity-respecting schedules on active domains `A`.
-/

public section

namespace Papers.arxiv_2608_00614

open Cslib.Logic.PL

universe u v w

/-! ### Tseitin CNF Equivalence Builders -/

section Tseitin

variable {V : Type w}

/-- Tseitin CNF encoding `q ↔ ⋁_{l ∈ ls} l`: one forward clause `(¬q ∨ ⋁ l)` and one binary
backward clause `(¬l ∨ q)` per literal `l ∈ ls`. -/
@[expose] def iffOrCNF (q : V) (ls : List (Literal V)) : CNF V :=
  ((q, false) :: ls) :: ls.map fun l ↦ [l.negate, (q, true)]

/-- Clause count of `iffOrCNF`: exactly `ls.length + 1` clauses. -/
@[simp] theorem length_iffOrCNF (q : V) (ls : List (Literal V)) :
    (iffOrCNF q ls).length = ls.length + 1 := by
  simp [iffOrCNF]

/-- Exact semantics of `iffOrCNF`: `σ q = true` iff some literal in `ls` evaluates to `true`. -/
theorem eval_iffOrCNF_eq_true_iff (σ : V → Bool) (q : V) (ls : List (Literal V)) :
    (iffOrCNF q ls).eval σ = true ↔ (σ q = true ↔ ∃ l ∈ ls, Literal.eval σ l = true) := by
  simp only [iffOrCNF, CNF.eval_cons, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, Literal.eval_negate,
    Bool.or_eq_true, beq_iff_eq, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨hfwd, hbwd⟩
    constructor
    · intro hq
      rcases hfwd with hqf | ⟨l, hl, hσl⟩
      · rw [hq] at hqf
        cases hqf
      · exact ⟨l, hl, by simp [Literal.eval, hσl]⟩
    · rintro ⟨l, hl, hσl⟩
      rcases hbwd l hl with hneg | hq
      · rw [hσl] at hneg
        cases hneg
      · exact hq
  · intro hiff
    refine ⟨?_, fun l hl ↦ ?_⟩
    · cases hq : σ q with
      | false => exact Or.inl rfl
      | true =>
        rcases hiff.mp hq with ⟨l, hl, hσl⟩
        exact Or.inr ⟨l, hl, (Literal.eval_eq_true_iff σ l).mp hσl⟩
    · cases hlval : Literal.eval σ l with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hiff.mpr ⟨l, hl, hlval⟩)

/-- Every variable occurring in `iffOrCNF q ls` is either `q` or appears in `ls`. -/
theorem mem_iffOrCNF_var {q v : V} {ls : List (Literal V)} {cl : Clause V}
    {b : Bool} (hcl : cl ∈ iffOrCNF q ls) (hlb : (v, b) ∈ cl) :
    v = q ∨ ∃ l ∈ ls, l.1 = v := by
  simp only [iffOrCNF, List.mem_cons, List.mem_map] at hcl
  rcases hcl with rfl | ⟨l, hl, rfl⟩
  · simp only [List.mem_cons] at hlb
    rcases hlb with h1 | h2
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr ⟨(v, b), h2, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with h1 | h2
    · refine Or.inr ⟨l, hl, ?_⟩
      have := congrArg Prod.fst h1
      simpa [Std.Sat.Literal.negate] using this.symm
    · exact Or.inl (congrArg Prod.fst h2)

/-- Tseitin CNF encoding `q ↔ ⋀_{l ∈ ls} l`: one backward clause `(q ∨ ⋁ ¬l)` and one binary
forward clause `(¬q ∨ l)` per literal `l ∈ ls`. -/
@[expose] def iffAndCNF (q : V) (ls : List (Literal V)) : CNF V :=
  ((q, true) :: ls.map Std.Sat.Literal.negate) :: ls.map fun l ↦ [(q, false), l]

/-- Clause count of `iffAndCNF`: exactly `ls.length + 1` clauses. -/
@[simp] theorem length_iffAndCNF (q : V) (ls : List (Literal V)) :
    (iffAndCNF q ls).length = ls.length + 1 := by
  simp [iffAndCNF]

/-- Exact semantics of `iffAndCNF`: `σ q = true` iff every literal in `ls` evaluates to `true`. -/
theorem eval_iffAndCNF_eq_true_iff (σ : V → Bool) (q : V) (ls : List (Literal V)) :
    (iffAndCNF q ls).eval σ = true ↔ (σ q = true ↔ ∀ l ∈ ls, Literal.eval σ l = true) := by
  simp only [iffAndCNF, CNF.eval_cons, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true,
    beq_iff_eq, Clause.eval_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨hbwd, hfwd⟩
    constructor
    · intro hq l hl
      rcases hfwd l hl with hqf | hσl
      · rw [hq] at hqf
        cases hqf
      · exact hσl
    · intro hall
      rcases hbwd with hq | ⟨l', ⟨l, hl, rfl⟩, hneg⟩
      · exact hq
      · have htrue := hall l hl
        have hval := (Literal.eval_eq_true_iff σ l.negate).mpr hneg
        rw [Literal.eval_negate, htrue] at hval
        cases hval
  · intro hiff
    refine ⟨?_, fun l hl ↦ ?_⟩
    · cases hq : σ q with
      | true => exact Or.inl rfl
      | false =>
        have hnotall : ¬ ∀ l ∈ ls, Literal.eval σ l = true := by
          intro hall
          have := hiff.mpr hall
          rw [hq] at this
          cases this
        push Not at hnotall
        rcases hnotall with ⟨l, hl, hne⟩
        have hfalse : Literal.eval σ l = false := Bool.eq_false_iff.mpr hne
        refine Or.inr ⟨l.negate, ⟨l, hl, rfl⟩, ?_⟩
        rw [← Literal.eval_eq_true_iff, Literal.eval_negate, hfalse]
        rfl
    · cases hq : σ q with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hiff.mp hq l hl)

/-- Every variable occurring in `iffAndCNF q ls` is either `q` or appears in `ls`. -/
theorem mem_iffAndCNF_var {q v : V} {ls : List (Literal V)} {cl : Clause V}
    {b : Bool} (hcl : cl ∈ iffAndCNF q ls) (hlb : (v, b) ∈ cl) :
    v = q ∨ ∃ l ∈ ls, l.1 = v := by
  simp only [iffAndCNF, List.mem_cons, List.mem_map] at hcl
  rcases hcl with rfl | ⟨l, hl, rfl⟩
  · simp only [List.mem_cons, List.mem_map] at hlb
    rcases hlb with h1 | ⟨l, hl, h2⟩
    · exact Or.inl (congrArg Prod.fst h1)
    · refine Or.inr ⟨l, hl, ?_⟩
      have := congrArg Prod.fst h2
      simpa [Std.Sat.Literal.negate] using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlb
    rcases hlb with h1 | h2
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr ⟨l, hl, (congrArg Prod.fst h2).symm⟩

end Tseitin

/-! ### Sinz Sequential Counter Encoding (`∑_{x ∈ xs} x ≤ K`) -/

section SequentialCounter

variable {V : Type w}

/-- Clauses for step `i` of Sinz's sequential counter (`sinz2005`) with capacity `K ≥ 1`. -/
@[expose] def seqCounterStepCNF (xs : List V) (reg : ℕ → ℕ → V) (K : ℕ) (i : ℕ) : CNF V :=
  match xs[i]? with
  | none => []
  | some x =>
    let base : CNF V := [[(x, false), (reg i 1, true)]]
    if i = 0 then
      base
    else
      let prop : CNF V :=
        (List.range' 1 K).map fun j ↦ [(reg (i - 1) j, false), (reg i j, true)]
      let incr : CNF V :=
        (List.range' 2 (K - 1)).map fun j ↦
          [(x, false), (reg (i - 1) (j - 1), false), (reg i j, true)]
      let overflow : CNF V := [[(x, false), (reg (i - 1) K, false)]]
      base ++ prop ++ incr ++ overflow

/-- Sinz's sequential counter CNF (`sinz2005`) encoding `xs.countP σ ≤ K` using auxiliary
register variables `reg i j` for `0 ≤ i < xs.length` and `1 ≤ j ≤ K`. -/
@[expose] def seqCounterCNF (xs : List V) (reg : ℕ → ℕ → V) (K : ℕ) : CNF V :=
  if K = 0 then
    xs.map fun x ↦ [(x, false)]
  else
    (List.range xs.length).flatMap (seqCounterStepCNF xs reg K)

/-- Helper: `countP` of `xs.take (i + 1)` splits into `xs.take i` plus the indicator of `xs[i]`. -/
private theorem countP_take_succ {α : Type*} (p : α → Bool) (xs : List α) {i : ℕ}
    (hi : i < xs.length) :
    (xs.take (i + 1)).countP p = (xs.take i).countP p + if p xs[i] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]

/-- Soundness of Sinz's sequential counter: any model `σ` of `seqCounterCNF xs reg K` sets at
most `K` variables in `xs` to `true`. -/
theorem eval_seqCounterCNF_sound {xs : List V} {reg : ℕ → ℕ → V} {K : ℕ} {σ : V → Bool}
    (h : (seqCounterCNF xs reg K).eval σ = true) : xs.countP σ ≤ K := by
  unfold seqCounterCNF at h
  split_ifs at h with hK
  · subst hK
    rw [Nat.le_zero, List.countP_eq_zero]
    rw [CNF.eval_map_eq_true_iff] at h
    intro x hx
    have hcl := h x hx
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
      beq_iff_eq] at hcl
    simp [hcl]
  · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [CNF.eval_flatMap_eq_true_iff] at h
    have hinv : ∀ i, i < xs.length →
        (xs.take (i + 1)).countP σ ≤ K ∧
          ∀ j, 1 ≤ j → j ≤ (xs.take (i + 1)).countP σ → σ (reg i j) = true := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hstep := h 0 (List.mem_range.mpr hi)
        simp only [seqCounterStepCNF, List.getElem?_eq_getElem hi, ↓reduceIte,
          CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
          Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at hstep
        have hcnt : (xs.take 1).countP σ = if σ xs[0] then 1 else 0 := by
          simpa using countP_take_succ σ xs hi
        rw [hcnt]
        cases hx0 : σ xs[0] with
        | false =>
          refine ⟨by simp, fun j hj1 hj2 ↦ ?_⟩
          simp at hj2
          omega
        | true =>
          refine ⟨by simpa using hKpos, fun j hj1 hj2 ↦ ?_⟩
          simp only [↓reduceIte] at hj2
          have hj : j = 1 := by omega
          subst hj
          rcases hstep with hxf | hr
          · rw [hx0] at hxf
            cases hxf
          · exact hr
      | succ i ih =>
        intro hi
        obtain ⟨hc_le, hreg_prev⟩ := ih (by omega)
        have hstep := h (i + 1) (List.mem_range.mpr hi)
        simp only [seqCounterStepCNF, List.getElem?_eq_getElem hi, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, CNF.eval_append,
          Bool.and_eq_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          CNF.eval_map_eq_true_iff, List.mem_range'_1, Clause.eval_cons, Clause.eval_nil,
          Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at hstep
        rcases hstep with ⟨⟨⟨hbase, hprop⟩, hincr⟩, hover⟩
        have hcnt := countP_take_succ σ xs hi
        rw [hcnt]
        cases hxi : σ xs[i + 1] with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          refine ⟨hc_le, fun j hj1 hj2 ↦ ?_⟩
          have hp := hprop j ⟨hj1, by omega⟩
          have hprev := hreg_prev j hj1 hj2
          rcases hp with hpf | hr
          · rw [hprev] at hpf
            cases hpf
          · exact hr
        | true =>
          simp only [↓reduceIte]
          have hltK : (xs.take (i + 1)).countP σ < K := by
            by_contra hge
            have heqK : (xs.take (i + 1)).countP σ = K := by omega
            have hrK := hreg_prev K hKpos (by omega)
            rcases hover with hxf | hrKf
            · rw [hxi] at hxf
              cases hxf
            · rw [hrK] at hrKf
              cases hrKf
          refine ⟨by omega, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjEq : j = 1
          · subst hjEq
            rcases hbase with hxf | hr
            · rw [hxi] at hxf
              cases hxf
            · exact hr
          · have hj2ge : 2 ≤ j := by omega
            have hprev := hreg_prev (j - 1) (by omega) (by omega)
            have hi_cl := hincr j ⟨hj2ge, by omega⟩
            rcases hi_cl with hxf | hpf | hr
            · rw [hxi] at hxf
              cases hxf
            · rw [hprev] at hpf
              cases hpf
            · exact hr
    cases hlen : xs.length with
    | zero =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp
    | succ n =>
      have hlast := (hinv n (by omega)).1
      have htake : xs.take (n + 1) = xs := List.take_of_length_le (by omega)
      rwa [htake] at hlast

/-- Completeness of Sinz's sequential counter: if `xs.countP σ₀ ≤ K` and the registers `reg i j`
(`i < xs.length`, `1 ≤ j ≤ K`) are pairwise distinct and disjoint from `xs`, then `σ₀` extends
to a model of `seqCounterCNF xs reg K` agreeing with `σ₀` outside the registers. -/
theorem exists_seqCounterCNF_of_countP_le {xs : List V} {reg : ℕ → ℕ → V} {K : ℕ}
    {σ₀ : V → Bool}
    (hdisj : ∀ x ∈ xs, ∀ i j, i < xs.length → 1 ≤ j → j ≤ K → reg i j ≠ x)
    (hinj : ∀ i₁ j₁ i₂ j₂, i₁ < xs.length → 1 ≤ j₁ → j₁ ≤ K →
      i₂ < xs.length → 1 ≤ j₂ → j₂ ≤ K → reg i₁ j₁ = reg i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hle : xs.countP σ₀ ≤ K) :
    ∃ σ : V → Bool,
      (∀ v, (∀ i j, i < xs.length → 1 ≤ j → j ≤ K → v ≠ reg i j) → σ v = σ₀ v) ∧
      (seqCounterCNF xs reg K).eval σ = true := by
  classical
  let σ : V → Bool := fun v ↦
    if h : ∃ i < xs.length, ∃ j, 1 ≤ j ∧ j ≤ K ∧ v = reg i j then
      let i := h.choose
      let j := h.choose_spec.2.choose
      decide (j ≤ (xs.take (i + 1)).countP σ₀)
    else
      σ₀ v
  have hσ_out : ∀ v, (∀ i j, i < xs.length → 1 ≤ j → j ≤ K → v ≠ reg i j) → σ v = σ₀ v := by
    intro v hv
    have hnot : ¬ ∃ i < xs.length, ∃ j, 1 ≤ j ∧ j ≤ K ∧ v = reg i j := by
      rintro ⟨i, hi, j, hj1, hj2, heq⟩
      exact hv i j hi hj1 hj2 heq
    simp [σ, hnot]
  have hσ_in : ∀ x ∈ xs, σ x = σ₀ x := fun x hx ↦
    hσ_out x fun i j hi hj1 hj2 heq ↦ hdisj x hx i j hi hj1 hj2 heq.symm
  have hσ_reg : ∀ i j, i < xs.length → 1 ≤ j → j ≤ K →
      σ (reg i j) = decide (j ≤ (xs.take (i + 1)).countP σ₀) := by
    intro i j hi hj1 hj2
    have hex : ∃ i' < xs.length, ∃ j', 1 ≤ j' ∧ j' ≤ K ∧ reg i j = reg i' j' :=
      ⟨i, hi, j, hj1, hj2, rfl⟩
    simp only [σ, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    have hj_spec := hspec.2.choose_spec
    have heq := hinj i j hex.choose hspec.2.choose hi hj1 hj2 hspec.1 hj_spec.1 hj_spec.2.1
      hj_spec.2.2
    have hi_eq : hex.choose = i := heq.1.symm
    have hj_eq : hspec.2.choose = j := heq.2.symm
    rw [hj_eq, hi_eq]
  refine ⟨σ, hσ_out, ?_⟩
  unfold seqCounterCNF
  split_ifs with hK
  · subst hK
    rw [CNF.eval_map_eq_true_iff]
    intro x hx
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq]
    rw [hσ_in x hx]
    have hzero : xs.countP σ₀ = 0 := Nat.le_zero.mp hle
    have := List.countP_eq_zero.mp hzero x hx
    exact Bool.eq_false_iff.mpr this
  · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [CNF.eval_flatMap_eq_true_iff]
    intro i hi_mem
    have hi : i < xs.length := List.mem_range.mp hi_mem
    have hxi_mem : xs[i] ∈ xs := List.getElem_mem hi
    have hxi_eq : σ xs[i] = σ₀ xs[i] := hσ_in xs[i] hxi_mem
    have hcnt := countP_take_succ σ₀ xs hi
    simp only [seqCounterStepCNF, List.getElem?_eq_getElem hi]
    split_ifs with hi0
    · subst hi0
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
      rw [hxi_eq, hσ_reg 0 1 hi le_rfl hKpos, decide_eq_true_eq]
      cases hx : σ₀ xs[0] with
      | false => exact Or.inl rfl
      | true =>
        right
        simp [hcnt, hx]
    · simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        CNF.eval_map_eq_true_iff, List.mem_range'_1, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hxi_eq, hσ_reg i 1 hi le_rfl hKpos, decide_eq_true_eq]
        cases hx : σ₀ xs[i] with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [hcnt, hx]
          simp
      · intro j hj
        rw [hσ_reg (i - 1) j (by omega) hj.1 (by omega), hσ_reg i j hi hj.1 (by omega),
          decide_eq_false_iff_not, decide_eq_true_eq]
        have hprev_eq : i - 1 + 1 = i := by omega
        rw [hprev_eq]
        by_cases hle' : j ≤ (xs.take i).countP σ₀
        · exact Or.inr (by omega)
        · exact Or.inl hle'
      · intro j hj
        rw [hxi_eq, hσ_reg (i - 1) (j - 1) (by omega) (by omega) (by omega),
          hσ_reg i j hi (by omega) (by omega), decide_eq_false_iff_not, decide_eq_true_eq]
        have hprev_eq : i - 1 + 1 = i := by omega
        rw [hprev_eq]
        cases hx : σ₀ xs[i] with
        | false => exact Or.inl rfl
        | true =>
          by_cases hprev : j - 1 ≤ (xs.take i).countP σ₀
          · right
            right
            rw [hcnt, hx]
            simp only [↓reduceIte]
            omega
          · exact Or.inr (Or.inl hprev)
      · rw [hxi_eq, hσ_reg (i - 1) K (by omega) hKpos le_rfl, decide_eq_false_iff_not]
        have hprev_eq : i - 1 + 1 = i := by omega
        rw [hprev_eq]
        cases hx : σ₀ xs[i] with
        | false => exact Or.inl rfl
        | true =>
          right
          intro hKprev
          have htake_le : (xs.take (i + 1)).countP σ₀ ≤ xs.countP σ₀ := by
            conv_rhs => rw [← List.take_append_drop (i + 1) xs]
            rw [List.countP_append]
            omega
          rw [hcnt, hx] at htake_le
          simp only [↓reduceIte] at htake_le
          omega

end SequentialCounter

/-! ### `Pairwise` vs. `SparseSuffix` Precedence Encodings (Section 4.3, Proposition 3) -/

/-- Variables of the precedence CNF encodings: meeting-slot assignment variables `x_{m, t}`
and sparse shared-suffix variables `q_{m, c}`. -/
inductive PrecVar (M : Type u) where
  /-- Assignment variable `x_{m, t}` (meeting `m` assigned to slot `t`). -/
  | assign (m : M) (t : ℕ)
  /-- Sparse suffix variable `q_{m, c}` (meeting `m` assigned to some slot at index `≥ c`). -/
  | suffix (m : M) (c : ℕ)
deriving DecidableEq

/-- Helper bounding the length of `flatMap` by the sum of upper bounds. -/
private theorem length_flatMap_le_sum_map {α : Type u} {β : Type v} (l : List α) (f : α → List β)
    (g : α → ℕ) (h : ∀ a ∈ l, (f a).length ≤ g a) :
    (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

section PrecedenceEncodings

variable {M : Type u}

/-- Sorted active domain `A_i = (a_{i, 0}, ..., a_{i, n_i - 1})` in increasing order. -/
@[expose] def sortedDom (A : M → Finset ℕ) (i : M) : List ℕ :=
  (A i).sort (· ≤ ·)

/-- Membership in `sortedDom A i` coincides with membership in `A i`. -/
@[simp] theorem mem_sortedDom {A : M → Finset ℕ} {i : M} {t : ℕ} :
    t ∈ sortedDom A i ↔ t ∈ A i :=
  Finset.mem_sort (· ≤ ·)

/-- Length of `sortedDom A i` equals `|A_i|`. -/
@[simp] theorem length_sortedDom (A : M → Finset ℕ) (i : M) :
    (sortedDom A i).length = (A i).card :=
  Finset.length_sort (· ≤ ·)

/-- `sortedDom A i` is strictly increasing. -/
theorem sortedDom_pairwise_lt (A : M → Finset ℕ) (i : M) :
    (sortedDom A i).Pairwise (· < ·) := by
  have hle : (sortedDom A i).Pairwise (· ≤ ·) := Finset.pairwise_sort (A i) (· ≤ ·)
  have hnd : (sortedDom A i).Nodup := Finset.sort_nodup (A i) (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun j k hj hk hjk ↦ by
    have hle' := List.pairwise_iff_getElem.mp hle j k hj hk hjk
    have hne' := List.pairwise_iff_getElem.mp hnd j k hj hk hjk
    omega

/-- The predecessor-domain cut index `c(i, j, u) = min {r ∈ {0, ..., n_i - 1} : a_{i, r} + d > u}`
(taking `n_i` if the set is empty; `main.tex:176, 183`). -/
@[expose] def cutIndex (A : M → Finset ℕ) (i : M) (d u : ℕ) : ℕ :=
  (sortedDom A i).findIdx fun t ↦ decide (t + d > u)

/-- `cutIndex A i d u ≤ |A_i|`. -/
theorem cutIndex_le_card (A : M → Finset ℕ) (i : M) (d u : ℕ) :
    cutIndex A i d u ≤ (A i).card := by
  rw [← length_sortedDom A i]
  exact List.findIdx_le_length

/-- Key monotonicity characterization of `cutIndex`: for every `r < |A_i|`,
`cutIndex A i d u ≤ r` if and only if `a_{i, r} + d > u`. -/
theorem cutIndex_le_iff (A : M → Finset ℕ) (i : M) (d u : ℕ) {r : ℕ}
    (hr : r < (sortedDom A i).length) :
    cutIndex A i d u ≤ r ↔ (sortedDom A i)[r] + d > u := by
  constructor
  · intro hle
    have hlt : cutIndex A i d u < (sortedDom A i).length := lt_of_le_of_lt hle hr
    have hpred : decide ((sortedDom A i)[cutIndex A i d u] + d > u) = true :=
      List.findIdx_getElem (w := hlt)
    rw [decide_eq_true_eq] at hpred
    have hmono : (sortedDom A i)[cutIndex A i d u] ≤ (sortedDom A i)[r] := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp (sortedDom_pairwise_lt A i) _ _ hlt hr hlt')
    omega
  · intro hgt
    by_contra hnotle
    have hlt : r < cutIndex A i d u := Nat.lt_of_not_le hnotle
    have hfalse := List.not_of_lt_findIdx hlt
    rw [decide_eq_false_iff_not] at hfalse
    omega

/-- `cutIndex A i d u = 0` (with `A i` nonempty) iff every `t ∈ A i` satisfies `t + d > u`. -/
theorem cutIndex_eq_zero_iff (A : M → Finset ℕ) (i : M) (d u : ℕ) (hne : (A i).Nonempty) :
    cutIndex A i d u = 0 ↔ ∀ t ∈ A i, t + d > u := by
  have hlen : 0 < (sortedDom A i).length := by
    rw [length_sortedDom]
    exact Finset.card_pos.mpr hne
  constructor
  · intro h0 t ht
    rw [← mem_sortedDom] at ht
    rcases List.getElem_of_mem ht with ⟨r, hr, rfl⟩
    exact (cutIndex_le_iff A i d u hr).mp (by omega)
  · intro hall
    have h0 : (sortedDom A i)[0] + d > u :=
      hall _ ((mem_sortedDom).mp (List.getElem_mem hlen))
    have hle := (cutIndex_le_iff A i d u hlen).mpr h0
    omega

/-- `cutIndex A i d u = |A_i|` iff no `t ∈ A i` satisfies `t + d > u`. -/
theorem cutIndex_eq_card_iff (A : M → Finset ℕ) (i : M) (d u : ℕ) :
    cutIndex A i d u = (A i).card ↔ ∀ t ∈ A i, ¬ (t + d > u) := by
  constructor
  · intro hcard t ht
    rw [← mem_sortedDom] at ht
    rcases List.getElem_of_mem ht with ⟨r, hr, rfl⟩
    intro hgt
    have hle := (cutIndex_le_iff A i d u hr).mpr hgt
    rw [length_sortedDom] at hr
    omega
  · intro hall
    apply le_antisymm (cutIndex_le_card A i d u)
    by_contra hlt
    have hlt' : cutIndex A i d u < (sortedDom A i).length := by
      rw [length_sortedDom]
      omega
    have hgt := (cutIndex_le_iff A i d u hlt').mp le_rfl
    exact hall _ ((mem_sortedDom).mp (List.getElem_mem hlt')) hgt

/-- Elements of `(sortedDom A i).drop c` are precisely those with index `≥ c`. -/
theorem mem_drop_sortedDom_iff (A : M → Finset ℕ) (i : M) (d u : ℕ) (t : ℕ) :
    t ∈ (sortedDom A i).drop (cutIndex A i d u) ↔ t ∈ A i ∧ t + d > u := by
  constructor
  · intro ht
    rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
    rw [List.length_drop] at hk
    rw [List.getElem_drop]
    have hidx : cutIndex A i d u + k < (sortedDom A i).length := by omega
    refine ⟨(mem_sortedDom).mp (List.getElem_mem hidx), ?_⟩
    exact (cutIndex_le_iff A i d u hidx).mp (Nat.le_add_right _ _)
  · rintro ⟨ht, hgt⟩
    rw [← mem_sortedDom] at ht
    rcases List.getElem_of_mem ht with ⟨r, hr, rfl⟩
    have hle := (cutIndex_le_iff A i d u hr).mpr hgt
    have hdrop_eq : (sortedDom A i)[r] =
        ((sortedDom A i).drop (cutIndex A i d u))[r - cutIndex A i d u]'(by
          rw [List.length_drop]; omega) := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [hdrop_eq]
    exact List.getElem_mem _

/-- **Pairwise** precedence clauses for a single relation `r = (i, j, d)`
(`eq:pairwise-precedence`). -/
@[expose] def pairwiseRelCNF (A : M → Finset ℕ) (r : PrecRel M) : CNF (PrecVar M) :=
  (sortedDom A r.pred).flatMap fun t ↦
    ((sortedDom A r.succ).filter fun u ↦ decide (t + r.dist > u)).map fun u ↦
      [(.assign r.pred t, false), (.assign r.succ u, false)]

/-- **Pairwise** precedence CNF for a finite relation set `R` (`eq:pairwise-precedence`). -/
noncomputable def pairwisePrecCNF (A : M → Finset ℕ) (R : Finset (PrecRel M)) : CNF (PrecVar M) :=
  R.toList.flatMap (pairwiseRelCNF A)

/-- Exact evaluation characterization of `pairwisePrecCNF`. -/
theorem eval_pairwisePrecCNF_eq_true_iff (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (σ : PrecVar M → Bool) :
    (pairwisePrecCNF A R).eval σ = true ↔
      ∀ r ∈ R, ∀ t ∈ A r.pred, ∀ u ∈ A r.succ, t + r.dist > u →
        σ (.assign r.pred t) = false ∨ σ (.assign r.succ u) = false := by
  simp only [pairwisePrecCNF, pairwiseRelCNF, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, Finset.mem_toList, mem_sortedDom, List.mem_filter,
    decide_eq_true_eq, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h r hr t ht u hu hgt
    exact h r hr t ht u ⟨hu, hgt⟩
  · intro h r hr t ht u ⟨hu, hgt⟩
    exact h r hr t ht u hu hgt

/-- All queried cut indices for predecessor `i` across relation set `R`. -/
@[expose] def queriedCuts [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M)) (i : M) :
    Finset ℕ :=
  (R.filter fun r ↦ r.pred = i).biUnion fun r ↦ (A r.succ).image fun u ↦ cutIndex A i r.dist u

/-- Distinct interior cut indices `0 < c < n_i` queried for predecessor `i` (`main.tex:174`). -/
@[expose] def interiorCutsFinset [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (i : M) : Finset ℕ :=
  (queriedCuts A R i).filter fun c ↦ 0 < c ∧ c < (A i).card

/-- Sorted list `c_1 < ... < c_s` of distinct interior cut indices for predecessor `i`. -/
@[expose] def interiorCuts [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M)) (i : M) :
    List ℕ :=
  (interiorCutsFinset A R i).sort (· ≤ ·)

/-- **Size bound (Proposition 3 proof sketch, `main.tex:189`)**: the number of suffix variables
created for predecessor `i` is at most the number `C_i` of queried cut indices. -/
theorem length_interiorCuts_le [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (i : M) :
    (interiorCuts A R i).length ≤ (queriedCuts A R i).card := by
  rw [interiorCuts, Finset.length_sort]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Membership characterization for `interiorCuts A R i`. -/
theorem mem_interiorCuts [DecidableEq M] {A : M → Finset ℕ} {R : Finset (PrecRel M)} {i : M}
    {c : ℕ} :
    c ∈ interiorCuts A R i ↔
      (∃ r ∈ R, r.pred = i ∧ ∃ u ∈ A r.succ, cutIndex A i r.dist u = c) ∧
        0 < c ∧ c < (A i).card := by
  simp only [interiorCuts, Finset.mem_sort, interiorCutsFinset, Finset.mem_filter,
    queriedCuts, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨r, ⟨hr, hpred⟩, u, hu, hcut⟩, hpos, hlt⟩
    exact ⟨⟨r, hr, hpred, u, hu, hcut⟩, hpos, hlt⟩
  · rintro ⟨⟨r, hr, hpred, u, hu, hcut⟩, hpos, hlt⟩
    exact ⟨⟨r, ⟨hr, hpred⟩, u, hu, hcut⟩, hpos, hlt⟩

/-- `interiorCuts A R i` is strictly increasing. -/
theorem interiorCuts_isChain_lt [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (i : M) :
    (interiorCuts A R i).IsChain (· < ·) := by
  unfold interiorCuts
  have hle := Finset.pairwise_sort (interiorCutsFinset A R i) (· ≤ ·)
  have hnd := Finset.sort_nodup (interiorCutsFinset A R i) (· ≤ ·)
  have hpw : ((interiorCutsFinset A R i).sort (· ≤ ·)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun j k hj hk hjk ↦ by
      have h1 := List.pairwise_iff_getElem.mp hle j k hj hk hjk
      have h2 := List.pairwise_iff_getElem.mp hnd j k hj hk hjk
      omega
  exact hpw.isChain

/-- Recursive chain of Tseitin defining clauses for `SparseSuffix` (`eq:sparse-suffix`):
for `c_1 < ... < c_s < n_i`, defines
`q_{i, c_ℓ} ↔ (⋁_{r = c_ℓ}^{c_{ℓ+1} - 1} x_{i, a_{i, r}}) ∨ q_{i, c_{ℓ+1}}`
with `c_{s+1} = n_i` and `q_{i, n_i} = ⊥`. -/
@[expose] def sparseSuffixChainCNF (dom : List ℕ) (i : M) : List ℕ → CNF (PrecVar M)
  | [] => []
  | [c] =>
    let seg := (dom.drop c).map fun t ↦ (PrecVar.assign i t, true)
    iffOrCNF (.suffix i c) seg
  | c :: cNext :: rest =>
    let seg := ((dom.take cNext).drop c).map fun t ↦ (PrecVar.assign i t, true)
    iffOrCNF (.suffix i c) (seg ++ [(.suffix i cNext, true)]) ++
      sparseSuffixChainCNF dom i (cNext :: rest)

/-- Exact semantics of `sparseSuffixChainCNF`: holds iff every cut variable `q_{i, c}` equals
the disjunction of `x_{i, t}` over `t ∈ dom.drop c`. -/
theorem eval_sparseSuffixChainCNF_eq_true_iff (dom : List ℕ) (i : M) (σ : PrecVar M → Bool) :
    ∀ cuts : List ℕ, cuts.IsChain (· < ·) → (∀ c ∈ cuts, c ≤ dom.length) →
      ((sparseSuffixChainCNF dom i cuts).eval σ = true ↔
        ∀ c ∈ cuts, σ (.suffix i c) = true ↔ ∃ t ∈ dom.drop c, σ (.assign i t) = true)
  | [], _, _ => by simp [sparseSuffixChainCNF]
  | [c], _, _ => by
    simp only [sparseSuffixChainCNF, eval_iffOrCNF_eq_true_iff, List.mem_singleton,
      forall_eq, List.mem_map]
    constructor
    · intro h
      rw [h]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hσt⟩
        exact ⟨t, ht, by simpa using hσt⟩
      · rintro ⟨t, ht, hσt⟩
        exact ⟨(.assign i t, true), ⟨t, ht, rfl⟩, by simpa using hσt⟩
    · intro h
      rw [h]
      constructor
      · rintro ⟨t, ht, hσt⟩
        exact ⟨(.assign i t, true), ⟨t, ht, rfl⟩, by simpa using hσt⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hσt⟩
        exact ⟨t, ht, by simpa using hσt⟩
  | c :: cNext :: rest, hchain, hbd => by
    rw [List.isChain_cons_cons] at hchain
    have hsplit : (dom.take cNext).drop c ++ dom.drop cNext = dom.drop c := by
      have htake_c : (dom.take cNext).take c = dom.take c := by
        rw [List.take_take, Nat.min_eq_left (le_of_lt hchain.1)]
      have h1 : dom.take c ++ (dom.take cNext).drop c = dom.take cNext := by
        rw [← htake_c, List.take_append_drop]
      have h2 : dom.take c ++ ((dom.take cNext).drop c ++ dom.drop cNext) = dom := by
        rw [← List.append_assoc, h1, List.take_append_drop]
      have hlen_take : (dom.take c).length = c :=
        List.length_take_of_le (hbd c List.mem_cons_self)
      have := congrArg (List.drop c) h2
      rw [List.drop_append, hlen_take, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (le_of_eq hlen_take), List.nil_append] at this
      exact this
    have ih := eval_sparseSuffixChainCNF_eq_true_iff dom i σ (cNext :: rest) hchain.2
      (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))
    simp only [sparseSuffixChainCNF, CNF.eval_append, Bool.and_eq_true,
      eval_iffOrCNF_eq_true_iff, ih]
    constructor
    · rintro ⟨hhead, htail⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hcNext := htail cNext List.mem_cons_self
        rw [hhead]
        simp only [List.mem_append, List.mem_map, List.mem_singleton]
        constructor
        · rintro ⟨l, (⟨t, ht, rfl⟩ | rfl), hσl⟩
          · rw [Literal.eval_mk, beq_iff_eq] at hσl
            exact ⟨t, by rw [← hsplit]; exact List.mem_append_left _ ht, hσl⟩
          · rw [Literal.eval_mk, beq_iff_eq] at hσl
            rcases hcNext.mp hσl with ⟨t, ht, hσt⟩
            exact ⟨t, by rw [← hsplit]; exact List.mem_append_right _ ht, hσt⟩
        · rintro ⟨t, ht, hσt⟩
          rw [← hsplit, List.mem_append] at ht
          rcases ht with ht1 | ht2
          · exact ⟨(.assign i t, true), Or.inl ⟨t, ht1, rfl⟩, by simp [hσt]⟩
          · exact ⟨(.suffix i cNext, true), Or.inr rfl, by simp [hcNext.mpr ⟨t, ht2, hσt⟩]⟩
      · exact htail x hx'
    · intro hall
      have htail : ∀ x ∈ cNext :: rest,
          σ (.suffix i x) = true ↔ ∃ t ∈ dom.drop x, σ (.assign i t) = true :=
        fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, htail⟩
      have hc := hall c List.mem_cons_self
      have hcNext := htail cNext List.mem_cons_self
      rw [hc]
      simp only [List.mem_append, List.mem_map, List.mem_singleton]
      constructor
      · rintro ⟨t, ht, hσt⟩
        rw [← hsplit, List.mem_append] at ht
        rcases ht with ht1 | ht2
        · exact ⟨(.assign i t, true), Or.inl ⟨t, ht1, rfl⟩, by simp [hσt]⟩
        · exact ⟨(.suffix i cNext, true), Or.inr rfl, by simp [hcNext.mpr ⟨t, ht2, hσt⟩]⟩
      · rintro ⟨l, (⟨t, ht, rfl⟩ | rfl), hσl⟩
        · rw [Literal.eval_mk, beq_iff_eq] at hσl
          exact ⟨t, by rw [← hsplit]; exact List.mem_append_left _ ht, hσl⟩
        · rw [Literal.eval_mk, beq_iff_eq] at hσl
          rcases hcNext.mp hσl with ⟨t, ht, hσt⟩
          exact ⟨t, by rw [← hsplit]; exact List.mem_append_right _ ht, hσt⟩

/-- Exact clause count of `sparseSuffixChainCNF` for a sorted cut list. -/
theorem length_sparseSuffixChainCNF_le (dom : List ℕ) (i : M) :
    ∀ cuts : List ℕ, cuts.IsChain (· < ·) → (∀ c ∈ cuts, c ≤ dom.length) →
      (sparseSuffixChainCNF dom i cuts).length ≤
        (match cuts with | [] => 0 | c :: _ => dom.length - c) + 2 * cuts.length
  | [], _, _ => by simp [sparseSuffixChainCNF]
  | [c], _, _ => by
    simp only [sparseSuffixChainCNF, length_iffOrCNF, List.length_map, List.length_drop,
      List.length_singleton]
    omega
  | c :: cNext :: rest, hchain, hbd => by
    rw [List.isChain_cons_cons] at hchain
    have ih := length_sparseSuffixChainCNF_le dom i (cNext :: rest) hchain.2
      (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))
    have hcNext_le : cNext ≤ dom.length := hbd cNext (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc_lt : c < cNext := hchain.1
    simp only [sparseSuffixChainCNF, List.length_append, length_iffOrCNF, List.length_map,
      List.length_singleton, List.length_drop, List.length_take] at ih ⊢
    simp only [List.length_cons] at ih ⊢
    have hmin : min cNext dom.length = cNext := Nat.min_eq_left hcNext_le
    rw [hmin]
    omega

/-- Defining clauses (`eq:sparse-suffix`) of `SparseSuffix` for predecessor `i`. -/
@[expose] def sparseSuffixDefCNF [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (i : M) : CNF (PrecVar M) :=
  sparseSuffixChainCNF (sortedDom A i) i (interiorCuts A R i)

/-- **Defining-clause size bound (Proposition 3 proof sketch, `main.tex:189`)**:
`SparseSuffix` emits at most `|A_i| + 2 * C_i` defining clauses for predecessor `i`
(`O(|A_i| + C_i)`). -/
theorem length_sparseSuffixDefCNF_le [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (i : M) :
    (sparseSuffixDefCNF A R i).length ≤ (A i).card + 2 * (interiorCuts A R i).length := by
  have hbd : ∀ c ∈ interiorCuts A R i, c ≤ (sortedDom A i).length := by
    intro c hc
    rw [length_sortedDom]
    exact le_of_lt ((mem_interiorCuts).mp hc).2.2
  have hle := length_sparseSuffixChainCNF_le (sortedDom A i) i (interiorCuts A R i)
    (interiorCuts_isChain_lt A R i) hbd
  unfold sparseSuffixDefCNF
  cases hcuts : interiorCuts A R i with
  | nil =>
    rw [hcuts] at hle
    simp only [List.length_nil] at hle ⊢
    omega
  | cons c rest =>
    rw [hcuts] at hle
    have hlen : (sortedDom A i).length = (A i).card := length_sortedDom A i
    dsimp only at hle
    omega

/-- Link clause(s) for relation `r` and successor slot `u ∈ A r.succ` (`eq:suffix-link`,
`main.tex:180-183`): omitted if `c = n_i`, unit clause `¬x_{j, u}` if `c = 0 < n_i`, and binary
clause `¬x_{j, u} ∨ ¬q_{i, c}` if `0 < c < n_i`. -/
@[expose] def sparseSuffixLinkAt (A : M → Finset ℕ) (r : PrecRel M) (u : ℕ) : CNF (PrecVar M) :=
  let c := cutIndex A r.pred r.dist u
  if c = (A r.pred).card then
    []
  else if c = 0 then
    [[(.assign r.succ u, false)]]
  else
    [[(.assign r.succ u, false), (.suffix r.pred c, false)]]

/-- Every `(r, u)` contributes at most one link clause (`main.tex:189`). -/
theorem length_sparseSuffixLinkAt_le (A : M → Finset ℕ) (r : PrecRel M) (u : ℕ) :
    (sparseSuffixLinkAt A r u).length ≤ 1 := by
  unfold sparseSuffixLinkAt
  dsimp only
  split_ifs <;> simp

/-- For an interior cut `0 < c < |A_i|`, `sparseSuffixLinkAt` emits the binary link clause
`¬x_{j, u} ∨ ¬q_{i, c}` (`eq:suffix-link`, `main.tex:180`). -/
theorem sparseSuffixLinkAt_of_interior (A : M → Finset ℕ) (r : PrecRel M) (u : ℕ)
    (hpos : 0 < cutIndex A r.pred r.dist u) (hlt : cutIndex A r.pred r.dist u < (A r.pred).card) :
    sparseSuffixLinkAt A r u =
      [[(.assign r.succ u, false), (.suffix r.pred (cutIndex A r.pred r.dist u), false)]] := by
  have hneCard : cutIndex A r.pred r.dist u ≠ (A r.pred).card := Nat.ne_of_lt hlt
  have hneZero : cutIndex A r.pred r.dist u ≠ 0 := Nat.ne_of_gt hpos
  simp [sparseSuffixLinkAt, hneCard, hneZero]

/-- All `SparseSuffix` link clauses (`eq:suffix-link`) for relation set `R`. -/
noncomputable def sparseSuffixLinkCNF (A : M → Finset ℕ) (R : Finset (PrecRel M)) :
    CNF (PrecVar M) :=
  R.toList.flatMap fun r ↦ (sortedDom A r.succ).flatMap (sparseSuffixLinkAt A r)

/-- **Link-clause size bound (Proposition 3 proof sketch, `main.tex:189`)**: at most one link
clause per successor value `u ∈ A_j` and relation `r ∈ R`. -/
theorem length_sparseSuffixLinkCNF_le (A : M → Finset ℕ) (R : Finset (PrecRel M)) :
    (sparseSuffixLinkCNF A R).length ≤ ∑ r ∈ R, (A r.succ).card := by
  have h1 : (sparseSuffixLinkCNF A R).length ≤
      (R.toList.map fun r ↦ (A r.succ).card).sum := by
    unfold sparseSuffixLinkCNF
    apply length_flatMap_le_sum_map R.toList _ (fun r ↦ (A r.succ).card)
    intro r _
    have h2 := length_flatMap_le_sum_map (sortedDom A r.succ) (sparseSuffixLinkAt A r) (fun _ ↦ 1)
      (fun u _ ↦ length_sparseSuffixLinkAt_le A r u)
    simpa [length_sortedDom] using h2
  have hsum : (R.toList.map fun r ↦ (A r.succ).card).sum = ∑ r ∈ R, (A r.succ).card := by
    exact Finset.sum_map_toList R (fun r ↦ (A r.succ).card)
  omega

/-- Complete **SparseSuffix** precedence CNF (`eq:sparse-suffix` + `eq:suffix-link`) for relation
set `R` over finite meeting type `M`. -/
noncomputable def sparseSuffixPrecCNF [Fintype M] [DecidableEq M] (A : M → Finset ℕ)
    (R : Finset (PrecRel M)) : CNF (PrecVar M) :=
  (Finset.univ : Finset M).toList.flatMap (sparseSuffixDefCNF A R) ++ sparseSuffixLinkCNF A R

/-- Canonical assignment extending `x : M → ℕ → Bool` to `PrecVar M` by setting each suffix
variable `q_{i, c}` to the disjunction of `x i t` over `t ∈ (sortedDom A i).drop c`. -/
@[expose] def canonicalSuffixAssign (A : M → Finset ℕ) (x : M → ℕ → Bool) : PrecVar M → Bool
  | .assign m t => x m t
  | .suffix i c => ((sortedDom A i).drop c).any fun t ↦ x i t

/-- `canonicalSuffixAssign` agrees with `x` on assignment variables `x_{m, t}`. -/
@[simp] theorem canonicalSuffixAssign_assign (A : M → Finset ℕ) (x : M → ℕ → Bool)
    (m : M) (t : ℕ) :
    canonicalSuffixAssign A x (.assign m t) = x m t := rfl

/-- Indicator assignment on `assignVar m t` induced by a schedule `S`. -/
@[expose] def scheduleIndicator (S : M → ℕ) (m : M) (t : ℕ) : Bool :=
  decide (S m = t)

/-- Evaluation of `scheduleIndicator S m t` as a boolean decision of `S m = t`. -/
theorem scheduleIndicator_eq_decide (S : M → ℕ) (m : M) (t : ℕ) :
    scheduleIndicator S m t = decide (S m = t) := rfl

/-- `scheduleIndicator S` evaluates to `true` at the scheduled slot `S m`. -/
@[simp] theorem scheduleIndicator_self (S : M → ℕ) (m : M) :
    scheduleIndicator S m (S m) = true := by
  simp [scheduleIndicator]

/-- A schedule `S` with `S m ∈ A m` satisfies `R` if and only if its indicator assignment
satisfies `pairwisePrecCNF A R`. -/
theorem eval_pairwisePrecCNF_scheduleIndicator_iff (A : M → Finset ℕ) (R : Finset (PrecRel M))
    {S : M → ℕ} (hS : ∀ m, S m ∈ A m) :
    (pairwisePrecCNF A R).eval (canonicalSuffixAssign A (scheduleIndicator S)) = true ↔
      SatisfiesRelations R S := by
  rw [eval_pairwisePrecCNF_eq_true_iff]
  simp only [canonicalSuffixAssign, scheduleIndicator, decide_eq_false_iff_not]
  constructor
  · intro h r hr
    by_contra hlt
    have hgt : S r.pred + r.dist > S r.succ := by omega
    rcases h r hr (S r.pred) (hS r.pred) (S r.succ) (hS r.succ) hgt with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  · intro h r hr t _ u _ hgt
    by_cases h1 : S r.pred = t
    · right
      intro h2
      have hle := h r hr
      omega
    · exact Or.inl h1

/-- Every model of the `SparseSuffix` defining clauses agrees with `canonicalSuffixAssign` on all
created interior cut variables `q_{i, c}`. -/
theorem suffix_eq_canonical_of_eval_defCNF [Fintype M] [DecidableEq M] {A : M → Finset ℕ}
    {R : Finset (PrecRel M)} {σ : PrecVar M → Bool}
    (hdef : CNF.eval σ ((Finset.univ : Finset M).toList.flatMap (sparseSuffixDefCNF A R)) = true)
    {i : M} {c : ℕ} (hc : c ∈ interiorCuts A R i) :
    σ (.suffix i c) = canonicalSuffixAssign A (fun m t ↦ σ (.assign m t)) (.suffix i c) := by
  rw [CNF.eval_flatMap_eq_true_iff] at hdef
  have hi := hdef i (Finset.mem_toList.mpr (Finset.mem_univ i))
  have hbd : ∀ c' ∈ interiorCuts A R i, c' ≤ (sortedDom A i).length := fun c' hc' ↦ by
    rw [length_sortedDom]
    exact le_of_lt ((mem_interiorCuts).mp hc').2.2
  have hiff := (eval_sparseSuffixChainCNF_eq_true_iff (sortedDom A i) i σ
    (interiorCuts A R i) (interiorCuts_isChain_lt A R i) hbd).mp hi c hc
  rw [Bool.eq_iff_iff, hiff]
  simp [canonicalSuffixAssign]

/-- Forward direction of Proposition 3 with the explicit canonical suffix assignment
`canonicalSuffixAssign A x`. -/
theorem eval_sparseSuffixPrecCNF_canonical_of_pairwise [Fintype M] [DecidableEq M]
    (A : M → Finset ℕ) (R : Finset (PrecRel M)) (x : M → ℕ → Bool)
    (hassigned : ∀ m, ∃ t ∈ A m, x m t = true)
    (hpw : (pairwisePrecCNF A R).eval (canonicalSuffixAssign A x) = true) :
    (sparseSuffixPrecCNF A R).eval (canonicalSuffixAssign A x) = true := by
  have hbd : ∀ i, ∀ c ∈ interiorCuts A R i, c ≤ (sortedDom A i).length := fun i c hc ↦ by
    rw [length_sortedDom]
    exact le_of_lt ((mem_interiorCuts).mp hc).2.2
  rw [eval_pairwisePrecCNF_eq_true_iff] at hpw
  rw [sparseSuffixPrecCNF, CNF.eval_append, Bool.and_eq_true]
  constructor
  · rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    rw [sparseSuffixDefCNF, eval_sparseSuffixChainCNF_eq_true_iff _ _ _ _
      (interiorCuts_isChain_lt A R i) (hbd i)]
    intro c _
    simp [canonicalSuffixAssign]
  · rw [sparseSuffixLinkCNF, CNF.eval_flatMap_eq_true_iff]
    intro r hr
    rw [Finset.mem_toList] at hr
    rw [CNF.eval_flatMap_eq_true_iff]
    intro u hu
    rw [mem_sortedDom] at hu
    unfold sparseSuffixLinkAt
    dsimp only
    split_ifs with hc_card hc_zero
    · exact CNF.eval_nil _
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, beq_iff_eq, canonicalSuffixAssign]
      rcases hassigned r.pred with ⟨t, ht, hxt⟩
      have hne : (A r.pred).Nonempty := ⟨t, ht⟩
      have hgt : t + r.dist > u :=
        (cutIndex_eq_zero_iff A r.pred r.dist u hne).mp hc_zero t ht
      rcases hpw r hr t ht u hu hgt with hxtf | hxu
      · simp [canonicalSuffixAssign, hxt] at hxtf
      · simpa [canonicalSuffixAssign] using hxu
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq, canonicalSuffixAssign]
      by_cases hxu : x r.succ u = false
      · exact Or.inl hxu
      · right
        have hxut : x r.succ u = true := Bool.eq_true_of_not_eq_false hxu
        rw [List.any_eq_false]
        intro t ht_drop hxt
        rcases (mem_drop_sortedDom_iff A r.pred r.dist u t).mp ht_drop with ⟨htA, hgt⟩
        rcases hpw r hr t htA u hu hgt with hxtf | hxuf
        · simp [canonicalSuffixAssign, hxt] at hxtf
        · simp [canonicalSuffixAssign, hxut] at hxuf

/-- **Proposition 3 (`prop:suffix-equivalence`, general form)**: For any finite relation set `R`
and any assignment `x : M → ℕ → Bool` assigning each meeting at least one slot in `A_m`,
`Pairwise` holds on `x` if and only if `x` extends to a satisfying assignment of `SparseSuffix`
(and the extension is unique on all created suffix variables `q_{i, c}`). -/
theorem suffix_equivalence [Fintype M] [DecidableEq M] (A : M → Finset ℕ) (R : Finset (PrecRel M))
    (x : M → ℕ → Bool) (hassigned : ∀ m, ∃ t ∈ A m, x m t = true) :
    (pairwisePrecCNF A R).eval (canonicalSuffixAssign A x) = true ↔
      ∃ σ : PrecVar M → Bool,
        (∀ m t, σ (.assign m t) = x m t) ∧ (sparseSuffixPrecCNF A R).eval σ = true := by
  constructor
  · intro hpw
    exact ⟨canonicalSuffixAssign A x, fun _ _ ↦ rfl,
      eval_sparseSuffixPrecCNF_canonical_of_pairwise A R x hassigned hpw⟩
  · rintro ⟨σ, hσ_eq, hsp⟩
    rw [sparseSuffixPrecCNF, CNF.eval_append, Bool.and_eq_true] at hsp
    rcases hsp with ⟨hdef, hlink⟩
    rw [eval_pairwisePrecCNF_eq_true_iff]
    intro r hr t ht u hu hgt
    rw [sparseSuffixLinkCNF, CNF.eval_flatMap_eq_true_iff] at hlink
    have hlu := hlink r (Finset.mem_toList.mpr hr)
    rw [CNF.eval_flatMap_eq_true_iff] at hlu
    have hcl := hlu u ((mem_sortedDom).mpr hu)
    unfold sparseSuffixLinkAt at hcl
    dsimp only at hcl
    have hnotcard : cutIndex A r.pred r.dist u ≠ (A r.pred).card := by
      intro hcard
      exact (cutIndex_eq_card_iff A r.pred r.dist u).mp hcard t ht hgt
    split_ifs at hcl with hc_card hc_zero
    · exact absurd hc_card hnotcard
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, beq_iff_eq] at hcl
      right
      simpa [canonicalSuffixAssign, hσ_eq] using hcl
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at hcl
      have hc_lt : cutIndex A r.pred r.dist u < (A r.pred).card :=
        lt_of_le_of_ne (cutIndex_le_card A r.pred r.dist u) hnotcard
      have hc_pos : 0 < cutIndex A r.pred r.dist u := Nat.pos_of_ne_zero hc_zero
      have hc_mem : cutIndex A r.pred r.dist u ∈ interiorCuts A R r.pred :=
        (mem_interiorCuts).mpr ⟨⟨r, hr, rfl, u, hu, rfl⟩, hc_pos, hc_lt⟩
      have hq_eq := suffix_eq_canonical_of_eval_defCNF hdef hc_mem
      rcases hcl with hxuf | hqf
      · right
        simpa [canonicalSuffixAssign, hσ_eq] using hxuf
      · left
        rw [hq_eq, canonicalSuffixAssign, List.any_eq_false] at hqf
        have ht_drop : t ∈ (sortedDom A r.pred).drop (cutIndex A r.pred r.dist u) :=
          (mem_drop_sortedDom_iff A r.pred r.dist u t).mpr ⟨ht, hgt⟩
        have hfalse := Bool.eq_false_iff.mpr (hqf t ht_drop)
        simpa [canonicalSuffixAssign, hσ_eq] using hfalse

end PrecedenceEncodings

/-! ### Core Feasibility CNF (`eq:core-cnf`) and Proposition 3 Specializations -/

namespace B2BInstance

variable {M : Type u} {P : Type v} {V : Type w}
variable [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- **Proposition 3 (`prop:suffix-equivalence`, `Direct-E`)**: `Pairwise` and `SparseSuffix`
represent the exact same meeting-slot assignments under `Direct-E` (`R_E`). -/
theorem suffix_equivalence_direct (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (A : M → Finset ℕ) (x : M → ℕ → Bool) (hassigned : ∀ m, ∃ t ∈ A m, x m t = true) :
    (pairwisePrecCNF A inst.directRelations).eval (canonicalSuffixAssign A x) = true ↔
      ∃ σ : PrecVar M → Bool,
        (∀ m t, σ (.assign m t) = x m t) ∧
          (sparseSuffixPrecCNF A inst.directRelations).eval σ = true :=
  suffix_equivalence A inst.directRelations x hassigned

/-- **Proposition 3 (`prop:suffix-equivalence`, `Closure-E*`)**: `Pairwise` and `SparseSuffix`
represent the exact same meeting-slot assignments under `Closure-E*` (`R_{E*}`). -/
theorem suffix_equivalence_closure (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (A : M → Finset ℕ) (x : M → ℕ → Bool) (hassigned : ∀ m, ∃ t ∈ A m, x m t = true) :
    (pairwisePrecCNF A inst.closureRelations).eval (canonicalSuffixAssign A x) = true ↔
      ∃ σ : PrecVar M → Bool,
        (∀ m t, σ (.assign m t) = x m t) ∧
          (sparseSuffixPrecCNF A inst.closureRelations).eval σ = true :=
  suffix_equivalence A inst.closureRelations x hassigned

/-- Core feasibility CNF (`eq:core-cnf`, Section 4.2) over variable type `V` with assignment
variables `assignVar m t` and capacity sequential-counter registers `capRegVar t i j`:
1. `∑_{t ∈ A_m} x_{m, t} = 1` for all `m ∈ M` (via `Cslib.Logic.PL.CNF.exactlyOne`);
2. `∑_{m ∈ M_p, t ∈ A_m} x_{m, t} ≤ 1` for all `p ∈ P, t ∈ T` (via `Cslib.Logic.PL.CNF.atMostOne`);
3. `∑_{m ∈ M, t ∈ A_m} x_{m, t} ≤ K` for all `t ∈ T` (via Sinz's `seqCounterCNF`). -/
noncomputable def coreFeasCNF [DecidableEq V] (inst : B2BInstance M P) (A : M → Finset ℕ)
    (assignVar : M → ℕ → V) (capRegVar : ℕ → ℕ → ℕ → V) : CNF V :=
  let exactlyOneClauses : CNF V :=
    (Finset.univ : Finset M).toList.flatMap fun m ↦
      CNF.exactlyOne ((sortedDom A m).map (assignVar m))
  let participantClauses : CNF V :=
    (Finset.univ : Finset P).toList.flatMap fun p ↦
      (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
        CNF.atMostOne (((inst.participantMeetings p).filter fun m ↦ t ∈ A m).toList.map
          fun m ↦ assignVar m t)
  let capacityClauses : CNF V :=
    (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
      seqCounterCNF
        (((Finset.univ : Finset M).filter fun m ↦ t ∈ A m).toList.map fun m ↦ assignVar m t)
        (capRegVar t) inst.capacity
  exactlyOneClauses ++ participantClauses ++ capacityClauses

/-- Unit exclusion clauses for the `Full` domain representation (`main.tex:141`): excludes
`T \ D_m^0` by unit clauses `¬x_{m, t}`. -/
noncomputable def fullDomainUnitCNF (inst : B2BInstance M P) (assignVar : M → ℕ → V) : CNF V :=
  (Finset.univ : Finset M).toList.flatMap fun m ↦
    ((inst.slots \ inst.initDomain m).sort (· ≤ ·)).map fun t ↦ [(assignVar m t, false)]

/-- Exact characterization of `fullDomainUnitCNF`. -/
theorem eval_fullDomainUnitCNF_eq_true_iff (inst : B2BInstance M P) (assignVar : M → ℕ → V)
    (σ : V → Bool) :
    (inst.fullDomainUnitCNF assignVar).eval σ = true ↔
      ∀ m, ∀ t ∈ inst.slots, t ∉ inst.initDomain m → σ (assignVar m t) = false := by
  simp only [fullDomainUnitCNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    Finset.mem_toList, Finset.mem_univ, true_implies, Finset.mem_sort, Finset.mem_sdiff,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq]
  exact ⟨fun h m t ht hnot ↦ h m t ⟨ht, hnot⟩, fun h m t ⟨ht, hnot⟩ ↦ h m t ht hnot⟩

/-- Soundness of `coreFeasCNF`: every model `σ` induces a unique schedule `S : M → ℕ` within `A`
satisfying participant non-overlap (`eq:participant`) and slot capacity (`eq:capacity`). -/
theorem coreFeasCNF_sound [DecidableEq V] (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {assignVar : M → ℕ → V} {capRegVar : ℕ → ℕ → ℕ → V}
    (hAssignInj : ∀ m₁ t₁ m₂ t₂, assignVar m₁ t₁ = assignVar m₂ t₂ → m₁ = m₂ ∧ t₁ = t₂)
    {σ : V → Bool} (hσ : (inst.coreFeasCNF A assignVar capRegVar).eval σ = true) :
    ∃ S : M → ℕ, (∀ m, S m ∈ A m) ∧
      (∀ m, ∀ t ∈ A m, σ (assignVar m t) = decide (S m = t)) ∧
      inst.SatisfiesParticipantNonOverlap S ∧ inst.SatisfiesCapacity S := by
  unfold coreFeasCNF at hσ
  simp only [CNF.eval_append, Bool.and_eq_true] at hσ
  rcases hσ with ⟨⟨heo, hpart⟩, hcap⟩
  rw [CNF.eval_flatMap_eq_true_iff] at heo hpart hcap
  have hex : ∀ m : M, ∃ t ∈ A m, σ (assignVar m t) = true ∧
      ∀ t' ∈ A m, σ (assignVar m t') = true → t' = t := by
    intro m
    have hm := heo m (Finset.mem_toList.mpr (Finset.mem_univ m))
    rw [CNF.eval_exactlyOne] at hm
    rcases hm with ⟨⟨v, hv, hσv⟩, huniq⟩
    rw [List.mem_map] at hv
    rcases hv with ⟨t, ht, rfl⟩
    refine ⟨t, (mem_sortedDom).mp ht, hσv, fun t' ht' hσt' ↦ ?_⟩
    have hv' : assignVar m t' ∈ (sortedDom A m).map (assignVar m) :=
      List.mem_map.mpr ⟨t', (mem_sortedDom).mpr ht', rfl⟩
    have hv_orig : assignVar m t ∈ (sortedDom A m).map (assignVar m) :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    exact (hAssignInj m t' m t (huniq _ hv' _ hv_orig hσt' hσv)).2
  classical
  choose S hSA hStrue hSuniq using hex
  have hS_ind : ∀ m, ∀ t ∈ A m, σ (assignVar m t) = decide (S m = t) := by
    intro m t ht
    cases hval : σ (assignVar m t) with
    | true =>
      have hEq : t = S m := hSuniq m t ht hval
      simp [hEq]
    | false =>
      have hne : S m ≠ t := by
        intro hEq
        subst hEq
        rw [hStrue m] at hval
        cases hval
      simp [hne]
  refine ⟨S, hSA, hS_ind, ?_, ?_⟩
  · -- Participant non-overlap (`eq:participant`)
    intro m m' hne hnd hEq
    rcases Finset.not_disjoint_iff.mp hnd with ⟨p, hpm, hpm'⟩
    have hp := hpart p (Finset.mem_toList.mpr (Finset.mem_univ p))
    rw [CNF.eval_flatMap_eq_true_iff] at hp
    have ht_slot : S m ∈ inst.slots := hA m (hSA m)
    have hpt := hp (S m) ((Finset.mem_sort (· ≤ ·)).mpr ht_slot)
    rw [CNF.eval_atMostOne] at hpt
    have hm_mem : assignVar m (S m) ∈
        (((inst.participantMeetings p).filter fun x ↦ S m ∈ A x).toList.map
          fun x ↦ assignVar x (S m)) := by
      refine List.mem_map.mpr ⟨m, ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter, inst.mem_participantMeetings]
      exact ⟨hpm, hSA m⟩
    have hm'_mem : assignVar m' (S m) ∈
        (((inst.participantMeetings p).filter fun x ↦ S m ∈ A x).toList.map
          fun x ↦ assignVar x (S m)) := by
      refine List.mem_map.mpr ⟨m', ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter, inst.mem_participantMeetings]
      exact ⟨hpm', hEq ▸ hSA m'⟩
    have hEq_var := hpt _ hm_mem _ hm'_mem (hStrue m) (by rw [hEq]; exact hStrue m')
    exact hne (hAssignInj m (S m) m' (S m) hEq_var).1
  · -- Capacity (`eq:capacity`)
    intro t ht
    have hct := hcap t ((Finset.mem_sort (· ≤ ·)).mpr ht)
    have hcount := eval_seqCounterCNF_sound hct
    rw [List.countP_map] at hcount
    let L := ((Finset.univ : Finset M).filter fun m ↦ t ∈ A m).toList
    have hnd : L.Nodup := Finset.nodup_toList _
    have hcard_eq : (meetingsAt S t).card = L.countP (fun m ↦ σ (assignVar m t)) := by
      rw [List.countP_eq_length_filter]
      have hset : meetingsAt S t = (L.filter fun m ↦ σ (assignVar m t)).toFinset := by
        ext m
        simp only [mem_meetingsAt, List.mem_toFinset, List.mem_filter, L, Finset.mem_toList,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hSm
          have htA : t ∈ A m := hSm ▸ hSA m
          exact ⟨htA, by simp [hS_ind m t htA, hSm]⟩
        · rintro ⟨htA, hσm⟩
          rw [hS_ind m t htA, decide_eq_true_eq] at hσm
          exact hσm
      rw [hset, List.toFinset_card_of_nodup (hnd.filter _)]
    rw [hcard_eq]
    simpa [Function.comp_def, L] using hcount

/-- Completeness of `coreFeasCNF`: every schedule `S` within `A` satisfying participant
non-overlap and capacity extends to a model of `coreFeasCNF` agreeing with `scheduleIndicator S`
on `assignVar` and leaving all non-register variables untouched. -/
theorem coreFeasCNF_complete [DecidableEq V] (inst : B2BInstance M P) {A : M → Finset ℕ}
    {assignVar : M → ℕ → V} {capRegVar : ℕ → ℕ → ℕ → V}
    (hAssignInj : ∀ m₁ t₁ m₂ t₂, assignVar m₁ t₁ = assignVar m₂ t₂ → m₁ = m₂ ∧ t₁ = t₂)
    (hRegInj : ∀ t₁ i₁ j₁ t₂ i₂ j₂,
      capRegVar t₁ i₁ j₁ = capRegVar t₂ i₂ j₂ → t₁ = t₂ ∧ i₁ = i₂ ∧ j₁ = j₂)
    (hDisj : ∀ m t t' i j, capRegVar t' i j ≠ assignVar m t)
    {S : M → ℕ} (hSA : ∀ m, S m ∈ A m)
    (hno : inst.SatisfiesParticipantNonOverlap S) (hcap : inst.SatisfiesCapacity S)
    (σ₀ : V → Bool) (hσ₀ : ∀ m t, σ₀ (assignVar m t) = decide (S m = t)) :
    ∃ σ : V → Bool,
      (∀ v, (∀ t i j, v ≠ capRegVar t i j) → σ v = σ₀ v) ∧
      (inst.coreFeasCNF A assignVar capRegVar).eval σ = true := by
  classical
  -- For each slot `t ∈ inst.slots`, construct a local Sinz register assignment.
  let slotList (t : ℕ) : List V :=
    ((Finset.univ : Finset M).filter fun m ↦ t ∈ A m).toList.map fun m ↦ assignVar m t
  have hslot_le : ∀ t ∈ inst.slots, (slotList t).countP σ₀ ≤ inst.capacity := by
    intro t ht
    rw [List.countP_map]
    let L := ((Finset.univ : Finset M).filter fun m ↦ t ∈ A m).toList
    have hnd : L.Nodup := Finset.nodup_toList _
    have hsub : (L.filter fun m ↦ σ₀ (assignVar m t)).toFinset ⊆ meetingsAt S t := by
      intro m hm
      simp only [List.mem_toFinset, List.mem_filter, L, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and, hσ₀, decide_eq_true_eq] at hm
      exact (mem_meetingsAt).mpr hm.2
    have hcard : L.countP (fun m ↦ σ₀ (assignVar m t)) ≤ (meetingsAt S t).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
      exact Finset.card_le_card hsub
    exact hcard.trans (hcap t ht)
  have hslot_ext : ∀ t ∈ inst.slots, ∃ τ : V → Bool,
      (∀ v, (∀ i j, i < (slotList t).length → 1 ≤ j → j ≤ inst.capacity →
        v ≠ capRegVar t i j) → τ v = σ₀ v) ∧
      (seqCounterCNF (slotList t) (capRegVar t) inst.capacity).eval τ = true := by
    intro t ht
    apply exists_seqCounterCNF_of_countP_le (σ₀ := σ₀)
    · intro x hx i j _ _ _
      rw [List.mem_map] at hx
      rcases hx with ⟨m, _, rfl⟩
      exact hDisj m t t i j
    · intro i₁ j₁ i₂ j₂ _ _ _ _ _ _ heq
      have := hRegInj t i₁ j₁ t i₂ j₂ heq
      exact ⟨this.2.1, this.2.2⟩
    · exact hslot_le t ht
  choose τ hτ_out hτ_sat using fun t : {t // t ∈ inst.slots} ↦ hslot_ext t.1 t.2
  -- Glue the disjoint per-slot register assignments into one global assignment `σ`.
  let σ : V → Bool := fun v ↦
    if h : ∃ t : {t // t ∈ inst.slots}, ∃ i j, v = capRegVar t.1 i j then
      τ h.choose v
    else
      σ₀ v
  have hσ_out : ∀ v, (∀ t i j, v ≠ capRegVar t i j) → σ v = σ₀ v := by
    intro v hv
    have hnot : ¬ ∃ t : {t // t ∈ inst.slots}, ∃ i j, v = capRegVar t.1 i j := by
      rintro ⟨t, i, j, heq⟩
      exact hv t.1 i j heq
    dsimp only [σ]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hσ_assign : ∀ m t, σ (assignVar m t) = decide (S m = t) := fun m t ↦ by
    rw [hσ_out _ fun t' i j heq ↦ (hDisj m t t' i j) heq.symm, hσ₀]
  have hσ_reg : ∀ (t : {t // t ∈ inst.slots}) i j,
      σ (capRegVar t.1 i j) = τ t (capRegVar t.1 i j) := by
    intro t i j
    have hex : ∃ t' : {t // t ∈ inst.slots}, ∃ i' j', capRegVar t.1 i j = capRegVar t'.1 i' j' :=
      ⟨t, i, j, rfl⟩
    simp only [σ, hex, ↓reduceDIte]
    rcases hex.choose_spec with ⟨i', j', heq⟩
    have ht_eq : t.1 = hex.choose.1 := (hRegInj t.1 i j hex.choose.1 i' j' heq).1
    have hsub_eq : hex.choose = t := Subtype.ext ht_eq.symm
    rw [hsub_eq]
  refine ⟨σ, hσ_out, ?_⟩
  unfold coreFeasCNF
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Exactly one slot per meeting
    intro m _
    apply CNF.eval_exactlyOne_map_of_iff (x := S m)
      (hf := fun t₁ t₂ hEq ↦ (hAssignInj m t₁ m t₂ hEq).2)
      (hx := (mem_sortedDom).mpr (hSA m))
    intro t _
    rw [hσ_assign m t, decide_eq_true_eq]
    exact eq_comm
  · -- At most one meeting per participant per slot
    intro p _ t _
    rw [CNF.eval_atMostOne]
    intro v₁ hv₁ v₂ hv₂ hσ₁ hσ₂
    rw [List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨m₁, hm₁, rfl⟩
    rcases hv₂ with ⟨m₂, hm₂, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter, inst.mem_participantMeetings] at hm₁ hm₂
    rw [hσ_assign, decide_eq_true_eq] at hσ₁ hσ₂
    have hmeq : m₁ = m₂ := by
      by_contra hne
      have hnd : ¬ Disjoint (inst.participants m₁) (inst.participants m₂) :=
        Finset.not_disjoint_iff.mpr ⟨p, hm₁.1, hm₂.1⟩
      exact hno m₁ m₂ hne hnd (hσ₁.trans hσ₂.symm)
    subst hmeq
    rfl
  · -- Capacity via Sinz sequential counter
    intro t ht_mem
    have ht : t ∈ inst.slots := (Finset.mem_sort (· ≤ ·)).mp ht_mem
    have hsat := hτ_sat ⟨t, ht⟩
    rw [← hsat]
    apply CNF.eval_congr
    intro v hv
    rw [CNF.mem_vars] at hv
    rcases hv with ⟨c, hc, b, hlb⟩
    by_cases hreg : ∃ i j, v = capRegVar t i j
    · rcases hreg with ⟨i, j, rfl⟩
      exact hσ_reg ⟨t, ht⟩ i j
    · push Not at hreg
      have hv_slot : ∀ t' i j, v ≠ capRegVar t' i j := by
        intro t' i j heq
        subst heq
        unfold seqCounterCNF at hc
        split_ifs at hc with hK
        · rw [List.mem_map] at hc
          rcases hc with ⟨x, hx, rfl⟩
          simp only [List.mem_singleton, Prod.mk.injEq] at hlb
          rw [List.mem_map] at hx
          rcases hx with ⟨m, _, rfl⟩
          exact hDisj m t t' i j hlb.1
        · rw [List.mem_flatMap] at hc
          rcases hc with ⟨i', hi', hc'⟩
          have hi'_lt : i' < (slotList t).length := List.mem_range.mp hi'
          unfold seqCounterStepCNF at hc'
          rw [List.getElem?_eq_getElem hi'_lt] at hc'
          dsimp only at hc'
          have hmem_x : (slotList t)[i'] ∈ slotList t := List.getElem_mem hi'_lt
          rcases List.mem_map.mp hmem_x with ⟨m, _, hm_eq⟩
          split_ifs at hc' with hi0
          · simp only [List.mem_singleton] at hc'
            subst hc'
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
            rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
            · rw [← hm_eq] at h1
              exact hDisj m t t' i j h1
            · exact hreg i' 1 h2
          · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc'
            rcases hc' with (((rfl | ⟨j', _, rfl⟩) | ⟨j', _, rfl⟩) | rfl)
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
              rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
              · rw [← hm_eq] at h1
                exact hDisj m t t' i j h1
              · exact hreg i' 1 h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
              rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hreg (i' - 1) j' h1
              · exact hreg i' j' h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
              rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
              · rw [← hm_eq] at h1
                exact hDisj m t t' i j h1
              · exact hreg (i' - 1) (j' - 1) h2
              · exact hreg i' j' h3
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
              rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
              · rw [← hm_eq] at h1
                exact hDisj m t t' i j h1
              · exact hreg (i' - 1) inst.capacity h2
      rw [hσ_out v hv_slot, hτ_out ⟨t, ht⟩ v fun i j _ _ _ ↦ hreg i j]

/-- Every variable occurring in `coreFeasCNF` is either an assignment variable `assignVar m t`
or a capacity register `capRegVar t i j`. -/
theorem var_of_mem_coreFeasCNF [DecidableEq V] (inst : B2BInstance M P) (A : M → Finset ℕ)
    (assignVar : M → ℕ → V) (capRegVar : ℕ → ℕ → ℕ → V) {v : V}
    (hv : v ∈ (inst.coreFeasCNF A assignVar capRegVar).vars) :
    (∃ m t, v = assignVar m t) ∨ (∃ t i j, v = capRegVar t i j) := by
  rw [CNF.mem_vars] at hv
  rcases hv with ⟨cl, hcl, b, hlb⟩
  unfold coreFeasCNF at hcl
  simp only [List.mem_append, List.mem_flatMap] at hcl
  rcases hcl with (⟨m, _, hc⟩ | ⟨_, _, t, _, hc⟩) | ⟨t, _, hc⟩
  · have hmem := CNF.fst_mem_of_mem_exactlyOne hc hlb
    rw [List.mem_map] at hmem
    rcases hmem with ⟨t, _, h⟩
    exact Or.inl ⟨m, t, h.symm⟩
  · have hmem := CNF.fst_mem_of_mem_atMostOne hc hlb
    rw [List.mem_map] at hmem
    rcases hmem with ⟨m, _, h⟩
    exact Or.inl ⟨m, t, h.symm⟩
  · unfold seqCounterCNF at hc
    split_ifs at hc
    · rw [List.mem_map] at hc
      rcases hc with ⟨x, hx, rfl⟩
      rw [List.mem_map] at hx
      rcases hx with ⟨m, _, rfl⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hlb
      exact Or.inl ⟨m, t, hlb.1⟩
    · rw [List.mem_flatMap] at hc
      rcases hc with ⟨i', hi', hc'⟩
      have hi'_lt := List.mem_range.mp hi'
      unfold seqCounterStepCNF at hc'
      rw [List.getElem?_eq_getElem hi'_lt] at hc'
      dsimp only at hc'
      have hx_mem := List.getElem_mem hi'_lt
      rw [List.mem_map] at hx_mem
      rcases hx_mem with ⟨m, _, hx_eq⟩
      split_ifs at hc'
      · simp only [List.mem_singleton] at hc'
        subst hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
        rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl ⟨m, t, h1.trans hx_eq.symm⟩
        · exact Or.inr ⟨t, i', 1, h2⟩
      · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc'
        rcases hc' with (((rfl | ⟨j', _, rfl⟩) | ⟨j', _, rfl⟩) | rfl) <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
        · rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl ⟨m, t, h1.trans hx_eq.symm⟩
          · exact Or.inr ⟨t, i', 1, h2⟩
        · rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inr ⟨t, i' - 1, j', h1⟩
          · exact Or.inr ⟨t, i', j', h2⟩
        · rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact Or.inl ⟨m, t, h1.trans hx_eq.symm⟩
          · exact Or.inr ⟨t, i' - 1, j' - 1, h2⟩
          · exact Or.inr ⟨t, i', j', h3⟩
        · rcases hlb with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl ⟨m, t, h1.trans hx_eq.symm⟩
          · exact Or.inr ⟨t, i' - 1, inst.capacity, h2⟩

end B2BInstance

end Papers.arxiv_2608_00614
