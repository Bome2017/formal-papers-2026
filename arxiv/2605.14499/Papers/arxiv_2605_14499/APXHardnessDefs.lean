module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Defs
public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Definitions and Gadget Structure for APX-Hardness (Section 6)

Defines the discrete `NPOptimizationProblem` carriers for `Max-2SAT(3)` (`max2SAT3Problem`) and
Minimum Hitting Set on horizontal segments and vertical lines (`horSegVertLineHSProblem`), proves
the half-satisfiability bound (`OPT_2SAT ≥ m / 2`), the even-cycle hitting-set lemmas, and the
variable-gadget geometric placement `max2SAT3ToHS` used in `APXHardness.lean` to prove Theorem
`thm:apxhard` of Raman, Sarkar, and Yadav (arXiv:2605.14499).

## Main definitions

* `Papers.arxiv_2605_14499.max2SAT3Problem`: `Max-2SAT(3)` as a Cslib `NPOptimizationProblem`.
* `Papers.arxiv_2605_14499.horSegVertLineHSProblem`: discrete minimum hitting set for horizontal
  segments and vertical lines as a Cslib `NPOptimizationProblem`.
* `Papers.arxiv_2605_14499.max2SAT3ToHS`: polynomial-time instance map constructing the
  variable and clause gadgets.
* `Papers.arxiv_2605_14499.recoverAssignmentRaw`: majority-color assignment recovery map.

## Main results

* `Papers.arxiv_2605_14499.max2SAT3_clauses_le_two_mul_optimum`: `m ≤ 2 * OPT_2SAT`.
* `Papers.arxiv_2605_14499.even_cycle_hitting_set_card_ge`,
  `Papers.arxiv_2605_14499.even_cycle_hitting_set_mixed_card_ge`: hitting-set lower bounds on
  even cycles of length `2 * b`.
-/

public section

namespace Papers.arxiv_2605_14499

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Common discrete geometric carriers and encodings -/

/-- A discrete planar point `(x, y)` with natural-number coordinates. -/
public abbrev DiscretePt : Type := ℕ × ℕ

/-- A discrete horizontal segment `(y, (x₁, x₂))` representing `[x₁, x₂] × {y}`. -/
public abbrev DiscreteHorSeg : Type := ℕ × (ℕ × ℕ)

/-- A discrete vertical line `x` representing `{x} × ℝ`. -/
public abbrev DiscreteVertLine : Type := ℕ

/-- Standard binary encoding of a discrete point. -/
public abbrev encDiscretePt : DiscretePt ↪ List Bool :=
  encPair encNat encNat

/-- Standard binary encoding of a discrete horizontal segment. -/
public abbrev encDiscreteHorSeg : DiscreteHorSeg ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Boolean test that point `p` lies on horizontal segment `h`. -/
@[expose] def discretePtHitsHorSeg (p : DiscretePt) (h : DiscreteHorSeg) : Bool :=
  decide (p.2 = h.1 ∧ h.2.1 ≤ p.1 ∧ p.1 ≤ h.2.2)

/-- Semantic characterization of `discretePtHitsHorSeg`. -/
theorem discretePtHitsHorSeg_eq_true (p : DiscretePt) (h : DiscreteHorSeg) :
    discretePtHitsHorSeg p h = true ↔ p.2 = h.1 ∧ h.2.1 ≤ p.1 ∧ p.1 ≤ h.2.2 :=
  decide_eq_true_iff

/-- Boolean test that point `p` lies on vertical line `v`. -/
@[expose] def discretePtHitsVertLine (p : DiscretePt) (v : DiscreteVertLine) : Bool :=
  decide (p.1 = v)

/-- Semantic characterization of `discretePtHitsVertLine`. -/
theorem discretePtHitsVertLine_eq_true (p : DiscretePt) (v : DiscreteVertLine) :
    discretePtHitsVertLine p v = true ↔ p.1 = v :=
  decide_eq_true_iff

/-- Polynomial-time computability of the horizontal-segment incidence predicate. -/
theorem computableInPolyTime_discretePtHitsHorSeg :
    ComputableInPolyTime (fun q : DiscreteHorSeg × DiscretePt => discretePtHitsHorSeg q.2 q.1)
      (encPair encDiscreteHorSeg encDiscretePt) encBool := by
  have hq1 : ComputableInPolyTime (fun q : DiscreteHorSeg × DiscretePt => q.1)
      (encPair encDiscreteHorSeg encDiscretePt) encDiscreteHorSeg := ComputableInPolyTime.fst _ _
  have hq2 : ComputableInPolyTime (fun q : DiscreteHorSeg × DiscretePt => q.2)
      (encPair encDiscreteHorSeg encDiscretePt) encDiscretePt := ComputableInPolyTime.snd _ _
  have he1 := ComputableInPolyTime.decide_eq' hq2.snd' hq1.fst'
  have he2 := ComputableInPolyTime.binary_le' hq1.snd'.fst' hq2.fst'
  have he3 := ComputableInPolyTime.binary_le' hq2.fst' hq1.snd'.snd'
  have h23 : ComputableInPolyTime
      (fun a : DiscreteHorSeg × DiscretePt => decide (a.1.2.1 ≤ a.2.1 ∧ a.2.1 ≤ a.1.2.2))
      (encPair encDiscreteHorSeg encDiscretePt) encBool := by
    simpa only [Bool.decide_and, Function.comp_def] using
      ComputableInPolyTime.bool_and.comp (he2.prod he3)
  simpa only [discretePtHitsHorSeg, Bool.decide_and, Function.comp_def] using
    ComputableInPolyTime.bool_and.comp (he1.prod h23)

/-- Raw data `(P, (H, V))` for a discrete hitting set instance of horizontal segments and
vertical lines. -/
public abbrev HorSegVertLineRaw : Type :=
  List DiscretePt × (List DiscreteHorSeg × List DiscreteVertLine)

/-- Standard binary encoding of raw horizontal-segment / vertical-line hitting set data. -/
public abbrev encHorSegVertLineRaw : HorSegVertLineRaw ↪ List Bool :=
  encPair (encList encDiscretePt)
    (encPair (encList encDiscreteHorSeg) (encList encNat))

/-- Validity predicate for a discrete horizontal-segment / vertical-line instance: points are
duplicate-free, segments have `x₁ ≤ x₂`, and every segment and vertical line contains at least
one point of `P`. -/
@[expose] def ValidHorSegVertLine (d : HorSegVertLineRaw) : Prop :=
  d.1.Nodup ∧
  (∀ h ∈ d.2.1, h.2.1 ≤ h.2.2 ∧ ∃ p ∈ d.1, discretePtHitsHorSeg p h = true) ∧
  (∀ v ∈ d.2.2, ∃ p ∈ d.1, discretePtHitsVertLine p v = true)

/-- Valid discrete instance of Minimum Hitting Set for horizontal segments and vertical lines. -/
public abbrev HorSegVertLineDiscreteInput : Type :=
  { d : HorSegVertLineRaw // ValidHorSegVertLine d }

/-- Standard binary encoding of `HorSegVertLineDiscreteInput`. -/
public abbrev encHorSegVertLineInput : HorSegVertLineDiscreteInput ↪ List Bool :=
  (Function.Embedding.subtype ValidHorSegVertLine).trans encHorSegVertLineRaw

/-- Whether a list of points `sol` hits every horizontal segment and vertical line in `d`. -/
@[expose] def IsHorSegVertLineHittingSet (d : HorSegVertLineRaw) (sol : List DiscretePt) : Prop :=
  (∀ h ∈ d.2.1, ∃ p ∈ sol, discretePtHitsHorSeg p h = true) ∧
  (∀ v ∈ d.2.2, ∃ p ∈ sol, discretePtHitsVertLine p v = true)

/-- Embed a valid discrete horizontal-segment / vertical-line instance into the real-coordinate
`HorSegVertLineInstance` carrier with unit weights. -/
noncomputable def HorSegVertLineDiscreteInput.toRealInstance
    (a : HorSegVertLineDiscreteInput) : HorSegVertLineInstance := by
  classical
  exact
    { points := a.1.1.toFinset.image (fun p => ((p.1 : ℝ), (p.2 : ℝ)))
      weight := fun _ => 1
      weight_nonneg := fun _ _ => zero_le_one
      horSegs := a.1.2.1.toFinset.attach.image (fun h =>
        ⟨(h.1.1 : ℝ), (h.1.2.1 : ℝ), (h.1.2.2 : ℝ),
          Nat.cast_le.mpr (a.2.2.1 h.1 (List.mem_toFinset.mp h.2)).1⟩)
      vertLines := a.1.2.2.toFinset.image (fun v : ℕ => ({ x := (v : ℝ) } : VertLine))
      hor_nonempty := by
        intro s hs
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
        rcases hs with ⟨h, hh, rfl⟩
        obtain ⟨_, p, hp, hhit⟩ := a.2.2.1 h (List.mem_toFinset.mp hh)
        simp only [discretePtHitsHorSeg, decide_eq_true_eq] at hhit
        refine ⟨((p.1 : ℝ), (p.2 : ℝ)), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
        · exact ⟨by dsimp only; exact_mod_cast hhit.1,
            by dsimp only; exact_mod_cast hhit.2.1,
            by dsimp only; exact_mod_cast hhit.2.2⟩
      vert_nonempty := by
        intro l hl
        simp only [Finset.mem_image, List.mem_toFinset] at hl
        rcases hl with ⟨v, hv, rfl⟩
        obtain ⟨p, hp, hhit⟩ := a.2.2.2 v hv
        simp only [discretePtHitsVertLine, decide_eq_true_eq] at hhit
        refine ⟨((p.1 : ℝ), (p.2 : ℝ)), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
        · change ((p.1 : ℝ) = (v : ℝ))
          exact_mod_cast hhit }

/-! ### `Max-2SAT(3)` problem definition -/

/-- A Boolean literal `(var, pos)`, positive if `pos = true` and negated if `pos = false`. -/
public abbrev Lit : Type := ℕ × Bool

/-- A 2-CNF clause `(l₁, l₂)`. -/
public abbrev Clause2 : Type := Lit × Lit

/-- Standard binary encoding of a literal. -/
public abbrev encLit : Lit ↪ List Bool :=
  encPair encNat encBool

/-- Standard binary encoding of a 2-clause. -/
public abbrev encClause2 : Clause2 ↪ List Bool :=
  encPair encLit encLit

/-- Raw data `(n, clauses)` for a `Max-2SAT(3)` instance on variables `0, ..., n - 1`. -/
public abbrev Max2SAT3Raw : Type :=
  ℕ × List Clause2

/-- Standard binary encoding of raw `Max-2SAT(3)` data. -/
public abbrev encMax2SAT3Raw : Max2SAT3Raw ↪ List Bool :=
  encPair encNat (encList encClause2)

/-- Number of clauses in `clauses` containing variable `i`. -/
@[expose] def varOccCount (clauses : List Clause2) (i : ℕ) : ℕ :=
  clauses.countP fun c => decide (c.1.1 = i ∨ c.2.1 = i)

/-- Validity predicate for `Max-2SAT(3)`: every clause has two distinct variables `< n`, and
every variable `i < n` occurs between `1` and `3` times. -/
@[expose] def ValidMax2SAT3 (raw : Max2SAT3Raw) : Prop :=
  (∀ c ∈ raw.2, c.1.1 < raw.1 ∧ c.2.1 < raw.1 ∧ c.1.1 ≠ c.2.1) ∧
  (∀ i < raw.1, 1 ≤ varOccCount raw.2 i ∧ varOccCount raw.2 i ≤ 3)

/-- A valid `Max-2SAT(3)` instance. -/
public abbrev Max2SAT3Input : Type :=
  { raw : Max2SAT3Raw // ValidMax2SAT3 raw }

/-- Standard binary encoding of `Max2SAT3Input`. -/
public abbrev encMax2SAT3Input : Max2SAT3Input ↪ List Bool :=
  (Function.Embedding.subtype ValidMax2SAT3).trans encMax2SAT3Raw

/-- Evaluate literal `l` under Boolean assignment `α` (defaulting out-of-range variables to
`false`). -/
@[expose] def evalLit (α : List Bool) (l : Lit) : Bool :=
  if l.2 then α.getD l.1 false else !(α.getD l.1 false)

theorem evalLit_eq_true (α : List Bool) (l : Lit) :
    evalLit α l = true ↔ α.getD l.1 false = l.2 := by
  unfold evalLit
  cases l.2 <;> cases α.getD l.1 false <;> simp

theorem evalLit_eq_false (α : List Bool) (l : Lit) :
    evalLit α l = false ↔ α.getD l.1 false = !l.2 := by
  unfold evalLit
  cases l.2 <;> cases α.getD l.1 false <;> simp

/-- Evaluate 2-clause `c` under assignment `α`. -/
@[expose] def evalClause2 (α : List Bool) (c : Clause2) : Bool :=
  evalLit α c.1 || evalLit α c.2

theorem evalClause2_eq_true (α : List Bool) (c : Clause2) :
    evalClause2 α c = true ↔ evalLit α c.1 = true ∨ evalLit α c.2 = true := by
  simp [evalClause2, Bool.or_eq_true]

theorem evalClause2_eq_false (α : List Bool) (c : Clause2) :
    evalClause2 α c = false ↔ evalLit α c.1 = false ∧ evalLit α c.2 = false := by
  simp [evalClause2, Bool.or_eq_false_iff]

/-- Number of clauses satisfied by assignment `α`. -/
@[expose] def satCount (clauses : List Clause2) (α : List Bool) : ℕ :=
  clauses.countP (evalClause2 α)

theorem satCount_eq_countP (clauses : List Clause2) (α : List Bool) :
    satCount clauses α = clauses.countP (evalClause2 α) := rfl

/-! ### Shared list-encoding and counting helpers -/

/-- Encoded length of a duplicate-free sublist (in any order) is at most the ambient encoded
length. -/
theorem length_encList_le_of_nodup_subset {α : Type} (enc : α ↪ List Bool)
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  classical
  rw [length_encList, length_encList, ← List.sum_toFinset _ hnd₁, ← List.sum_toFinset _ hnd₂]
  exact Finset.sum_le_sum_of_subset fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))

/-- `l.Nodup` iff every element in `l` has count `1`. -/
theorem list_nodup_iff_all_count_one {α : Type} [DecidableEq α] (l : List α) :
    l.Nodup ↔ ∀ a ∈ l, l.count a = 1 := by
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h a ha
    have hle := h a
    have hpos : 0 < l.count a := List.count_pos_iff.mpr ha
    omega
  · intro h a
    by_cases ha : a ∈ l
    · exact (h a ha).le
    · rw [List.count_eq_zero.mpr ha]
      omega

theorem sum_varOccCount_eq_two_mul {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) :
    ∑ i ∈ Finset.range n, varOccCount clauses i = 2 * clauses.length := by
  induction clauses with
  | nil => simp [varOccCount]
  | cons c cs ih =>
    have hc := hcl c (List.mem_cons_self ..)
    have hcs : ∀ c' ∈ cs, c'.1.1 < n ∧ c'.2.1 < n ∧ c'.1.1 ≠ c'.2.1 :=
      fun c' hc' => hcl c' (List.mem_cons_of_mem _ hc')
    have hstep (i : ℕ) : varOccCount (c :: cs) i =
        (if c.1.1 = i ∨ c.2.1 = i then 1 else 0) + varOccCount cs i := by
      unfold varOccCount
      rw [List.countP_cons]
      by_cases h1 : c.1.1 = i ∨ c.2.1 = i
      · simp [h1]; omega
      · simp [h1]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih hcs]
    have hsingle : ∑ i ∈ Finset.range n, (if c.1.1 = i ∨ c.2.1 = i then 1 else 0) = 2 := by
      have hsub : ({c.1.1, c.2.1} : Finset ℕ) ⊆ Finset.range n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have heq : ∑ i ∈ Finset.range n, (if c.1.1 = i ∨ c.2.1 = i then 1 else 0) =
          ∑ _i ∈ ({c.1.1, c.2.1} : Finset ℕ), 1 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hmem : c.1.1 = i ∨ c.2.1 = i := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> tauto
          simp [hmem]
        · intro i _ hi
          have hmem : ¬(c.1.1 = i ∨ c.2.1 = i) := by
            intro h
            apply hi
            rcases h with rfl | rfl <;> simp
          simp [hmem]
      rw [heq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hc.2.2]
    rw [hsingle, List.length_cons]
    omega

theorem validMax2SAT3_n_le_two_mul {raw : Max2SAT3Raw} (hv : ValidMax2SAT3 raw) :
    raw.1 ≤ 2 * raw.2.length := by
  have h1 : raw.1 = ∑ _i ∈ Finset.range raw.1, 1 := by simp
  have h2 : ∑ _i ∈ Finset.range raw.1, 1 ≤ ∑ i ∈ Finset.range raw.1, varOccCount raw.2 i :=
    Finset.sum_le_sum fun i hi => (hv.2 i (Finset.mem_range.mp hi)).1
  rw [sum_varOccCount_eq_two_mul hv.1] at h2
  omega

/-- `Max-2SAT(3)` formalized as a Cslib `NPOptimizationProblem` (maximization). -/
@[expose] noncomputable def max2SAT3Problem :
    NPOptimizationProblem encMax2SAT3Input encBits where
  Feasible a α := α.length = a.1.1
  exists_feasible a := ⟨List.replicate a.1.1 false, List.length_replicate⟩
  feasible_mem_P := by
    rw [mem_P]
    refine ⟨fun p => decide (p.2.length = p.1.1.1), ?_, fun p => by simp⟩
    have hval : ComputableInPolyTime (fun p : Max2SAT3Input × List Bool => p.1.1)
        (encPair encMax2SAT3Input encBits) encMax2SAT3Raw :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
    have hlen : ComputableInPolyTime (fun p : Max2SAT3Input × List Bool => p.2.length)
        (encPair encMax2SAT3Input encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.decide_eq' hlen hval.fst'
  solution_length_bound := by
    refine ⟨Polynomial.C 2 * Polynomial.X, fun a α hα => ?_⟩
    have hn : a.1.1 ≤ 2 * a.1.2.length := validMax2SAT3_n_le_two_mul a.2
    have hcl : a.1.2.length ≤ (encList encClause2 a.1.2).length :=
      length_le_length_encList encClause2 a.1.2
    have henc : (encMax2SAT3Input a).length = (encMax2SAT3Raw a.1).length := rfl
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, encBits_apply, henc,
      length_encPair]
    omega
  value p := satCount p.1.1.2 p.2
  computableInPolyTime_value := by
    have hval : ComputableInPolyTime (fun p : Max2SAT3Input × List Bool => p.1.1)
        (encPair encMax2SAT3Input encBits) encMax2SAT3Raw :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
    have hcl : ComputableInPolyTime (fun p : Max2SAT3Input × List Bool => p.1.1.2)
        (encPair encMax2SAT3Input encBits) (encList encClause2) := hval.snd'
    have hα : ComputableInPolyTime (fun p : Max2SAT3Input × List Bool => p.2)
        (encPair encMax2SAT3Input encBits) encBits := ComputableInPolyTime.snd _ _
    have heval : ComputableInPolyTime
        (fun q : (Max2SAT3Input × List Bool) × Clause2 => evalClause2 q.1.2 q.2)
        (encPair (encPair encMax2SAT3Input encBits) encClause2) encBool := by
      have hαq : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => q.1.2)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encBits :=
        hα.comp (ComputableInPolyTime.fst _ _)
      have hc : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => q.2)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encClause2 :=
        ComputableInPolyTime.snd _ _
      have hg1 : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => q.1.2.getD q.2.1.1 false)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encBool :=
        ComputableInPolyTime.listGetD_binary false hαq hc.fst'.fst'
      have hg2 : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => q.1.2.getD q.2.2.1 false)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encBool :=
        ComputableInPolyTime.listGetD_binary false hαq hc.snd'.fst'
      have hl1 : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => evalLit q.1.2 q.2.1)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encBool := by
        unfold evalLit
        exact ComputableInPolyTime.ite' hc.fst'.snd' hg1
          (ComputableInPolyTime.bool_not.comp hg1)
      have hl2 : ComputableInPolyTime
          (fun q : (Max2SAT3Input × List Bool) × Clause2 => evalLit q.1.2 q.2.2)
          (encPair (encPair encMax2SAT3Input encBits) encClause2) encBool := by
        unfold evalLit
        exact ComputableInPolyTime.ite' hc.snd'.snd' hg2
          (ComputableInPolyTime.bool_not.comp hg2)
      unfold evalClause2
      exact ComputableInPolyTime.bool_or' hl1 hl2
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.countPWithInput hcl heval)
  goal := .maximize

theorem max2SAT3Problem_feasible_iff (a : Max2SAT3Input) (α : List Bool) :
    max2SAT3Problem.Feasible a α ↔ α.length = a.1.1 := Iff.rfl

/-- Minimum hitting set for horizontal segments and vertical lines formalized as a Cslib
`NPOptimizationProblem` (minimization). -/
@[expose] noncomputable def horSegVertLineHSProblem :
    NPOptimizationProblem encHorSegVertLineInput (encList encDiscretePt) where
  Feasible a sol :=
    sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧ IsHorSegVertLineHittingSet a.1 sol
  exists_feasible a :=
    ⟨a.1.1, a.2.1, fun _ hp => hp,
      ⟨fun h hh => (a.2.2.1 h hh).2, fun v hv => a.2.2.2 v hv⟩⟩
  feasible_mem_P := by
    rw [mem_P]
    let dec : HorSegVertLineDiscreteInput × List DiscretePt → Bool := fun p =>
      (p.2.all fun x => decide (p.2.count x = 1)) &&
      (p.2.all fun x => decide (x ∈ p.1.1.1)) &&
      (p.1.1.2.1.all fun h => p.2.any fun x => discretePtHitsHorSeg x h) &&
      (p.1.1.2.2.all fun v => p.2.any fun x => discretePtHitsVertLine x v)
    refine ⟨dec, ?_, ?_⟩
    · let encP := encPair encHorSegVertLineInput (encList encDiscretePt)
      have hval : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt => p.1.1)
          encP encHorSegVertLineRaw :=
        (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
      have hpts := hval.fst'
      have hhor := hval.snd'.fst'
      have hvert := hval.snd'.snd'
      have hsol : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt => p.2)
          encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
      have h1 : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt =>
            p.2.all fun x => decide (p.2.count x = 1)) encP encBool :=
        ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.1.count q.2 = 1))
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst _ _)
              (ComputableInPolyTime.snd _ _))
            (ComputableInPolyTime.const 1))
          hsol hsol
      have h2 : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt =>
            p.2.all fun x => decide (x ∈ p.1.1.1)) encP encBool :=
        ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.2 ∈ q.1))
          (ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))
          hpts hsol
      have h3 : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt =>
            p.1.1.2.1.all fun h => p.2.any fun x => discretePtHitsHorSeg x h) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscreteHorSeg =>
            q.1.any fun x => discretePtHitsHorSeg x q.2) ?_ hsol hhor
        refine ComputableInPolyTime.anyWith
          (test := fun q : DiscreteHorSeg × DiscretePt => discretePtHitsHorSeg q.2 q.1)
          ?_ (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
        have hq1 : ComputableInPolyTime (fun q : DiscreteHorSeg × DiscretePt => q.1)
            (encPair encDiscreteHorSeg encDiscretePt) encDiscreteHorSeg :=
          ComputableInPolyTime.fst _ _
        have hq2 : ComputableInPolyTime (fun q : DiscreteHorSeg × DiscretePt => q.2)
            (encPair encDiscreteHorSeg encDiscretePt) encDiscretePt :=
          ComputableInPolyTime.snd _ _
        have he1 := ComputableInPolyTime.decide_eq' hq2.snd' hq1.fst'
        have he2 := ComputableInPolyTime.binary_le' hq1.snd'.fst' hq2.fst'
        have he3 := ComputableInPolyTime.binary_le' hq2.fst' hq1.snd'.snd'
        have h23 : ComputableInPolyTime
            (fun a : DiscreteHorSeg × DiscretePt =>
              decide (a.1.2.1 ≤ a.2.1 ∧ a.2.1 ≤ a.1.2.2))
            (encPair encDiscreteHorSeg encDiscretePt) encBool := by
          simpa only [Bool.decide_and, Function.comp_def] using
            ComputableInPolyTime.bool_and.comp (he2.prod he3)
        simpa only [discretePtHitsHorSeg, Bool.decide_and, Function.comp_def] using
          ComputableInPolyTime.bool_and.comp (he1.prod h23)
      have h4 : ComputableInPolyTime
          (fun p : HorSegVertLineDiscreteInput × List DiscretePt =>
            p.1.1.2.2.all fun v => p.2.any fun x => discretePtHitsVertLine x v) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscreteVertLine =>
            q.1.any fun x => discretePtHitsVertLine x q.2) ?_ hsol hvert
        refine ComputableInPolyTime.anyWith
          (test := fun q : DiscreteVertLine × DiscretePt => discretePtHitsVertLine q.2 q.1)
          ?_ (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
        exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _).fst'
          (ComputableInPolyTime.fst _ _)
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)
    · intro ⟨a, sol⟩
      change (sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧ IsHorSegVertLineHittingSet a.1 sol) ↔
        dec (a, sol) = true
      rw [list_nodup_iff_all_count_one]
      simp only [dec, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
        IsHorSegVertLineHittingSet]
      tauto
  solution_length_bound := by
    refine ⟨Polynomial.X, fun a sol hsol => ?_⟩
    have hle := length_encList_le_of_nodup_subset encDiscretePt hsol.1 a.2.1 hsol.2.1
    have henc : (encHorSegVertLineInput a).length = (encHorSegVertLineRaw a.1).length := rfl
    simp only [Polynomial.eval_X, henc, length_encPair]
    omega
  value p := p.2.length
  computableInPolyTime_value := by
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encDiscretePt).comp (ComputableInPolyTime.snd _ _))
  goal := .minimize

/-! ### Half-satisfiability lower bound for `Max-2SAT(3)` -/

private theorem satCount_allFalse_add_allTrue_ge (n : ℕ) (clauses : List Clause2)
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) :
    clauses.length ≤
      satCount clauses (List.replicate n false) + satCount clauses (List.replicate n true) := by
  induction clauses with
  | nil => simp [satCount]
  | cons c cs ih =>
    have hc := hcl c (List.mem_cons_self ..)
    have hcs := ih fun c' hc' => hcl c' (List.mem_cons_of_mem _ hc')
    have hf1 : (List.replicate n false).getD c.1.1 false = false := by
      rw [List.getD_eq_getElem _ _ (by simp [hc.1]), List.getElem_replicate]
    have ht1 : (List.replicate n true).getD c.1.1 false = true := by
      rw [List.getD_eq_getElem _ _ (by simp [hc.1]), List.getElem_replicate]
    have hor : evalClause2 (List.replicate n false) c = true ∨
        evalClause2 (List.replicate n true) c = true := by
      cases hs : c.1.2
      · left
        simp only [evalClause2, evalLit, hs, Bool.false_eq_true, ↓reduceIte, hf1, Bool.not_false,
          Bool.true_or]
      · right
        simp only [evalClause2, evalLit, hs, ↓reduceIte, ht1, Bool.true_or]
    simp only [satCount, List.countP_cons, List.length_cons] at hcs ⊢
    rcases hor with h | h <;> simp [h] <;> omega

/-- Every `Max-2SAT(3)` instance with `m` clauses satisfies `OPT ≥ m / 2` (equivalently
`m ≤ 2 * OPT`). -/
theorem max2SAT3_clauses_le_two_mul_optimum (a : Max2SAT3Input) :
    a.1.2.length ≤ 2 * max2SAT3Problem.optimum a := by
  have h1 : satCount a.1.2 (List.replicate a.1.1 false) ≤ max2SAT3Problem.optimum a :=
    max2SAT3Problem.value_le_optimum rfl (by simp [max2SAT3Problem])
  have h2 : satCount a.1.2 (List.replicate a.1.1 true) ≤ max2SAT3Problem.optimum a :=
    max2SAT3Problem.value_le_optimum rfl (by simp [max2SAT3Problem])
  have hsum := satCount_allFalse_add_allTrue_ge a.1.1 a.1.2 a.2.1
  omega

/-! ### Even-cycle hitting-set lemmas -/

theorem even_cycle_hitting_set_card_ge {b : ℕ} (S : Finset (Fin (2 * b)))
    (hhit : ∀ k : ℕ, (hk : k < 2 * b) →
      (⟨k, hk⟩ : Fin (2 * b)) ∈ S ∨
        (⟨(k + 1) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)) ∈ S) :
    b ≤ S.card := by
  have hpair : ∀ j ∈ Finset.range b,
      ∃ x ∈ S, x.val = 2 * j ∨ x.val = 2 * j + 1 := by
    intro j hj
    have hjlt : j < b := Finset.mem_range.mp hj
    have h2j : 2 * j < 2 * b := by omega
    rcases hhit (2 * j) h2j with h0 | h1
    · exact ⟨⟨2 * j, h2j⟩, h0, Or.inl rfl⟩
    · refine ⟨⟨(2 * j + 1) % (2 * b), Nat.mod_lt _ (by omega)⟩, h1, Or.inr ?_⟩
      exact Nat.mod_eq_of_lt (by omega)
  have hle : (Finset.range b).card ≤ (S.image (fun x : Fin (2 * b) => x.val / 2)).card := by
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨x, hxS, hx⟩ := hpair j hj
    exact Finset.mem_image.mpr ⟨x, hxS, by omega⟩
  have himg := Finset.card_image_le (s := S) (f := fun x : Fin (2 * b) => x.val / 2)
  rw [Finset.card_range] at hle
  omega

theorem even_cycle_hitting_set_mixed_card_ge {b : ℕ} (S : Finset (Fin (2 * b)))
    (hhit : ∀ k : ℕ, (hk : k < 2 * b) →
      (⟨k, hk⟩ : Fin (2 * b)) ∈ S ∨
        (⟨(k + 1) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)) ∈ S)
    (heven : ∃ x ∈ S, x.val % 2 = 0) (hodd : ∃ x ∈ S, x.val % 2 = 1) :
    b + 1 ≤ S.card := by
  have hge := even_cycle_hitting_set_card_ge S hhit
  by_contra hlt
  have hcard : S.card = b := by omega
  have hbpos : 0 < b := by
    rcases heven with ⟨x, _, _⟩
    omega
  have hsurj : Finset.range b ⊆ S.image (fun x : Fin (2 * b) => x.val / 2) := by
    intro j hj
    have hjlt : j < b := Finset.mem_range.mp hj
    rcases hhit (2 * j) (by omega) with h0 | h1
    · exact Finset.mem_image.mpr ⟨⟨2 * j, by omega⟩, h0, by dsimp only; omega⟩
    · refine Finset.mem_image.mpr ⟨⟨(2 * j + 1) % (2 * b), Nat.mod_lt _ (by omega)⟩, h1, ?_⟩
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * b)]
      omega
  have himg_card : (S.image (fun x : Fin (2 * b) => x.val / 2)).card = S.card := by
    have h1 := Finset.card_le_card hsurj
    have h2 := Finset.card_image_le (s := S) (f := fun x : Fin (2 * b) => x.val / 2)
    rw [Finset.card_range] at h1
    omega
  have hinj : Set.InjOn (fun x : Fin (2 * b) => x.val / 2) (S : Set (Fin (2 * b))) :=
    Finset.injOn_of_card_image_eq himg_card
  have hpair_xor : ∀ j : ℕ, (hj : j < b) →
      ¬((⟨2 * j, by omega⟩ : Fin (2 * b)) ∈ S ∧ (⟨2 * j + 1, by omega⟩ : Fin (2 * b)) ∈ S) := by
    intro j hj ⟨h0, h1⟩
    have heq := hinj h0 h1 (by dsimp only; omega)
    have hval : 2 * j = 2 * j + 1 := congrArg Fin.val heq
    omega
  have hshift_surj : Finset.range b ⊆
      S.image (fun x : Fin (2 * b) => ((x.val + 2 * b - 1) % (2 * b)) / 2) := by
    intro j hj
    have hjlt : j < b := Finset.mem_range.mp hj
    rcases hhit (2 * j + 1) (by omega) with h0 | h1
    · refine Finset.mem_image.mpr ⟨⟨2 * j + 1, by omega⟩, h0, ?_⟩
      have hmod : (2 * j + 1 + 2 * b - 1) % (2 * b) = 2 * j := by
        have : 2 * j + 1 + 2 * b - 1 = 2 * j + 2 * b := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hmod]
      omega
    · refine Finset.mem_image.mpr
        ⟨⟨(2 * j + 2) % (2 * b), Nat.mod_lt _ (by omega)⟩, h1, ?_⟩
      dsimp only
      by_cases hj1 : j + 1 < b
      · have hm1 : (2 * j + 2) % (2 * b) = 2 * j + 2 := Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        have hm2 : (2 * j + 2 + 2 * b - 1) % (2 * b) = 2 * j + 1 := by
          have : 2 * j + 2 + 2 * b - 1 = (2 * j + 1) + 2 * b := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm2]
        omega
      · have hjb : j = b - 1 := by omega
        have hm1 : (2 * j + 2) % (2 * b) = 0 := by
          have : 2 * j + 2 = 2 * b := by omega
          rw [this, Nat.mod_self]
        rw [hm1]
        have hlt2 : 0 + 2 * b - 1 < 2 * b := by omega
        have hm2 : (0 + 2 * b - 1) % (2 * b) = 2 * b - 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 2 * b - 1 < 2 * b)]
        rw [hm2]
        omega
  have hshift_card :
      (S.image (fun x : Fin (2 * b) => ((x.val + 2 * b - 1) % (2 * b)) / 2)).card = S.card := by
    have h1 := Finset.card_le_card hshift_surj
    have h2 := Finset.card_image_le (s := S)
      (f := fun x : Fin (2 * b) => ((x.val + 2 * b - 1) % (2 * b)) / 2)
    rw [Finset.card_range] at h1
    omega
  have hshift_inj :
      Set.InjOn (fun x : Fin (2 * b) => ((x.val + 2 * b - 1) % (2 * b)) / 2)
        (S : Set (Fin (2 * b))) :=
    Finset.injOn_of_card_image_eq hshift_card
  have hodd_xor : ∀ j : ℕ, (hj : j + 1 < b) →
      ¬((⟨2 * j + 1, by omega⟩ : Fin (2 * b)) ∈ S ∧
        (⟨2 * j + 2, by omega⟩ : Fin (2 * b)) ∈ S) := by
    intro j hj ⟨h0, h1⟩
    have hm0 : (2 * j + 1 + 2 * b - 1) % (2 * b) = 2 * j := by
      have : 2 * j + 1 + 2 * b - 1 = 2 * j + 2 * b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm1 : (2 * j + 2 + 2 * b - 1) % (2 * b) = 2 * j + 1 := by
      have : 2 * j + 2 + 2 * b - 1 = (2 * j + 1) + 2 * b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have heq := hshift_inj h0 h1 (by dsimp only; rw [hm0, hm1]; omega)
    have hval : 2 * j + 1 = 2 * j + 2 := congrArg Fin.val heq
    omega
  by_cases h0 : (⟨0, by omega⟩ : Fin (2 * b)) ∈ S
  · have hall_even : ∀ j : ℕ, (hj : j < b) →
        (⟨2 * j, by omega⟩ : Fin (2 * b)) ∈ S ∧
        (⟨2 * j + 1, by omega⟩ : Fin (2 * b)) ∉ S := by
      intro j
      induction j with
      | zero =>
        intro hj
        exact ⟨h0, fun h1 => hpair_xor 0 hj ⟨h0, h1⟩⟩
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hnext : (⟨2 * (j + 1), by omega⟩ : Fin (2 * b)) ∈ S := by
          rcases hhit (2 * j + 1) (by omega) with ha | hb
          · exact False.elim (hprev.2 ha)
          · have hmod : (2 * j + 1 + 1) % (2 * b) = 2 * (j + 1) := Nat.mod_eq_of_lt (by omega)
            convert hb using 1
            exact Fin.ext hmod.symm
        exact ⟨hnext, fun h1 => hpair_xor (j + 1) hj ⟨hnext, h1⟩⟩
    rcases hodd with ⟨x, hxS, hxodd⟩
    have hjlt : x.val / 2 < b := by omega
    have hx_eq : x = ⟨2 * (x.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    exact (hall_even (x.val / 2) hjlt).2 (hx_eq ▸ hxS)
  · have hall_odd : ∀ j : ℕ, (hj : j < b) →
        (⟨2 * j, by omega⟩ : Fin (2 * b)) ∉ S ∧
        (⟨2 * j + 1, by omega⟩ : Fin (2 * b)) ∈ S := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine ⟨h0, ?_⟩
        rcases hhit 0 (by omega) with ha | hb
        · exact False.elim (h0 ha)
        · have hmod : (0 + 1) % (2 * b) = 1 := Nat.mod_eq_of_lt (by omega)
          convert hb using 1
          exact Fin.ext hmod.symm
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hneven : (⟨2 * (j + 1), by omega⟩ : Fin (2 * b)) ∉ S := fun he =>
          hodd_xor j hj ⟨hprev.2, he⟩
        refine ⟨hneven, ?_⟩
        rcases hhit (2 * (j + 1)) (by omega) with ha | hb
        · exact False.elim (hneven ha)
        · have hmod : (2 * (j + 1) + 1) % (2 * b) = 2 * (j + 1) + 1 :=
            Nat.mod_eq_of_lt (by omega)
          convert hb using 1
          exact Fin.ext hmod.symm
    rcases heven with ⟨x, hxS, hxeven⟩
    have hjlt : x.val / 2 < b := by omega
    have hx_eq : x = ⟨2 * (x.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
    exact (hall_odd (x.val / 2) hjlt).1 (hx_eq ▸ hxS)

/-! ### Variable-gadget geometric reduction `Max-2SAT(3) → HorSegVertLineHS` -/

/-- The sorted list of occurrences `(j, sign)` of variable `i` across `clauses`. -/
@[expose] def varOccs (clauses : List Clause2) (i : ℕ) : List (ℕ × Bool) :=
  clauses.zipIdx.flatMap fun p =>
    if p.1.1.1 = i then [(p.2, p.1.1.2)]
    else if p.1.2.1 = i then [(p.2, p.1.2.2)]
    else []

/-- The strictly increasing top `x`-coordinates of variable gadget `G_i`. -/
@[expose] def varTopXs (n m : ℕ) (clauses : List Clause2) (i : ℕ) : List ℕ :=
  (n - i) ::
    (((varOccs clauses i).flatMap fun occ =>
      if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
      else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]) ++
    [n + 4 * m + 6 + i])

/-- The `2 * d_i + 4` cycle vertices of variable gadget `G_i` in cyclic order. -/
@[expose] def varGadgetPts (n m : ℕ) (clauses : List Clause2) (i : ℕ) : List DiscretePt :=
  ((varTopXs n m clauses i).map fun x => (x, 2 * i + 1)) ++
    [(n + 4 * m + 6 + i, 2 * i), (n - i, 2 * i)]

/-- The `2 * d_i + 2` horizontal segments of variable gadget `G_i`. -/
@[expose] def varGadgetHorSegs (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    List DiscreteHorSeg :=
  let xs := varTopXs n m clauses i
  ((xs.zip xs.tail).map fun p => (2 * i + 1, p)) ++
    [(2 * i, (n - i, n + 4 * m + 6 + i))]

/-- Raw hitting-set instance constructed from a `Max-2SAT(3)` instance `(n, clauses)` using a
computable unary bound `nu := min (2 * clauses.length) n` (which equals `n` on valid inputs). -/
@[expose] def max2SAT3ToHSRaw (raw : Max2SAT3Raw) : HorSegVertLineRaw :=
  let n := raw.1
  let clauses := raw.2
  let m := clauses.length
  let nu := min (2 * m) n
  let pts := (List.range nu).flatMap (varGadgetPts n m clauses)
  let hor := (List.range nu).flatMap (varGadgetHorSegs n m clauses)
  let vert :=
    ((List.range nu).flatMap fun i => [n - i, n + 4 * m + 6 + i]) ++
    ((List.range m).map fun j => n + 4 * j + 4)
  (pts, (hor, vert))

/-- Majority-color truth assignment recovered from a hitting set `H`. -/
@[expose] def recoverAssignmentRaw (raw : Max2SAT3Raw) (H : List DiscretePt) : List Bool :=
  let n := raw.1
  let clauses := raw.2
  let nu := min (2 * clauses.length) n
  (List.range nu).map fun i =>
    let occs := varOccs clauses i
    let g := occs.countP fun occ =>
      decide (occ.2 = true ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)
    let r := occs.countP fun occ =>
      decide (occ.2 = false ∧ (n + 4 * occ.1 + 4, 2 * i + 1) ∈ H)
    decide (r ≤ g)

/-! ### Structural properties of `varOccs`, `varTopXs`, and `varGadgetPts` -/

theorem varOccs_length {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) (i : ℕ) :
    (varOccs clauses i).length = varOccCount clauses i := by
  have hgen : ∀ (cs : List Clause2) (k : ℕ),
      (∀ c ∈ cs, c.1.1 ≠ c.2.1) →
      ((cs.zipIdx k).flatMap fun p =>
        if p.1.1.1 = i then [(p.2, p.1.1.2)]
        else if p.1.2.1 = i then [(p.2, p.1.2.2)]
        else []).length = varOccCount cs i := by
    intro cs
    induction cs with
    | nil =>
      intro k _
      simp [varOccCount]
    | cons c cs ih =>
      intro k hne
      have hcs := ih (k + 1) fun c' hc' => hne c' (List.mem_cons_of_mem _ hc')
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, hcs]
      unfold varOccCount
      rw [List.countP_cons]
      by_cases h1 : c.1.1 = i
      · simp [h1]; omega
      · by_cases h2 : c.2.1 = i
        · simp [h1, h2]; omega
        · simp [h1, h2]
  exact hgen clauses 0 fun c hc => (hcl c hc).2.2

theorem mem_varOccs_iff {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 ≠ c.2.1) {i j : ℕ} {s : Bool} :
    (j, s) ∈ varOccs clauses i ↔
      ∃ hj : j < clauses.length,
        (clauses[j].1 = (i, s) ∨ clauses[j].2 = (i, s)) := by
  simp only [varOccs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨c, k⟩, hget, hmem⟩
    have hlt : k < clauses.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
    rw [List.getElem?_eq_getElem hlt] at hget
    injection hget with hc
    subst hc
    split_ifs at hmem with h1 h2
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨hlt, Or.inl (Prod.ext h1 rfl)⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨hlt, Or.inr (Prod.ext h2 rfl)⟩
    · simp at hmem
  · rintro ⟨hj, hor⟩
    refine ⟨(clauses[j], j), by rw [List.getElem?_eq_getElem hj], ?_⟩
    have hne := hcl clauses[j] (List.getElem_mem hj)
    rcases hor with h1 | h2
    · have hf : clauses[j].1.1 = i := by rw [h1]
      have hs : clauses[j].1.2 = s := by rw [h1]
      simp [hf, hs]
    · have hf : clauses[j].2.1 = i := by rw [h2]
      have hs : clauses[j].2.2 = s := by rw [h2]
      have hf1 : clauses[j].1.1 ≠ i := by omega
      simp [hf1, hf, hs]

theorem varOccs_pairwise_lt (clauses : List Clause2) (i : ℕ) :
    (varOccs clauses i).Pairwise (fun a b => a.1 < b.1) := by
  have hgen : ∀ (cs : List Clause2) (k : ℕ),
      ((cs.zipIdx k).flatMap fun p =>
        if p.1.1.1 = i then [(p.2, p.1.1.2)]
        else if p.1.2.1 = i then [(p.2, p.1.2.2)]
        else []).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ occ ∈ ((cs.zipIdx k).flatMap fun p =>
        if p.1.1.1 = i then [(p.2, p.1.1.2)]
        else if p.1.2.1 = i then [(p.2, p.1.2.2)]
        else []), k ≤ occ.1 := by
    intro cs
    induction cs with
    | nil => intro k; simp
    | cons c cs ih =>
      intro k
      obtain ⟨hpw, hge⟩ := ih (k + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons]
      split_ifs with h1 h2
      · refine ⟨?_, ?_⟩
        · simp only [List.singleton_append, List.pairwise_cons]
          exact ⟨fun b hb => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hge b hb), hpw⟩
        · intro occ hocc
          simp only [List.singleton_append, List.mem_cons] at hocc
          rcases hocc with rfl | hocc
          · exact le_rfl
          · exact Nat.le_of_succ_le (hge occ hocc)
      · refine ⟨?_, ?_⟩
        · simp only [List.singleton_append, List.pairwise_cons]
          exact ⟨fun b hb => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hge b hb), hpw⟩
        · intro occ hocc
          simp only [List.singleton_append, List.mem_cons] at hocc
          rcases hocc with rfl | hocc
          · exact le_rfl
          · exact Nat.le_of_succ_le (hge occ hocc)
      · exact ⟨by simpa using hpw, fun occ hocc =>
          Nat.le_of_succ_le (hge occ (by simpa using hocc))⟩
  exact (hgen clauses 0).1

theorem varOccs_lt_length {clauses : List Clause2} {i : ℕ} {occ : ℕ × Bool}
    (hocc : occ ∈ varOccs clauses i) : occ.1 < clauses.length := by
  simp only [varOccs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at hocc
  rcases hocc with ⟨⟨c, k⟩, hget, hmem⟩
  have hlt : k < clauses.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hget
    simp at hget
  split_ifs at hmem with h1 h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at hmem
  · exact (congrArg Prod.fst hmem) ▸ hlt
  · exact (congrArg Prod.fst hmem) ▸ hlt

private theorem occFlatMap_length (n : ℕ) (l : List (ℕ × Bool)) :
    (l.flatMap fun occ =>
      if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
      else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    cases a.2 <;> simp <;> omega

theorem varTopXs_pairwise_lt {n : ℕ} {clauses : List Clause2} {i : ℕ} (hi : i < n) :
    (varTopXs n clauses.length clauses i).Pairwise (· < ·) := by
  set m := clauses.length
  set occs := varOccs clauses i
  have hpw_occ : occs.Pairwise (fun a b => a.1 < b.1) := varOccs_pairwise_lt clauses i
  have hlt_occ : ∀ occ ∈ occs, occ.1 < m := fun occ h => varOccs_lt_length h
  let f : ℕ × Bool → List ℕ := fun occ =>
    if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
    else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]
  have hf_bounds : ∀ occ : ℕ × Bool, ∀ x ∈ f occ,
      n + 4 * occ.1 + 3 ≤ x ∧ x ≤ n + 4 * occ.1 + 5 := by
    intro occ x hx
    dsimp only [f] at hx
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> omega
  have hf_pw : ∀ l : List (ℕ × Bool), l.Pairwise (fun a b => a.1 < b.1) →
      (l.flatMap f).Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.pairwise_cons] at hl
      have htail := ih hl.2
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, htail, ?_⟩
      · dsimp only [f]
        split_ifs <;> simp [List.pairwise_cons]
      · intro x hx y hy
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨b, hb, hyb⟩
        have hab : a.1 < b.1 := hl.1 b hb
        have hxb := hf_bounds a x hx
        have hyb' := hf_bounds b y hyb
        omega
  have hmid_pw : (occs.flatMap f).Pairwise (· < ·) := hf_pw occs hpw_occ
  have hmid_bounds : ∀ x ∈ occs.flatMap f, n + 3 ≤ x ∧ x ≤ n + 4 * m + 1 := by
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨occ, hocc, hxf⟩
    have hlt := hlt_occ occ hocc
    have hxb := hf_bounds occ x hxf
    omega
  change ((n - i) :: ((occs.flatMap f) ++ [n + 4 * m + 6 + i])).Pairwise (· < ·)
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := hmid_bounds x hx; omega
    · omega
  · rw [List.pairwise_append]
    refine ⟨hmid_pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    have := hmid_bounds x hx
    omega

theorem varTopXs_length {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) (i : ℕ) :
    (varTopXs n clauses.length clauses i).length = 2 * varOccCount clauses i + 2 := by
  unfold varTopXs
  rw [List.length_cons, List.length_append, occFlatMap_length, List.length_singleton,
    varOccs_length hcl i]

theorem varTopXs_getElem_zero (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    (varTopXs n m clauses i)[0]'(by simp [varTopXs]) = n - i := rfl

theorem varTopXs_getElem_last (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    (varTopXs n m clauses i)[(varTopXs n m clauses i).length - 1]'(by simp [varTopXs]) =
      n + 4 * m + 6 + i := by
  set flat := (varOccs clauses i).flatMap fun occ =>
    if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
    else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]
  have heq : varTopXs n m clauses i = (n - i) :: (flat ++ [n + 4 * m + 6 + i]) := rfl
  have hget : ((n - i) :: (flat ++ [n + 4 * m + 6 + i]))[flat.length + 1]'(by simp) =
      n + 4 * m + 6 + i := by
    rw [List.getElem_cons_succ, List.getElem_append_right le_rfl]
    simp
  have hlen' : ((n - i) :: (flat ++ [n + 4 * m + 6 + i])).length - 1 = flat.length + 1 := by
    simp
  have hget' : ((n - i) :: (flat ++ [n + 4 * m + 6 + i]))[
      ((n - i) :: (flat ++ [n + 4 * m + 6 + i])).length - 1]'(by simp) =
      n + 4 * m + 6 + i := by
    simp
  exact hget'

theorem varGadgetPts_length {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1) (i : ℕ) :
    (varGadgetPts n clauses.length clauses i).length = 2 * (varOccCount clauses i + 2) := by
  simp only [varGadgetPts, List.length_append, List.length_map, List.length_cons,
    List.length_nil, varTopXs_length hcl i]
  omega

theorem varGadgetPts_getElem_top (n m : ℕ) (clauses : List Clause2) (i k : ℕ)
    (hk : k < (varTopXs n m clauses i).length) :
    (varGadgetPts n m clauses i)[k]'(by simp [varGadgetPts]; omega) =
      ((varTopXs n m clauses i)[k], 2 * i + 1) := by
  simp only [varGadgetPts]
  rw [List.getElem_append_left (by simp [hk]), List.getElem_map]

theorem varGadgetPts_getElem_botRight (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    (varGadgetPts n m clauses i)[(varTopXs n m clauses i).length]'(by simp [varGadgetPts]) =
      (n + 4 * m + 6 + i, 2 * i) := by
  simp only [varGadgetPts]
  rw [List.getElem_append_right (by simp)]
  simp

theorem varGadgetPts_getElem_botLeft (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    (varGadgetPts n m clauses i)[(varTopXs n m clauses i).length + 1]'(by simp [varGadgetPts]) =
      (n - i, 2 * i) := by
  simp only [varGadgetPts]
  rw [List.getElem_append_right (by simp)]
  simp

theorem varGadgetPts_y {n m : ℕ} {clauses : List Clause2} {i : ℕ} {p : DiscretePt}
    (hp : p ∈ varGadgetPts n m clauses i) : p.2 = 2 * i ∨ p.2 = 2 * i + 1 := by
  simp only [varGadgetPts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with ⟨_, _, rfl⟩ | rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem varGadgetPts_nodup {n : ℕ} {clauses : List Clause2} {i : ℕ} (hi : i < n) :
    (varGadgetPts n clauses.length clauses i).Nodup := by
  have hxs : (varTopXs n clauses.length clauses i).Nodup :=
    (varTopXs_pairwise_lt hi).imp fun h => ne_of_lt h
  rw [varGadgetPts, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact hxs.map fun x y hxy => (Prod.mk.inj hxy).1
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    intro h
    have hx := (Prod.mk.inj h).1
    omega
  · intro p hp q hq heq
    subst heq
    simp only [List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h <;> have := (Prod.mk.inj h).2 <;> omega

theorem varTopXs_getElem_mem_clause {n : ℕ} {clauses : List Clause2}
    (hcl : ∀ c ∈ clauses, c.1.1 < n ∧ c.2.1 < n ∧ c.1.1 ≠ c.2.1)
    {i j : ℕ} {s : Bool} (hocc : (j, s) ∈ varOccs clauses i) :
    ∃ r : ℕ, ∃ hr : r < (varOccs clauses i).length,
      (varOccs clauses i)[r] = (j, s) ∧
      ∃ hidx : (if s then 2 * r + 2 else 2 * r + 1) <
        (varTopXs n clauses.length clauses i).length,
      (varTopXs n clauses.length clauses i)[if s then 2 * r + 2 else 2 * r + 1] =
        n + 4 * j + 4 := by
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hocc
  refine ⟨r, hr, hget, ?_⟩
  have hlen : (varTopXs n clauses.length clauses i).length =
      2 * (varOccs clauses i).length + 2 := by
    rw [varTopXs_length hcl i, varOccs_length hcl i]
  have hidx : (if s then 2 * r + 2 else 2 * r + 1) <
      (varTopXs n clauses.length clauses i).length := by
    split_ifs <;> omega
  refine ⟨hidx, ?_⟩
  let f : ℕ × Bool → List ℕ := fun occ =>
    if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
    else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]
  have hflat_get : ∀ (l : List (ℕ × Bool)) (r : ℕ) (hr : r < l.length),
      (l.flatMap f)[2 * r]'(by rw [occFlatMap_length]; omega) =
        (if l[r].2 then n + 4 * l[r].1 + 3 else n + 4 * l[r].1 + 4) ∧
      (l.flatMap f)[2 * r + 1]'(by rw [occFlatMap_length]; omega) =
        (if l[r].2 then n + 4 * l[r].1 + 4 else n + 4 * l[r].1 + 5) := by
    intro l
    induction l with
    | nil => intro r hr; simp at hr
    | cons a l ih =>
      intro r hr
      cases r with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        dsimp only [f]
        by_cases ha : a.2 = true
        · simp [ha]
        · simp [ha]
      | succ r =>
        have hr' : r < l.length := by simpa using hr
        obtain ⟨ih0, ih1⟩ := ih r hr'
        have hfa : (f a).length = 2 := by dsimp only [f]; cases a.2 <;> simp
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        constructor
        · rw [List.getElem_append_right (by omega)]
          convert ih0 using 2; omega
        · rw [List.getElem_append_right (by omega)]
          convert ih1 using 2; omega
  obtain ⟨hg0, hg1⟩ := hflat_get (varOccs clauses i) r hr
  have hlenf : ((varOccs clauses i).flatMap f).length = 2 * (varOccs clauses i).length :=
    occFlatMap_length n (varOccs clauses i)
  have hvar : varTopXs n clauses.length clauses i =
      (n - i) :: (((varOccs clauses i).flatMap f) ++ [n + 4 * clauses.length + 6 + i]) := rfl
  by_cases hs : s = true
  · have hidx' : (if s then 2 * r + 2 else 2 * r + 1) = 2 * r + 2 := by simp [hs]
    have hgoal : ((n - i) :: (((varOccs clauses i).flatMap f) ++
        [n + 4 * clauses.length + 6 + i]))[2 * r + 2]'(by simp [hlenf]; omega) =
        n + 4 * j + 4 := by
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega), hg1, hget]
      simp [hs]
    simpa only [hidx', hvar] using hgoal
  · have hidx' : (if s then 2 * r + 2 else 2 * r + 1) = 2 * r + 1 := by simp [hs]
    have hgoal : ((n - i) :: (((varOccs clauses i).flatMap f) ++
        [n + 4 * clauses.length + 6 + i]))[2 * r + 1]'(by simp [hlenf]; omega) =
        n + 4 * j + 4 := by
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega), hg0, hget]
      simp [hs]
    simpa only [hidx', hvar] using hgoal

theorem max2SAT3ToHSRaw_valid (a : Max2SAT3Input) :
    ValidHorSegVertLine (max2SAT3ToHSRaw a.1) := by
  set n := a.1.1
  set clauses := a.1.2
  have hnu : min (2 * clauses.length) n = n := Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  have hpts_eq : (max2SAT3ToHSRaw a.1).1 =
      (List.range n).flatMap (varGadgetPts n clauses.length clauses) := by
    simp [max2SAT3ToHSRaw, hnu, n, clauses]
  have hhor_eq : (max2SAT3ToHSRaw a.1).2.1 =
      (List.range n).flatMap (varGadgetHorSegs n clauses.length clauses) := by
    simp [max2SAT3ToHSRaw, hnu, n, clauses]
  have hvert_eq : (max2SAT3ToHSRaw a.1).2.2 =
      ((List.range n).flatMap fun i => [n - i, n + 4 * clauses.length + 6 + i]) ++
      ((List.range clauses.length).map fun j => n + 4 * j + 4) := by
    simp [max2SAT3ToHSRaw, hnu, n, clauses]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpts_eq, List.nodup_flatMap]
    refine ⟨fun i hi => varGadgetPts_nodup (List.mem_range.mp hi), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a1 a2 ha1 ha2 hlt p hp1 hp2
    simp only [List.getElem_range] at hp1 hp2
    have hy1 := varGadgetPts_y hp1
    have hy2 := varGadgetPts_y hp2
    omega
  · rw [hhor_eq, hpts_eq]
    intro h hh
    rw [List.mem_flatMap] at hh
    rcases hh with ⟨i, hi, hhi⟩
    have hilt : i < n := List.mem_range.mp hi
    simp only [varGadgetHorSegs, List.mem_append, List.mem_map, List.mem_singleton] at hhi
    rcases hhi with ⟨⟨x1, x2⟩, hzip, rfl⟩ | rfl
    · have hpw := varTopXs_pairwise_lt (clauses := clauses) hilt
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzip
      simp only [List.length_zip, List.length_tail] at hk
      simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
      have hxlt : x1 < x2 := by
        rw [← hget.1, ← hget.2]
        exact (List.pairwise_iff_getElem.mp hpw) k (k + 1) (by omega) (by omega) (by omega)
      refine ⟨le_of_lt hxlt, (x1, 2 * i + 1), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨i, hi, ?_⟩
        simp only [varGadgetPts, List.mem_append, List.mem_map]
        left
        refine ⟨x1, ?_, rfl⟩
        rw [← hget.1]
        exact List.getElem_mem (by omega)
      · simp [discretePtHitsHorSeg, le_of_lt hxlt]
    · refine ⟨by dsimp only; omega, (n - i, 2 * i), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨i, hi, ?_⟩
        simp [varGadgetPts]
      · simp only [discretePtHitsHorSeg, decide_eq_true_eq]
        exact ⟨trivial, le_rfl, by omega⟩
  · rw [hvert_eq, hpts_eq]
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · rw [List.mem_flatMap] at hv
      rcases hv with ⟨i, hi, hvi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
      rcases hvi with rfl | rfl
      · refine ⟨(n - i, 2 * i), ?_, by simp [discretePtHitsVertLine]⟩
        rw [List.mem_flatMap]
        exact ⟨i, hi, by simp [varGadgetPts]⟩
      · refine ⟨(n + 4 * clauses.length + 6 + i, 2 * i), ?_, by simp [discretePtHitsVertLine]⟩
        rw [List.mem_flatMap]
        exact ⟨i, hi, by simp [varGadgetPts]⟩
    · rw [List.mem_map] at hv
      rcases hv with ⟨j, hj, rfl⟩
      have hjlt : j < clauses.length := List.mem_range.mp hj
      set c := clauses[j]
      have hc := a.2.1 c (List.getElem_mem hjlt)
      have hocc : (j, c.1.2) ∈ varOccs clauses c.1.1 :=
        (mem_varOccs_iff fun c' hc' => (a.2.1 c' hc').2.2).mpr ⟨hjlt, Or.inl rfl⟩
      obtain ⟨r, _, _, hidx, hxget⟩ := varTopXs_getElem_mem_clause a.2.1 hocc
      refine ⟨(n + 4 * j + 4, 2 * c.1.1 + 1), ?_, by simp [discretePtHitsVertLine]⟩
      rw [List.mem_flatMap]
      refine ⟨c.1.1, List.mem_range.mpr hc.1, ?_⟩
      simp only [varGadgetPts, List.mem_append, List.mem_map]
      left
      refine ⟨n + 4 * j + 4, ?_, rfl⟩
      rw [← hxget]
      exact List.getElem_mem hidx

/-- The polynomial-time instance map from `Max-2SAT(3)` to `HorSegVertLineHS`. -/
@[expose] def max2SAT3ToHS (a : Max2SAT3Input) : HorSegVertLineDiscreteInput :=
  ⟨max2SAT3ToHSRaw a.1, max2SAT3ToHSRaw_valid a⟩

theorem mem_varTopXs_iff (n m : ℕ) (clauses : List Clause2) (i x : ℕ) :
    x ∈ varTopXs n m clauses i ↔
      x = n - i ∨
      (∃ occ ∈ varOccs clauses i,
        x ∈ if occ.2 then [n + 4 * occ.1 + 3, n + 4 * occ.1 + 4]
          else [n + 4 * occ.1 + 4, n + 4 * occ.1 + 5]) ∨
      x = n + 4 * m + 6 + i := by
  simp only [varTopXs, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false]

theorem mem_varGadgetPts_iff (n m : ℕ) (clauses : List Clause2) (i : ℕ) (p : DiscretePt) :
    p ∈ varGadgetPts n m clauses i ↔
      (∃ x ∈ varTopXs n m clauses i, (x, 2 * i + 1) = p) ∨
      p = (n + 4 * m + 6 + i, 2 * i) ∨ p = (n - i, 2 * i) := by
  simp only [varGadgetPts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]

theorem varGadgetPts_length_eq_top_add_two (n m : ℕ) (clauses : List Clause2) (i : ℕ) :
    (varGadgetPts n m clauses i).length = (varTopXs n m clauses i).length + 2 := by
  simp [varGadgetPts]

theorem mem_varGadgetHorSegs_iff (n m : ℕ) (clauses : List Clause2) (i : ℕ) (h : DiscreteHorSeg) :
    h ∈ varGadgetHorSegs n m clauses i ↔
      (∃ p ∈ (varTopXs n m clauses i).zip (varTopXs n m clauses i).tail, (2 * i + 1, p) = h) ∨
      h = (2 * i, (n - i, n + 4 * m + 6 + i)) := by
  simp only [varGadgetHorSegs, List.mem_append, List.mem_map, List.mem_singleton]

theorem max2SAT3ToHS_points (a : Max2SAT3Input) :
    (max2SAT3ToHS a).1.1 =
      (List.range a.1.1).flatMap (varGadgetPts a.1.1 a.1.2.length a.1.2) := by
  have hnu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
    Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  simp [max2SAT3ToHS, max2SAT3ToHSRaw, hnu]

theorem max2SAT3ToHS_horSegs (a : Max2SAT3Input) :
    (max2SAT3ToHS a).1.2.1 =
      (List.range a.1.1).flatMap (varGadgetHorSegs a.1.1 a.1.2.length a.1.2) := by
  have hnu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
    Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  simp [max2SAT3ToHS, max2SAT3ToHSRaw, hnu]

theorem max2SAT3ToHS_vertLines (a : Max2SAT3Input) :
    (max2SAT3ToHS a).1.2.2 =
      ((List.range a.1.1).flatMap fun i => [a.1.1 - i, a.1.1 + 4 * a.1.2.length + 6 + i]) ++
      ((List.range a.1.2.length).map fun j => a.1.1 + 4 * j + 4) := by
  have hnu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
    Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  simp [max2SAT3ToHS, max2SAT3ToHSRaw, hnu]

theorem recoverAssignmentRaw_length (a : Max2SAT3Input) (H : List DiscretePt) :
    (recoverAssignmentRaw a.1 H).length = a.1.1 := by
  have hnu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
    Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  simp [recoverAssignmentRaw, hnu]

theorem recoverAssignmentRaw_getD (a : Max2SAT3Input) (H : List DiscretePt) {i : ℕ}
    (hi : i < a.1.1) :
    (recoverAssignmentRaw a.1 H).getD i false =
      decide (((varOccs a.1.2 i).countP fun occ =>
          decide (occ.2 = false ∧ (a.1.1 + 4 * occ.1 + 4, 2 * i + 1) ∈ H)) ≤
        ((varOccs a.1.2 i).countP fun occ =>
          decide (occ.2 = true ∧ (a.1.1 + 4 * occ.1 + 4, 2 * i + 1) ∈ H))) := by
  have hnu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
    Nat.min_eq_right (validMax2SAT3_n_le_two_mul a.2)
  have hlen : (recoverAssignmentRaw a.1 H).length = a.1.1 := recoverAssignmentRaw_length a H
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp [recoverAssignmentRaw, hnu]

end Papers.arxiv_2605_14499
