module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Buchholz, Stephanie Riedmüller,
   Matthew Passage, Janina Zittel, "Benchmarking Realistic Synthetic Instances Against a
   Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin",
   arXiv:2606.02195, https://arxiv.org/abs/2606.02195. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.PiLex
public import Papers.arxiv_2606_02195.MipFormulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lexicographic Multi-Objective Optimization and Tolerance Relaxation

This module formalizes the lexicographic multi-objective optimization framework and its
tri-objective district heating specialization from Buchholz, Riedmüller, Passage, and Zittel
(`arXiv:2606.02195`), under standard Lean axioms:

1. **General $n$-stage lexicographic minimization**: sequential equality-constrained stage sets
   `lexPrefixEqSet`, sequential optimality `IsSeqLexMinOn`, lexicographic-order optimality
   `IsLexOrderMinOn`, their exact equivalence `isSeqLexMinOn_iff_isLexOrderMinOn`, uniqueness of
   the optimal objective vector (`isSeqLexMinOn_obj_eq`), stage-0 global optimality, Pareto
   efficiency (`IsSeqLexMinOn.isEfficient`), weak Pareto efficiency
   (`IsSeqLexMinOn.isWeaklyEfficient`), and finite feasible attainment
   (`exists_isSeqLexMinOn_of_finite`).
2. **Tri-objective district heating specialization**: the objective vector
   `triHeatingObj cost emit chpHeat = ![cost, emit, -chpHeat]`, lexicographic optimality
   `IsTriHeatingLexOpt`, explicit three-stage characterization `isTriHeatingLexOpt_iff`
   minimizing cost, minimizing CO₂ emissions, and maximizing CHP heat production, uniqueness of
   `(cost x, emit x, chpHeat x)`, and Pareto efficiency.
3. **Tolerance-relaxed lexicographic optimization (`10⁻¹` tolerance and `10⁻³` scaling)**:
   tolerance-relaxed prefix sets `epsLexPrefixSet`, stage optimal values `IsStageOptimalVals`,
   relaxed lexicographic optimality `IsEpsLexMinOn`, recovery of exact `IsSeqLexMinOn` at
   `ε = 0` (`isEpsLexMinOn_zero_iff`), invariance under positive constraint scaling
   `epsLexConstraint_scale_iff` and `isEpsLexMinOn_scale_iff` (including `10⁻³`), and an explicit
   two-point counterexample with `ε = ![1/10, 0, 0]` showing non-uniqueness and failure of Pareto
   efficiency (`exists_epsLexMinOn_not_isEfficient`).
4. **Mixed-integer district heating lexicographic specialization**: direct binding of
   `IsTriHeatingLexOpt` and `IsEpsLexMinOn` to `HeatingMipParams`, `HeatingMipDecision`,
   `HeatingMipCostWeights`, and `{x | IsRepairedFeasible P x}` via `heatingMipTriObj`,
   `IsHeatingMipLexOpt`, `isHeatingMipLexOpt_iff`, `isHeatingMipLexOpt_obj_eq`, Pareto efficiency
   (`IsHeatingMipLexOpt.isEfficient`, `IsHeatingMipLexOpt.isWeaklyEfficient`), and
   `IsHeatingMipEpsLexOpt` (`isHeatingMipEpsLexOpt_zero_iff`,
   `isHeatingMipEpsLexOpt_scale_ten_neg_three_iff`).
5. **Intended-domain non-degenerate dispatch and MIP witnesses**: explicit three-point dispatch
   schedules and concrete `IsRepairedFeasible` multi-decision MIP schedules establishing global
   `IsHeatingMipLexOpt`, subset uniqueness, `Multiobjective.IsEfficient`, and an `IsEpsLexMinOn`
   non-efficiency counterexample at `ε = ![1/10, 0, 0]` over feasible MIP decisions.

## Main declarations

- `lexPrefixEqSet`, `IsSeqLexMinOn`, `IsLexOrderMinOn`, `isSeqLexMinOn_iff_isLexOrderMinOn`,
  `isSeqLexMinOn_obj_eq`, `IsSeqLexMinOn.isMinOn_zero`, `IsSeqLexMinOn.isEfficient`,
  `IsSeqLexMinOn.isWeaklyEfficient`, `exists_isSeqLexMinOn_of_finite`.
- `triHeatingObj`, `IsTriHeatingLexOpt`, `isTriHeatingLexOpt_iff`,
  `isTriHeatingLexOpt_obj_eq`, `IsTriHeatingLexOpt.isEfficient`,
  `IsTriHeatingLexOpt.not_dominated`.
- `epsLexPrefixSet`, `IsStageOptimalVals`, `IsEpsLexMinOn`, `isEpsLexMinOn_zero_iff`,
  `exists_isEpsLexMinOn_of_finite`, `epsLexConstraint_scale_iff`, `isEpsLexMinOn_scale_iff`,
  `isSeqLexMinOn_scale_iff`, `exists_epsLexMinOn_not_isEfficient`,
  `exists_triHeatingEpsLexOpt_not_isEfficient`.
- `dispatchCost`, `dispatchEmit`, `dispatchChpHeat`, `dispatchWitnessSet`,
  `dispatchWitness_isTriHeatingLexOpt`, `dispatchWitness_obj_unique`,
  `dispatchWitness_isEfficient`, `triHeatingTriple_witness`.
- `heatingMipTriObj`, `heatingMipTriObj_def`, `heatingMipTriObj_zero`, `heatingMipTriObj_one`,
  `heatingMipTriObj_two`, `IsHeatingMipLexOpt`, `isHeatingMipLexOpt_def`,
  `IsHeatingMipLexOpt.feasible`, `isHeatingMipLexOpt_iff`, `isHeatingMipLexOpt_obj_eq`,
  `IsHeatingMipLexOpt.isEfficient`, `IsHeatingMipLexOpt.isWeaklyEfficient`,
  `IsHeatingMipLexOpt.not_dominated`, `IsHeatingMipEpsLexOpt`, `isHeatingMipEpsLexOpt_def`,
  `isHeatingMipEpsLexOpt_iff`, `IsHeatingMipEpsLexOpt.feasible`,
  `isHeatingMipEpsLexOpt_zero_iff`, `isHeatingMipEpsLexOpt_scale_iff`,
  `isHeatingMipEpsLexOpt_scale_ten_neg_three_iff`.
- `mipWitnessParams`, `mipWitnessWeights`, `mipDispatchD0`, `mipDispatchD1`, `mipDispatchD2`,
  `mipDispatchEps`, `mipDispatchSet`, `mipDispatchEpsSet`, `mipDispatch_feasible`,
  `mipDispatch_distinct`, `mipDispatch_obj_values`, `mipDispatchD2_isHeatingMipLexOpt`,
  `mipDispatchD2_isEfficient`, `mipDispatchSet_isTriHeatingLexOpt`,
  `mipDispatchEps_not_isEfficient`.

## Source correspondence

- `main.tex`:
  - Section 4.1 (`\label{mip}`, line 354): tri-objective `(costs, emissions, - CHP heat)` via
    `triHeatingObj`, `IsTriHeatingLexOpt`, `heatingMipTriObj`, and `IsHeatingMipLexOpt` over
    `{x | IsRepairedFeasible P x}`.
  - Section 4.2: sequential constrained lexicographic optimization
    `IsSeqLexMinOn`, equivalence with `IsLexOrderMinOn`, objective uniqueness, Pareto efficiency,
    and specializations `isTriHeatingLexOpt_iff` and `isHeatingMipLexOpt_iff`.
  - Section 5 (`\label{sec:computational}`, line 377): lexicographic constraint tolerance `10⁻¹`
    and `10⁻³` numerical stability scaling (`epsLexPrefixSet`, `IsEpsLexMinOn`,
    `IsHeatingMipEpsLexOpt`, `epsLexConstraint_scale_iff`,
    `isHeatingMipEpsLexOpt_scale_ten_neg_three_iff`, `exists_epsLexMinOn_not_isEfficient`, and
    `mipDispatchEps_not_isEfficient`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02195

open Set

/-! ### General $n$-stage lexicographic minimization -/

section GeneralLexicographic

variable {U : Type*} {n : ℕ}

/-- Feasible subset at lexicographic stage `k : Fin n`, constraining all higher-priority
objectives `j < k` to match the value `J x j`. -/
def lexPrefixEqSet (S : Set U) (J : U → Fin n → ℝ) (x : U) (k : Fin n) : Set U :=
  {u ∈ S | ∀ j : Fin n, j < k → J u j = J x j}

/-- Definitional unfolding of `lexPrefixEqSet`. -/
theorem lexPrefixEqSet_def (S : Set U) (J : U → Fin n → ℝ) (x : U) (k : Fin n) :
    lexPrefixEqSet S J x k = {u ∈ S | ∀ j : Fin n, j < k → J u j = J x j} := rfl

/-- Membership characterization for `lexPrefixEqSet`. -/
@[simp, grind =]
theorem mem_lexPrefixEqSet_iff {S : Set U} {J : U → Fin n → ℝ} {x : U} {k : Fin n} {u : U} :
    u ∈ lexPrefixEqSet S J x k ↔ u ∈ S ∧ ∀ j : Fin n, j < k → J u j = J x j := Iff.rfl

/-- Every lexicographic stage feasible set `lexPrefixEqSet S J x k` is contained in `S`. -/
theorem lexPrefixEqSet_subset (S : Set U) (J : U → Fin n → ℝ) (x : U) (k : Fin n) :
    lexPrefixEqSet S J x k ⊆ S :=
  fun _ hu ↦ hu.1

/-- Any feasible `x ∈ S` lies in `lexPrefixEqSet S J x k` for every stage `k`. -/
theorem self_mem_lexPrefixEqSet {S : Set U} (J : U → Fin n → ℝ) {x : U} (hx : x ∈ S)
    (k : Fin n) : x ∈ lexPrefixEqSet S J x k :=
  ⟨hx, fun _ _ ↦ rfl⟩

/-- At stage `0` (when `0 < n`), `lexPrefixEqSet` coincides with the full feasible set `S`. -/
theorem lexPrefixEqSet_zero_of_pos (S : Set U) (J : U → Fin n → ℝ) (x : U) (hn : 0 < n) :
    lexPrefixEqSet S J x ⟨0, hn⟩ = S := by
  ext u
  simp only [mem_lexPrefixEqSet_iff, and_iff_left_iff_imp]
  intro _ j hj
  exact absurd hj (Nat.not_lt_zero j.val)

/-- At stage `0` (with `[NeZero n]`), `lexPrefixEqSet` coincides with `S`. -/
theorem lexPrefixEqSet_zero [NeZero n] (S : Set U) (J : U → Fin n → ℝ) (x : U) :
    lexPrefixEqSet S J x 0 = S := by
  have h : (0 : Fin n) = ⟨0, NeZero.pos n⟩ := rfl
  rw [h]
  exact lexPrefixEqSet_zero_of_pos S J x (NeZero.pos n)

/-- Higher stages impose more equality constraints, so `lexPrefixEqSet` is antitone in `k`. -/
theorem lexPrefixEqSet_antitone {S : Set U} {J : U → Fin n → ℝ} {x : U} {k₁ k₂ : Fin n}
    (hk : k₁ ≤ k₂) : lexPrefixEqSet S J x k₂ ⊆ lexPrefixEqSet S J x k₁ :=
  fun _ ⟨huS, hu⟩ ↦ ⟨huS, fun j hj ↦ hu j (lt_of_lt_of_le hj hk)⟩

/-- Sequential stage-by-stage lexicographic minimization: `x ∈ S` minimizes `J · k` on
`lexPrefixEqSet S J x k` for every priority stage `k : Fin n`. -/
def IsSeqLexMinOn (S : Set U) (J : U → Fin n → ℝ) (x : U) : Prop :=
  x ∈ S ∧ ∀ k : Fin n, IsMinOn (fun u ↦ J u k) (lexPrefixEqSet S J x k) x

/-- Definitional unfolding of `IsSeqLexMinOn`. -/
theorem isSeqLexMinOn_def (S : Set U) (J : U → Fin n → ℝ) (x : U) :
    IsSeqLexMinOn S J x =
      (x ∈ S ∧ ∀ k : Fin n, IsMinOn (fun u ↦ J u k) (lexPrefixEqSet S J x k) x) := rfl

/-- Logical characterization of `IsSeqLexMinOn`. -/
@[simp, grind =]
theorem isSeqLexMinOn_iff {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsSeqLexMinOn S J x ↔
      x ∈ S ∧ ∀ k : Fin n, IsMinOn (fun u ↦ J u k) (lexPrefixEqSet S J x k) x := Iff.rfl

/-- Feasibility projection for `IsSeqLexMinOn`. -/
theorem IsSeqLexMinOn.mem {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) : x ∈ S := h.1

/-- Stagewise minimization projection for `IsSeqLexMinOn`. -/
theorem IsSeqLexMinOn.isMinOn_stage {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) (k : Fin n) :
    IsMinOn (fun u ↦ J u k) (lexPrefixEqSet S J x k) x := h.2 k

/-- Lexicographic-order minimization on `S`: `x ∈ S` and for every `u ∈ S`, either `J x = J u`
or `J x` is strictly smaller than `J u` at the first differing coordinate. -/
def IsLexOrderMinOn (S : Set U) (J : U → Fin n → ℝ) (x : U) : Prop :=
  x ∈ S ∧ ∀ u ∈ S, J x = J u ∨
    ∃ k : Fin n, J x k < J u k ∧ ∀ j : Fin n, j < k → J x j = J u j

/-- Definitional unfolding of `IsLexOrderMinOn`. -/
theorem isLexOrderMinOn_def (S : Set U) (J : U → Fin n → ℝ) (x : U) :
    IsLexOrderMinOn S J x = (x ∈ S ∧ ∀ u ∈ S, J x = J u ∨
      ∃ k : Fin n, J x k < J u k ∧ ∀ j : Fin n, j < k → J x j = J u j) := rfl

/-- Logical characterization of `IsLexOrderMinOn`. -/
@[simp, grind =]
theorem isLexOrderMinOn_iff {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsLexOrderMinOn S J x ↔ x ∈ S ∧ ∀ u ∈ S, J x = J u ∨
      ∃ k : Fin n, J x k < J u k ∧ ∀ j : Fin n, j < k → J x j = J u j := Iff.rfl

/-- Feasibility projection for `IsLexOrderMinOn`. -/
theorem IsLexOrderMinOn.mem {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsLexOrderMinOn S J x) : x ∈ S := h.1

/-- Bridge between `IsLexOrderMinOn` and minimization in Mathlib's `Lex (Fin n → ℝ)`. -/
theorem isLexOrderMinOn_iff_isMinOn_toLex {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsLexOrderMinOn S J x ↔ x ∈ S ∧ IsMinOn (fun u ↦ toLex (J u)) S x := by
  rw [isLexOrderMinOn_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [le_iff_lt_or_eq]
  constructor
  · rintro (heq | ⟨k, hlt, hprefix⟩)
    · exact Or.inr (toLex_inj.mpr heq)
    · exact Or.inl ⟨k, hprefix, hlt⟩
  · rintro (⟨k, hprefix, hlt⟩ | heq)
    · exact Or.inr ⟨k, hlt, hprefix⟩
    · exact Or.inl (toLex_inj.mp heq)

/-- Equivalence between sequential equality-constrained lexicographic minimization and
lexicographic-order minimization. -/
theorem isSeqLexMinOn_iff_isLexOrderMinOn {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsSeqLexMinOn S J x ↔ IsLexOrderMinOn S J x := by
  classical
  constructor
  · rintro ⟨hxS, hseq⟩
    refine ⟨hxS, fun u huS ↦ ?_⟩
    by_cases heq : J x = J u
    · exact Or.inl heq
    · have hne : ∃ i : Fin n, J x i ≠ J u i := Function.ne_iff.mp heq
      let diff : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ J x i ≠ J u i
      have hdiff : diff.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let k : Fin n := diff.min' hdiff
      have hk_mem : k ∈ diff := Finset.min'_mem diff hdiff
      have hk_ne : J x k ≠ J u k := (Finset.mem_filter.mp hk_mem).2
      have hprefix : ∀ j : Fin n, j < k → J x j = J u j := by
        intro j hjk
        by_contra hne_j
        have hj_mem : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
        exact not_lt_of_ge (Finset.min'_le diff j hj_mem) hjk
      have hu_stage : u ∈ lexPrefixEqSet S J x k :=
        ⟨huS, fun j hj ↦ (hprefix j hj).symm⟩
      have hle : J x k ≤ J u k := hseq k hu_stage
      exact Or.inr ⟨k, lt_of_le_of_ne hle hk_ne, hprefix⟩
  · rintro ⟨hxS, hlex⟩
    refine ⟨hxS, fun k ↦ isMinOn_iff.mpr fun u hu ↦ ?_⟩
    obtain ⟨huS, hprefix⟩ := hu
    rcases hlex u huS with heq | ⟨m, hlt, hm⟩
    · rw [heq]
    · rcases lt_trichotomy m k with hmk | rfl | hkm
      · have heq_m : J u m = J x m := hprefix m hmk
        linarith
      · exact hlt.le
      · rw [hm k hkm]

/-- Direct bridge between sequential lexicographic minimization and `Lex (Fin n → ℝ)`. -/
theorem isSeqLexMinOn_iff_isMinOn_toLex {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsSeqLexMinOn S J x ↔ x ∈ S ∧ IsMinOn (fun u ↦ toLex (J u)) S x :=
  isSeqLexMinOn_iff_isLexOrderMinOn.trans isLexOrderMinOn_iff_isMinOn_toLex

/-- Any two sequential lexicographic minimizers on `(S, J)` attain the exact same objective
vector `J x = J y`. -/
theorem isSeqLexMinOn_obj_eq {S : Set U} {J : U → Fin n → ℝ} {x y : U}
    (hx : IsSeqLexMinOn S J x) (hy : IsSeqLexMinOn S J y) : J x = J y := by
  obtain ⟨hxS, hxmin⟩ := isSeqLexMinOn_iff_isMinOn_toLex.mp hx
  obtain ⟨hyS, hymin⟩ := isSeqLexMinOn_iff_isMinOn_toLex.mp hy
  exact toLex_inj.mp (le_antisymm (hxmin hyS) (hymin hxS))

/-- When `0 < n`, every sequential lexicographic minimizer minimizes the first-priority
objective `J · ⟨0, hn⟩` globally on `S`. -/
theorem IsSeqLexMinOn.isMinOn_zero {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) (hn : 0 < n) :
    IsMinOn (fun u ↦ J u ⟨0, hn⟩) S x := by
  have h0 := h.isMinOn_stage ⟨0, hn⟩
  rwa [lexPrefixEqSet_zero_of_pos S J x hn] at h0

/-- `[NeZero n]` variant of `IsSeqLexMinOn.isMinOn_zero`. -/
theorem IsSeqLexMinOn.isMinOn_zero' [NeZero n] {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) : IsMinOn (fun u ↦ J u 0) S x :=
  h.isMinOn_zero (NeZero.pos n)

/-- Every sequential lexicographic minimizer is Pareto efficient on `(S, J)`. -/
theorem IsSeqLexMinOn.isEfficient {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) : Multiobjective.IsEfficient S J x := by
  obtain ⟨hxS, hlex⟩ := isSeqLexMinOn_iff_isLexOrderMinOn.mp h
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxS, fun u huS hle ↦ ?_⟩
  rcases hlex u huS with heq | ⟨k, hlt, _⟩
  · exact heq.symm
  · exact absurd (hle k) (not_le_of_gt hlt)

/-- When `0 < n`, every sequential lexicographic minimizer is weakly Pareto efficient on
`(S, J)`. -/
theorem IsSeqLexMinOn.isWeaklyEfficient {S : Set U} {J : U → Fin n → ℝ} {x : U}
    (h : IsSeqLexMinOn S J x) (hn : 0 < n) :
    Multiobjective.IsWeaklyEfficient S J x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact h.isEfficient.isWeaklyEfficient

/-- Every nonempty finite feasible set `S` attains a sequential lexicographic minimum. -/
theorem exists_isSeqLexMinOn_of_finite {S : Set U} (J : U → Fin n → ℝ)
    (hfin : S.Finite) (hne : S.Nonempty) : ∃ x, IsSeqLexMinOn S J x := by
  classical
  let T : Finset U := hfin.toFinset
  have hTne : T.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (hfin.mem_toFinset).mpr hu⟩
  obtain ⟨x, hxT, hmin⟩ := Finset.exists_min_image T (fun u ↦ toLex (J u)) hTne
  refine ⟨x, isSeqLexMinOn_iff_isMinOn_toLex.mpr ⟨(hfin.mem_toFinset).mp hxT, fun u huS ↦ ?_⟩⟩
  exact hmin u ((hfin.mem_toFinset).mpr huS)

end GeneralLexicographic

/-! ### Tri-objective district heating specialization -/

section TriHeating

variable {U : Type*}

/-- Tri-objective vector `(cost, emissions, - CHP heat)` from the district heating MIP
formulation, converting maximization of CHP heat production into minimization of `-chpHeat`. -/
def triHeatingObj (cost emit chpHeat : U → ℝ) : U → Fin 3 → ℝ :=
  fun u ↦ ![cost u, emit u, -chpHeat u]

/-- Definitional unfolding of `triHeatingObj`. -/
theorem triHeatingObj_def (cost emit chpHeat : U → ℝ) (u : U) :
    triHeatingObj cost emit chpHeat u = ![cost u, emit u, -chpHeat u] := rfl

/-- Stage-0 evaluation of `triHeatingObj` (`cost`). -/
@[simp, grind =]
theorem triHeatingObj_zero (cost emit chpHeat : U → ℝ) (u : U) :
    triHeatingObj cost emit chpHeat u 0 = cost u := rfl

/-- Stage-1 evaluation of `triHeatingObj` (`emissions`). -/
@[simp, grind =]
theorem triHeatingObj_one (cost emit chpHeat : U → ℝ) (u : U) :
    triHeatingObj cost emit chpHeat u 1 = emit u := rfl

/-- Stage-2 evaluation of `triHeatingObj` (`- chpHeat`). -/
@[simp, grind =]
theorem triHeatingObj_two (cost emit chpHeat : U → ℝ) (u : U) :
    triHeatingObj cost emit chpHeat u 2 = -chpHeat u := rfl

/-- Lexicographic optimality for the tri-objective district heating problem: sequential
minimization of `cost`, `emit`, and `-chpHeat`. -/
def IsTriHeatingLexOpt (S : Set U) (cost emit chpHeat : U → ℝ) (x : U) : Prop :=
  IsSeqLexMinOn S (triHeatingObj cost emit chpHeat) x

/-- Definitional unfolding of `IsTriHeatingLexOpt`. -/
theorem isTriHeatingLexOpt_def (S : Set U) (cost emit chpHeat : U → ℝ) (x : U) :
    IsTriHeatingLexOpt S cost emit chpHeat x =
      IsSeqLexMinOn S (triHeatingObj cost emit chpHeat) x := rfl

private theorem lexPrefixEqSet_triHeating_zero (S : Set U) (cost emit chpHeat : U → ℝ) (x : U) :
    lexPrefixEqSet S (triHeatingObj cost emit chpHeat) x 0 = S :=
  lexPrefixEqSet_zero S (triHeatingObj cost emit chpHeat) x

private theorem lexPrefixEqSet_triHeating_one (S : Set U) (cost emit chpHeat : U → ℝ) (x : U) :
    lexPrefixEqSet S (triHeatingObj cost emit chpHeat) x 1 =
      {u ∈ S | cost u = cost x} := by
  ext u
  simp only [mem_lexPrefixEqSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ ?_⟩
  fin_cases j
  · exact h
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

private theorem lexPrefixEqSet_triHeating_two (S : Set U) (cost emit chpHeat : U → ℝ) (x : U) :
    lexPrefixEqSet S (triHeatingObj cost emit chpHeat) x 2 =
      {u ∈ S | cost u = cost x ∧ emit u = emit x} := by
  ext u
  simp only [mem_lexPrefixEqSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ j hj ↦ ?_⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact absurd hj (by decide)

/-- Explicit three-stage characterization of `IsTriHeatingLexOpt`: `x ∈ S` minimizes `cost`
on `S`, minimizes `emit` among cost-optimal decisions, and maximizes `chpHeat` among
decisions optimal for both `cost` and `emit`. -/
theorem isTriHeatingLexOpt_iff {S : Set U} {cost emit chpHeat : U → ℝ} {x : U} :
    IsTriHeatingLexOpt S cost emit chpHeat x ↔
      x ∈ S ∧ IsMinOn cost S x ∧
        IsMinOn emit {u ∈ S | cost u = cost x} x ∧
        IsMaxOn chpHeat {u ∈ S | cost u = cost x ∧ emit u = emit x} x := by
  constructor
  · rintro ⟨hxS, hseq⟩
    refine ⟨hxS, ?_, ?_, ?_⟩
    · have h0 := hseq 0
      rwa [lexPrefixEqSet_triHeating_zero] at h0
    · have h1 := hseq 1
      rwa [lexPrefixEqSet_triHeating_one] at h1
    · have h2 := hseq 2
      rw [lexPrefixEqSet_triHeating_two] at h2
      simpa [isMinOn_iff, isMaxOn_iff] using h2
  · rintro ⟨hxS, h0, h1, h2⟩
    refine ⟨hxS, fun k ↦ ?_⟩
    fin_cases k <;> dsimp
    · rwa [lexPrefixEqSet_triHeating_zero]
    · rwa [lexPrefixEqSet_triHeating_one]
    · rw [lexPrefixEqSet_triHeating_two]
      simpa [isMinOn_iff, isMaxOn_iff] using h2

/-- Every tri-objective district heating lexicographic optimum determines unique values of
`(cost x, emit x, chpHeat x)`. -/
theorem isTriHeatingLexOpt_obj_eq {S : Set U} {cost emit chpHeat : U → ℝ} {x y : U}
    (hx : IsTriHeatingLexOpt S cost emit chpHeat x)
    (hy : IsTriHeatingLexOpt S cost emit chpHeat y) :
    cost x = cost y ∧ emit x = emit y ∧ chpHeat x = chpHeat y := by
  have hobj : triHeatingObj cost emit chpHeat x = triHeatingObj cost emit chpHeat y :=
    isSeqLexMinOn_obj_eq hx hy
  refine ⟨?_, ?_, ?_⟩
  · simpa using congr_fun hobj 0
  · simpa using congr_fun hobj 1
  · have h2 : -chpHeat x = -chpHeat y := by simpa using congr_fun hobj 2
    exact neg_inj.mp h2

/-- Every tri-objective district heating lexicographic optimum is Pareto efficient for
`triHeatingObj cost emit chpHeat`. -/
theorem IsTriHeatingLexOpt.isEfficient {S : Set U} {cost emit chpHeat : U → ℝ} {x : U}
    (h : IsTriHeatingLexOpt S cost emit chpHeat x) :
    Multiobjective.IsEfficient S (triHeatingObj cost emit chpHeat) x :=
  IsSeqLexMinOn.isEfficient h

/-- Every tri-objective district heating lexicographic optimum is weakly Pareto efficient. -/
theorem IsTriHeatingLexOpt.isWeaklyEfficient {S : Set U} {cost emit chpHeat : U → ℝ} {x : U}
    (h : IsTriHeatingLexOpt S cost emit chpHeat x) :
    Multiobjective.IsWeaklyEfficient S (triHeatingObj cost emit chpHeat) x :=
  IsSeqLexMinOn.isWeaklyEfficient h (by decide)

/-- Direct Pareto non-dominance for `IsTriHeatingLexOpt`: no feasible decision `u ∈ S` can
simultaneously satisfy `cost u ≤ cost x`, `emit u ≤ emit x`, and `chpHeat x ≤ chpHeat u` without
matching all three objective values of `x`. -/
theorem IsTriHeatingLexOpt.not_dominated {S : Set U} {cost emit chpHeat : U → ℝ} {x u : U}
    (h : IsTriHeatingLexOpt S cost emit chpHeat x) (hu : u ∈ S)
    (hcost : cost u ≤ cost x) (hemit : emit u ≤ emit x) (hchp : chpHeat x ≤ chpHeat u) :
    cost u = cost x ∧ emit u = emit x ∧ chpHeat u = chpHeat x := by
  have heff := Multiobjective.isEfficient_iff_eq_of_le.mp h.isEfficient
  have hle : triHeatingObj cost emit chpHeat u ≤ triHeatingObj cost emit chpHeat x := by
    intro i
    fin_cases i
    · exact hcost
    · exact hemit
    · exact neg_le_neg hchp
  have heq := heff.2 u hu hle
  refine ⟨?_, ?_, ?_⟩
  · simpa using congr_fun heq 0
  · simpa using congr_fun heq 1
  · exact neg_inj.mp (by simpa using congr_fun heq 2)

/-- On any nonempty finite feasible set `S`, a tri-objective district heating lexicographic
optimum exists. -/
theorem exists_isTriHeatingLexOpt_of_finite {S : Set U} (cost emit chpHeat : U → ℝ)
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ x, IsTriHeatingLexOpt S cost emit chpHeat x :=
  exists_isSeqLexMinOn_of_finite (triHeatingObj cost emit chpHeat) hfin hne

end TriHeating

/-! ### Tolerance-relaxed lexicographic optimization (`10⁻¹` tolerance and `10⁻³` scaling) -/

section ToleranceRelaxed

variable {U : Type*} {n : ℕ}

/-- Tolerance-relaxed feasible subset at stage `k : Fin n`, enforcing `J u j ≤ val j + ε j`
for all higher-priority stages `j < k`. -/
def epsLexPrefixSet (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ) (k : Fin n) :
    Set U :=
  {u ∈ S | ∀ j : Fin n, j < k → J u j ≤ val j + ε j}

/-- Definitional unfolding of `epsLexPrefixSet`. -/
theorem epsLexPrefixSet_def (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ) (k : Fin n) :
    epsLexPrefixSet S J ε val k = {u ∈ S | ∀ j : Fin n, j < k → J u j ≤ val j + ε j} := rfl

/-- Membership characterization for `epsLexPrefixSet`. -/
@[simp, grind =]
theorem mem_epsLexPrefixSet_iff {S : Set U} {J : U → Fin n → ℝ} {ε val : Fin n → ℝ}
    {k : Fin n} {u : U} :
    u ∈ epsLexPrefixSet S J ε val k ↔ u ∈ S ∧ ∀ j : Fin n, j < k → J u j ≤ val j + ε j :=
  Iff.rfl

/-- Every tolerance-relaxed stage set is contained in `S`. -/
theorem epsLexPrefixSet_subset (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ)
    (k : Fin n) : epsLexPrefixSet S J ε val k ⊆ S :=
  fun _ hu ↦ hu.1

/-- At stage `0` (when `0 < n`), `epsLexPrefixSet` equals `S`. -/
theorem epsLexPrefixSet_zero_of_pos (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ)
    (hn : 0 < n) : epsLexPrefixSet S J ε val ⟨0, hn⟩ = S := by
  ext u
  simp only [mem_epsLexPrefixSet_iff, and_iff_left_iff_imp]
  intro _ j hj
  exact absurd hj (Nat.not_lt_zero j.val)

/-- `epsLexPrefixSet` is antitone in the stage index `k`. -/
theorem epsLexPrefixSet_antitone {S : Set U} {J : U → Fin n → ℝ} {ε val : Fin n → ℝ}
    {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) :
    epsLexPrefixSet S J ε val k₂ ⊆ epsLexPrefixSet S J ε val k₁ :=
  fun _ ⟨huS, hu⟩ ↦ ⟨huS, fun j hj ↦ hu j (lt_of_lt_of_le hj hk)⟩

/-- `val : Fin n → ℝ` is the vector of stagewise optimal values for `(S, J, ε)` if at every
stage `k : Fin n`, `val k` is attained as the minimum of `J · k` on `epsLexPrefixSet S J ε val k`.
-/
def IsStageOptimalVals (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, ∃ w ∈ epsLexPrefixSet S J ε val k,
    IsMinOn (fun u ↦ J u k) (epsLexPrefixSet S J ε val k) w ∧ J w k = val k

/-- Definitional unfolding of `IsStageOptimalVals`. -/
theorem isStageOptimalVals_def (S : Set U) (J : U → Fin n → ℝ) (ε val : Fin n → ℝ) :
    IsStageOptimalVals S J ε val = (∀ k : Fin n, ∃ w ∈ epsLexPrefixSet S J ε val k,
      IsMinOn (fun u ↦ J u k) (epsLexPrefixSet S J ε val k) w ∧ J w k = val k) := rfl

private theorem epsLexPrefixSet_congr_lt {S : Set U} {J : U → Fin n → ℝ} {ε val₁ val₂ : Fin n → ℝ}
    {k : Fin n} (h : ∀ j : Fin n, j < k → val₁ j = val₂ j) :
    epsLexPrefixSet S J ε val₁ k = epsLexPrefixSet S J ε val₂ k := by
  ext u
  simp only [mem_epsLexPrefixSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
  rw [h j hj]

private theorem fin_strong_rec {n : ℕ} {P : Fin n → Prop}
    (h : ∀ k : Fin n, (∀ j : Fin n, j < k → P j) → P k) (k : Fin n) : P k :=
  (wellFounded_lt (α := Fin n)).induction k h

/-- The stagewise optimal-value vector `val` is uniquely determined by `(S, J, ε)`. -/
theorem isStageOptimalVals_unique {S : Set U} {J : U → Fin n → ℝ} {ε val₁ val₂ : Fin n → ℝ}
    (h₁ : IsStageOptimalVals S J ε val₁) (h₂ : IsStageOptimalVals S J ε val₂) :
    val₁ = val₂ := by
  funext k
  refine fin_strong_rec (P := fun k ↦ val₁ k = val₂ k) (fun k ih ↦ ?_) k
  have hset : epsLexPrefixSet S J ε val₁ k = epsLexPrefixSet S J ε val₂ k :=
    epsLexPrefixSet_congr_lt fun j hj ↦ ih j hj
  obtain ⟨w₁, hw₁mem, hw₁min, hw₁val⟩ := h₁ k
  obtain ⟨w₂, hw₂mem, hw₂min, hw₂val⟩ := h₂ k
  rw [hset] at hw₁mem hw₁min
  exact le_antisymm (hw₁val ▸ hw₂val ▸ hw₁min hw₂mem) (hw₁val ▸ hw₂val ▸ hw₂min hw₁mem)

/-- Tolerance-relaxed sequential lexicographic optimality: `x ∈ S` satisfies
`J x k ≤ val k + ε k` for all `k : Fin n`, where `val` is the stagewise optimal-value vector on
`epsLexPrefixSet S J ε val`. -/
def IsEpsLexMinOn (S : Set U) (J : U → Fin n → ℝ) (ε : Fin n → ℝ) (x : U) : Prop :=
  x ∈ S ∧ ∃ val : Fin n → ℝ, IsStageOptimalVals S J ε val ∧ ∀ k : Fin n, J x k ≤ val k + ε k

/-- Definitional unfolding of `IsEpsLexMinOn`. -/
theorem isEpsLexMinOn_def (S : Set U) (J : U → Fin n → ℝ) (ε : Fin n → ℝ) (x : U) :
    IsEpsLexMinOn S J ε x = (x ∈ S ∧ ∃ val : Fin n → ℝ,
      IsStageOptimalVals S J ε val ∧ ∀ k : Fin n, J x k ≤ val k + ε k) := rfl

/-- Logical characterization of `IsEpsLexMinOn`. -/
theorem isEpsLexMinOn_iff {S : Set U} {J : U → Fin n → ℝ} {ε : Fin n → ℝ} {x : U} :
    IsEpsLexMinOn S J ε x ↔
      x ∈ S ∧ ∃ val : Fin n → ℝ, IsStageOptimalVals S J ε val ∧ ∀ k : Fin n, J x k ≤ val k + ε k :=
  Iff.rfl

/-- Feasibility projection for `IsEpsLexMinOn`. -/
theorem IsEpsLexMinOn.mem {S : Set U} {J : U → Fin n → ℝ} {ε : Fin n → ℝ} {x : U}
    (h : IsEpsLexMinOn S J ε x) : x ∈ S := h.1

/-- Any `IsEpsLexMinOn` solution belongs to every tolerance-relaxed stage set
`epsLexPrefixSet S J ε val k` for its stage optimal-value vector `val`. -/
theorem mem_epsLexPrefixSet_of_isStageOptimalVals {S : Set U} {J : U → Fin n → ℝ}
    {ε val : Fin n → ℝ} {x : U} (hxS : x ∈ S) (hbd : ∀ k : Fin n, J x k ≤ val k + ε k)
    (k : Fin n) : x ∈ epsLexPrefixSet S J ε val k :=
  ⟨hxS, fun j _ ↦ hbd j⟩

/-- At any stage `k` whose tolerance vanishes (`ε k = 0`), a tolerance-relaxed optimum attains
the exact stagewise minimum `J x k = val k` on `epsLexPrefixSet S J ε val k`. -/
theorem isMinOn_stage_of_eps_eq_zero {S : Set U} {J : U → Fin n → ℝ} {ε val : Fin n → ℝ} {x : U}
    (hxS : x ∈ S) (hopt : IsStageOptimalVals S J ε val) (hbd : ∀ j : Fin n, J x j ≤ val j + ε j)
    {k : Fin n} (hk : ε k = 0) :
    IsMinOn (fun u ↦ J u k) (epsLexPrefixSet S J ε val k) x ∧ J x k = val k := by
  obtain ⟨w, hwmem, hwmin, hwval⟩ := hopt k
  have hxmem : x ∈ epsLexPrefixSet S J ε val k := ⟨hxS, fun j _ ↦ hbd j⟩
  have hle : val k ≤ J x k := hwval ▸ hwmin hxmem
  have hge : J x k ≤ val k := by simpa [hk] using hbd k
  have heq : J x k = val k := le_antisymm hge hle
  refine ⟨fun u hu ↦ ?_, heq⟩
  simpa [heq, hwval] using hwmin hu

private theorem epsLexPrefixSet_zero_eq_lexPrefixEqSet_of_vals {S : Set U} {J : U → Fin n → ℝ}
    {val : Fin n → ℝ} {x : U} (hxS : x ∈ S)
    (hopt : IsStageOptimalVals S J (fun _ ↦ 0) val)
    (hbd : ∀ k : Fin n, J x k ≤ val k + 0) :
    ∀ k : Fin n,
      epsLexPrefixSet S J (fun _ ↦ 0) val k = lexPrefixEqSet S J x k ∧ J x k = val k := by
  refine fin_strong_rec fun k ih ↦ ?_
  have hset : epsLexPrefixSet S J (fun _ ↦ 0) val k = lexPrefixEqSet S J x k := by
    ext u
    simp only [mem_epsLexPrefixSet_iff, mem_lexPrefixEqSet_iff, add_zero]
    refine and_congr_right fun huS ↦ ⟨fun hu j hjk ↦ ?_, fun hu j hjk ↦ ?_⟩
    · obtain ⟨w, hwmem, hwmin, hwval⟩ := hopt j
      have hu_j : u ∈ epsLexPrefixSet S J (fun _ ↦ 0) val j :=
        ⟨huS, fun i hij ↦ by simpa only [add_zero] using hu i (lt_trans hij hjk)⟩
      have hle_j : val j ≤ J u j := hwval ▸ hwmin hu_j
      have hge_j : J u j ≤ val j := hu j hjk
      rw [le_antisymm hge_j hle_j, (ih j hjk).2]
    · rw [hu j hjk, (ih j hjk).2]
  have hval := (isMinOn_stage_of_eps_eq_zero hxS hopt hbd (k := k) rfl).2
  exact ⟨hset, hval⟩

private theorem lexPrefixEqSet_eq_epsLexPrefixSet_zero_of_seq {S : Set U} {J : U → Fin n → ℝ}
    {x : U} (hseq : IsSeqLexMinOn S J x) :
    ∀ k : Fin n, epsLexPrefixSet S J (fun _ ↦ 0) (J x) k = lexPrefixEqSet S J x k := by
  refine fin_strong_rec fun k ih ↦ ?_
  ext u
  simp only [mem_epsLexPrefixSet_iff, mem_lexPrefixEqSet_iff, add_zero]
  refine and_congr_right fun huS ↦ ⟨fun hu j hjk ↦ ?_, fun hu j hjk ↦ (hu j hjk).le⟩
  have hu_j : u ∈ epsLexPrefixSet S J (fun _ ↦ 0) (J x) j :=
    ⟨huS, fun i hij ↦ by simpa only [add_zero] using hu i (lt_trans hij hjk)⟩
  rw [ih j hjk] at hu_j
  exact le_antisymm (hu j hjk) (hseq.isMinOn_stage j hu_j)

/-- Setting `ε = 0` in `IsEpsLexMinOn` recovers exact sequential lexicographic minimization
`IsSeqLexMinOn`. -/
theorem isEpsLexMinOn_zero_iff {S : Set U} {J : U → Fin n → ℝ} {x : U} :
    IsEpsLexMinOn S J (fun _ ↦ 0) x ↔ IsSeqLexMinOn S J x := by
  constructor
  · rintro ⟨hxS, val, hopt, hbd⟩
    refine ⟨hxS, fun k u hu ↦ ?_⟩
    have hset := (epsLexPrefixSet_zero_eq_lexPrefixEqSet_of_vals hxS hopt hbd k).1
    have hmin := (isMinOn_stage_of_eps_eq_zero hxS hopt hbd (k := k) rfl).1
    rw [← hset] at hu
    exact hmin hu
  · intro hseq
    refine ⟨hseq.mem, J x, fun k ↦ ?_, fun k ↦ by simp⟩
    refine ⟨x, ?_, fun u hu ↦ ?_, rfl⟩
    · rw [lexPrefixEqSet_eq_epsLexPrefixSet_zero_of_seq hseq k]
      exact self_mem_lexPrefixEqSet J hseq.mem k
    · rw [lexPrefixEqSet_eq_epsLexPrefixSet_zero_of_seq hseq k] at hu
      exact hseq.isMinOn_stage k hu

private theorem exists_stagePrefix_of_finite_aux {S : Set U} (J : U → Fin n → ℝ) (ε : Fin n → ℝ)
    (hfin : S.Finite) (hne : S.Nonempty) (hε : ∀ j : Fin n, 0 ≤ ε j) :
    ∀ m : ℕ, (hm : m ≤ n) → ∃ val : Fin n → ℝ,
      (∀ k : Fin n, k.val < m → ∃ w ∈ epsLexPrefixSet S J ε val k,
        IsMinOn (fun u ↦ J u k) (epsLexPrefixSet S J ε val k) w ∧ J w k = val k) ∧
      ∃ z ∈ S, ∀ k : Fin n, k.val < m → J z k ≤ val k + ε k := by
  classical
  intro m hm
  induction m with
  | zero =>
    obtain ⟨z, hz⟩ := hne
    exact ⟨fun _ ↦ 0, fun k hk ↦ absurd hk (Nat.not_lt_zero _),
      z, hz, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨val₀, hopt₀, z₀, hz₀S, hz₀bd⟩ := ih (Nat.le_of_succ_le hm)
    let k₀ : Fin n := ⟨m, hm⟩
    let S_m : Set U := epsLexPrefixSet S J ε val₀ k₀
    have hSm_fin : S_m.Finite := hfin.subset (epsLexPrefixSet_subset S J ε val₀ k₀)
    have hSm_ne : S_m.Nonempty := by
      refine ⟨z₀, hz₀S, fun j hj ↦ ?_⟩
      exact hz₀bd j hj
    let T_m : Finset U := hSm_fin.toFinset
    have hTm_ne : T_m.Nonempty := by
      obtain ⟨u, hu⟩ := hSm_ne
      exact ⟨u, (hSm_fin.mem_toFinset).mpr hu⟩
    obtain ⟨w, hwT, hwmin⟩ := Finset.exists_min_image T_m (fun u ↦ J u k₀) hTm_ne
    have hwS_m : w ∈ S_m := (hSm_fin.mem_toFinset).mp hwT
    let val₁ : Fin n → ℝ := fun j ↦ if j = k₀ then J w k₀ else val₀ j
    have hval₁_lt : ∀ j : Fin n, j < k₀ → val₁ j = val₀ j := by
      intro j hj
      dsimp only [val₁]
      split_ifs with heq
      · exact absurd (heq ▸ hj) (lt_irrefl _)
      · rfl
    have hset_congr : ∀ k : Fin n, k.val ≤ m →
        epsLexPrefixSet S J ε val₁ k = epsLexPrefixSet S J ε val₀ k := by
      intro k hk
      exact epsLexPrefixSet_congr_lt fun j hjk ↦ hval₁_lt j (lt_of_lt_of_le hjk hk)
    refine ⟨val₁, fun k hk ↦ ?_, w, hwS_m.1, fun k hk ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · obtain ⟨w', hw'mem, hw'min, hw'val⟩ := hopt₀ k hlt
        have hset := hset_congr k (Nat.le_of_lt hlt)
        have hk_ne : k ≠ k₀ := Fin.ne_of_val_ne (ne_of_lt hlt)
        refine ⟨w', hset.symm ▸ hw'mem, fun u hu ↦ hw'min (hset ▸ hu), ?_⟩
        dsimp only [val₁]
        split_ifs with hkk
        · exact absurd hkk hk_ne
        · exact hw'val
      · have hk_eq : k = k₀ := Fin.ext heq
        subst hk_eq
        have hset := hset_congr k₀ le_rfl
        refine ⟨w, hset.symm ▸ hwS_m, fun u hu ↦ ?_, ?_⟩
        · rw [hset] at hu
          exact hwmin u ((hSm_fin.mem_toFinset).mpr hu)
        · dsimp only [val₁]
          split_ifs with hkk
          · rfl
          · exact absurd rfl hkk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hk_ne : k ≠ k₀ := Fin.ne_of_val_ne (ne_of_lt hlt)
        dsimp only [val₁]
        split_ifs with hkk
        · exact absurd hkk hk_ne
        · exact hwS_m.2 k hlt
      · have hk_eq : k = k₀ := Fin.ext heq
        subst hk_eq
        dsimp only [val₁]
        split_ifs with hkk
        · exact le_add_of_nonneg_right (hε k₀)
        · exact absurd rfl hkk

/-- Any nonempty finite feasible set `S` attains a tolerance-relaxed lexicographic optimum
whenever `∀ j, 0 ≤ ε j`. -/
theorem exists_isEpsLexMinOn_of_finite {S : Set U} (J : U → Fin n → ℝ) (ε : Fin n → ℝ)
    (hfin : S.Finite) (hne : S.Nonempty) (hε : ∀ j : Fin n, 0 ≤ ε j) :
    ∃ x, IsEpsLexMinOn S J ε x := by
  obtain ⟨val, hopt, x, hxS, hxbd⟩ := exists_stagePrefix_of_finite_aux J ε hfin hne hε n le_rfl
  exact ⟨x, hxS, val, fun k ↦ hopt k k.isLt, fun k ↦ hxbd k k.isLt⟩

/-- Positive scaling invariance of a single tolerance-relaxed lexicographic constraint:
for `0 < c`, `c * J u j ≤ c * (val j + ε j) ↔ J u j ≤ val j + ε j`. -/
theorem epsLexConstraint_scale_iff {c : ℝ} (hc : 0 < c) (lhs val tol : ℝ) :
    c * lhs ≤ c * (val + tol) ↔ lhs ≤ val + tol :=
  mul_le_mul_iff_right₀ hc

/-- Positive coordinatewise rescaling `0 < c j` leaves every `epsLexPrefixSet` unchanged. -/
theorem epsLexPrefixSet_scale (S : Set U) (J : U → Fin n → ℝ) (ε val c : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 < c j) (k : Fin n) :
    epsLexPrefixSet S (fun u j ↦ c j * J u j) (fun j ↦ c j * ε j) (fun j ↦ c j * val j) k =
      epsLexPrefixSet S J ε val k := by
  ext u
  simp only [mem_epsLexPrefixSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [← mul_add, epsLexConstraint_scale_iff (hc j)]

/-- Positive coordinatewise rescaling preserves `IsStageOptimalVals`. -/
theorem isStageOptimalVals_scale_iff {S : Set U} {J : U → Fin n → ℝ} {ε val c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) :
    IsStageOptimalVals S (fun u j ↦ c j * J u j) (fun j ↦ c j * ε j) (fun j ↦ c j * val j) ↔
      IsStageOptimalVals S J ε val := by
  refine forall_congr' fun k ↦ exists_congr fun w ↦ ?_
  rw [epsLexPrefixSet_scale S J ε val c hc k]
  refine and_congr Iff.rfl (and_congr ?_ (mul_right_inj' (hc k).ne'))
  simp only [isMinOn_iff, mul_le_mul_iff_right₀ (hc k)]

/-- Positive coordinatewise rescaling preserves `IsEpsLexMinOn`. -/
theorem isEpsLexMinOn_scale_iff {S : Set U} {J : U → Fin n → ℝ} {ε c : Fin n → ℝ} {x : U}
    (hc : ∀ j : Fin n, 0 < c j) :
    IsEpsLexMinOn S (fun u j ↦ c j * J u j) (fun j ↦ c j * ε j) x ↔ IsEpsLexMinOn S J ε x := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨val', hopt', hbd'⟩
    refine ⟨fun j ↦ val' j / c j, ?_, fun k ↦ ?_⟩
    · have hvaleq : (fun j ↦ c j * (val' j / c j)) = val' :=
        funext fun j ↦ mul_div_cancel₀ (val' j) (hc j).ne'
      rw [← isStageOptimalVals_scale_iff hc, hvaleq]
      exact hopt'
    · rw [← epsLexConstraint_scale_iff (hc k), mul_add,
        mul_div_cancel₀ (val' k) (hc k).ne']
      exact hbd' k
  · rintro ⟨val, hopt, hbd⟩
    refine ⟨fun j ↦ c j * val j, (isStageOptimalVals_scale_iff hc).mpr hopt, fun k ↦ ?_⟩
    rw [← mul_add]
    exact (epsLexConstraint_scale_iff (hc k) (J x k) (val k) (ε k)).mpr (hbd k)

/-- Uniform `10⁻³` constraint scaling invariance of `IsEpsLexMinOn`. -/
theorem isEpsLexMinOn_scale_ten_neg_three_iff {S : Set U} {J : U → Fin n → ℝ} {ε : Fin n → ℝ}
    {x : U} :
    IsEpsLexMinOn S (fun u j ↦ (10 : ℝ) ^ (-3 : ℤ) * J u j)
      (fun j ↦ (10 : ℝ) ^ (-3 : ℤ) * ε j) x ↔ IsEpsLexMinOn S J ε x :=
  isEpsLexMinOn_scale_iff fun _ ↦ by positivity

/-- Positive coordinatewise scaling `0 < c j` preserves exact `IsSeqLexMinOn`. -/
theorem isSeqLexMinOn_scale_iff {S : Set U} {J : U → Fin n → ℝ} {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) {x : U} :
    IsSeqLexMinOn S (fun u j ↦ c j * J u j) x ↔ IsSeqLexMinOn S J x := by
  rw [← isEpsLexMinOn_zero_iff, ← isEpsLexMinOn_zero_iff]
  have hzero : (fun j : Fin n ↦ c j * (0 : ℝ)) = fun _ ↦ 0 := by
    ext j
    simp
  simpa only [hzero] using isEpsLexMinOn_scale_iff hc (ε := fun _ ↦ 0)

/-- Concrete two-point counterexample with `ε = ![1 / 10, 0, 0]` (`10⁻¹` tolerance) where two
feasible solutions with distinct objective vectors are both tolerance-relaxed optima, yet one is
strictly Pareto dominated and thus not Pareto efficient. -/
theorem exists_epsLexMinOn_not_isEfficient :
    ∃ (S : Set (Fin 3 → ℝ)) (J : (Fin 3 → ℝ) → Fin 3 → ℝ) (x y : Fin 3 → ℝ),
      IsEpsLexMinOn S J ![1 / 10, 0, 0] x ∧
        IsEpsLexMinOn S J ![1 / 10, 0, 0] y ∧
        J x ≠ J y ∧
        ¬ Multiobjective.IsEfficient S J y := by
  let x : Fin 3 → ℝ := ![0, 0, 0]
  let y : Fin 3 → ℝ := ![1 / 10, 0, 0]
  let S : Set (Fin 3 → ℝ) := {x, y}
  let ε : Fin 3 → ℝ := ![1 / 10, 0, 0]
  let val : Fin 3 → ℝ := ![0, 0, 0]
  have hopt : IsStageOptimalVals S id ε val := by
    intro k
    refine ⟨x, ⟨Or.inl rfl, fun j _ ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩
    · fin_cases j <;> simp [x, val, ε]
    · rcases hu.1 with rfl | rfl <;> fin_cases k <;> simp [x, y]
    · fin_cases k <;> simp [x, val]
  refine ⟨S, id, x, y, ⟨Or.inl rfl, val, hopt, ?_⟩, ⟨Or.inr rfl, val, hopt, ?_⟩, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [x, val]
  · intro k; fin_cases k <;> simp [y, val]
  · intro heq
    have h0 := congr_fun heq 0
    simp [x, y] at h0
  · intro heff
    refine heff.not_lt (u := x) (Or.inl rfl) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
    · fin_cases i <;> simp [x, y]
    · simp [x, y]

/-- District-heating two-point counterexample with `ε = ![1 / 10, 0, 0]` (`10⁻¹` cost tolerance):
schedules `(5000, 20, 80)` and `(5000 + 1 / 10, 20, 80)` are both tolerance-relaxed optima, yet
their costs differ and the costlier schedule fails Pareto efficiency. -/
theorem exists_triHeatingEpsLexOpt_not_isEfficient :
    ∃ (S : Set (Fin 3 → ℝ)) (cost emit chpHeat : (Fin 3 → ℝ) → ℝ) (x y : Fin 3 → ℝ),
      IsEpsLexMinOn S (triHeatingObj cost emit chpHeat) ![1 / 10, 0, 0] x ∧
        IsEpsLexMinOn S (triHeatingObj cost emit chpHeat) ![1 / 10, 0, 0] y ∧
        cost x ≠ cost y ∧
        ¬ Multiobjective.IsEfficient S (triHeatingObj cost emit chpHeat) y := by
  let x : Fin 3 → ℝ := ![5000, 20, 80]
  let y : Fin 3 → ℝ := ![5000 + 1 / 10, 20, 80]
  let S : Set (Fin 3 → ℝ) := {x, y}
  let cost : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0
  let emit : (Fin 3 → ℝ) → ℝ := fun u ↦ u 1
  let chpHeat : (Fin 3 → ℝ) → ℝ := fun u ↦ u 2
  let J := triHeatingObj cost emit chpHeat
  let ε : Fin 3 → ℝ := ![1 / 10, 0, 0]
  let val : Fin 3 → ℝ := ![5000, 20, -80]
  have hopt : IsStageOptimalVals S J ε val := by
    intro k
    refine ⟨x, ⟨Or.inl rfl, fun j _ ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩
    · fin_cases j <;> simp [J, cost, emit, chpHeat, x, val, ε]
    · rcases hu.1 with rfl | rfl <;> fin_cases k <;>
        simp [J, cost, emit, chpHeat, x, y]
    · fin_cases k <;> simp [J, cost, emit, chpHeat, x, val]
  refine ⟨S, cost, emit, chpHeat, x, y,
    ⟨Or.inl rfl, val, hopt, ?_⟩, ⟨Or.inr rfl, val, hopt, ?_⟩, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [cost, emit, chpHeat, x, val]
  · intro k; fin_cases k <;> simp [cost, emit, chpHeat, y, val]
  · intro heq
    simp only [cost, x, y, Matrix.cons_val_zero] at heq
    linarith
  · intro heff
    refine heff.not_lt (u := x) (Or.inl rfl) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
    · fin_cases i <;> simp [cost, emit, chpHeat, x, y]
    · simp [cost, x, y]

end ToleranceRelaxed

/-! ### Intended-domain non-degenerate dispatch witnesses -/

noncomputable section DispatchWitness

/-- Operational cost (EUR) for a three-technology dispatch vector `(q_chp, q_boiler, q_p2h)` of
thermal outputs (MWh): `50 * q_chp + 50 * q_boiler + 60 * q_p2h`. -/
def dispatchCost (u : Fin 3 → ℝ) : ℝ :=
  50 * u 0 + 50 * u 1 + 60 * u 2

/-- Direct CO₂ emissions (t) for a three-technology dispatch vector `(q_chp, q_boiler, q_p2h)`:
`(1 / 5) * q_chp + (1 / 5) * q_boiler`. -/
def dispatchEmit (u : Fin 3 → ℝ) : ℝ :=
  (1 / 5) * u 0 + (1 / 5) * u 1

/-- CHP thermal output (MWh) for a three-technology dispatch vector `(q_chp, q_boiler, q_p2h)`. -/
def dispatchChpHeat (u : Fin 3 → ℝ) : ℝ :=
  u 0

/-- Concrete three-point feasible dispatch set of heating schedules meeting `100` MWh demand:
pure power-to-heat `![0, 0, 100]`, low-CHP mixed dispatch `![20, 80, 0]`, and high-CHP mixed
dispatch `![80, 20, 0]`. -/
def dispatchWitnessSet : Set (Fin 3 → ℝ) :=
  {![0, 0, 100], ![20, 80, 0], ![80, 20, 0]}

/-- Every schedule in `dispatchWitnessSet` is nonnegative and satisfies the `100` MWh heat
demand balance. -/
theorem dispatchWitness_feasible :
    ∀ u ∈ dispatchWitnessSet, (∀ i : Fin 3, 0 ≤ u i) ∧ u 0 + u 1 + u 2 = 100 := by
  rintro u (rfl | rfl | rfl)
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩

/-- Exact tri-objective evaluations `(cost, emit, chpHeat)` on the three schedules in
`dispatchWitnessSet`: `(6000, 0, 0)`, `(5000, 20, 20)`, and `(5000, 20, 80)`. -/
theorem dispatchWitness_obj_values :
    (dispatchCost ![0, 0, 100] = 6000 ∧ dispatchEmit ![0, 0, 100] = 0 ∧
      dispatchChpHeat ![0, 0, 100] = 0) ∧
    (dispatchCost ![20, 80, 0] = 5000 ∧ dispatchEmit ![20, 80, 0] = 20 ∧
      dispatchChpHeat ![20, 80, 0] = 20) ∧
    (dispatchCost ![80, 20, 0] = 5000 ∧ dispatchEmit ![80, 20, 0] = 20 ∧
      dispatchChpHeat ![80, 20, 0] = 80) := by
  simp only [dispatchCost, dispatchEmit, dispatchChpHeat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- `![80, 20, 0]` is a tri-objective lexicographic optimum on `dispatchWitnessSet`:
`![0, 0, 100]` is eliminated by cost (`6000 > 5000`), and `![20, 80, 0]` is eliminated at stage 2
by CHP heat (`20 < 80`). -/
theorem dispatchWitness_isTriHeatingLexOpt :
    IsTriHeatingLexOpt dispatchWitnessSet dispatchCost dispatchEmit dispatchChpHeat
      ![80, 20, 0] := by
  rw [isTriHeatingLexOpt_iff, isMinOn_iff, isMinOn_iff, isMaxOn_iff]
  refine ⟨Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
  · rintro u (rfl | rfl | rfl) <;>
      simp only [dispatchCost, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  · rintro u ⟨rfl | rfl | rfl, hcost⟩ <;>
      simp only [dispatchCost, dispatchEmit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hcost ⊢ <;>
      linarith
  · rintro u ⟨rfl | rfl | rfl, hcost, hemit⟩ <;>
      simp only [dispatchChpHeat, Matrix.cons_val_zero] <;>
      norm_num

/-- Uniqueness of objective values (and of the optimal schedule itself) on `dispatchWitnessSet`. -/
theorem dispatchWitness_obj_unique {y : Fin 3 → ℝ}
    (hy : IsTriHeatingLexOpt dispatchWitnessSet dispatchCost dispatchEmit dispatchChpHeat y) :
    dispatchCost y = 5000 ∧ dispatchEmit y = 20 ∧ dispatchChpHeat y = 80 ∧
      y = ![80, 20, 0] := by
  obtain ⟨hc, he, hchp⟩ := isTriHeatingLexOpt_obj_eq hy dispatchWitness_isTriHeatingLexOpt
  obtain ⟨_, _, h3, h4, h5⟩ := dispatchWitness_obj_values
  rw [h3] at hc
  rw [h4] at he
  rw [h5] at hchp
  refine ⟨hc, he, hchp, ?_⟩
  rcases hy.mem with rfl | rfl | rfl
  · simp only [dispatchCost, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    linarith
  · simp only [dispatchChpHeat, Matrix.cons_val_zero] at hchp
    linarith
  · rfl

/-- `![80, 20, 0]` is Pareto efficient for `triHeatingObj` on `dispatchWitnessSet`. -/
theorem dispatchWitness_isEfficient :
    Multiobjective.IsEfficient dispatchWitnessSet
      (triHeatingObj dispatchCost dispatchEmit dispatchChpHeat) ![80, 20, 0] :=
  dispatchWitness_isTriHeatingLexOpt.isEfficient

/-- Second concrete three-point witness on `(cost, emit, chpHeat)` triples exercising stages 0
and 1 nontrivially: `(5400, 10, 95)` loses on cost (`5400 > 5000`), `(5000, 22, 90)` ties cost
and loses on emissions (`22 > 18`), and `(5000, 18, 80)` is uniquely optimal and Pareto efficient.
-/
theorem triHeatingTriple_witness :
    let S : Set (ℝ × ℝ × ℝ) := {(5400, 10, 95), (5000, 22, 90), (5000, 18, 80)}
    let cost : ℝ × ℝ × ℝ → ℝ := fun u ↦ u.1
    let emit : ℝ × ℝ × ℝ → ℝ := fun u ↦ u.2.1
    let chpHeat : ℝ × ℝ × ℝ → ℝ := fun u ↦ u.2.2
    IsTriHeatingLexOpt S cost emit chpHeat (5000, 18, 80) ∧
      (∀ y, IsTriHeatingLexOpt S cost emit chpHeat y → y = (5000, 18, 80)) ∧
      Multiobjective.IsEfficient S (triHeatingObj cost emit chpHeat) (5000, 18, 80) := by
  intro S cost emit chpHeat
  have hopt : IsTriHeatingLexOpt S cost emit chpHeat (5000, 18, 80) := by
    rw [isTriHeatingLexOpt_iff, isMinOn_iff, isMinOn_iff, isMaxOn_iff]
    refine ⟨Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
    · rintro u (rfl | rfl | rfl) <;> dsimp only [cost] <;> norm_num
    · rintro u ⟨rfl | rfl | rfl, hc⟩ <;> dsimp only [cost, emit] at hc ⊢ <;> linarith
    · rintro u ⟨rfl | rfl | rfl, hc, he⟩ <;> dsimp only [cost, emit, chpHeat] at hc he ⊢ <;>
        linarith
  refine ⟨hopt, fun y hy ↦ ?_, hopt.isEfficient⟩
  obtain ⟨hc, he, hchp⟩ := isTriHeatingLexOpt_obj_eq hy hopt
  exact Prod.ext hc (Prod.ext he hchp)

end DispatchWitness

/-! ### Mixed-integer district heating lexicographic optimization -/

section MipLexicographic

variable {I K R : Type*} {T : ℕ}

/-- Tri-objective vector `(operationalCost W d, totalEmissions W d, -chpHeat W d)` for a
district heating MIP decision `d`. -/
def heatingMipTriObj [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) : Fin 3 → ℝ :=
  triHeatingObj (operationalCost W) (totalEmissions W) (chpHeat W) d

/-- Definitional unfolding of `heatingMipTriObj`. -/
theorem heatingMipTriObj_def [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    heatingMipTriObj W d =
      triHeatingObj (operationalCost W) (totalEmissions W) (chpHeat W) d := rfl

/-- Stage-0 evaluation of `heatingMipTriObj` (`operationalCost`). -/
@[simp, grind =]
lemma heatingMipTriObj_zero [Fintype I] [Fintype R] (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) : heatingMipTriObj W d 0 = operationalCost W d := rfl

/-- Stage-1 evaluation of `heatingMipTriObj` (`totalEmissions`). -/
@[simp, grind =]
lemma heatingMipTriObj_one [Fintype I] [Fintype R] (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) : heatingMipTriObj W d 1 = totalEmissions W d := rfl

/-- Stage-2 evaluation of `heatingMipTriObj` (`negChpHeat`). -/
@[simp, grind =]
lemma heatingMipTriObj_two [Fintype I] [Fintype R] (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) : heatingMipTriObj W d 2 = negChpHeat W d := by
  rw [heatingMipTriObj_def, triHeatingObj_two, negChpHeat_eq_neg_chpHeat]

/-- Tri-objective lexicographic optimality for a district heating MIP decision `d` over the
repaired-feasible set `{x | IsRepairedFeasible P x}`. -/
def IsHeatingMipLexOpt [Fintype I] [Fintype K] [Fintype R]
    (P : HeatingMipParams I K R T) (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  IsTriHeatingLexOpt {x | IsRepairedFeasible P x}
    (operationalCost W) (totalEmissions W) (chpHeat W) d

/-- Definitional unfolding of `IsHeatingMipLexOpt`. -/
theorem isHeatingMipLexOpt_def [Fintype I] [Fintype K] [Fintype R]
    (P : HeatingMipParams I K R T) (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) :
    IsHeatingMipLexOpt P W d = IsTriHeatingLexOpt {x | IsRepairedFeasible P x}
      (operationalCost W) (totalEmissions W) (chpHeat W) d := rfl

/-- Feasibility projection for `IsHeatingMipLexOpt`. -/
theorem IsHeatingMipLexOpt.feasible [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d : HeatingMipDecision I K R T} (h : IsHeatingMipLexOpt P W d) :
    IsRepairedFeasible P d := h.mem

/-- Explicit stage-by-stage characterization of `IsHeatingMipLexOpt` over
`{x | IsRepairedFeasible P x}`: minimizing `operationalCost W`, minimizing `totalEmissions W`
among cost-optimal feasible decisions, and maximizing `chpHeat W` among cost- and
emission-optimal feasible decisions. -/
theorem isHeatingMipLexOpt_iff [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d : HeatingMipDecision I K R T} :
    IsHeatingMipLexOpt P W d ↔
      IsRepairedFeasible P d ∧ IsMinOn (operationalCost W) {x | IsRepairedFeasible P x} d ∧
        IsMinOn (totalEmissions W)
          {x | IsRepairedFeasible P x ∧ operationalCost W x = operationalCost W d} d ∧
        IsMaxOn (chpHeat W)
          {x | IsRepairedFeasible P x ∧ operationalCost W x = operationalCost W d ∧
            totalEmissions W x = totalEmissions W d} d := by
  rw [isHeatingMipLexOpt_def, isTriHeatingLexOpt_iff]; rfl

/-- Any two `IsHeatingMipLexOpt P W` solutions attain identical `operationalCost`,
`totalEmissions`, `chpHeat`, and `negChpHeat`. -/
theorem isHeatingMipLexOpt_obj_eq [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d₁ d₂ : HeatingMipDecision I K R T}
    (h₁ : IsHeatingMipLexOpt P W d₁) (h₂ : IsHeatingMipLexOpt P W d₂) :
    operationalCost W d₁ = operationalCost W d₂ ∧
      totalEmissions W d₁ = totalEmissions W d₂ ∧
      chpHeat W d₁ = chpHeat W d₂ ∧ negChpHeat W d₁ = negChpHeat W d₂ := by
  obtain ⟨hc, he, hchp⟩ := isTriHeatingLexOpt_obj_eq h₁ h₂
  exact ⟨hc, he, hchp, by simp only [negChpHeat_eq_neg_chpHeat, hchp]⟩

/-- Every `IsHeatingMipLexOpt` solution is Pareto efficient for `heatingMipTriObj W` over
`{x | IsRepairedFeasible P x}`. -/
theorem IsHeatingMipLexOpt.isEfficient [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d : HeatingMipDecision I K R T} (h : IsHeatingMipLexOpt P W d) :
    Multiobjective.IsEfficient {x | IsRepairedFeasible P x} (heatingMipTriObj W) d :=
  IsTriHeatingLexOpt.isEfficient h

/-- Every `IsHeatingMipLexOpt` solution is weakly Pareto efficient for `heatingMipTriObj W` over
`{x | IsRepairedFeasible P x}`. -/
theorem IsHeatingMipLexOpt.isWeaklyEfficient [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d : HeatingMipDecision I K R T} (h : IsHeatingMipLexOpt P W d) :
    Multiobjective.IsWeaklyEfficient {x | IsRepairedFeasible P x} (heatingMipTriObj W) d :=
  IsTriHeatingLexOpt.isWeaklyEfficient h

/-- Direct Pareto non-dominance for `IsHeatingMipLexOpt`. -/
theorem IsHeatingMipLexOpt.not_dominated [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d x : HeatingMipDecision I K R T} (h : IsHeatingMipLexOpt P W d)
    (hx : IsRepairedFeasible P x) (hcost : operationalCost W x ≤ operationalCost W d)
    (hemit : totalEmissions W x ≤ totalEmissions W d) (hchp : chpHeat W d ≤ chpHeat W x) :
    operationalCost W x = operationalCost W d ∧
      totalEmissions W x = totalEmissions W d ∧ chpHeat W x = chpHeat W d :=
  IsTriHeatingLexOpt.not_dominated h hx hcost hemit hchp

/-- Tolerance-relaxed sequential lexicographic optimality for the district heating MIP under
objective `heatingMipTriObj W` and tolerance vector `ε : Fin 3 → ℝ`. -/
def IsHeatingMipEpsLexOpt [Fintype I] [Fintype K] [Fintype R]
    (P : HeatingMipParams I K R T) (W : HeatingMipCostWeights I R T)
    (ε : Fin 3 → ℝ) (d : HeatingMipDecision I K R T) : Prop :=
  IsEpsLexMinOn {x | IsRepairedFeasible P x} (heatingMipTriObj W) ε d

/-- Definitional unfolding of `IsHeatingMipEpsLexOpt`. -/
theorem isHeatingMipEpsLexOpt_def [Fintype I] [Fintype K] [Fintype R]
    (P : HeatingMipParams I K R T) (W : HeatingMipCostWeights I R T)
    (ε : Fin 3 → ℝ) (d : HeatingMipDecision I K R T) :
    IsHeatingMipEpsLexOpt P W ε d =
      IsEpsLexMinOn {x | IsRepairedFeasible P x} (heatingMipTriObj W) ε d := rfl

/-- Logical characterization of `IsHeatingMipEpsLexOpt`. -/
theorem isHeatingMipEpsLexOpt_iff [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {ε : Fin 3 → ℝ} {d : HeatingMipDecision I K R T} :
    IsHeatingMipEpsLexOpt P W ε d ↔
      IsRepairedFeasible P d ∧ ∃ val : Fin 3 → ℝ,
        IsStageOptimalVals {x | IsRepairedFeasible P x} (heatingMipTriObj W) ε val ∧
          ∀ k : Fin 3, heatingMipTriObj W d k ≤ val k + ε k := Iff.rfl

/-- Feasibility projection for `IsHeatingMipEpsLexOpt`. -/
theorem IsHeatingMipEpsLexOpt.feasible [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {ε : Fin 3 → ℝ} {d : HeatingMipDecision I K R T} (h : IsHeatingMipEpsLexOpt P W ε d) :
    IsRepairedFeasible P d := h.mem

/-- Setting `ε = 0` in `IsHeatingMipEpsLexOpt` recovers exact `IsHeatingMipLexOpt`. -/
theorem isHeatingMipEpsLexOpt_zero_iff [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {d : HeatingMipDecision I K R T} :
    IsHeatingMipEpsLexOpt P W (fun _ ↦ 0) d ↔ IsHeatingMipLexOpt P W d := by
  rw [isHeatingMipEpsLexOpt_def, isEpsLexMinOn_zero_iff]; rfl

/-- Positive coordinatewise rescaling preserves `IsHeatingMipEpsLexOpt`. -/
theorem isHeatingMipEpsLexOpt_scale_iff [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {ε c : Fin 3 → ℝ} (hc : ∀ j : Fin 3, 0 < c j) {d : HeatingMipDecision I K R T} :
    IsEpsLexMinOn {x | IsRepairedFeasible P x}
      (fun x j ↦ c j * heatingMipTriObj W x j) (fun j ↦ c j * ε j) d ↔
      IsHeatingMipEpsLexOpt P W ε d :=
  isEpsLexMinOn_scale_iff hc

/-- Uniform `10⁻³` constraint scaling preserves `IsHeatingMipEpsLexOpt`. -/
theorem isHeatingMipEpsLexOpt_scale_ten_neg_three_iff [Fintype I] [Fintype K] [Fintype R]
    {P : HeatingMipParams I K R T} {W : HeatingMipCostWeights I R T}
    {ε : Fin 3 → ℝ} {d : HeatingMipDecision I K R T} :
    IsEpsLexMinOn {x | IsRepairedFeasible P x}
      (fun x j ↦ (10 : ℝ) ^ (-3 : ℤ) * heatingMipTriObj W x j)
      (fun j ↦ (10 : ℝ) ^ (-3 : ℤ) * ε j) d ↔ IsHeatingMipEpsLexOpt P W ε d :=
  isEpsLexMinOn_scale_ten_neg_three_iff

end MipLexicographic

/-! ### Repaired-feasible MIP lexicographic and tolerance-relaxation witnesses -/

noncomputable section MipLexWitness

/-- Concrete two-unit, two-resource, two-period MIP instance with fuel (`r = 0`), heat (`r = 1`),
linear heat conversion (`0.8` from fuel, `4` from heat), and positive heat demand (`6`) at `t = 1`.
-/
def mipWitnessParams : HeatingMipParams (Fin 2) Empty (Fin 2) 2 where
  demand | 1, 1 => 6 | _, _ => 0
  convMap _ _ r₁ r₂ := linearConversion <| match r₁, r₂ with
    | 0, 1 => 0.8 | 1, 1 => 4 | _, _ => 0
  minUpWindow _ t := forwardWindow 2 1 t
  minDownWindow _ t := strictPastWindow 2 1 t
  rampUp _ := 50; rampDown _ := 50
  lossCoeff _ k := k.elim; loadCoeff _ k := k.elim; unloadCoeff _ k := k.elim
  qMin := 0; qMax := 50

/-- Tri-objective weights for `mipWitnessParams`: CHP unit `{0}`, heat resource `1`, fuel price
`4`, direct heat price `10`, zero start-up cost, and CO₂ emission cost `2` per unit fuel. -/
def mipWitnessWeights : HeatingMipCostWeights (Fin 2) (Fin 2) 2 where
  purchasePrice | 0, _ => 4 | 1, _ => 10
  salePrice _ _ := 0; startUpCost _ := 0
  emissionFactor | 0 => 0.2 | 1 => 0
  emissionPrice _ := 10; chpUnits := {0}; heatResource := 1

/-- Single-unit MIP dispatch activating unit `i₀` at `t = 1` (`z i₀ 1 = 1`, `s i₀ 1 = 1`) to meet
the `6` MWh net heat demand (`8` MWh output minus `2` MWh self-input) from `10` units of fuel. -/
def mipUnitDispatch (i₀ : Fin 2) : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 where
  z i t := if i = i₀ ∧ t = 1 then 1 else 0
  s i t := if i = i₀ ∧ t = 1 then 1 else 0
  xIn i r t := if i = i₀ ∧ t = 1 then (if r = 0 then 10 else 2) else 0
  xOut i r t := if i = i₀ ∧ r = 1 ∧ t = 1 then 8 else 0
  kIn k := k.elim; kOut k := k.elim; h k := k.elim
  p | 0, 1 => 10 | _, _ => 0
  e _ _ := 0

/-- Feasible MIP dispatch meeting `t = 1` heat demand via direct heat purchase (`p 1 1 = 6`). -/
def mipDispatchD0 : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 where
  z _ _ := 0; s _ _ := 0; xIn _ _ _ := 0; xOut _ _ _ := 0
  kIn k := k.elim; kOut k := k.elim; h k := k.elim
  p | 1, 1 => 6 | _, _ => 0
  e _ _ := 0

/-- Feasible MIP dispatch using non-CHP unit `1` (`mipUnitDispatch 1`), tying cost and emissions
with `mipDispatchD2` but yielding zero CHP heat. -/
def mipDispatchD1 : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 := mipUnitDispatch 1

/-- Feasible MIP dispatch using CHP unit `0` (`mipUnitDispatch 0`), maximizing CHP heat at minimal
cost and emissions. -/
def mipDispatchD2 : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 := mipUnitDispatch 0

/-- Feasible MIP dispatch matching `mipDispatchD2` except for buying and immediately selling an
extra `1 / 40` unit of fuel at `t = 1`, raising cost by `1 / 10`. -/
def mipDispatchEps : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 :=
  { mipDispatchD2 with
    p := fun r t ↦ if r = 0 ∧ t = 1 then 10 + 1 / 40 else 0
    e := fun r t ↦ if r = 0 ∧ t = 1 then 1 / 40 else 0 }

/-- Three-decision repaired-feasible MIP candidate set `{d₀, d₁, d₂}`. -/
def mipDispatchSet : Set (HeatingMipDecision (Fin 2) Empty (Fin 2) 2) :=
  {x | IsRepairedFeasible mipWitnessParams x ∧
    (x = mipDispatchD0 ∨ x = mipDispatchD1 ∨ x = mipDispatchD2)}

/-- Two-decision repaired-feasible MIP candidate set `{d₂, d_eps}` for `10⁻¹` tolerance relaxation.
-/
def mipDispatchEpsSet : Set (HeatingMipDecision (Fin 2) Empty (Fin 2) 2) :=
  {x | IsRepairedFeasible mipWitnessParams x ∧ (x = mipDispatchD2 ∨ x = mipDispatchEps)}

private theorem mipUnitDispatch_feasible (i₀ : Fin 2) :
    IsRepairedFeasible mipWitnessParams (mipUnitDispatch i₀) := by
  have hdn0 : strictPastWindow 2 1 (0 : Fin 2) = ∅ := by ext τ; fin_cases τ <;> simp
  have hdn1 : strictPastWindow 2 1 (1 : Fin 2) = {0} := by ext τ; fin_cases τ <;> simp
  fin_cases i₀
  all_goals
    refine ⟨fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [mipUnitDispatch],
      ⟨fun i r t ↦ by fin_cases i <;> fin_cases r <;> fin_cases t <;> simp [mipUnitDispatch],
        fun k ↦ k.elim, fun r t ↦ by fin_cases r <;> fin_cases t <;> simp [mipUnitDispatch]⟩,
      (fun r t ↦ by
        fin_cases r <;> fin_cases t <;> simp [mipWitnessParams, mipUnitDispatch]; norm_num),
      fun i t r₁ r₂ ↦ by fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases t <;>
        simp [mipWitnessParams, mipUnitDispatch] <;> norm_num,
      ⟨fun i _ ↦ by fin_cases i <;> simp [mipUnitDispatch],
        fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [mipUnitDispatch], fun i k hk ↦ ?_⟩,
      fun i t ↦ by fin_cases i <;> fin_cases t <;>
        simp [mipWitnessParams, mipUnitDispatch, hdn0, hdn1],
      fun i r t ht ↦ ?_, fun k ↦ k.elim,
      ⟨fun k ↦ k.elim, fun i r t ↦ by fin_cases i <;> fin_cases r <;> fin_cases t <;>
          simp [mipWitnessParams, mipUnitDispatch] <;> norm_num,
        (fun r t ↦ by
          fin_cases r <;> fin_cases t <;> simp [mipWitnessParams, mipUnitDispatch]; norm_num)⟩⟩
    · obtain rfl : k = 0 := by omega
      fin_cases i <;> simp [mipUnitDispatch]
    · fin_cases t
      · fin_cases i <;> fin_cases r <;> simp [mipWitnessParams, mipUnitDispatch]; norm_num
      · simp at ht

private theorem mipDispatchD0_feasible : IsRepairedFeasible mipWitnessParams mipDispatchD0 := by
  have hdn0 : strictPastWindow 2 1 (0 : Fin 2) = ∅ := by ext τ; fin_cases τ <;> simp
  have hdn1 : strictPastWindow 2 1 (1 : Fin 2) = {0} := by ext τ; fin_cases τ <;> simp
  refine ⟨fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [mipDispatchD0],
    ⟨fun i r t ↦ by fin_cases i <;> fin_cases r <;> fin_cases t <;> simp [mipDispatchD0],
      fun k ↦ k.elim, fun r t ↦ by fin_cases r <;> fin_cases t <;> simp [mipDispatchD0]⟩,
    fun r t ↦ by fin_cases r <;> fin_cases t <;> simp [mipWitnessParams, mipDispatchD0],
    fun i t r₁ r₂ ↦ by fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases t <;>
      simp [mipWitnessParams, mipDispatchD0],
    ⟨fun i _ ↦ by fin_cases i <;> simp [mipDispatchD0],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [mipDispatchD0], fun i k hk ↦ ?_⟩,
    fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [mipWitnessParams, mipDispatchD0, hdn0, hdn1],
    fun i r t ht ↦ ?_, fun k ↦ k.elim,
    ⟨fun k ↦ k.elim, fun i r t ↦ by fin_cases i <;> fin_cases r <;> fin_cases t <;>
        simp [mipWitnessParams, mipDispatchD0],
      (fun r t ↦ by
        fin_cases r <;> fin_cases t <;> simp [mipWitnessParams, mipDispatchD0]; norm_num)⟩⟩
  · obtain rfl : k = 0 := by omega
    fin_cases i <;> simp [mipDispatchD0]
  · fin_cases t
    · fin_cases i <;> fin_cases r <;> simp [mipWitnessParams, mipDispatchD0]
    · simp at ht

private theorem mipDispatchEps_feasible : IsRepairedFeasible mipWitnessParams mipDispatchEps := by
  rcases mipUnitDispatch_feasible 0 with ⟨hbin, hfl, _, hconv, hact, hmud, hramp, hst, hcap⟩
  refine ⟨hbin, ⟨hfl.1, hfl.2.1, fun r t ↦ ?_⟩, fun r t ↦ ?_, hconv, hact, hmud, hramp, hst,
    ⟨hcap.1, hcap.2.1, fun r t ↦ ?_⟩⟩
  · fin_cases r <;> fin_cases t <;> simp [mipDispatchEps]; norm_num
  · fin_cases r <;> fin_cases t <;>
      simp [mipWitnessParams, mipDispatchEps, mipDispatchD2, mipUnitDispatch]; norm_num
  · fin_cases r <;> fin_cases t <;> simp [mipWitnessParams, mipDispatchEps]; norm_num

/-- All four concrete MIP dispatch decisions `d₀, d₁, d₂, d_eps` satisfy `IsRepairedFeasible`. -/
theorem mipDispatch_feasible :
    IsRepairedFeasible mipWitnessParams mipDispatchD0 ∧
      IsRepairedFeasible mipWitnessParams mipDispatchD1 ∧
      IsRepairedFeasible mipWitnessParams mipDispatchD2 ∧
      IsRepairedFeasible mipWitnessParams mipDispatchEps :=
  ⟨mipDispatchD0_feasible, mipUnitDispatch_feasible 1,
    mipUnitDispatch_feasible 0, mipDispatchEps_feasible⟩

/-- Exact tri-objective evaluations `(operationalCost, totalEmissions, chpHeat)` on `d₀, d₁, d₂`,
and `d_eps`: `(60, 0, 0)`, `(40, 20, 0)`, `(40, 20, 8)`, and `(40 + 1 / 10, 20, 8)`. -/
theorem mipDispatch_obj_values :
    (operationalCost mipWitnessWeights mipDispatchD0 = 60 ∧
      totalEmissions mipWitnessWeights mipDispatchD0 = 0 ∧
      chpHeat mipWitnessWeights mipDispatchD0 = 0) ∧
    (operationalCost mipWitnessWeights mipDispatchD1 = 40 ∧
      totalEmissions mipWitnessWeights mipDispatchD1 = 20 ∧
      chpHeat mipWitnessWeights mipDispatchD1 = 0) ∧
    (operationalCost mipWitnessWeights mipDispatchD2 = 40 ∧
      totalEmissions mipWitnessWeights mipDispatchD2 = 20 ∧
      chpHeat mipWitnessWeights mipDispatchD2 = 8) ∧
    (operationalCost mipWitnessWeights mipDispatchEps = 40 + 1 / 10 ∧
      totalEmissions mipWitnessWeights mipDispatchEps = 20 ∧
      chpHeat mipWitnessWeights mipDispatchEps = 8) := by
  simp only [operationalCost_def, totalEmissions_def, chpHeat_def, emissionCost_apply,
    Finset.sum_singleton, Fin.sum_univ_two, Fin.isValue, mipWitnessWeights, mipDispatchD0,
    mipDispatchD1, mipDispatchD2, mipDispatchEps, mipUnitDispatch]
  norm_num

/-- Pairwise distinctness of the four feasible MIP dispatch schedules `d₀, d₁, d₂, d_eps`. -/
theorem mipDispatch_distinct :
    mipDispatchD0 ≠ mipDispatchD1 ∧ mipDispatchD0 ≠ mipDispatchD2 ∧
      mipDispatchD1 ≠ mipDispatchD2 ∧ mipDispatchD2 ≠ mipDispatchEps := by
  obtain ⟨⟨hc0, _, _⟩, ⟨_, _, hchp1⟩, ⟨hc2, _, hchp2⟩, ⟨hce, _, _⟩⟩ := mipDispatch_obj_values
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    first | (rw [h] at hc0; linarith) | (rw [h] at hchp1; linarith) | (rw [h] at hc2; linarith)

private theorem mipWitness_flow_identities {x : HeatingMipDecision (Fin 2) Empty (Fin 2) 2}
    (hx : IsRepairedFeasible mipWitnessParams x) :
    (∀ i t, x.xOut i 0 t = 0 ∧ x.xOut i 1 t = 4 * x.xIn i 1 t ∧ x.xIn i 0 t = 5 * x.xIn i 1 t) ∧
      (∀ t, x.p 0 t = 5 * (x.xIn 0 1 t + x.xIn 1 1 t) + x.e 0 t) ∧
      3 * (x.xIn 0 1 1 + x.xIn 1 1 1) + x.p 1 1 = 6 + x.e 1 1 := by
  have hbal := hx.2.2.1; have hconv := hx.2.2.2.1
  have hrel : ∀ i t, x.xOut i 0 t = 0 ∧ x.xOut i 1 t = 4 * x.xIn i 1 t ∧
      x.xIn i 0 t = 5 * x.xIn i 1 t := fun i t ↦ by
    have h00 := hconv i t 0 0; have h01 := hconv i t 0 1; have h11 := hconv i t 1 1
    simp only [mipWitnessParams, linearConversion_apply, zero_mul] at h00 h01 h11
    exact ⟨h00, h11, by linarith⟩
  refine ⟨hrel, fun t ↦ ?_, ?_⟩
  · have hb := hbal 0 t
    simp only [Fin.sum_univ_two, Fin.isValue, Fintype.sum_empty, add_zero, mipWitnessParams] at hb
    rw [(hrel 0 t).1, (hrel 1 t).1, (hrel 0 t).2.2, (hrel 1 t).2.2] at hb; linarith
  · have hb := hbal 1 1
    simp only [Fin.sum_univ_two, Fin.isValue, Fintype.sum_empty, add_zero, mipWitnessParams] at hb
    rw [(hrel 0 1).2.1, (hrel 1 1).2.1] at hb; linarith

private theorem mipWitness_cost_analysis {x : HeatingMipDecision (Fin 2) Empty (Fin 2) 2}
    (hx : IsRepairedFeasible mipWitnessParams x) :
    40 ≤ operationalCost mipWitnessWeights x ∧ (operationalCost mipWitnessWeights x = 40 →
      x.xIn 0 1 0 = 0 ∧ x.xIn 1 1 0 = 0 ∧ x.xIn 0 1 1 + x.xIn 1 1 1 = 2) := by
  obtain ⟨_, hp0, hb11⟩ := mipWitness_flow_identities hx
  have hcost : operationalCost mipWitnessWeights x =
      40 + 20 * (x.xIn 0 1 0 + x.xIn 1 1 0) + 4 * x.e 0 0 + 10 * x.p 1 0 +
        4 * x.e 0 1 + (20 / 3) * x.e 1 1 + (10 / 3) * x.p 1 1 := by
    simp only [operationalCost_def, Fin.sum_univ_two, Fin.isValue, mipWitnessWeights]
    rw [hp0 0, hp0 1]; linarith
  have hfl := hx.2.1
  have h1 := (hfl.1 0 1 0).1; have h2 := (hfl.1 1 1 0).1; have h3 := (hfl.2.2 0 0).2
  have h4 := (hfl.2.2 1 0).1; have h5 := (hfl.2.2 0 1).2; have h6 := (hfl.2.2 1 1).2
  have h7 := (hfl.2.2 1 1).1
  exact ⟨by linarith, fun hc ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- `mipDispatchD2` is globally lexicographically optimal (`IsHeatingMipLexOpt`) over the full
repaired-feasible MIP decision set `{x | IsRepairedFeasible mipWitnessParams x}`. -/
theorem mipDispatchD2_isHeatingMipLexOpt :
    IsHeatingMipLexOpt mipWitnessParams mipWitnessWeights mipDispatchD2 := by
  rw [isHeatingMipLexOpt_iff, isMinOn_iff, isMinOn_iff, isMaxOn_iff]
  obtain ⟨_, _, ⟨hc2, he2, hchp2⟩, _⟩ := mipDispatch_obj_values
  refine ⟨mipDispatch_feasible.2.2.1, fun x hx ↦ ?_, fun x ⟨hx, hcx⟩ ↦ ?_,
    fun x ⟨hx, hcx, _⟩ ↦ ?_⟩
  · rw [hc2]; exact (mipWitness_cost_analysis hx).1
  · rw [hc2] at hcx; rw [he2]
    obtain ⟨hrel, _, _⟩ := mipWitness_flow_identities hx
    obtain ⟨hx0, hx1, hxsum⟩ := (mipWitness_cost_analysis hx).2 hcx
    simp only [totalEmissions_def, emissionCost_apply, Fin.sum_univ_two, Fin.isValue,
      mipWitnessWeights]
    rw [(hrel 0 0).2.2, (hrel 1 0).2.2, (hrel 0 1).2.2, (hrel 1 1).2.2]; linarith
  · rw [hc2] at hcx; rw [hchp2]
    have hnonneg : 0 ≤ x.xIn 1 1 1 := (hx.2.1.1 1 1 1).1
    obtain ⟨hrel, _, _⟩ := mipWitness_flow_identities hx
    obtain ⟨hx0, _, hxsum⟩ := (mipWitness_cost_analysis hx).2 hcx
    simp only [chpHeat_def, mipWitnessWeights, Finset.sum_singleton, Fin.sum_univ_two, Fin.isValue]
    rw [(hrel 0 0).2.1, (hrel 0 1).2.1]; linarith

/-- `mipDispatchD2` is Pareto efficient for `heatingMipTriObj mipWitnessWeights` over
`{x | IsRepairedFeasible mipWitnessParams x}`. -/
theorem mipDispatchD2_isEfficient :
    Multiobjective.IsEfficient {x | IsRepairedFeasible mipWitnessParams x}
      (heatingMipTriObj mipWitnessWeights) mipDispatchD2 :=
  mipDispatchD2_isHeatingMipLexOpt.isEfficient

/-- Over `mipDispatchSet = {d₀, d₁, d₂}`, `mipDispatchD2` is uniquely tri-objective
lexicographically optimal and Pareto efficient (`d₀` loses at stage 0 on cost; `d₁` ties cost and
emissions and loses at stage 2 on CHP heat). -/
theorem mipDispatchSet_isTriHeatingLexOpt :
    IsTriHeatingLexOpt mipDispatchSet (operationalCost mipWitnessWeights)
        (totalEmissions mipWitnessWeights) (chpHeat mipWitnessWeights) mipDispatchD2 ∧
      (∀ y, IsTriHeatingLexOpt mipDispatchSet (operationalCost mipWitnessWeights)
        (totalEmissions mipWitnessWeights) (chpHeat mipWitnessWeights) y →
        y = mipDispatchD2) ∧
      Multiobjective.IsEfficient mipDispatchSet
        (heatingMipTriObj mipWitnessWeights) mipDispatchD2 := by
  have hd2_mem : mipDispatchD2 ∈ mipDispatchSet :=
    ⟨mipDispatch_feasible.2.2.1, Or.inr (Or.inr rfl)⟩
  have hsub : mipDispatchSet ⊆ {x | IsRepairedFeasible mipWitnessParams x} := fun _ hx ↦ hx.1
  have hopt : IsTriHeatingLexOpt mipDispatchSet (operationalCost mipWitnessWeights)
      (totalEmissions mipWitnessWeights) (chpHeat mipWitnessWeights) mipDispatchD2 := by
    obtain ⟨_, h0, h1, h2⟩ := isHeatingMipLexOpt_iff.mp mipDispatchD2_isHeatingMipLexOpt
    exact isTriHeatingLexOpt_iff.mpr ⟨hd2_mem, fun _ hx ↦ h0 (hsub hx),
      fun _ ⟨hx, hcx⟩ ↦ h1 ⟨hsub hx, hcx⟩, fun _ ⟨hx, hcx, hex⟩ ↦ h2 ⟨hsub hx, hcx, hex⟩⟩
  refine ⟨hopt, fun y hy ↦ ?_, hopt.isEfficient⟩
  obtain ⟨hc, _, hchp⟩ := isTriHeatingLexOpt_obj_eq hy hopt
  obtain ⟨⟨hc0, _, _⟩, ⟨_, _, hchp1⟩, ⟨hc2, _, hchp2⟩, _⟩ := mipDispatch_obj_values
  rcases hy.mem.2 with rfl | rfl | rfl <;> first | rfl | linarith

/-- On `mipDispatchEpsSet = {d₂, d_eps}` with `10⁻¹` cost tolerance `ε = ![1 / 10, 0, 0]`, both
`mipDispatchD2` and `mipDispatchEps` are `IsEpsLexMinOn` optima, yet `mipDispatchEps` has strictly
higher cost and fails Pareto efficiency on both `mipDispatchEpsSet` and
`{x | IsRepairedFeasible mipWitnessParams x}`. -/
theorem mipDispatchEps_not_isEfficient :
    IsEpsLexMinOn mipDispatchEpsSet (heatingMipTriObj mipWitnessWeights) ![1 / 10, 0, 0]
        mipDispatchD2 ∧
      IsEpsLexMinOn mipDispatchEpsSet (heatingMipTriObj mipWitnessWeights) ![1 / 10, 0, 0]
        mipDispatchEps ∧
      heatingMipTriObj mipWitnessWeights mipDispatchD2 ≠
        heatingMipTriObj mipWitnessWeights mipDispatchEps ∧
      ¬ Multiobjective.IsEfficient mipDispatchEpsSet
        (heatingMipTriObj mipWitnessWeights) mipDispatchEps ∧
      ¬ Multiobjective.IsEfficient {x | IsRepairedFeasible mipWitnessParams x}
        (heatingMipTriObj mipWitnessWeights) mipDispatchEps := by
  let J : HeatingMipDecision (Fin 2) Empty (Fin 2) 2 → Fin 3 → ℝ :=
    heatingMipTriObj mipWitnessWeights
  let ε : Fin 3 → ℝ := ![1 / 10, 0, 0]; let val : Fin 3 → ℝ := ![40, 20, -8]
  obtain ⟨_, _, ⟨hc2, he2, hchp2⟩, ⟨hce, hee, hchpe⟩⟩ := mipDispatch_obj_values
  have hd2_mem : mipDispatchD2 ∈ mipDispatchEpsSet := ⟨mipDispatch_feasible.2.2.1, Or.inl rfl⟩
  have hde_mem : mipDispatchEps ∈ mipDispatchEpsSet := ⟨mipDispatch_feasible.2.2.2, Or.inr rfl⟩
  have hopt : IsStageOptimalVals mipDispatchEpsSet J ε val := fun k ↦
    ⟨mipDispatchD2, ⟨hd2_mem, fun j _ ↦ by fin_cases j <;> simp [J, val, ε, hc2, he2, hchp2]⟩,
      fun u hu ↦ by rcases hu.1.2 with rfl | rfl <;> fin_cases k <;>
        simp [J, hc2, he2, hchp2, hce, hee, hchpe],
      by fin_cases k <;> simp [J, val, hc2, he2, hchp2]⟩
  have hbd2 : ∀ k : Fin 3, J mipDispatchD2 k ≤ val k + ε k := fun k ↦ by
    fin_cases k <;> simp [J, val, ε, hc2, he2, hchp2]
  have hbde : ∀ k : Fin 3, J mipDispatchEps k ≤ val k + ε k := fun k ↦ by
    fin_cases k <;> simp [J, val, ε, hce, hee, hchpe]
  have hlt : J mipDispatchD2 < J mipDispatchEps := Pi.lt_def.mpr ⟨fun k ↦ by
    fin_cases k <;> simp [J, hc2, he2, hchp2, hce, hee, hchpe], 0, by simp [J, hc2, hce]⟩
  exact ⟨⟨hd2_mem, val, hopt, hbd2⟩, ⟨hde_mem, val, hopt, hbde⟩, hlt.ne,
    fun heff ↦ heff.not_lt hd2_mem hlt, fun heff ↦ heff.not_lt mipDispatch_feasible.2.2.1 hlt⟩

end MipLexWitness

end Papers.arxiv_2606_02195
