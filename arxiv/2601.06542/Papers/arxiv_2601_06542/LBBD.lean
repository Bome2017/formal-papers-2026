module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Positivity

/-!
# Logic-Based Benders Decomposition for Energy-Aware RCPSP

Lean 4 formalization of the Logic-Based Benders Decomposition (LBBD) framework of
Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach*, Section 5):

1. **One-hot binary start-time assignments**: `Papers.arxiv_2601_06542.IsOneHotAssignment` and
   `Papers.arxiv_2601_06542.oneHotOfStart`, proving the exact bijection between one-hot master
   decision arrays `x : J → ℕ → ℝ` over `Finset.Icc 1 h` and discrete start-time maps `s : J → ℕ`
   taking values in `Finset.Icc 1 h`, together with inner-product agreement identities and the
   sharp upper bound `(Fintype.card J : ℝ) - 1` on distinct assignments.
2. **Conflict subsets and minimal infeasible subsets**: `Papers.arxiv_2601_06542.IsConflictSet`,
   `Papers.arxiv_2601_06542.IsMinimalConflictSet`, nonemptiness when the subproblem is globally
   satisfiable, existence of a minimal conflict subset for every infeasible start vector, and
   validity, self-exclusion, and dominance over no-good cuts of the feasibility cut
   `Papers.arxiv_2601_06542.SatisfiesFeasCut`.
3. **No-good cuts**: `Papers.arxiv_2601_06542.SatisfiesNoGoodCut`, proving exact single-point
   exclusion among one-hot assignments, validity against subproblem-feasible start schedules, and
   equivalence with `Optimization.IsLogicFeasCut`.
4. **Big-$M$ optimality cuts**: `Papers.arxiv_2601_06542.lbbdOptCut` and
   `Papers.arxiv_2601_06542.SatisfiesOptCut`, proving tightness at the reference iterate,
   relaxation to `≤ 0` at distinct one-hot assignments whenever `objSub ≤ M`, direct Benders cut
   validity (`Optimization.IsBendersCut`) for `M ≥ objSub` (including `M = h` and `M = h + 1`),
   bridge implication to `Optimization.IsLogicOptCut`, and a sharpness counterexample when
   `M < objSub`.
5. **Finite convergence and global optimality**: finiteness and cardinality bound `≤ h ^ |J|` on
   valid start-time maps, finite-prefix cut-separation termination bound covering arbitrary `W_feas`
   (including `W_feas = ∅`), finite termination and global optimality for feasibility-only LBBD
   ($\alpha = 1$), finite non-repeating convergence and global optimality for combined
   feasibility-and-optimality LBBD ($\alpha < 1$), and a concrete non-vacuity witness on
   `J = Fin 2` and `h = 4` exercising strict conflict pruning, optimality-cut tightening, and
   termination at the unique global optimum.

## Main declarations

- **One-hot assignments**: `Papers.arxiv_2601_06542.IsOneHotAssignment`,
  `Papers.arxiv_2601_06542.oneHotOfStart`,
  `Papers.arxiv_2601_06542.isOneHotAssignment_oneHotOfStart`,
  `Papers.arxiv_2601_06542.existsUnique_start_of_isOneHotAssignment`,
  `Papers.arxiv_2601_06542.oneHot_inner_eq_card_agree`,
  `Papers.arxiv_2601_06542.oneHot_inner_le_card`,
  `Papers.arxiv_2601_06542.oneHot_inner_eq_card_iff`,
  `Papers.arxiv_2601_06542.oneHot_inner_le_card_sub_one_of_ne`.
- **Conflict sets & feasibility cuts**: `Papers.arxiv_2601_06542.IsConflictSet`,
  `Papers.arxiv_2601_06542.IsMinimalConflictSet`,
  `Papers.arxiv_2601_06542.exists_isMinimalConflictSet_of_not_subFeas`,
  `Papers.arxiv_2601_06542.IsConflictSet.nonempty_of_exists_subFeas`,
  `Papers.arxiv_2601_06542.SatisfiesFeasCut`,
  `Papers.arxiv_2601_06542.not_satisfiesFeasCut_self`,
  `Papers.arxiv_2601_06542.satisfiesFeasCut_oneHotOfStart_iff`,
  `Papers.arxiv_2601_06542.satisfiesFeasCut_of_subFeas`,
  `Papers.arxiv_2601_06542.satisfiesNoGoodCut_of_satisfiesFeasCut`,
  `Papers.arxiv_2601_06542.exists_strict_dominance_feasCut_over_noGoodCut`.
- **No-good cuts**: `Papers.arxiv_2601_06542.SatisfiesNoGoodCut`,
  `Papers.arxiv_2601_06542.satisfiesNoGoodCut_iff_ne`,
  `Papers.arxiv_2601_06542.satisfiesNoGoodCut_oneHotOfStart_iff`,
  `Papers.arxiv_2601_06542.satisfiesNoGoodCut_of_subFeas`,
  `Papers.arxiv_2601_06542.isLogicFeasCut_iff_satisfiesNoGoodCut`.
- **Big-$M$ optimality cuts**: `Papers.arxiv_2601_06542.lbbdOptCut`,
  `Papers.arxiv_2601_06542.SatisfiesOptCut`, `Papers.arxiv_2601_06542.lbbdOptCut_self`,
  `Papers.arxiv_2601_06542.lbbdOptCut_le_zero_of_ne`,
  `Papers.arxiv_2601_06542.isLogicOptCut_of_satisfiesOptCut`,
  `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut`,
  `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_horizon`,
  `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_horizon_succ`,
  `Papers.arxiv_2601_06542.exists_not_isBendersCut_lbbdOptCut_of_lt`.
- **Finite convergence & optimality**: `Papers.arxiv_2601_06542.finite_validStart`,
  `Papers.arxiv_2601_06542.ncard_validStart_le`,
  `Papers.arxiv_2601_06542.lbbd_cut_prefix_card_le`,
  `Papers.arxiv_2601_06542.lbbd_alpha_one_finite_optimal`,
  `Papers.arxiv_2601_06542.lbbd_finite_convergence_optimal`,
  `Papers.arxiv_2601_06542.exists_lbbd_trace_witness_fin2`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2601.06542v2`), Section 5
(`\label{section:LBBD}`, lines 691–965):
- `\eqref{eq:benders_all_jobs_done}` (line 777): `IsOneHotAssignment`, `oneHotOfStart`,
  `isOneHotAssignment_oneHotOfStart`, `existsUnique_start_of_isOneHotAssignment`.
- `\eqref{eq:lazy-constraint}` (lines 813–830): `IsConflictSet`, `IsMinimalConflictSet`,
  `exists_isMinimalConflictSet_of_not_subFeas`, `IsConflictSet.nonempty_of_exists_subFeas`,
  `SatisfiesFeasCut`, `not_satisfiesFeasCut_self`, `satisfiesFeasCut_oneHotOfStart_iff`,
  `satisfiesFeasCut_of_subFeas`, `satisfiesNoGoodCut_of_satisfiesFeasCut`.
- Full-vector fallback `\mathcal{I}nf = \mathcal{X}^\dagger` (`main_arxiv.tex:816, 960`;
  `\eqref{eq:lazy-constraint-no-good-cuts}` commented at lines 831–844): `SatisfiesNoGoodCut`,
  `satisfiesNoGoodCut_iff_ne`, `satisfiesNoGoodCut_oneHotOfStart_iff`,
  `satisfiesNoGoodCut_of_subFeas`, `isLogicFeasCut_iff_satisfiesNoGoodCut`.
- Big-$M$ optimality cut companion (`lbbdOptCut` / `SatisfiesOptCut`; superseded in v2 RCPSP-TOU
  Section 5.2 by `\eqref{eq:optimality_cuts}` in `CriticalPathCut.lean`, and still used for
  Section 7 generalizations): `lbbdOptCut_self`, `lbbdOptCut_le_zero_of_ne`,
  `isLogicOptCut_of_satisfiesOptCut`, `isBendersCut_lbbdOptCut`, `isBendersCut_lbbdOptCut_horizon`,
  `isBendersCut_lbbdOptCut_horizon_succ`.
- Algorithm 1 (`\label{algo:LBBD}`, lines 698–715): `ncard_validStart_le`,
  `lbbd_cut_prefix_card_le`, `lbbd_alpha_one_finite_optimal`, `lbbd_finite_convergence_optimal`.

## Source formalization notes

None. Adds bridge lemmas `isLogicFeasCut_iff_satisfiesNoGoodCut` and
`isLogicOptCut_of_satisfiesOptCut` connecting the one-hot cuts to `Optimization.IsLogicFeasCut` and
`Optimization.IsLogicOptCut`, together with the finite-prefix cut-separation termination bound
`lbbd_cut_prefix_card_le` covering arbitrary `W_feas` (including `W_feas = ∅`).
-/

@[expose] public section

namespace Optimization

def IsLogicOptCut {X : Type*} (xBar : X) (ζBar : ℝ) (x : X) (z : ℝ) : Prop :=
  x = xBar → ζBar ≤ z

lemma isLogicOptCut_iff {X : Type*} {xBar : X} {ζBar : ℝ} {x : X} {z : ℝ} :
    IsLogicOptCut xBar ζBar x z ↔ (x = xBar → ζBar ≤ z) := Iff.rfl

def IsLogicFeasCut {X : Type*} (xBar x : X) : Prop :=
  x ≠ xBar

lemma isLogicFeasCut_iff {X : Type*} {xBar x : X} :
    IsLogicFeasCut xBar x ↔ x ≠ xBar := Iff.rfl

end Optimization

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary IsBendersCut)

/-! ### 1. One-hot binary assignment vectors -/

section OneHotAssignment

variable {J : Type*}

/-- A master assignment `x : J → ℕ → ℝ` over horizon `Finset.Icc 1 h` is one-hot binary if every
active horizon entry `x j i` (`i ∈ Finset.Icc 1 h`) belongs to `{0, 1}` and each energy-intensive
task `j : J` starts in exactly one interval of `Finset.Icc 1 h`. -/
def IsOneHotAssignment (h : ℕ) (x : J → ℕ → ℝ) : Prop :=
  (∀ j : J, ∀ i ∈ Finset.Icc 1 h, IsBinary (x j i)) ∧
    ∀ j : J, ∑ i ∈ Finset.Icc 1 h, x j i = 1

lemma isOneHotAssignment_def (h : ℕ) (x : J → ℕ → ℝ) :
    IsOneHotAssignment h x =
      ((∀ j : J, ∀ i ∈ Finset.Icc 1 h, IsBinary (x j i)) ∧
        ∀ j : J, ∑ i ∈ Finset.Icc 1 h, x j i = 1) := rfl

@[simp, grind =] lemma isOneHotAssignment_iff {h : ℕ} {x : J → ℕ → ℝ} :
    IsOneHotAssignment h x ↔
      (∀ j : J, ∀ i ∈ Finset.Icc 1 h, IsBinary (x j i)) ∧
        ∀ j : J, ∑ i ∈ Finset.Icc 1 h, x j i = 1 := Iff.rfl

/-- Canonical one-hot indicator matrix associated with a start-time map `s : J → ℕ`, evaluating to
`1` at `i = s j` and `0` otherwise. -/
def oneHotOfStart (s : J → ℕ) : J → ℕ → ℝ := fun j i ↦ if i = s j then 1 else 0

lemma oneHotOfStart_def (s : J → ℕ) :
    oneHotOfStart s = fun j i ↦ if i = s j then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma oneHotOfStart_apply (s : J → ℕ) (j : J) (i : ℕ) :
    oneHotOfStart s j i = if i = s j then 1 else 0 := rfl

/-- At `i = s j`, `oneHotOfStart s j (s j)` evaluates to `1`. -/
theorem oneHotOfStart_self (s : J → ℕ) (j : J) : oneHotOfStart s j (s j) = 1 := by simp

/-- Every coordinate of `oneHotOfStart s` is binary (`0` or `1`). -/
theorem isBinary_oneHotOfStart (s : J → ℕ) (j : J) (i : ℕ) : IsBinary (oneHotOfStart s j i) := by
  rw [oneHotOfStart_apply]; exact Optimization.isBinary_ite (i = s j)

/-- `oneHotOfStart s` satisfies `IsOneHotAssignment h` if and only if every task start time `s j`
lies in `Finset.Icc 1 h`. -/
theorem isOneHotAssignment_oneHotOfStart {h : ℕ} {s : J → ℕ} :
    IsOneHotAssignment h (oneHotOfStart s) ↔ ∀ j : J, s j ∈ Finset.Icc 1 h := by
  rw [isOneHotAssignment_iff]
  refine ⟨fun ⟨_, hsum⟩ j ↦ ?_, fun hs ↦ ⟨fun j i _ ↦ isBinary_oneHotOfStart s j i, fun j ↦ ?_⟩⟩
  · have hj := hsum j
    simp only [oneHotOfStart_apply, Finset.sum_ite_eq'] at hj
    split_ifs at hj with hmem
    · exact hmem
    · norm_num at hj
  · simp [oneHotOfStart_apply, hs j]

/-- Bijective start-time extraction: every one-hot assignment `x` on `Finset.Icc 1 h` arises from
a unique start-time map `s : J → ℕ` with `∀ j, s j ∈ Finset.Icc 1 h` that agrees with
`oneHotOfStart s` across all `j : J` and `i ∈ Finset.Icc 1 h`. -/
theorem existsUnique_start_of_isOneHotAssignment {h : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOneHotAssignment h x) :
    ∃! s : J → ℕ, (∀ j : J, s j ∈ Finset.Icc 1 h) ∧
      ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = oneHotOfStart s j i := by
  have hRow : ∀ j : J, ∃ t : ℕ, (t ∈ Finset.Icc 1 h ∧ x j t = 1) ∧
      ∀ t' : ℕ, t' ∈ Finset.Icc 1 h ∧ x j t' = 1 → t' = t := by
    intro j
    have hPos : ∃ t ∈ Finset.Icc 1 h, x j t = 1 := by
      by_contra hNone; push Not at hNone
      have hZero : ∑ i ∈ Finset.Icc 1 h, x j i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (hx.1 j i hi).eq_zero_of_ne_one (hNone i hi)
      linarith [hx.2 j]
    rcases hPos with ⟨t, htMem, htOne⟩
    refine ⟨t, ⟨htMem, htOne⟩, fun t' ⟨ht'Mem, ht'One⟩ ↦ ?_⟩
    by_contra hNe
    have hPairSub : ({t', t} : Finset ℕ) ⊆ Finset.Icc 1 h := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ht'Mem
      · exact Finset.mem_singleton.mp hu' ▸ htMem
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg hPairSub fun i hi _ ↦ (hx.1 j i hi).nonneg
    rw [Finset.sum_pair hNe, ht'One, htOne, hx.2 j] at hLe
    linarith
  choose s hsSpec hsUniq using hRow
  refine ⟨s, ⟨fun j ↦ (hsSpec j).1, fun j i hi ↦ ?_⟩, fun s' ⟨hs'Mem, hs'Eq⟩ ↦ ?_⟩
  · rw [oneHotOfStart_apply]
    split_ifs with hEq
    · exact hEq ▸ (hsSpec j).2
    · exact (hx.1 j i hi).eq_zero_of_ne_one fun hOne ↦ hEq (hsUniq j i ⟨hi, hOne⟩)
  · funext j
    exact hsUniq j (s' j) ⟨hs'Mem j, by rw [hs'Eq j (s' j) (hs'Mem j), oneHotOfStart_self]⟩

/-- Evaluating a one-hot assignment `x` that agrees with `oneHotOfStart s` on `Finset.Icc 1 h` at
any `i ∈ Finset.Icc 1 h` characterizes `x j i = 1` as `i = s j`. -/
theorem eq_one_iff_eq_start_of_agree {h : ℕ} {x : J → ℕ → ℝ} {s : J → ℕ}
    (hAgree : ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = oneHotOfStart s j i)
    {j : J} {i : ℕ} (hi : i ∈ Finset.Icc 1 h) :
    x j i = 1 ↔ i = s j := by
  rw [hAgree j i hi, oneHotOfStart_apply]; split_ifs with hEq <;> simp [hEq]

section FiniteTasks

variable [Fintype J]

/-- For one-hot assignments agreeing with start maps `sHat` and `s` on `Finset.Icc 1 h`, the inner
product `∑ j, ∑ i ∈ Icc 1 h, xhat j i * x j i` counts the tasks with `s j = sHat j`. -/
theorem oneHot_inner_eq_card_agree {h : ℕ} {xhat x : J → ℕ → ℝ} {sHat s : J → ℕ}
    (hsHat : ∀ j : J, sHat j ∈ Finset.Icc 1 h)
    (hHat : ∀ j : J, ∀ i ∈ Finset.Icc 1 h, xhat j i = oneHotOfStart sHat j i)
    (hx : ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = oneHotOfStart s j i) :
    ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i =
      ((Finset.univ.filter fun j : J ↦ s j = sHat j).card : ℝ) := by
  have hRow : ∀ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i =
      if s j = sHat j then (1 : ℝ) else 0 := fun j ↦ by
    have hCongr : ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i =
        ∑ i ∈ Finset.Icc 1 h, (if i = sHat j then (1 : ℝ) else 0) * (if i = s j then 1 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hHat j i hi, hx j i hi, oneHotOfStart_apply, oneHotOfStart_apply]
    have hTerm : ∀ i : ℕ, (if i = sHat j then (1 : ℝ) else 0) * (if i = s j then 1 else 0) =
        if i = sHat j then (if s j = sHat j then (1 : ℝ) else 0) else 0 := fun i ↦ by
      by_cases h1 : i = sHat j
      · subst h1
        by_cases h2 : sHat j = s j
        · simp [h2]
        · have h2' : ¬ s j = sHat j := fun h ↦ h2 h.symm
          simp [h2, h2']
      · simp [h1]
    rw [hCongr]
    simp only [hTerm, Finset.sum_ite_eq', hsHat j, ↓reduceIte]
  simp only [hRow, Finset.sum_boole]

/-- For any two one-hot assignments `xhat` and `x` on `Finset.Icc 1 h`, their inner product is at
most `Fintype.card J`. -/
theorem oneHot_inner_le_card {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x) :
    ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) := by
  obtain ⟨sHat, ⟨hsHatMem, hsHatEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hHat
  obtain ⟨s, ⟨_, hsEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hx
  rw [oneHot_inner_eq_card_agree hsHatMem hsHatEq hsEq]
  exact_mod_cast Finset.card_filter_le Finset.univ (fun j : J ↦ s j = sHat j)

/-- For one-hot assignments `xhat` and `x` on `Finset.Icc 1 h`, their inner product equals
`Fintype.card J` if and only if `x` and `xhat` coincide across all `j : J` and
`i ∈ Finset.Icc 1 h`. -/
theorem oneHot_inner_eq_card_iff {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x) :
    ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i = (Fintype.card J : ℝ) ↔
      ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i := by
  obtain ⟨sHat, ⟨hsHatMem, hsHatEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hHat
  obtain ⟨s, ⟨hsMem, hsEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hx
  rw [oneHot_inner_eq_card_agree hsHatMem hsHatEq hsEq]
  constructor
  · intro hCard j i hi
    have hNat : (Finset.univ.filter fun j : J ↦ s j = sHat j).card =
        (Finset.univ : Finset J).card := by rw [Finset.card_univ]; exact_mod_cast hCard
    have hAll : Finset.univ.filter (fun j : J ↦ s j = sHat j) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hNat.ge
    have hMem : j ∈ Finset.univ.filter (fun j' : J ↦ s j' = sHat j') := by
      rw [hAll]; exact Finset.mem_univ j
    have hj : s j = sHat j := (Finset.mem_filter.mp hMem).2
    rw [hsEq j i hi, hsHatEq j i hi, oneHotOfStart_apply, oneHotOfStart_apply, hj]
  · intro hAllEq
    have hSame : ∀ j : J, s j = sHat j := fun j ↦ by
      have h1 : xhat j (s j) = 1 := by
        rw [← hAllEq j (s j) (hsMem j), hsEq j (s j) (hsMem j), oneHotOfStart_self]
      exact (eq_one_iff_eq_start_of_agree hsHatEq (hsMem j)).mp h1
    have hFilter : (Finset.univ.filter fun j : J ↦ s j = sHat j) = Finset.univ := by
      ext j; simp [hSame j]
    rw [hFilter, Finset.card_univ]

/-- Whenever two one-hot assignments `xhat` and `x` differ at some `(j, i)` with
`i ∈ Finset.Icc 1 h`, their inner product is at most `(Fintype.card J : ℝ) - 1`. -/
theorem oneHot_inner_le_card_sub_one_of_ne {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x)
    (hNe : ∃ j : J, ∃ i ∈ Finset.Icc 1 h, x j i ≠ xhat j i) :
    ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) - 1 := by
  classical
  obtain ⟨sHat, ⟨hsHatMem, hsHatEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hHat
  obtain ⟨s, ⟨_, hsEq⟩, _⟩ := existsUnique_start_of_isOneHotAssignment hx
  rw [oneHot_inner_eq_card_agree hsHatMem hsHatEq hsEq]
  rcases hNe with ⟨j₀, i₀, hi₀, hDiff⟩
  have hj₀Ne : s j₀ ≠ sHat j₀ := fun hEq ↦ hDiff (by
    rw [hsEq j₀ i₀ hi₀, hsHatEq j₀ i₀ hi₀, oneHotOfStart_apply, oneHotOfStart_apply, hEq])
  have hSub : (Finset.univ.filter fun j : J ↦ s j = sHat j) ⊆ Finset.univ.erase j₀ :=
    fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj₀Ne (h ▸ (Finset.mem_filter.mp hj).2),
      Finset.mem_univ j⟩
  have hCardLe : (Finset.univ.filter fun j : J ↦ s j = sHat j).card ≤ Fintype.card J - 1 :=
    (Finset.card_le_card hSub).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ])
  have hPos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hCast : ((Fintype.card J - 1 : ℕ) : ℝ) = (Fintype.card J : ℝ) - 1 := by
    rw [Nat.cast_sub hPos, Nat.cast_one]
  rw [← hCast]; exact_mod_cast hCardLe

end FiniteTasks

end OneHotAssignment

/-! ### 2. Minimal infeasible subsets and feasibility cuts -/

section FeasibilityCuts

variable {J : Type*}

/-- A finite subset `Inf : Finset J` of energy-intensive tasks is a conflict set for start map
`s : J → ℕ` relative to subproblem feasibility `SubFeas : (J → ℕ) → Prop` if fixing `s' j = s j`
for all `j ∈ Inf` renders the subproblem infeasible. -/
def IsConflictSet (SubFeas : (J → ℕ) → Prop) (s : J → ℕ) (Inf : Finset J) : Prop :=
  ∀ s' : J → ℕ, (∀ j ∈ Inf, s' j = s j) → ¬ SubFeas s'

lemma isConflictSet_def (SubFeas : (J → ℕ) → Prop) (s : J → ℕ) (Inf : Finset J) :
    IsConflictSet SubFeas s Inf = (∀ s' : J → ℕ, (∀ j ∈ Inf, s' j = s j) → ¬ SubFeas s') := rfl

@[simp, grind =] lemma isConflictSet_iff {SubFeas : (J → ℕ) → Prop} {s : J → ℕ} {Inf : Finset J} :
    IsConflictSet SubFeas s Inf ↔ ∀ s' : J → ℕ, (∀ j ∈ Inf, s' j = s j) → ¬ SubFeas s' := Iff.rfl

/-- A conflict set `Inf : Finset J` is minimal (irreducible) if removing any single element
`j ∈ Inf` destroys the conflict property. -/
def IsMinimalConflictSet [DecidableEq J] (SubFeas : (J → ℕ) → Prop) (s : J → ℕ)
    (Inf : Finset J) : Prop :=
  IsConflictSet SubFeas s Inf ∧ ∀ j ∈ Inf, ¬ IsConflictSet SubFeas s (Inf.erase j)

lemma isMinimalConflictSet_def [DecidableEq J] (SubFeas : (J → ℕ) → Prop) (s : J → ℕ)
    (Inf : Finset J) :
    IsMinimalConflictSet SubFeas s Inf =
      (IsConflictSet SubFeas s Inf ∧ ∀ j ∈ Inf, ¬ IsConflictSet SubFeas s (Inf.erase j)) := rfl

@[simp, grind =] lemma isMinimalConflictSet_iff [DecidableEq J] {SubFeas : (J → ℕ) → Prop}
    {s : J → ℕ} {Inf : Finset J} :
    IsMinimalConflictSet SubFeas s Inf ↔
      IsConflictSet SubFeas s Inf ∧ ∀ j ∈ Inf, ¬ IsConflictSet SubFeas s (Inf.erase j) := Iff.rfl

/-- Whenever the subproblem admits at least one feasible start schedule `s₀`, every conflict set
`Inf` is nonempty. -/
theorem IsConflictSet.nonempty_of_exists_subFeas {SubFeas : (J → ℕ) → Prop} {s : J → ℕ}
    {Inf : Finset J} (hConf : IsConflictSet SubFeas s Inf) (hEx : ∃ s₀ : J → ℕ, SubFeas s₀) :
    Inf.Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  rcases hEx with ⟨s₀, hs₀⟩
  exact hConf s₀ (by simp [hEmpty]) hs₀

private lemma exists_minimal_subset_of_conflict [DecidableEq J] {SubFeas : (J → ℕ) → Prop}
    {s : J → ℕ} :
    ∀ n : ℕ, ∀ A : Finset J, A.card = n → IsConflictSet SubFeas s A →
      ∃ Inf ⊆ A, IsMinimalConflictSet SubFeas s Inf
  | 0, A, hCard, hConf => by
      have hEmp : A = ∅ := Finset.card_eq_zero.mp hCard
      subst hEmp
      exact ⟨∅, Finset.Subset.refl ∅, hConf, fun _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | n + 1, A, hCard, hConf => by
      by_cases hAll : ∀ j ∈ A, ¬ IsConflictSet SubFeas s (A.erase j)
      · exact ⟨A, Finset.Subset.refl A, hConf, hAll⟩
      · push Not at hAll
        rcases hAll with ⟨j, hjA, hConfErase⟩
        have hCardErase : (A.erase j).card = n := by rw [Finset.card_erase_of_mem hjA, hCard]; omega
        obtain ⟨Inf, hSub, hMin⟩ :=
          exists_minimal_subset_of_conflict n (A.erase j) hCardErase hConfErase
        exact ⟨Inf, hSub.trans (Finset.erase_subset j A), hMin⟩

/-- Over a finite task set `J`, every start schedule `s : J → ℕ` with `¬ SubFeas s` admits a
minimal conflict subset `Inf : Finset J`. -/
theorem exists_isMinimalConflictSet_of_not_subFeas [Finite J] [DecidableEq J]
    {SubFeas : (J → ℕ) → Prop} {s : J → ℕ} (hInfeas : ¬ SubFeas s) :
    ∃ Inf : Finset J, IsMinimalConflictSet SubFeas s Inf := by
  let _ : Fintype J := Fintype.ofFinite J
  have hUnivConf : IsConflictSet SubFeas s Finset.univ := fun s' hs' ↦ by
    have hEq : s' = s := funext fun j ↦ hs' j (Finset.mem_univ j)
    exact hEq ▸ hInfeas
  obtain ⟨Inf, _, hMin⟩ :=
    exists_minimal_subset_of_conflict Finset.univ.card Finset.univ rfl hUnivConf
  exact ⟨Inf, hMin⟩

/-- Feasibility cut associated with start vector `s` and conflict subset `Inf : Finset J`:
`∑ j ∈ Inf, x j (s j) ≤ (Inf.card : ℝ) - 1`. -/
def SatisfiesFeasCut (s : J → ℕ) (Inf : Finset J) (x : J → ℕ → ℝ) : Prop :=
  ∑ j ∈ Inf, x j (s j) ≤ (Inf.card : ℝ) - 1

lemma satisfiesFeasCut_def (s : J → ℕ) (Inf : Finset J) (x : J → ℕ → ℝ) :
    SatisfiesFeasCut s Inf x = (∑ j ∈ Inf, x j (s j) ≤ (Inf.card : ℝ) - 1) := rfl

@[simp, grind =] lemma satisfiesFeasCut_iff {s : J → ℕ} {Inf : Finset J} {x : J → ℕ → ℝ} :
    SatisfiesFeasCut s Inf x ↔ ∑ j ∈ Inf, x j (s j) ≤ (Inf.card : ℝ) - 1 := Iff.rfl

/-- Any nonempty subset `Inf` cuts off the assignment `oneHotOfStart s` itself. -/
theorem not_satisfiesFeasCut_self {s : J → ℕ} {Inf : Finset J} (hNe : Inf.Nonempty) :
    ¬ SatisfiesFeasCut s Inf (oneHotOfStart s) := by
  have hPos : (1 : ℝ) ≤ (Inf.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hNe
  rw [satisfiesFeasCut_iff]
  simp only [oneHotOfStart_self, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- On one-hot start indicators `oneHotOfStart s'`, a feasibility cut on a nonempty set `Inf` is
satisfied if and only if `s'` disagrees with `s` on at least one task `j ∈ Inf`. -/
theorem satisfiesFeasCut_oneHotOfStart_iff {s s' : J → ℕ} {Inf : Finset J}
    (hNe : Inf.Nonempty) :
    SatisfiesFeasCut s Inf (oneHotOfStart s') ↔ ∃ j ∈ Inf, s' j ≠ s j := by
  classical
  rw [satisfiesFeasCut_iff]
  have hSum : ∑ j ∈ Inf, oneHotOfStart s' j (s j) =
      ((Inf.filter fun j ↦ s' j = s j).card : ℝ) := by
    have hCongr : ∑ j ∈ Inf, oneHotOfStart s' j (s j) =
        ∑ j ∈ Inf, if s' j = s j then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [oneHotOfStart_apply]
        by_cases hEq : s' j = s j
        · simp [hEq]
        · have hNe' : ¬ s j = s' j := fun h ↦ hEq h.symm
          simp [hEq, hNe']
    rw [hCongr, Finset.sum_boole]
  rw [hSum]
  constructor
  · intro hLe
    by_contra hAllEq; push Not at hAllEq
    rw [Finset.filter_eq_self.mpr fun j hj ↦ hAllEq j hj] at hLe
    linarith
  · rintro ⟨j₀, hj₀Inf, hj₀Ne⟩
    have hSub : Inf.filter (fun j ↦ s' j = s j) ⊆ Inf.erase j₀ := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hj₀Ne (h ▸ (Finset.mem_filter.mp hj).2),
        (Finset.mem_filter.mp hj).1⟩
    have hCardLe : (Inf.filter fun j ↦ s' j = s j).card ≤ Inf.card - 1 :=
      (Finset.card_le_card hSub).trans (Finset.card_erase_of_mem hj₀Inf).le
    have hPos : 1 ≤ Inf.card := Finset.one_le_card.mpr hNe
    have hCast : ((Inf.card - 1 : ℕ) : ℝ) = (Inf.card : ℝ) - 1 := by
      rw [Nat.cast_sub hPos, Nat.cast_one]
    rw [← hCast]; exact_mod_cast hCardLe

/-- Validity of feasibility cuts: if `Inf` is a conflict set for `s` relative to `SubFeas`, then
every subproblem-feasible schedule `s'` satisfies `SatisfiesFeasCut s Inf (oneHotOfStart s')`. -/
theorem satisfiesFeasCut_of_subFeas {SubFeas : (J → ℕ) → Prop} {s s' : J → ℕ} {Inf : Finset J}
    (hConf : IsConflictSet SubFeas s Inf) (hFeas : SubFeas s') :
    SatisfiesFeasCut s Inf (oneHotOfStart s') := by
  rw [satisfiesFeasCut_oneHotOfStart_iff (hConf.nonempty_of_exists_subFeas ⟨s', hFeas⟩)]
  by_contra hAllEq; push Not at hAllEq
  exact hConf s' hAllEq hFeas

end FeasibilityCuts

/-! ### 3. No-good cuts and dominance of feasibility cuts -/

section NoGoodCuts

variable {J : Type*} [Fintype J]

/-- No-good cut excluding a specific one-hot reference assignment `xhat`:
`∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) - 1`. -/
def SatisfiesNoGoodCut (h : ℕ) (xhat x : J → ℕ → ℝ) : Prop :=
  ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) - 1

lemma satisfiesNoGoodCut_def (h : ℕ) (xhat x : J → ℕ → ℝ) :
    SatisfiesNoGoodCut h xhat x =
      (∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) - 1) := rfl

@[simp, grind =] lemma satisfiesNoGoodCut_iff {h : ℕ} {xhat x : J → ℕ → ℝ} :
    SatisfiesNoGoodCut h xhat x ↔
      ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i ≤ (Fintype.card J : ℝ) - 1 := Iff.rfl

/-- Exact characterization of the no-good cut on one-hot assignments: `SatisfiesNoGoodCut h xhat x`
holds if and only if `x` differs from `xhat` on at least one `(j, i)` with `i ∈ Finset.Icc 1 h`. -/
theorem satisfiesNoGoodCut_iff_ne {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x) :
    SatisfiesNoGoodCut h xhat x ↔
      ∃ j : J, ∃ i ∈ Finset.Icc 1 h, x j i ≠ xhat j i := by
  rw [satisfiesNoGoodCut_iff]
  refine ⟨fun hLe ↦ ?_, oneHot_inner_le_card_sub_one_of_ne hHat hx⟩
  by_contra hAllEq; push Not at hAllEq
  linarith [(oneHot_inner_eq_card_iff hHat hx).mpr hAllEq]

/-- On start-time one-hot vectors with `s j ∈ Finset.Icc 1 h`, the no-good cut holds if and only
if `s' ≠ s`. -/
theorem satisfiesNoGoodCut_oneHotOfStart_iff {h : ℕ} {s s' : J → ℕ}
    (hs : ∀ j : J, s j ∈ Finset.Icc 1 h) (hs' : ∀ j : J, s' j ∈ Finset.Icc 1 h) :
    SatisfiesNoGoodCut h (oneHotOfStart s) (oneHotOfStart s') ↔ s' ≠ s := by
  rw [satisfiesNoGoodCut_iff_ne (isOneHotAssignment_oneHotOfStart.mpr hs)
    (isOneHotAssignment_oneHotOfStart.mpr hs')]
  refine ⟨fun ⟨j, i, _, hNe⟩ hEq ↦ hNe (hEq ▸ rfl), fun hNe ↦ ?_⟩
  have hEx : ∃ j : J, s' j ≠ s j := by
    by_contra hAll; push Not at hAll; exact hNe (funext hAll)
  rcases hEx with ⟨j, hjNe⟩
  refine ⟨j, s j, hs j, ?_⟩
  rw [oneHotOfStart_self, oneHotOfStart_apply]
  split_ifs with hEq
  · exact (hjNe hEq.symm).elim
  · norm_num

/-- Validity of the no-good cut: if `¬ SubFeas s` while `SubFeas s'`, and both `s, s'` lie in
`Finset.Icc 1 h`, then `oneHotOfStart s'` satisfies the no-good cut excluding `oneHotOfStart s`. -/
theorem satisfiesNoGoodCut_of_subFeas {SubFeas : (J → ℕ) → Prop} {h : ℕ} {s s' : J → ℕ}
    (hs : ∀ j : J, s j ∈ Finset.Icc 1 h) (hs' : ∀ j : J, s' j ∈ Finset.Icc 1 h)
    (hInfeas : ¬ SubFeas s) (hFeas : SubFeas s') :
    SatisfiesNoGoodCut h (oneHotOfStart s) (oneHotOfStart s') := by
  rw [satisfiesNoGoodCut_oneHotOfStart_iff hs hs']; rintro rfl; exact hInfeas hFeas

/-- Equivalence between `Optimization.IsLogicFeasCut s s'` and the one-hot no-good cut
`SatisfiesNoGoodCut h (oneHotOfStart s) (oneHotOfStart s')` for start vectors in
`Finset.Icc 1 h`. -/
theorem isLogicFeasCut_iff_satisfiesNoGoodCut {h : ℕ} {s s' : J → ℕ}
    (hs : ∀ j : J, s j ∈ Finset.Icc 1 h) (hs' : ∀ j : J, s' j ∈ Finset.Icc 1 h) :
    Optimization.IsLogicFeasCut s s' ↔
      SatisfiesNoGoodCut h (oneHotOfStart s) (oneHotOfStart s') := by
  rw [Optimization.isLogicFeasCut_iff, satisfiesNoGoodCut_oneHotOfStart_iff hs hs']

/-- Dominance of feasibility cuts over no-good cuts: for any `s : J → ℕ` with
`∀ j, s j ∈ Finset.Icc 1 h`, any `Inf : Finset J`, and any `x : J → ℕ → ℝ` bounded above by `1` at
`(j, s j)` for `j ∉ Inf` (in particular any LP-relaxation or one-hot assignment),
`SatisfiesFeasCut s Inf x` implies `SatisfiesNoGoodCut h (oneHotOfStart s) x`. -/
theorem satisfiesNoGoodCut_of_satisfiesFeasCut {h : ℕ} {s : J → ℕ} {Inf : Finset J}
    {x : J → ℕ → ℝ} (hs : ∀ j : J, s j ∈ Finset.Icc 1 h)
    (hxLeOne : ∀ j : J, j ∉ Inf → x j (s j) ≤ 1)
    (hFeasCut : SatisfiesFeasCut s Inf x) :
    SatisfiesNoGoodCut h (oneHotOfStart s) x := by
  classical
  rw [satisfiesNoGoodCut_iff]
  rw [satisfiesFeasCut_iff] at hFeasCut
  have hInner : ∑ j : J, ∑ i ∈ Finset.Icc 1 h, oneHotOfStart s j i * x j i =
      ∑ j : J, x j (s j) := Finset.sum_congr rfl fun j _ ↦ by simp [oneHotOfStart_apply, hs j]
  rw [hInner, ← Finset.sum_add_sum_compl Inf]
  have hCompl : ∑ j ∈ Infᶜ, x j (s j) ≤ (Infᶜ.card : ℝ) :=
    (Finset.sum_le_sum fun j hj ↦ hxLeOne j (Finset.mem_compl.mp hj)).trans (by simp)
  have hCardSum : (Inf.card : ℝ) + (Infᶜ.card : ℝ) = (Fintype.card J : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl Inf
  linarith

/-- Concrete strict-dominance witness on `J = Fin 2` and `h = 2`: with singleton conflict set
`Inf = {0}` for `s = ![1, 1]`, the distinct start vector `s' = ![1, 2]` satisfies the no-good cut
(`s' ≠ s`) yet is pruned by the feasibility cut (`s' 0 = s 0`). -/
theorem exists_strict_dominance_feasCut_over_noGoodCut :
    ∃ (s s' : Fin 2 → ℕ) (Inf : Finset (Fin 2)),
      (∀ j, s j ∈ Finset.Icc 1 2) ∧ (∀ j, s' j ∈ Finset.Icc 1 2) ∧ Inf.Nonempty ∧
      SatisfiesNoGoodCut 2 (oneHotOfStart s) (oneHotOfStart s') ∧
      ¬ SatisfiesFeasCut s Inf (oneHotOfStart s') := by
  let s : Fin 2 → ℕ := ![1, 1]
  let s' : Fin 2 → ℕ := ![1, 2]
  let Inf : Finset (Fin 2) := {0}
  have hs : ∀ j, s j ∈ Finset.Icc 1 2 := fun j ↦ by fin_cases j <;> simp [s]
  have hs' : ∀ j, s' j ∈ Finset.Icc 1 2 := fun j ↦ by fin_cases j <;> simp [s']
  have hInfNe : Inf.Nonempty := Finset.singleton_nonempty 0
  refine ⟨s, s', Inf, hs, hs', hInfNe,
    (satisfiesNoGoodCut_oneHotOfStart_iff hs hs').mpr fun hEq ↦ ?_, ?_⟩
  · have h1 := congrFun hEq 1; norm_num [s, s'] at h1
  · rw [satisfiesFeasCut_oneHotOfStart_iff hInfNe]
    rintro ⟨j, hjInf, hjNe⟩
    exact hjNe (Finset.mem_singleton.mp hjInf ▸ rfl)

end NoGoodCuts

/-! ### 4. Big-$M$ optimality cuts -/

section OptimalityCuts

variable {J : Type*} [Fintype J]

/-- Big-$M$ LBBD optimality cut functional at one-hot reference point `xhat` with subproblem
optimal objective value `objSub` and Big-$M$ constant `M`:
`objSub - M * ((Fintype.card J : ℝ) - ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i)`. -/
def lbbdOptCut (h : ℕ) (xhat : J → ℕ → ℝ) (objSub M : ℝ) (x : J → ℕ → ℝ) : ℝ :=
  objSub - M * ((Fintype.card J : ℝ) - ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i)

lemma lbbdOptCut_def (h : ℕ) (xhat : J → ℕ → ℝ) (objSub M : ℝ) (x : J → ℕ → ℝ) :
    lbbdOptCut h xhat objSub M x =
      objSub - M * ((Fintype.card J : ℝ) - ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i) := rfl

@[simp, grind =] lemma lbbdOptCut_apply (h : ℕ) (xhat : J → ℕ → ℝ) (objSub M : ℝ) (x : J → ℕ → ℝ) :
    lbbdOptCut h xhat objSub M x =
      objSub - M * ((Fintype.card J : ℝ) - ∑ j : J, ∑ i ∈ Finset.Icc 1 h, xhat j i * x j i) := rfl

/-- Epigraph predicate for the LBBD Big-$M$ optimality cut: `lbbdOptCut h xhat objSub M x ≤ q`. -/
def SatisfiesOptCut (h : ℕ) (xhat : J → ℕ → ℝ) (objSub M : ℝ) (x : J → ℕ → ℝ) (q : ℝ) : Prop :=
  lbbdOptCut h xhat objSub M x ≤ q

lemma satisfiesOptCut_def (h : ℕ) (xhat : J → ℕ → ℝ) (objSub M : ℝ) (x : J → ℕ → ℝ) (q : ℝ) :
    SatisfiesOptCut h xhat objSub M x q = (lbbdOptCut h xhat objSub M x ≤ q) := rfl

@[simp, grind =] lemma satisfiesOptCut_iff {h : ℕ} {xhat : J → ℕ → ℝ} {objSub M : ℝ}
    {x : J → ℕ → ℝ} {q : ℝ} :
    SatisfiesOptCut h xhat objSub M x q ↔ lbbdOptCut h xhat objSub M x ≤ q := Iff.rfl

/-- Exactness at the reference point: for any one-hot assignment `xhat`,
`lbbdOptCut h xhat objSub M xhat = objSub`. -/
theorem lbbdOptCut_self {h : ℕ} {xhat : J → ℕ → ℝ} (hHat : IsOneHotAssignment h xhat)
    (objSub M : ℝ) :
    lbbdOptCut h xhat objSub M xhat = objSub := by
  rw [lbbdOptCut_apply, (oneHot_inner_eq_card_iff hHat hHat).mpr fun _ _ _ ↦ rfl,
    sub_self, mul_zero, sub_zero]

/-- At any one-hot assignment `x` that agrees with `xhat` across `Finset.Icc 1 h`,
`lbbdOptCut h xhat objSub M x = objSub`. -/
theorem lbbdOptCut_eq_of_agree {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x)
    (hAgree : ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i) (objSub M : ℝ) :
    lbbdOptCut h xhat objSub M x = objSub := by
  rw [lbbdOptCut_apply, (oneHot_inner_eq_card_iff hHat hx).mpr hAgree,
    sub_self, mul_zero, sub_zero]

/-- Relaxation at distinct one-hot assignments: whenever `x` differs from `xhat` at some
`i ∈ Finset.Icc 1 h`, `0 ≤ M`, and `objSub ≤ M`, we have `lbbdOptCut h xhat objSub M x ≤ 0`. -/
theorem lbbdOptCut_le_zero_of_ne {h : ℕ} {xhat x : J → ℕ → ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x)
    (hNe : ∃ j : J, ∃ i ∈ Finset.Icc 1 h, x j i ≠ xhat j i)
    {objSub M : ℝ} (hMNonneg : 0 ≤ M) (hObjLe : objSub ≤ M) :
    lbbdOptCut h xhat objSub M x ≤ 0 := by
  have hInner := oneHot_inner_le_card_sub_one_of_ne hHat hx hNe
  rw [lbbdOptCut_apply]
  nlinarith

/-- Consequently, for any `0 ≤ q`, `0 ≤ M`, and `objSub ≤ M`, a distinct one-hot assignment `x`
automatically satisfies `SatisfiesOptCut h xhat objSub M x q`. -/
theorem satisfiesOptCut_of_ne {h : ℕ} {xhat x : J → ℕ → ℝ} {objSub M q : ℝ}
    (hHat : IsOneHotAssignment h xhat) (hx : IsOneHotAssignment h x)
    (hNe : ∃ j : J, ∃ i ∈ Finset.Icc 1 h, x j i ≠ xhat j i)
    (hMNonneg : 0 ≤ M) (hObjLe : objSub ≤ M) (hq : 0 ≤ q) :
    SatisfiesOptCut h xhat objSub M x q :=
  (lbbdOptCut_le_zero_of_ne hHat hx hNe hMNonneg hObjLe).trans hq

/-- Direct bridge to `Optimization.IsLogicOptCut`
(`PaperLib.Optimization.Benders.LogicBenders`): any one-hot Big-$M$ optimality cut
`SatisfiesOptCut h (oneHotOfStart s) objSub M (oneHotOfStart s') q` with `s` in `Finset.Icc 1 h`
implies `Optimization.IsLogicOptCut s objSub s' q`. -/
theorem isLogicOptCut_of_satisfiesOptCut {h : ℕ} {s s' : J → ℕ} {objSub M q : ℝ}
    (hs : ∀ j : J, s j ∈ Finset.Icc 1 h)
    (hCut : SatisfiesOptCut h (oneHotOfStart s) objSub M (oneHotOfStart s') q) :
    Optimization.IsLogicOptCut s objSub s' q := by
  rw [Optimization.isLogicOptCut_iff]
  rintro rfl
  rw [satisfiesOptCut_iff, lbbdOptCut_self (isOneHotAssignment_oneHotOfStart.mpr hs)] at hCut
  exact hCut

/-- Direct bridge to `Optimization.IsBendersCut` (`PaperLib.Optimization.Benders.Basic`):
on any subset `P` of one-hot assignments where the recourse objective `v` is nonnegative, satisfies
`v xhat ≤ v x` whenever `x` agrees with `xhat` on `Finset.Icc 1 h`, and satisfies `v xhat ≤ M`
(`0 ≤ M`), the functional `lbbdOptCut h xhat (v xhat) M` is a valid Benders optimality cut for `v`
on `P`. -/
theorem isBendersCut_lbbdOptCut {h : ℕ} {P : Set (J → ℕ → ℝ)} {v : (J → ℕ → ℝ) → ℝ}
    {xhat : J → ℕ → ℝ} {M : ℝ}
    (hP : P ⊆ {x | IsOneHotAssignment h x}) (hHat : IsOneHotAssignment h xhat)
    (hVCongr : ∀ x ∈ P, (∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i) → v xhat ≤ v x)
    (hVNonneg : ∀ x ∈ P, 0 ≤ v x) (hMNonneg : 0 ≤ M) (hObjLe : v xhat ≤ M) :
    IsBendersCut P v (lbbdOptCut h xhat (v xhat) M) := by
  rw [Optimization.isBendersCut_iff]
  intro x hxP
  by_cases hAgree : ∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i
  · rw [lbbdOptCut_eq_of_agree hHat (hP hxP) hAgree]; exact hVCongr x hxP hAgree
  · push Not at hAgree
    exact (lbbdOptCut_le_zero_of_ne hHat (hP hxP) hAgree hMNonneg hObjLe).trans (hVNonneg x hxP)

/-- Horizon specialization `M = (h : ℝ)`: when the subproblem makespan satisfies `0 ≤ v x` on `P`
and `v xhat ≤ (h : ℝ)`, `lbbdOptCut h xhat (v xhat) (h : ℝ)` is a valid Benders optimality cut. -/
theorem isBendersCut_lbbdOptCut_horizon {h : ℕ} {P : Set (J → ℕ → ℝ)} {v : (J → ℕ → ℝ) → ℝ}
    {xhat : J → ℕ → ℝ}
    (hP : P ⊆ {x | IsOneHotAssignment h x}) (hHat : IsOneHotAssignment h xhat)
    (hVCongr : ∀ x ∈ P, (∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i) → v xhat ≤ v x)
    (hVNonneg : ∀ x ∈ P, 0 ≤ v x) (hVLeH : v xhat ≤ (h : ℝ)) :
    IsBendersCut P v (lbbdOptCut h xhat (v xhat) (h : ℝ)) :=
  isBendersCut_lbbdOptCut hP hHat hVCongr hVNonneg (Nat.cast_nonneg h) hVLeH

/-- Tightened horizon specialization `M = (h : ℝ) + 1`: when `0 ≤ v x` on `P` and
`v xhat ≤ (h : ℝ)`, choosing `M = (h : ℝ) + 1` yields a valid Benders optimality cut. -/
theorem isBendersCut_lbbdOptCut_horizon_succ {h : ℕ} {P : Set (J → ℕ → ℝ)}
    {v : (J → ℕ → ℝ) → ℝ} {xhat : J → ℕ → ℝ}
    (hP : P ⊆ {x | IsOneHotAssignment h x}) (hHat : IsOneHotAssignment h xhat)
    (hVCongr : ∀ x ∈ P, (∀ j : J, ∀ i ∈ Finset.Icc 1 h, x j i = xhat j i) → v xhat ≤ v x)
    (hVNonneg : ∀ x ∈ P, 0 ≤ v x) (hVLeH : v xhat ≤ (h : ℝ)) :
    IsBendersCut P v (lbbdOptCut h xhat (v xhat) ((h : ℝ) + 1)) :=
  isBendersCut_lbbdOptCut hP hHat hVCongr hVNonneg (by positivity) (by linarith)

/-- Sharpness counterexample when `M < v xhat`: on `J = Fin 1` and `h = 2`, if `v` evaluates to
`4` at `oneHotOfStart ![1]` and `1` at `oneHotOfStart ![2]`, choosing `M = 2 < 4` produces
`lbbdOptCut 2 xhat 4 2 x = 2 > 1 = v x`, violating `IsBendersCut`. -/
theorem exists_not_isBendersCut_lbbdOptCut_of_lt :
    ∃ (P : Set (Fin 1 → ℕ → ℝ)) (v : (Fin 1 → ℕ → ℝ) → ℝ) (xhat : Fin 1 → ℕ → ℝ) (M : ℝ),
      P ⊆ {x | IsOneHotAssignment 2 x} ∧ IsOneHotAssignment 2 xhat ∧
      (∀ x ∈ P, 0 ≤ v x) ∧ 0 ≤ M ∧ M < v xhat ∧
      ¬ IsBendersCut P v (lbbdOptCut 2 xhat (v xhat) M) := by
  let s₁ : Fin 1 → ℕ := ![1]
  let s₂ : Fin 1 → ℕ := ![2]
  let xhat : Fin 1 → ℕ → ℝ := oneHotOfStart s₁
  let x₂ : Fin 1 → ℕ → ℝ := oneHotOfStart s₂
  let P : Set (Fin 1 → ℕ → ℝ) := {xhat, x₂}
  let v : (Fin 1 → ℕ → ℝ) → ℝ := fun x ↦ if x 0 1 = 1 then 4 else 1
  have hHat : IsOneHotAssignment 2 xhat :=
    isOneHotAssignment_oneHotOfStart.mpr fun j ↦ by fin_cases j; simp [s₁]
  have hx₂ : IsOneHotAssignment 2 x₂ :=
    isOneHotAssignment_oneHotOfStart.mpr fun j ↦ by fin_cases j; simp [s₂]
  have hSub : P ⊆ {x | IsOneHotAssignment 2 x} := by rintro x (rfl | rfl) <;> assumption
  have hNonneg : ∀ x ∈ P, 0 ≤ v x := fun x _ ↦ by dsimp [v]; split_ifs <;> norm_num
  have hvHat : v xhat = 4 := by simp [v, xhat, s₁]
  have hv₂ : v x₂ = 1 := by simp [v, x₂, s₂]
  refine ⟨P, v, xhat, 2, hSub, hHat, hNonneg, by norm_num, by rw [hvHat]; norm_num, ?_⟩
  rw [Optimization.isBendersCut_iff]
  intro hCut
  have hAt₂ := hCut x₂ (Or.inr rfl)
  have hInner : ∑ j : Fin 1, ∑ i ∈ Finset.Icc 1 2, xhat j i * x₂ j i = 0 := by
    rw [Fin.sum_univ_one]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]; simp [xhat, x₂, s₁, s₂]
  rw [hvHat, hv₂, lbbdOptCut_apply, hInner] at hAt₂
  norm_num at hAt₂

end OptimalityCuts

/-! ### 5. Finite convergence and exact global optimality -/

section FiniteConvergence

/-- The set of discrete start-time assignments `s : J → ℕ` taking values in `Finset.Icc 1 h` is
finite over any finite task type `J`. -/
theorem finite_validStart (J : Type*) [Finite J] (h : ℕ) :
    {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 h}.Finite := by
  have hEq : {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 h} =
      {s : J → ℕ | ∀ j : J, s j ∈ (Finset.Icc 1 h : Set ℕ)} := by ext s; simp
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ Finset.finite_toSet (Finset.Icc 1 h)

section FintypeConvergence

variable {J : Type*} [Fintype J]

/-- Cardinality bound on discrete start-time assignments: at most `h ^ Fintype.card J` maps
`s : J → ℕ` satisfy `∀ j, s j ∈ Finset.Icc 1 h`. -/
theorem ncard_validStart_le (h : ℕ) :
    {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 h}.ncard ≤ h ^ Fintype.card J := by
  classical
  by_cases hh : h = 0
  · subst hh
    by_cases hJ : Nonempty J
    · rcases hJ with ⟨j₀⟩
      have hEmp : {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 0} = ∅ := by
        ext s; simp only [Set.mem_empty_iff_false, iff_false]
        intro hs; have hj := hs j₀; simp at hj
      rw [hEmp, Set.ncard_empty]; exact Nat.zero_le _
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hJ), pow_zero]
      have hSub : {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 0} ⊆ {fun _ ↦ 0} :=
        fun s _ ↦ Set.mem_singleton_iff.mpr (funext fun j ↦ (hJ ⟨j⟩).elim)
      exact (Set.ncard_le_ncard hSub (Set.finite_singleton _)).trans (by simp)
  · have hPos : 0 < h := Nat.pos_of_ne_zero hh
    let φ : (J → ℕ) → (J → Fin h) := fun s j ↦ ⟨(s j - 1) % h, Nat.mod_lt _ hPos⟩
    have hInj : Set.InjOn φ {s : J → ℕ | ∀ j : J, s j ∈ Finset.Icc 1 h} := by
      intro s₁ hs₁ s₂ hs₂ hEq; funext j
      have hj : (φ s₁ j).val = (φ s₂ j).val := congrArg Fin.val (congrFun hEq j)
      dsimp [φ] at hj
      obtain ⟨h1Lo, h1Hi⟩ := Finset.mem_Icc.mp (hs₁ j)
      obtain ⟨h2Lo, h2Hi⟩ := Finset.mem_Icc.mp (hs₂ j)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hj
      omega
    have hCardFin : (Set.univ : Set (J → Fin h)).ncard = h ^ Fintype.card J := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    rw [← hCardFin]
    exact Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hInj (Set.toFinite _)

/-- Finite-prefix cut-separation termination bound covering arbitrary `W_feas` (including
`W_feas = ∅`): any finite prefix `s : Fin K → J → ℕ` of infeasible iterates `s t ∈ W_master`
(`s t ∉ W_feas`) separated by feasibility or no-good cuts satisfies
`K ≤ W_master.ncard ≤ h ^ Fintype.card J`. -/
theorem lbbd_cut_prefix_card_le {h K : ℕ} {W_master W_feas : Set (J → ℕ)} {s : Fin K → J → ℕ}
    (hMasterValid : W_master ⊆ {s' : J → ℕ | ∀ j : J, s' j ∈ Finset.Icc 1 h})
    (hPrefixMem : ∀ t : Fin K, s t ∈ W_master) (hPrefixInfeas : ∀ t : Fin K, s t ∉ W_feas)
    (hPrefixCut : ∀ t u : Fin K, t < u →
      (∃ Inf : Finset J, Inf.Nonempty ∧ SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut h (oneHotOfStart (s t)) (oneHotOfStart (s u))) :
    K ≤ W_master.ncard ∧ W_master.ncard ≤ h ^ Fintype.card J := by
  have hMasterFin : W_master.Finite := (finite_validStart J h).subset hMasterValid
  have hDiffMem : ∀ t : Fin K, s t ∈ W_master \ W_feas :=
    fun t ↦ ⟨hPrefixMem t, hPrefixInfeas t⟩
  have hDiffFin : (W_master \ W_feas).Finite := hMasterFin.subset Set.sdiff_subset
  have hCardBound : W_master.ncard ≤ h ^ Fintype.card J :=
    (Set.ncard_le_ncard hMasterValid (finite_validStart J h)).trans (ncard_validStart_le h)
  have hExclude : ∀ t u : Fin K, t < u → s u ≠ s t := by
    intro t u htu hEq
    rcases hPrefixCut t u htu with ⟨Inf, hInfNe, hFC⟩ | hNGC
    · exact not_satisfiesFeasCut_self hInfNe (hEq ▸ hFC)
    · exact (satisfiesNoGoodCut_oneHotOfStart_iff (hMasterValid (hPrefixMem t))
        (hMasterValid (hPrefixMem u))).mp hNGC hEq
  have hInj : Function.Injective s := fun t u hEq ↦ by
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact (hExclude t u htu hEq.symm).elim
    · rfl
    · exact (hExclude u t hut hEq).elim
  have hFinK : (Set.univ : Set (Fin K)).ncard = K := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hPrefixLeDiff : K ≤ (W_master \ W_feas).ncard := by
    rw [← hFinK]
    exact Set.ncard_le_ncard_of_injOn s (fun t _ ↦ hDiffMem t) (fun t _ u _ hEq ↦ hInj hEq)
      hDiffFin
  exact ⟨hPrefixLeDiff.trans (Set.ncard_le_ncard Set.sdiff_subset hMasterFin), hCardBound⟩

/-- Finite convergence and exact optimality of feasibility-only LBBD (case $\alpha = 1$):
let `W_master ⊆ {s : J → ℕ | ∀ j, s j ∈ Finset.Icc 1 h}` be the master feasible region and
`W_feas` the set of subproblem-feasible start vectors. Suppose that whenever `W_feas` is nonempty,
the master solver produces iterates `s t ∈ W_master` minimizing `f_master` over all surviving
master solutions (hence bounded above by `f_master s'` on `W_feas`), and every subproblem-infeasible
iterate `s t ∉ W_feas` adds a valid feasibility cut `SatisfiesFeasCut` on a nonempty conflict set
`Inf` or a no-good cut `SatisfiesNoGoodCut` satisfied by all later iterates. Then either
`W_feas = ∅` or termination occurs at some `T ≤ W_master.ncard ≤ h ^ Fintype.card J` with
`s T ∈ W_feas` globally minimizing `f_master` on `W_feas`, and every feasible iterate is globally
optimal. -/
theorem lbbd_alpha_one_finite_optimal {h : ℕ}
    {W_master W_feas : Set (J → ℕ)} {f_master : (J → ℕ) → ℝ} {s : ℕ → J → ℕ}
    (hMasterValid : W_master ⊆ {s' : J → ℕ | ∀ j : J, s' j ∈ Finset.Icc 1 h})
    (hIterMem : ∀ t, W_feas.Nonempty → s t ∈ W_master)
    (hMasterMin : ∀ t, ∀ s' ∈ W_feas, f_master (s t) ≤ f_master s')
    (hFeasCutProgress : ∀ t, W_feas.Nonempty → s t ∉ W_feas → ∀ u, t < u →
      (∃ Inf : Finset J, Inf.Nonempty ∧ SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut h (oneHotOfStart (s t)) (oneHotOfStart (s u))) :
    W_master.ncard ≤ h ^ Fintype.card J ∧
      (W_feas = ∅ ∨ ∃ T ≤ W_master.ncard, s T ∈ W_feas ∧ IsMinOn f_master W_feas (s T)) ∧
      (∀ T, s T ∈ W_feas → IsMinOn f_master W_feas (s T)) := by
  have hMasterFin : W_master.Finite := (finite_validStart J h).subset hMasterValid
  have hCardBound : W_master.ncard ≤ h ^ Fintype.card J :=
    (Set.ncard_le_ncard hMasterValid (finite_validStart J h)).trans (ncard_validStart_le h)
  have hOpt : ∀ T, s T ∈ W_feas → IsMinOn f_master W_feas (s T) :=
    fun T _ s' hs' ↦ hMasterMin T s' hs'
  refine ⟨hCardBound, ?_, hOpt⟩
  by_cases hEmp : W_feas = ∅
  · exact Or.inl hEmp
  · right
    have hNe : W_feas.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmp
    let nonterm : Set ℕ := {t | s t ∉ W_feas}
    have hExclude : ∀ t u, t < u → t ∈ nonterm → s u ≠ s t := by
      intro t u htu ht hEq
      rcases hFeasCutProgress t hNe ht u htu with ⟨Inf, hInfNe, hFC⟩ | hNGC
      · exact not_satisfiesFeasCut_self hInfNe (hEq ▸ hFC)
      · exact (satisfiesNoGoodCut_oneHotOfStart_iff (hMasterValid (hIterMem t hNe))
          (hMasterValid (hIterMem u hNe))).mp hNGC hEq
    have hInj : Set.InjOn s nonterm := fun t ht u hu hEq ↦ by
      rcases lt_trichotomy t u with htu | rfl | hut
      · exact (hExclude t u htu ht hEq.symm).elim
      · rfl
      · exact (hExclude u t hut hu hEq).elim
    have hNontermFin : nonterm.Finite := hMasterFin.of_injOn (fun t _ ↦ hIterMem t hNe) hInj
    have hNontermCard : nonterm.ncard ≤ W_master.ncard :=
      Set.ncard_le_ncard_of_injOn s (fun t _ ↦ hIterMem t hNe) hInj hMasterFin
    by_contra hNo; push Not at hNo
    have hSubRange : (Finset.range (W_master.ncard + 1) : Set ℕ) ⊆ nonterm := fun t ht hFeasT ↦
      hNo t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht))) hFeasT (hOpt t hFeasT)
    have hRangeLe := Set.ncard_le_ncard hSubRange hNontermFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hRangeLe
    omega

/-- Finite convergence and exact global optimality of combined feasibility-and-optimality LBBD
(case $\alpha < 1$): suppose `(s t, q t)` is a master iterate sequence with
`s t ∈ W_master ⊆ {s' | ∀ j, s' j ∈ Finset.Icc 1 h}` and `0 ≤ w_sub` such that:
- `(s t, q t)` minimizes `f_master s' + w_sub * q'` over all `(s', objSub s')` with `s' ∈ W_feas`;
- whenever `s t ∉ W_feas`, every later iterate `s u` (`t < u`) satisfies either a feasibility cut
  `SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))` (`Inf.Nonempty`) or the no-good cut
  `SatisfiesNoGoodCut h (oneHotOfStart (s t)) (oneHotOfStart (s u))`;
- whenever `s t ∈ W_feas` and `q t < objSub (s t)`, every later iterate `(s u, q u)` (`t < u`)
  satisfies `SatisfiesOptCut h (oneHotOfStart (s t)) (objSub (s t)) M (oneHotOfStart (s u)) (q u)`.

Then:
1. `s` is injective on non-terminal steps `nonterm = {t | ¬ (s t ∈ W_feas ∧ objSub (s t) ≤ q t)}`;
2. `nonterm` is finite with `nonterm.ncard ≤ W_master.ncard ≤ h ^ Fintype.card J`;
3. termination occurs at some `T ≤ W_master.ncard` with `s T ∈ W_feas`, `objSub (s T) ≤ q T`, and
   `IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T)`;
4. every terminated iterate `T` (`s T ∈ W_feas ∧ objSub (s T) ≤ q T`) globally minimizes the true
   combined objective `fun s' ↦ f_master s' + w_sub * objSub s'` over `W_feas`. -/
theorem lbbd_finite_convergence_optimal {h : ℕ}
    {W_master W_feas : Set (J → ℕ)} {f_master objSub : (J → ℕ) → ℝ} {w_sub M : ℝ}
    {s : ℕ → J → ℕ} {q : ℕ → ℝ}
    (hMasterValid : W_master ⊆ {s' : J → ℕ | ∀ j : J, s' j ∈ Finset.Icc 1 h})
    (hwSub : 0 ≤ w_sub) (hIterMem : ∀ t, s t ∈ W_master)
    (hMasterMin : ∀ t, ∀ s' ∈ W_feas,
      f_master (s t) + w_sub * q t ≤ f_master s' + w_sub * objSub s')
    (hFeasCut : ∀ t, s t ∉ W_feas → ∀ u, t < u →
      (∃ Inf : Finset J, Inf.Nonempty ∧ SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut h (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hOptCut : ∀ t, s t ∈ W_feas → q t < objSub (s t) → ∀ u, t < u →
      SatisfiesOptCut h (oneHotOfStart (s t)) (objSub (s t)) M (oneHotOfStart (s u)) (q u)) :
    let nonterm : Set ℕ := {t | ¬ (s t ∈ W_feas ∧ objSub (s t) ≤ q t)}
    Set.InjOn s nonterm ∧ nonterm.Finite ∧
      nonterm.ncard ≤ W_master.ncard ∧ W_master.ncard ≤ h ^ Fintype.card J ∧
      (∃ T ≤ W_master.ncard, s T ∈ W_feas ∧ objSub (s T) ≤ q T ∧
        IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T)) ∧
      (∀ T, s T ∈ W_feas → objSub (s T) ≤ q T →
        IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T)) := by
  intro nonterm
  have hStepExclude : ∀ t u, t < u → t ∈ nonterm → u ∈ nonterm → s u ≠ s t := by
    intro t u htu ht hu hEq
    by_cases htFeas : s t ∈ W_feas
    · have htGap : q t < objSub (s t) := lt_of_not_ge fun hGe ↦ ht ⟨htFeas, hGe⟩
      have hSat := hOptCut t htFeas htGap u htu
      rw [hEq, satisfiesOptCut_iff,
        lbbdOptCut_self (isOneHotAssignment_oneHotOfStart.mpr (hMasterValid (hIterMem t)))] at hSat
      exact hu ⟨hEq ▸ htFeas, hEq ▸ hSat⟩
    · rcases hFeasCut t htFeas u htu with ⟨Inf, hInfNe, hFC⟩ | hNGC
      · exact not_satisfiesFeasCut_self hInfNe (hEq ▸ hFC)
      · exact (satisfiesNoGoodCut_oneHotOfStart_iff (hMasterValid (hIterMem t))
          (hMasterValid (hIterMem u))).mp hNGC hEq
  have hInj : Set.InjOn s nonterm := fun t ht u hu hEq ↦ by
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact (hStepExclude t u htu ht hu hEq.symm).elim
    · rfl
    · exact (hStepExclude u t hut hu ht hEq).elim
  have hMasterFin : W_master.Finite := (finite_validStart J h).subset hMasterValid
  have hNontermFin : nonterm.Finite := hMasterFin.of_injOn (fun t _ ↦ hIterMem t) hInj
  have hNontermCard : nonterm.ncard ≤ W_master.ncard :=
    Set.ncard_le_ncard_of_injOn s (fun t _ ↦ hIterMem t) hInj hMasterFin
  have hCardBound : W_master.ncard ≤ h ^ Fintype.card J :=
    (Set.ncard_le_ncard hMasterValid (finite_validStart J h)).trans (ncard_validStart_le h)
  have hOpt : ∀ T, s T ∈ W_feas → objSub (s T) ≤ q T →
      IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T) := fun T _ hLe s' hs' ↦ by
    change f_master (s T) + w_sub * objSub (s T) ≤ f_master s' + w_sub * objSub s'
    linarith [mul_le_mul_of_nonneg_left hLe hwSub, hMasterMin T s' hs']
  have hEx : ∃ T ≤ W_master.ncard, s T ∈ W_feas ∧ objSub (s T) ≤ q T ∧
      IsMinOn (fun s' ↦ f_master s' + w_sub * objSub s') W_feas (s T) := by
    by_contra hNo; push Not at hNo
    have hSubRange : (Finset.range (W_master.ncard + 1) : Set ℕ) ⊆ nonterm :=
      fun t ht ⟨hFeasT, hLeT⟩ ↦
        hNo t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht)))
          hFeasT hLeT (hOpt t hFeasT hLeT)
    have hRangeLe := Set.ncard_le_ncard hSubRange hNontermFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hRangeLe
    omega
  exact ⟨hInj, hNontermFin, hNontermCard, hCardBound, hEx, hOpt⟩

/-- Concrete non-vacuity witness on `J = Fin 2` and `h = 4` (`M = 5`, `w_sub = 1`) demonstrating
joint satisfiability of all hypotheses of `lbbd_finite_convergence_optimal` on a 3-step LBBD
execution:
- At `t = 0`, iterate `s₀ = ![1, 2]` is infeasible because `s₀ 0 = 1`, and is pruned by the strict
  minimal conflict set `Inf₀ = {0}` (cutting both `![1, 2]` and `![1, 3]` at once).
- At `t = 1`, iterate `(s₁, q₁) = (![2, 3], 0)` is feasible with suboptimal subproblem makespan
  `objSub s₁ = 4 > 0 = q₁`, generating a Big-$M$ optimality cut (`M = 5 = h + 1`).
- At `t = 2`, iterate `(s₂, q₂) = (![3, 4], 3)` is feasible with tight `objSub s₂ = 3 = q₂`,
  terminating at the unique global minimum `2 + 1 * 3 = 5 < 6 = 2 + 1 * 4` on `W_feas`. -/
theorem exists_lbbd_trace_witness_fin2 :
    ∃ (W_master W_feas : Set (Fin 2 → ℕ)) (f_master objSub : (Fin 2 → ℕ) → ℝ)
      (s : ℕ → Fin 2 → ℕ) (q : ℕ → ℝ) (Inf₀ : Finset (Fin 2)),
      W_master ⊆ {s' : Fin 2 → ℕ | ∀ j : Fin 2, s' j ∈ Finset.Icc 1 4} ∧ W_feas ⊆ W_master ∧
      Inf₀.Nonempty ∧ Inf₀.card < Fintype.card (Fin 2) ∧
      IsMinimalConflictSet (fun s' ↦ s' ∈ W_feas) (s 0) Inf₀ ∧ s 0 ∉ W_feas ∧
      s 1 ∈ W_feas ∧ q 1 < objSub (s 1) ∧
      s 2 ∈ W_feas ∧ objSub (s 2) ≤ q 2 ∧
      IsMinOn (fun s' ↦ f_master s' + 1 * objSub s') W_feas (s 2) ∧
      f_master (s 2) + 1 * objSub (s 2) < f_master (s 1) + 1 * objSub (s 1) := by
  let s₀ : Fin 2 → ℕ := ![1, 2]
  let s₀' : Fin 2 → ℕ := ![1, 3]
  let s₁ : Fin 2 → ℕ := ![2, 3]
  let s₂ : Fin 2 → ℕ := ![3, 4]
  let W_master : Set (Fin 2 → ℕ) := {s₀, s₀', s₁, s₂}
  let W_feas : Set (Fin 2 → ℕ) := {s₁, s₂}
  let f_master : (Fin 2 → ℕ) → ℝ := fun s' ↦ if s' 0 = 1 then 0 else 2
  let objSub : (Fin 2 → ℕ) → ℝ := fun s' ↦ if s' 0 = 2 then 4 else 3
  let sSeq : ℕ → Fin 2 → ℕ := fun t ↦ if t = 0 then s₀ else if t = 1 then s₁ else s₂
  let qSeq : ℕ → ℝ := fun t ↦ if t ≤ 1 then 0 else 3
  let Inf₀ : Finset (Fin 2) := {0}
  have hs₀ : ∀ j, s₀ j ∈ Finset.Icc 1 4 := fun j ↦ by fin_cases j <;> simp [s₀]
  have hs₀' : ∀ j, s₀' j ∈ Finset.Icc 1 4 := fun j ↦ by fin_cases j <;> simp [s₀']
  have hs₁ : ∀ j, s₁ j ∈ Finset.Icc 1 4 := fun j ↦ by fin_cases j <;> simp [s₁]
  have hs₂ : ∀ j, s₂ j ∈ Finset.Icc 1 4 := fun j ↦ by fin_cases j <;> simp [s₂]
  have hMasterValid : W_master ⊆ {s' : Fin 2 → ℕ | ∀ j : Fin 2, s' j ∈ Finset.Icc 1 4} := by
    rintro s' (rfl | rfl | rfl | rfl) <;> assumption
  have hFeasSub : W_feas ⊆ W_master := by
    rintro s' (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hInfNe : Inf₀.Nonempty := Finset.singleton_nonempty 0
  have hMinConf : IsMinimalConflictSet (fun s' ↦ s' ∈ W_feas) (sSeq 0) Inf₀ := by
    rw [isMinimalConflictSet_iff]
    refine ⟨isConflictSet_iff.mpr ?_, fun j hj ↦ ?_⟩
    · rintro s' hs' (rfl | rfl) <;>
        (have h0 := hs' 0 (Finset.mem_singleton_self 0); norm_num [sSeq, s₀, s₁, s₂] at h0)
    · rw [Finset.mem_singleton.mp hj]
      have hEr : Inf₀.erase 0 = ∅ := by decide
      rw [hEr, isConflictSet_iff]
      exact fun hC ↦ hC s₁ (by simp) (Or.inl rfl)
  have hs0NotFeas : sSeq 0 ∉ W_feas := by
    rintro (hEq | hEq) <;> (have h0 := congrFun hEq 0; norm_num [sSeq, s₀, s₁, s₂] at h0)
  have hIterMem : ∀ t, sSeq t ∈ W_master := fun t ↦ by
    dsimp [sSeq]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hMasterMin : ∀ t, ∀ s' ∈ W_feas,
      f_master (sSeq t) + (1 : ℝ) * qSeq t ≤ f_master s' + (1 : ℝ) * objSub s' := by
    intro t s' hs'
    rcases hs' with rfl | rfl <;>
      (by_cases ht0 : t = 0
       · subst ht0; norm_num [sSeq, qSeq, f_master, objSub, s₀, s₁, s₂]
       · by_cases ht1 : t = 1
         · subst ht1; norm_num [sSeq, qSeq, f_master, objSub, s₁, s₂]
         · have hle : ¬ t ≤ 1 := by omega
           norm_num [sSeq, qSeq, f_master, objSub, s₁, s₂, ht0, ht1, hle])
  have hFeasCut : ∀ t, sSeq t ∉ W_feas → ∀ u, t < u →
      (∃ Inf : Finset (Fin 2), Inf.Nonempty ∧
        SatisfiesFeasCut (sSeq t) Inf (oneHotOfStart (sSeq u))) ∨
      SatisfiesNoGoodCut 4 (oneHotOfStart (sSeq t)) (oneHotOfStart (sSeq u)) := by
    intro t htNot u htu
    have ht0 : t = 0 := by
      by_contra hne0
      by_cases ht1 : t = 1 <;> exact htNot (by simp [sSeq, hne0, ht1, W_feas])
    subst ht0; left
    refine ⟨Inf₀, hInfNe, (satisfiesFeasCut_oneHotOfStart_iff hInfNe).mpr ⟨0, by simp [Inf₀], ?_⟩⟩
    by_cases hu1 : u = 1 <;> simp [sSeq, s₀, s₁, s₂, hu1, htu.ne']
  have hOptCut : ∀ t, sSeq t ∈ W_feas → qSeq t < objSub (sSeq t) → ∀ u, t < u →
      SatisfiesOptCut 4 (oneHotOfStart (sSeq t)) (objSub (sSeq t)) 5
        (oneHotOfStart (sSeq u)) (qSeq u) := by
    intro t htFeas htGap u htu
    have ht1 : t = 1 := by
      by_cases ht0 : t = 0
      · exact (hs0NotFeas (ht0 ▸ htFeas)).elim
      · by_cases ht1 : t = 1
        · exact ht1
        · have hle : ¬ t ≤ 1 := by omega
          have hNotLt : ¬ (qSeq t < objSub (sSeq t)) := by
            norm_num [sSeq, qSeq, objSub, s₂, ht0, ht1, hle]
          exact (hNotLt htGap).elim
    subst ht1
    have hsuEq : sSeq u = s₂ := by simp [sSeq, show u ≠ 0 by omega, show u ≠ 1 by omega]
    have hquEq : qSeq u = 3 := by simp [qSeq, show ¬ u ≤ 1 by omega]
    rw [hsuEq, hquEq]
    exact satisfiesOptCut_of_ne (isOneHotAssignment_oneHotOfStart.mpr hs₁)
      (isOneHotAssignment_oneHotOfStart.mpr hs₂) ⟨0, 2, by decide, by norm_num [sSeq, s₁, s₂]⟩
      (by norm_num) (by norm_num [sSeq, objSub, s₁]) (by norm_num)
  have hConv := lbbd_finite_convergence_optimal
    hMasterValid (by norm_num : (0 : ℝ) ≤ 1) hIterMem hMasterMin hFeasCut hOptCut
  have hq2Le : objSub (sSeq 2) ≤ qSeq 2 := by norm_num [sSeq, qSeq, objSub, s₂]
  refine ⟨W_master, W_feas, f_master, objSub, sSeq, qSeq, Inf₀,
    hMasterValid, hFeasSub, hInfNe, by decide, hMinConf, hs0NotFeas,
    Or.inl rfl, by norm_num [sSeq, qSeq, objSub, s₁], Or.inr rfl, hq2Le,
    hConv.2.2.2.2.2 2 (Or.inr rfl) hq2Le, by norm_num [sSeq, f_master, objSub, s₁, s₂]⟩

end FintypeConvergence

end FiniteConvergence

end Papers.arxiv_2601_06542
