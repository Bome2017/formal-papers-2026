module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Crasmaru, "Two-Thread Coverage MCTS
   for SAT and XSAT", arXiv:2607.15834, https://arxiv.org/abs/2607.15834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2607_15834.ClausesAndFlips

/-!
# Two-Thread Hypercube Coverage, Radius Sharpness, Ball Volumes, and Planted XOR-SAT

This module formalizes the geometric coverage theory, Hamming-ball volume identities, radius
sharpness constructions, and planted XOR-SAT benchmark model of Marcel Crasmaru, *Two-Thread
Coverage MCTS for SAT and XSAT* (`arXiv:2607.15834`) under standard Lean axioms:

1. **Pointwise antipodal distance bounds and hypercube coverage**: the inequality
   $\min(d_H(\sigma, \tau), d_H(\bar{\sigma}, \tau)) \le \lfloor n / 2 \rfloor$ in both integer
   division and real-floor forms, the two-thread satisfiability coverage theorem (`coverage`),
   its `allTrueAssign`/`allFalseAssign` specialization with coordinate-count characterizations,
   and equivalent duplicate-free variable-flip and hypercube-walk reachability formulations.
2. **Antipodal Hamming-ball covering and two-thread explored-set guarantees**: covering of the
   Boolean hypercube $\{0, 1\}^n$ by the union of closed radius-$\lfloor n / 2 \rfloor$ Hamming
   balls (`TauCeti.hammingBall`) around $\sigma$ and $\bar{\sigma}$, and two-thread explored-set
   satisfaction guarantees (`two_thread_coverage_hammingBall`, `two_thread_coverage`, and
   `two_thread_coverage_allTrue_allFalse`).
3. **Radius sharpness and point-isolating CNF formulas**: explicit equator assignments
   `equatorAssign` attaining Hamming distance $\lfloor n / 2 \rfloor$ from $\sigma$,
   point-excluding OR clauses `forbidClause` and point-isolating formulas `uniqueSatFormula`
   satisfied uniquely by a prescribed assignment, strict failure of coverage for every radius
   $r < \lfloor n / 2 \rfloor$, and the exact covering equivalence
   `hammingBall_union_complAssign_eq_univ_iff`.
4. **Exact hypercube Hamming-ball volume geometry**: binomial-sum cardinality formulas, exact
   partition and volume $2^{2m}$ in odd dimensions $n = 2m + 1$, equatorial overlap of size
   $\binom{2m}{m}$ and doubled-volume identity $2 |B(\sigma, m)| = 2^{2m} + \binom{2m}{m}$ in even
   dimensions $n = 2m$, and the exponential lower bound
   $2^{n - 1} \le |B(\sigma, \lfloor n / 2 \rfloor)|$ for all $1 \le n$.
5. **Planted $k$-XOR-SAT generation and uniform polarity equidistance**: planted XOR clause signing
   `mkPlantedXorClause` and 3-XOR specialization `mkPlanted3XorClause` under a hidden assignment
   $A$, planted formulas `mkPlantedXorFormula` with guaranteed satisfiability and two-thread
   $\lfloor n / 2 \rfloor$-flip coverage, exact average polarity equidistance across all
   $A \in \{0, 1\}^n$, and a concrete four-variable planted 3-XOR-SAT witness.

## Main declarations

* `Papers.arxiv_2607_15834.min_hammingDist_complAssign_le_half`,
  `Papers.arxiv_2607_15834.min_hammingDist_complAssign_le_floor_half`,
  `Papers.arxiv_2607_15834.coverage`, `Papers.arxiv_2607_15834.coverage_allTrue_allFalse`,
  `Papers.arxiv_2607_15834.exists_nodup_flips_le_half_satisfies`,
  `Papers.arxiv_2607_15834.exists_hypercubeWalk_le_half_satisfies`: antipodal distance bounds,
  satisfiability coverage, and flip/walk reachability within $\lfloor n / 2 \rfloor$ steps.
* `Papers.arxiv_2607_15834.hammingBall_union_complAssign_eq_univ`,
  `Papers.arxiv_2607_15834.hammingBall_allTrue_union_allFalse_eq_univ`,
  `Papers.arxiv_2607_15834.two_thread_coverage_hammingBall`,
  `Papers.arxiv_2607_15834.two_thread_coverage`,
  `Papers.arxiv_2607_15834.two_thread_coverage_allTrue_allFalse`: antipodal Hamming-ball covering
  and two-thread explored-set coverage corollaries.
* `Papers.arxiv_2607_15834.equatorAssign`, `Papers.arxiv_2607_15834.forbidClause`,
  `Papers.arxiv_2607_15834.uniqueSatFormula`,
  `Papers.arxiv_2607_15834.uniqueSatFormula_satisfies_iff`,
  `Papers.arxiv_2607_15834.exists_isSatisfiable_forall_satisfies_lt_hammingDist`,
  `Papers.arxiv_2607_15834.hammingBall_union_complAssign_eq_univ_iff`: equator attainment,
  unique-solution CNF construction, and sharpness of the $\lfloor n / 2 \rfloor$ radius bound.
* `Papers.arxiv_2607_15834.card_hammingBall_eq_sum_choose`,
  `Papers.arxiv_2607_15834.disjoint_hammingBall_complAssign_odd`,
  `Papers.arxiv_2607_15834.card_hammingBall_half_odd`,
  `Papers.arxiv_2607_15834.hammingBall_inter_complAssign_even`,
  `Papers.arxiv_2607_15834.two_mul_card_hammingBall_half_even`,
  `Papers.arxiv_2607_15834.two_pow_pred_le_card_hammingBall_half`: exact odd/even Hamming-ball
  volumes and exponential lower bound.
* `Papers.arxiv_2607_15834.mkPlantedXorClause`, `Papers.arxiv_2607_15834.mkPlanted3XorClause`,
  `Papers.arxiv_2607_15834.mkPlantedXorFormula`,
  `Papers.arxiv_2607_15834.mkPlantedXorFormula_isSatisfiable`,
  `Papers.arxiv_2607_15834.mkPlantedXorFormula_coverage_allTrue_allFalse`,
  `Papers.arxiv_2607_15834.sum_hammingDist_allTrueAssign_eq_sum_allFalseAssign`,
  `Papers.arxiv_2607_15834.two_mul_sum_hammingDist_allTrueAssign`: planted XOR-SAT satisfiability,
  two-thread coverage, and uniform polarity equidistance.

## Source correspondence

* `\label{sec:intro}` (two-thread $\lfloor n / 2 \rfloor$-flip reachability):
  `exists_nodup_flips_le_half_satisfies`, `exists_hypercubeWalk_le_half_satisfies`.
* `\label{sec:coverage}`: `min_hammingDist_complAssign_le_half`,
  `nat_floor_half_eq_div_two`, `int_floor_half_eq_div_two`,
  `min_hammingDist_complAssign_le_floor_half`, `hammingDist_le_half_or_complAssign_le_half`,
  `coverage`, `hammingDist_allFalseAssign_eq_card_true`,
  `hammingDist_allTrueAssign_eq_card_false`, `coverage_allTrue_allFalse`.
* `\label{sec:coverage}`: `hammingBall_union_complAssign_eq_univ`,
  `hammingBall_allTrue_union_allFalse_eq_univ`, `two_thread_coverage_hammingBall`,
  `two_thread_coverage`, `two_thread_coverage_allTrue_allFalse`.
* `\label{sec:coverage}` (`What the theorem is not` — covering, sharpness, and ball volume):
  `equatorAssign`, `hammingDist_equatorAssign`, `min_hammingDist_complAssign_equatorAssign`,
  `forbidClause`, `forbidClause_eval_eq_false_iff`, `uniqueSatFormula`,
  `uniqueSatFormula_satisfies_iff`, `hammingBall_union_complAssign_ne_univ_of_lt`,
  `exists_isSatisfiable_forall_satisfies_lt_hammingDist`,
  `hammingBall_union_complAssign_eq_univ_iff`, `card_hammingBall_eq_sum_choose`,
  `disjoint_hammingBall_complAssign_odd`, `card_hammingBall_half_odd`,
  `hammingBall_inter_complAssign_even`, `two_mul_card_hammingBall_half_even`,
  `two_pow_pred_le_card_hammingBall_half`.
* `\label{sec:results}` (Subsection 5.3, Planted 3-XOR-SAT and polarity equidistance):
  `mkPlantedXorClause`, `mkPlantedXorClause_eval_self`, `mkPlanted3XorClause`,
  `mkPlanted3XorClause_eval_self`, `mkPlantedXorFormula`,
  `mkPlantedXorFormula_satisfies_self`, `mkPlantedXorFormula_isSatisfiable`,
  `mkPlantedXorFormula_coverage_allTrue_allFalse`,
  `sum_hammingDist_complAssign_eq_sum_hammingDist`,
  `sum_hammingDist_allTrueAssign_eq_sum_allFalseAssign`,
  `two_mul_sum_hammingDist_eq_mul_two_pow`, `two_mul_sum_hammingDist_allTrueAssign`,
  `planted3XorExampleFormula`, `planted3XorExampleFormula_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15834

/-! ### 1. Pointwise hypercube coverage, polarity counts, and flip/walk reachability -/

section CoverageTheorem

/-- For every assignment pair `σ, τ : Fin n → Bool`, the smaller of the Hamming distances from `σ`
and from its bitwise complement `complAssign σ` to `τ` is at most `n / 2`. -/
theorem min_hammingDist_complAssign_le_half {n : ℕ} (σ τ : Fin n → Bool) :
    min (hammingDist σ τ) (hammingDist (complAssign σ) τ) ≤ n / 2 := by
  have hsum := hammingDist_add_hammingDist_complAssign σ τ
  omega

/-- At least one of `σ` and `complAssign σ` lies within Hamming distance `n / 2` of `τ`. -/
theorem hammingDist_le_half_or_complAssign_le_half {n : ℕ} (σ τ : Fin n → Bool) :
    hammingDist σ τ ≤ n / 2 ∨ hammingDist (complAssign σ) τ ≤ n / 2 :=
  min_le_iff.mp (min_hammingDist_complAssign_le_half σ τ)

/-- The natural-number floor `⌊(n : ℝ) / 2⌋₊` coincides with integer division `n / 2`. -/
theorem nat_floor_half_eq_div_two (n : ℕ) : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
  apply le_antisymm
  · have hmul : (n : ℝ) < (2 : ℝ) * ((n / 2 : ℕ) + 1) := by
      exact_mod_cast (by omega : n < 2 * (n / 2 + 1))
    have hlt : ⌊(n : ℝ) / 2⌋₊ < n / 2 + 1 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      linarith
    omega
  · refine Nat.le_floor ?_
    have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hreal : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

/-- The integer floor `⌊(n : ℝ) / 2⌋` coincides with `(n / 2 : ℤ)`. -/
theorem int_floor_half_eq_div_two (n : ℕ) : ⌊(n : ℝ) / 2⌋ = (n / 2 : ℕ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hlt : n < 2 * (n / 2 + 1) := by omega
  have hreal_le : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hreal_lt : (n : ℝ) < (2 : ℝ) * ((n / 2 : ℕ) + 1) := by exact_mod_cast hlt
  constructor <;> linarith

/-- Real-valued floor formulation of the antipodal Hamming-distance bound:
`(min (hammingDist σ τ) (hammingDist (complAssign σ) τ) : ℝ) ≤ ⌊(n : ℝ) / 2⌋`. -/
theorem min_hammingDist_complAssign_le_floor_half {n : ℕ} (σ τ : Fin n → Bool) :
    (min (hammingDist σ τ) (hammingDist (complAssign σ) τ) : ℝ) ≤
      (⌊(n : ℝ) / 2⌋ : ℝ) := by
  rw [int_floor_half_eq_div_two, Int.cast_natCast]
  exact_mod_cast min_hammingDist_complAssign_le_half σ τ

/-- **Coverage theorem**: if a Boolean formula `F : Formula n` is satisfiable, then for any
assignment `σ : Fin n → Bool`, there exists a satisfying assignment `τ` of `F` whose minimum
Hamming distance to `σ` and `complAssign σ` is at most `n / 2`. -/
theorem coverage {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (hF : F.IsSatisfiable) :
    ∃ τ : Fin n → Bool,
      F.Satisfies τ ∧ min (hammingDist σ τ) (hammingDist (complAssign σ) τ) ≤ n / 2 := by
  obtain ⟨τ, hτ⟩ := (Formula.isSatisfiable_iff F).mp hF
  exact ⟨τ, hτ, min_hammingDist_complAssign_le_half σ τ⟩

/-- The Hamming distance from `allFalseAssign n` to `τ` equals the number of coordinates at which
`τ` evaluates to `true`. -/
theorem hammingDist_allFalseAssign_eq_card_true {n : ℕ} (τ : Fin n → Bool) :
    hammingDist (allFalseAssign n) τ = (Finset.univ.filter (fun i : Fin n ↦ τ i = true)).card := by
  rw [hammingDist]
  congr 1
  ext i
  cases τ i <;> simp

/-- The Hamming distance from `allTrueAssign n` to `τ` equals the number of coordinates at which
`τ` evaluates to `false`. -/
theorem hammingDist_allTrueAssign_eq_card_false {n : ℕ} (τ : Fin n → Bool) :
    hammingDist (allTrueAssign n) τ = (Finset.univ.filter (fun i : Fin n ↦ τ i = false)).card := by
  rw [hammingDist]
  congr 1
  ext i
  cases τ i <;> simp

/-- Specialization of `coverage` to the All-True and All-False starting assignments: every
satisfiable formula `F : Formula n` admits a satisfying assignment `τ` within Hamming distance
`n / 2` of either `allTrueAssign n` or `allFalseAssign n`. -/
theorem coverage_allTrue_allFalse {n : ℕ} (F : Formula n) (hF : F.IsSatisfiable) :
    ∃ τ : Fin n → Bool,
      F.Satisfies τ ∧
        min (hammingDist (allTrueAssign n) τ) (hammingDist (allFalseAssign n) τ) ≤ n / 2 := by
  obtain ⟨τ, hτ, hdist⟩ := coverage F (allTrueAssign n) hF
  rw [complAssign_allTrueAssign] at hdist
  exact ⟨τ, hτ, hdist⟩

/-- Duplicate-free variable-flip reachability form of two-thread coverage: if `F` is satisfiable,
then for every starting assignment `σ` there exists a duplicate-free flip list `flips` of length
at most `n / 2` reaching a satisfying assignment from `σ` or from `complAssign σ`. -/
theorem exists_nodup_flips_le_half_satisfies {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    (hF : F.IsSatisfiable) :
    ∃ flips : List (Fin n),
      flips.Nodup ∧ flips.length ≤ n / 2 ∧
        (F.Satisfies (applyFlips σ flips) ∨ F.Satisfies (applyFlips (complAssign σ) flips)) := by
  obtain ⟨τ, hτ, hmin⟩ := coverage F σ hF
  rcases min_le_iff.mp hmin with hσ | hcompl
  · obtain ⟨flips, hnodup, hlen, happly⟩ := exists_nodup_flips_eq_and_length_eq_hammingDist σ τ
    exact ⟨flips, hnodup, hlen.trans_le hσ, Or.inl (happly ▸ hτ)⟩
  · obtain ⟨flips, hnodup, hlen, happly⟩ :=
      exists_nodup_flips_eq_and_length_eq_hammingDist (complAssign σ) τ
    exact ⟨flips, hnodup, hlen.trans_le hcompl, Or.inr (happly ▸ hτ)⟩

/-- Hypercube-walk reachability form of two-thread coverage: if `F` is satisfiable, then for every
starting assignment `σ` there exists an assignment `τ` satisfying `F` together with a walk of
length at most `n / 2` in `SimpleGraph.hypercubeGraph n` to `τ` starting from `σ` or from
`complAssign σ`. -/
theorem exists_hypercubeWalk_le_half_satisfies {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    (hF : F.IsSatisfiable) :
    ∃ τ : Fin n → Bool,
      F.Satisfies τ ∧
        ((∃ w : (SimpleGraph.hypercubeGraph n).Walk σ τ, w.length ≤ n / 2) ∨
          ∃ w : (SimpleGraph.hypercubeGraph n).Walk (complAssign σ) τ, w.length ≤ n / 2) := by
  obtain ⟨flips, -, hlen, hsat | hsat⟩ := exists_nodup_flips_le_half_satisfies F σ hF
  · refine ⟨applyFlips σ flips, hsat, Or.inl ⟨walkOfFlips σ flips, ?_⟩⟩
    rwa [length_walkOfFlips]
  · refine ⟨applyFlips (complAssign σ) flips, hsat,
      Or.inr ⟨walkOfFlips (complAssign σ) flips, ?_⟩⟩
    rwa [length_walkOfFlips]

end CoverageTheorem

/-! ### 2. Antipodal Hamming-ball covering and two-thread explored-set corollaries -/

section TwoThreadCoverage

/-- Closed Hamming balls of radius `n / 2` around `σ` and `complAssign σ` jointly cover the entire
Boolean hypercube `Fin n → Bool`. -/
theorem hammingBall_union_complAssign_eq_univ {n : ℕ} (σ : Fin n → Bool) :
    TauCeti.hammingBall σ (n / 2) ∪ TauCeti.hammingBall (complAssign σ) (n / 2) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun τ ↦ ?_
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall]
  exact hammingDist_le_half_or_complAssign_le_half σ τ

/-- Closed Hamming balls of radius `n / 2` around `allTrueAssign n` and `allFalseAssign n` jointly
cover the entire Boolean hypercube `Fin n → Bool`. -/
theorem hammingBall_allTrue_union_allFalse_eq_univ (n : ℕ) :
    TauCeti.hammingBall (allTrueAssign n) (n / 2) ∪
        TauCeti.hammingBall (allFalseAssign n) (n / 2) =
      Finset.univ := by
  rw [← complAssign_allTrueAssign]
  exact hammingBall_union_complAssign_eq_univ (allTrueAssign n)

/-- **Two-thread Hamming-ball coverage**: for any satisfiable formula `F : Formula n` and starting
assignment `σ : Fin n → Bool`, the union of the closed radius-`(n / 2)` Hamming balls around `σ`
and `complAssign σ` contains at least one satisfying assignment of `F`. -/
theorem two_thread_coverage_hammingBall {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    (hF : F.IsSatisfiable) :
    ∃ τ ∈ TauCeti.hammingBall σ (n / 2) ∪ TauCeti.hammingBall (complAssign σ) (n / 2),
      F.Satisfies τ := by
  obtain ⟨τ, hτ⟩ := (Formula.isSatisfiable_iff F).mp hF
  refine ⟨τ, ?_, hτ⟩
  rw [hammingBall_union_complAssign_eq_univ]
  exact Finset.mem_univ τ

/-- **Two-thread explored-set coverage**: if two search processes starting at `σ` and
`complAssign σ` explore sets `E₁` and `E₂` containing all assignments within Hamming distance
`n / 2` of their respective starts, then `E₁ ∪ E₂` contains at least one satisfying assignment of
any satisfiable formula `F`. -/
theorem two_thread_coverage {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    {E₁ E₂ : Set (Fin n → Bool)}
    (hE₁ : ∀ τ, hammingDist σ τ ≤ n / 2 → τ ∈ E₁)
    (hE₂ : ∀ τ, hammingDist (complAssign σ) τ ≤ n / 2 → τ ∈ E₂)
    (hF : F.IsSatisfiable) :
    ∃ τ ∈ E₁ ∪ E₂, F.Satisfies τ := by
  obtain ⟨τ, hmem, hτ⟩ := two_thread_coverage_hammingBall F σ hF
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall] at hmem
  exact ⟨τ, hmem.imp (hE₁ τ) (hE₂ τ), hτ⟩

/-- All-True / All-False specialization of `two_thread_coverage`. -/
theorem two_thread_coverage_allTrue_allFalse {n : ℕ} (F : Formula n)
    {E₁ E₂ : Set (Fin n → Bool)}
    (hE₁ : ∀ τ, hammingDist (allTrueAssign n) τ ≤ n / 2 → τ ∈ E₁)
    (hE₂ : ∀ τ, hammingDist (allFalseAssign n) τ ≤ n / 2 → τ ∈ E₂)
    (hF : F.IsSatisfiable) :
    ∃ τ ∈ E₁ ∪ E₂, F.Satisfies τ := by
  refine two_thread_coverage F (allTrueAssign n) hE₁ ?_ hF
  rwa [complAssign_allTrueAssign]

end TwoThreadCoverage

/-! ### 3. Equator attainment, unique-solution CNF formulas, and radius sharpness -/

section Sharpness

/-- Explicit equator assignment obtained from `σ` by negating the first `n / 2` coordinates and
keeping the remaining `n - n / 2` coordinates unchanged. -/
def equatorAssign {n : ℕ} (σ : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i.val < n / 2 then !σ i else σ i

/-- Definitional unfolding of `equatorAssign`. -/
lemma equatorAssign_def {n : ℕ} (σ : Fin n → Bool) :
    equatorAssign σ = fun i ↦ if i.val < n / 2 then !σ i else σ i :=
  rfl

/-- Coordinatewise evaluation of `equatorAssign`. -/
@[simp, grind =]
lemma equatorAssign_apply {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    equatorAssign σ i = if i.val < n / 2 then !σ i else σ i :=
  rfl

/-- `equatorAssign σ` lies at exact Hamming distance `n / 2` from `σ`. -/
@[simp, grind =]
theorem hammingDist_equatorAssign {n : ℕ} (σ : Fin n → Bool) :
    hammingDist σ (equatorAssign σ) = n / 2 := by
  let emb : {k // k ∈ Finset.range (n / 2)} ↪ Fin n :=
    ⟨fun x ↦ ⟨x.1, by have hx := Finset.mem_range.mp x.2; omega⟩,
      fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩
  have hfilter :
      Finset.univ.filter (fun i : Fin n ↦ σ i ≠ equatorAssign σ i) =
        (Finset.range (n / 2)).attach.map emb := by
    ext i
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hne⟩
      rw [equatorAssign_apply] at hne
      split_ifs at hne with hlt
      · exact ⟨⟨i.val, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, rfl⟩
      · exact (hne rfl).elim
    · rintro ⟨⟨k, hk⟩, -, rfl⟩
      have hlt : k < n / 2 := Finset.mem_range.mp hk
      refine ⟨Finset.mem_univ _, ?_⟩
      change σ ⟨k, _⟩ ≠ equatorAssign σ ⟨k, _⟩
      rw [equatorAssign_apply]
      split_ifs with hlt'
      · cases σ ⟨k, _⟩ <;> decide
      · exact (hlt' hlt).elim
  rw [hammingDist, hfilter, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- `equatorAssign σ` lies at exact Hamming distance `n - n / 2` from `complAssign σ`. -/
@[simp, grind =]
theorem hammingDist_complAssign_equatorAssign {n : ℕ} (σ : Fin n → Bool) :
    hammingDist (complAssign σ) (equatorAssign σ) = n - n / 2 := by
  have hsum := hammingDist_add_hammingDist_complAssign σ (equatorAssign σ)
  rw [hammingDist_equatorAssign] at hsum
  omega

/-- Pointwise attainment of the coverage radius bound: for every `n : ℕ` and every starting
assignment `σ : Fin n → Bool`, `equatorAssign σ` achieves
`min (hammingDist σ (equatorAssign σ)) (hammingDist (complAssign σ) (equatorAssign σ)) = n / 2`. -/
theorem min_hammingDist_complAssign_equatorAssign {n : ℕ} (σ : Fin n → Bool) :
    min (hammingDist σ (equatorAssign σ)) (hammingDist (complAssign σ) (equatorAssign σ)) =
      n / 2 := by
  rw [hammingDist_equatorAssign, hammingDist_complAssign_equatorAssign]
  omega

/-- Canonical `n`-literal OR clause falsified solely by the assignment `α : Fin n → Bool`, formed
by negating the polarity of `α` at every variable in `List.finRange n`. -/
def forbidClause {n : ℕ} (α : Fin n → Bool) : Clause n :=
  Clause.orClause ((List.finRange n).map (fun i ↦ ⟨i, !α i⟩))

/-- Definitional unfolding of `forbidClause`. -/
lemma forbidClause_def {n : ℕ} (α : Fin n → Bool) :
    forbidClause α = Clause.orClause ((List.finRange n).map (fun i ↦ ⟨i, !α i⟩)) :=
  rfl

/-- `forbidClause α` has distinct variables (`0, …, n - 1`). -/
lemma forbidClause_hasDistinctVars {n : ℕ} (α : Fin n → Bool) :
    (forbidClause α).HasDistinctVars := by
  rw [Clause.hasDistinctVars_iff, forbidClause_def, Clause.lits_orClause, List.map_map]
  simpa [Function.comp_def] using List.nodup_finRange n

/-- `forbidClause α` is negative (evaluates to `false`) under `ρ` if and only if `ρ = α`. -/
@[simp, grind =]
theorem forbidClause_eval_eq_false_iff {n : ℕ} (α ρ : Fin n → Bool) :
    (forbidClause α).eval ρ = false ↔ ρ = α := by
  rw [← Clause.isNegative_prop_def, forbidClause_def, orClause_isNegative_iff]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, BooleanFunction.Literal.eval_eq_false_iff]
  constructor
  · intro h
    ext i
    have hi := h i
    cases hρ : ρ i <;> cases hα : α i <;> simp_all
  · rintro rfl i
    cases ρ i <;> decide

/-- `forbidClause α` evaluates to `true` under `ρ` if and only if `ρ ≠ α`. -/
@[simp, grind =]
theorem forbidClause_eval_eq_true_iff {n : ℕ} (α ρ : Fin n → Bool) :
    (forbidClause α).eval ρ = true ↔ ρ ≠ α := by
  rw [← Bool.not_eq_false, forbidClause_eval_eq_false_iff]

/-- Computable exhaustive enumeration of all `2 ^ n` Boolean assignments in `Fin n → Bool`. -/
def allAssigns : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allAssigns n).map (Fin.cons false) ++ (allAssigns n).map (Fin.cons true)

/-- Base case `n = 0` of `allAssigns`. -/
@[simp, grind =]
lemma allAssigns_zero : allAssigns 0 = [Fin.elim0] :=
  rfl

/-- Step recursion of `allAssigns` at `n + 1`. -/
lemma allAssigns_succ (n : ℕ) :
    allAssigns (n + 1) =
      (allAssigns n).map (Fin.cons false) ++ (allAssigns n).map (Fin.cons true) :=
  rfl

/-- Every assignment `α : Fin n → Bool` occurs in `allAssigns n`. -/
lemma mem_allAssigns {n : ℕ} (α : Fin n → Bool) : α ∈ allAssigns n := by
  induction n with
  | zero =>
    have hα : α = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [allAssigns, hα]
  | succ n ih =>
    have hcons : Fin.cons (α 0) (Fin.tail α) = α := Fin.cons_self_tail α
    rw [← hcons, allAssigns, List.mem_append]
    cases α 0
    · exact Or.inl (List.mem_map_of_mem (ih (Fin.tail α)))
    · exact Or.inr (List.mem_map_of_mem (ih (Fin.tail α)))

/-- `allAssigns n` contains no duplicate assignments. -/
lemma nodup_allAssigns (n : ℕ) : (allAssigns n).Nodup := by
  induction n with
  | zero => simp [allAssigns]
  | succ n ih =>
    rw [allAssigns]
    refine List.Nodup.append
      (ih.map fun f g h ↦ funext fun i ↦ by simpa using congrFun h i.succ)
      (ih.map fun f g h ↦ funext fun i ↦ by simpa using congrFun h i.succ) ?_
    intro α h₁ h₂
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨g, -, hg⟩ := List.mem_map.mp h₂
    have h0 := congrFun hg 0
    simp at h0

/-- `allAssigns n` has exact length `2 ^ n`. -/
@[simp, grind =]
lemma length_allAssigns (n : ℕ) : (allAssigns n).length = 2 ^ n := by
  induction n with
  | zero => simp [allAssigns]
  | succ n ih =>
    simp [allAssigns, ih]
    omega

/-- Canonical point-isolating CNF formula on `n` variables satisfied uniquely by `τ`, obtained by
conjoining `forbidClause α` over every assignment `α ≠ τ` (generalizing the seven-clause `n = 3`
worked example to arbitrary `n`). -/
def uniqueSatFormula {n : ℕ} (τ : Fin n → Bool) : Formula n where
  clauses := ((allAssigns n).filter (fun α ↦ decide (α ≠ τ))).map forbidClause

/-- Definitional unfolding of `uniqueSatFormula`. -/
lemma uniqueSatFormula_def {n : ℕ} (τ : Fin n → Bool) :
    uniqueSatFormula τ = ⟨((allAssigns n).filter (fun α ↦ decide (α ≠ τ))).map forbidClause⟩ :=
  rfl

/-- Clauses of `uniqueSatFormula τ`. -/
@[simp, grind =]
lemma clauses_uniqueSatFormula {n : ℕ} (τ : Fin n → Bool) :
    (uniqueSatFormula τ).clauses =
      ((allAssigns n).filter (fun α ↦ decide (α ≠ τ))).map forbidClause :=
  rfl

/-- `uniqueSatFormula τ` contains `2 ^ n - 1` clauses, each of width `n` with distinct variables. -/
theorem length_clauses_uniqueSatFormula {n : ℕ} (τ : Fin n → Bool) :
    (uniqueSatFormula τ).clauses.length = 2 ^ n - 1 := by
  rw [clauses_uniqueSatFormula, List.length_map]
  have hpart := List.length_eq_length_filter_add (fun α ↦ decide (α ≠ τ)) (l := allAssigns n)
  have heq : ((allAssigns n).filter (fun α ↦ !decide (α ≠ τ))).length = 1 := by
    have hsub : (allAssigns n).filter (fun α ↦ !decide (α ≠ τ)) = [τ] := by
      have hnodup := (nodup_allAssigns n).filter (fun α ↦ !decide (α ≠ τ))
      have hmem : ∀ β, β ∈ (allAssigns n).filter (fun α ↦ !decide (α ≠ τ)) ↔ β = τ := by
        intro β
        simp [mem_allAssigns]
      rcases hlist : (allAssigns n).filter (fun α ↦ !decide (α ≠ τ)) with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · exfalso
        have hτ := (hmem τ).mpr rfl
        rw [hlist] at hτ
        cases hτ
      · have ha : a = τ := (hmem a).mp (by rw [hlist]; exact List.mem_singleton_self a)
        rw [ha]
      · exfalso
        rw [hlist, List.nodup_cons] at hnodup
        have ha : a = τ := (hmem a).mp (by rw [hlist]; exact List.mem_cons_self)
        have hb : b = τ :=
          (hmem b).mp (by rw [hlist]; exact List.mem_cons_of_mem a List.mem_cons_self)
        exact hnodup.1 (by simp [ha, hb])
    rw [hsub, List.length_singleton]
  rw [length_allAssigns] at hpart
  omega

/-- Every clause of `uniqueSatFormula τ` has distinct variables. -/
theorem hasDistinctVars_of_mem_uniqueSatFormula {n : ℕ} {τ : Fin n → Bool} {c : Clause n}
    (hc : c ∈ (uniqueSatFormula τ).clauses) :
    c.HasDistinctVars := by
  rw [clauses_uniqueSatFormula, List.mem_map] at hc
  obtain ⟨α, -, rfl⟩ := hc
  exact forbidClause_hasDistinctVars α

/-- `uniqueSatFormula τ` is satisfied by an assignment `ρ : Fin n → Bool` if and only if `ρ = τ`. -/
@[grind =]
theorem uniqueSatFormula_satisfies_iff {n : ℕ} (τ ρ : Fin n → Bool) :
    (uniqueSatFormula τ).Satisfies ρ ↔ ρ = τ := by
  rw [Formula.satisfies_iff, clauses_uniqueSatFormula]
  constructor
  · intro h
    by_contra hne
    have hmem :
        forbidClause ρ ∈ ((allAssigns n).filter (fun α ↦ decide (α ≠ τ))).map forbidClause :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_allAssigns ρ, decide_eq_true hne⟩)
    exact ((forbidClause_eval_eq_true_iff ρ ρ).mp (h (forbidClause ρ) hmem)) rfl
  · rintro rfl c hc
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hc
    have hne : α ≠ ρ := of_decide_eq_true (List.mem_filter.mp hα).2
    exact (forbidClause_eval_eq_true_iff α ρ).mpr (Ne.symm hne)

/-- `uniqueSatFormula τ` is satisfiable, witnessed uniquely by `τ`. -/
theorem uniqueSatFormula_isSatisfiable {n : ℕ} (τ : Fin n → Bool) :
    (uniqueSatFormula τ).IsSatisfiable :=
  ⟨τ, (uniqueSatFormula_satisfies_iff τ τ).mpr rfl⟩

/-- For every radius `r < n / 2` and starting assignment `σ : Fin n → Bool`, the two radius-`r`
Hamming balls around `σ` and `complAssign σ` fail to cover the hypercube (`equatorAssign σ` lies
outside both balls). -/
theorem hammingBall_union_complAssign_ne_univ_of_lt {n r : ℕ} (σ : Fin n → Bool)
    (hr : r < n / 2) :
    TauCeti.hammingBall σ r ∪ TauCeti.hammingBall (complAssign σ) r ≠ Finset.univ := by
  intro huniv
  have hmem : equatorAssign σ ∈
      TauCeti.hammingBall σ r ∪ TauCeti.hammingBall (complAssign σ) r :=
    huniv ▸ Finset.mem_univ (equatorAssign σ)
  rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall,
    hammingDist_equatorAssign, hammingDist_complAssign_equatorAssign] at hmem
  omega

/-- **Sharpness of the `n / 2` coverage bound**: for every `n : ℕ`, every starting assignment
`σ : Fin n → Bool`, and every radius `r < n / 2`, there exists a satisfiable formula `F : Formula n`
(`uniqueSatFormula (equatorAssign σ)`) such that no satisfying assignment of `F` lies within
Hamming distance `r` of either `σ` or `complAssign σ`. -/
theorem exists_isSatisfiable_forall_satisfies_lt_hammingDist {n r : ℕ} (σ : Fin n → Bool)
    (hr : r < n / 2) :
    ∃ F : Formula n,
      F.IsSatisfiable ∧
        ∀ ρ : Fin n → Bool,
          F.Satisfies ρ → r < hammingDist σ ρ ∧ r < hammingDist (complAssign σ) ρ := by
  refine ⟨uniqueSatFormula (equatorAssign σ), uniqueSatFormula_isSatisfiable (equatorAssign σ), ?_⟩
  intro ρ hρ
  rw [uniqueSatFormula_satisfies_iff] at hρ
  subst hρ
  rw [hammingDist_equatorAssign, hammingDist_complAssign_equatorAssign]
  omega

/-- **Exact antipodal Hamming-ball covering equivalence**: the closed Hamming balls of radius `r`
around `σ` and `complAssign σ` cover `Fin n → Bool` if and only if `n / 2 ≤ r`. -/
theorem hammingBall_union_complAssign_eq_univ_iff {n r : ℕ} (σ : Fin n → Bool) :
    TauCeti.hammingBall σ r ∪ TauCeti.hammingBall (complAssign σ) r = Finset.univ ↔ n / 2 ≤ r := by
  constructor
  · intro huniv
    by_contra hlt
    push Not at hlt
    exact hammingBall_union_complAssign_ne_univ_of_lt σ hlt huniv
  · intro hr
    refine Finset.eq_univ_iff_forall.mpr fun τ ↦ ?_
    rw [Finset.mem_union, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall]
    exact (hammingDist_le_half_or_complAssign_le_half σ τ).imp
      (fun h ↦ h.trans hr) (fun h ↦ h.trans hr)

end Sharpness

/-! ### 4. Exact hypercube Hamming-ball volume geometry -/

section BallVolumes

/-- Exact binomial-sum formula for the cardinality of any closed Hamming ball of radius `r` in the
Boolean hypercube `Fin n → Bool`:
`(TauCeti.hammingBall σ r).card = ∑ k ∈ Finset.range (r + 1), n.choose k`. -/
theorem card_hammingBall_eq_sum_choose {n : ℕ} (σ : Fin n → Bool) (r : ℕ) :
    (TauCeti.hammingBall σ r).card = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin, TauCeti.hammingBallVolume_def]
  simp

/-- Exact cardinality of any Hamming sphere of radius `r` in `Fin n → Bool`:
`(TauCeti.hammingSphere σ r).card = n.choose r`. -/
theorem card_hammingSphere_eq_choose {n : ℕ} (σ : Fin n → Bool) (r : ℕ) :
    (TauCeti.hammingSphere σ r).card = n.choose r := by
  rw [TauCeti.card_hammingSphere, Fintype.card_bool, Fintype.card_fin,
    TauCeti.hammingSphereVolume_def]
  simp

/-- In odd dimension `n = 2 * m + 1`, the closed radius-`m` Hamming balls around `σ` and
`complAssign σ` are disjoint, so they partition the hypercube `{0, 1}^{2m + 1}`. -/
theorem disjoint_hammingBall_complAssign_odd (m : ℕ) (σ : Fin (2 * m + 1) → Bool) :
    Disjoint (TauCeti.hammingBall σ m) (TauCeti.hammingBall (complAssign σ) m) := by
  refine Finset.disjoint_left.mpr fun τ h₁ h₂ ↦ ?_
  rw [TauCeti.mem_hammingBall] at h₁ h₂
  have hsum := hammingDist_add_hammingDist_complAssign σ τ
  omega

/-- In odd dimension `n = 2 * m + 1`, each closed radius-`m` Hamming ball has exact size
`2 ^ (2 * m)`, i.e., `2 ^ (n - 1)`. -/
theorem card_hammingBall_half_odd (m : ℕ) (σ : Fin (2 * m + 1) → Bool) :
    (TauCeti.hammingBall σ m).card = 2 ^ (2 * m) := by
  have huniv :
      TauCeti.hammingBall σ m ∪ TauCeti.hammingBall (complAssign σ) m = Finset.univ := by
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [hdiv] using hammingBall_union_complAssign_eq_univ σ
  have hcard_univ : (Finset.univ : Finset (Fin (2 * m + 1) → Bool)).card = 2 ^ (2 * m + 1) := by
    simp
  have hdisj := Finset.card_union_of_disjoint (disjoint_hammingBall_complAssign_odd m σ)
  rw [huniv, hcard_univ, card_hammingBall_eq_sum_choose, card_hammingBall_eq_sum_choose] at hdisj
  rw [card_hammingBall_eq_sum_choose]
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
  omega

/-- In even dimension `n = 2 * m`, the intersection of the closed radius-`m` Hamming balls around
`σ` and `complAssign σ` is precisely the equatorial Hamming sphere `TauCeti.hammingSphere σ m`. -/
theorem hammingBall_inter_complAssign_even (m : ℕ) (σ : Fin (2 * m) → Bool) :
    TauCeti.hammingBall σ m ∩ TauCeti.hammingBall (complAssign σ) m =
      TauCeti.hammingSphere σ m := by
  ext τ
  rw [Finset.mem_inter, TauCeti.mem_hammingBall, TauCeti.mem_hammingBall, TauCeti.mem_hammingSphere]
  have hsum := hammingDist_add_hammingDist_complAssign σ τ
  omega

/-- In even dimension `n = 2 * m`, the equatorial overlap of the two closed radius-`m` Hamming
balls around `σ` and `complAssign σ` has exact cardinality `(2 * m).choose m`. -/
theorem card_hammingBall_inter_complAssign_even (m : ℕ) (σ : Fin (2 * m) → Bool) :
    (TauCeti.hammingBall σ m ∩ TauCeti.hammingBall (complAssign σ) m).card = (2 * m).choose m := by
  rw [hammingBall_inter_complAssign_even, card_hammingSphere_eq_choose]

/-- In even dimension `n = 2 * m`, twice the cardinality of a closed radius-`m` Hamming ball equals
`2 ^ (2 * m) + (2 * m).choose m`. -/
theorem two_mul_card_hammingBall_half_even (m : ℕ) (σ : Fin (2 * m) → Bool) :
    2 * (TauCeti.hammingBall σ m).card = 2 ^ (2 * m) + (2 * m).choose m := by
  have huniv :
      TauCeti.hammingBall σ m ∪ TauCeti.hammingBall (complAssign σ) m = Finset.univ := by
    have hdiv : (2 * m) / 2 = m := by omega
    simpa [hdiv] using hammingBall_union_complAssign_eq_univ σ
  have hinc := Finset.card_union_add_card_inter
    (TauCeti.hammingBall σ m) (TauCeti.hammingBall (complAssign σ) m)
  have hcard_univ : (Finset.univ : Finset (Fin (2 * m) → Bool)).card = 2 ^ (2 * m) := by simp
  have heq_balls :
      (TauCeti.hammingBall (complAssign σ) m).card = (TauCeti.hammingBall σ m).card := by
    rw [card_hammingBall_eq_sum_choose, card_hammingBall_eq_sum_choose]
  rw [huniv, hcard_univ, card_hammingBall_inter_complAssign_even, heq_balls] at hinc
  omega

/-- Exponential lower bound on the half-radius Hamming ball: for every `n ≥ 1` and every center
`σ : Fin n → Bool`, the closed Hamming ball of radius `n / 2` around `σ` has cardinality at least
`2 ^ (n - 1)`. -/
theorem two_pow_pred_le_card_hammingBall_half {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool) :
    2 ^ (n - 1) ≤ (TauCeti.hammingBall σ (n / 2)).card := by
  have huniv := hammingBall_union_complAssign_eq_univ σ
  have hle := Finset.card_union_le
    (TauCeti.hammingBall σ (n / 2)) (TauCeti.hammingBall (complAssign σ) (n / 2))
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have heq_balls :
      (TauCeti.hammingBall (complAssign σ) (n / 2)).card =
        (TauCeti.hammingBall σ (n / 2)).card := by
    rw [card_hammingBall_eq_sum_choose, card_hammingBall_eq_sum_choose]
  rw [huniv, hcard_univ, heq_balls] at hle
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    ring
  omega

end BallVolumes

/-! ### 5. Planted XOR-SAT generation, satisfiability, and polarity equidistance -/

section PlantedXorSat

/-- Signs a final variable `lastVar : Fin n` after an arbitrary prefix of signed literals
`prefixLits : List (BooleanFunction.Literal n)` so that the resulting XOR clause evaluates to
`true` under the hidden planted assignment `A : Fin n → Bool`. -/
def mkPlantedXorClause {n : ℕ} (A : Fin n → Bool)
    (prefixLits : List (BooleanFunction.Literal n)) (lastVar : Fin n) : Clause n :=
  let prefixParity := (Clause.xorClause prefixLits).eval A
  let lastPol := if prefixParity then !(A lastVar) else A lastVar
  Clause.xorClause (prefixLits ++ [⟨lastVar, lastPol⟩])

/-- Definitional unfolding of `mkPlantedXorClause`. -/
lemma mkPlantedXorClause_def {n : ℕ} (A : Fin n → Bool)
    (prefixLits : List (BooleanFunction.Literal n)) (lastVar : Fin n) :
    mkPlantedXorClause A prefixLits lastVar =
      Clause.xorClause
        (prefixLits ++
          [⟨lastVar, if (Clause.xorClause prefixLits).eval A then !(A lastVar) else A lastVar⟩]) :=
  rfl

/-- `mkPlantedXorClause A prefixLits lastVar` has literal count `prefixLits.length + 1`. -/
@[simp, grind =]
lemma length_lits_mkPlantedXorClause {n : ℕ} (A : Fin n → Bool)
    (prefixLits : List (BooleanFunction.Literal n)) (lastVar : Fin n) :
    (mkPlantedXorClause A prefixLits lastVar).lits.length = prefixLits.length + 1 := by
  simp [mkPlantedXorClause]

private lemma foldr_bne_append_singleton {n : ℕ} (ls : List (BooleanFunction.Literal n))
    (l : BooleanFunction.Literal n) (σ : Fin n → Bool) :
    (ls ++ [l]).foldr (fun m acc ↦ bne (m.eval σ) acc) false =
      bne (ls.foldr (fun m acc ↦ bne (m.eval σ) acc) false) (l.eval σ) := by
  induction ls with
  | nil =>
    simp only [List.nil_append, List.foldr_cons, List.foldr_nil]
    cases l.eval σ <;> rfl
  | cons a as ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    cases a.eval σ <;>
      cases as.foldr (fun m acc ↦ bne (m.eval σ) acc) false <;>
      cases l.eval σ <;> rfl

/-- Every planted XOR clause constructed under hidden assignment `A` evaluates to `true` at `A`. -/
@[simp, grind =]
theorem mkPlantedXorClause_eval_self {n : ℕ} (A : Fin n → Bool)
    (prefixLits : List (BooleanFunction.Literal n)) (lastVar : Fin n) :
    (mkPlantedXorClause A prefixLits lastVar).eval A = true := by
  rw [mkPlantedXorClause_def, Clause.eval_xorClause, foldr_bne_append_singleton,
     ← Clause.eval_xorClause]
  cases hp : (Clause.xorClause prefixLits).eval A <;> cases hA : A lastVar <;>
    simp [BooleanFunction.Literal.eval_def, hA]

/-- Planted 3-XOR clause on variables `(i₁, i₂, i₃)` under hidden assignment `A`, where `(i₁, i₂)`
carry arbitrary literal polarities `(b₁, b₂)` and `i₃` is signed to make the 3-literal XOR evaluate
to `true` under `A`. -/
def mkPlanted3XorClause {n : ℕ} (A : Fin n → Bool) (i₁ i₂ i₃ : Fin n) (b₁ b₂ : Bool) :
    Clause n :=
  mkPlantedXorClause A [⟨i₁, b₁⟩, ⟨i₂, b₂⟩] i₃

/-- Definitional unfolding of `mkPlanted3XorClause`. -/
lemma mkPlanted3XorClause_def {n : ℕ} (A : Fin n → Bool) (i₁ i₂ i₃ : Fin n) (b₁ b₂ : Bool) :
    mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂ = mkPlantedXorClause A [⟨i₁, b₁⟩, ⟨i₂, b₂⟩] i₃ :=
  rfl

/-- `mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂` has exact width `3`. -/
@[simp, grind =]
lemma length_lits_mkPlanted3XorClause {n : ℕ} (A : Fin n → Bool) (i₁ i₂ i₃ : Fin n)
    (b₁ b₂ : Bool) :
    (mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂).lits.length = 3 := by
  simp [mkPlanted3XorClause]

/-- If `i₁, i₂, i₃` are pairwise distinct, `mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂` has distinct
variables. -/
lemma hasDistinctVars_mkPlanted3XorClause {n : ℕ} (A : Fin n → Bool) {i₁ i₂ i₃ : Fin n}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) (b₁ b₂ : Bool) :
    (mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂).HasDistinctVars := by
  simp [mkPlanted3XorClause, mkPlantedXorClause, h₁₂, h₁₃, h₂₃]

/-- `mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂` evaluates to `true` under the planted assignment `A`. -/
@[simp, grind =]
theorem mkPlanted3XorClause_eval_self {n : ℕ} (A : Fin n → Bool) (i₁ i₂ i₃ : Fin n)
    (b₁ b₂ : Bool) :
    (mkPlanted3XorClause A i₁ i₂ i₃ b₁ b₂).eval A = true :=
  mkPlantedXorClause_eval_self A [⟨i₁, b₁⟩, ⟨i₂, b₂⟩] i₃

/-- Constructs a planted XOR-SAT formula under hidden assignment `A : Fin n → Bool` from a list of
clause specifications `specs : List (List (BooleanFunction.Literal n) × Fin n)`, where each pair
`(prefixLits, lastVar)` specifies an arbitrary prefix of signed literals and the final variable
signed so the XOR under `A` evaluates to `true`. -/
def mkPlantedXorFormula {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) : Formula n where
  clauses := specs.map (fun s ↦ mkPlantedXorClause A s.1 s.2)

/-- Definitional unfolding of `mkPlantedXorFormula`. -/
lemma mkPlantedXorFormula_def {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    mkPlantedXorFormula A specs = ⟨specs.map (fun s ↦ mkPlantedXorClause A s.1 s.2)⟩ :=
  rfl

/-- Clauses of `mkPlantedXorFormula A specs`. -/
@[simp, grind =]
lemma clauses_mkPlantedXorFormula {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    (mkPlantedXorFormula A specs).clauses = specs.map (fun s ↦ mkPlantedXorClause A s.1 s.2) :=
  rfl

/-- Number of clauses in `mkPlantedXorFormula A specs`. -/
@[grind =]
lemma length_clauses_mkPlantedXorFormula {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    (mkPlantedXorFormula A specs).clauses.length = specs.length := by
  simp

/-- The hidden assignment `A` satisfies `mkPlantedXorFormula A specs` (`negCount = 0`). -/
theorem mkPlantedXorFormula_satisfies_self {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    (mkPlantedXorFormula A specs).Satisfies A := by
  rw [Formula.satisfies_iff, clauses_mkPlantedXorFormula]
  intro c hc
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
  exact mkPlantedXorClause_eval_self A s.1 s.2

/-- Every planted XOR-SAT formula `mkPlantedXorFormula A specs` is guaranteed to be satisfiable. -/
theorem mkPlantedXorFormula_isSatisfiable {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    (mkPlantedXorFormula A specs).IsSatisfiable :=
  ⟨A, mkPlantedXorFormula_satisfies_self A specs⟩

/-- Two-thread coverage specialized to planted XOR-SAT: for any hidden assignment `A` and clause
specifications `specs`, `mkPlantedXorFormula A specs` admits a satisfying assignment within
Hamming distance `n / 2` of either `allTrueAssign n` or `allFalseAssign n`. -/
theorem mkPlantedXorFormula_coverage_allTrue_allFalse {n : ℕ} (A : Fin n → Bool)
    (specs : List (List (BooleanFunction.Literal n) × Fin n)) :
    ∃ τ : Fin n → Bool,
      (mkPlantedXorFormula A specs).Satisfies τ ∧
        min (hammingDist (allTrueAssign n) τ) (hammingDist (allFalseAssign n) τ) ≤ n / 2 :=
  coverage_allTrue_allFalse (mkPlantedXorFormula A specs)
    (mkPlantedXorFormula_isSatisfiable A specs)

/-- Bitwise complementation is an isometry of `hammingDist` on `Fin n → Bool`. -/
@[simp, grind =]
theorem hammingDist_complAssign_complAssign {n : ℕ} (σ τ : Fin n → Bool) :
    hammingDist (complAssign σ) (complAssign τ) = hammingDist σ τ := by
  have h1 := hammingDist_add_hammingDist_complAssign (complAssign σ) (complAssign τ)
  rw [complAssign_complAssign] at h1
  have h2 := hammingDist_add_hammingDist_complAssign τ σ
  rw [hammingDist_comm τ σ, hammingDist_comm (complAssign τ) σ] at h2
  omega

/-- Symmetry of total Hamming distance across all assignments `A : Fin n → Bool` between any
starting assignment `σ` and its bitwise complement `complAssign σ`. -/
theorem sum_hammingDist_complAssign_eq_sum_hammingDist {n : ℕ} (σ : Fin n → Bool) :
    (∑ A : Fin n → Bool, hammingDist (complAssign σ) A) =
      ∑ A : Fin n → Bool, hammingDist σ A :=
  Fintype.sum_bijective (complAssign (n := n)) (complAssign_bijective n)
    (fun A ↦ hammingDist (complAssign σ) A)
    (fun A ↦ hammingDist σ A)
    (fun A ↦ by
      conv_lhs => rw [← complAssign_complAssign A]
      exact hammingDist_complAssign_complAssign σ (complAssign A))

/-- **Uniform polarity equidistance**: summed over all `2 ^ n` hidden assignments
`A : Fin n → Bool`, the All-True start `allTrueAssign n` and the All-False start `allFalseAssign n`
have identical total Hamming distance to `A`. -/
theorem sum_hammingDist_allTrueAssign_eq_sum_allFalseAssign (n : ℕ) :
    (∑ A : Fin n → Bool, hammingDist (allTrueAssign n) A) =
      ∑ A : Fin n → Bool, hammingDist (allFalseAssign n) A := by
  rw [← complAssign_allTrueAssign, sum_hammingDist_complAssign_eq_sum_hammingDist]

/-- Twice the sum of `hammingDist σ A` over all `A : Fin n → Bool` equals `n * 2 ^ n`, showing an
exact average Hamming distance of `n / 2` from any fixed starting assignment `σ`. -/
theorem two_mul_sum_hammingDist_eq_mul_two_pow {n : ℕ} (σ : Fin n → Bool) :
    2 * (∑ A : Fin n → Bool, hammingDist σ A) = n * 2 ^ n := by
  have hsum :
      (∑ A : Fin n → Bool, hammingDist σ A) +
          (∑ A : Fin n → Bool, hammingDist (complAssign σ) A) =
        ∑ _A : Fin n → Bool, n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ hammingDist_add_hammingDist_complAssign σ A
  rw [sum_hammingDist_complAssign_eq_sum_hammingDist, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin, smul_eq_mul,
    mul_comm (2 ^ n) n] at hsum
  omega

/-- Twice the total Hamming distance from `allTrueAssign n` across all uniform hidden assignments
`A : Fin n → Bool` equals `n * 2 ^ n` (and likewise for `allFalseAssign n`). -/
theorem two_mul_sum_hammingDist_allTrueAssign (n : ℕ) :
    2 * (∑ A : Fin n → Bool, hammingDist (allTrueAssign n) A) = n * 2 ^ n :=
  two_mul_sum_hammingDist_eq_mul_two_pow (allTrueAssign n)

/-- Concrete hidden assignment `A = (true, false, false, false)` on `n = 4` variables for a
non-degenerate planted 3-XOR-SAT witness. -/
def planted3XorHiddenAssign : Fin 4 → Bool :=
  ![true, false, false, false]

/-- Definitional unfolding of `planted3XorHiddenAssign`. -/
lemma planted3XorHiddenAssign_def :
    planted3XorHiddenAssign = ![true, false, false, false] :=
  rfl

/-- Concrete four-clause planted 3-XOR-SAT formula on `n = 4` variables signed under
`planted3XorHiddenAssign`. -/
def planted3XorExampleFormula : Formula 4 :=
  mkPlantedXorFormula planted3XorHiddenAssign
    [ ([⟨0, true⟩, ⟨1, false⟩], 2),
      ([⟨0, false⟩, ⟨2, true⟩], 3),
      ([⟨1, true⟩, ⟨2, false⟩], 3),
      ([⟨0, true⟩, ⟨1, true⟩], 3) ]

/-- Definitional unfolding of `planted3XorExampleFormula`. -/
lemma planted3XorExampleFormula_def :
    planted3XorExampleFormula =
      mkPlantedXorFormula planted3XorHiddenAssign
        [ ([⟨0, true⟩, ⟨1, false⟩], 2),
          ([⟨0, false⟩, ⟨2, true⟩], 3),
          ([⟨1, true⟩, ⟨2, false⟩], 3),
          ([⟨0, true⟩, ⟨1, true⟩], 3) ] :=
  rfl

/-- Concrete verification on `planted3XorExampleFormula` (`n = 4`): neither `allTrueAssign 4` nor
`allFalseAssign 4` satisfies the planted 3-XOR-SAT formula directly, `planted3XorHiddenAssign` is
its unique satisfying assignment, and `allFalseAssign 4` reaches `planted3XorHiddenAssign` in a
single variable flip (`1 ≤ 4 / 2 = 2`) whereas `allTrueAssign 4` lies at distance `3`. -/
theorem planted3XorExampleFormula_witness :
    ¬planted3XorExampleFormula.Satisfies (allTrueAssign 4) ∧
      ¬planted3XorExampleFormula.Satisfies (allFalseAssign 4) ∧
      (∀ ρ : Fin 4 → Bool,
        planted3XorExampleFormula.Satisfies ρ ↔ ρ = planted3XorHiddenAssign) ∧
      hammingDist (allFalseAssign 4) planted3XorHiddenAssign = 1 ∧
      hammingDist (allTrueAssign 4) planted3XorHiddenAssign = 3 ∧
      planted3XorExampleFormula.Satisfies (flipVar (allFalseAssign 4) 0) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · intro ρ
    constructor
    · intro hsat
      have hrep : ρ = ![ρ 0, ρ 1, ρ 2, ρ 3] := by
        ext i
        fin_cases i <;> rfl
      rw [hrep] at hsat ⊢
      revert hsat
      generalize ρ 0 = b₀, ρ 1 = b₁, ρ 2 = b₂, ρ 3 = b₃
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        intro hsat <;>
        first
        | (exfalso; revert hsat; decide)
        | (ext i; fin_cases i <;> rfl)
    · rintro rfl
      exact mkPlantedXorFormula_satisfies_self planted3XorHiddenAssign _
  · have hflip : flipVar (allFalseAssign 4) 0 = planted3XorHiddenAssign := by
      ext i
      fin_cases i <;> decide
    rw [hflip]
    exact mkPlantedXorFormula_satisfies_self planted3XorHiddenAssign _

end PlantedXorSat

end Papers.arxiv_2607_15834
