module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2610_02528.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sufficient Penalty Bounds, Phase 2 Incumbent Tracking, and Basin Descent for ADIP

This module formalizes Proposition 2, Algorithm 1, and the relaxed energy / basin-descent
comparison from Ouns El Harzli and
Yudong Cao, *Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`),
under standard Lean axioms:

1. **Sufficient Penalty Bound for Binary Feasibility**:
   - Positive-entry matrix upper bound $U_Q = \sum_{i,j} \max\{Q_{ij}, 0\}$ (`bqipPositiveSum`)
     and binary quadratic bound `bqipObj_le_bqipPositiveSum`.
   - Unit integrality gap `one_le_violationPenalty_of_infeasible_binary` ($\Phi(x) \ge 1$ on
     infeasible binary vectors when $A, b$ are integer-valued, stated both for integer-valued
     real matrices/vectors and explicit $\mathbb{Z}$-matrices/vectors).
   - Strict suboptimality of every infeasible binary vector
     (`penalizedBQIPObj_lt_of_infeasible_binary`) and feasibility of every global binary maximizer
     (`isBQIPFeasible_of_isMaxOn_penalizedBQIPObj`) whenever $\lambda > U_Q - f_{\mathrm{inc}}$.
   - Failure of the penalty guarantee on continuous relaxed points in $[0, 1]^n$
     (`exists_relaxed_infeasible_beats_incumbent_for_all_lam`), alongside a sharpness witness at
     $\lambda < U_Q - f_{\mathrm{inc}}$.
2. **Algorithm 1 Phase 2 Incumbent Tracking**:
   - Hard-decoded candidate update `adipIncumbentStep` and trajectory fold `adipPhase2Run`.
   - Feasibility preservation (`isBQIPFeasible_adipPhase2Run`), objective monotonicity
     (`bqipObj_le_adipPhase2Run`), best-feasible-encountered optimality
     (`bqipObj_hardDecodeVec_le_adipPhase2Run`), and candidate membership
     (`adipPhase2Run_eq_inc_or_exists_hardDecodeVec`).
3. **Relaxed Energy Basin Descent and Relative Time-Matched Improvement**:
   - Relaxed energy $E(\tilde{x}) = -\tilde{x}^\top Q \tilde{x}$ (`relaxedEnergy`), Euclidean
     gradient `relaxedEnergyGrad`, gradient descent step `directBasinStep`, quadratic
     step-expansion identity, and relative time-matched
     objective improvement `relTimeImprovement`.

## Main declarations

- `bqipPositiveSum`, `bqipObj_le_bqipPositiveSum`, `one_le_violationPenalty_of_infeasible_binary`,
  `penalizedBQIPObj_lt_of_infeasible_binary`, `isBQIPFeasible_of_isMaxOn_penalizedBQIPObj`:
  Proposition 2.
- `exists_prop2_sharpness_and_feasibility_witness`,
  `exists_relaxed_infeasible_beats_incumbent_for_all_lam`: sharpness, feasibility, and $[0, 1]^2$
  fractional non-extension witnesses.
- `adipIncumbentStep`, `adipPhase2Run`, `isBQIPFeasible_adipPhase2Run`,
  `bqipObj_le_adipPhase2Run`, `bqipObj_hardDecodeVec_le_adipPhase2Run`: Algorithm 1 Phase 2
  incumbent-tracking invariants.
- `relaxedEnergy`, `relaxedEnergyGrad`, `directBasinStep`, `relTimeImprovement`: relaxed basin
  descent and time-matched relative improvement.

## Source correspondence

- `iclr2027_conference.tex`:
  `bqipPositiveSum`, `one_le_violationPenalty_of_infeasible_binary`,
  `penalizedBQIPObj_lt_of_infeasible_binary`, `isBQIPFeasible_of_isMaxOn_penalizedBQIPObj`.
- `iclr2027_conference.tex`: `adipIncumbentStep`, `adipPhase2Run`, `relaxedEnergy`,
  `directBasinStep`, `relTimeImprovement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization Real Set
open scoped BigOperators

/-! ### Proposition 2: Sufficient Penalty Bound for Binary Feasibility -/

section PenaltyBound

variable {m n : ℕ}

/-- Upper bound $U_Q = \sum_{i,j} \max\{Q_{ij}, 0\}$ on the quadratic objective over $\{0,
1\}^n$. -/
def bqipPositiveSum (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, max (Q i j) 0

/-- Definitional unfolding of `bqipPositiveSum`. -/
lemma bqipPositiveSum_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    bqipPositiveSum Q = ∑ i : Fin n, ∑ j : Fin n, max (Q i j) 0 := by rfl

/-- The positive-part matrix sum $U_Q$ is always nonnegative. -/
theorem bqipPositiveSum_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ bqipPositiveSum Q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- On any binary vector $x \in \{0, 1\}^n$, $x^\top Q x \le U_Q$. -/
theorem bqipObj_le_bqipPositiveSum (Q : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : IsBinaryVec x) : bqipObj Q x ≤ bqipPositiveSum Q := by
  rw [bqipObj_eq_sum, bqipPositiveSum_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases hx i with hi0 | hi1 <;> rcases hx j with hj0 | hj1
  · simp [hi0]
  · simp [hi0]
  · simp [hj0]
  · simp [hi1, hj1]

private lemma exists_int_cast_of_isBinary {t : ℝ} (ht : IsBinary t) : ∃ z : ℤ, (z : ℝ) = t := by
  rcases ht with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

private lemma exists_int_cast_mulVec_sub {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (hA : ∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) (hb : ∀ j, ∃ z : ℤ, (z : ℝ) = b j)
    (j : Fin m) : ∃ z : ℤ, (z : ℝ) = (A *ᵥ x - b) j := by
  choose zA hzA using hA j
  choose zx hzx using fun i ↦ exists_int_cast_of_isBinary (hx i)
  obtain ⟨zb, hzb⟩ := hb j
  refine ⟨(∑ i : Fin n, zA i * zx i) - zb, ?_⟩
  simp only [Pi.sub_apply, mulVec, dotProduct, Int.cast_sub, Int.cast_sum, Int.cast_mul, hzA, hzx,
    hzb]

/-- Integrality gap for infeasible binary vectors: if $A, b$ are
integer-valued and $x \in \{0, 1\}^n$ violates $A x \le b$, then some row satisfies
$(A x - b)_j \ge 1$. -/
theorem exists_one_le_mulVec_sub_of_infeasible_binary {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (hA : ∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) (hb : ∀ j, ∃ z : ℤ, (z : ℝ) = b j)
    (hinf : ¬ IsBQIPFeasible A b x) : ∃ j : Fin m, 1 ≤ (A *ᵥ x - b) j := by
  rw [isBQIPFeasible_iff] at hinf
  have hnotAll : ¬ ∀ j : Fin m, (A *ᵥ x) j ≤ b j := fun hall ↦ hinf ⟨hx, hall⟩
  push Not at hnotAll
  obtain ⟨j, hj⟩ := hnotAll
  obtain ⟨z, hz⟩ := exists_int_cast_mulVec_sub hx hA hb j
  have hzPos : (0 : ℤ) < z := by
    rw [← Int.cast_pos (R := ℝ), hz, Pi.sub_apply]
    linarith
  have hzOne : (1 : ℤ) ≤ z := Int.add_one_le_iff.mpr hzPos
  refine ⟨j, ?_⟩
  rw [← hz]
  exact_mod_cast hzOne

/-- Violation lower bound $\Phi(x) \ge 1$ for any infeasible binary vector $x \in \{0, 1\}^n$
under integer-valued constraints. -/
theorem one_le_violationPenalty_of_infeasible_binary {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (hA : ∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) (hb : ∀ j, ∃ z : ℤ, (z : ℝ) = b j)
    (hinf : ¬ IsBQIPFeasible A b x) : 1 ≤ violationPenalty A b x := by
  obtain ⟨j, hj⟩ := exists_one_le_mulVec_sub_of_infeasible_binary hx hA hb hinf
  rw [violationPenalty_def]
  have hrelu : 1 ≤ Real.relu ((A *ᵥ x - b) j) := by
    rw [Real.relu_def]
    exact hj.trans (le_max_right _ _)
  exact hrelu.trans
    (Finset.single_le_sum (fun k _ ↦ Real.relu_nonneg ((A *ᵥ x - b) k)) (Finset.mem_univ j))

/-- Explicit $\mathbb{Z}$-matrix/vector specialization of
`one_le_violationPenalty_of_infeasible_binary`. -/
theorem one_le_violationPenalty_of_infeasible_binary_int (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (hinf : ¬ IsBQIPFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) x) :
    1 ≤ violationPenalty (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) x :=
  one_le_violationPenalty_of_infeasible_binary hx
    (fun j i ↦ ⟨A j i, rfl⟩) (fun j ↦ ⟨b j, rfl⟩) hinf

/-- **Proposition 2 (`\label{prop:lambda-bound}`, part 1)**: if $x^{\mathrm{inc}}$ is feasible,
$A, b$ are integer-valued, and $\lambda > U_Q - f_{\mathrm{inc}}$, then every infeasible binary
$x \in \{0, 1\}^n$ satisfies $x^\top Q x - \lambda \Phi(x) < f_{\mathrm{inc}}$. -/
theorem penalizedBQIPObj_lt_of_infeasible_binary {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xInc x : Fin n → ℝ} {lam : ℝ}
    (hxInc : IsBQIPFeasible A b xInc)
    (hA : ∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) (hb : ∀ j, ∃ z : ℤ, (z : ℝ) = b j)
    (hlam : bqipPositiveSum Q - bqipObj Q xInc < lam)
    (hx : IsBinaryVec x) (hinf : ¬ IsBQIPFeasible A b x) :
    penalizedBQIPObj Q A b lam x < bqipObj Q xInc := by
  have hxIncBin : IsBinaryVec xInc := (isBQIPFeasible_iff.mp hxInc).1
  have hIncBound : bqipObj Q xInc ≤ bqipPositiveSum Q := bqipObj_le_bqipPositiveSum Q hxIncBin
  have hlamPos : 0 < lam := by linarith
  have hviol : 1 ≤ violationPenalty A b x :=
    one_le_violationPenalty_of_infeasible_binary hx hA hb hinf
  have hobj : bqipObj Q x ≤ bqipPositiveSum Q := bqipObj_le_bqipPositiveSum Q hx
  have hpen : lam ≤ lam * violationPenalty A b x := by
    simpa using mul_le_mul_of_nonneg_left hviol hlamPos.le
  rw [penalizedBQIPObj_def]
  linarith

/-- Explicit $\mathbb{Z}$-matrix/vector specialization of
`penalizedBQIPObj_lt_of_infeasible_binary`. -/
theorem penalizedBQIPObj_lt_of_infeasible_binary_int {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {xInc x : Fin n → ℝ} {lam : ℝ}
    (hxInc : IsBQIPFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) xInc)
    (hlam : bqipPositiveSum Q - bqipObj Q xInc < lam)
    (hx : IsBinaryVec x)
    (hinf : ¬ IsBQIPFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) x) :
    penalizedBQIPObj Q (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) lam x < bqipObj Q xInc :=
  penalizedBQIPObj_lt_of_infeasible_binary hxInc
    (fun j i ↦ ⟨A j i, rfl⟩) (fun j ↦ ⟨b j, rfl⟩) hlam hx hinf

/-- **Proposition 2 (`\label{prop:lambda-bound}`, part 2)**: under integer-valued constraints and
$\lambda > U_Q - f_{\mathrm{inc}}$, any global maximizer $x^\star$ of the penalized objective
over $\{0, 1\}^n$ is BQIP-feasible and satisfies
$f_{\mathrm{inc}} \le (x^\star)^\top Q x^\star$. -/
theorem isBQIPFeasible_of_isMaxOn_penalizedBQIPObj {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xInc xStar : Fin n → ℝ} {lam : ℝ}
    (hxInc : IsBQIPFeasible A b xInc)
    (hA : ∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) (hb : ∀ j, ∃ z : ℤ, (z : ℝ) = b j)
    (hlam : bqipPositiveSum Q - bqipObj Q xInc < lam)
    (hxStar : IsBinaryVec xStar)
    (hmax : IsMaxOn (penalizedBQIPObj Q A b lam) {x | IsBinaryVec x} xStar) :
    IsBQIPFeasible A b xStar ∧ bqipObj Q xInc ≤ bqipObj Q xStar := by
  have hxIncBin : IsBinaryVec xInc := (isBQIPFeasible_iff.mp hxInc).1
  have hfeas : IsBQIPFeasible A b xStar := by
    by_contra hinf
    have hlt : penalizedBQIPObj Q A b lam xStar < bqipObj Q xInc :=
      penalizedBQIPObj_lt_of_infeasible_binary hxInc hA hb hlam hxStar hinf
    have hle : penalizedBQIPObj Q A b lam xInc ≤ penalizedBQIPObj Q A b lam xStar :=
      hmax hxIncBin
    rw [penalizedBQIPObj_eq_of_isBQIPFeasible hxInc lam] at hle
    linarith
  refine ⟨hfeas, ?_⟩
  have hle : penalizedBQIPObj Q A b lam xInc ≤ penalizedBQIPObj Q A b lam xStar :=
    hmax hxIncBin
  rwa [penalizedBQIPObj_eq_of_isBQIPFeasible hxInc lam,
    penalizedBQIPObj_eq_of_isBQIPFeasible hfeas lam] at hle

/-- Explicit $\mathbb{Z}$-matrix/vector specialization of
`isBQIPFeasible_of_isMaxOn_penalizedBQIPObj`. -/
theorem isBQIPFeasible_of_isMaxOn_penalizedBQIPObj_int {Q : Matrix (Fin n) (Fin n) ℝ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {xInc xStar : Fin n → ℝ} {lam : ℝ}
    (hxInc : IsBQIPFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) xInc)
    (hlam : bqipPositiveSum Q - bqipObj Q xInc < lam)
    (hxStar : IsBinaryVec xStar)
    (hmax : IsMaxOn (penalizedBQIPObj Q (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) lam)
      {x | IsBinaryVec x} xStar) :
    IsBQIPFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (b j : ℝ)) xStar ∧
      bqipObj Q xInc ≤ bqipObj Q xStar :=
  isBQIPFeasible_of_isMaxOn_penalizedBQIPObj hxInc
    (fun j i ↦ ⟨A j i, rfl⟩) (fun j ↦ ⟨b j, rfl⟩) hlam hxStar hmax

end PenaltyBound

/-! ### Algorithm 1 Phase 2 Incumbent Tracking and Basin Descent -/

section AlgorithmAndBasin

variable {m n : ℕ}

/-- Single incumbent-tracking update of Algorithm 1 (`\label{alg:adip}`, line 198):
hard-decodes `xCand` via `hardDecodeVec` and updates `xStar` when the decoded candidate is
BQIP-feasible and strictly improves `bqipObj Q`. -/
noncomputable def adipIncumbentStep (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar xCand : Fin n → ℝ) : Fin n → ℝ :=
  @ite _ (IsBQIPFeasible A b (hardDecodeVec xCand) ∧
    bqipObj Q xStar < bqipObj Q (hardDecodeVec xCand))
    (Classical.propDecidable _) (hardDecodeVec xCand) xStar

/-- Definitional unfolding of `adipIncumbentStep`. -/
lemma adipIncumbentStep_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar xCand : Fin n → ℝ) :
    adipIncumbentStep Q A b xStar xCand =
      @ite _ (IsBQIPFeasible A b (hardDecodeVec xCand) ∧
        bqipObj Q xStar < bqipObj Q (hardDecodeVec xCand))
        (Classical.propDecidable _) (hardDecodeVec xCand) xStar := by rfl

/-- `adipIncumbentStep` always returns either `xStar` or `hardDecodeVec xCand`. -/
theorem adipIncumbentStep_eq_self_or_hardDecodeVec (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar xCand : Fin n → ℝ) :
    adipIncumbentStep Q A b xStar xCand = xStar ∨
      adipIncumbentStep Q A b xStar xCand = hardDecodeVec xCand := by
  rw [adipIncumbentStep_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `adipIncumbentStep` preserves BQIP feasibility. -/
theorem adipIncumbentStep_isBQIPFeasible {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xStar : Fin n → ℝ}
    (hxStar : IsBQIPFeasible A b xStar) (xCand : Fin n → ℝ) :
    IsBQIPFeasible A b (adipIncumbentStep Q A b xStar xCand) := by
  rw [adipIncumbentStep_def]
  split_ifs with h
  · exact h.1
  · exact hxStar

/-- `adipIncumbentStep` never decreases the quadratic objective. -/
theorem le_bqipObj_adipIncumbentStep (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar xCand : Fin n → ℝ) :
    bqipObj Q xStar ≤ bqipObj Q (adipIncumbentStep Q A b xStar xCand) := by
  rw [adipIncumbentStep_def]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- Every feasible hard-decoded candidate has objective bounded above by the updated incumbent. -/
theorem bqipObj_hardDecodeVec_le_adipIncumbentStep {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xStar xCand : Fin n → ℝ}
    (hCand : IsBQIPFeasible A b (hardDecodeVec xCand)) :
    bqipObj Q (hardDecodeVec xCand) ≤ bqipObj Q (adipIncumbentStep Q A b xStar xCand) := by
  rw [adipIncumbentStep_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact h hCand

/-- Phase 2 incumbent-tracking trajectory of Algorithm 1 (`\label{alg:adip}`, lines 194-200)
over `K₂` relaxed rollouts `xSeq : Fin K₂ → Fin n → ℝ` initialized at
$x^\star \leftarrow x^{\mathrm{inc}}$. -/
noncomputable def adipPhase2Run (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ) :
    ∀ {K₂ : ℕ}, (Fin K₂ → Fin n → ℝ) → Fin n → ℝ
  | 0, _ => xInc
  | _ + 1, xSeq =>
    adipIncumbentStep Q A b (adipPhase2Run Q A b xInc (Fin.init xSeq)) (xSeq (Fin.last _))

/-- Zero-step Phase 2 trajectory returns the initial incumbent `xInc`. -/
@[simp, grind =]
lemma adipPhase2Run_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ)
    (xSeq : Fin 0 → Fin n → ℝ) :
    adipPhase2Run Q A b xInc xSeq = xInc := by
  change xInc = xInc
  rfl

/-- Step recurrence for `adipPhase2Run` on `K₂ + 1` rollouts. -/
lemma adipPhase2Run_succ {K₂ : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ)
    (xSeq : Fin (K₂ + 1) → Fin n → ℝ) :
    adipPhase2Run Q A b xInc xSeq =
      adipIncumbentStep Q A b (adipPhase2Run Q A b xInc (Fin.init xSeq))
        (xSeq (Fin.last K₂)) := by
  change adipIncumbentStep Q A b (adipPhase2Run Q A b xInc (Fin.init xSeq))
    (xSeq (Fin.last K₂)) = _
  rfl

/-- **Algorithm 1 feasibility invariant**: starting from a feasible
incumbent $x^{\mathrm{inc}}$, the vector returned by Phase 2 is always BQIP-feasible. -/
theorem isBQIPFeasible_adipPhase2Run {K₂ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {xInc : Fin n → ℝ}
    (hxInc : IsBQIPFeasible A b xInc) (xSeq : Fin K₂ → Fin n → ℝ) :
    IsBQIPFeasible A b (adipPhase2Run Q A b xInc xSeq) := by
  induction K₂ with
  | zero => exact hxInc
  | succ k ih =>
    rw [adipPhase2Run_succ]
    exact adipIncumbentStep_isBQIPFeasible (ih (Fin.init xSeq)) _

/-- **Algorithm 1 monotonicity invariant**: Phase 2 never degrades the
initial incumbent objective $(x^{\mathrm{inc}})^\top Q x^{\mathrm{inc}}$. -/
theorem bqipObj_le_adipPhase2Run {K₂ : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ)
    (xSeq : Fin K₂ → Fin n → ℝ) :
    bqipObj Q xInc ≤ bqipObj Q (adipPhase2Run Q A b xInc xSeq) := by
  induction K₂ with
  | zero => exact le_rfl
  | succ k ih =>
    rw [adipPhase2Run_succ]
    exact (ih (Fin.init xSeq)).trans (le_bqipObj_adipIncumbentStep _ _ _ _ _)

/-- **Algorithm 1 best-feasible-encountered optimality (`\label{alg:adip}`, Section 2.5)**:
every feasible hard-decoded candidate encountered during Phase 2 has objective at most that of
the returned solution. -/
theorem bqipObj_hardDecodeVec_le_adipPhase2Run : ∀ {K₂ : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ)
    (xSeq : Fin K₂ → Fin n → ℝ) (k : Fin K₂),
    IsBQIPFeasible A b (hardDecodeVec (xSeq k)) →
      bqipObj Q (hardDecodeVec (xSeq k)) ≤ bqipObj Q (adipPhase2Run Q A b xInc xSeq)
  | 0, _, _, _, _, _, k, _ => Fin.elim0 k
  | K₂ + 1, Q, A, b, xInc, xSeq, k, hk => by
    rw [adipPhase2Run_succ]
    revert hk
    refine Fin.lastCases ?_ ?_ k
    · intro hlast
      exact bqipObj_hardDecodeVec_le_adipIncumbentStep hlast
    · intro j hj
      have hinit : Fin.init xSeq j = xSeq (Fin.castSucc j) := rfl
      have hj' : IsBQIPFeasible A b (hardDecodeVec (Fin.init xSeq j)) := by rwa [hinit]
      have hrec := bqipObj_hardDecodeVec_le_adipPhase2Run Q A b xInc (Fin.init xSeq) j hj'
      rw [hinit] at hrec
      exact hrec.trans (le_bqipObj_adipIncumbentStep _ _ _ _ _)

/-- The solution returned by `adipPhase2Run` is either `xInc` or `hardDecodeVec (xSeq k)` for
some step `k`. -/
theorem adipPhase2Run_eq_inc_or_exists_hardDecodeVec : ∀ {K₂ : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xInc : Fin n → ℝ)
    (xSeq : Fin K₂ → Fin n → ℝ),
    adipPhase2Run Q A b xInc xSeq = xInc ∨
      ∃ k : Fin K₂, adipPhase2Run Q A b xInc xSeq = hardDecodeVec (xSeq k)
  | 0, _, _, _, _, _ => Or.inl rfl
  | K₂ + 1, Q, A, b, xInc, xSeq => by
    rw [adipPhase2Run_succ]
    rcases adipIncumbentStep_eq_self_or_hardDecodeVec Q A b
        (adipPhase2Run Q A b xInc (Fin.init xSeq)) (xSeq (Fin.last K₂)) with hkeep | hupd
    · rw [hkeep]
      rcases adipPhase2Run_eq_inc_or_exists_hardDecodeVec Q A b xInc (Fin.init xSeq) with h0 | hk
      · exact Or.inl h0
      · obtain ⟨j, hj⟩ := hk
        exact Or.inr ⟨Fin.castSucc j, hj⟩
    · exact Or.inr ⟨Fin.last K₂, hupd⟩

/-- Relaxed energy $E(\tilde{x}) = -\tilde{x}^\top Q \tilde{x}$ associated with maximizing the
BQIP objective (`\label{eq:basin_descent}`, Section 3.3). -/
def relaxedEnergy (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  -bqipObj Q x

/-- Definitional unfolding of `relaxedEnergy`. -/
lemma relaxedEnergy_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    relaxedEnergy Q x = -bqipObj Q x := by rfl

/-- Exact Euclidean gradient $\nabla_{\tilde{x}} E(\tilde{x}) = -(Q + Q^\top)\tilde{x}$ of the
quadratic energy $E(\tilde{x}) = -\tilde{x}^\top Q \tilde{x}$. -/
def relaxedEnergyGrad (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  -((Q + Qᵀ) *ᵥ x)

/-- Definitional unfolding of `relaxedEnergyGrad`. -/
lemma relaxedEnergyGrad_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    relaxedEnergyGrad Q x = -((Q + Qᵀ) *ᵥ x) := by rfl

/-- Exact quadratic expansion of `relaxedEnergy Q` around `x`, confirming `relaxedEnergyGrad Q x`
is the Euclidean gradient of `relaxedEnergy Q`. -/
theorem relaxedEnergy_add_sub (Q : Matrix (Fin n) (Fin n) ℝ) (x h : Fin n → ℝ) :
    relaxedEnergy Q (x + h) - relaxedEnergy Q x =
      relaxedEnergyGrad Q x ⬝ᵥ h + relaxedEnergy Q h := by
  simp only [relaxedEnergy_def, relaxedEnergyGrad_def, bqipObj_def, mulVec_add, add_mulVec,
    dotProduct_add, add_dotProduct, neg_dotProduct]
  have hsym : x ⬝ᵥ (Q *ᵥ h) = (Qᵀ *ᵥ x) ⬝ᵥ h := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hcomm : (Q *ᵥ x) ⬝ᵥ h = h ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _
  linarith

/-- Direct Euclidean gradient descent step
$\tilde{x}^{(t+1)} = \tilde{x}^{(t)} - \eta \nabla_{\tilde{x}} E(\tilde{x}^{(t)})$
for the tunneling basin diagnostic. -/
def directBasinStep (Q : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - η • relaxedEnergyGrad Q x

/-- Definitional unfolding of `directBasinStep`. -/
lemma directBasinStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x : Fin n → ℝ) :
    directBasinStep Q η x = x - η • relaxedEnergyGrad Q x := by rfl

/-- Explicit matrix-vector form
$\tilde{x}^{(t+1)} = \tilde{x}^{(t)} + \eta (Q + Q^\top)\tilde{x}^{(t)}$ of
`directBasinStep`. -/
theorem directBasinStep_eq_add (Q : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x : Fin n → ℝ) :
    directBasinStep Q η x = x + η • ((Q + Qᵀ) *ᵥ x) := by
  rw [directBasinStep_def, relaxedEnergyGrad_def, smul_neg, sub_neg_eq_add]

/-- Time-matched relative objective improvement
$\mathrm{Imp}_{\mathrm{time}}(\%) = 100 \frac{f(x^{\mathrm{ADIP}}) - f(x^{\mathrm{OSS}})}
{|f(x^{\mathrm{OSS}})|}$. -/
noncomputable def relTimeImprovement (fADIP fOSS : ℝ) : ℝ :=
  100 * (fADIP - fOSS) / |fOSS|

/-- Definitional unfolding of `relTimeImprovement`. -/
lemma relTimeImprovement_def (fADIP fOSS : ℝ) :
    relTimeImprovement fADIP fOSS = 100 * (fADIP - fOSS) / |fOSS| := by rfl

/-- For nonzero baseline solver objective `fOSS ≠ 0`, `relTimeImprovement fADIP fOSS` is strictly
positive if and only if `fOSS < fADIP`. -/
theorem relTimeImprovement_pos_iff {fADIP fOSS : ℝ} (hfOSS : fOSS ≠ 0) :
    0 < relTimeImprovement fADIP fOSS ↔ fOSS < fADIP := by
  have habs : 0 < |fOSS| := abs_pos.mpr hfOSS
  rw [relTimeImprovement_def, div_pos_iff_of_pos_right habs]
  constructor <;> intro h <;> linarith

end AlgorithmAndBasin

/-! ### Non-Vacuity, Sharpness, and Relaxed-Penalty Counterexample Witnesses -/

section NonVacuityWitnesses

/-- **Sharpness and feasibility witness for Proposition 2**: on a concrete `Fin 2` instance with
$U_Q - f_{\mathrm{inc}} = 5$, every $\lambda < 5$ admits an infeasible binary vector beating
$f_{\mathrm{inc}}$, whereas $\lambda = 6 > 5$ strictly penalizes every infeasible binary
vector. -/
theorem exists_prop2_sharpness_and_feasibility_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (xInc xInf : Fin 2 → ℝ),
      IsBQIPFeasible A b xInc ∧ IsBinaryVec xInf ∧ ¬ IsBQIPFeasible A b xInf ∧
      bqipPositiveSum Q - bqipObj Q xInc = 5 ∧
      (∀ lam : ℝ, lam < bqipPositiveSum Q - bqipObj Q xInc →
        bqipObj Q xInc < penalizedBQIPObj Q A b lam xInf) ∧
      (∀ x : Fin 2 → ℝ, IsBinaryVec x → ¬ IsBQIPFeasible A b x →
        penalizedBQIPObj Q A b 6 x < bqipObj Q xInc) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 5 else 0
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := ![1]
  let xInc : Fin 2 → ℝ := ![1, 0]
  let xInf : Fin 2 → ℝ := ![1, 1]
  have hxInc : IsBQIPFeasible A b xInc := by
    rw [isBQIPFeasible_iff]
    refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [xInc, isBinary_iff],
      fun j ↦ ?_⟩
    fin_cases j
    simp [A, b, xInc, mulVec, dotProduct, Fin.sum_univ_two]
  have hxInfBin : IsBinaryVec xInf :=
    isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [xInf, isBinary_iff]
  have hInf : ¬ IsBQIPFeasible A b xInf := by
    rw [isBQIPFeasible_iff]
    intro ⟨_, hle⟩
    have h0 := hle 0
    simp [A, b, xInf, mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have hBound : bqipPositiveSum Q - bqipObj Q xInc = 5 := by
    simp [Q, xInc, bqipPositiveSum_def, bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨Q, A, b, xInc, xInf, hxInc, hxInfBin, hInf, hBound, ?_, ?_⟩
  · intro lam hlam
    simp only [Q, A, b, xInc, xInf, penalizedBQIPObj_def, violationPenalty_def,
      bqipPositiveSum_def, bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
      Real.relu_def] at *
    norm_num at *
    linarith
  · intro x hx hnot
    exact penalizedBQIPObj_lt_of_infeasible_binary hxInc
      (fun _ _ ↦ by simp [A]) (fun j ↦ by fin_cases j; simp [b]) (by linarith) hx hnot

/-- **Relaxed non-extension witness (Section 2.5)**: Proposition 2 does not extend to continuous
relaxed vectors in $[0, 1]^n$. Even when $\lambda > U_Q - f_{\mathrm{inc}} = 10$ is arbitrarily
large, small constraint violations in $[0, 1]^2$ can achieve penalized objective strictly above
$f_{\mathrm{inc}}$. -/
theorem exists_relaxed_infeasible_beats_incumbent_for_all_lam :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (xInc : Fin 2 → ℝ),
      IsBQIPFeasible A b xInc ∧
      (∀ j i, ∃ z : ℤ, (z : ℝ) = A j i) ∧
      (∀ j, ∃ z : ℤ, (z : ℝ) = b j) ∧
      bqipPositiveSum Q - bqipObj Q xInc = 10 ∧
      ∀ lam : ℝ, ∃ xRel : Fin 2 → ℝ,
        IsUnitIntervalVec xRel ∧ ¬ IsBQIPFeasible A b xRel ∧
          bqipObj Q xInc < penalizedBQIPObj Q A b lam xRel := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 10 else 0
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then 10 else 1
  let b : Fin 1 → ℝ := ![9]
  let xInc : Fin 2 → ℝ := ![0, 1]
  refine ⟨Q, A, b, xInc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBQIPFeasible_iff]
    refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [xInc, isBinary_iff],
      fun j ↦ ?_⟩
    fin_cases j
    simp [A, b, xInc, mulVec, dotProduct, Fin.sum_univ_two]
  · intro j i
    fin_cases i
    · exact ⟨10, by simp [A]⟩
    · exact ⟨1, by simp [A]⟩
  · intro j
    fin_cases j
    exact ⟨9, by simp [b]⟩
  · simp [Q, xInc, bqipPositiveSum_def, bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two]
  · intro lam
    let M : ℝ := max lam 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
    let δ : ℝ := min (1 / 10 : ℝ) (1 / (2 * M))
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδle1 : δ ≤ 1 / 10 := min_le_left _ _
    have hδle2 : δ ≤ 1 / (2 * M) := min_le_right _ _
    let t : ℝ := 9 / 10 + δ
    refine ⟨![t, 0], ?_, ?_, ?_⟩
    · rw [isUnitIntervalVec_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        dsimp [t]
        exact ⟨by linarith, by linarith⟩
      · simp
    · rw [isBQIPFeasible_iff]
      intro ⟨_, hle⟩
      have h0 := hle 0
      simp [A, b, t, mulVec, dotProduct, Fin.sum_univ_two] at h0
      linarith
    · have hInc0 : bqipObj Q xInc = 0 := by
        simp [Q, xInc, bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two]
      have hObjt : bqipObj Q ![t, 0] = 10 * t ^ 2 := by
        simp [Q, bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hMulVec : (A *ᵥ ![t, 0] - b) 0 = 10 * δ := by
        dsimp [A, b, t, mulVec, dotProduct]
        simp [Fin.sum_univ_two]
        ring
      have hPen_t : violationPenalty A b ![t, 0] = 10 * δ := by
        have hpos : 0 ≤ (A *ᵥ ![t, 0] - b) 0 := by rw [hMulVec]; linarith
        rw [violationPenalty_def, Fin.sum_univ_one, Real.relu_def, max_eq_right hpos, hMulVec]
      have hQuad : 81 / 10 ≤ 10 * t ^ 2 := by
        have ht9 : (9 / 10 : ℝ) ≤ t := by dsimp [t]; linarith
        nlinarith
      have hPenaltyBound : lam * (10 * δ) ≤ 5 := by
        have hlamM : lam ≤ M := le_max_left lam 1
        have h1 : 10 * δ ≤ 10 * (1 / (2 * M)) := by linarith
        have hMδ : M * (10 * δ) ≤ 5 := by
          calc
            M * (10 * δ) ≤ M * (10 * (1 / (2 * M))) := mul_le_mul_of_nonneg_left h1 hMpos.le
            _ = 5 := by field_simp [hMpos.ne']; norm_num
        calc
          lam * (10 * δ) ≤ M * (10 * δ) := mul_le_mul_of_nonneg_right hlamM (by positivity)
          _ ≤ 5 := hMδ
      rw [hInc0, penalizedBQIPObj_def, hObjt, hPen_t]
      linarith

end NonVacuityWitnesses

end Papers.arxiv_2610_02528
