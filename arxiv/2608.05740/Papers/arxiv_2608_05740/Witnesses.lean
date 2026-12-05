module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05740.FrobeniusProjection
public import Papers.arxiv_2608_05740.MultiOutcomeFTL
public import Papers.arxiv_2608_05740.StructuredCorollaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects

Provides concrete, non-degenerate quantum-state and measurement witnesses jointly inhabiting all
hypotheses of every headline theorem formalized from Bansal and Liu, *Online learning of quantum
states under structure* (`arXiv:2608.05740`), verifying that no hypothesis bundle is vacuous or
restricted to trivial degenerate domains (`0`, `1`, `Fin 0`, `Fin 1`).

## Main results

* `Papers.arxiv_2608_05740.witness_pgd_regret_two_qubit`: joint non-vacuity witness for
  Theorem `theorem:PGDRegret` (`pgd_regret_bound_diam_two`) on a 2-qubit (`Fin 4`) system with a
  non-trivial rank-2 effect and non-constant `1`-Lipschitz convex absolute-value loss.
* `Papers.arxiv_2608_05740.witness_corollaries_two_qubit`: joint non-vacuity witness for
  Corollaries 1 and 2 (`corollary_low_rank_regret`, `corollary_sparse_regret`) on a 2-qubit
  (`Fin 4`) system with a non-trivial rank-1, `1`-sparse effect.
* `Papers.arxiv_2608_05740.witness_multiOutcome_ftl_three_outcome`: joint non-vacuity witness
  for the multi-outcome squared `L_2` FTL Proposition (`multiOutcome_ftl_regret_le`) on a
  1-qubit mixed state and a genuine 3-outcome (`Fin 3`) POVM.
* `Papers.arxiv_2608_05740.witness_lemma_quadOverSimplex`: concrete witness for Lemma
  `lemma:quadOverSimplex` (`stateProj_diagonal`) on a mixed-sign single-qubit Hermitian matrix
  `diag(2, -1)`.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.Frobenius ComplexOrder

/-- A non-trivial 2-qubit (`Fin 4`) diagonal measurement effect `diag(1, 1/2, 0, 0)`. -/
noncomputable def twoQubitRankTwoEffect : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal fun i ↦ if i = 0 then (1 : ℂ) else if i = 1 then ((1 / 2 : ℝ) : ℂ) else 0

/-- A non-trivial 2-qubit (`Fin 4`) rank-1, entrywise 1-sparse effect `diag(1, 0, 0, 0)`. -/
def twoQubitRankOneEffect : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal fun i ↦ if i = 0 then (1 : ℂ) else 0

/-- A non-trivial 2-qubit (`Fin 4`) mixed comparator state `diag(1/2, 1/2, 0, 0)`. -/
noncomputable def twoQubitMixedState : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal fun i ↦ if i = 0 ∨ i = 1 then ((1 / 2 : ℝ) : ℂ) else 0

private theorem isEffect_twoQubitRankTwoEffect : IsEffect twoQubitRankTwoEffect where
  posSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  one_sub_posSemidef := by
    have hsub : (1 : Matrix (Fin 4) (Fin 4) ℂ) - twoQubitRankTwoEffect =
        diagonal fun i ↦ if i = 0 then (0 : ℂ) else if i = 1 then ((1 / 2 : ℝ) : ℂ) else 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoQubitRankTwoEffect]
      norm_num
    rw [hsub]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩

private theorem isEffect_twoQubitRankOneEffect : IsEffect twoQubitRankOneEffect where
  posSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  one_sub_posSemidef := by
    have hsub : (1 : Matrix (Fin 4) (Fin 4) ℂ) - twoQubitRankOneEffect =
        diagonal fun i ↦ if i = 0 then (0 : ℂ) else 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoQubitRankOneEffect]
    rw [hsub]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp

private theorem isDensityMatrix_twoQubitMixedState : IsDensityMatrix twoQubitMixedState where
  posSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  trace_eq_one := by
    rw [twoQubitMixedState, Matrix.trace_diagonal, Fin.sum_univ_four]
    norm_num

/-- **Joint non-vacuity witness for Theorem `theorem:PGDRegret` (`pgd_regret_bound_diam_two`)**:
On a 2-qubit system (`Fin 4`), the non-trivial rank-2 effect `diag(1, 1/2, 0, 0)` satisfies
`IsEffect` and `‖E‖_F ≤ 2`; the non-constant loss `ℓ(z) = |z - 1/3|` is `1`-Lipschitz with
explicit subderivative `ℓ'(z) = if 1/3 ≤ z then 1 else -1`; and `twoQubitMixedState` is a
non-pure, non-maximally-mixed comparator state. Together they inhabit `pgd_regret_bound_diam_two`
at horizon `T = 4`. -/
theorem witness_pgd_regret_two_qubit :
    let E : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ twoQubitRankTwoEffect
    let ℓ : ℕ → ℝ → ℝ := fun _ z ↦ |z - 1 / 3|
    let ℓ' : ℕ → ℝ → ℝ := fun _ z ↦ if 1 / 3 ≤ z then 1 else -1
    let η : ℝ := 2 / (1 * 2 * Real.sqrt (4 : ℝ))
    (∀ t, IsEffect (E t)) ∧
      (∀ t, ‖E t‖ ≤ (2 : ℝ)) ∧
      (∀ t u v, |ℓ t u - ℓ t v| ≤ 1 * |u - v|) ∧
      (∀ t x, IsSubderiv (ℓ t) x (ℓ' t x)) ∧
      IsDensityMatrix twoQubitMixedState ∧
      ∑ t ∈ Finset.range 4,
          (ℓ t (E t * quantumOGD E ℓ' η t).trace.re -
            ℓ t (E t * twoQubitMixedState).trace.re) ≤
        2 * 1 * 2 * Real.sqrt (4 : ℝ) := by
  intro E ℓ ℓ' η
  have hE : ∀ t, IsEffect (E t) := fun _ ↦ isEffect_twoQubitRankTwoEffect
  have hEnorm : ∀ t, ‖E t‖ ≤ (2 : ℝ) := fun _ ↦ by
    have hsq : ‖twoQubitRankTwoEffect‖ ^ 2 ≤ 4 := by
      rw [FrobMatrix.norm_sq_eq_sum_sq, Fin.sum_univ_four]
      simp [Fin.sum_univ_four, twoQubitRankTwoEffect]
      norm_num
    nlinarith [norm_nonneg twoQubitRankTwoEffect]
  have hLip : ∀ t u v, |ℓ t u - ℓ t v| ≤ 1 * |u - v| := fun _ u v ↦ by
    rw [one_mul]
    simpa [ℓ, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - 1 / 3) (v - 1 / 3)
  have hsub : ∀ t x, IsSubderiv (ℓ t) x (ℓ' t x) := fun _ x ↦ isSubderiv_iff.mpr fun y ↦ by
    dsimp only [ℓ, ℓ']
    split_ifs with hx
    · rw [abs_of_nonneg (by linarith)]
      have hy := le_abs_self (y - 1 / 3)
      linarith
    · rw [abs_of_neg (by linarith)]
      have hy := neg_le_abs (y - 1 / 3)
      linarith
  exact ⟨hE, hEnorm, hLip, hsub, isDensityMatrix_twoQubitMixedState,
    pgd_regret_bound_diam_two zero_lt_one (by norm_num) (fun t ↦ (hE t).isHermitian) hEnorm
      hLip hsub (by norm_num : 0 < 4) isDensityMatrix_twoQubitMixedState⟩

/-- **Joint non-vacuity witness for Corollaries 1 and 2**:
On a 2-qubit system (`Fintype.card (Fin 4) = 2 ^ 2`), `twoQubitRankOneEffect` is a valid effect of
rank `1` and entrywise sparsity `1`, and `ℓ(z) = |z - 1/4|` is convex and `1`-Lipschitz, jointly
inhabiting both `corollary_low_rank_regret` and `corollary_sparse_regret` (`r = κ = 1 < 2 = n`). -/
theorem witness_corollaries_two_qubit :
    let E : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ twoQubitRankOneEffect
    let ℓ : ℕ → ℝ → ℝ := fun _ z ↦ |z - 1 / 4|
    Fintype.card (Fin 4) = 2 ^ 2 ∧
      (∀ t, IsEffect (E t)) ∧
      (∀ t, (E t).rank ≤ 1) ∧
      (∀ t, IsEntrySparse (E t) 1) ∧
      (∀ t, ConvexOn ℝ Set.univ (ℓ t)) ∧
      (∀ t u v, |ℓ t u - ℓ t v| ≤ 1 * |u - v|) ∧
      (∃ ω : ℕ → Matrix (Fin 4) (Fin 4) ℂ, (∀ t, IsDensityMatrix (ω t)) ∧
        ∀ U, IsDensityMatrix U →
          ∑ t ∈ Finset.range 4, (ℓ t (E t * ω t).trace.re - ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * 1 * Real.sqrt ((min 1 2 : ℝ) * (4 : ℝ))) := by
  intro E ℓ
  have hcard : Fintype.card (Fin 4) = 2 ^ 2 := by decide
  have hE : ∀ t, IsEffect (E t) := fun _ ↦ isEffect_twoQubitRankOneEffect
  have hsp : ∀ t, IsEntrySparse (E t) 1 := fun _ ↦ by
    classical
    rw [isEntrySparse_iff]
    have hsub : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        twoQubitRankOneEffect p.1 p.2 ≠ 0) ⊆ {(0, 0)} := by
      intro p hp
      have hne := (Finset.mem_filter.mp hp).2
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [twoQubitRankOneEffect] at hne ⊢
    exact (Finset.card_le_card hsub).trans (by simp)
  have hrank : ∀ t, (E t).rank ≤ 1 := fun t ↦
    (hsp t).isDiagSparse.rank_le (hE t).posSemidef
  have hconv : ∀ t, ConvexOn ℝ Set.univ (ℓ t) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [ℓ, smul_eq_mul]
    have hsplit : a * x + b * y - 1 / 4 = a * (x - 1 / 4) + b * (y - 1 / 4) := by
      linear_combination (1 / 4 : ℝ) * hab
    rw [hsplit]
    calc |a * (x - 1 / 4) + b * (y - 1 / 4)|
        ≤ |a * (x - 1 / 4)| + |b * (y - 1 / 4)| := abs_add_le _ _
      _ = a * |x - 1 / 4| + b * |y - 1 / 4| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hLip : ∀ t u v, |ℓ t u - ℓ t v| ≤ 1 * |u - v| := fun _ u v ↦ by
    rw [one_mul]
    simpa [ℓ, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - 1 / 4) (v - 1 / 4)
  refine ⟨hcard, hE, hrank, hsp, hconv, hLip, ?_⟩
  obtain ⟨A, hA, hreg⟩ := corollary_sparse_regret hcard 1 (L := 1) zero_le_one 4
  refine ⟨fun t ↦ A t fun s : Fin t ↦ (E s.1, ℓ s.1), fun t ↦ hA t _, fun U hU ↦ ?_⟩
  simpa using hreg E ℓ hE hsp hconv hLip U hU

/-- **Joint non-vacuity witness for the multi-outcome FTL Proposition**:
On a single-qubit mixed state `ρ = diag(2/3, 1/3)` and a genuine 3-outcome POVM
`E_0 = diag(1, 0), E_1 = diag(0, 1/2), E_2 = diag(0, 1/2)` (summing to `1`), the FTL averaging
strategy starting at `x₀ = 0` inhabits `multiOutcome_ftl_regret_le` at `T = 5`. -/
theorem witness_multiOutcome_ftl_three_outcome :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      diagonal fun i ↦ if i = 0 then ((2 / 3 : ℝ) : ℂ) else ((1 / 3 : ℝ) : ℂ)
    let E : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun _ k ↦
      if k = 0 then diagonal fun i ↦ if i = 0 then (1 : ℂ) else 0
      else diagonal fun i ↦ if i = 0 then (0 : ℂ) else ((1 / 2 : ℝ) : ℂ)
    let b : ℕ → EuclideanSpace ℝ (Fin 3) := fun t ↦ outcomeProbVec (E t) ρ
    IsDensityMatrix ρ ∧
      (∀ t, IsSubPOVM (E t)) ∧
      ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 3),
        ∑ t ∈ Finset.range 5, (‖ftlAvg 0 b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
          8 * (1 + Real.log (5 : ℝ)) := by
  intro ρ E b
  have hρ : IsDensityMatrix ρ := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
  have hE : ∀ t, IsSubPOVM (E t) := fun _ ↦ by
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
        fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
      · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
        fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
      · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
        fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    · have hsum : ∑ k : Fin 3, E 0 k = 1 := by
        rw [Fin.sum_univ_three]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E]
        norm_num
      have hzero : (1 : Matrix (Fin 2) (Fin 2) ℂ) - ∑ k : Fin 3, E 0 k = 0 := by
        rw [hsum, sub_self]
      simpa only [E] using hzero ▸ PosSemidef.zero
  have hx₀ : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by simp
  exact ⟨hρ, hE, hx₀, fun u ↦ multiOutcome_ftl_regret_le hρ hE hx₀ 5 u⟩

/-- **Concrete witness for Lemma `lemma:quadOverSimplex`**:
For the mixed-sign Hermitian matrix `P = diag(2, -1)`, the unique water-filling threshold is
`μ = 1` and the Frobenius projection onto `D(ℂ^2)` is `diag(1, 0)`. -/
theorem witness_lemma_quadOverSimplex :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -1
    waterFillingThreshold d = 1 ∧
      stateProj (Fin 2) (diagonal fun i ↦ (d i : ℂ)) =
        diagonal fun i ↦ if i = 0 then (1 : ℂ) else 0 := by
  intro d
  have hμ : waterFillingThreshold d = 1 := by
    refine eq_of_sum_max_sub_eq_one (sum_max_sub_waterFillingThreshold d) ?_
    rw [Fin.sum_univ_two]
    norm_num [d]
  refine ⟨hμ, ?_⟩
  rw [stateProj_diagonal d, hμ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d]

end Papers.arxiv_2608_05740
