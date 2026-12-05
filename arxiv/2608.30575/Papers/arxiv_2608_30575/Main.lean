module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_30575.Divergence
public import Papers.arxiv_2608_30575.LebesguePoint

/-!
# Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points

This module assembles the main theorem and conjecture refutations of Ushangi Goginava,
*A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points*
(`arXiv:2608.30575v1`), combining the block-recursive subsequence construction
(`Papers.arxiv_2608_30575.belinskySeq`), the integrable `2π`-periodic counterexample function
(`Papers.arxiv_2608_30575.belinskyFun` and `Papers.arxiv_2608_30575.belinskyComplexFun`), the
Lebesgue-point property at the origin, and the unboundedness of the subsequential Cesàro means at
`0`.

Specifically, we prove that `Papers.arxiv_2608_30575.belinskySeq` is strictly convex, convex,
positive, strictly increasing, and satisfies the Carleson–Trigub–Zagorodniĭ logarithmic growth
bound `Papers.arxiv_2608_30575.HasCTZGrowth` via its polynomial bound `belinskySeq m ≤ 7 * m ^ 8`,
establish the joint counterexample specification and existential main theorems in both
complex-valued and real-valued forms on `AddCircle (2 * Real.pi)`, and deduce the negation of
`Papers.arxiv_2608_30575.BelinskyConjecture` and of its sufficiency direction
`Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`.

## Main declarations

* `Papers.arxiv_2608_30575.isStrictlyConvexNatSeq_belinskySeq`,
  `Papers.arxiv_2608_30575.isConvexNatSeq_belinskySeq`,
  `Papers.arxiv_2608_30575.isPosIncreasingNatSeq_belinskySeq`,
  `Papers.arxiv_2608_30575.hasCTZGrowth_belinskySeq`: strict convexity, convexity, positivity and
  strict monotonicity, and Carleson–Trigub–Zagorodniĭ growth of
  `Papers.arxiv_2608_30575.belinskySeq`.
* `Papers.arxiv_2608_30575.belinsky_counterexample_spec`: explicit joint specification of the
  counterexample pair `(Papers.arxiv_2608_30575.belinskySeq,
  Papers.arxiv_2608_30575.belinskyComplexFun)`.
* `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean`,
  `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean_real`: existence of a
  strictly convex positive increasing integer subsequence bounded by `7 m^8` and an integrable
  function on `AddCircle (2 * Real.pi)` (complex-valued and real-valued, respectively) vanishing at
  its Lebesgue point `0` with unbounded subsequential Cesàro means at `0`.
* `Papers.arxiv_2608_30575.not_belinskySufficiencyConjecture`,
  `Papers.arxiv_2608_30575.not_belinskyConjecture`: disproof of the sufficiency assertion of
  Belinsky's 1997 conjecture and of the full equivalence conjecture.

## Source correspondence

* Section 1 (`belinsky_counterexample_31.08.tex`, lines 118–143)
  and Section 2 (lines 146–529):
  * Theorem 1 (lines 130–142; proved across Steps 1–6, lines 148–529):
    `Papers.arxiv_2608_30575.isStrictlyConvexNatSeq_belinskySeq`,
    `Papers.arxiv_2608_30575.isPosIncreasingNatSeq_belinskySeq`,
    `Papers.arxiv_2608_30575.belinsky_counterexample_spec`,
    `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean`,
    `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean_real`.
  * Disproof of Conjecture 1 (Belinsky, 1997; lines 118–128):
    `Papers.arxiv_2608_30575.isConvexNatSeq_belinskySeq`,
    `Papers.arxiv_2608_30575.hasCTZGrowth_belinskySeq`,
    `Papers.arxiv_2608_30575.not_belinskySufficiencyConjecture`,
    `Papers.arxiv_2608_30575.not_belinskyConjecture`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Finset

namespace Papers.arxiv_2608_30575

attribute [local instance] factTwoPiPos

/-! ### 1. Structural and Growth Properties of `belinskySeq` -/

/-- Goginava's subsequence `Papers.arxiv_2608_30575.belinskySeq` is strictly convex on `m ≥ 1`. -/
theorem isStrictlyConvexNatSeq_belinskySeq : IsStrictlyConvexNatSeq belinskySeq := by
  rw [isStrictlyConvexNatSeq_iff]
  intro m hm
  exact belinskySeq_strictlyConvex hm

/-- Goginava's subsequence `Papers.arxiv_2608_30575.belinskySeq` is convex on `m ≥ 1`. -/
theorem isConvexNatSeq_belinskySeq : IsConvexNatSeq belinskySeq :=
  isStrictlyConvexNatSeq_belinskySeq.isConvexNatSeq

/-- Goginava's subsequence `Papers.arxiv_2608_30575.belinskySeq` is a positive strictly increasing
integer sequence on `m ≥ 1`. -/
theorem isPosIncreasingNatSeq_belinskySeq : IsPosIncreasingNatSeq belinskySeq := by
  rw [isPosIncreasingNatSeq_iff]
  exact ⟨fun _ hm ↦ belinskySeq_pos hm, fun _ hm ↦ belinskySeq_strictMonoOn hm⟩

/-- Because `belinskySeq m ≤ 7 * m ^ 8` for all `m ≥ 1`, `Papers.arxiv_2608_30575.belinskySeq`
satisfies the Carleson–Trigub–Zagorodniĭ logarithmic growth condition
`Papers.arxiv_2608_30575.HasCTZGrowth`. -/
theorem hasCTZGrowth_belinskySeq : HasCTZGrowth belinskySeq := by
  refine hasCTZGrowth_of_le_mul_pow (C₀ := 7) (k := 8) (by norm_num) fun n hn ↦ ?_
  exact_mod_cast belinskySeq_le_seven_mul_pow_eight hn

/-! ### 2. Main Counterexample Theorems -/

/-- Joint counterexample specification for `(Papers.arxiv_2608_30575.belinskySeq,
Papers.arxiv_2608_30575.belinskyComplexFun)`:
`belinskySeq` is strictly convex, positive, strictly increasing, and bounded by `7 * m ^ 8` for
`m ≥ 1`, while `belinskyComplexFun` is Haar-integrable on `AddCircle (2 * Real.pi)` with circle
Lebesgue point `0`, value `belinskyComplexFun 0 = 0`, and unbounded subsequential Cesàro means at
`0` in both extended norm supremum and real norm thresholds. -/
theorem belinsky_counterexample_spec :
    IsStrictlyConvexNatSeq belinskySeq ∧
      IsPosIncreasingNatSeq belinskySeq ∧
      Integrable belinskyComplexFun AddCircle.haarAddCircle ∧
      (∀ m ≥ 1, belinskySeq m ≤ 7 * m ^ 8) ∧
      IsCircleLebesguePoint belinskyComplexFun 0 ∧
      belinskyComplexFun 0 = 0 ∧
      (⨆ m : {m : ℕ // 1 ≤ m}, ‖subseqCesaroMean belinskySeq m.1 belinskyComplexFun 0‖ₑ) = ⊤ ∧
      (∀ B : ℝ, ∃ m ≥ 1, B < ‖subseqCesaroMean belinskySeq m belinskyComplexFun 0‖) :=
  ⟨isStrictlyConvexNatSeq_belinskySeq,
    isPosIncreasingNatSeq_belinskySeq,
    integrable_belinskyComplexFun,
    fun _ hm ↦ belinskySeq_le_seven_mul_pow_eight hm,
    isCircleLebesguePoint_belinskyComplexFun_zero,
    belinskyComplexFun_zero,
    iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top,
    forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun⟩

/-- There exist a strictly convex positive strictly increasing integer sequence `a` with
`a m ≤ 7 * m ^ 8` for all `m ≥ 1` and a Haar-integrable function `f : AddCircle (2 * Real.pi) → ℂ`
for which `0` is a circle Lebesgue point, `f 0 = 0`, and the subsequential Cesàro means at `0` have
infinite extended-norm supremum over `m ≥ 1`. -/
theorem exists_strictlyConvex_subseq_unbounded_cesaroMean :
    ∃ (a : ℕ → ℕ) (f : AddCircle (2 * Real.pi) → ℂ),
      IsStrictlyConvexNatSeq a ∧
      IsPosIncreasingNatSeq a ∧
      Integrable f AddCircle.haarAddCircle ∧
      (∀ m ≥ 1, a m ≤ 7 * m ^ 8) ∧
      IsCircleLebesguePoint f 0 ∧
      f 0 = 0 ∧
      (⨆ m : {m : ℕ // 1 ≤ m}, ‖subseqCesaroMean a m.1 f 0‖ₑ) = ⊤ :=
  ⟨belinskySeq, belinskyComplexFun,
    isStrictlyConvexNatSeq_belinskySeq,
    isPosIncreasingNatSeq_belinskySeq,
    integrable_belinskyComplexFun,
    fun _ hm ↦ belinskySeq_le_seven_mul_pow_eight hm,
    isCircleLebesguePoint_belinskyComplexFun_zero,
    belinskyComplexFun_zero,
    iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top⟩

/-- Real-valued counterexample theorem: there exist a strictly convex positive strictly increasing
integer sequence `a` with `a m ≤ 7 * m ^ 8` for all `m ≥ 1` and a real Haar-integrable function
`f : AddCircle (2 * Real.pi) → ℝ` for which `0` is both a circle Lebesgue point and a Euclidean
open-ball Lebesgue point of its `2π`-periodic lift on `ℝ`, `f 0 = 0`, and the arithmetic means of
the subsequential Fourier partial sums `AddCircle.circlePartialSum (a k) (fun x ↦ (f x : ℂ)) 0`
are unbounded over `m ≥ 1`. -/
theorem exists_strictlyConvex_subseq_unbounded_cesaroMean_real :
    ∃ (a : ℕ → ℕ) (f : AddCircle (2 * Real.pi) → ℝ),
      IsStrictlyConvexNatSeq a ∧
      IsPosIncreasingNatSeq a ∧
      Integrable f AddCircle.haarAddCircle ∧
      (∀ m ≥ 1, a m ≤ 7 * m ^ 8) ∧
      IsCircleLebesguePoint (fun x ↦ (f x : ℂ)) 0 ∧
      IsLebesguePoint volume (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) 0 ∧
      f 0 = 0 ∧
      ∀ B : ℝ, ∃ m ≥ (1 : ℕ),
        B < ‖((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m,
          AddCircle.circlePartialSum (a k) (fun x ↦ (f x : ℂ)) 0‖ := by
  refine ⟨belinskySeq, belinskyFun,
    isStrictlyConvexNatSeq_belinskySeq,
    isPosIncreasingNatSeq_belinskySeq,
    integrable_belinskyFun,
    fun _ hm ↦ belinskySeq_le_seven_mul_pow_eight hm,
    ?_,
    isLebesguePoint_belinskyFun_zero,
    belinskyFun_zero,
    fun B ↦ ?_⟩
  · rw [← belinskyComplexFun_def]
    exact isCircleLebesguePoint_belinskyComplexFun_zero
  · obtain ⟨m, hm, hlt⟩ := forall_exists_lt_norm_subseqCesaroMean_belinskyComplexFun B
    refine ⟨m, hm, ?_⟩
    rwa [← belinskyComplexFun_def, ← subseqCesaroMean_apply]

/-! ### 3. Disproof of Belinsky's Conjecture -/

/-- Disproof of the sufficiency assertion of Belinsky's 1997 conjecture
(`Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`): the Carleson–Trigub–Zagorodniĭ
logarithmic growth condition for convex positive increasing integer subsequences does not imply
convergence of subsequential Cesàro means at every circle Lebesgue point of every Haar-integrable
function on `AddCircle (2 * Real.pi)`. -/
theorem not_belinskySufficiencyConjecture : ¬ BelinskySufficiencyConjecture := by
  intro h
  exact not_tendsto_subseqCesaroMean_belinskyComplexFun_zero (belinskyComplexFun 0)
    (belinskySufficiencyConjecture_iff.mp h belinskySeq isConvexNatSeq_belinskySeq
      isPosIncreasingNatSeq_belinskySeq hasCTZGrowth_belinskySeq belinskyComplexFun
      integrable_belinskyComplexFun 0 isCircleLebesguePoint_belinskyComplexFun_zero)

/-- Disproof of Belinsky's 1997 conjecture (`Papers.arxiv_2608_30575.BelinskyConjecture`): for
convex positive increasing integer subsequences, the Carleson–Trigub–Zagorodniĭ logarithmic growth
condition is not necessary and sufficient for convergence of subsequential Cesàro means at every
circle Lebesgue point of every Haar-integrable function on `AddCircle (2 * Real.pi)`. -/
theorem not_belinskyConjecture : ¬ BelinskyConjecture :=
  fun h ↦ not_belinskySufficiencyConjecture h.to_sufficiency

end Papers.arxiv_2608_30575

end
