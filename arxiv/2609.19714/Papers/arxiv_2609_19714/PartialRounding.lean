module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.PotentialMoment

/-!
# Joint Partial Rounding (`prop:partial`, `eq:partial-error`, `eq:joint-tail`)

This module combines the walk discrepancy bound (`walkFinalPMF_spec_C_mul`), the exponential
potential moment (`iterTrackedPMF_exp_moment_final`), and the frozen-column lower bound
(`trackedPsi_gt_card_div_hundred_of_subset_frozenB`) via finite-support Markov's inequality to
establish Proposition `prop:partial` (`eq:partial-error` and `eq:joint-tail`) in Dylan J.
Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*:

1. **Finite-support `PMF` Markov inequality (`pmf_toOuterMeasure_toReal_le_div`)**: transfers
   `tsum` expectation bounds on `PMF`s with finite support to `toOuterMeasure` tail estimates.
2. **Joint tail bound (`walkFinalPMF_joint_tail`, `eq:joint-tail`)**: proves
   `P(R ⊆ B) ≤ exp (-c_tail_val * b^3 * |R| / d)` for every independent set `R` of
   `columnGraph A`.
3. **Partial rounding (`partialRoundPMF`, `partialRoundPMF_spec`, `exists_partial_rounding`)**:
   packages `prop:partial` together with the polynomial walk step-count bound
   `walkDetSteps_walkEps_le`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Finite-Support `PMF` Markov Inequality -/

section PmfMarkov

/-- Finite-sum formula for `(μ.toOuterMeasure s).toReal` when `μ.support ⊆ t`. -/
theorem pmf_toOuterMeasure_toReal_eq_sum {α : Type*} (μ : PMF α) {t : Finset α}
    (ht : μ.support ⊆ (t : Set α)) (s : Set α) [DecidablePred (· ∈ s)] :
    (μ.toOuterMeasure s).toReal = ∑ a ∈ t.filter (· ∈ s), (μ a).toReal := by
  have hts : μ.toOuterMeasure s = ∑ a ∈ t.filter (· ∈ s), μ a := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a : α, s.indicator μ a
        = ∑ a ∈ t.filter (· ∈ s), s.indicator μ a := by
          refine tsum_eq_sum fun a ha ↦ ?_
          by_cases has : a ∈ s
          · have ha_t : a ∉ t := fun hm ↦ ha (Finset.mem_filter.mpr ⟨hm, has⟩)
            have ha_supp : a ∉ μ.support := fun hm ↦ ha_t (Finset.mem_coe.mp (ht hm))
            rw [PMF.mem_support_iff, not_not] at ha_supp
            simp [Set.indicator_of_mem has, ha_supp]
          · simp [Set.indicator_of_notMem has]
      _ = ∑ a ∈ t.filter (· ∈ s), μ a :=
          Finset.sum_congr rfl fun a ha ↦ Set.indicator_of_mem (Finset.mem_filter.mp ha).2 μ
  rw [hts, ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a]

/-- Markov inequality for a finite-support `PMF`: if `0 < c`, `0 ≤ f` on `μ.support`, and
`c ≤ f a` whenever `a ∈ s ∩ μ.support`, then `(μ.toOuterMeasure s).toReal ≤ E[f] / c`. -/
theorem pmf_toOuterMeasure_toReal_le_div {α : Type*} (μ : PMF α) (hfin : μ.support.Finite)
    (s : Set α) (f : α → ℝ) {c : ℝ} (hc : 0 < c)
    (hf0 : ∀ a ∈ μ.support, 0 ≤ f a) (hfs : ∀ a ∈ μ.support, a ∈ s → c ≤ f a) :
    (μ.toOuterMeasure s).toReal ≤ (∑' a : α, (μ a).toReal * f a) / c := by
  classical
  let t : Finset α := hfin.toFinset
  have ht : μ.support ⊆ (t : Set α) := fun a ha ↦ by simpa [t] using ha
  have hmem : ∀ a ∈ t, a ∈ μ.support := fun a ha ↦ by simpa [t] using ha
  rw [pmf_toOuterMeasure_toReal_eq_sum μ ht s, le_div_iff₀ hc, Finset.sum_mul]
  calc ∑ a ∈ t.filter (· ∈ s), (μ a).toReal * c
      ≤ ∑ a ∈ t.filter (· ∈ s), (μ a).toReal * f a := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [Finset.mem_filter] at ha
        exact mul_le_mul_of_nonneg_left (hfs a (hmem a ha.1) ha.2) ENNReal.toReal_nonneg
    _ ≤ ∑ a ∈ t, (μ a).toReal * f a := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ ↦ ?_
        exact mul_nonneg ENNReal.toReal_nonneg (hf0 a (hmem a ha))
    _ = ∑' a : α, (μ a).toReal * f a := (tsum_eq_sum_of_support_subset μ ht f).symm

end PmfMarkov

/-! ### Joint Tail Bound and Partial Rounding (`prop:partial`) -/

section PartialRounding

open scoped Matrix

/-- Universal constant `c = 10⁻¹¹` in the joint tail bound (`eq:joint-tail`). -/
noncomputable def c_tail_val : ℝ := 1 / 100000000000

/-- Definitional formula for `c_tail_val`. -/
theorem c_tail_val_def : c_tail_val = (1 / 100000000000 : ℝ) := by rfl

/-- Positivity of `c_tail_val`. -/
theorem c_tail_val_pos : 0 < c_tail_val := by
  rw [c_tail_val_def]; norm_num

/-- Output distribution of Algorithm 1 (`alg:partial`) run with inverse-polynomial step size
`walkEps n d` for `walkDetSteps n (walkEps n d)` steps. -/
noncomputable def partialRoundPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) : PMF ((Fin n → ℝ) × Finset (Fin n)) :=
  walkFinalPMF A d b (walkEps n d) z

/-- Definitional formula for `partialRoundPMF`. -/
theorem partialRoundPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) :
    partialRoundPMF A d b z = walkFinalPMF A d b (walkEps n d) z := by rfl

/-- `partialRoundPMF` always has finite support. -/
theorem partialRoundPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) : (partialRoundPMF A d b z).support.Finite :=
  walkFinalPMF_support_finite A d b (walkEps n d) z

/-- Polynomial bound on the deterministic iteration count `walkDetSteps n (walkEps n d)` when
`1 ≤ d`. -/
theorem walkDetSteps_walkEps_le (n : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (walkDetSteps n (walkEps n d) : ℝ) ≤ (((max 1 n : ℕ) : ℝ) * d) ^ 25 + 2 := by
  let N : ℝ := ((max 1 n : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast le_max_left 1 n
  have hnN : (n : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast le_max_right 1 n
  have heps_pos : 0 < walkEps n d := walkEps_pos n (by linarith)
  have heps_eq : walkEps n d = 1 / (N * d) ^ 12 := walkEps_def n d
  have hceil : (walkDetSteps n (walkEps n d) : ℝ) ≤ (n : ℝ) / (walkEps n d) ^ 2 + 2 := by
    rw [walkDetSteps_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (sq_nonneg (walkEps n d)))]
  have hdiv : (n : ℝ) / (walkEps n d) ^ 2 = (n : ℝ) * (N * d) ^ 24 := by
    rw [heps_eq, one_div, inv_pow, ← pow_mul, div_inv_eq_mul]
  have hn_le_Nd : (n : ℝ) ≤ N * d := hnN.trans (le_mul_of_one_le_right (by linarith) hd)
  have hprod : (n : ℝ) * (N * d) ^ 24 ≤ (N * d) ^ 25 := by
    calc (n : ℝ) * (N * d) ^ 24 ≤ (N * d) * (N * d) ^ 24 :=
          mul_le_mul_of_nonneg_right hn_le_Nd (by positivity)
      _ = (N * d) ^ 25 := by ring
  linarith

/-- Equation `eq:joint-tail`: for every independent set `R` of `columnGraph A`, the probability
that `R ⊆ B` under `walkFinalPMF A d b (walkEps n d) z` is at most
`exp (-c_tail_val * b^3 * R.card / d)`. -/
theorem walkFinalPMF_joint_tail {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b) (hbd : b ≤ c₀_val * d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (hR : (columnGraph A).IsIndepSet (R : Set (Fin n))) :
    ((walkFinalPMF A d b (walkEps n d) z).toOuterMeasure {p | R ⊆ p.2}).toReal ≤
      Real.exp (-c_tail_val * b ^ 3 * (R.card : ℝ) / d) := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hbd' : b ≤ d := by rw [c₀_val_def, one_mul] at hbd; exact hbd
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  let eps := walkEps n d
  have heps_pos : 0 < eps := walkEps_pos n hd_pos
  rcases R.eq_empty_or_nonempty with rfl | hR_ne
  · simp only [Finset.empty_subset, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div,
      Real.exp_zero, Set.ofPred_true]
    have hle1 : (walkFinalPMF A d b eps z).toOuterMeasure Set.univ ≤ 1 :=
      le_of_eq (((walkFinalPMF A d b eps z).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
        (Set.subset_univ _))
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  · let μ := iterTrackedPMF A d b eps R z (walkDetSteps n eps)
    have hproj :
        (walkFinalPMF A d b eps z).toOuterMeasure {p | R ⊆ p.2} =
          μ.toOuterMeasure {ts | R ⊆ ts.walk.frozenB} := by
      rw [walkFinalPMF_toOuterMeasure_subset_eq, ← iterTrackedPMF_map_walk A d b eps R z,
        PMF.toOuterMeasure_map_apply]
      rfl
    have hmarkov :
        (μ.toOuterMeasure {ts | R ⊆ ts.walk.frozenB}).toReal ≤
          (∑' ts : TrackedWalkState m n,
            (μ ts).toReal * Real.exp (walkNu d b * trackedPsi A d b R ts)) /
            Real.exp (walkNu d b * (R.card : ℝ) / 100) := by
      refine pmf_toOuterMeasure_toReal_le_div μ
        (iterTrackedPMF_support_finite A d b eps R z (walkDetSteps n eps))
        {ts | R ⊆ ts.walk.frozenB}
        (fun ts ↦ Real.exp (walkNu d b * trackedPsi A d b R ts))
        (Real.exp_pos _) (fun _ _ ↦ (Real.exp_pos _).le) fun ts hts hsub ↦ ?_
      have htrack := iterTrackedPMF_support_invariant hA hz hd_pos hb_pos hbd' hd_col
        heps_pos.le hR (walkDetSteps n eps) ts hts
      have hpsi := trackedPsi_gt_card_div_hundred_of_subset_frozenB hd_pos htrack hR_ne hsub
      have hnu_pos : 0 < walkNu d b := by rw [walkNu_def]; positivity
      exact Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hpsi.le hnu_pos.le
        linarith)
    have hmom := iterTrackedPMF_exp_moment_final (n := n) (z := z) hA hz hd hb_low hbd hd_col hR
    have hdiv_le :
        (∑' ts : TrackedWalkState m n,
            (μ ts).toReal * Real.exp (walkNu d b * trackedPsi A d b R ts)) /
            Real.exp (walkNu d b * (R.card : ℝ) / 100) ≤
          Real.exp (walkNu d b * (R.card : ℝ) / 500) /
            Real.exp (walkNu d b * (R.card : ℝ) / 100) :=
      div_le_div_of_nonneg_right hmom (Real.exp_pos _).le
    have hexp_eq :
        Real.exp (walkNu d b * (R.card : ℝ) / 500) /
            Real.exp (walkNu d b * (R.card : ℝ) / 100) =
          Real.exp (-(4 / 500 : ℝ) * walkNu d b * (R.card : ℝ)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hexp_tail :
        Real.exp (-(4 / 500 : ℝ) * walkNu d b * (R.card : ℝ)) ≤
          Real.exp (-c_tail_val * b ^ 3 * (R.card : ℝ) / d) := by
      refine Real.exp_le_exp.mpr ?_
      have hcoef : c_tail_val * b ^ 3 / d ≤ (4 / 500 : ℝ) * walkNu d b := by
        rw [c_tail_val_def, walkNu_def]
        have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb_pos.le 3
        have hnum : (1 / 100000000000 : ℝ) * (b ^ 3 / d) ≤
            (1 / 62500000000 : ℝ) * (b ^ 3 / d) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hb3 hd_pos.le)
        linarith [show (1 / 100000000000 : ℝ) * (b ^ 3 / d) =
            (1 / 100000000000 : ℝ) * b ^ 3 / d by ring,
          show (4 / 500 : ℝ) * (b ^ 3 / (500000000 * d)) =
            (1 / 62500000000 : ℝ) * (b ^ 3 / d) by ring]
      have hr : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg R.card
      have hmul := mul_le_mul_of_nonneg_right hcoef hr
      linarith [show -c_tail_val * b ^ 3 * (R.card : ℝ) / d =
          -(c_tail_val * b ^ 3 / d * (R.card : ℝ)) by ring]
    rw [hproj]
    exact hmarkov.trans (hdiv_le.trans (hexp_eq ▸ hexp_tail))

/-- Specification of `partialRoundPMF` (`prop:partial`): finite support, cube & sign
membership (`eq:partial-error`), discrepancy `‖A *ᵥ (x - z)‖ ≤ C_val * b`, and joint tail
`P(R ⊆ B) ≤ exp (-c_tail_val * b^3 * |R| / d)` (`eq:joint-tail`). -/
theorem partialRoundPMF_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b) (hbd : b ≤ c₀_val * d) :
    (partialRoundPMF A d b z).support.Finite ∧
      (∀ p ∈ (partialRoundPMF A d b z).support,
        (∀ j : Fin n, |p.1 j| ≤ 1) ∧
          (∀ j ∉ p.2, p.1 j = 1 ∨ p.1 j = -1) ∧
          ‖A *ᵥ (p.1 - z)‖ ≤ C_val * b) ∧
      (∀ R : Finset (Fin n), (columnGraph A).IsIndepSet (R : Set (Fin n)) →
        ((partialRoundPMF A d b z).toOuterMeasure {p | R ⊆ p.2}).toReal ≤
          Real.exp (-c_tail_val * b ^ 3 * (R.card : ℝ) / d)) := by
  obtain ⟨heps0, heps1_third, hneps, _, _⟩ := walkEps_bounds (n := n) hd hb_low hbd
  refine ⟨partialRoundPMF_support_finite A d b z, ?_, fun R hR ↦ ?_⟩
  · exact walkFinalPMF_spec_C_mul hA hz hd hb_low hbd hd_col heps0 (by linarith) hneps
  · exact walkFinalPMF_joint_tail hA hz hd hb_low hbd hd_col hR

/-- Proposition `prop:partial` (existential formulation): universal constants `c, C, c₀, d₀ > 0`
yielding `partialRoundPMF` with `eq:partial-error`, `eq:joint-tail`, and a polynomial walk
iteration bound. -/
theorem exists_partial_rounding :
    ∃ c C c₀ d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < d₀ ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ) (z : Fin n → ℝ),
        (∀ r c, |A r c| ≤ 1) → (∀ j : Fin n, absColSum A j ≤ d) →
        (∀ j : Fin n, |z j| ≤ 1) → d₀ ≤ d → C * √d ≤ b → b ≤ c₀ * d →
        ∃ μ : PMF ((Fin n → ℝ) × Finset (Fin n)),
          μ.support.Finite ∧
          (∀ p ∈ μ.support,
            (∀ j : Fin n, |p.1 j| ≤ 1) ∧
              (∀ j ∉ p.2, p.1 j = 1 ∨ p.1 j = -1) ∧
              ‖A *ᵥ (p.1 - z)‖ ≤ C * b) ∧
          (∀ R : Finset (Fin n), (columnGraph A).IsIndepSet (R : Set (Fin n)) →
            (μ.toOuterMeasure {p | R ⊆ p.2}).toReal ≤
              Real.exp (-c * b ^ 3 * (R.card : ℝ) / d)) := by
  refine ⟨c_tail_val, C_val, c₀_val, d₀_val, c_tail_val_pos,
    by rw [C_val_def]; norm_num, by rw [c₀_val_def]; norm_num, by rw [d₀_val_def]; norm_num, ?_⟩
  intro m n A d b z hA hd_col hz hd hb_low hbd
  exact ⟨partialRoundPMF A d b z, partialRoundPMF_spec hA hd_col hz hd hb_low hbd⟩

end PartialRounding

end Papers.arxiv_2609_19714
