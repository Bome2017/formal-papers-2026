module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Larry Ericksen, "Connections
   between colored restricted $b$-ary and ordinary partitions", arXiv:2609.03248,
   https://arxiv.org/abs/2609.03248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2609_03248.Restricted

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Analogues and Recurrences for Restricted $b$-ary Partitions (Sections 3–4)

Formalization of Sections 3–4 (and Example 2.2) of Karl Dilcher and Larry Ericksen,
*"Connections between colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`),
under standard Lean axioms.

## Main declarations
- **Sec. 3**: `restrictedFactorZ`, `restrictedFactorZ_def`, `restrictedPolySeries`,
  `restrictedPolySeries_def`, `restrictedPolyCoeff`, `restrictedPolyCoeff_def`, `restrictedPolyY`,
  `restrictedPolyY_def`, `eval_restrictedPolySeries`, `eval_restrictedPolyCoeff`,
  `eval_restrictedPolyCoeff_one`, `eval_restrictedPolyY`, `restrictedPolyCoeff_zero`,
  `restrictedPoly_recurrence`, `restrictedPolyY_eq_sum_boundedWeakCompositions`,
  `restrictedPolyY_zero`, `restrictedPolyY_one`, `restrictedPolyY_sum`,
  `restrictedPolyY_eq_zero_of_sum_lt`, `example_restrictedPolyCoeff_two_three`,
  `example_restrictedPolyY_two_three`, `example_restrictedBAryCount_two_three_rec`,
  `example_restrictedBAryCount_two_three`, `poly_restrictedPolyY_eq_prod`,
  `hasProd_restrictedPolySeries`, `restrictedSpecY`, `restrictedSpecY_def`,
  `natCast_restrictedSpecY_eq_eval`, `restrictedSpecY_eq_card_boundedWeakCompositions`,
  `restrictedSpecY_zero`, `restrictedSpecY_eq_zero_of_sum_lt`, `poly_restrictedSpecY_eq_prod`,
  `sum_restrictedSpecY`, `restrictedSpecY_self_sub`.
- **Sec. 4**: `restrictedSpecY_eq_coloredOrdAtMostOneCount`, `example_restrictedSpecY_two_three`,
  `restrictedBAryCount_recurrence`, `restrictedBAryCount_recurrence_nat`,
  `boundedWeakCompositions_const_equiv_composition`, `restrictedSpecY_const_eq_card_composition`,
  `restrictedSpecY_const_one`, `example_trinomial_four`, `multStepΛ`, `multStepΛ_def`,
  `multStepΛ_isRestricted`, `sum_multStepΛ`, `multStepEval`, `multStepEval_def`,
  `multStepBAryCount`, `multStepBAryCount_def`, `isColoredBAryMult_multStep_iff`,
  `eval_restrictedPolyCoeff_multStep`, `powerSeriesMk_multStepBAryCount_eq`,
  `hasProd_multStepBAryCount_complex`, `tsum_multStepBAryCount_eq_tprod_complex`,
  `ordPartBoundedCount`, `ordPartBoundedCount_def`, `ordPartBoundedEquivBoundedWeakComp`,
  `eval_restrictedPolyY_multStep`, `poly_ordPartBoundedCount_eq_prod`,
  `multStepBAryCount_recurrence`, `multStepBAryCount_recurrence_nat`,
  `example_ordPartBounded_four_two`, `example_multStepBAryCount_two_four_two`,
  `restricted_nonvacuity_witness`.

## Source correspondence
`connections8.tex`, lines 142–165 and 296–620:
- Sec. 2: `ex:2.2`/`\eqref{2.2}` (`example_restrictedBAryCount_two_three_rec`,
  `example_restrictedBAryCount_two_three`).
- Sec. 3: `def:3.1`, `\eqref{3.1}`, `prop:3.2`/`\eqref{3.2}`–`\eqref{3.3}`,
  `ex:3.3`/`\eqref{3.4}`–`\eqref{3.7}`, `prop:3.4`/`\eqref{3.8}`–`\eqref{3.9}`,
  `cor:3.5`/`\eqref{3.10}`–`\eqref{3.12}`.
- Sec. 4: `lem:3.6`, `ex:3.7`, `prop:3.8`/`\eqref{3.13}`, `lem:3.9`, `ex:3:10`/`\eqref{3.14}`,
  `\eqref{3.15}`, `ex:3.11`/`\eqref{3.16}`, `\eqref{3.17}`, `ex:3.12`/`\eqref{3.18}`,
  `prop:3.13`/`\eqref{3.19}`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped BigOperators Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2609_03248

private lemma coeff_finset_sum_poly {n : ℕ} (c : Fin n → ℕ) (m : Fin n) :
    (∑ k : Fin n, Polynomial.C (c k) * (Polynomial.X : ℕ[X]) ^ k.1).coeff m.1 = c m := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp [Polynomial.coeff_X_pow]
  · intro k _ hk; simp [Polynomial.coeff_X_pow, show m.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
  · intro hnot; exact absurd (Finset.mem_univ m) hnot

/-! ### Section 3: Polynomial analogues and recurrence relations -/

/-- Variable coefficient $z_{i, k}$ for `1 ≤ k ≤ Λ i`, and `0` otherwise. -/
noncomputable def restrictedFactorZ {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R]
    (i : Fin ρ) (k : ℕ) : MvPolynomial ((r : Fin ρ) × Fin (Λ r)) R :=
  if hk : 1 ≤ k ∧ k ≤ Λ i then MvPolynomial.X ⟨i, ⟨k - 1, by omega⟩⟩ else 0

/-- Definitional unfolding of `restrictedFactorZ`. -/
theorem restrictedFactorZ_def {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R]
    (i : Fin ρ) (k : ℕ) :
    restrictedFactorZ Λ R i k =
      if hk : 1 ≤ k ∧ k ≤ Λ i then MvPolynomial.X ⟨i, ⟨k - 1, by omega⟩⟩ else 0 := rfl

private lemma coeff_bAryFactorSeries_restrictedFactorZ {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*)
    [CommRing R] (i : Fin ρ) (k : ℕ) :
    PowerSeries.coeff k (bAryFactorSeries (restrictedFactorZ Λ R i)) =
      if hk : 1 ≤ k ∧ k ≤ Λ i then MvPolynomial.X ⟨i, ⟨k - 1, by omega⟩⟩
      else if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [coeff_bAryFactorSeries_of_pos _ hk, restrictedFactorZ_def, ite_eq_right hk.ne']

/-- Polynomial generating series $\sum_{n \ge 0} C_b^\Lambda(n; Z) q^n$. -/
noncomputable def restrictedPolySeries (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] : (MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R)⟦X⟧ :=
  bAryProductSeries b hb (fun i ↦ bAryFactorSeries (restrictedFactorZ Λ R i))

/-- Definitional unfolding of `restrictedPolySeries`. -/
theorem restrictedPolySeries_def (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] :
    restrictedPolySeries b hb Λ R =
      bAryProductSeries b hb (fun i ↦ bAryFactorSeries (restrictedFactorZ Λ R i)) := rfl

/-- Polynomial analogue $C_b^\Lambda(n; Z)$ in `MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R`. -/
noncomputable def restrictedPolyCoeff (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R :=
  PowerSeries.coeff n (restrictedPolySeries b hb Λ R)

/-- Definitional unfolding of `restrictedPolyCoeff`. -/
theorem restrictedPolyCoeff_def (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] (n : ℕ) :
    restrictedPolyCoeff b hb Λ R n = PowerSeries.coeff n (restrictedPolySeries b hb Λ R) := rfl

/-- Recurrence coefficient polynomial $Y_\nu(Z)$ in `MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R`. -/
noncomputable def restrictedPolyY {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] (ν : ℕ) :
    MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R :=
  PowerSeries.coeff ν (∏ i : Fin ρ, bAryFactorSeries (restrictedFactorZ Λ R i))

/-- Definitional unfolding of `restrictedPolyY`. -/
theorem restrictedPolyY_def {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] (ν : ℕ) :
    restrictedPolyY Λ R ν =
      PowerSeries.coeff ν (∏ i : Fin ρ, bAryFactorSeries (restrictedFactorZ Λ R i)) := rfl

/-- Evaluation of `restrictedPolySeries` under `MvPolynomial.eval z`. -/
theorem eval_restrictedPolySeries (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] (z : ((i : Fin ρ) × Fin (Λ i)) → R) :
    PowerSeries.map (MvPolynomial.eval z) (restrictedPolySeries b hb Λ R) =
      bAryProductSeries b hb (fun i : Fin ρ ↦ bAryFactorSeries (fun k ↦
        if hk : 1 ≤ k ∧ k ≤ Λ i then z ⟨i, ⟨k - 1, by omega⟩⟩ else 0)) := by
  rw [restrictedPolySeries_def, map_bAryProductSeries]
  refine congrArg (bAryProductSeries b hb) (funext fun i ↦ ?_); rw [map_bAryFactorSeries]
  exact congrArg bAryFactorSeries (funext fun k ↦ by rw [restrictedFactorZ_def]; split_ifs <;> simp)

/-- Compatibility of `MvPolynomial.eval z` with `restrictedPolyCoeff`. -/
theorem eval_restrictedPolyCoeff (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] (z : ((i : Fin ρ) × Fin (Λ i)) → R) (n : ℕ) :
    MvPolynomial.eval z (restrictedPolyCoeff b hb Λ R n) =
      PowerSeries.coeff n (bAryProductSeries b hb (fun i : Fin ρ ↦ bAryFactorSeries (fun k ↦
        if hk : 1 ≤ k ∧ k ≤ Λ i then z ⟨i, ⟨k - 1, by omega⟩⟩ else 0))) := by
  rw [restrictedPolyCoeff_def, ← PowerSeries.coeff_map, eval_restrictedPolySeries]

/-- Evaluating `restrictedPolyCoeff b hb Λ ℤ n` at `1` recovers `restrictedBAryCount b ρ Λ n`. -/
theorem eval_restrictedPolyCoeff_one (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ) (n : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (restrictedPolyCoeff b hb Λ ℤ n) =
      (restrictedBAryCount b ρ Λ n : ℤ) := by
  rw [eval_restrictedPolyCoeff, restrictedBAryCount_def,
    ← coeff_bAryProductSeries_indicator_eq_coloredBAryCount hb ρ (fun r m ↦ m ≤ Λ r)
      (fun r ↦ Nat.zero_le (Λ r)) n]
  congr 2; funext i; exact bAryFactorSeries_congr_pos fun k hk ↦ by split_ifs <;> omega

/-- Compatibility of `MvPolynomial.eval z` with `restrictedPolyY`. -/
theorem eval_restrictedPolyY {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R]
    (z : ((i : Fin ρ) × Fin (Λ i)) → R) (ν : ℕ) :
    MvPolynomial.eval z (restrictedPolyY Λ R ν) =
      PowerSeries.coeff ν (∏ i : Fin ρ, bAryFactorSeries (fun k ↦
        if hk : 1 ≤ k ∧ k ≤ Λ i then z ⟨i, ⟨k - 1, by omega⟩⟩ else 0)) := by
  rw [restrictedPolyY_def, ← PowerSeries.coeff_map, map_prod]
  refine congrArg (PowerSeries.coeff ν) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [map_bAryFactorSeries]
  exact congrArg bAryFactorSeries (funext fun k ↦ by rw [restrictedFactorZ_def]; split_ifs <;> simp)

/-- Base value `restrictedPolyCoeff b hb Λ R 0 = 1`. -/
@[simp] theorem restrictedPolyCoeff_zero (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] : restrictedPolyCoeff b hb Λ R 0 = 1 := by
  rw [restrictedPolyCoeff_def, restrictedPolySeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_bAryProductSeries hb fun _ ↦ constantCoeff_bAryFactorSeries _

/-- Polynomial recurrence relation for `restrictedPolyCoeff b hb Λ R` (valid for `2 ≤ b` and any
`ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem restrictedPoly_recurrence (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] (n : ℕ) {j : ℕ} (hj : j < b) :
    restrictedPolyCoeff b hb Λ R (b * n + j) =
      ∑ k ∈ Finset.range ((∑ i : Fin ρ, Λ i) / b + 1),
        restrictedPolyY Λ R (b * k + j) *
          Int.extendZero (fun m ↦ restrictedPolyCoeff b hb Λ R m) ((n : ℤ) - k) := by
  have hbound_fac : ∀ i ∈ (Finset.univ : Finset (Fin ρ)), ∀ m, Λ i < m →
      PowerSeries.coeff m (bAryFactorSeries (restrictedFactorZ Λ R i)) = 0 := fun i _ m hm ↦ by
    rw [coeff_bAryFactorSeries_of_pos _ (by omega), restrictedFactorZ_def, dite_eq_right]
    intro h; omega
  exact coeff_bAryProductSeries_recurrence_bound (bound := ∑ i : Fin ρ, Λ i) hb
    (fun _ ↦ constantCoeff_bAryFactorSeries _)
    (fun m hm ↦ coeff_prod_eq_zero_of_bound Finset.univ Λ _ hbound_fac hm) n hj

/-- Sum-over-bounded-weak-compositions formula for $Y_\nu(Z)$. -/
theorem restrictedPolyY_eq_sum_boundedWeakCompositions {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*)
    [CommRing R] (ν : ℕ) :
    restrictedPolyY Λ R ν =
      ∑ x ∈ Combinatorics.boundedWeakCompositions Λ ν, ∏ i : Fin ρ,
        if h : 1 ≤ x i ∧ x i ≤ Λ i then MvPolynomial.X ⟨i, ⟨x i - 1, by omega⟩⟩ else 1 := by
  rw [restrictedPolyY_def, coeff_prod_eq_sum_boundedWeakCompositions Λ _ (fun i k hk ↦ by
    rw [coeff_bAryFactorSeries_of_pos _ (by omega), restrictedFactorZ_def, dite_eq_right]
    intro h; omega) ν]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hle := (Combinatorics.mem_boundedWeakCompositions_iff.mp hx).1 i
  rw [coeff_bAryFactorSeries_restrictedFactorZ]; split_ifs with h1 h2 <;> simp_all

/-- Base value `restrictedPolyY Λ R 0 = 1`. -/
@[simp] theorem restrictedPolyY_zero {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] :
    restrictedPolyY Λ R 0 = 1 := by
  rw [restrictedPolyY_eq_sum_boundedWeakCompositions, Combinatorics.boundedWeakCompositions_zero,
    Finset.sum_singleton]; exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Linear recurrence polynomial $Y_1(Z) = \sum_{i = 1}^\rho z_{i, 1}$. -/
theorem restrictedPolyY_one {ρ : ℕ} (Λ : Fin ρ → ℕ) (hΛ : IsRestrictedColorBounds Λ)
    (R : Type*) [CommRing R] :
    restrictedPolyY Λ R 1 =
      ∑ i : Fin ρ, MvPolynomial.X ⟨i, ⟨0, ((isRestrictedColorBounds_iff Λ).mp hΛ).2 i⟩⟩ := by
  have hΛ2 := ((isRestrictedColorBounds_iff Λ).mp hΛ).2
  rw [restrictedPolyY_eq_sum_boundedWeakCompositions]
  refine (Finset.sum_bij (fun i _ ↦ Pi.single i 1) ?_ ?_ ?_ ?_).symm
  · intro i _; exact Combinatorics.mem_boundedWeakCompositions_iff.mpr
      ⟨fun r ↦ by by_cases hr : r = i <;> simp [hr, hΛ2], by simp⟩
  · intro i₁ _ i₂ _ h; by_contra hne; have h0 := congrFun h i₁; simp [hne] at h0
  · intro x hx
    rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hx with ⟨_, hsum⟩
    have hex : ∃ i₀ : Fin ρ, x i₀ ≠ 0 := by by_contra h0; push Not at h0; simp [h0] at hsum
    obtain ⟨i₀, hi₀⟩ := hex
    have hx_le := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    refine ⟨i₀, Finset.mem_univ _, funext fun r ↦ ?_⟩; by_cases hr : r = i₀
    · subst hr; simp [show x r = 1 by omega]
    · have h2 : x i₀ + x r ≤ ∑ j : Fin ρ, x j := (Finset.sum_pair (fun h ↦ hr h.symm)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _)
      simp [hr, show x r = 0 by omega]
  · intro i _; rw [Finset.prod_eq_single i]
    · simp [hΛ2 i]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Top recurrence polynomial $Y_\lambda(Z) = \prod_{i = 1}^\rho z_{i, \lambda_i}$. -/
theorem restrictedPolyY_sum {ρ : ℕ} (Λ : Fin ρ → ℕ) (hΛ : IsRestrictedColorBounds Λ)
    (R : Type*) [CommRing R] :
    restrictedPolyY Λ R (∑ i : Fin ρ, Λ i) =
      ∏ i : Fin ρ,
        MvPolynomial.X ⟨i, ⟨Λ i - 1, Nat.sub_lt (((isRestrictedColorBounds_iff Λ).mp hΛ).2 i)
          zero_lt_one⟩⟩ := by
  have hΛ2 := ((isRestrictedColorBounds_iff Λ).mp hΛ).2
  rw [restrictedPolyY_eq_sum_boundedWeakCompositions, Combinatorics.boundedWeakCompositions_sum,
    Finset.sum_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [dite_eq_left]; exact ⟨hΛ2 i, le_rfl⟩

/-- Vanishing of $Y_\mu(Z)$ for $\mu > \lambda = \sum_i \lambda_i$. -/
theorem restrictedPolyY_eq_zero_of_sum_lt {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R]
    {μ : ℕ} (hμ : ∑ i : Fin ρ, Λ i < μ) : restrictedPolyY Λ R μ = 0 := by
  rw [restrictedPolyY_eq_sum_boundedWeakCompositions,
    Combinatorics.boundedWeakCompositions_eq_empty_of_sum_lt hμ, Finset.sum_empty]

/-- Explicit polynomial recurrences for $b = 2$ and $\Lambda = (2, 3)$. -/
theorem example_restrictedPolyCoeff_two_three (R : Type*) [CommRing R] (n : ℕ) :
    (restrictedPolyCoeff 2 (by omega) (![2, 3] : Fin 2 → ℕ) R (2 * n) =
      restrictedPolyY (![2, 3] : Fin 2 → ℕ) R 0 * restrictedPolyCoeff 2 (by omega) ![2, 3] R n +
      restrictedPolyY ![2, 3] R 2 *
        Int.extendZero (fun m ↦ restrictedPolyCoeff 2 (by omega) ![2, 3] R m) ((n : ℤ) - 1) +
      restrictedPolyY ![2, 3] R 4 *
        Int.extendZero (fun m ↦ restrictedPolyCoeff 2 (by omega) ![2, 3] R m) ((n : ℤ) - 2)) ∧
    (restrictedPolyCoeff 2 (by omega) (![2, 3] : Fin 2 → ℕ) R (2 * n + 1) =
      restrictedPolyY (![2, 3] : Fin 2 → ℕ) R 1 * restrictedPolyCoeff 2 (by omega) ![2, 3] R n +
      restrictedPolyY ![2, 3] R 3 *
        Int.extendZero (fun m ↦ restrictedPolyCoeff 2 (by omega) ![2, 3] R m) ((n : ℤ) - 1) +
      restrictedPolyY ![2, 3] R 5 *
        Int.extendZero (fun m ↦ restrictedPolyCoeff 2 (by omega) ![2, 3] R m) ((n : ℤ) - 2)) := by
  have hsum : (∑ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) = 5 := by simp [Fin.sum_univ_two]
  have h0 := restrictedPoly_recurrence 2 (by omega) ![2, 3] R n (j := 0) (by omega)
  have h1 := restrictedPoly_recurrence 2 (by omega) ![2, 3] R n (j := 1) (by omega)
  rw [hsum] at h0 h1; norm_num at h0 h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h0 h1
  simp only [Nat.cast_zero, sub_zero, Int.extendZero_natCast, mul_zero, mul_one,
    Nat.cast_one] at h0 h1
  norm_num at h0 h1; exact ⟨by rw [h0, restrictedPolyY_zero, one_mul], by rw [h1]⟩

/-- Explicit polynomials $Y_0, \dots, Y_5$ for $\Lambda = (2, 3)$. -/
theorem example_restrictedPolyY_two_three (R : Type*) [CommRing R] :
    let y₁ : MvPolynomial ((i : Fin 2) × Fin ((![2, 3] : Fin 2 → ℕ) i)) R :=
      MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩
    let y₂ : MvPolynomial ((i : Fin 2) × Fin ((![2, 3] : Fin 2 → ℕ) i)) R :=
      MvPolynomial.X ⟨0, ⟨1, by decide⟩⟩
    let z₁ : MvPolynomial ((i : Fin 2) × Fin ((![2, 3] : Fin 2 → ℕ) i)) R :=
      MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩
    let z₂ : MvPolynomial ((i : Fin 2) × Fin ((![2, 3] : Fin 2 → ℕ) i)) R :=
      MvPolynomial.X ⟨1, ⟨1, by decide⟩⟩
    let z₃ : MvPolynomial ((i : Fin 2) × Fin ((![2, 3] : Fin 2 → ℕ) i)) R :=
      MvPolynomial.X ⟨1, ⟨2, by decide⟩⟩
    restrictedPolyY ![2, 3] R 0 = 1 ∧ restrictedPolyY ![2, 3] R 1 = y₁ + z₁ ∧
      restrictedPolyY ![2, 3] R 2 = z₂ + y₁ * z₁ + y₂ ∧
      restrictedPolyY ![2, 3] R 3 = z₃ + y₁ * z₂ + y₂ * z₁ ∧
      restrictedPolyY ![2, 3] R 4 = y₁ * z₃ + y₂ * z₂ ∧ restrictedPolyY ![2, 3] R 5 = y₂ * z₃ := by
  have hmul : ∀ ν, restrictedPolyY (![2, 3] : Fin 2 → ℕ) R ν = ∑ k ∈ Finset.range (ν + 1),
      PowerSeries.coeff k (bAryFactorSeries (restrictedFactorZ ![2, 3] R 0)) *
        PowerSeries.coeff (ν - k) (bAryFactorSeries (restrictedFactorZ ![2, 3] R 1)) := fun ν ↦ by
    rw [restrictedPolyY_def, Fin.prod_univ_two, PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
      PowerSeries.coeff x (bAryFactorSeries (restrictedFactorZ ![2, 3] R 0)) *
        PowerSeries.coeff y (bAryFactorSeries (restrictedFactorZ ![2, 3] R 1))) ν
  have hc0 : ∀ k, PowerSeries.coeff k (bAryFactorSeries (restrictedFactorZ ![2, 3] R 0)) =
      if k = 0 then 1 else if k = 1 then MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩
      else if k = 2 then MvPolynomial.X ⟨0, ⟨1, by decide⟩⟩ else 0 := fun k ↦ by
    rw [coeff_bAryFactorSeries_restrictedFactorZ]; rcases k with _ | _ | _ | k <;> simp
  have hc1 : ∀ k, PowerSeries.coeff k (bAryFactorSeries (restrictedFactorZ ![2, 3] R 1)) =
      if k = 0 then 1 else if k = 1 then MvPolynomial.X ⟨1, ⟨0, by decide⟩⟩
      else if k = 2 then MvPolynomial.X ⟨1, ⟨1, by decide⟩⟩
      else if k = 3 then MvPolynomial.X ⟨1, ⟨2, by decide⟩⟩ else 0 := fun k ↦ by
    rw [coeff_bAryFactorSeries_restrictedFactorZ]; rcases k with _ | _ | _ | _ | k <;> simp
  refine ⟨restrictedPolyY_zero _ R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul]; simp only [Finset.sum_range_succ, hc0, hc1]; norm_num; ring
  · rw [hmul]; simp only [Finset.sum_range_succ, hc0, hc1]; norm_num
  · rw [hmul]; simp only [Finset.sum_range_succ, hc0, hc1]; norm_num
  · rw [hmul]; simp only [Finset.sum_range_succ, hc0, hc1]; norm_num
  · rw [hmul]; simp only [Finset.sum_range_succ, hc0, hc1]; norm_num

/-- Specialized integer recurrences for $C_2^{(2, 3)}(n)$ at $Z = 1$. -/
theorem example_restrictedBAryCount_two_three_rec (n : ℕ) :
    ((restrictedBAryCount 2 2 ![2, 3] (2 * n) : ℤ) = (restrictedBAryCount 2 2 ![2, 3] n : ℤ) +
      3 * Int.extendZero (fun m ↦ (restrictedBAryCount 2 2 ![2, 3] m : ℤ)) ((n : ℤ) - 1) +
      2 * Int.extendZero (fun m ↦ (restrictedBAryCount 2 2 ![2, 3] m : ℤ)) ((n : ℤ) - 2)) ∧
    ((restrictedBAryCount 2 2 ![2, 3] (2 * n + 1) : ℤ) =
      2 * (restrictedBAryCount 2 2 ![2, 3] n : ℤ) +
      3 * Int.extendZero (fun m ↦ (restrictedBAryCount 2 2 ![2, 3] m : ℤ)) ((n : ℤ) - 1) +
      Int.extendZero (fun m ↦ (restrictedBAryCount 2 2 ![2, 3] m : ℤ)) ((n : ℤ) - 2)) := by
  have hev := example_restrictedPolyCoeff_two_three ℤ n
  have hy := example_restrictedPolyY_two_three ℤ
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) hev.1
  have h2 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) hev.2
  simp only [map_add, map_mul, eval_restrictedPolyCoeff_one, Int.map_extendZero, hy.1, hy.2.1,
    hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, MvPolynomial.eval_X, map_one] at h1 h2
  norm_num at h1 h2; exact ⟨h1, h2⟩

/-- Explicit values of $C_2^{(2, 3)}(n)$ for $n = 0, \dots, 6$. -/
theorem example_restrictedBAryCount_two_three :
    restrictedBAryCount 2 2 ![2, 3] 0 = 1 ∧ restrictedBAryCount 2 2 ![2, 3] 1 = 2 ∧
      restrictedBAryCount 2 2 ![2, 3] 2 = 5 ∧ restrictedBAryCount 2 2 ![2, 3] 3 = 7 ∧
      restrictedBAryCount 2 2 ![2, 3] 4 = 13 ∧ restrictedBAryCount 2 2 ![2, 3] 5 = 17 ∧
      restrictedBAryCount 2 2 ![2, 3] 6 = 26 := by
  have c0 : restrictedBAryCount 2 2 ![2, 3] 0 = 1 := restrictedBAryCount_zero 2 2 ![2, 3]
  have r0 := example_restrictedBAryCount_two_three_rec 0
  have r1 := example_restrictedBAryCount_two_three_rec 1
  have r2 := example_restrictedBAryCount_two_three_rec 2
  have r3 := example_restrictedBAryCount_two_three_rec 3
  norm_num [c0] at r0 r1 r2 r3
  rw [Int.extendZero_of_nonneg _ (by decide : (0 : ℤ) ≤ 1)] at r2 r3
  rw [Int.extendZero_of_nonneg _ (by decide : (0 : ℤ) ≤ 2)] at r3
  norm_num at r2 r3; omega

private lemma one_add_sum_C_X_pow_eq_bAryFactorSeries {R : Type*} [CommRing R] (n : ℕ)
    (a : Fin n → R) :
    (1 + ∑ j : Fin n, PowerSeries.C (a j) * PowerSeries.X ^ (j.1 + 1)) =
      bAryFactorSeries (fun k ↦ if hk : 1 ≤ k ∧ k ≤ n then a ⟨k - 1, by omega⟩ else 0) := by
  ext k; rw [map_add, PowerSeries.coeff_one, map_sum]; simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [ite_eq_right hk.ne', zero_add, coeff_bAryFactorSeries_of_pos _ hk]; by_cases hle : k ≤ n
    · rw [dite_eq_left (⟨hk, hle⟩), Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hk]
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp only; omega)))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)

private lemma coe_one_add_sum_C_X_pow_eq_bAryFactorSeries {R : Type*} [CommRing R] (n : ℕ)
    (a : Fin n → R) :
    Polynomial.coeToPowerSeries.ringHom
        (1 + ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j.1 + 1)) =
      bAryFactorSeries (fun k ↦ if hk : 1 ≤ k ∧ k ≤ n then a ⟨k - 1, by omega⟩ else 0) := by
  rw [map_add, map_one, map_sum]
  have hsum : (∑ j : Fin n, Polynomial.coeToPowerSeries.ringHom
      (Polynomial.C (a j) * Polynomial.X ^ (j.1 + 1))) =
      ∑ j : Fin n, PowerSeries.C (a j) * PowerSeries.X ^ (j.1 + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hsum]; exact one_add_sum_C_X_pow_eq_bAryFactorSeries n a

private lemma coeff_coe_sum_C_mul_X_pow {A : Type*} [CommRing A] (N : ℕ) (c : ℕ → A) (m : ℕ) :
    PowerSeries.coeff m (Polynomial.coeToPowerSeries.ringHom
        (∑ ν ∈ Finset.range N, Polynomial.C (c ν) * Polynomial.X ^ ν)) =
      if m < N then c m else 0 := by
  rw [map_sum]
  have heq : ∀ ν ∈ Finset.range N, PowerSeries.coeff m (Polynomial.coeToPowerSeries.ringHom
      (Polynomial.C (c ν) * Polynomial.X ^ ν)) = if m = ν then c ν else 0 := fun ν _ ↦ by
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X, PowerSeries.coeff_C_mul_X_pow]
  rw [map_sum, Finset.sum_congr rfl heq]; by_cases hm : m < N
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro ν _ hν; exact ite_eq_right hν.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun ν hν ↦ ite_eq_right (by rw [Finset.mem_range] at hν; omega)

private lemma bAryFactorSeries_restrictedFactorZ_eq {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*)
    [CommRing R] (i : Fin ρ) :
    bAryFactorSeries (restrictedFactorZ Λ R i) =
      Polynomial.coeToPowerSeries.ringHom (1 + ∑ j : Fin (Λ i),
        Polynomial.C (MvPolynomial.X ⟨i, j⟩ : MvPolynomial ((r : Fin ρ) × Fin (Λ r)) R) *
          Polynomial.X ^ (j.1 + 1)) := by
  rw [coe_one_add_sum_C_X_pow_eq_bAryFactorSeries]
  exact bAryFactorSeries_congr_pos fun k hk ↦ by rw [restrictedFactorZ_def]

/-- Finite polynomial generating function for `Y_ν(Z)`. -/
theorem poly_restrictedPolyY_eq_prod {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] :
    (∑ ν ∈ Finset.range (∑ i : Fin ρ, Λ i + 1),
        Polynomial.C (restrictedPolyY Λ R ν) * Polynomial.X ^ ν) =
      ∏ i : Fin ρ, (1 + ∑ j : Fin (Λ i),
        Polynomial.C (MvPolynomial.X ⟨i, j⟩) * Polynomial.X ^ (j.1 + 1)) := by
  apply Polynomial.coe_injective
  change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
  rw [map_prod Polynomial.coeToPowerSeries.ringHom]
  have hprod : (∏ i : Fin ρ, Polynomial.coeToPowerSeries.ringHom (1 + ∑ j : Fin (Λ i),
      Polynomial.C (MvPolynomial.X ⟨i, j⟩) * Polynomial.X ^ (j.1 + 1))) =
      ∏ i : Fin ρ, bAryFactorSeries (restrictedFactorZ Λ R i) :=
    Finset.prod_congr rfl fun i _ ↦ (bAryFactorSeries_restrictedFactorZ_eq Λ R i).symm
  rw [hprod]; apply PowerSeries.ext; intro m; rw [coeff_coe_sum_C_mul_X_pow]
  change (if m < ∑ i : Fin ρ, Λ i + 1 then restrictedPolyY Λ R m else 0) = restrictedPolyY Λ R m
  split_ifs with hm
  · rfl
  · exact (restrictedPolyY_eq_zero_of_sum_lt Λ R (by omega)).symm

private lemma hasProd_restrictedPolySeries_aux (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace (MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R)] :
    HasProd (fun p : ℕ × Fin ρ ↦ PowerSeries.expand (b ^ p.1) (pow_ne_zero p.1 (by omega))
        (1 + ∑ j : Fin (Λ p.2),
          PowerSeries.C (MvPolynomial.X ⟨p.2, j⟩) * PowerSeries.X ^ (j.1 + 1)))
      (restrictedPolySeries b hb Λ R) := by
  refine (hasProd_bAryProductSeries_prod hb
    (f := fun i ↦ bAryFactorSeries (restrictedFactorZ Λ R i))
    (fun _ ↦ constantCoeff_bAryFactorSeries _)).congr_fun fun p ↦ ?_
  refine congrArg (PowerSeries.expand (b ^ p.1) (pow_ne_zero p.1 (by omega))) ?_
  rw [bAryFactorSeries_restrictedFactorZ_eq, map_add, map_one, map_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- Formal double-infinite-product expansion for `restrictedPolySeries`. -/
theorem hasProd_restrictedPolySeries (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} (Λ : Fin ρ → ℕ)
    (R : Type*) [CommRing R] :
    let _ : TopologicalSpace (MvPolynomial ((i : Fin ρ) × Fin (Λ i)) R) := ⊥
    HasProd (fun p : ℕ × Fin ρ ↦ PowerSeries.expand (b ^ p.1) (pow_ne_zero p.1 (by omega))
        (1 + ∑ j : Fin (Λ p.2),
          PowerSeries.C (MvPolynomial.X ⟨p.2, j⟩) * PowerSeries.X ^ (j.1 + 1)))
      (restrictedPolySeries b hb Λ R) := @hasProd_restrictedPolySeries_aux b hb ρ Λ R _ ⊥

/-- Specialized recurrence polynomial $Y_n = Y_n(1, \dots, 1)$ as a natural number. -/
noncomputable def restrictedSpecY {ρ : ℕ} (Λ : Fin ρ → ℕ) (n : ℕ) : ℕ :=
  (∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1), (Polynomial.X : ℕ[X]) ^ k).coeff n

/-- Definitional unfolding of `restrictedSpecY`. -/
theorem restrictedSpecY_def {ρ : ℕ} (Λ : Fin ρ → ℕ) (n : ℕ) :
    restrictedSpecY Λ n =
      (∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1), (Polynomial.X : ℕ[X]) ^ k).coeff n := rfl

/-- Cast of `restrictedSpecY Λ n` to `R` equals `MvPolynomial.eval 1 (restrictedPolyY Λ R n)`. -/
theorem natCast_restrictedSpecY_eq_eval {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R]
    (n : ℕ) :
    (restrictedSpecY Λ n : R) = MvPolynomial.eval (fun _ ↦ (1 : R)) (restrictedPolyY Λ R n) := by
  rw [restrictedSpecY_def, eval_restrictedPolyY]
  have hf : (fun i : Fin ρ ↦ bAryFactorSeries (fun k ↦
      if hk : 1 ≤ k ∧ k ≤ Λ i then (1 : R) else 0)) =
      fun i : Fin ρ ↦ ∑ k ∈ Finset.range (Λ i + 1), (PowerSeries.X : R⟦X⟧) ^ k := by
    funext i; rw [← bAryFactorSeries_ite_le (Λ i)]
    exact bAryFactorSeries_congr_pos fun k hk ↦ by
      rcases le_or_gt k (Λ i) with hle | hgt
      · rw [dite_eq_left ⟨hk, hle⟩, ite_eq_left hle]
      · rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hf]
  have hmap : (∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1), (PowerSeries.X : R⟦X⟧) ^ k) =
      Polynomial.coeToPowerSeries.ringHom ((∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1),
        (Polynomial.X : ℕ[X]) ^ k).map (Nat.castRingHom R)) := by
    rw [Polynomial.map_prod, map_prod Polynomial.coeToPowerSeries.ringHom]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sum, map_sum Polynomial.coeToPowerSeries.ringHom]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Polynomial.coeff_map]; rfl

/-- `restrictedSpecY Λ n` equals `#(Combinatorics.boundedWeakCompositions Λ n)`. -/
theorem restrictedSpecY_eq_card_boundedWeakCompositions {ρ : ℕ} (Λ : Fin ρ → ℕ) (n : ℕ) :
    restrictedSpecY Λ n = #(Combinatorics.boundedWeakCompositions Λ n) := by
  have h1 := natCast_restrictedSpecY_eq_eval Λ ℤ n
  have h2 := congrArg (MvPolynomial.eval (fun _ : (i : Fin ρ) × Fin (Λ i) ↦ (1 : ℤ)))
    (restrictedPolyY_eq_sum_boundedWeakCompositions Λ ℤ n)
  rw [map_sum] at h2
  have h3 : (∑ x ∈ Combinatorics.boundedWeakCompositions Λ n,
      MvPolynomial.eval (fun _ : (i : Fin ρ) × Fin (Λ i) ↦ (1 : ℤ)) (∏ i : Fin ρ,
        if h : 1 ≤ x i ∧ x i ≤ Λ i then MvPolynomial.X ⟨i, ⟨x i - 1, by omega⟩⟩ else 1)) =
      (#(Combinatorics.boundedWeakCompositions Λ n) : ℤ) := by
    trans ∑ _x ∈ Combinatorics.boundedWeakCompositions Λ n, (1 : ℤ)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_prod]
      exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> simp
    · simp
  rw [h3] at h2; exact_mod_cast h1.trans h2

/-- Base value `restrictedSpecY Λ 0 = 1`. -/
@[simp] theorem restrictedSpecY_zero {ρ : ℕ} (Λ : Fin ρ → ℕ) : restrictedSpecY Λ 0 = 1 := by
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    Combinatorics.card_boundedWeakCompositions_zero]

/-- Vanishing of `restrictedSpecY Λ n` when `∑ i, Λ i < n`. -/
theorem restrictedSpecY_eq_zero_of_sum_lt {ρ : ℕ} (Λ : Fin ρ → ℕ) {n : ℕ}
    (hn : ∑ i : Fin ρ, Λ i < n) : restrictedSpecY Λ n = 0 := by
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    Combinatorics.card_boundedWeakCompositions_eq_zero_of_sum_lt hn]

/-- Finite polynomial generating function for `restrictedSpecY`. -/
theorem poly_restrictedSpecY_eq_prod {ρ : ℕ} (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] :
    (∑ n ∈ Finset.range (∑ i : Fin ρ, Λ i + 1),
        Polynomial.C (restrictedSpecY Λ n : R) * Polynomial.X ^ n) =
      ∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1), (Polynomial.X : R[X]) ^ k := by
  have h := congrArg (Polynomial.map (MvPolynomial.eval
      (fun _ : (i : Fin ρ) × Fin (Λ i) ↦ (1 : R)))) (poly_restrictedPolyY_eq_prod Λ R)
  rw [Polynomial.map_sum, Polynomial.map_prod] at h
  have hl : (∑ ν ∈ Finset.range (∑ i : Fin ρ, Λ i + 1), Polynomial.map
      (MvPolynomial.eval fun _ : (i : Fin ρ) × Fin (Λ i) ↦ (1 : R))
        (Polynomial.C (restrictedPolyY Λ R ν) * Polynomial.X ^ ν)) =
      ∑ n ∈ Finset.range (∑ i : Fin ρ, Λ i + 1),
        Polynomial.C (restrictedSpecY Λ n : R) * Polynomial.X ^ n :=
    Finset.sum_congr rfl fun n _ ↦ by simp [natCast_restrictedSpecY_eq_eval]
  have hr : (∏ i : Fin ρ, Polynomial.map
      (MvPolynomial.eval fun _ : (i : Fin ρ) × Fin (Λ i) ↦ (1 : R))
      (1 + ∑ j : Fin (Λ i), Polynomial.C (MvPolynomial.X ⟨i, j⟩) * Polynomial.X ^ (j.1 + 1))) =
      ∏ i : Fin ρ, ∑ k ∈ Finset.range (Λ i + 1), (Polynomial.X : R[X]) ^ k := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, MvPolynomial.eval_X, Polynomial.C_1, one_mul, Polynomial.map_pow,
      Polynomial.map_X]
    rw [Finset.sum_range_succ' _ (Λ i), pow_zero, add_comm 1 _]
    exact congrArg (· + 1)
      (Fin.sum_univ_eq_sum_range (fun j ↦ (Polynomial.X : R[X]) ^ (j + 1)) (Λ i))
  rw [hl, hr] at h; exact h

/-- Sum identity $\sum_{n=0}^\lambda Y_n = \prod_{i=1}^\rho (1 + \lambda_i)$. -/
theorem sum_restrictedSpecY {ρ : ℕ} (Λ : Fin ρ → ℕ) :
    ∑ n ∈ Finset.range (∑ i : Fin ρ, Λ i + 1), restrictedSpecY Λ n = ∏ i : Fin ρ, (1 + Λ i) := by
  have h := congrArg (Polynomial.evalRingHom (1 : ℤ)) (poly_restrictedSpecY_eq_prod Λ ℤ)
  simp only [map_sum, map_prod, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  have hnat : ∑ n ∈ Finset.range (∑ i : Fin ρ, Λ i + 1), restrictedSpecY Λ n =
      ∏ i : Fin ρ, (Λ i + 1) := by exact_mod_cast h
  exact hnat.trans (Finset.prod_congr rfl fun _ _ ↦ Nat.add_comm _ 1)

/-- Palindromic symmetry: for `n ≤ ∑ i, Λ i`,
`restrictedSpecY Λ n = restrictedSpecY Λ (∑ i, Λ i - n)`. -/
theorem restrictedSpecY_self_sub {ρ : ℕ} (Λ : Fin ρ → ℕ) {n : ℕ} (hn : n ≤ ∑ i : Fin ρ, Λ i) :
    restrictedSpecY Λ n = restrictedSpecY Λ (∑ i : Fin ρ, Λ i - n) := by
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    restrictedSpecY_eq_card_boundedWeakCompositions]
  exact card_boundedWeakCompositions_self_sub Λ hn

/-! ### Section 4: Connections through recurrences -/

/-- Equivalence between `restrictedSpecY Λ n` and `coloredOrdAtMostOneCount ρ Λ n`. -/
theorem restrictedSpecY_eq_coloredOrdAtMostOneCount (ρ : ℕ) (Λ : Fin ρ → ℕ) (n : ℕ) :
    restrictedSpecY Λ n = coloredOrdAtMostOneCount ρ Λ n := by
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    coloredOrdAtMostOneCount_eq_card_boundedWeakCompositions]

/-- Explicit values and polynomial factorization for $\Lambda = (2, 3)$. -/
theorem example_restrictedSpecY_two_three (R : Type*) [CommRing R] :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) *
        (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 5) ∧
      (∀ k : Fin 6,
        restrictedSpecY (![2, 3] : Fin 2 → ℕ) k.1 = (![1, 2, 3, 3, 2, 1] : Fin 6 → ℕ) k) ∧
      (∀ k : Fin 5, coloredOrdAtMostOneCount 2 (![2, 3] : Fin 2 → ℕ) (k.1 + 1) =
        (![2, 3, 3, 2, 1] : Fin 5 → ℕ) k) := by
  have hprod : (∏ i : Fin 2, ∑ k ∈ Finset.range ((![2, 3] : Fin 2 → ℕ) i + 1),
      (Polynomial.X : ℕ[X]) ^ k) =
      ∑ k : Fin 6, Polynomial.C ((![1, 2, 3, 3, 2, 1] : Fin 6 → ℕ) k) * Polynomial.X ^ k.1 := by
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_six,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, Nat.one_mod, pow_one, Nat.mod_succ,
      Finset.sum_range_succ]; norm_num [Polynomial.C_eq_natCast]; ring
  have hval : ∀ k : Fin 6,
      restrictedSpecY (![2, 3] : Fin 2 → ℕ) k.1 = (![1, 2, 3, 3, 2, 1] : Fin 6 → ℕ) k :=
    fun k ↦ by rw [restrictedSpecY_def, hprod, coeff_finset_sum_poly]
  refine ⟨by ring, hval, fun k ↦ ?_⟩
  rw [← restrictedSpecY_eq_coloredOrdAtMostOneCount]
  have hk := hval ⟨k.1 + 1, by omega⟩; fin_cases k <;> simpa using hk

/-- Integer recurrence connecting `restrictedBAryCount` and `coloredOrdAtMostOneCount` (valid for
`2 ≤ b` and any `ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem restrictedBAryCount_recurrence (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) (n : ℕ) {j : ℕ} (hj : j < b) :
    (restrictedBAryCount b ρ Λ (b * n + j) : ℤ) =
      ∑ k ∈ Finset.range ((∑ i : Fin ρ, Λ i) / b + 1),
        (coloredOrdAtMostOneCount ρ Λ (b * k + j) : ℤ) *
          Int.extendZero (fun m ↦ (restrictedBAryCount b ρ Λ m : ℤ)) ((n : ℤ) - k) := by
  have hrec := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
    (restrictedPoly_recurrence b hb Λ ℤ n hj)
  rw [eval_restrictedPolyCoeff_one, map_sum] at hrec; rw [hrec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← natCast_restrictedSpecY_eq_eval, restrictedSpecY_eq_coloredOrdAtMostOneCount,
    Int.map_extendZero]
  congr 2; exact funext (eval_restrictedPolyCoeff_one b hb Λ)

/-- Natural-number recurrence connecting `restrictedBAryCount` and `coloredOrdAtMostOneCount`
(valid for `2 ≤ b` and any `ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem restrictedBAryCount_recurrence_nat (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) (n : ℕ) {j : ℕ} (hj : j < b) :
    restrictedBAryCount b ρ Λ (b * n + j) =
      ∑ k ∈ Finset.range ((∑ i : Fin ρ, Λ i) / b + 1),
        coloredOrdAtMostOneCount ρ Λ (b * k + j) *
          if k ≤ n then restrictedBAryCount b ρ Λ (n - k) else 0 :=
  extendZero_nat_recurrence_bridge (b * n + j) n _ (restrictedBAryCount b ρ Λ)
    (fun k ↦ coloredOrdAtMostOneCount ρ Λ (b * k + j))
    (restrictedBAryCount_recurrence b hb Λ n hj)

/-- Canonical bijection between bounded weak compositions of `n` into `ρ` parts `≤ lam` and
compositions of `n + ρ` of length `ρ` with parts `≤ lam + 1`. -/
def boundedWeakCompositions_const_equiv_composition (ρ lam n : ℕ) :
    {x : Fin ρ → ℕ // x ∈ Combinatorics.boundedWeakCompositions (fun _ : Fin ρ ↦ lam) n} ≃
      {c : Composition (n + ρ) // c.length = ρ ∧ ∀ a ∈ c.blocks, a ≤ lam + 1} where
  toFun x :=
    ⟨{ blocks := List.ofFn fun i : Fin ρ ↦ x.1 i + 1
       blocks_pos := fun ha ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact Nat.succ_pos _
       blocks_sum := by
         have hx := (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2).2
         rw [List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
           smul_eq_mul, mul_one, hx] },
     ⟨by dsimp [Composition.length]; simp, fun a ha ↦ by
       obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
       have hx := (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2).1 i; omega⟩⟩
  invFun c :=
    ⟨fun i ↦ c.1.blocksFun (Fin.cast c.2.1.symm i) - 1,
      Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ by
        have hle := c.2.2 _ (c.1.blocksFun_mem_blocks (Fin.cast c.2.1.symm i)); omega, by
        have hsum_add : (∑ i : Fin ρ, (c.1.blocksFun (Fin.cast c.2.1.symm i) - 1)) + ρ =
            ∑ i : Fin ρ, c.1.blocksFun (Fin.cast c.2.1.symm i) := by
          calc (∑ i : Fin ρ, (c.1.blocksFun (Fin.cast c.2.1.symm i) - 1)) + ρ
              = ∑ i : Fin ρ, ((c.1.blocksFun (Fin.cast c.2.1.symm i) - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
            _ = ∑ i : Fin ρ, c.1.blocksFun (Fin.cast c.2.1.symm i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hpos := c.1.one_le_blocksFun (Fin.cast c.2.1.symm i); omega
        have hreidx : ∑ i : Fin ρ, c.1.blocksFun (Fin.cast c.2.1.symm i) = n + ρ :=
          (Fintype.sum_equiv (Fin.castOrderIso c.2.1.symm).toEquiv _ _ fun _ ↦ rfl).trans
            c.1.sum_blocksFun
        omega⟩⟩
  left_inv x := by ext1; funext i; dsimp [Composition.blocksFun]; rw [List.getElem_ofFn]; simp
  right_inv c := by
    ext1; ext1; dsimp only; rw [List.ext_getElem_iff]
    refine ⟨by simp [c.2.1], fun i hi1 hi2 ↦ ?_⟩; simp only [List.getElem_ofFn]
    have hpos : 1 ≤ c.1.blocksFun ⟨i, by rw [c.2.1]; simpa using hi1⟩ := c.1.one_le_blocksFun _
    change c.1.blocksFun ⟨i, by rw [c.2.1]; simpa using hi1⟩ - 1 + 1 = c.1.blocks[i]'hi2
    rw [Nat.sub_add_cancel hpos]; rfl

/-- Composition interpretation for uniform bounds `Λ = fun _ ↦ lam`. -/
theorem restrictedSpecY_const_eq_card_composition (ρ lam n : ℕ) :
    restrictedSpecY (fun _ : Fin ρ ↦ lam) n =
      #{c : Composition (n + ρ) | c.length = ρ ∧ ∀ a ∈ c.blocks, a ≤ lam + 1} := by
  classical
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    ← Fintype.card_coe (Combinatorics.boundedWeakCompositions (fun _ : Fin ρ ↦ lam) n),
    Fintype.card_congr (boundedWeakCompositions_const_equiv_composition ρ lam n),
    Fintype.card_subtype]

/-- Binomial specialization: `restrictedSpecY (fun _ : Fin ρ ↦ 1) n = ρ.choose n`. -/
theorem restrictedSpecY_const_one (ρ n : ℕ) :
    restrictedSpecY (fun _ : Fin ρ ↦ 1) n = ρ.choose n := by
  rw [restrictedSpecY_eq_card_boundedWeakCompositions,
    Combinatorics.card_boundedWeakCompositions_const_one, Fintype.card_fin]

/-- Concrete trinomial expansion `(1 + X + X^2)^4` and composition count `16` at `n = 3`. -/
theorem example_trinomial_four (R : Type*) [CommRing R] :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) ^ 4 =
      1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 16 * Polynomial.X ^ 3 +
        19 * Polynomial.X ^ 4 + 16 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 7 + Polynomial.X ^ 8) ∧
      restrictedSpecY (fun _ : Fin 4 ↦ 2) 3 = 16 ∧
      #{c : Composition 7 | c.length = 4 ∧ ∀ a ∈ c.blocks, a ≤ 3} = 16 := by
  have hprod : (∏ _ : Fin 4, ∑ k ∈ Finset.range 3, (Polynomial.X : ℕ[X]) ^ k) =
      ∑ k : Fin 9, Polynomial.C ((![1, 4, 10, 16, 19, 16, 10, 4, 1] : Fin 9 → ℕ) k) *
        Polynomial.X ^ k.1 := by
    rw [Finset.prod_const, Finset.card_fin, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Fin.sum_univ_succ, Fin.sum_univ_eight]
    norm_num [Polynomial.C_eq_natCast]; ring
  have hy3 : restrictedSpecY (fun _ : Fin 4 ↦ 2) 3 = 16 := by
    rw [restrictedSpecY_def]
    change (∏ _ : Fin 4, ∑ k ∈ Finset.range 3, (Polynomial.X : ℕ[X]) ^ k).coeff 3 = 16
    rw [hprod]; exact coeff_finset_sum_poly (![1, 4, 10, 16, 19, 16, 10, 4, 1]) ⟨3, by decide⟩
  have hcomp := restrictedSpecY_const_eq_card_composition 4 2 3; rw [hy3] at hcomp
  exact ⟨by ring, hy3, hcomp.symm⟩

/-! ### Multi-step multiplicity parameters -/

/-- Linearly scaled color-bound profile `Λ i = ℓ * (i + 1)`. -/
def multStepΛ (ρ ℓ : ℕ) : Fin ρ → ℕ := fun i ↦ ℓ * (i.1 + 1)

/-- Definitional unfolding of `multStepΛ`. -/
theorem multStepΛ_def (ρ ℓ : ℕ) (i : Fin ρ) : multStepΛ ρ ℓ i = ℓ * (i.1 + 1) := rfl

/-- For `1 ≤ ℓ`, `multStepΛ ρ ℓ` satisfies `IsRestrictedColorBounds`. -/
theorem multStepΛ_isRestricted {ρ ℓ : ℕ} (hℓ : 1 ≤ ℓ) : IsRestrictedColorBounds (multStepΛ ρ ℓ) :=
  (isRestrictedColorBounds_iff _).mpr
    ⟨fun _ _ hij ↦ Nat.mul_le_mul_left ℓ (Nat.succ_le_succ hij),
      fun i ↦ Nat.one_le_of_lt (Nat.mul_pos hℓ (Nat.succ_pos i.1))⟩

/-- Closed form $\lambda = \sum_{i=1}^\rho \ell i = \ell \rho (\rho + 1) / 2$. -/
theorem sum_multStepΛ (ρ ℓ : ℕ) : ∑ i : Fin ρ, multStepΛ ρ ℓ i = ℓ * ρ * (ρ + 1) / 2 := by
  simp_rw [multStepΛ_def]; rw [← Finset.mul_sum]
  have htri2 : 2 * ∑ i : Fin ρ, (i.1 + 1) = ρ * (ρ + 1) := by
    induction ρ with
    | zero => simp
    | succ ρ ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ ↦ rfl)]
      simp only [Fin.val_castSucc, Fin.val_last]; linarith
  rw [Nat.eq_div_of_mul_eq_right (by decide : 2 ≠ 0) htri2]
  refine Nat.eq_div_of_mul_eq_right (by decide : 2 ≠ 0) ?_
  calc 2 * (ℓ * (ρ * (ρ + 1) / 2)) = ℓ * (2 * (ρ * (ρ + 1) / 2)) := by ring
    _ = ℓ * (ρ * (ρ + 1)) := by rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self ρ).two_dvd]
    _ = ℓ * ρ * (ρ + 1) := by ring

/-- Parameter specialization $z_{i, m} = \mathbf{1}_{(i + 1) \mid m}$ for multi-step bounds. -/
def multStepEval (ρ ℓ : ℕ) (R : Type*) [CommRing R] :
    ((i : Fin ρ) × Fin (multStepΛ ρ ℓ i)) → R :=
  fun p ↦ if (p.1.1 + 1) ∣ (p.2.1 + 1) then 1 else 0

/-- Definitional unfolding of `multStepEval`. -/
theorem multStepEval_def (ρ ℓ : ℕ) (R : Type*) [CommRing R]
    (p : (i : Fin ρ) × Fin (multStepΛ ρ ℓ i)) :
    multStepEval ρ ℓ R p = if (p.1.1 + 1) ∣ (p.2.1 + 1) then 1 else 0 := rfl

/-- Number of `ρ`-color `b`-ary partitions of `n` where occurring parts of color `i` have
multiplicity in `{i + 1, 2 * (i + 1), ..., ℓ * (i + 1)}`. -/
noncomputable def multStepBAryCount (b ρ ℓ n : ℕ) : ℕ :=
  coloredBAryCount b ρ (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, m = t * (i.1 + 1)) n

/-- Definitional unfolding of `multStepBAryCount`. -/
theorem multStepBAryCount_def (b ρ ℓ n : ℕ) :
    multStepBAryCount b ρ ℓ n =
      coloredBAryCount b ρ (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, m = t * (i.1 + 1)) n := rfl

/-- Occurring-part equivalence for `multStepBAryCount`. -/
theorem isColoredBAryMult_multStep_iff (b ρ ℓ : ℕ) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) :
    IsColoredBAryMult b ρ (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, m = t * (i.1 + 1)) Λ ↔
      ∀ p ∈ Λ.parts, p.2 < ρ → ∃ t ∈ Finset.Icc 1 ℓ, Λ.parts.count p = t * (p.2 + 1) := by
  rw [isColoredBAryMult_iff_forall_mem (fun _ ↦ Or.inl rfl)]
  refine forall₂_congr fun p hp ↦ forall_congr' fun hr ↦ ?_
  have hpos : 0 < Λ.parts.count p := Multiset.count_pos.mpr hp; dsimp only
  exact ⟨fun h ↦ h.elim (fun h0 ↦ by omega) id, Or.inr⟩

private lemma bAryFactorSeries_multStep {R : Type*} [CommRing R] (ℓ m : ℕ) (hm : 1 ≤ m) :
    bAryFactorSeries (fun k ↦ by
        classical exact if (k = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, k = t * m) then (1 : R) else 0) =
      ∑ t ∈ Finset.range (ℓ + 1), (PowerSeries.X : R⟦X⟧) ^ (t * m) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [coeff_bAryFactorSeries_of_pos _ hn, Finset.range_one, Finset.sum_singleton, zero_mul,
        pow_zero, PowerSeries.coeff_one, ite_eq_right hn.ne']; simp [hn.ne']
  · exact bAryFactorSeries_multInIcc (b := ℓ + 1) (by omega) hm

private lemma multStep_factor_eval_eq {ρ ℓ : ℕ} (R : Type*) [CommRing R] (i : Fin ρ) {k : ℕ}
    (hk : 1 ≤ k) :
    (if h : 1 ≤ k ∧ k ≤ multStepΛ ρ ℓ i then
      multStepEval ρ ℓ R ⟨i, ⟨k - 1, by omega⟩⟩ else 0) = by
        classical exact
          if (k = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, k = t * (i.1 + 1)) then (1 : R) else 0 := by
  classical
  by_cases h1 : k ≤ multStepΛ ρ ℓ i
  · rw [dite_eq_left ⟨hk, h1⟩, multStepEval_def]; have h1' : k ≤ ℓ * (i.1 + 1) := h1
    by_cases hd : (i.1 + 1) ∣ (k - 1 + 1)
    · rw [ite_eq_left hd, ite_eq_left]; obtain ⟨t, ht⟩ := hd; rw [Nat.sub_add_cancel hk] at ht
      have htp : 1 ≤ t := by rcases Nat.eq_zero_or_pos t with rfl | h <;> [simp_all; exact h]
      exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨htp,
        Nat.le_of_mul_le_mul_left (by nlinarith [ht, h1']) (Nat.succ_pos i.1)⟩,
        by rw [mul_comm, ht]⟩
    · rw [ite_eq_right hd, ite_eq_right]; rintro (h0 | ⟨t, _, hkt⟩)
      · omega
      · apply hd; rw [Nat.sub_add_cancel hk, hkt, mul_comm]; exact dvd_mul_right _ _
  · rw [dite_eq_right (fun h ↦ h1 h.2), ite_eq_right]; rintro (h0 | ⟨t, ht, hkt⟩)
    · omega
    · rw [Finset.mem_Icc] at ht; exact h1 (hkt ▸ Nat.mul_le_mul_right _ ht.2)

/-- Evaluating `restrictedPolyCoeff b hb (multStepΛ ρ ℓ) R n` at `multStepEval` recovers
`multStepBAryCount b ρ ℓ n`. -/
theorem eval_restrictedPolyCoeff_multStep (b : ℕ) (hb : 2 ≤ b) (ρ ℓ : ℕ) (R : Type*) [CommRing R]
    (n : ℕ) :
    MvPolynomial.eval (multStepEval ρ ℓ R) (restrictedPolyCoeff b hb (multStepΛ ρ ℓ) R n) =
      (multStepBAryCount b ρ ℓ n : R) := by
  rw [eval_restrictedPolyCoeff, multStepBAryCount_def,
    ← coeff_bAryProductSeries_indicator_eq_coloredBAryCount hb ρ _ (fun _ ↦ Or.inl rfl) n]
  congr 2; funext i; refine bAryFactorSeries_congr_pos fun k hk ↦ ?_
  convert multStep_factor_eval_eq (ρ := ρ) (ℓ := ℓ) R i hk

/-- Formal generating-function identity for `multStepBAryCount`. -/
theorem powerSeriesMk_multStepBAryCount_eq (b : ℕ) (hb : 2 ≤ b) (ρ ℓ : ℕ) (R : Type*)
    [CommRing R] :
    PowerSeries.mk (fun n ↦ (multStepBAryCount b ρ ℓ n : R)) = bAryProductSeries b hb
      (fun i : Fin ρ ↦ ∑ t ∈ Finset.range (ℓ + 1), (PowerSeries.X : R⟦X⟧) ^ (t * (i.1 + 1))) := by
  ext n
  rw [PowerSeries.coeff_mk, ← eval_restrictedPolyCoeff_multStep b hb ρ ℓ R n,
    eval_restrictedPolyCoeff]
  congr 2; funext i; rw [← bAryFactorSeries_multStep (R := R) ℓ (i.1 + 1) (Nat.succ_pos i.1)]
  refine bAryFactorSeries_congr_pos fun k hk ↦ ?_
  convert multStep_factor_eval_eq (ρ := ρ) (ℓ := ℓ) R i hk

/-- Complex infinite-product identity (`HasProd` form) for `multStepBAryCount` on `‖q‖ < 1`
(valid for `2 ≤ b` and any `ρ, ℓ : ℕ`). -/
theorem hasProd_multStepBAryCount_complex (b : ℕ) (hb : 2 ≤ b) {ρ ℓ : ℕ}
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∏ i : Fin ρ, ∑ t ∈ Finset.range (ℓ + 1), q ^ (t * (i.1 + 1) * b ^ j))
      (∑' n : ℕ, (multStepBAryCount b ρ ℓ n : ℂ) * q ^ n) := by
  let z : Fin ρ → ℕ → ℂ := fun i k ↦ by
    classical exact if (k = 0 ∨ ∃ t ∈ Finset.Icc 1 ℓ, k = t * (i.1 + 1)) then 1 else 0
  have hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ (1 : ℝ) ^ k := fun i {k} _ ↦ by
    dsimp [z]; split_ifs <;> simp
  have hfac : (fun i : Fin ρ ↦
      ∑ t ∈ Finset.range (ℓ + 1), (PowerSeries.X : ℂ⟦X⟧) ^ (t * (i.1 + 1))) =
      fun i ↦ bAryFactorSeries (z i) := funext fun i ↦
    (bAryFactorSeries_multStep (R := ℂ) ℓ (i.1 + 1) (Nat.succ_pos i.1)).symm
  have hsum := hasSum_bAryProductSeries_evalAt hb (le_refl (1 : ℝ)) hz (by simpa using hq)
  have hev : (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q =
      ∑' n : ℕ, (multStepBAryCount b ρ ℓ n : ℂ) * q ^ n := by
    refine hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    have hc := congrArg (PowerSeries.coeff n) (powerSeriesMk_multStepBAryCount_eq b hb ρ ℓ ℂ)
    rw [PowerSeries.coeff_mk, hfac] at hc; rw [hc]
  have hp := hasProd_bAryProduct_complex hb (le_refl (1 : ℝ)) hz (by simpa using hq)
  rw [hev] at hp; refine hp.congr_fun fun j ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.evalAt_def, tsum_eq_sum (s := Finset.range (ℓ * (i.1 + 1) + 1))]
  · have heq : ∀ k ∈ Finset.range (ℓ * (i.1 + 1) + 1),
        PowerSeries.coeff k (bAryFactorSeries (z i)) • (q ^ b ^ j) ^ k =
          (∑ t ∈ Finset.range (ℓ + 1), if k = t * (i.1 + 1) then (1 : ℂ) else 0) *
            (q ^ b ^ j) ^ k := fun k _ ↦ by
      rw [smul_eq_mul]; congr 1; rw [← congrFun hfac i, map_sum]; simp_rw [PowerSeries.coeff_X_pow]
    rw [Finset.sum_congr rfl heq]
    simp_rw [Finset.sum_mul, Finset.sum_comm (s := Finset.range (ℓ * (i.1 + 1) + 1))]
    refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
    have hlt : t * (i.1 + 1) < ℓ * (i.1 + 1) + 1 := by nlinarith
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hlt, ↓reduceIte,
      ← pow_mul, mul_comm (b ^ j)]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [coeff_bAryFactorSeries_of_pos _ (by omega)]; dsimp [z]
    rw [ite_eq_right (fun h ↦ h.elim (fun h0 ↦ by omega)
      (fun ⟨t, ht, hnt⟩ ↦ by rw [Finset.mem_Icc] at ht; nlinarith)), zero_mul]

/-- Complex infinite-product equality (`∑' n = ∏' j`) for `multStepBAryCount` on `‖q‖ < 1`
(valid for `2 ≤ b` and any `ρ, ℓ : ℕ`). -/
theorem tsum_multStepBAryCount_eq_tprod_complex (b : ℕ) (hb : 2 ≤ b) {ρ ℓ : ℕ}
    {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (multStepBAryCount b ρ ℓ n : ℂ) * q ^ n =
      ∏' j : ℕ, ∏ i : Fin ρ, ∑ t ∈ Finset.range (ℓ + 1), q ^ (t * (i.1 + 1) * b ^ j) :=
  (hasProd_multStepBAryCount_complex b hb hq).tprod_eq.symm

/-- Number of ordinary partitions of `n` with parts `≤ ρ` and multiplicities `≤ ℓ`. -/
noncomputable def ordPartBoundedCount (ρ ℓ n : ℕ) : ℕ := by
  classical exact #{p : n.Partition | (∀ a ∈ p.parts, a ≤ ρ) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ ℓ}

/-- Definitional unfolding of `ordPartBoundedCount`. -/
theorem ordPartBoundedCount_def (ρ ℓ n : ℕ)
    [DecidablePred fun p : n.Partition ↦
      (∀ a ∈ p.parts, a ≤ ρ) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ ℓ] :
    ordPartBoundedCount ρ ℓ n =
      #{p : n.Partition | (∀ a ∈ p.parts, a ≤ ρ) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ ℓ} := by
  classical
  dsimp [ordPartBoundedCount]; congr 1; ext p; simp

/-- Canonical bijection between ordinary partitions of `n` with parts `≤ ρ` and multiplicities
`≤ ℓ`, and bounded weak compositions `x ∈ boundedWeakCompositions (multStepΛ ρ ℓ) n` with
`(i + 1) ∣ x i`. -/
def ordPartBoundedEquivBoundedWeakComp (ρ ℓ n : ℕ) :
    {p : n.Partition // (∀ a ∈ p.parts, a ≤ ρ) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ ℓ} ≃
      {x : Fin ρ → ℕ //
        x ∈ Combinatorics.boundedWeakCompositions (multStepΛ ρ ℓ) n ∧
          ∀ i : Fin ρ, (i.1 + 1) ∣ x i} where
  toFun p :=
    ⟨fun i ↦ p.1.parts.count (i.1 + 1) * (i.1 + 1),
      ⟨Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ by
        rw [multStepΛ_def]; by_cases hm : i.1 + 1 ∈ p.1.parts
        · exact Nat.mul_le_mul_right _ (p.2.2 _ hm)
        · simp [Multiset.count_eq_zero.mpr hm], by
        calc ∑ i : Fin ρ, p.1.parts.count (i.1 + 1) * (i.1 + 1)
            = ∑ a ∈ Finset.Icc 1 ρ, p.1.parts.count a * a := by
              symm; refine Finset.sum_bij (fun a ha ↦ ⟨a - 1, by rw [Finset.mem_Icc] at ha; omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun a₁ ha₁ a₂ ha₂ h ↦ by
                  rw [Finset.mem_Icc] at ha₁ ha₂; have := congrArg Fin.val h; dsimp at this; omega)
                (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩,
                  Fin.ext (by simp)⟩)
                (fun a ha ↦ by rw [Finset.mem_Icc] at ha; simp [Nat.sub_add_cancel ha.1])
          _ = ∑ a ∈ p.1.parts.toFinset, p.1.parts.count a * a := by
              symm; refine Finset.sum_subset (fun a ha ↦ ?_) (fun a _ ha ↦ ?_)
              · rw [Multiset.mem_toFinset] at ha
                exact Finset.mem_Icc.mpr ⟨p.1.parts_pos ha, p.2.1 a ha⟩
              · rw [Multiset.mem_toFinset] at ha; simp [Multiset.count_eq_zero.mpr ha]
          _ = p.1.parts.sum := by
              simp_rw [← smul_eq_mul]
              exact (Finset.sum_multiset_map_count p.1.parts id).symm.trans (by simp)
          _ = n := p.1.parts_sum⟩, fun i ↦ dvd_mul_left _ _⟩⟩
  invFun x :=
    ⟨{ parts := ∑ i : Fin ρ, Multiset.replicate (x.1 i / (i.1 + 1)) (i.1 + 1)
       parts_pos := fun ha ↦ by
         rw [Multiset.mem_sum] at ha; obtain ⟨i, _, hi⟩ := ha
         rw [(Multiset.mem_replicate.mp hi).2]; exact Nat.succ_pos _
       parts_sum := by
         have hsum : ∀ (s : Finset (Fin ρ)) (g : Fin ρ → Multiset ℕ),
             (∑ i ∈ s, g i).sum = ∑ i ∈ s, (g i).sum := fun s g ↦ by
           classical induction s using Finset.induction_on with
           | empty => simp
           | insert a s ha ih =>
             rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]
         rw [hsum]
         calc ∑ i : Fin ρ, (Multiset.replicate (x.1 i / (i.1 + 1)) (i.1 + 1)).sum
             = ∑ i : Fin ρ, x.1 i := Finset.sum_congr rfl fun i _ ↦ by
               rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel (x.2.2 i)]
           _ = n := (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2.1).2 },
     ⟨fun a ha ↦ by
       rw [Multiset.mem_sum] at ha; obtain ⟨i, _, hi⟩ := ha
       rw [(Multiset.mem_replicate.mp hi).2]; exact i.isLt,
      fun a ha ↦ by
        rw [Multiset.mem_sum] at ha; obtain ⟨i₀, _, hi₀⟩ := ha
        rw [(Multiset.mem_replicate.mp hi₀).2, Multiset.count_sum', Finset.sum_eq_single i₀]
        · rw [Multiset.count_replicate, ite_eq_left rfl]
          have hle := (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2.1).1 i₀
          rw [multStepΛ_def] at hle; exact Nat.div_le_of_le_mul (by rwa [mul_comm])
        · intro i _ hi; rw [Multiset.count_replicate, ite_eq_right]
          exact fun heq ↦ hi (Fin.ext (Nat.succ.inj heq))
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot⟩⟩
  left_inv p := by
    ext1; ext1; rw [Multiset.ext]; intro a
    change (∑ i : Fin ρ, Multiset.replicate (p.1.parts.count (i.1 + 1) * (i.1 + 1) / (i.1 + 1))
      (i.1 + 1)).count a = p.1.parts.count a
    rw [Multiset.count_sum']; by_cases ha : a ∈ p.1.parts
    · have ha1 := p.1.parts_pos ha; have haρ := p.2.1 a ha; let i₀ : Fin ρ := ⟨a - 1, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · rw [show i₀.1 + 1 = a from Nat.sub_add_cancel ha1, Nat.mul_div_cancel _ (by omega),
          Multiset.count_replicate, ite_eq_left rfl]
      · intro i _ hi; rw [Multiset.count_replicate, ite_eq_right]
        exact fun h ↦ hi (Fin.ext (by dsimp only [i₀]; have := i.isLt; omega))
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · rw [Multiset.count_eq_zero.mpr ha]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Multiset.count_replicate]; split_ifs with heq
      · subst heq; simp [Multiset.count_eq_zero.mpr ha]
      · rfl
  right_inv x := by
    ext1; funext i₀; dsimp only; rw [Multiset.count_sum', Finset.sum_eq_single i₀]
    · rw [Multiset.count_replicate, ite_eq_left rfl, Nat.div_mul_cancel (x.2.2 i₀)]
    · intro i _ hi; rw [Multiset.count_replicate, ite_eq_right]
      exact fun h ↦ hi (Fin.ext (Nat.succ.inj h))
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- Evaluating `restrictedPolyY (multStepΛ ρ ℓ) R n` at `multStepEval` recovers
`ordPartBoundedCount ρ ℓ n`. -/
theorem eval_restrictedPolyY_multStep (ρ ℓ : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.eval (multStepEval ρ ℓ R) (restrictedPolyY (multStepΛ ρ ℓ) R n) =
      (ordPartBoundedCount ρ ℓ n : R) := by
  classical
  have h1 := congrArg (MvPolynomial.eval (multStepEval ρ ℓ R))
    (restrictedPolyY_eq_sum_boundedWeakCompositions (multStepΛ ρ ℓ) R n)
  rw [map_sum] at h1
  have hsum :
      (∑ x ∈ Combinatorics.boundedWeakCompositions (multStepΛ ρ ℓ) n,
        MvPolynomial.eval (multStepEval ρ ℓ R) (∏ i : Fin ρ,
          if h : 1 ≤ x i ∧ x i ≤ multStepΛ ρ ℓ i then
            MvPolynomial.X ⟨i, ⟨x i - 1, by omega⟩⟩ else 1)) =
      (#((Combinatorics.boundedWeakCompositions (multStepΛ ρ ℓ) n).filter
        fun x ↦ ∀ i : Fin ρ, (i.1 + 1) ∣ x i) : R) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hle := (Combinatorics.mem_boundedWeakCompositions_iff.mp hx).1; rw [map_prod]
    have hfac : ∀ i : Fin ρ, MvPolynomial.eval (multStepEval ρ ℓ R)
          (if h : 1 ≤ x i ∧ x i ≤ multStepΛ ρ ℓ i then
            MvPolynomial.X ⟨i, ⟨x i - 1, by omega⟩⟩ else 1) =
          if (i.1 + 1) ∣ x i then (1 : R) else 0 := fun i ↦ by
      by_cases h1' : 1 ≤ x i ∧ x i ≤ multStepΛ ρ ℓ i
      · rw [dite_eq_left h1', MvPolynomial.eval_X, multStepEval_def, Nat.sub_add_cancel h1'.1]
      · have hx0 : x i = 0 := by have := hle i; omega
        rw [dite_eq_right h1', map_one, ite_eq_left (hx0 ▸ dvd_zero _)]
    simp_rw [hfac, Finset.prod_boole]; by_cases hdiv : ∀ i : Fin ρ, (i.1 + 1) ∣ x i
    · rw [ite_eq_left (fun i _ ↦ hdiv i), ite_eq_left hdiv, Nat.cast_one]
    · rw [ite_eq_right (fun h ↦ hdiv fun i ↦ h i (Finset.mem_univ i)), ite_eq_right hdiv,
        Nat.cast_zero]
  rw [h1, hsum]; congr 1
  rw [ordPartBoundedCount_def, ← Fintype.card_coe (Finset.filter _ _),
    Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter).trans
      (ordPartBoundedEquivBoundedWeakComp ρ ℓ n).symm), Fintype.card_subtype]

/-- Finite polynomial generating function for `ordPartBoundedCount ρ ℓ`. -/
theorem poly_ordPartBoundedCount_eq_prod (ρ ℓ : ℕ) (R : Type*) [CommRing R] :
    (∑ n ∈ Finset.range (ℓ * ρ * (ρ + 1) / 2 + 1),
        Polynomial.C (ordPartBoundedCount ρ ℓ n : R) * Polynomial.X ^ n) =
      ∏ i : Fin ρ, ∑ t ∈ Finset.range (ℓ + 1), (Polynomial.X : R[X]) ^ (t * (i.1 + 1)) := by
  have h := congrArg (Polynomial.map (MvPolynomial.eval (multStepEval ρ ℓ R)))
    (poly_restrictedPolyY_eq_prod (multStepΛ ρ ℓ) R)
  rw [Polynomial.map_sum, Polynomial.map_prod, sum_multStepΛ] at h
  have hl : (∑ ν ∈ Finset.range (ℓ * ρ * (ρ + 1) / 2 + 1), Polynomial.map
      (MvPolynomial.eval (multStepEval ρ ℓ R))
        (Polynomial.C (restrictedPolyY (multStepΛ ρ ℓ) R ν) * Polynomial.X ^ ν)) =
      ∑ n ∈ Finset.range (ℓ * ρ * (ρ + 1) / 2 + 1),
        Polynomial.C (ordPartBoundedCount ρ ℓ n : R) * Polynomial.X ^ n :=
    Finset.sum_congr rfl fun n _ ↦ by simp [eval_restrictedPolyY_multStep]
  have hr : (∏ i : Fin ρ, Polynomial.map (MvPolynomial.eval (multStepEval ρ ℓ R))
      (1 + ∑ j : Fin (multStepΛ ρ ℓ i),
        Polynomial.C (MvPolynomial.X ⟨i, j⟩) * Polynomial.X ^ (j.1 + 1))) =
      ∏ i : Fin ρ, ∑ t ∈ Finset.range (ℓ + 1), (Polynomial.X : R[X]) ^ (t * (i.1 + 1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_; apply Polynomial.coe_injective
    change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, MvPolynomial.eval_X, map_add,
      map_one, map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
    rw [one_add_sum_C_X_pow_eq_bAryFactorSeries (multStepΛ ρ ℓ i)
      (fun j ↦ multStepEval ρ ℓ R ⟨i, j⟩),
      ← bAryFactorSeries_multStep (R := R) ℓ (i.1 + 1) (Nat.succ_pos i.1)]
    refine bAryFactorSeries_congr_pos fun k hk ↦ ?_
    convert multStep_factor_eval_eq (ρ := ρ) (ℓ := ℓ) R i hk
  rw [hl, hr] at h; exact h

/-- Integer recurrence relation connecting `multStepBAryCount` and `ordPartBoundedCount` (valid
for `2 ≤ b` and any `ρ, ℓ : ℕ`). -/
theorem multStepBAryCount_recurrence {ρ ℓ b : ℕ} (hb : 2 ≤ b)
    (n : ℕ) {j : ℕ} (hj : j < b) :
    (multStepBAryCount b ρ ℓ (b * n + j) : ℤ) =
      ∑ k ∈ Finset.range ((ℓ * ρ * (ρ + 1) / 2) / b + 1),
        (ordPartBoundedCount ρ ℓ (b * k + j) : ℤ) *
          Int.extendZero (fun m ↦ (multStepBAryCount b ρ ℓ m : ℤ)) ((n : ℤ) - k) := by
  have hrec := congrArg (MvPolynomial.eval (multStepEval ρ ℓ ℤ))
    (restrictedPoly_recurrence b hb (multStepΛ ρ ℓ) ℤ n hj)
  rw [eval_restrictedPolyCoeff_multStep, sum_multStepΛ, map_sum] at hrec; rw [hrec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, eval_restrictedPolyY_multStep, Int.map_extendZero]
  congr 2; exact funext (eval_restrictedPolyCoeff_multStep b hb ρ ℓ ℤ)

/-- Natural-number recurrence relation connecting `multStepBAryCount` and `ordPartBoundedCount`
(valid for `2 ≤ b` and any `ρ, ℓ : ℕ`). -/
theorem multStepBAryCount_recurrence_nat {ρ ℓ b : ℕ} (hb : 2 ≤ b)
    (n : ℕ) {j : ℕ} (hj : j < b) :
    multStepBAryCount b ρ ℓ (b * n + j) =
      ∑ k ∈ Finset.range ((ℓ * ρ * (ρ + 1) / 2) / b + 1),
        ordPartBoundedCount ρ ℓ (b * k + j) *
          if k ≤ n then multStepBAryCount b ρ ℓ (n - k) else 0 :=
  extendZero_nat_recurrence_bridge (b * n + j) n _ (multStepBAryCount b ρ ℓ)
    (fun k ↦ ordPartBoundedCount ρ ℓ (b * k + j)) (multStepBAryCount_recurrence hb n hj)

private def ex312Vec : Fin 21 → ℕ :=
  ![1, 1, 2, 2, 4, 4, 5, 5, 7, 6, 7, 6, 7, 5, 5, 4, 4, 2, 2, 1, 1]

private lemma ex312_poly_eq :
    (∏ i : Fin 4, ∑ t ∈ Finset.range 3, (Polynomial.X : ℤ[X]) ^ (t * (i.1 + 1))) =
      ∑ k : Fin 21, Polynomial.C (ex312Vec k : ℤ) * Polynomial.X ^ k.1 := by
  rw [Fin.prod_univ_four]
  simp only [Finset.sum_range_succ, zero_mul, pow_zero, one_mul, Fin.sum_univ_succ]
  dsimp [ex312Vec]; norm_num [Polynomial.C_eq_natCast]; ring

private lemma ex312_ord_val (k : Fin 21) : ordPartBoundedCount 4 2 k.1 = ex312Vec k := by
  have hp := congrArg (fun P : ℤ[X] ↦ P.coeff k.1) (poly_ordPartBoundedCount_eq_prod 4 2 ℤ)
  norm_num at hp
  have hl : (∏ i : Fin 4, ∑ t ∈ Finset.range 3, (Polynomial.X : ℤ[X]) ^ (t * (i.1 + 1))).coeff k.1 =
      (ex312Vec k : ℤ) := by
    rw [ex312_poly_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hj; simp [Polynomial.coeff_X_pow, show k.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  exact_mod_cast hp.trans hl

/-- Concrete polynomial expansion for $\rho = 4, \ell = 2$ and `ordPartBoundedCount 4 2 n`. -/
theorem example_ordPartBounded_four_two (R : Type*) [CommRing R] :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) * (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4) *
        (1 + Polynomial.X ^ 3 + Polynomial.X ^ 6) * (1 + Polynomial.X ^ 4 + Polynomial.X ^ 8) =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 +
        4 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 6 + 5 * Polynomial.X ^ 7 + 7 * Polynomial.X ^ 8 +
        6 * Polynomial.X ^ 9 + 7 * Polynomial.X ^ 10 + 6 * Polynomial.X ^ 11 +
        7 * Polynomial.X ^ 12 + 5 * Polynomial.X ^ 13 + 5 * Polynomial.X ^ 14 +
        4 * Polynomial.X ^ 15 + 4 * Polynomial.X ^ 16 + 2 * Polynomial.X ^ 17 +
        2 * Polynomial.X ^ 18 + Polynomial.X ^ 19 + Polynomial.X ^ 20) ∧
      (∀ k : Fin 11,
        ordPartBoundedCount 4 2 k.1 = (![1, 1, 2, 2, 4, 4, 5, 5, 7, 6, 7] : Fin 11 → ℕ) k) ∧
      ordPartBoundedCount 4 2 8 = 7 ∧ ordPartBoundedCount 4 2 20 = 1 := by
  refine ⟨by ring, fun k ↦ ?_, by simpa [ex312Vec] using ex312_ord_val ⟨8, by decide⟩,
    by simpa [ex312Vec] using ex312_ord_val ⟨20, by decide⟩⟩
  rw [ex312_ord_val ⟨k.1, by omega⟩]; fin_cases k <;> rfl

/-- Concrete counts `multStepBAryCount 2 4 2 n` for `n = 0, ..., 8`. -/
theorem example_multStepBAryCount_two_four_two :
    (∀ k : Fin 9,
      multStepBAryCount 2 4 2 k.1 = (![1, 1, 3, 3, 9, 9, 18, 18, 39] : Fin 9 → ℕ) k) ∧
      multStepBAryCount 2 4 2 5 = 9 := by
  have hrec : ∀ n {j}, j < 2 → multStepBAryCount 2 4 2 (2 * n + j) =
      ∑ k ∈ Finset.range 11, ordPartBoundedCount 4 2 (2 * k + j) *
        if k ≤ n then multStepBAryCount 2 4 2 (n - k) else 0 := fun n {j} hj ↦ by
    simpa using multStepBAryCount_recurrence_nat (ρ := 4) (ℓ := 2) (b := 2) (by omega) n hj
  have c0 : multStepBAryCount 2 4 2 0 = 1 := coloredBAryCount_zero 2 4 (fun _ ↦ Or.inl rfl)
  have step : ∀ n j, j < 2 → n ≤ 4 → multStepBAryCount 2 4 2 (2 * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        ordPartBoundedCount 4 2 (2 * k + j) * multStepBAryCount 2 4 2 (n - k) :=
    fun n j hj hn ↦ by
      rw [hrec n hj]
      calc ∑ k ∈ Finset.range 11, ordPartBoundedCount 4 2 (2 * k + j) *
            (if k ≤ n then multStepBAryCount 2 4 2 (n - k) else 0)
          = ∑ k ∈ Finset.range (n + 1), ordPartBoundedCount 4 2 (2 * k + j) *
              (if k ≤ n then multStepBAryCount 2 4 2 (n - k) else 0) := by
            symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkn ↦ ?_
            rw [Finset.mem_range, not_lt] at hkn; rw [ite_eq_right (by omega), mul_zero]
        _ = ∑ k ∈ Finset.range (n + 1), ordPartBoundedCount 4 2 (2 * k + j) *
              multStepBAryCount 2 4 2 (n - k) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_range] at hk; rw [ite_eq_left (by omega)]
  have y0 := ex312_ord_val ⟨0, by decide⟩; have y1 := ex312_ord_val ⟨1, by decide⟩
  have y2 := ex312_ord_val ⟨2, by decide⟩; have y3 := ex312_ord_val ⟨3, by decide⟩
  have y4 := ex312_ord_val ⟨4, by decide⟩; have y5 := ex312_ord_val ⟨5, by decide⟩
  have y6 := ex312_ord_val ⟨6, by decide⟩; have y7 := ex312_ord_val ⟨7, by decide⟩
  have y8 := ex312_ord_val ⟨8, by decide⟩; dsimp [ex312Vec] at y0 y1 y2 y3 y4 y5 y6 y7 y8
  have c1 : multStepBAryCount 2 4 2 1 = 1 := by
    have h := step 0 1 (by omega) (by omega); norm_num [c0, y1] at h; exact h
  have c2 : multStepBAryCount 2 4 2 2 = 3 := by
    have h := step 1 0 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, y0, y2] at h; exact h
  have c3 : multStepBAryCount 2 4 2 3 = 3 := by
    have h := step 1 1 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, y1, y3] at h; exact h
  have c4 : multStepBAryCount 2 4 2 4 = 9 := by
    have h := step 2 0 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, c2, y0, y2, y4] at h; exact h
  have c5 : multStepBAryCount 2 4 2 5 = 9 := by
    have h := step 2 1 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, c2, y1, y3, y5] at h; exact h
  have c6 : multStepBAryCount 2 4 2 6 = 18 := by
    have h := step 3 0 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, c2, c3, y0, y2, y4, y6] at h; exact h
  have c7 : multStepBAryCount 2 4 2 7 = 18 := by
    have h := step 3 1 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, c2, c3, y1, y3, y5, y7] at h; exact h
  have c8 : multStepBAryCount 2 4 2 8 = 39 := by
    have h := step 4 0 (by omega) (by omega)
    norm_num [Finset.sum_range_succ, c0, c1, c2, c3, c4, y0, y2, y4, y6, y8] at h; exact h
  refine ⟨fun k ↦ ?_, c5⟩; fin_cases k <;> simp [c0, c1, c2, c3, c4, c5, c6, c7, c8]

/-- Non-vacuity witness demonstrating nontrivial intended-domain inhabitation and separation. -/
theorem restricted_nonvacuity_witness :
    IsRestrictedColorBounds (![2, 3] : Fin 2 → ℕ) ∧
      (∃ p₁ p₂ : (4 : ℕ).Partition, IsNonSquashing p₁ ∧ ¬ IsNonSquashing p₂) ∧
      restrictedBAryCount 2 2 ![2, 3] 4 = 13 ∧ coloredOrdAtMostOneCount 2 ![2, 3] 3 = 3 ∧
      multStepBAryCount 2 4 2 5 = 9 ∧ ordPartBoundedCount 4 2 8 = 7 := by
  have hΛ : IsRestrictedColorBounds (![2, 3] : Fin 2 → ℕ) := (isRestrictedColorBounds_iff _).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩
  have hp1 : IsNonSquashing (Nat.Partition.indiscrete 4) := by
    rw [isNonSquashing_def]; dsimp only
    have hs : (Nat.Partition.indiscrete 4).parts.sort (· ≥ ·) = [4] := by
      rw [Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton]
    simp_rw [hs]; intro i hi; cases i with
    | zero => simp
    | succ i => simp at hi
  have hp2 : ¬ IsNonSquashing (TauCeti.Nat.Partition.ones 4) := by
    intro h; rw [isNonSquashing_def] at h; dsimp only at h
    have hsort : (TauCeti.Nat.Partition.ones 4).parts.sort (· ≥ ·) = [1, 1, 1, 1] := by
      rw [TauCeti.Nat.Partition.ones_parts]
      exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
        (Multiset.pairwise_sort _ _) (by decide)
    simp_rw [hsort] at h; have h0 := h 0 (by decide); simp at h0
  refine ⟨hΛ, ⟨Nat.Partition.indiscrete 4, TauCeti.Nat.Partition.ones 4, hp1, hp2⟩,
    example_restrictedBAryCount_two_three.2.2.2.2.1, ?_,
    example_multStepBAryCount_two_four_two.2, (example_ordPartBounded_four_two ℤ).2.2.1⟩
  simpa using (example_restrictedSpecY_two_three ℤ).2.2 ⟨2, by decide⟩

end Papers.arxiv_2609_03248
