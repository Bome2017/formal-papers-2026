module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Pincherle
public import PaperLib.Algebra.LinearRecurrence.ThreeTermDichotomy
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2610_36031.MomentRecursion

import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cosine Potential Continued Fraction and Pincherle Convergence

Formalization of the cosine potential specialization `V(\theta) = -2 \lambda \cos(\theta)` of the
circle Schrödinger bootstrap, its three-term Fourier moment and ratio recurrences, Miller's
backward ratio algorithm and continued fraction representation of `t_1`, and forward and converse
Pincherle convergence with super-exponential moment decay under standard Lean axioms.

## Main declarations

* `CircleSchrodinger.cosinePotential`, `CircleSchrodinger.IsCosineMomentRec`,
  `CircleSchrodinger.cosinePotential_moment_recurrence`, `CircleSchrodinger.cosineRatio_recurrence`,
  `CircleSchrodinger.cosineMoment_eq_prod_ratio`: cosine potential, three-term moment recursion,
  ratio recursion, and product reconstruction.
* `CircleSchrodinger.cosineCFNum`, `CircleSchrodinger.cosineCFDen`,
  `CircleSchrodinger.cosineContFract`, `CircleSchrodinger.cosineContFract_zero_convs`,
  `CircleSchrodinger.millerRatio`, `CircleSchrodinger.millerRatio_zero_eq_backwardEval`,
  `CircleSchrodinger.millerRatio_zero_eq_convs`: continued fraction and Miller's backward algorithm.
* `CircleSchrodinger.exists_diag_dom_cosineCF`, `CircleSchrodinger.cosineRescaledSol`,
  `CircleSchrodinger.superexp_decay_of_bdd_cosineMomentRec`,
  `CircleSchrodinger.tendsto_cosineContFract_of_bdd_cosineMomentRec`,
  `CircleSchrodinger.unique_even_bdd_cosineMomentRec`,
  `CircleSchrodinger.tendsto_cosineContFract_fourierMoment_one`,
  `CircleSchrodinger.tendsto_cosineContFract_fourierMoment_one_of_not_half_int`,
  `CircleSchrodinger.exists_minimal_cosineMomentRec_of_tendsto`: eventual diagonal dominance,
  minimal-branch dichotomy exclusion, forward and converse Pincherle theorems, and eigenstate
  continued-fraction convergence.

## Source correspondence

- `arXiv:2610.36031v1`, Section 3 (`qmc_draft_v1.tex`, lines 223–251):
  - Eq. `(226)`: `cosinePotential`.
  - Eqs. `(231)`, `(236)`, line 251:
    `IsCosineMomentRec`, `cosinePotential_moment_recurrence`, `cosineRatio_recurrence`,
    `cosineMoment_eq_prod_ratio`.
  - Eq. `(240)`: `cosineCFNum`, `cosineCFDen`, `cosineContFract`,
    `cosineContFract_zero_convs`, `millerRatio`, `millerRatio_zero_eq_convs`.
  - Lines 242–251: `superexp_decay_of_bdd_cosineMomentRec`,
    `tendsto_cosineContFract_of_bdd_cosineMomentRec`, `unique_even_bdd_cosineMomentRec`,
    `tendsto_cosineContFract_fourierMoment_one`,
    `tendsto_cosineContFract_fourierMoment_one_of_not_half_int`,
    `exists_minimal_cosineMomentRec_of_tendsto`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

/-! ### 1. Cosine Potential, Three-Term Moment Recursion, and Ratio Recursion -/

/-- Cosine potential `V(θ) = -2 * lam * cos θ` on the circle, realized as the `k = 1`
specialization `trigCosPotential ![-lam]`. -/
noncomputable def cosinePotential (lam : ℝ) : ℝ → ℝ :=
  trigCosPotential ![-lam]

/-- Unapplied definitional unfolding of `CircleSchrodinger.cosinePotential`. -/
theorem cosinePotential_def (lam : ℝ) :
    cosinePotential lam = trigCosPotential ![-lam] := by rfl

/-- Identification of `CircleSchrodinger.cosinePotential` with `trigCosPotential ![-lam]`. -/
theorem cosinePotential_eq_trigCosPotential (lam : ℝ) :
    cosinePotential lam = trigCosPotential ![-lam] := by rfl

/-- Pointwise evaluation `cosinePotential lam θ = -2 * lam * cos θ`. -/
@[simp, grind =]
theorem cosinePotential_apply (lam θ : ℝ) :
    cosinePotential lam θ = -2 * lam * Real.cos θ := by
  rw [cosinePotential_def, trigCosPotential_apply, Fin.sum_univ_one]
  simp

/-- `CircleSchrodinger.cosinePotential` is continuous on `ℝ`. -/
theorem continuous_cosinePotential (lam : ℝ) : Continuous (cosinePotential lam) := by
  rw [cosinePotential_def]
  exact continuous_trigCosPotential ![-lam]

/-- `CircleSchrodinger.cosinePotential` is an even function of `θ`. -/
theorem cosinePotential_even (lam θ : ℝ) :
    cosinePotential lam (-θ) = cosinePotential lam θ := by
  rw [cosinePotential_def]
  exact trigCosPotential_even ![-lam] θ

/-- Three-term Fourier moment recurrence
`(2 n E - n^3 / 4) t_n + lam * (2 n + 1) t_{n + 1} + lam * (2 n - 1) t_{n - 1} = 0`
for the cosine potential with complex parameters `(lam, E)`. -/
def IsCosineMomentRec (lam E : ℂ) (t : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    (2 * (n : ℂ) * E - (n : ℂ) ^ 3 / 4) * t n +
      lam * (2 * (n : ℂ) + 1) * t (n + 1) +
      lam * (2 * (n : ℂ) - 1) * t (n - 1) = 0

/-- Definitional unfolding of `CircleSchrodinger.IsCosineMomentRec`. -/
theorem isCosineMomentRec_def (lam E : ℂ) (t : ℤ → ℂ) :
    IsCosineMomentRec lam E t ↔
      ∀ n : ℤ,
        (2 * (n : ℂ) * E - (n : ℂ) ^ 3 / 4) * t n +
          lam * (2 * (n : ℂ) + 1) * t (n + 1) +
          lam * (2 * (n : ℂ) - 1) * t (n - 1) = 0 := by rfl

/-- Pointwise characterization of `CircleSchrodinger.IsCosineMomentRec`. -/
@[simp, grind =]
theorem isCosineMomentRec_iff {lam E : ℂ} {t : ℤ → ℂ} :
    IsCosineMomentRec lam E t ↔
      ∀ n : ℤ,
        (2 * (n : ℂ) * E - (n : ℂ) ^ 3 / 4) * t n +
          lam * (2 * (n : ℂ) + 1) * t (n + 1) +
          lam * (2 * (n : ℂ) - 1) * t (n - 1) = 0 := by rfl

/-- Equivalence between `IsCosineMomentRec` at real `(lam, E)` and `IsTrigRecurrenceSol ![-lam] E`.
-/
theorem isCosineMomentRec_iff_isTrigRecurrenceSol (lam E : ℝ) (t : ℤ → ℂ) :
    IsCosineMomentRec (lam : ℂ) (E : ℂ) t ↔ IsTrigRecurrenceSol ![-lam] E t := by
  rw [isCosineMomentRec_iff, isTrigRecurrenceSol_iff]
  refine forall_congr' fun n ↦ ?_
  rw [Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_neg, Fin.val_zero, CharP.cast_eq_zero, zero_add]
  constructor <;> intro h <;> linear_combination h

/-- Three-term Fourier moment recurrence for any circle eigenstate of `cosinePotential lam`. -/
theorem cosinePotential_moment_recurrence {lam a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (cosinePotential lam) a E ψ) :
    IsCosineMomentRec (lam : ℂ) (E : ℂ) (fourierMoment ψ) := by
  rw [isCosineMomentRec_iff_isTrigRecurrenceSol, isTrigRecurrenceSol_iff]
  intro n
  rw [cosinePotential_def] at hψ
  exact trigCosPotential_moment_recurrence ![-lam] hψ n

/-- Pointwise three-term Fourier moment equation and unit normalization `t_0 = 1` for any
normalized circle eigenstate of `cosinePotential lam`. -/
theorem cosinePotential_normalized_moment_recurrence {lam a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsNormalizedCircleEigenstate (cosinePotential lam) a E ψ) :
    IsCosineMomentRec (lam : ℂ) (E : ℂ) (fourierMoment ψ) ∧
      fourierMoment ψ 0 = 1 ∧
      ∀ n : ℤ,
        (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * fourierMoment ψ n +
          (lam : ℂ) * (2 * (n : ℂ) + 1) * fourierMoment ψ (n + 1) +
          (lam : ℂ) * (2 * (n : ℂ) - 1) * fourierMoment ψ (n - 1) = 0 := by
  rw [isNormalizedCircleEigenstate_iff] at hψ
  have hrec := cosinePotential_moment_recurrence hψ.1
  exact ⟨hrec, fourierMoment_zero_eq_one hψ.2, isCosineMomentRec_iff.mp hrec⟩

/-- Ratio recursion `(2 n + 1) * lam * r_n + (2 n - 1) * lam / r_{n - 1} + (2 n E - n^3 / 4) = 0`
for consecutive moment ratios `r_m = t_{m + 1} / t_m` whenever `t_n ≠ 0` and `t_{n - 1} ≠ 0`. -/
theorem cosineRatio_recurrence {lam E : ℂ} {t : ℤ → ℂ}
    (ht : IsCosineMomentRec lam E t) {n : ℕ} (hn : 1 ≤ n)
    (htn : t (n : ℤ) ≠ 0) (htn1 : t ((n : ℤ) - 1) ≠ 0) :
    let r : ℕ → ℂ := fun m ↦ t ((m : ℤ) + 1) / t (m : ℤ)
    r (n - 1) ≠ 0 ∧
      (2 * (n : ℂ) + 1) * lam * r n +
        (2 * (n : ℂ) - 1) * lam / r (n - 1) +
        (2 * (n : ℂ) * E - (n : ℂ) ^ 3 / 4) = 0 := by
  intro r
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hadd : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  have hr_eq : r (n - 1) = t (n : ℤ) / t ((n : ℤ) - 1) := by
    dsimp only [r]
    rw [hadd, hsub]
  have hr_ne : r (n - 1) ≠ 0 := by
    rw [hr_eq]
    exact div_ne_zero htn htn1
  refine ⟨hr_ne, ?_⟩
  have hrec := isCosineMomentRec_iff.mp ht (n : ℤ)
  push_cast at hrec
  rw [hr_eq]
  dsimp only [r]
  rw [div_div_eq_mul_div]
  field_simp [htn]
  linear_combination 4 * hrec

/-- Product reconstruction `t_n = (∏_{j = 0}^{n - 1} (t_{j + 1} / t_j)) * t_0` whenever
`t_j ≠ 0` for all `j < n`. -/
theorem cosineMoment_eq_prod_ratio {t : ℤ → ℂ} {n : ℕ}
    (hnz : ∀ j < n, t (j : ℤ) ≠ 0) :
    t (n : ℤ) = (∏ j ∈ Finset.range n, (t ((j : ℤ) + 1) / t (j : ℤ))) * t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ← ih (fun j hj ↦ hnz j (by omega))]
    have htn : t (n : ℤ) ≠ 0 := hnz n (by omega)
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast, mul_comm, div_mul_cancel₀ _ htn]

/-! ### 2. Continued Fraction and Miller's Backward Ratio Algorithm -/

/-- Partial numerators of the cosine potential continued fraction:
`a_0 = 4 * lam` and `a_{k + 1} = -16 * lam^2 * (2 k + 3)^2`. -/
def cosineCFNum (lam : ℂ) : ℕ → ℂ
  | 0 => 4 * lam
  | k + 1 => -16 * lam ^ 2 * (2 * (k : ℂ) + 3) ^ 2

/-- Definitional unfolding of `CircleSchrodinger.cosineCFNum`. -/
theorem cosineCFNum_def (lam : ℂ) (m : ℕ) :
    cosineCFNum lam m = match m with
      | 0 => 4 * lam
      | k + 1 => -16 * lam ^ 2 * (2 * (k : ℂ) + 3) ^ 2 := by rfl

/-- Zeroth partial numerator `cosineCFNum lam 0 = 4 * lam`. -/
@[simp, grind =]
theorem cosineCFNum_zero (lam : ℂ) : cosineCFNum lam 0 = 4 * lam := by rfl

/-- `(k + 1)`-st partial numerator `cosineCFNum lam (k + 1) = -16 * lam^2 * (2 k + 3)^2`. -/
@[simp, grind =]
theorem cosineCFNum_succ (lam : ℂ) (k : ℕ) :
    cosineCFNum lam (k + 1) = -16 * lam ^ 2 * (2 * (k : ℂ) + 3) ^ 2 := by rfl

/-- Partial denominators of the cosine potential continued fraction:
`b_m = (m + 1)^3 - 8 * (m + 1) * E`. -/
def cosineCFDen (E : ℂ) (m : ℕ) : ℂ :=
  ((m : ℂ) + 1) ^ 3 - 8 * ((m : ℂ) + 1) * E

/-- Definitional unfolding of `CircleSchrodinger.cosineCFDen`. -/
theorem cosineCFDen_def (E : ℂ) (m : ℕ) :
    cosineCFDen E m = ((m : ℂ) + 1) ^ 3 - 8 * ((m : ℂ) + 1) * E := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineCFDen`. -/
@[simp, grind =]
theorem cosineCFDen_apply (E : ℂ) (m : ℕ) :
    cosineCFDen E m = ((m : ℂ) + 1) ^ 3 - 8 * ((m : ℂ) + 1) * E := by rfl

/-- Explicit initial partial numerators and denominators of the cosine continued fraction. -/
theorem cosineCF_initial_coeffs (lam E : ℂ) :
    cosineCFNum lam 0 = 4 * lam ∧
      cosineCFDen E 0 = 1 - 8 * E ∧
      cosineCFNum lam 1 = -16 * lam ^ 2 * 9 ∧
      cosineCFDen E 1 = 8 - 16 * E ∧
      cosineCFNum lam 2 = -16 * lam ^ 2 * 5 ^ 2 ∧
      cosineCFDen E 2 = 3 ^ 3 - 8 * 3 * E ∧
      cosineCFNum lam 3 = -(4 ^ 2 * lam ^ 2 * 7 ^ 2) := by
  simp only [cosineCFNum_zero, cosineCFNum_succ, cosineCFDen_apply]
  norm_num

/-- Generalized continued fraction over `ℂ` representing `t_1 / t_0` for the cosine potential. -/
def cosineContFract (lam E : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.ofStream fun m ↦ ⟨cosineCFNum lam m, cosineCFDen E m⟩⟩

/-- Definitional unfolding of `CircleSchrodinger.cosineContFract`. -/
theorem cosineContFract_def (lam E : ℂ) :
    cosineContFract lam E =
      ⟨0, Stream'.Seq.ofStream fun m ↦ ⟨cosineCFNum lam m, cosineCFDen E m⟩⟩ := by rfl

/-- Head term of `CircleSchrodinger.cosineContFract` is `0`. -/
@[simp, grind =]
theorem cosineContFract_h (lam E : ℂ) : (cosineContFract lam E).h = 0 := by rfl

/-- Stream of partial numerator/denominator pairs of `CircleSchrodinger.cosineContFract`. -/
@[simp, grind =]
theorem cosineContFract_s (lam E : ℂ) :
    (cosineContFract lam E).s =
      Stream'.Seq.ofStream fun m ↦ ⟨cosineCFNum lam m, cosineCFDen E m⟩ := by rfl

/-- Miller's backward ratio recursion walking down from cutoff `D` with `r_n = 0` for `n ≥ D`. -/
noncomputable def millerRatio (lam E : ℂ) (D n : ℕ) : ℂ :=
  if n < D then
    4 * (2 * (n : ℂ) + 1) * lam /
      ((((n : ℂ) + 1) ^ 3 - 8 * ((n : ℂ) + 1) * E) -
        4 * (2 * (n : ℂ) + 3) * lam * millerRatio lam E D (n + 1))
  else 0
termination_by D - n

/-- Definitional unfolding of `CircleSchrodinger.millerRatio`. -/
theorem millerRatio_def (lam E : ℂ) (D n : ℕ) :
    millerRatio lam E D n =
      if n < D then
        4 * (2 * (n : ℂ) + 1) * lam /
          ((((n : ℂ) + 1) ^ 3 - 8 * ((n : ℂ) + 1) * E) -
            4 * (2 * (n : ℂ) + 3) * lam * millerRatio lam E D (n + 1))
      else 0 := by
  rw [millerRatio]

/-- Cutoff vanishing `millerRatio lam E D n = 0` for `D ≤ n`. -/
theorem millerRatio_of_le (lam E : ℂ) {D n : ℕ} (h : D ≤ n) :
    millerRatio lam E D n = 0 := by
  rw [millerRatio_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- Backward step of `CircleSchrodinger.millerRatio` for `n < D`. -/
theorem millerRatio_of_lt (lam E : ℂ) {D n : ℕ} (h : n < D) :
    millerRatio lam E D n =
      4 * (2 * (n : ℂ) + 1) * lam /
        (cosineCFDen E n - 4 * (2 * (n : ℂ) + 3) * lam * millerRatio lam E D (n + 1)) := by
  rw [millerRatio_def, ite_eq_left_iff.mpr fun hnl ↦ absurd h hnl, cosineCFDen_apply]

/-- Diagonal vanishing `millerRatio lam E D D = 0`. -/
@[simp, grind =]
theorem millerRatio_self (lam E : ℂ) (D : ℕ) : millerRatio lam E D D = 0 :=
  millerRatio_of_le lam E le_rfl

/-- Free-particle vanishing `millerRatio 0 E D n = 0`. -/
@[simp, grind =]
theorem millerRatio_zero_left (E : ℂ) (D n : ℕ) : millerRatio 0 E D n = 0 := by
  rw [millerRatio_def]
  split_ifs <;> simp

/-- Rescaled equivalence between Miller's backward ratio at `m ≥ 1` and
`GenContFract.backwardEval`. -/
theorem millerRatio_mul_eq_backwardEval (lam E : ℂ) (D : ℕ) :
    ∀ {m : ℕ}, 1 ≤ m →
      -4 * (2 * (m : ℂ) + 1) * lam * millerRatio lam E D m =
        GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D m := by
  intro m hm
  rcases le_or_gt D m with hle | hlt
  · rw [millerRatio_of_le lam E hle, GenContFract.backwardEval_of_le _ _ hle, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, D - m = k := ⟨D - m, rfl⟩
    induction k generalizing m with
    | zero => omega
    | succ k ih =>
      have hlt' : m < D := by omega
      rw [millerRatio_of_lt lam E hlt', GenContFract.backwardEval_of_lt _ _ hlt']
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep : -4 * (2 * ((m + 1 : ℕ) : ℂ) + 1) * lam * millerRatio lam E D (m + 1) =
          GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D (m + 1) := by
        rcases le_or_gt D (m + 1) with hle1 | hlt1
        · rw [millerRatio_of_le lam E hle1, GenContFract.backwardEval_of_le _ _ hle1, mul_zero]
        · exact ih hm1 hlt1 (by omega)
      have hden : cosineCFDen E m - 4 * (2 * (m : ℂ) + 3) * lam * millerRatio lam E D (m + 1) =
          cosineCFDen E m +
            GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D (m + 1) := by
        rw [← hstep]
        push_cast
        ring
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hnum :
          -4 * (2 * ((j + 1 : ℕ) : ℂ) + 1) * lam * (4 * (2 * ((j + 1 : ℕ) : ℂ) + 1) * lam) =
            cosineCFNum lam (j + 1) := by
        rw [cosineCFNum_succ]
        push_cast
        ring
      rw [hden, ← hnum]
      ring

/-- Equality of `millerRatio lam E D 0` and `GenContFract.backwardEval` at index `0`. -/
theorem millerRatio_zero_eq_backwardEval (lam E : ℂ) (D : ℕ) :
    millerRatio lam E D 0 =
      GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D 0 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [millerRatio_self, GenContFract.backwardEval_self]
  · rw [millerRatio_of_lt lam E hD, GenContFract.backwardEval_of_lt _ _ hD]
    have h1 := millerRatio_mul_eq_backwardEval lam E D (le_refl 1)
    have hden : cosineCFDen E 0 - 4 * (2 * ((0 : ℕ) : ℂ) + 3) * lam * millerRatio lam E D 1 =
        cosineCFDen E 0 +
          GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D 1 := by
      rw [← h1]
      push_cast
      ring
    have hnum : 4 * (2 * ((0 : ℕ) : ℂ) + 1) * lam = cosineCFNum lam 0 := by
      rw [cosineCFNum_zero]
      push_cast
      ring
    rw [hden, hnum]

/-- Equality of `millerRatio lam E D 0` and `(cosineContFract lam E).convs' D`. -/
theorem millerRatio_zero_eq_convs' (lam E : ℂ) (D : ℕ) :
    millerRatio lam E D 0 = (cosineContFract lam E).convs' D := by
  rw [millerRatio_zero_eq_backwardEval, cosineContFract_def,
    GenContFract.backwardEval_zero_eq_convs']

/-- Equality of `millerRatio lam E D 0` and the standard convergent
`(cosineContFract lam E).convs D` whenever all intermediate backward denominators are nonzero. -/
theorem millerRatio_zero_eq_convs (lam E : ℂ) (D : ℕ)
    (hden : ∀ k < D,
      cosineCFDen E k +
        GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E) D (k + 1) ≠ 0) :
    millerRatio lam E D 0 = (cosineContFract lam E).convs D := by
  rw [millerRatio_zero_eq_convs', cosineContFract_def,
    ← GenContFract.convs_eq_convs'_of_backwardEval_ne_zero 0 _ _ D hden]

/-- Free-particle vanishing `(cosineContFract 0 E).convs D = 0` for all `D : ℕ`. -/
theorem cosineContFract_zero_convs (E : ℂ) (D : ℕ) :
    (cosineContFract 0 E).convs D = 0 := by
  have hnums : ∀ n : ℕ, (cosineContFract 0 E).nums n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [GenContFract.zeroth_num_eq_h]
      | 1 =>
        rw [cosineContFract_def]
        have hf := GenContFract.first_num_eq
          (g := (⟨0, Stream'.Seq.ofStream fun m ↦ ⟨cosineCFNum 0 m, cosineCFDen E m⟩⟩ :
            GenContFract ℂ))
          (GenContFract.s_get?_ofStream (cosineCFNum 0) (cosineCFDen E) 0)
        simpa using hf
      | k + 2 =>
        have hrec := GenContFract.isShiftedRec_nums 0 (cosineCFNum 0) (cosineCFDen E)
        have hstep := (LinearRecurrence.isShiftedRec_iff _ _ _).mp hrec (k + 1) (by omega)
        rw [← cosineContFract_def] at hstep
        have hk1 : (cosineContFract 0 E).nums (k + 1) = 0 := ih (k + 1) (by omega)
        have hk0 : (cosineContFract 0 E).nums k = 0 := ih k (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        rw [hstep, hk1, hk0, mul_zero, mul_zero, add_zero]
  rw [GenContFract.conv_eq_num_div_den, hnums D, zero_div]

/-! ### 3. Eventual Diagonal Dominance, Rescaling Bridge, and Pincherle Theorems -/

private lemma norm_cosineCFDen_ge (E : ℂ) (m : ℕ) :
    ((m : ℝ) + 1) ^ 3 - 8 * ‖E‖ * ((m : ℝ) + 1) ≤ ‖cosineCFDen E m‖ := by
  set x : ℝ := (m : ℝ) + 1
  have hx_pos : 0 ≤ x := by positivity
  have h1 : cosineCFDen E m = ((x : ℂ) ^ 3) - 8 * (x : ℂ) * E := by
    rw [cosineCFDen_apply]
    push_cast [x]
    ring
  have htri : ‖(x : ℂ) ^ 3‖ - ‖8 * (x : ℂ) * E‖ ≤ ‖(x : ℂ) ^ 3 - 8 * (x : ℂ) * E‖ :=
    norm_sub_norm_le _ _
  have hnx3 : ‖(x : ℂ) ^ 3‖ = x ^ 3 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos]
  have hnx1 : ‖8 * (x : ℂ) * E‖ = 8 * ‖E‖ * x := by
    rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hx_pos]
    ring
  rw [h1]
  linarith

private lemma norm_cosineCFNum_succ_le (lam : ℂ) (k : ℕ) :
    ‖cosineCFNum lam (k + 1)‖ ≤ 64 * ‖lam‖ ^ 2 * ((k + 1 : ℕ) + 1 : ℝ) ^ 2 := by
  rw [cosineCFNum_succ, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_pow, norm_pow]
  have h2k3 : ‖(2 * (k : ℂ) + 3)‖ = 2 * (k : ℝ) + 3 := by
    have hc : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2k3]
  have hle : 2 * (k : ℝ) + 3 ≤ 2 * (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
  have hsq : (2 * (k : ℝ) + 3) ^ 2 ≤ 4 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖lam‖]

/-- Eventual diagonal dominance `2 * ‖cosineCFNum lam m‖ + 2 ≤ ‖cosineCFDen E m‖` for every
complex parameter pair `(lam, E)`. -/
theorem exists_diag_dom_cosineCF (lam E : ℂ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, 2 * ‖cosineCFNum lam m‖ + 2 ≤ ‖cosineCFDen E m‖ := by
  refine ⟨max 1 (Nat.ceil (128 * ‖lam‖ ^ 2 + 8 * ‖E‖ + 2)), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm_ceil : Nat.ceil (128 * ‖lam‖ ^ 2 + 8 * ‖E‖ + 2) ≤ m := (le_max_right _ _).trans hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set x : ℝ := ((k + 1 : ℕ) : ℝ) + 1
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hx_ge : 128 * ‖lam‖ ^ 2 + 8 * ‖E‖ + 2 ≤ x := by
    have hc : 128 * ‖lam‖ ^ 2 + 8 * ‖E‖ + 2 ≤ ((k + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
    linarith
  have hden := norm_cosineCFDen_ge E (k + 1)
  have hnum := norm_cosineCFNum_succ_le lam k
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hpoly : 128 * ‖lam‖ ^ 2 * x ^ 2 + 8 * ‖E‖ * x + 2 ≤ x ^ 3 := by
    calc 128 * ‖lam‖ ^ 2 * x ^ 2 + 8 * ‖E‖ * x + 2
        ≤ (128 * ‖lam‖ ^ 2 + 8 * ‖E‖ + 2) * x ^ 2 := by
          nlinarith [norm_nonneg E, sq_nonneg ‖lam‖]
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hx_ge (sq_nonneg x)
      _ = x ^ 3 := by ring
  linarith

private lemma tendsto_cosineCF_ratio_zero (lam E : ℂ) :
    Tendsto (fun n : ℕ ↦ ‖cosineCFNum lam n‖ / (‖cosineCFDen E n‖ - 1)) atTop (𝓝 0) := by
  set N₀ : ℕ := max 1 (Nat.ceil (16 * ‖E‖ + 2))
  have hmaj : Tendsto (fun n : ℕ ↦ (128 * ‖lam‖ ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn_ceil : 16 * ‖E‖ + 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    set x : ℝ := (n : ℝ) + 1
    have hx2 : 2 ≤ x := by dsimp [x]; linarith [norm_nonneg E]
    have hx_ge : 8 * ‖E‖ + 2 ≤ x := by dsimp [x]; linarith [norm_nonneg E]
    have hx_sq : x ≤ x ^ 2 := by nlinarith
    have hden := norm_cosineCFDen_ge E n
    have hpos : 0 < ‖cosineCFDen E n‖ - 1 := by
      have h1 : (8 * ‖E‖ + 2) * x ≤ x ^ 3 := by
        calc (8 * ‖E‖ + 2) * x ≤ x * x ^ 2 :=
              mul_le_mul hx_ge hx_sq (by linarith) (by positivity)
          _ = x ^ 3 := by ring
      linarith
    exact div_nonneg (norm_nonneg _) hpos.le
  · refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_ceil : 16 * ‖E‖ + 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    set x : ℝ := ((k + 1 : ℕ) : ℝ) + 1
    have hx2 : 2 ≤ x := by dsimp [x]; linarith [norm_nonneg E]
    have hx_ge : 16 * ‖E‖ + 3 ≤ x := by dsimp [x]; linarith
    have hden := norm_cosineCFDen_ge E (k + 1)
    have hnum := norm_cosineCFNum_succ_le lam k
    have hhalf : x ^ 3 / 2 ≤ ‖cosineCFDen E (k + 1)‖ - 1 := by
      have hx_sq : x ≤ x ^ 2 := by nlinarith
      have h1 : (16 * ‖E‖ + 2) * x ≤ x ^ 3 := by
        calc (16 * ‖E‖ + 2) * x ≤ x * x ^ 2 :=
              mul_le_mul (by linarith) hx_sq (by linarith) (by positivity)
          _ = x ^ 3 := by ring
      linarith
    have hx_pos : 0 < x := by linarith
    have hden_pos : 0 < ‖cosineCFDen E (k + 1)‖ - 1 := by linarith [pow_pos hx_pos 3]
    rw [div_le_div_iff₀ hden_pos hx_pos]
    calc ‖cosineCFNum lam (k + 1)‖ * x
        ≤ 64 * ‖lam‖ ^ 2 * x ^ 3 := by nlinarith
      _ = 128 * ‖lam‖ ^ 2 * (x ^ 3 / 2) := by ring
      _ ≤ 128 * ‖lam‖ ^ 2 * (‖cosineCFDen E (k + 1)‖ - 1) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)

private lemma cosineCFNum_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (n : ℕ) :
    cosineCFNum lam n ≠ 0 := by
  cases n with
  | zero =>
    rw [cosineCFNum_zero]
    exact mul_ne_zero (by norm_num) hlam
  | succ k =>
    rw [cosineCFNum_succ]
    have hodd : (2 * (k : ℂ) + 3) ≠ 0 := by
      have hc : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_ne_zero]
      positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) (pow_ne_zero 2 hodd)

private def cosineScaleProd (lam : ℂ) (r : ℕ) : ℂ :=
  ∏ j ∈ Finset.range r, (4 * lam * (2 * (j : ℂ) + 3))

private lemma cosineScaleProd_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (r : ℕ) :
    cosineScaleProd lam r ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hodd : (2 * (j : ℂ) + 3) ≠ 0 := by
    have hc : (2 * (j : ℂ) + 3) = ((2 * (j : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_ne_zero]
    positivity
  exact mul_ne_zero (mul_ne_zero (by norm_num) hlam) hodd

private lemma norm_cosineScaleProd_ge (lam : ℂ) (r : ℕ) :
    (4 * ‖lam‖) ^ r ≤ ‖cosineScaleProd lam r‖ := by
  unfold cosineScaleProd
  rw [norm_prod]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hfac : 4 * ‖lam‖ ≤ ‖4 * lam * (2 * (r : ℂ) + 3)‖ := by
      rw [norm_mul, norm_mul, norm_ofNat]
      have hc : (2 * (r : ℂ) + 3) = ((2 * (r : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg lam]
    exact mul_le_mul ih hfac (by positivity) (by positivity)

/-- Rescaled sequence bridging a cosine moment solution `t : ℤ → ℂ` to a solution of
`LinearRecurrence.IsThreeTermRec (cosineCFNum lam) (cosineCFDen E)`. -/
def cosineRescaledSol (lam : ℂ) (t : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = -2 then -t 0
  else if k = -1 then t 1
  else if 0 ≤ k then
    (∏ j ∈ Finset.range (k.toNat + 1), (4 * lam * (2 * (j : ℂ) + 3))) * t (k + 2)
  else 0

/-- Definitional unfolding of `CircleSchrodinger.cosineRescaledSol`. -/
theorem cosineRescaledSol_def (lam : ℂ) (t : ℤ → ℂ) (k : ℤ) :
    cosineRescaledSol lam t k =
      if k = -2 then -t 0
      else if k = -1 then t 1
      else if 0 ≤ k then
        (∏ j ∈ Finset.range (k.toNat + 1), (4 * lam * (2 * (j : ℂ) + 3))) * t (k + 2)
      else 0 := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineRescaledSol`. -/
@[simp, grind =]
theorem cosineRescaledSol_apply (lam : ℂ) (t : ℤ → ℂ) (k : ℤ) :
    cosineRescaledSol lam t k =
      if k = -2 then -t 0
      else if k = -1 then t 1
      else if 0 ≤ k then
        (∏ j ∈ Finset.range (k.toNat + 1), (4 * lam * (2 * (j : ℂ) + 3))) * t (k + 2)
      else 0 := by rfl

/-- Uniform evaluation of `cosineRescaledSol lam t ((n : ℤ) - 1)` for all `n : ℕ`. -/
theorem cosineRescaledSol_nat_sub_one (lam : ℂ) (t : ℤ → ℂ) (n : ℕ) :
    cosineRescaledSol lam t ((n : ℤ) - 1) =
      (∏ j ∈ Finset.range n, (4 * lam * (2 * (j : ℂ) + 3))) * t ((n : ℤ) + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hadd : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
    rw [hsub, hadd, cosineRescaledSol_apply]
    have hne2 : (m : ℤ) ≠ -2 := by omega
    have hne1 : (m : ℤ) ≠ -1 := by omega
    have hge0 : (0 : ℤ) ≤ (m : ℤ) := by omega
    simp [hne2, hne1, hge0]

/-- Rescaling bridge: if `IsCosineMomentRec lam E t`, then `y := cosineRescaledSol lam t`
satisfies `LinearRecurrence.IsThreeTermRec (cosineCFNum lam) (cosineCFDen E) y` and the initial
condition `y 0 = cosineCFDen E 0 * y (-1) + cosineCFNum lam 0 * y (-2)`. -/
theorem isThreeTermRec_cosineRescaledSol {lam E : ℂ} {t : ℤ → ℂ}
    (ht : IsCosineMomentRec lam E t) :
    LinearRecurrence.IsThreeTermRec (cosineCFNum lam) (cosineCFDen E)
        (cosineRescaledSol lam t) ∧
      cosineRescaledSol lam t 0 =
        cosineCFDen E 0 * cosineRescaledSol lam t (-1) +
          cosineCFNum lam 0 * cosineRescaledSol lam t (-2) := by
  refine ⟨(LinearRecurrence.isThreeTermRec_iff _ _ _).mpr fun m hm ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hy0 : cosineRescaledSol lam t ((k + 1 : ℕ) : ℤ) =
        cosineRescaledSol lam t (((k + 2 : ℕ) : ℤ) - 1) := by congr 1; omega
    have hy2 : cosineRescaledSol lam t (((k + 1 : ℕ) : ℤ) - 2) =
        cosineRescaledSol lam t ((k : ℤ) - 1) := by congr 1; omega
    rw [hy0, hy2, cosineRescaledSol_nat_sub_one, cosineRescaledSol_nat_sub_one,
      cosineRescaledSol_nat_sub_one, Finset.prod_range_succ, Finset.prod_range_succ,
      cosineCFDen_apply, cosineCFNum_succ]
    have hrec := isCosineMomentRec_iff.mp ht ((k : ℤ) + 2)
    have ht3 : (((k + 2 : ℕ) : ℤ) + 1) = ((k : ℤ) + 2) + 1 := by omega
    have ht2 : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by omega
    have ht1 : ((k : ℤ) + 1) = ((k : ℤ) + 2) - 1 := by omega
    rw [ht3, ht2, ht1]
    set P : ℂ := ∏ j ∈ Finset.range k, (4 * lam * (2 * (j : ℂ) + 3))
    push_cast at hrec ⊢
    linear_combination 4 * P * (4 * lam * (2 * (k : ℂ) + 3)) * hrec
  · have h0 := cosineRescaledSol_nat_sub_one lam t 1
    have hsub : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
    have hadd : ((1 : ℕ) : ℤ) + 1 = 2 := rfl
    rw [hsub, hadd, Finset.prod_range_one] at h0
    have hm1 : cosineRescaledSol lam t (-1) = t 1 := by simp
    have hm2 : cosineRescaledSol lam t (-2) = -t 0 := by simp
    rw [h0, hm1, hm2, cosineCFDen_apply, cosineCFNum_zero]
    have hrec := isCosineMomentRec_iff.mp ht 1
    norm_num at hrec ⊢
    linear_combination 4 * hrec

private lemma branch_b_of_bdd_cosineMomentRec {lam E : ℂ} (hlam : lam ≠ 0) {t : ℤ → ℂ}
    (ht : IsCosineMomentRec lam E t) (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖t (n : ℤ)‖ ≤ C)
    {M₀ : ℕ} (hdom : ∀ m ≥ M₀, 2 * ‖cosineCFNum lam m‖ + 2 ≤ ‖cosineCFDen E m‖) :
    let x : ℕ → ℂ := fun n ↦ cosineRescaledSol lam t ((n : ℤ) - 1)
    ∀ n ≥ max M₀ 1,
      ‖x n‖ ≤ ‖x (n - 1)‖ ∧
        (‖cosineCFDen E n‖ - 1) * ‖x n‖ ≤ ‖cosineCFNum lam n‖ * ‖x (n - 1)‖ := by
  intro x
  have hx_rec : LinearRecurrence.IsShiftedRec (cosineCFNum lam) (cosineCFDen E) x :=
    (LinearRecurrence.isShiftedRec_iff_isThreeTermRec _ _ _).mpr
      (isThreeTermRec_cosineRescaledSol ht).1
  rcases LinearRecurrence.dichotomy_of_diag_dom hdom hx_rec with hxa | hxb
  · exfalso
    obtain ⟨C, hC⟩ := hbdd
    obtain ⟨m₀, hm₀, hbranch⟩ := hxa
    set N₁ : ℕ := max m₀ (Nat.ceil (64 * ‖lam‖ ^ 2 + 16 * ‖lam‖ + 8 * ‖E‖ + 2))
    have hstep_t : ∀ n ≥ N₁, 2 * ‖t ((n : ℤ) + 1)‖ ≤ ‖t ((n : ℤ) + 2)‖ := by
      intro n hn
      have hn_m0 : m₀ ≤ n := (le_max_left _ _).trans hn
      have hn1 : 1 ≤ n := (le_max_right M₀ 1).trans (hm₀.trans hn_m0)
      have hn_ceil : 64 * ‖lam‖ ^ 2 + 16 * ‖lam‖ + 8 * ‖E‖ + 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
      have hbr := (hbranch n hn_m0).1
      have hxn : x n = cosineScaleProd lam n * t ((n : ℤ) + 1) :=
        cosineRescaledSol_nat_sub_one lam t n
      have hxn1 : x (n + 1) =
          cosineScaleProd lam n * (4 * lam * (2 * (n : ℂ) + 3)) * t ((n : ℤ) + 2) := by
        have h := cosineRescaledSol_nat_sub_one lam t (n + 1)
        have hcast : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
        rw [Finset.prod_range_succ] at h
        dsimp only [x]
        rw [h, hcast]
        rfl
      rw [hxn, hxn1, norm_mul, norm_mul, norm_mul] at hbr
      have hP_pos : 0 < ‖cosineScaleProd lam n‖ :=
        norm_pos_iff.mpr (cosineScaleProd_ne_zero hlam n)
      have hbr' : (‖cosineCFDen E n‖ - ‖cosineCFNum lam n‖) * ‖t ((n : ℤ) + 1)‖ ≤
          ‖4 * lam * (2 * (n : ℂ) + 3)‖ * ‖t ((n : ℤ) + 2)‖ := by
        have hmul : ‖cosineScaleProd lam n‖ *
            ((‖cosineCFDen E n‖ - ‖cosineCFNum lam n‖) * ‖t ((n : ℤ) + 1)‖) ≤
            ‖cosineScaleProd lam n‖ *
            (‖4 * lam * (2 * (n : ℂ) + 3)‖ * ‖t ((n : ℤ) + 2)‖) := by linarith
        exact le_of_mul_le_mul_left hmul hP_pos
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      set u : ℝ := ((k + 1 : ℕ) : ℝ) + 1
      have hu2_ge : 2 ≤ u := by
        dsimp [u]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hu_ge : 64 * ‖lam‖ ^ 2 + 16 * ‖lam‖ + 8 * ‖E‖ + 2 ≤ u := by
        dsimp [u]; linarith
      have hden := norm_cosineCFDen_ge E (k + 1)
      have hnum := norm_cosineCFNum_succ_le lam k
      have hfac_eq : ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ =
          4 * ‖lam‖ * (2 * ((k + 1 : ℕ) : ℝ) + 3) := by
        rw [norm_mul, norm_mul, norm_ofNat]
        have hc : (2 * ((k + 1 : ℕ) : ℂ) + 3) = ((2 * ((k + 1 : ℕ) : ℝ) + 3 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hfac_pos : 0 < ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ := by
        rw [hfac_eq]
        exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hlam)) (by positivity)
      have hfac_ub : 2 * ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ ≤ 16 * ‖lam‖ * u ^ 2 := by
        rw [hfac_eq]
        have hlin : 2 * ((k + 1 : ℕ) : ℝ) + 3 = 2 * u + 1 := by dsimp [u]; push_cast; ring
        rw [hlin]
        have hquad : 8 * (2 * u + 1) ≤ 16 * u ^ 2 := by nlinarith
        nlinarith [norm_nonneg lam]
      have hdom_gap : 2 * ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ ≤
          ‖cosineCFDen E (k + 1)‖ - ‖cosineCFNum lam (k + 1)‖ := by
        have hpoly : (64 * ‖lam‖ ^ 2 + 16 * ‖lam‖) * u ^ 2 + 8 * ‖E‖ * u ≤ u ^ 3 := by
          have hu2 : u ≤ u ^ 2 := by nlinarith
          calc (64 * ‖lam‖ ^ 2 + 16 * ‖lam‖) * u ^ 2 + 8 * ‖E‖ * u
              ≤ (64 * ‖lam‖ ^ 2 + 16 * ‖lam‖ + 8 * ‖E‖ + 2) * u ^ 2 := by
                nlinarith [norm_nonneg E, norm_nonneg lam, sq_nonneg ‖lam‖]
            _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hu_ge (sq_nonneg u)
            _ = u ^ 3 := by ring
        linarith
      have hcomb : ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ *
          (2 * ‖t ((((k + 1 : ℕ) : ℤ) + 1))‖) ≤
          ‖4 * lam * (2 * ((k + 1 : ℕ) : ℂ) + 3)‖ *
          ‖t ((((k + 1 : ℕ) : ℤ) + 2))‖ := by
        nlinarith [norm_nonneg (t ((((k + 1 : ℕ) : ℤ) + 1)))]
      exact le_of_mul_le_mul_left hcomb hfac_pos
    have hpow : ∀ j : ℕ,
        (2 : ℝ) ^ j * ‖t ((N₁ : ℤ) + 1)‖ ≤ ‖t (((N₁ + j + 1 : ℕ) : ℤ))‖ := by
      intro j
      induction j with
      | zero =>
        have hc : (((N₁ + 0 + 1 : ℕ) : ℤ)) = (N₁ : ℤ) + 1 := by omega
        rw [hc]; simp
      | succ j ih =>
        have hst := hstep_t (N₁ + j) (by omega)
        have hc1 : (((N₁ + j : ℕ) : ℤ) + 1) = (((N₁ + j + 1 : ℕ) : ℤ)) := by omega
        have hc2 : (((N₁ + j : ℕ) : ℤ) + 2) = (((N₁ + (j + 1) + 1 : ℕ) : ℤ)) := by omega
        rw [hc1, hc2] at hst
        calc (2 : ℝ) ^ (j + 1) * ‖t ((N₁ : ℤ) + 1)‖
            = 2 * ((2 : ℝ) ^ j * ‖t ((N₁ : ℤ) + 1)‖) := by ring
          _ ≤ 2 * ‖t (((N₁ + j + 1 : ℕ) : ℤ))‖ := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ ‖t (((N₁ + (j + 1) + 1 : ℕ) : ℤ))‖ := hst
    have hxN_ne : x N₁ ≠ 0 := (hbranch N₁ (le_max_left _ _)).2
    have htN_ne : t ((N₁ : ℤ) + 1) ≠ 0 := by
      intro h0
      apply hxN_ne
      rw [show x N₁ = _ from cosineRescaledSol_nat_sub_one lam t N₁, h0, mul_zero]
    have htN_pos : 0 < ‖t ((N₁ : ℤ) + 1)‖ := norm_pos_iff.mpr htN_ne
    have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * ‖t ((N₁ : ℤ) + 1)‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const htN_pos
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (C + 1))
    linarith [hJ J le_rfl, hpow J, hC (N₁ + J + 1)]
  · exact hxb

private lemma superexp_decay_moments_of_rescaled {lam : ℂ} (hlam : lam ≠ 0) {t : ℤ → ℂ}
    {x : ℕ → ℂ} (hx_eq : ∀ m : ℕ, t (((m + 1 : ℕ) : ℤ)) = x m / cosineScaleProd lam m)
    (hsuper : ∀ {r' : ℝ}, 0 < r' → Tendsto (fun m : ℕ ↦ ‖x m‖ / r' ^ m) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ‖t (n : ℤ)‖ / r ^ n) atTop (𝓝 0) := by
  set s : ℝ := 4 * ‖lam‖
  have hs : 0 < s := mul_pos (by norm_num) (norm_pos_iff.mpr hlam)
  have hrs : 0 < r * s := mul_pos hr hs
  have hmaj : Tendsto (fun m : ℕ ↦ (1 / r) * (‖x m‖ / (r * s) ^ m)) atTop (𝓝 0) := by
    simpa using (hsuper hrs).const_mul (1 / r)
  have hshift : Tendsto (fun m : ℕ ↦ ‖t (((m + 1 : ℕ) : ℤ))‖ / r ^ (m + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun m ↦ by positivity) (fun m ↦ ?_)
    rw [hx_eq m, norm_div]
    have hP_ge : s ^ m ≤ ‖cosineScaleProd lam m‖ := norm_cosineScaleProd_ge lam m
    have hsm_pos : 0 < s ^ m := pow_pos hs m
    have hP_pos : 0 < ‖cosineScaleProd lam m‖ := hsm_pos.trans_le hP_ge
    have h1 : ‖x m‖ / ‖cosineScaleProd lam m‖ ≤ ‖x m‖ / s ^ m :=
      div_le_div_of_nonneg_left (norm_nonneg _) hsm_pos hP_ge
    calc (‖x m‖ / ‖cosineScaleProd lam m‖) / r ^ (m + 1)
        ≤ (‖x m‖ / s ^ m) / r ^ (m + 1) :=
          div_le_div_of_nonneg_right h1 (pow_pos hr (m + 1)).le
      _ = (1 / r) * (‖x m‖ / (r * s) ^ m) := by
          rw [pow_succ, mul_pow]
          field_simp [hr.ne', (pow_pos hr m).ne', hsm_pos.ne']
          dsimp [s]
          ring
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Super-exponential decay `‖t n‖ / r^n → 0` (`∀ r > 0`) for every bounded solution of
`IsCosineMomentRec lam E t` with `lam ≠ 0`. -/
theorem superexp_decay_of_bdd_cosineMomentRec {lam E : ℂ} (hlam : lam ≠ 0) {t : ℤ → ℂ}
    (ht : IsCosineMomentRec lam E t) (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖t (n : ℤ)‖ ≤ C)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ‖t (n : ℤ)‖ / r ^ n) atTop (𝓝 0) := by
  obtain ⟨M₀, hdom⟩ := exists_diag_dom_cosineCF lam E
  have hxb := branch_b_of_bdd_cosineMomentRec hlam ht hbdd hdom
  refine superexp_decay_moments_of_rescaled hlam
    (x := fun m ↦ cosineRescaledSol lam t ((m : ℤ) - 1)) (fun m ↦ ?_)
    (fun hr' ↦ LinearRecurrence.superexp_decay_of_diag_dom hdom hxb
      (tendsto_cosineCF_ratio_zero lam E) hr') hr
  have h1 := cosineRescaledSol_nat_sub_one lam t m
  have hcast : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := by omega
  rw [hcast, h1]
  exact (mul_div_cancel_left₀ _ (cosineScaleProd_ne_zero hlam m)).symm

/-- **Pincherle Forward Theorem for the Cosine Potential**: if `lam ≠ 0`,
`IsCosineMomentRec lam E t`, `t 0 ≠ 0`, and `t` is bounded on `ℕ`, then
`(cosineContFract lam E).convs` converges to `t 1 / t 0`. -/
theorem tendsto_cosineContFract_of_bdd_cosineMomentRec {lam E : ℂ} (hlam : lam ≠ 0) {t : ℤ → ℂ}
    (ht : IsCosineMomentRec lam E t) (ht0 : t 0 ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖t (n : ℤ)‖ ≤ C) :
    Tendsto (cosineContFract lam E).convs atTop (𝓝 (t 1 / t 0)) := by
  obtain ⟨M₀, hdom⟩ := exists_diag_dom_cosineCF lam E
  let y : ℤ → ℂ := cosineRescaledSol lam t
  obtain ⟨hy_rec, hy0_eq⟩ := isThreeTermRec_cosineRescaledSol ht
  have hxb := branch_b_of_bdd_cosineMomentRec hlam ht hbdd hdom
  set N₀ : ℕ := max M₀ 1
  have hmono_tail : ∀ k : ℕ, ‖y (((N₀ + k : ℕ) : ℤ) - 1)‖ ≤ ‖y ((N₀ : ℤ) - 1)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hst : ‖y (((N₀ + k + 1 : ℕ) : ℤ) - 1)‖ ≤ ‖y (((N₀ + k + 1 - 1 : ℕ) : ℤ) - 1)‖ :=
        (hxb (N₀ + k + 1) (by omega)).1
      have hc1 : (((N₀ + k + 1 - 1 : ℕ) : ℤ) - 1) = (((N₀ + k : ℕ) : ℤ) - 1) := by omega
      have hc2 : N₀ + (k + 1) = N₀ + k + 1 := by omega
      rw [hc2]
      rw [hc1] at hst
      exact hst.trans ih
  have hy_bdd : ∃ C' : ℝ, ∀ n : ℕ, ‖y ((n : ℤ) - 1)‖ ≤ C' := by
    refine ⟨max ‖y ((N₀ : ℤ) - 1)‖
      ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        fun n : ℕ ↦ ‖y ((n : ℤ) - 1)‖), fun n ↦ ?_⟩
    rcases le_or_gt N₀ n with hn | hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (hmono_tail k).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun m : ℕ ↦ ‖y ((m : ℤ) - 1)‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have ha0 : cosineCFNum lam 0 ≠ 0 := cosineCFNum_ne_zero hlam 0
  have hy2 : y (-2) ≠ 0 := by
    have hm2 : y (-2) = -t 0 := by simp [y]
    rw [hm2]
    exact neg_ne_zero.mpr ht0
  have hy0_ne : y 0 - cosineCFDen E 0 * y (-1) ≠ 0 := by
    have hsub : y 0 - cosineCFDen E 0 * y (-1) = cosineCFNum lam 0 * y (-2) := by
      dsimp only [y]
      rw [hy0_eq]
      ring
    rw [hsub]
    exact mul_ne_zero ha0 hy2
  have hconv := (GenContFract.tendsto_convs_of_minimal_branch hdom (cosineCFNum_ne_zero hlam)
    hy_rec hy0_ne hy_bdd).2.2.2
  have hlim_eq : -(cosineCFNum lam 0 * y (-1)) / (y 0 - cosineCFDen E 0 * y (-1)) =
      t 1 / t 0 := by
    rw [GenContFract.neg_mul_partNum_zero_div_eq _ _ y ha0 hy0_eq hy2]
    have hm1 : y (-1) = t 1 := by simp [y]
    have hm2 : y (-2) = -t 0 := by simp [y]
    rw [hm1, hm2, neg_div_neg_eq]
  rwa [← cosineContFract_def, hlim_eq] at hconv

private lemma eq_of_isCosineMomentRec_even_init {lam E : ℂ} (hlam : lam ≠ 0) {t₁ t₂ : ℤ → ℂ}
    (ht₁ : IsCosineMomentRec lam E t₁) (ht₂ : IsCosineMomentRec lam E t₂)
    (he₁ : ∀ m : ℤ, t₁ (-m) = t₁ m) (he₂ : ∀ m : ℤ, t₂ (-m) = t₂ m)
    (h0 : t₁ 0 = t₂ 0) (h1 : t₁ 1 = t₂ 1) :
    t₁ = t₂ := by
  have hnat : ∀ n : ℕ, t₁ (n : ℤ) = t₂ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 =>
        have hk0 : t₁ (k : ℤ) = t₂ (k : ℤ) := ih k (by omega)
        have hk1 : t₁ (((k + 1 : ℕ) : ℤ)) = t₂ (((k + 1 : ℕ) : ℤ)) := ih (k + 1) (by omega)
        have hr1 := isCosineMomentRec_iff.mp ht₁ (((k + 1 : ℕ) : ℤ))
        have hr2 := isCosineMomentRec_iff.mp ht₂ (((k + 1 : ℕ) : ℤ))
        have hc_add : (((k + 1 : ℕ) : ℤ) + 1) = (((k + 2 : ℕ) : ℤ)) := by omega
        have hc_sub : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rw [hc_add, hc_sub] at hr1 hr2
        have hcoef : lam * (2 * (((k + 1 : ℕ) : ℤ) : ℂ) + 1) ≠ 0 := by
          refine mul_ne_zero hlam ?_
          have hc : (2 * (((k + 1 : ℕ) : ℤ) : ℂ) + 1) =
              ((2 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.ofReal_ne_zero]
          positivity
        refine mul_left_cancel₀ hcoef ?_
        linear_combination hr1 - hr2 - (2 * (((k + 1 : ℕ) : ℤ) : ℂ) * E -
          (((k + 1 : ℕ) : ℤ) : ℂ) ^ 3 / 4) * hk1 -
          lam * (2 * (((k + 1 : ℕ) : ℤ) : ℂ) - 1) * hk0
  ext m
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n
  · rw [he₁, he₂, hnat n]

/-- Uniqueness of even bounded solutions of `IsCosineMomentRec lam E` with common nonzero `t 0`. -/
theorem unique_even_bdd_cosineMomentRec {lam E : ℂ} (hlam : lam ≠ 0) {t₁ t₂ : ℤ → ℂ}
    (ht₁ : IsCosineMomentRec lam E t₁) (ht₂ : IsCosineMomentRec lam E t₂)
    (he₁ : ∀ m : ℤ, t₁ (-m) = t₁ m) (he₂ : ∀ m : ℤ, t₂ (-m) = t₂ m)
    (hbdd₁ : ∃ C : ℝ, ∀ n : ℕ, ‖t₁ (n : ℤ)‖ ≤ C)
    (hbdd₂ : ∃ C : ℝ, ∀ n : ℕ, ‖t₂ (n : ℤ)‖ ≤ C)
    (ht0 : t₁ 0 ≠ 0) (h0 : t₁ 0 = t₂ 0) :
    t₁ = t₂ := by
  have ht0' : t₂ 0 ≠ 0 := h0 ▸ ht0
  have hc1 := tendsto_cosineContFract_of_bdd_cosineMomentRec hlam ht₁ ht0 hbdd₁
  have hc2 := tendsto_cosineContFract_of_bdd_cosineMomentRec hlam ht₂ ht0' hbdd₂
  have hdiv : t₁ 1 / t₁ 0 = t₂ 1 / t₂ 0 := tendsto_nhds_unique hc1 hc2
  have h1 : t₁ 1 = t₂ 1 := by
    rw [← h0] at hdiv
    exact (div_left_inj₀ ht0).mp hdiv
  exact eq_of_isCosineMomentRec_even_init hlam ht₁ ht₂ he₁ he₂ h0 h1

private lemma free_eigenstate_nonresonant {a E : ℝ} (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsNormalizedCircleEigenstate (cosinePotential 0) a E ψ) :
    ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * (E : ℂ) := by
  rw [isNormalizedCircleEigenstate_iff] at hψ
  obtain ⟨heig, hnorm⟩ := hψ
  intro n hn heq
  have heq_r : (n : ℝ) ^ 2 = 8 * E := by
    exact_mod_cast Complex.ofReal_injective (by push_cast; exact heq)
  set ω : ℝ := (n : ℝ) / 2
  have hω_pos : 0 < ω := by positivity
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have h2E : 2 * E = ω ^ 2 := by dsimp [ω]; linarith
  have h2E_c : (2 : ℂ) * (E : ℂ) = (ω : ℂ) ^ 2 := by exact_mod_cast h2E
  have hV0 : ∀ θ : ℝ, cosinePotential 0 θ = 0 := fun θ ↦ by simp
  set ψt : ℝ → ℂ := gaugeTransform a ψ
  have hd1 : ∀ θ : ℝ, HasDerivAt ψt (deriv ψt θ) θ := fun θ ↦
    (hasDerivAt_gaugeTransform a (heig.2.1 θ)).congr_deriv
      (hasDerivAt_gaugeTransform a (heig.2.1 θ)).deriv.symm
  have hd2 : ∀ θ : ℝ, HasDerivAt (deriv ψt) (-((ω : ℂ) ^ 2) * ψt θ) θ := fun θ ↦ by
    have h := hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate heig θ
    refine h.congr_deriv ?_
    rw [hV0 θ]
    dsimp only [ψt]
    push_cast
    linear_combination -gaugeTransform a ψ θ * h2E_c
  have hmode_zero : ∀ s : ℝ, s ^ 2 = 1 →
      ∀ θ : ℝ, deriv ψt θ + Complex.I * (s : ℂ) * (ω : ℂ) * ψt θ = 0 := by
    intro s hs
    let g : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ) * (t : ℂ)) *
        (deriv ψt t + Complex.I * (s : ℂ) * (ω : ℂ) * ψt t)
    have hgd : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hexp : HasDerivAt
          (fun r : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ) * (r : ℂ)))
          ((-Complex.I * (s : ℂ) * (ω : ℂ)) *
            Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ) * (t : ℂ))) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (s : ℂ) * (ω : ℂ) * (r : ℂ))
            (-Complex.I * (s : ℂ) * (ω : ℂ)) t :=
          ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (s : ℂ) * (ω : ℂ))).congr_deriv
            (mul_one _)
        exact hlin.cexp.congr_deriv (mul_comm _ _)
      have hlin2 : HasDerivAt (fun r : ℝ ↦ deriv ψt r + Complex.I * (s : ℂ) * (ω : ℂ) * ψt r)
          (-((ω : ℂ) ^ 2) * ψt t + Complex.I * (s : ℂ) * (ω : ℂ) * deriv ψt t) t :=
        (hd2 t).add ((hd1 t).const_mul (Complex.I * (s : ℂ) * (ω : ℂ)))
      refine (hexp.mul hlin2).congr_deriv ?_
      have hs_c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      ring_nf
      rw [Complex.I_sq, hs_c]
      ring
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun r ↦ (hgd r).differentiableAt) (fun r ↦ (hgd r).deriv) t 0
    have hshift : g (2 * Real.pi) =
        Complex.exp (2 * Real.pi * ((a - s * ω : ℝ) : ℂ) * Complex.I) * g 0 := by
      have hp0 : ψt (2 * Real.pi) =
          Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) * ψt 0 := by
        have hψper : ψ (2 * Real.pi) = ψ 0 := by simpa using heig.1 0
        simp only [ψt, gaugeTransform_apply, hψper, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, one_mul]
        have hc : Complex.I * (a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            2 * Real.pi * (a : ℂ) * Complex.I := by push_cast; ring
        rw [hc]
      have hp1 : deriv ψt (2 * Real.pi) =
          Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) * deriv ψt 0 := by
        rw [(hasDerivAt_gaugeTransform a (heig.2.1 (2 * Real.pi))).deriv,
          (hasDerivAt_gaugeTransform a (heig.2.1 0)).deriv]
        have hper_cov : covDeriv a ψ (2 * Real.pi) = covDeriv a ψ 0 := by
          have h2 : (2 * Real.pi : ℝ) = 0 + 2 * Real.pi := by ring
          rw [h2]
          simp only [covDeriv_apply, heig.1 0]
          have hfun : (fun t : ℝ ↦ ψ (t + 2 * Real.pi)) = ψ := funext heig.1
          have hd_per : deriv ψ (0 + 2 * Real.pi) = deriv ψ 0 := by
            rw [← deriv_comp_add_const ψ (2 * Real.pi) 0, hfun]
          rw [hd_per]
        rw [hper_cov]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
        have hc : Complex.I * (a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            2 * Real.pi * (a : ℂ) * Complex.I := by push_cast; ring
        rw [hc]
      dsimp only [g]
      rw [hp0, hp1]
      have hexp_eq : Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) =
          Complex.exp (2 * Real.pi * ((a - s * ω : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ) * ((0 : ℝ) : ℂ)) := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (deriv ψt 0 + Complex.I * (s : ℂ) * (ω : ℂ) * ψt 0) * hexp_eq
    have hg0 : g 0 = 0 := by
      have h1 := hg_const (2 * Real.pi)
      rw [hshift] at h1
      have hmul : (Complex.exp (2 * Real.pi * ((a - s * ω : ℝ) : ℂ) * Complex.I) - 1) * g 0 = 0 :=
        by linear_combination h1
      refine (mul_eq_zero.mp hmul).resolve_left fun hexp1 ↦ ?_
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hexp1)
      have hI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hak : ((a - s * ω : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ hI (by
        calc ((a - s * ω : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * ((a - s * ω : ℝ) : ℂ) * Complex.I := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk)
      have hak_r : a - s * ω = (k : ℝ) := Complex.ofReal_injective (by simpa using hak)
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · exact ha ⟨2 * k + (n : ℤ), by push_cast; dsimp [ω] at hak_r; linarith⟩
      · exact ha ⟨2 * k - (n : ℤ), by push_cast; dsimp [ω] at hak_r; linarith⟩
    intro θ
    have hgθ : g θ = 0 := (hg_const θ).trans hg0
    exact (mul_eq_zero.mp hgθ).resolve_left (Complex.exp_ne_zero _)
  have hψ_zero : ∀ θ : ℝ, ψ θ = 0 := by
    intro θ
    have hp := hmode_zero 1 (by norm_num) θ
    have hm := hmode_zero (-1) (by norm_num) θ
    have hdiff : (2 * Complex.I * (ω : ℂ)) * ψt θ = 0 := by
      push_cast at hp hm
      linear_combination hp - hm
    have h2Iω : 2 * Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hω_ne
    have hψt0 : ψt θ = 0 := (mul_eq_zero.mp hdiff).resolve_left h2Iω
    dsimp only [ψt, gaugeTransform_apply] at hψt0
    exact (mul_eq_zero.mp hψt0).resolve_left (Complex.exp_ne_zero _)
  have hint0 : ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 0 := by
    simp [hψ_zero]
  linarith

/-- **Eigenstate Continued-Fraction Convergence & Super-Exponential Moment Decay**:
for any normalized circle eigenstate `ψ` of `cosinePotential lam` with `lam ≠ 0`,
`(cosineContFract lam E).convs` converges to `fourierMoment ψ 1` and `‖fourierMoment ψ n‖ / r^n`
tends to `0` for every `r > 0`. -/
theorem tendsto_cosineContFract_fourierMoment_one {lam a E : ℝ} (hlam : lam ≠ 0) {ψ : ℝ → ℂ}
    (hψ : IsNormalizedCircleEigenstate (cosinePotential lam) a E ψ) :
    Tendsto (cosineContFract (lam : ℂ) (E : ℂ)).convs atTop (𝓝 (fourierMoment ψ 1)) ∧
      ∀ {r : ℝ}, 0 < r → Tendsto (fun n : ℕ ↦ ‖fourierMoment ψ n‖ / r ^ n) atTop (𝓝 0) := by
  rw [isNormalizedCircleEigenstate_iff] at hψ
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hrec := cosinePotential_moment_recurrence hψ.1
  have ht0 : fourierMoment ψ 0 = 1 := fourierMoment_zero_eq_one hψ.2
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖fourierMoment ψ (n : ℤ)‖ ≤ C :=
    ⟨1, fun n ↦ norm_fourierMoment_le_one hψ.2 (n : ℤ)⟩
  have hconv := tendsto_cosineContFract_of_bdd_cosineMomentRec hlam_c hrec
    (by rw [ht0]; exact one_ne_zero) hbdd
  rw [ht0, div_one] at hconv
  exact ⟨hconv, fun hr ↦ superexp_decay_of_bdd_cosineMomentRec hlam_c hrec hbdd hr⟩

/-- Away from half-integer holonomy (`¬ ∃ m : ℤ, 2 * a = m`), continued-fraction convergence to
`fourierMoment ψ 1` and super-exponential moment decay hold unconditionally for all `lam : ℝ`
(including the free-particle point `lam = 0`). -/
theorem tendsto_cosineContFract_fourierMoment_one_of_not_half_int {lam a E : ℝ}
    (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsNormalizedCircleEigenstate (cosinePotential lam) a E ψ) :
    Tendsto (cosineContFract (lam : ℂ) (E : ℂ)).convs atTop (𝓝 (fourierMoment ψ 1)) ∧
      ∀ {r : ℝ}, 0 < r → Tendsto (fun n : ℕ ↦ ‖fourierMoment ψ n‖ / r ^ n) atTop (𝓝 0) := by
  rcases ne_or_eq lam 0 with hlam | rfl
  · exact tendsto_cosineContFract_fourierMoment_one hlam hψ
  · have hnr := free_eigenstate_nonresonant ha hψ
    have hrec := cosinePotential_moment_recurrence (isNormalizedCircleEigenstate_iff.mp hψ).1
    have htm_zero : ∀ n : ℕ, 1 ≤ n → fourierMoment ψ (n : ℤ) = 0 := by
      intro n hn
      have h0 := isCosineMomentRec_iff.mp hrec (n : ℤ)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      have hcoef : 2 * ((n : ℤ) : ℂ) * (E : ℂ) - ((n : ℤ) : ℂ) ^ 3 / 4 ≠ 0 := by
        intro hc
        apply hnr n hn
        have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hc
        exact mul_left_cancel₀ hn_c (by linear_combination -4 * hc)
      exact (mul_eq_zero.mp h0).resolve_left hcoef
    have ht1 : fourierMoment ψ 1 = 0 := htm_zero 1 le_rfl
    refine ⟨?_, fun {r} _ ↦ ?_⟩
    · rw [ht1, Complex.ofReal_zero]
      have hc : (cosineContFract 0 (E : ℂ)).convs = fun _ ↦ 0 :=
        funext (cosineContFract_zero_convs (E : ℂ))
      rw [hc]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      rw [htm_zero n hn, norm_zero, zero_div]

/-- **Pincherle Converse Theorem for the Cosine Potential**: if `lam ≠ 0` and
`(cosineContFract lam E).convs` converges to `L`, there exists an even sequence `t : ℤ → ℂ`
solving `IsCosineMomentRec lam E t` with `t 0 = 1`, `t 1 = L`, and super-exponential decay
`‖t n‖ / r^n → 0` for all `r > 0`. -/
theorem exists_minimal_cosineMomentRec_of_tendsto {lam E L : ℂ} (hlam : lam ≠ 0)
    (hconv : Tendsto (cosineContFract lam E).convs atTop (𝓝 L)) :
    ∃ t : ℤ → ℂ,
      (∀ m : ℤ, t (-m) = t m) ∧
      IsCosineMomentRec lam E t ∧
      t 0 = 1 ∧
      t 1 = L ∧
      ∀ {r : ℝ}, 0 < r → Tendsto (fun n : ℕ ↦ ‖t (n : ℤ)‖ / r ^ n) atTop (𝓝 0) := by
  obtain ⟨M₀, hdom⟩ := exists_diag_dom_cosineCF lam E
  set a := cosineCFNum lam
  set b := cosineCFDen E
  set y := GenContFract.pincherleSol a b L
  have hconv' : Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract ℂ).convs atTop (𝓝 L) := by
    simpa [cosineContFract_def, a, b] using hconv
  have hmin := (GenContFract.minimal_of_tendsto_convs_diag_dom hdom
    (cosineCFNum_ne_zero hlam) hconv').2
  let tNat : ℕ → ℂ
    | 0 => 1
    | r + 1 => y ((r : ℤ) - 1) / cosineScaleProd lam r
  let t : ℤ → ℂ := fun m ↦ tNat m.natAbs
  have heven : ∀ m : ℤ, t (-m) = t m := fun m ↦ by simp [t]
  have ht_nat : ∀ n : ℕ, t (n : ℤ) = tNat n := fun n ↦ by simp [t]
  have ht0 : t 0 = 1 := rfl
  have ht1 : t 1 = L := by
    change y (((0 : ℕ) : ℤ) - 1) / cosineScaleProd lam 0 = L
    have hy_m1 : y (-1) = L := GenContFract.pincherleSol_neg_one a b L
    have hP0 : cosineScaleProd lam 0 = 1 := rfl
    simpa [hP0] using hy_m1
  have hy_rec := (LinearRecurrence.isThreeTermRec_iff a b y).mp
    (GenContFract.isThreeTermRec_pincherleSol a b L)
  have hpos_rec : ∀ n : ℕ, 1 ≤ n →
      (2 * (n : ℂ) * E - (n : ℂ) ^ 3 / 4) * t (n : ℤ) +
        lam * (2 * (n : ℂ) + 1) * t ((n : ℤ) + 1) +
        lam * (2 * (n : ℂ) - 1) * t ((n : ℤ) - 1) = 0 := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rcases r with _ | k
    · have ht2 : t 2 = y 0 / cosineScaleProd lam 1 := ht_nat 2
      have hy0 : y 0 = b 0 * L - a 0 := GenContFract.pincherleSol_zero a b L
      have hP1 : cosineScaleProd lam 1 = 4 * lam * 3 := by
        simp [cosineScaleProd]
      have hP1_ne : (4 * lam * 3 : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hlam)
        (by norm_num)
      norm_num [ht0, ht1]
      rw [ht2, hy0, hP1]
      dsimp only [a, b]
      rw [cosineCFDen_apply, cosineCFNum_zero]
      field_simp [hlam]
      ring
    · have hm : 1 ≤ k + 1 := by omega
      have hys := hy_rec (k + 1) hm
      have hc1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      have hc2 : (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 := by omega
      rw [hc1, hc2] at hys
      have htk1 : t (((k + 1 : ℕ) : ℤ)) * cosineScaleProd lam k = y ((k : ℤ) - 1) := by
        rw [ht_nat (k + 1)]
        exact div_mul_cancel₀ _ (cosineScaleProd_ne_zero hlam k)
      have htk2 : t (((k + 2 : ℕ) : ℤ)) * cosineScaleProd lam (k + 1) = y (k : ℤ) := by
        rw [ht_nat (k + 2)]
        dsimp only [tNat]
        have hc : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rw [hc]
        exact div_mul_cancel₀ _ (cosineScaleProd_ne_zero hlam (k + 1))
      have htk3 : t (((k + 3 : ℕ) : ℤ)) * cosineScaleProd lam (k + 2) =
          y (((k + 1 : ℕ) : ℤ)) := by
        rw [ht_nat (k + 3)]
        dsimp only [tNat]
        have hc : (((k + 2 : ℕ) : ℤ) - 1) = (((k + 1 : ℕ) : ℤ)) := by omega
        rw [hc]
        exact div_mul_cancel₀ _ (cosineScaleProd_ne_zero hlam (k + 2))
      rw [← htk3, ← htk2, ← htk1] at hys
      unfold cosineScaleProd at hys
      rw [Finset.prod_range_succ, Finset.prod_range_succ] at hys
      dsimp only [a, b] at hys
      rw [cosineCFDen_apply, cosineCFNum_succ] at hys
      set P : ℂ := ∏ j ∈ Finset.range k, (4 * lam * (2 * (j : ℂ) + 3))
      have hP_ne : P ≠ 0 := cosineScaleProd_ne_zero hlam k
      have hfac_ne : (4 * lam * (2 * (k : ℂ) + 3)) ≠ 0 := by
        have hodd : (2 * (k : ℂ) + 3) ≠ 0 := by
          have hc : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.ofReal_ne_zero]; positivity
        exact mul_ne_zero (mul_ne_zero (by norm_num) hlam) hodd
      have hmul_ne : -4 * P * (4 * lam * (2 * (k : ℂ) + 3)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hP_ne) hfac_ne
      have hc_a : (((k + 1 + 1 : ℕ) : ℤ) + 1) = (((k + 3 : ℕ) : ℤ)) := by omega
      have hc_m : (((k + 1 + 1 : ℕ) : ℤ)) = (((k + 2 : ℕ) : ℤ)) := by omega
      have hc_s : (((k + 1 + 1 : ℕ) : ℤ) - 1) = (((k + 1 : ℕ) : ℤ)) := by omega
      rw [hc_a, hc_m, hc_s]
      refine mul_left_cancel₀ hmul_ne ?_
      rw [mul_zero]
      push_cast at hys ⊢
      linear_combination -hys
  have ht_rec : IsCosineMomentRec lam E t := by
    rw [isCosineMomentRec_iff]
    intro n
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · obtain ⟨m, hm_pos, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ n = -(m : ℤ) :=
        ⟨(-n).toNat, by omega, by omega⟩
      have hp := hpos_rec m hm_pos
      have he0 : t (-(m : ℤ)) = t (m : ℤ) := heven (m : ℤ)
      have he1 : t (-(m : ℤ) + 1) = t ((m : ℤ) - 1) := by
        have hc : -(m : ℤ) + 1 = -((m : ℤ) - 1) := by omega
        rw [hc, heven]
      have he2 : t (-(m : ℤ) - 1) = t ((m : ℤ) + 1) := by
        have hc : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by omega
        rw [hc, heven]
      rw [he0, he1, he2]
      push_cast
      linear_combination -hp
    · have hm1 : t (-1) = t 1 := heven 1
      norm_num [hm1]
    · obtain ⟨m, hm_pos, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ n = (m : ℤ) :=
        ⟨n.toNat, by omega, by omega⟩
      exact hpos_rec m hm_pos
  have hxb' : ∀ n ≥ max M₀ 1,
      ‖y ((n : ℤ) - 1)‖ ≤ ‖y (((n - 1 : ℕ) : ℤ) - 1)‖ ∧
        (‖b n‖ - 1) * ‖y ((n : ℤ) - 1)‖ ≤ ‖a n‖ * ‖y (((n - 1 : ℕ) : ℤ) - 1)‖ := by
    intro n hn
    have hc : (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 := by omega
    rw [hc]
    exact hmin n hn
  refine ⟨t, heven, ht_rec, ht0, ht1, fun {r} hr ↦ ?_⟩
  exact superexp_decay_moments_of_rescaled hlam
    (x := fun m ↦ y ((m : ℤ) - 1))
    (fun m ↦ ht_nat (m + 1))
    (fun hr' ↦ LinearRecurrence.superexp_decay_of_diag_dom hdom hxb'
      (tendsto_cosineCF_ratio_zero lam E) hr') hr

end CircleSchrodinger

end Papers.arxiv_2610_36031
