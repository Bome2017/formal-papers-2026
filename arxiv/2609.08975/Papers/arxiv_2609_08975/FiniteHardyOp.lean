module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinghuai Wang, "On the Two-Weight Problem
   for One-Sided Maximal Operators in Higher Dimensions", arXiv:2609.08975,
   https://arxiv.org/abs/2609.08975. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08975/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Cylindrical
public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Discrete
public import Mathlib.Algebra.Notation.Support
public import Papers.arxiv_2609_08975.FiniteHardy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Two-Parameter Hardy Operator and Weak-Type Lower Bound

Formalization of the finite two-dimensional Hardy operator $H_N$, the finite-measure weak-$L^p$
integration inequality, the Fubini duality identity, the $(\log N)^{1/p'}$ weak operator norm lower
bound, and existence of near-extremizing nonnegative test functions $g_N$.

## Main declarations

* `Papers.arxiv_2609_08975.hardyOp`, `Papers.arxiv_2609_08975.hardyLpNormNu`,
  `Papers.arxiv_2609_08975.hardyMuMeasure`, `Papers.arxiv_2609_08975.hardyWeakNormMu`,
  `Papers.arxiv_2609_08975.hardyOpWeakNorm`.
* `Papers.arxiv_2609_08975.weak_integration_lemma_ennreal`,
  `Papers.arxiv_2609_08975.weak_integration_lemma`.
* `Papers.arxiv_2609_08975.sum_hardyOp_mul_hardyMu_eq`,
  `Papers.arxiv_2609_08975.hardyOpWeakNorm_lt_top`,
  `Papers.arxiv_2609_08975.hardyOpWeakNorm_lower_bound`,
  `Papers.arxiv_2609_08975.exists_hardyOp_good_test_fun`.

## Source correspondence

Corresponds to the second half of Section 2.2 ("Finite two-parameter Hardy operator") of Dinghuai
Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher Dimensions*
(`arXiv:2609.08975`, `One-side-FF.tex`, lines 589–659):

* : `Papers.arxiv_2609_08975.weak_integration_lemma_ennreal`,
  `Papers.arxiv_2609_08975.weak_integration_lemma`.
* `\eqref{eq:CN-lower}` and `\eqref{eq:gN}`:
  `Papers.arxiv_2609_08975.sum_hardyOp_mul_hardyMu_eq`,
  `Papers.arxiv_2609_08975.hardyOpWeakNorm_lower_bound`,
  `Papers.arxiv_2609_08975.exists_hardyOp_good_test_fun`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_08975

/-! ### 1. Finite Two-Dimensional Hardy Operator and Norms -/

section HardyOperatorAndWeakNorm

/-- Finite two-dimensional Hardy operator `H_N g (i, j) = ∑_{k=i}^N ∑_{l=j}^N g(k, l) ν_{kl}`. -/
noncomputable def hardyOp (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i N, ∑ l ∈ Finset.Icc j N, g (k, l) * hardyNu p N k l

/-- Definitional unfolding of `hardyOp`. -/
theorem hardyOp_def (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) (i j : ℕ) :
    hardyOp p N g i j = ∑ k ∈ Finset.Icc i N, ∑ l ∈ Finset.Icc j N, g (k, l) * hardyNu p N k l :=
  by rfl

/-- Nonnegativity of `hardyOp p N g i j` when `1 < p` and `g` is nonnegative on `hardyGrid N`. -/
theorem hardyOp_nonneg {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ x ∈ hardyGrid N, 0 ≤ g x) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 ≤ hardyOp p N g i j := by
  rw [hardyOp_def]
  refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hk hl
  exact mul_nonneg (hg (k, l) (mem_hardyGrid.2 ⟨by omega, hk.2, by omega, hl.2⟩))
    (hardyNu_nonneg hp N k l)

/-- Pointwise domination `|H_N g (i, j)| ≤ H_N |g| (i, j)` for `1 < p`. -/
theorem abs_hardyOp_le {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) (i j : ℕ) :
    |hardyOp p N g i j| ≤ hardyOp p N (fun x ↦ |g x|) i j := by
  rw [hardyOp_def, hardyOp_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hardyNu_nonneg hp N k l)]

/-- Weighted `ℓ^p(ν)` norm `(∑_{x ∈ hardyGrid N} |g x| ^ p * ν_{x.1, x.2}) ^ (1 / p)`. -/
noncomputable def hardyLpNormNu (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) : ℝ :=
  (∑ x ∈ hardyGrid N, |g x| ^ p * hardyNu p N x.1 x.2) ^ (1 / p)

/-- Definitional unfolding of `hardyLpNormNu`. -/
theorem hardyLpNormNu_def (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    hardyLpNormNu p N g = (∑ x ∈ hardyGrid N, |g x| ^ p * hardyNu p N x.1 x.2) ^ (1 / p) := by
  rfl

/-- Nonnegativity of `hardyLpNormNu p N g` for `1 < p`. -/
theorem hardyLpNormNu_nonneg {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    0 ≤ hardyLpNormNu p N g := by
  rw [hardyLpNormNu_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hardyNu_nonneg hp N x.1 x.2)) _

/-- Weighted counting measure on `{x : ℕ × ℕ // x ∈ hardyGrid N}` with density `hardyMu N`. -/
noncomputable def hardyMuMeasure (N : ℕ) : Measure {x : ℕ × ℕ // x ∈ hardyGrid N} :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (hardyMu N x.1.1 x.1.2)

/-- Definitional unfolding of `hardyMuMeasure`. -/
theorem hardyMuMeasure_def (N : ℕ) :
    hardyMuMeasure N = Measure.count.withDensity fun x ↦ ENNReal.ofReal (hardyMu N x.1.1 x.1.2) :=
  by rfl

/-- Weak-`L^p(μ)` quasinorm of `u : ℕ × ℕ → ℝ` on `hardyGrid N` matching `eLorentzNorm` with
respect to `hardyMuMeasure N`. -/
noncomputable def hardyWeakNormMu (p : ℝ) (N : ℕ) (u : ℕ × ℕ → ℝ) : ℝ≥0∞ :=
  eLorentzNorm (fun x : {x : ℕ × ℕ // x ∈ hardyGrid N} ↦ u x.1)
    (ENNReal.ofReal p) ∞ (hardyMuMeasure N)

/-- Definitional unfolding of `hardyWeakNormMu`. -/
theorem hardyWeakNormMu_def (p : ℝ) (N : ℕ) (u : ℕ × ℕ → ℝ) :
    hardyWeakNormMu p N u =
      eLorentzNorm (fun x : {x : ℕ × ℕ // x ∈ hardyGrid N} ↦ u x.1)
        (ENNReal.ofReal p) ∞ (hardyMuMeasure N) := by rfl

/-- Weak-type `(p, p)` operator quasinorm `‖H_N‖_{ℓ^p(ν) → ℓ^{p,∞}(μ)}`. -/
noncomputable def hardyOpWeakNorm (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨆ (g : ℕ × ℕ → ℝ) (_ : hardyLpNormNu p N g ≠ 0),
    hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) / ENNReal.ofReal (hardyLpNormNu p N g)

/-- Definitional unfolding of `hardyOpWeakNorm`. -/
theorem hardyOpWeakNorm_def (p : ℝ) (N : ℕ) :
    hardyOpWeakNorm p N =
      ⨆ (g : ℕ × ℕ → ℝ) (_ : hardyLpNormNu p N g ≠ 0),
        hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) /
          ENNReal.ofReal (hardyLpNormNu p N g) := by rfl

private lemma hardyMuMeasure_univ {N : ℕ} (hN : 1 ≤ N) :
    hardyMuMeasure N Set.univ = (N : ℝ≥0∞) := by
  classical
  rw [hardyMuMeasure_def, count_withDensity, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hsum : (∑ x : {x : ℕ × ℕ // x ∈ hardyGrid N},
      (ENNReal.ofReal (hardyMu N x.1.1 x.1.2) • Measure.dirac x) Set.univ) =
      ∑ x : {x : ℕ × ℕ // x ∈ hardyGrid N}, ENNReal.ofReal (hardyMu N x.1.1 x.1.2) :=
    Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hardyMu_nonneg N x.1.1 x.1.2),
    Finset.sum_coe_sort (hardyGrid N) (fun x ↦ hardyMu N x.1 x.2),
    sum_hardyMu_eq hN, ENNReal.ofReal_natCast]

/-- Distribution-supremum formula for `hardyWeakNormMu p N u` when `0 < p`. -/
theorem hardyWeakNormMu_eq_iSup {p : ℝ} (hp : 0 < p) (N : ℕ) (u : ℕ × ℕ → ℝ) :
    hardyWeakNormMu p N u =
      ⨆ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t * (∑ x ∈ hardyGrid N with t < |u x|, hardyMu N x.1 x.2) ^ (1 / p)) := by
  classical
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [hardyWeakNormMu_def, hardyMuMeasure_def,
    eLorentzNorm_count_withDensity_finset _ _ Finset.univ (fun _ h ↦ absurd (Finset.mem_univ _) h)
      hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
  have ht0 : 0 < t := ht
  have hfilt : (∑ x ∈ (Finset.univ : Finset {x : ℕ × ℕ // x ∈ hardyGrid N}) with
        ENNReal.ofReal t < ‖u x.1‖ₑ, ENNReal.ofReal (hardyMu N x.1.1 x.1.2)) =
      ENNReal.ofReal (∑ x ∈ hardyGrid N with t < |u x|, hardyMu N x.1 x.2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hardyMu_nonneg N x.1.1 x.1.2)]
    congr 1
    refine Finset.sum_bij (fun (x : {x : ℕ × ℕ // x ∈ hardyGrid N}) _ ↦ x.1)
      (fun (x : {x : ℕ × ℕ // x ∈ hardyGrid N}) hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le] at hx
        exact ⟨x.2, hx.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        refine ⟨⟨x, hx.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le]
        exact hx.2)
      (fun _ _ ↦ rfl)
  rw [hfilt, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2)
    (inv_nonneg.2 hp.le), ← ENNReal.ofReal_mul ht0.le]

/-- Monotonicity of `hardyWeakNormMu p N` under pointwise domination `|u x| ≤ |v x|` on
`hardyGrid N`. -/
theorem hardyWeakNormMu_mono {p : ℝ} (hp : 0 < p) {N : ℕ} {u v : ℕ × ℕ → ℝ}
    (huv : ∀ x ∈ hardyGrid N, |u x| ≤ |v x|) :
    hardyWeakNormMu p N u ≤ hardyWeakNormMu p N v := by
  rw [hardyWeakNormMu_eq_iSup hp, hardyWeakNormMu_eq_iSup hp]
  refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_lt_of_le hx.2 (huv x hx.1)⟩)
        (fun x _ _ ↦ hardyMu_nonneg N x.1 x.2)) (by positivity)) (le_of_lt ht)))

/-- Finiteness of `hardyWeakNormMu p N u` for every `0 < p`, `N : ℕ`, and `u : ℕ × ℕ → ℝ`. -/
theorem hardyWeakNormMu_lt_top {p : ℝ} (hp : 0 < p) (N : ℕ) (u : ℕ × ℕ → ℝ) :
    hardyWeakNormMu p N u < ∞ := by
  let B : ℝ := ∑ x ∈ hardyGrid N, |u x|
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hmu_le : (∑ x ∈ hardyGrid N, hardyMu N x.1 x.2) ≤ (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hardyGrid_def]
    · exact (sum_hardyMu_eq hN).le
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B * (N : ℝ) ^ (1 / p)))
  rw [hardyWeakNormMu_eq_iSup hp]
  refine iSup₂_le fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases htB : B < t
  · have : (hardyGrid N).filter (fun x ↦ t < |u x|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      linarith [Finset.single_le_sum (f := fun y ↦ |u y|) (fun y _ ↦ abs_nonneg _) hx]
    rw [this, Finset.sum_empty, Real.zero_rpow (one_div_pos.2 hp).ne', mul_zero]
    positivity
  · push Not at htB
    exact mul_le_mul htB (Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ ↦ hardyMu_nonneg N x.1 x.2)).trans hmu_le) (by positivity))
      (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2) _) hB

end HardyOperatorAndWeakNorm

/-! ### 2. Weak Integration Lemma, Fubini Identity, and Lower Bound -/

section WeakIntegrationAndLowerBound

private lemma rpow_hardyConj_sub_one_mul {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (hardyConj p - 1) * x = x ^ hardyConj p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (sub_pos.2 (one_lt_hardyConj hp)).ne', zero_mul,
      Real.zero_rpow (hardyConj_pos hp).ne']
  · conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos]
    congr 1
    ring

private lemma rpow_hardyConj_sub_one_rpow {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (hardyConj p - 1)) ^ p = x ^ hardyConj p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (sub_pos.2 (one_lt_hardyConj hp)).ne',
      Real.zero_rpow (zero_lt_one.trans hp).ne', Real.zero_rpow (hardyConj_pos hp).ne']
  · rw [← Real.rpow_mul hx, hardyConj_sub_one_mul hp]

/-- Extended-nonnegative weak-`L^p(μ)` integration bound on `hardyGrid N`:
`ENNReal.ofReal (∑_{x ∈ hardyGrid N} u x * μ_x) ≤ ENNReal.ofReal p' * ‖u‖_{ℓ^{p,∞}} * N^{1/p'}`. -/
theorem weak_integration_lemma_ennreal {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ × ℕ → ℝ} (hu : ∀ x ∈ hardyGrid N, 0 ≤ u x) :
    ENNReal.ofReal (∑ x ∈ hardyGrid N, u x * hardyMu N x.1 x.2) ≤
      ENNReal.ofReal (hardyConj p) * hardyWeakNormMu p N u *
        ENNReal.ofReal ((N : ℝ) ^ (1 / hardyConj p)) := by
  let α := {x : ℕ × ℕ // x ∈ hardyGrid N}
  let U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u x.1)
  have hlint := lintegral_le_of_eLorentzNorm_top_right (hardyMuMeasure_univ hN).le
    (ENNReal.natCast_ne_top N) hp (measurable_of_countable U)
  have hLHS : (∫⁻ x, U x ∂(hardyMuMeasure N)) =
      ENNReal.ofReal (∑ x ∈ hardyGrid N, u x * hardyMu N x.1 x.2) := by
    rw [hardyMuMeasure_def, count_withDensity, lintegral_sum_measure, tsum_fintype]
    have htsum : (∑ x : α, ∫⁻ y, U y ∂(ENNReal.ofReal (hardyMu N x.1.1 x.1.2) • Measure.dirac x)) =
        ∑ x : α, ENNReal.ofReal (u x.1 * hardyMu N x.1.1 x.1.2) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
          ← ENNReal.ofReal_mul (hu x.1 x.2)]
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (hu x.1 x.2)
      (hardyMu_nonneg N x.1.1 x.1.2)),
      Finset.sum_coe_sort (hardyGrid N) (fun x ↦ u x * hardyMu N x.1 x.2)]
  have henorm : (fun x : α ↦ ‖U x‖ₑ) = fun x : α ↦ ‖u x.1‖ₑ :=
    funext fun x ↦ by simp [U, Real.eNorm_of_nonneg (hu x.1 x.2)]
  have hNorm : eLorentzNorm U (ENNReal.ofReal p) ∞ (hardyMuMeasure N) = hardyWeakNormMu p N u := by
    rw [hardyWeakNormMu_def, eLorentzNorm_def, eLorentzNorm_def, henorm]
  have hPow : (N : ℝ≥0∞) ^ ((p - 1) / p) = ENNReal.ofReal ((N : ℝ) ^ (1 / hardyConj p)) := by
    rw [← ENNReal.ofReal_natCast N, sub_one_div_eq_inv_hardyConj hp,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (one_div_pos.2 (hardyConj_pos hp)).le]
  rwa [hLHS, hNorm, hPow, ← hardyConj_def] at hlint

/-- Finite-measure weak-`L^p(μ)` integration inequality on `hardyGrid N`:
`∑_{x ∈ hardyGrid N} u x * μ_x ≤ p' * ‖u‖_{ℓ^{p,∞}(μ)}.toReal * N^{1/p'}`. -/
theorem weak_integration_lemma {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ × ℕ → ℝ} (hu : ∀ x ∈ hardyGrid N, 0 ≤ u x) :
    ∑ x ∈ hardyGrid N, u x * hardyMu N x.1 x.2 ≤
      hardyConj p * (hardyWeakNormMu p N u).toReal * (N : ℝ) ^ (1 / hardyConj p) := by
  have hW_top : hardyWeakNormMu p N u ≠ ∞ :=
    (hardyWeakNormMu_lt_top (zero_lt_one.trans hp) N u).ne
  have h_enn := weak_integration_lemma_ennreal hp hN hu
  have hrhs_nn : 0 ≤ hardyConj p * (hardyWeakNormMu p N u).toReal * (N : ℝ) ^ (1 / hardyConj p) :=
    mul_nonneg (mul_nonneg (hardyConj_pos hp).le ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  rw [← ENNReal.ofReal_toReal hW_top, ← ENNReal.ofReal_mul (hardyConj_pos hp).le,
    ← ENNReal.ofReal_mul (mul_nonneg (hardyConj_pos hp).le ENNReal.toReal_nonneg)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 h_enn

private lemma sum_Icc_Icc_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc i N, F i k) =
      ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 k, F i k := by
  have h1 : ∀ i ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc i N, F i k) =
      ∑ k ∈ Finset.Icc 1 N, (if i ≤ k then F i k else 0) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  have h2 : ∀ k ∈ Finset.Icc 1 N, (∑ i ∈ Finset.Icc 1 k, F i k) =
      ∑ i ∈ Finset.Icc 1 N, (if i ≤ k then F i k else 0) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Fubini identity `∑_{x ∈ hardyGrid N} H_N g(x) μ_x = ∑_{y ∈ hardyGrid N} g(y) A_y ν_y`. -/
theorem sum_hardyOp_mul_hardyMu_eq (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ x ∈ hardyGrid N, hardyOp p N g x.1 x.2 * hardyMu N x.1 x.2 =
      ∑ y ∈ hardyGrid N, g y * hardyA N y.1 y.2 * hardyNu p N y.1 y.2 := by
  simp only [hardyGrid_def, Finset.sum_product, hardyOp_def, hardyA_def, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, sum_Icc_Icc_swap N fun i k ↦
    ∑ j ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc j N, g (k, l) * hardyNu p N k l * hardyMu N i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, sum_Icc_Icc_swap N fun j l ↦
    ∑ i ∈ Finset.Icc 1 k, g (k, l) * hardyNu p N k l * hardyMu N i j]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hardyWeakNormMu_hardyOp_le {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) ≤
      ENNReal.ofReal
        ((∑ y ∈ hardyGrid N, hardyNu p N y.1 y.2 ^ (1 - 1 / p)) * (N : ℝ) ^ (1 / p)) *
        ENNReal.ofReal (hardyLpNormNu p N g) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let E : ℝ := hardyLpNormNu p N g
  have hE : 0 ≤ E := hardyLpNormNu_nonneg hp N g
  have hEp : E ^ p = ∑ x ∈ hardyGrid N, |g x| ^ p * hardyNu p N x.1 x.2 := by
    dsimp [E]
    rw [hardyLpNormNu_def, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hardyNu_nonneg hp N x.1 x.2)) hp0.ne']
  have hpoint : ∀ x ∈ hardyGrid N,
      |hardyOp p N g x.1 x.2| ≤ (∑ y ∈ hardyGrid N, hardyNu p N y.1 y.2 ^ (1 - 1 / p)) * E := by
    intro x hx
    rw [mem_hardyGrid] at hx
    have habs : |hardyOp p N g x.1 x.2| ≤ ∑ y ∈ hardyGrid N, |g y| * hardyNu p N y.1 y.2 := by
      refine (abs_hardyOp_le hp N g x.1 x.2).trans ?_
      rw [hardyOp_def, hardyGrid_def, Finset.sum_product]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hx.1 le_rfl)
        (fun k _ _ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _)
          (hardyNu_nonneg hp N k l))).trans (Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hx.2.2.1 le_rfl)
          (fun l _ _ ↦ mul_nonneg (abs_nonneg _) (hardyNu_nonneg hp N k l)))
    have hterm : ∀ y ∈ hardyGrid N,
        |g y| * hardyNu p N y.1 y.2 ≤ hardyNu p N y.1 y.2 ^ (1 - 1 / p) * E := fun y hy ↦ by
      rcases eq_or_lt_of_le (hardyNu_nonneg hp N y.1 y.2) with hnu0 | hnu_pos
      · rw [← hnu0, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg le_rfl _) hE
      · have hle_Ep : |g y| ^ p * hardyNu p N y.1 y.2 ≤ E ^ p :=
          (Finset.single_le_sum (f := fun z ↦ |g z| ^ p * hardyNu p N z.1 z.2)
            (fun z _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hardyNu_nonneg hp N z.1 z.2))
            hy).trans_eq hEp.symm
        have hgy : |g y| ≤ E / hardyNu p N y.1 y.2 ^ (1 / p) := by
          have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p)
            ((le_div_iff₀ hnu_pos).2 hle_Ep) (one_div_pos.2 hp0).le
          rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
            Real.div_rpow (Real.rpow_nonneg hE p) hnu_pos.le, ← Real.rpow_mul hE,
            mul_one_div_cancel hp0.ne', Real.rpow_one] at h
        calc |g y| * hardyNu p N y.1 y.2
            ≤ (E / hardyNu p N y.1 y.2 ^ (1 / p)) * hardyNu p N y.1 y.2 := by gcongr
          _ = hardyNu p N y.1 y.2 ^ (1 - 1 / p) * E := by
                rw [Real.rpow_sub hnu_pos, Real.rpow_one]
                ring
    exact habs.trans ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm)
  let M : ℝ := ∑ y ∈ hardyGrid N, hardyNu p N y.1 y.2 ^ (1 - 1 / p)
  have hM : 0 ≤ M := Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hardyNu_nonneg hp N y.1 y.2) _
  have hmu_le : (∑ x ∈ hardyGrid N, hardyMu N x.1 x.2) ≤ (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hardyGrid_def]
    · exact (sum_hardyMu_eq hN).le
  refine (hardyWeakNormMu_mono hp0 fun x hx ↦ (hpoint x hx).trans (le_abs_self _)).trans ?_
  rw [hardyWeakNormMu_eq_iSup hp0,
    ← ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
  refine iSup₂_le fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases htME : M * E < t
  · have : (hardyGrid N).filter (fun _ ↦ t < |M * E|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _
      rw [abs_of_nonneg (mul_nonneg hM hE)]
      exact htME.not_gt
    rw [this, Finset.sum_empty, Real.zero_rpow (one_div_pos.2 hp0).ne', mul_zero]
    positivity
  · push Not at htME
    calc t * (∑ x ∈ hardyGrid N with t < |M * E|, hardyMu N x.1 x.2) ^ (1 / p)
        ≤ (M * E) * (N : ℝ) ^ (1 / p) := mul_le_mul htME (Real.rpow_le_rpow
            (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ ↦ hardyMu_nonneg N x.1 x.2)).trans hmu_le)
            (by positivity))
            (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hardyMu_nonneg N x.1 x.2) _)
            (mul_nonneg hM hE)
      _ = M * (N : ℝ) ^ (1 / p) * E := by ring

/-- Finiteness of `hardyOpWeakNorm p N` for `1 < p` and any `N : ℕ`. -/
theorem hardyOpWeakNorm_lt_top {p : ℝ} (hp : 1 < p) (N : ℕ) : hardyOpWeakNorm p N < ∞ := by
  let M : ℝ := ∑ y ∈ hardyGrid N, hardyNu p N y.1 y.2 ^ (1 - 1 / p)
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M * (N : ℝ) ^ (1 / p)))
  rw [hardyOpWeakNorm_def]
  exact iSup₂_le fun g _ ↦ ENNReal.div_le_of_le_mul (hardyWeakNormMu_hardyOp_le hp N g)

/-- Weak operator norm lower bound `c_p * (log N) ^ (1 / p') ≤ hardyOpWeakNorm p N` (and
finiteness) for `1 < p` and `8 ≤ N`. -/
theorem hardyOpWeakNorm_lower_bound {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 8 ≤ N →
      ENNReal.ofReal (c * (Real.log N) ^ (1 / hardyConj p)) ≤ hardyOpWeakNorm p N ∧
      hardyOpWeakNorm p N < ∞ := by
  obtain ⟨c₁, _, hc₁, _, hgrowth⟩ := sum_hardyGrid_hardyA_rpow_mul_hardyNu_bounds hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  have hq : 0 < hardyConj p - 1 := sub_pos.2 (one_lt_hardyConj hp)
  let c : ℝ := c₁ ^ (1 / hardyConj p) / hardyConj p
  refine ⟨c, by positivity, fun N hN ↦ ⟨?_, hardyOpWeakNorm_lt_top hp N⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN1
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_le hN)
  let g : ℕ × ℕ → ℝ := fun x ↦ hardyA N x.1 x.2 ^ (hardyConj p - 1)
  have hg_nn : ∀ x ∈ hardyGrid N, 0 ≤ g x := fun x _ ↦ Real.rpow_nonneg (hardyA_nonneg N x.1 x.2) _
  let S : ℝ := ∑ x ∈ hardyGrid N, hardyA N x.1 x.2 ^ hardyConj p * hardyNu p N x.1 x.2
  have hS_lower : c₁ * (N : ℝ) * Real.log N ≤ S := (hgrowth N hN).1
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_lower
  have hLp_eq : hardyLpNormNu p N g = S ^ (1 / p) := by
    rw [hardyLpNormNu_def]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [abs_of_nonneg (hg_nn x hx)]
      dsimp [g]
      rw [rpow_hardyConj_sub_one_rpow hp (hardyA_nonneg N x.1 x.2)]
  have hLp_pos : 0 < hardyLpNormNu p N g := hLp_eq ▸ Real.rpow_pos_of_pos hS_pos _
  have hFubini : (∑ x ∈ hardyGrid N, hardyOp p N g x.1 x.2 * hardyMu N x.1 x.2) = S := by
    rw [sum_hardyOp_mul_hardyMu_eq]
    exact Finset.sum_congr rfl fun x _ ↦ by
      dsimp [g]
      rw [rpow_hardyConj_sub_one_mul hp (hardyA_nonneg N x.1 x.2)]
  have hOp_nonneg : ∀ x ∈ hardyGrid N, 0 ≤ hardyOp p N g x.1 x.2 := fun x hx ↦ by
    rw [mem_hardyGrid] at hx
    exact hardyOp_nonneg hp hg_nn hx.1 hx.2.2.1
  have hweak_int := weak_integration_lemma hp hN1 hOp_nonneg
  rw [hFubini] at hweak_int
  have hOp_norm_le : (hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2)).toReal ≤
      (hardyOpWeakNorm p N).toReal * hardyLpNormNu p N g := by
    have hmul_le : hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) ≤
        hardyOpWeakNorm p N * ENNReal.ofReal (hardyLpNormNu p N g) :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hLp_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).1 (by
        rw [hardyOpWeakNorm_def]
        exact le_iSup₂_of_le g hLp_pos.ne' le_rfl)
    rw [← ENNReal.ofReal_toReal (hardyOpWeakNorm_lt_top hp N).ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmul_le
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg hLp_pos.le) hmul_le
  have hS_le : S ≤ hardyConj p * ((hardyOpWeakNorm p N).toReal * S ^ (1 / p)) *
      (N : ℝ) ^ (1 / hardyConj p) := by
    calc S ≤ hardyConj p * (hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2)).toReal *
              (N : ℝ) ^ (1 / hardyConj p) := hweak_int
      _ = (hardyConj p * (N : ℝ) ^ (1 / hardyConj p)) *
              (hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2)).toReal := by ring
      _ ≤ (hardyConj p * (N : ℝ) ^ (1 / hardyConj p)) *
              ((hardyOpWeakNorm p N).toReal * hardyLpNormNu p N g) :=
            mul_le_mul_of_nonneg_left hOp_norm_le (by positivity)
      _ = hardyConj p * ((hardyOpWeakNorm p N).toReal * S ^ (1 / p)) *
              (N : ℝ) ^ (1 / hardyConj p) := by rw [hLp_eq]; ring
  have hS_inv_p' : S ^ (1 / hardyConj p) ≤ hardyConj p * (hardyOpWeakNorm p N).toReal *
      (N : ℝ) ^ (1 / hardyConj p) := by
    have hexp : 1 - 1 / p = 1 / hardyConj p := by linarith [one_div_add_one_div_hardyConj hp]
    have hSp_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
    conv_lhs => rw [← hexp]
    rw [Real.rpow_sub hS_pos, Real.rpow_one, div_le_iff₀ hSp_pos]
    linarith
  have hlower_pow : c₁ ^ (1 / hardyConj p) * (N : ℝ) ^ (1 / hardyConj p) *
      (Real.log N) ^ (1 / hardyConj p) ≤ S ^ (1 / hardyConj p) := by
    have h := Real.rpow_le_rpow (by positivity) hS_lower (by positivity : 0 ≤ 1 / hardyConj p)
    rwa [Real.mul_rpow (by positivity) hlog_pos.le, Real.mul_rpow hc₁.le hN_pos.le] at h
  have hc_real : c * (Real.log N) ^ (1 / hardyConj p) ≤ (hardyOpWeakNorm p N).toReal := by
    have h2 := (div_le_iff₀' (by positivity : 0 < hardyConj p * (N : ℝ) ^ (1 / hardyConj p))).2
      (by linarith : c₁ ^ (1 / hardyConj p) * (N : ℝ) ^ (1 / hardyConj p) *
        (Real.log N) ^ (1 / hardyConj p) ≤ (hardyConj p * (N : ℝ) ^ (1 / hardyConj p)) *
        (hardyOpWeakNorm p N).toReal)
    have hNp_ne : (N : ℝ) ^ (1 / hardyConj p) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have heq_c : (c₁ ^ (1 / hardyConj p) * (N : ℝ) ^ (1 / hardyConj p) *
        (Real.log N) ^ (1 / hardyConj p)) / (hardyConj p * (N : ℝ) ^ (1 / hardyConj p)) =
        c * (Real.log N) ^ (1 / hardyConj p) := by dsimp [c]; field_simp
    rwa [heq_c] at h2
  calc ENNReal.ofReal (c * (Real.log N) ^ (1 / hardyConj p))
      ≤ ENNReal.ofReal ((hardyOpWeakNorm p N).toReal) := ENNReal.ofReal_le_ofReal hc_real
    _ = hardyOpWeakNorm p N := ENNReal.ofReal_toReal (hardyOpWeakNorm_lt_top hp N).ne

/-- Existence of a nonnegative grid-supported test function `g` nearly attaining `hardyOpWeakNorm`:
`ENNReal.ofReal ((1 / 2) * ‖g‖_{ℓ^p(ν)}) * C_N ≤ ‖H_N g‖_{ℓ^{p,∞}(μ)}`. -/
theorem exists_hardyOp_good_test_fun {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 8 ≤ N) :
    ∃ g : ℕ × ℕ → ℝ,
      Function.support g ⊆ (hardyGrid N : Set (ℕ × ℕ)) ∧
      (∀ x, 0 ≤ g x) ∧
      0 < hardyLpNormNu p N g ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) * hardyOpWeakNorm p N ≤
        hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hCN_lt : hardyOpWeakNorm p N < ∞ := hardyOpWeakNorm_lt_top hp N
  have hCN_pos : 0 < hardyOpWeakNorm p N := by
    obtain ⟨c, hc, hbound⟩ := hardyOpWeakNorm_lower_bound hp
    have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_le hN)
    exact (ENNReal.ofReal_pos.2 (by positivity : 0 < c * (Real.log N) ^ (1 / hardyConj p))).trans_le
      (hbound N hN).1
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) * hardyOpWeakNorm p N < hardyOpWeakNorm p N := by
    have hC_pos : 0 < (hardyOpWeakNorm p N).toReal := ENNReal.toReal_pos hCN_pos.ne' hCN_lt.ne
    have hC_eq : hardyOpWeakNorm p N = ENNReal.ofReal (hardyOpWeakNorm p N).toReal :=
      (ENNReal.ofReal_toReal hCN_lt.ne).symm
    rw [hC_eq, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).2 (by linarith)
  have hex : ∃ g₀ : ℕ × ℕ → ℝ, ∃ _ : hardyLpNormNu p N g₀ ≠ 0,
      ENNReal.ofReal (1 / 2 : ℝ) * hardyOpWeakNorm p N <
        hardyWeakNormMu p N (fun x ↦ hardyOp p N g₀ x.1 x.2) /
          ENNReal.ofReal (hardyLpNormNu p N g₀) := by
    simpa only [hardyOpWeakNorm_def, lt_iSup_iff] using hhalf_lt
  obtain ⟨g₀, hg₀_ne, hlt⟩ := hex
  let g : ℕ × ℕ → ℝ := fun x ↦ if x ∈ hardyGrid N then |g₀ x| else 0
  have hg_supp : Function.support g ⊆ (hardyGrid N : Set (ℕ × ℕ)) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hx_not
    exact hx (ite_eq_right hx_not)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    split_ifs
    exacts [abs_nonneg _, le_rfl]
  have hg_norm : hardyLpNormNu p N g = hardyLpNormNu p N g₀ := by
    rw [hardyLpNormNu_def, hardyLpNormNu_def]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by
      dsimp [g]
      rw [ite_eq_left hx, abs_abs]
  have hg_pos : 0 < hardyLpNormNu p N g :=
    hg_norm ▸ lt_of_le_of_ne (hardyLpNormNu_nonneg hp N g₀) hg₀_ne.symm
  have hg₀_pos : 0 < hardyLpNormNu p N g₀ := hg_norm ▸ hg_pos
  have hweak_mono : hardyWeakNormMu p N (fun x ↦ hardyOp p N g₀ x.1 x.2) ≤
      hardyWeakNormMu p N (fun x ↦ hardyOp p N g x.1 x.2) := by
    refine hardyWeakNormMu_mono hp0 fun x hx ↦ (abs_hardyOp_le hp N g₀ x.1 x.2).trans ?_
    rw [mem_hardyGrid] at hx
    rw [abs_of_nonneg (hardyOp_nonneg hp (fun y _ ↦ hg_nn y) hx.1 hx.2.2.1),
      hardyOp_def, hardyOp_def]
    refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hk hl
    dsimp [g]
    rw [ite_eq_left (mem_hardyGrid.2 ⟨by omega, hk.2, by omega, hl.2⟩)]
  have hmul_le : ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) * hardyOpWeakNorm p N ≤
      hardyWeakNormMu p N (fun x ↦ hardyOp p N g₀ x.1 x.2) := by
    have h1 := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hg₀_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hlt.le
    calc ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) * hardyOpWeakNorm p N
        = (ENNReal.ofReal (1 / 2 : ℝ) * hardyOpWeakNorm p N) *
            ENNReal.ofReal (hardyLpNormNu p N g₀) := by
            rw [hg_norm, ENNReal.ofReal_mul (by norm_num)]
            ring
      _ ≤ hardyWeakNormMu p N (fun x ↦ hardyOp p N g₀ x.1 x.2) := h1
  exact ⟨g, hg_supp, hg_nn, hg_pos, hmul_le.trans hweak_mono⟩

end WeakIntegrationAndLowerBound

end Papers.arxiv_2609_08975
