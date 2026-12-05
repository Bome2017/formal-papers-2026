module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2602_00967.ConstPositivityGenerators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Constant-Coefficient Lie Group Logarithm and Infinitely Divisible Generators

This module completes the formalization of Section 6 (Theorem 6.3 and Theorem 6.5, lines 722–768)
of Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to
\mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`),
proved under standard Lean axioms:

1. **Inversion and formal logarithm on $\mathfrak{D}_c$ and $\mathfrak{d}_c$ (Theorem 6.3)**:
   `invConstSeq`, `multiConv_invConstSeq_right`, `multiConv_invConstSeq_left`,
   `inv_mem_constDiffGroupSet`, `logConstSeq`, `expConstSeq_logConstSeq`,
   `logConstSeq_expConstSeq`, `constLogOp`, `constLogOp_mem_constDiffLieAlgSet`,
   `polyExp_constLogOp`, `constLogOp_polyExp`, and `hasSum_constLogOp`.
2. **Convolution-factor moment finiteness and Theorem 6.5**:
   `integrable_euclidMonomialEval_left_of_conv`,
   `integrable_euclidMonomialEval_of_convolutionPower`,
   `mem_constPosGeneratorSet_of_exists_pos_hasInfDivRepresentingMeasure`,
   `mem_constPosGeneratorSet_tfae`, and the pairwise equivalences
   `mem_constPosGeneratorSet_iff_hasInfDivRepresentingMeasure_exp`,
   `mem_constPosGeneratorSet_iff_exists_pos_hasInfDivRepresentingMeasure`,
   `mem_constPosGeneratorSet_iff_forall_pos_hasInfDivRepresentingMeasure`.
3. **Sharpness of constant-coefficient restriction**:
   `rotTwoPiOp` on `MvPolynomial (Fin 1) ℝ` shows that `A ∈ polyExpGenSet 1` with
   `polyExp A _ = 1` (represented by the infinitely divisible measure `Measure.dirac 0`) need not
   satisfy `A ∈ constPosGeneratorSet 1` or `IsPositivitySemigroupGenerator A` when the standing
   assumption `A ∈ constDiffLieAlgSet 1` is dropped.

## Main declarations

* `Papers.arxiv_2602_00967.invConstSeq`,
  `Papers.arxiv_2602_00967.inv_mem_constDiffGroupSet`.
* `Papers.arxiv_2602_00967.logConstSeq`,
  `Papers.arxiv_2602_00967.expConstSeq_logConstSeq`,
  `Papers.arxiv_2602_00967.logConstSeq_expConstSeq`,
  `Papers.arxiv_2602_00967.constLogOp`,
  `Papers.arxiv_2602_00967.polyExp_constLogOp`,
  `Papers.arxiv_2602_00967.constLogOp_polyExp`,
  `Papers.arxiv_2602_00967.hasSum_constLogOp`.
* `Papers.arxiv_2602_00967.integrable_euclidMonomialEval_left_of_conv`,
  `Papers.arxiv_2602_00967.integrable_euclidMonomialEval_of_convolutionPower`.
* `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_tfae`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_hasInfDivRepresentingMeasure_exp`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_exists_pos_hasInfDivRepresentingMeasure`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_forall_pos_hasInfDivRepresentingMeasure`.
* `Papers.arxiv_2602_00967.rotTwoPiOp`,
  `Papers.arxiv_2602_00967.polyExp_rotTwoPiOp_eq_one`,
  `Papers.arxiv_2602_00967.not_isPositivitySemigroupGenerator_rotTwoPiOp`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 722–768):

* Theorem 6.3 (, lines 722–732): `invConstSeq`,
  `inv_mem_constDiffGroupSet`, `logConstSeq`, `expConstSeq_logConstSeq`, `logConstSeq_expConstSeq`,
  `constLogOp`, `polyExp_constLogOp`, `constLogOp_polyExp`, `hasSum_constLogOp`.
* Theorem 6.5 (, lines 755–768):
  `mem_constPosGeneratorSet_tfae` and pairwise equivalences.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### Part 1: Inversion and formal logarithm on $\mathfrak{D}_c$ and $\mathfrak{d}_c$ -/

section InverseAndLogarithm

variable {n : ℕ}

private lemma finsupp_degree_le_of_le' {α β : Fin n →₀ ℕ} (h : α ≤ β) :
    (α.sum fun _ m ↦ m) ≤ (β.sum fun _ m ↦ m) :=
  (Finset.sum_subset (Finsupp.support_mono h)
    fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi).le.trans (Finset.sum_le_sum fun i _ ↦ h i)

private lemma constDiffOp_sum_range (f : ℕ → (Fin n →₀ ℕ) → ℝ) (M : ℕ) :
    constDiffOp (∑ k ∈ Finset.range M, f k) = ∑ k ∈ Finset.range M, constDiffOp (f k) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, constDiffOp_add, ih]

private lemma constDiffOp_sum_Icc (f : ℕ → (Fin n →₀ ℕ) → ℝ) (a b : ℕ) :
    constDiffOp (∑ k ∈ Finset.Icc a b, f k) = ∑ k ∈ Finset.Icc a b, constDiffOp (f k) := by
  induction b with
  | zero =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hIcc : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hIcc]
  | succ b ih =>
    by_cases hab : a ≤ b + 1
    · rw [Finset.sum_Icc_succ_top hab, Finset.sum_Icc_succ_top hab, constDiffOp_add, ih]
    · have hIcc : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty hab
      simp [hIcc]

/-- Coefficient sequence of the formal multiplicative inverse $q^{\star(-1)} =
\sum_{k \ge 0} (\mathbf{1} - q)^{\star k}$ on `Fin n →₀ ℕ`. -/
def invConstSeq (q : (Fin n →₀ ℕ) → ℝ) : (Fin n →₀ ℕ) → ℝ :=
  fun γ ↦ ∑ k ∈ Finset.range ((γ.sum fun _ m ↦ m) + 1), multiConvPow (Pi.single 0 1 - q) k γ

theorem invConstSeq_def (q : (Fin n →₀ ℕ) → ℝ) : invConstSeq q =
    fun γ ↦ ∑ k ∈ Finset.range ((γ.sum fun _ m ↦ m) + 1),
      multiConvPow (Pi.single 0 1 - q) k γ := by rfl

theorem invConstSeq_apply (q : (Fin n →₀ ℕ) → ℝ) (γ : Fin n →₀ ℕ) :
    invConstSeq q γ =
      ∑ k ∈ Finset.range ((γ.sum fun _ m ↦ m) + 1), multiConvPow (Pi.single 0 1 - q) k γ := by
  rfl

@[simp, grind =]
theorem invConstSeq_zero_index (q : (Fin n →₀ ℕ) → ℝ) : invConstSeq q 0 = 1 := by
  simp [invConstSeq_def]

/-- Truncation invariance for `invConstSeq q` whenever $q_0 = 1$: summing up to any `N ≥ |γ|`
yields the same value. -/
theorem invConstSeq_eq_sum_of_le {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1)
    {γ : Fin n →₀ ℕ} {N : ℕ} (hN : (γ.sum fun _ m ↦ m) ≤ N) :
    invConstSeq q γ = ∑ k ∈ Finset.range (N + 1), multiConvPow (Pi.single 0 1 - q) k γ := by
  have hr0 : ((Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) - q) 0 = 0 := by
    rw [Pi.sub_apply, Pi.single_eq_same, hq0, sub_self]
  rw [invConstSeq_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun k _ hk ↦ ?_
  have hlt : (γ.sum fun _ m ↦ m) < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  exact multiConvPow_eq_zero_of_lt hr0 hlt

/-- Right convolution inverse identity $q \star q^{\star(-1)} = \mathbf{1}$ when $q_0 = 1$. -/
theorem multiConv_invConstSeq_right {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1) :
    multiConv q (invConstSeq q) = Pi.single 0 1 := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_single_zero_one]
  refine LinearMap.ext fun p ↦ ?_
  let r : (Fin n →₀ ℕ) → ℝ := Pi.single 0 1 - q
  have hr0 : r 0 = 0 := by simp [r, hq0]
  have hq_eq : constDiffOp q = 1 - constDiffOp r := by
    simp [r, constDiffOp_sub, constDiffOp_single_zero_one]
  let N := p.totalDegree
  have hinv_p : constDiffOp (invConstSeq q) p =
      ∑ k ∈ Finset.range (N + 1), ((constDiffOp r) ^ k) p := by
    simp_rw [constDiffOp_pow, ← LinearMap.sum_apply, ← constDiffOp_sum_range]
    rw [constDiffOp_def, constDiffOp_def, diffSeriesOp_apply_eq_sum, diffSeriesOp_apply_eq_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp hα
    have hdegα : (α.sum fun _ m ↦ m) ≤ N :=
      (finsupp_degree_le_of_le' (Finset.mem_Iic.mp hαβ)).trans (le_totalDegree hβ)
    rw [invConstSeq_eq_sum_of_le hq0 hdegα, Finset.sum_apply]
  change constDiffOp q (constDiffOp (invConstSeq q) p) = p
  have hshift : constDiffOp r (∑ k ∈ Finset.range (N + 1), ((constDiffOp r) ^ k) p) =
      ∑ k ∈ Finset.range (N + 1), ((constDiffOp r) ^ (k + 1)) p := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']; rfl
  rw [hinv_p, hq_eq, LinearMap.sub_apply, one_apply_eq_self, hshift, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ ((constDiffOp r) ^ k) p) (N + 1),
    constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hr0 p (Nat.lt_succ_self N), sub_zero,
    pow_zero, one_apply_eq_self]

/-- Left convolution inverse identity $q^{\star(-1)} \star q = \mathbf{1}$ when $q_0 = 1$. -/
theorem multiConv_invConstSeq_left {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1) :
    multiConv (invConstSeq q) q = Pi.single 0 1 := by
  rw [multiConv_comm, multiConv_invConstSeq_right hq0]

/-- Right operator inverse identity for `constDiffOp q` when $q_0 = 1$. -/
theorem constDiffOp_mul_invConstSeq {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1) :
    constDiffOp q * constDiffOp (invConstSeq q) = 1 := by
  rw [constDiffOp_mul, multiConv_invConstSeq_right hq0, constDiffOp_single_zero_one]

/-- Left operator inverse identity for `constDiffOp q` when $q_0 = 1$. -/
theorem invConstSeq_mul_constDiffOp {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1) :
    constDiffOp (invConstSeq q) * constDiffOp q = 1 := by
  rw [constDiffOp_mul, multiConv_invConstSeq_left hq0, constDiffOp_single_zero_one]

/-- Every operator $T \in \mathfrak{D}_c$ is a unit in `Module.End ℝ (MvPolynomial (Fin n) ℝ)`
and its inverse lies in $\mathfrak{D}_c$. -/
theorem inv_mem_constDiffGroupSet {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT : T ∈ constDiffGroupSet n) :
    IsUnit T ∧ Ring.inverse T ∈ constDiffGroupSet n := by
  rw [mem_constDiffGroupSet_iff] at hT
  rcases hT with ⟨q, hq0, rfl⟩
  let u : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ :=
    ⟨constDiffOp q, constDiffOp (invConstSeq q),
      constDiffOp_mul_invConstSeq hq0, invConstSeq_mul_constDiffOp hq0⟩
  have hunit : IsUnit (constDiffOp q) := ⟨u, rfl⟩
  refine ⟨hunit, ?_⟩
  have hinv_eq : Ring.inverse (constDiffOp q) = constDiffOp (invConstSeq q) := by
    change Ring.inverse (u : Module.End ℝ (MvPolynomial (Fin n) ℝ)) = _
    rw [Ring.inverse_unit]; rfl
  rw [hinv_eq, mem_constDiffGroupSet_iff]
  exact ⟨invConstSeq q, invConstSeq_zero_index q, rfl⟩

/-- Formal logarithm coefficient sequence on `Fin n →₀ ℕ`:
$(\log q)_\gamma = -\sum_{k=1}^{|\gamma|} \frac{1}{k} ((\mathbf{1} - q)^{\star k})_\gamma$. -/
def logConstSeq (q : (Fin n →₀ ℕ) → ℝ) : (Fin n →₀ ℕ) → ℝ :=
  fun γ ↦ - ∑ k ∈ Finset.Icc (1 : ℕ) (γ.sum fun _ m ↦ m),
    (1 / (k : ℝ)) * multiConvPow (Pi.single 0 1 - q) k γ

theorem logConstSeq_def (q : (Fin n →₀ ℕ) → ℝ) : logConstSeq q =
    fun γ ↦ - ∑ k ∈ Finset.Icc (1 : ℕ) (γ.sum fun _ m ↦ m),
      (1 / (k : ℝ)) * multiConvPow (Pi.single 0 1 - q) k γ := by rfl

theorem logConstSeq_apply (q : (Fin n →₀ ℕ) → ℝ) (γ : Fin n →₀ ℕ) :
    logConstSeq q γ =
      - ∑ k ∈ Finset.Icc (1 : ℕ) (γ.sum fun _ m ↦ m),
        (1 / (k : ℝ)) * multiConvPow (Pi.single 0 1 - q) k γ := by rfl

@[simp, grind =]
theorem logConstSeq_zero_index (q : (Fin n →₀ ℕ) → ℝ) : logConstSeq q 0 = 0 := by
  rw [logConstSeq_def]; simp

/-- Truncation invariance for `logConstSeq q` whenever $q_0 = 1$: summing from $1$ to any
`N ≥ |γ|` gives the same value. -/
theorem logConstSeq_eq_sum_of_le {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1)
    {γ : Fin n →₀ ℕ} {N : ℕ} (hN : (γ.sum fun _ m ↦ m) ≤ N) :
    logConstSeq q γ =
      - ∑ k ∈ Finset.Icc (1 : ℕ) N, (1 / (k : ℝ)) * multiConvPow (Pi.single 0 1 - q) k γ := by
  have hr0 : ((Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) - q) 0 = 0 := by
    rw [Pi.sub_apply, Pi.single_eq_same, hq0, sub_self]
  rw [logConstSeq_apply]; congr 1
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hk hnot ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
  rw [multiConvPow_eq_zero_of_lt hr0 (hnot hk.1), mul_zero]

private lemma commute_sum_Icc_pow {B : Type*} [Ring B] [Algebra ℝ B]
    (N : B) (c : ℕ → ℝ) (M m : ℕ) :
    Commute (∑ k ∈ Finset.Icc 1 M, c k • N ^ k) (N ^ m) := by
  change (∑ k ∈ Finset.Icc 1 M, c k • N ^ k) * N ^ m = N ^ m * ∑ k ∈ Finset.Icc 1 M, c k • N ^ k
  simp [Finset.sum_mul, Finset.mul_sum, ← pow_add, add_comm]

private lemma hasDerivAt_exp_logSeries {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (N : B) : ∀ (M : ℕ) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (∑ k ∈ Finset.Icc 1 M, (s ^ k / (k : ℝ)) • N ^ k))
      (NormedSpace.exp (∑ k ∈ Finset.Icc 1 M, (t ^ k / (k : ℝ)) • N ^ k) *
        ∑ k ∈ Finset.Icc 1 M, (t ^ (k - 1)) • N ^ k) t
  | 0, t => by
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, NormedSpace.exp_zero,
      mul_zero]
    exact hasDerivAt_const t (1 : B)
  | M + 1, t => by
    let L : ℕ → ℝ → B := fun m s ↦ ∑ k ∈ Finset.Icc 1 m, (s ^ k / (k : ℝ)) • N ^ k
    let L' : ℕ → ℝ → B := fun m s ↦ ∑ k ∈ Finset.Icc 1 m, (s ^ (k - 1)) • N ^ k
    have ih := hasDerivAt_exp_logSeries N M t
    have hcomm_L : ∀ s : ℝ,
        Commute (L M s) ((s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) := fun s ↦ by
      change (L M s) * ((s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) =
        ((s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) * (L M s)
      have hc := (commute_sum_Icc_pow N (fun k ↦ s ^ k / (k : ℝ)) M (M + 1)).eq
      rw [mul_smul_comm, smul_mul_assoc, hc]
    have hsum_L : ∀ s : ℝ,
        L (M + 1) s = L M s + (s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1) := fun s ↦ by
      dsimp only [L]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
    have hexp_eq : (fun s : ℝ ↦ NormedSpace.exp (L (M + 1) s)) =
        fun s : ℝ ↦ NormedSpace.exp (L M s) *
          NormedSpace.exp ((s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) := funext fun s ↦ by
      rw [hsum_L s]
      refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (hcomm_L s) ?_ ?_ <;>
        simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
    have hpow_div : HasDerivAt (fun s : ℝ ↦ s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) (t ^ M) t := by
      have hp := (hasDerivAt_pow (M + 1) t).div_const ((M + 1 : ℕ) : ℝ)
      refine hp.congr_deriv ?_
      push_cast
      rw [mul_div_cancel_left₀ _ (by positivity)]
    have hterm : HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp ((s ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)))
        (NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) *
          ((t ^ M) • N ^ (M + 1))) t := by
      have he := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (N ^ (M + 1))
        (t ^ (M + 1) / ((M + 1 : ℕ) : ℝ))).scomp t hpow_div
      simpa [Function.comp_def, smul_mul_assoc] using he
    have hprod := ih.mul hterm
    rw [hexp_eq]
    refine hprod.congr_deriv ?_
    have hcomm_exp : Commute (L' M t)
        (NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1))) := by
      have hc : Commute (L' M t) ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) := by
        change (L' M t) * ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) =
          ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) * (L' M t)
        have hc0 := (commute_sum_Icc_pow N (fun k ↦ t ^ (k - 1)) M (M + 1)).eq
        rw [mul_smul_comm, smul_mul_assoc, hc0]
      exact hc.exp_right
    have hexp_t : NormedSpace.exp (L M t) *
          NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) =
        NormedSpace.exp (L (M + 1) t) := by
      rw [hsum_L t]
      refine (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (hcomm_L t) ?_ ?_).symm <;>
        simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
    have hL'_succ : L' M t + t ^ M • N ^ (M + 1) = L' (M + 1) t := by
      dsimp only [L']; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), Nat.succ_sub_one]
    calc (NormedSpace.exp (L M t) * L' M t) *
            NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) +
          NormedSpace.exp (L M t) *
            (NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) *
              (t ^ M • N ^ (M + 1)))
      _ = NormedSpace.exp (L M t) *
            (L' M t * NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1))) +
          NormedSpace.exp (L M t) *
            NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) *
            (t ^ M • N ^ (M + 1)) := by simp only [mul_assoc]
      _ = NormedSpace.exp (L M t) *
            NormedSpace.exp ((t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) • N ^ (M + 1)) *
            (L' M t + t ^ M • N ^ (M + 1)) := by
          rw [hcomm_exp.eq]; simp only [mul_assoc, mul_add]
      _ = NormedSpace.exp (L (M + 1) t) * L' (M + 1) t := by rw [hexp_t, hL'_succ]

private lemma one_sub_eq_exp_neg_logSeries {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {N : B} {D : ℕ} (hN : N ^ (D + 1) = 0) :
    1 - N = NormedSpace.exp (- ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • N ^ k) := by
  let L : ℝ → B := fun s ↦ ∑ k ∈ Finset.Icc 1 D, (s ^ k / (k : ℝ)) • N ^ k
  let L' : ℝ → B := fun s ↦ ∑ k ∈ Finset.Icc 1 D, (s ^ (k - 1)) • N ^ k
  let F : ℝ → B := fun s ↦ (1 - s • N) * NormedSpace.exp (L s)
  have hderiv_zero : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : B) - s • N) (-N) t :=
      ((hasDerivAt_const t (1 : B)).sub ((hasDerivAt_id t).smul_const N)).congr_deriv (by simp)
    have h2 := hasDerivAt_exp_logSeries N D t
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hcomm_N : Commute N (NormedSpace.exp (L t)) := by
      have hc : Commute N (L t) := by
        simpa [pow_one] using (commute_sum_Icc_pow N (fun k ↦ t ^ k / (k : ℝ)) D 1).symm
      exact hc.exp_right
    have hL'_eq : L' t = (∑ j ∈ Finset.range D, (t • N) ^ j) * N := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have hk' := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hk₁' := (Finset.mem_Icc.mp hk₁).1
          have hk₂' := (Finset.mem_Icc.mp hk₂).1
          omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, Finset.mem_range.mp hj⟩,
          Nat.succ_sub_one j⟩)
        (fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          rw [Nat.add_sub_cancel, pow_succ, smul_pow, smul_mul_assoc])
    have hgeom : (1 - t • N) * L' t = N := by
      rw [hL'_eq, ← mul_assoc, sub_mul, one_mul, Finset.mul_sum]
      have hmul_sum : ∑ j ∈ Finset.range D, (t • N) * (t • N) ^ j =
          ∑ j ∈ Finset.range D, (t • N) ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ (pow_succ' (t • N) j).symm
      rw [hmul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun j ↦ (t • N) ^ j) D, pow_zero, sub_mul, one_mul,
        smul_pow, smul_mul_assoc, ← pow_succ, hN, smul_zero, sub_zero]
    calc (-N) * NormedSpace.exp (L t) + (1 - t • N) * (NormedSpace.exp (L t) * L' t)
      _ = -(N * NormedSpace.exp (L t)) + ((1 - t • N) * NormedSpace.exp (L t)) * L' t := by
          rw [neg_mul, mul_assoc]
      _ = -(NormedSpace.exp (L t) * N) + (NormedSpace.exp (L t) * (1 - t • N)) * L' t := by
          rw [hcomm_N.eq, sub_mul, one_mul, smul_mul_assoc, hcomm_N.eq, ← mul_smul_comm]
          nth_rw 2 [← mul_one (NormedSpace.exp (L t))]
          rw [← mul_sub]
      _ = NormedSpace.exp (L t) * (-N + (1 - t • N) * L' t) := by
          rw [mul_assoc, mul_add, mul_neg]
      _ = 0 := by rw [hgeom, neg_add_cancel, mul_zero]
  have hF_const : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv_zero t).differentiableAt) (fun t ↦ (hderiv_zero t).deriv) 1 0
  have hL0 : L 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk1 : (k : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    rw [zero_pow hk1, zero_div, zero_smul]
  have hF0 : F 0 = 1 := by simp [F, hL0, NormedSpace.exp_zero]
  have hF1 : (1 - N) * NormedSpace.exp (L 1) = 1 := by simpa [F, hF0] using hF_const
  have hexp_inv : NormedSpace.exp (L 1) * NormedSpace.exp (-L 1) = 1 := by
    have hadd : NormedSpace.exp (L 1 + -L 1) =
        NormedSpace.exp (L 1) * NormedSpace.exp (-L 1) := by
      refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
        (Commute.neg_right (Commute.refl (L 1))) ?_ ?_ <;>
        simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
    rw [← hadd, add_neg_cancel, NormedSpace.exp_zero]
  calc 1 - N
    _ = (1 - N) * (NormedSpace.exp (L 1) * NormedSpace.exp (-L 1)) := by rw [hexp_inv, mul_one]
    _ = ((1 - N) * NormedSpace.exp (L 1)) * NormedSpace.exp (-L 1) := (mul_assoc _ _ _).symm
    _ = NormedSpace.exp (-L 1) := by rw [hF1, one_mul]
    _ = NormedSpace.exp (- ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • N ^ k) := by simp [L]

private def stageOp (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hAV : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D) :
    MvPolynomialLF.Stage n ℝ D →L[ℝ] MvPolynomialLF.Stage n ℝ D :=
  LinearMap.toContinuousLinearMap
    ((MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D).symm.toLinearMap.comp
      ((A.restrict hAV).comp
        (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D).toLinearMap))

private lemma stageOp_val (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hAV : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D)
    (x : MvPolynomialLF.Stage n ℝ D) :
    ((stageOp A D hAV x).val : MvPolynomial (Fin n) ℝ) =
      A (x.val : MvPolynomial (Fin n) ℝ) := by
  have heq := MvPolynomialLF.Stage.equivRestrictTotalDegree_apply (stageOp A D hAV x)
  conv at heq =>
    lhs
    dsimp only [stageOp, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply, MvPolynomialLF.Stage.equivRestrictTotalDegree_apply]
  exact congrArg Subtype.val heq.symm

private lemma stageOp_pow_val (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (D : ℕ)
    (hAV : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D)
    (x : MvPolynomialLF.Stage n ℝ D) : ∀ k : ℕ,
    (((stageOp A D hAV ^ k) x).val : MvPolynomial (Fin n) ℝ) =
      (A ^ k) (x.val : MvPolynomial (Fin n) ℝ)
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', pow_succ']
      change ((stageOp A D hAV ((stageOp A D hAV ^ k) x)).val : MvPolynomial (Fin n) ℝ) =
        A ((A ^ k) (x.val : MvPolynomial (Fin n) ℝ))
      rw [stageOp_val, stageOp_pow_val A D hAV x k]

private lemma stage_ext_val {D : ℕ} {x y : MvPolynomialLF.Stage n ℝ D}
    (h : (x.val : MvPolynomial (Fin n) ℝ) = (y.val : MvPolynomial (Fin n) ℝ)) : x = y :=
  MvPolynomialLF.Stage.ext (Subtype.ext h)

private lemma stage_neg_val {D : ℕ} (x : MvPolynomialLF.Stage n ℝ D) :
    ((-x).val : MvPolynomial (Fin n) ℝ) = -(x.val : MvPolynomial (Fin n) ℝ) := by
  have h := map_neg (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D) x
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_add_val {D : ℕ} (x y : MvPolynomialLF.Stage n ℝ D) :
    ((x + y).val : MvPolynomial (Fin n) ℝ) =
      (x.val : MvPolynomial (Fin n) ℝ) + (y.val : MvPolynomial (Fin n) ℝ) := by
  have h := map_add (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D) x y
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_sub_val {D : ℕ} (x y : MvPolynomialLF.Stage n ℝ D) :
    ((x - y).val : MvPolynomial (Fin n) ℝ) =
      (x.val : MvPolynomial (Fin n) ℝ) - (y.val : MvPolynomial (Fin n) ℝ) := by
  have h := map_sub (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D) x y
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_smul_val {D : ℕ} (c : ℝ) (x : MvPolynomialLF.Stage n ℝ D) :
    ((c • x).val : MvPolynomial (Fin n) ℝ) = c • (x.val : MvPolynomial (Fin n) ℝ) := by
  have h := map_smul (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D) c x
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact congrArg Subtype.val h

private lemma stage_sum_val {ι : Type*} {D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomialLF.Stage n ℝ D) :
    ((∑ i ∈ s, f i).val : MvPolynomial (Fin n) ℝ) =
      ∑ i ∈ s, ((f i).val : MvPolynomial (Fin n) ℝ) := by
  have h := map_sum (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D) f s
  simp only [MvPolynomialLF.Stage.equivRestrictTotalDegree_apply] at h
  exact (congrArg Subtype.val h).trans (Submodule.coe_sum _ _ _)

private lemma polyExp_eq_normedExp_stageOp (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (hA : A ∈ polyExpGenSet n) (D : ℕ)
    (hAV : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D)
    (x : MvPolynomialLF.Stage n ℝ D) :
    polyExp A hA (x.val : MvPolynomial (Fin n) ℝ) =
      ((NormedSpace.exp (stageOp A D hAV) x).val : MvPolynomial (Fin n) ℝ) := by
  let B := stageOp A D hAV
  let evalX : (MvPolynomialLF.Stage n ℝ D →L[ℝ] MvPolynomialLF.Stage n ℝ D) →L[ℝ]
      MvPolynomialLF n ℝ :=
    (MvPolynomialLF.stageInclCLM n ℝ D).comp
      (ContinuousLinearMap.apply ℝ (MvPolynomialLF.Stage n ℝ D) x)
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map evalX evalX.continuous
  have hseq : (evalX ∘ fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • B ^ k) =
      fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        ((1 / (k.factorial : ℝ)) • (A ^ k) (x.val : MvPolynomial (Fin n) ℝ)) := by
    ext k : 1
    simp only [Function.comp_apply, evalX, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, MvPolynomialLF.stageInclCLM_apply]
    congr 1
    rw [stage_smul_val, stageOp_pow_val, one_div]
  have hlim : evalX (NormedSpace.exp B) =
      MvPolynomialLF.ofMvPolynomial ((NormedSpace.exp B x).val : MvPolynomial (Fin n) ℝ) := by
    simp [evalX]
  rw [hseq, hlim] at hB
  exact MvPolynomialLF.ofMvPolynomial_inj.mp ((hasSum_polyExp A hA x.val.1).unique hB)

/-- Exponential-logarithm inverse identity $\exp(\log q) = q$ for every multi-index sequence $q$
with $q_0 = 1$. -/
theorem expConstSeq_logConstSeq {q : (Fin n →₀ ℕ) → ℝ} (hq0 : q 0 = 1) :
    expConstSeq (logConstSeq q) = q := by
  apply constDiffOp_injective
  rw [← polyExp_constDiffOp_of_zero (logConstSeq_zero_index q)]
  refine LinearMap.ext fun p ↦ ?_
  let D := p.totalDegree
  let r : (Fin n →₀ ℕ) → ℝ := Pi.single 0 1 - q
  have hr0 : r 0 = 0 := by simp [r, hq0]
  have hNV : ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      constDiffOp r f ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D := fun f hf ↦ by
    rw [constDiffOp_def]; exact mapsTo_restrictTotalDegree_diffSeriesOp_C r D f hf
  have hLV : ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D,
      constDiffOp (logConstSeq q) f ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ D := fun f hf ↦ by
    rw [constDiffOp_def]; exact mapsTo_restrictTotalDegree_diffSeriesOp_C (logConstSeq q) D f hf
  let N := stageOp (constDiffOp r) D hNV
  let L_op := stageOp (constDiffOp (logConstSeq q)) D hLV
  have hN_pow : N ^ (D + 1) = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ stage_ext_val ?_
    rw [stageOp_pow_val]
    have hdeg_x : (x.val : MvPolynomial (Fin n) ℝ).totalDegree ≤ D :=
      (MvPolynomial.mem_restrictTotalDegree (Fin n) D _).mp x.val.2
    exact constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hr0 _ (Nat.lt_succ_of_le hdeg_x)
  have hL_eq : L_op = - ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • N ^ k := by
    refine ContinuousLinearMap.ext fun x ↦ stage_ext_val ?_
    let f : MvPolynomial (Fin n) ℝ := x.val
    rw [stageOp_val]
    have hR_val : (((- ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • N ^ k) x).val :
        MvPolynomial (Fin n) ℝ) =
        - ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • ((constDiffOp r ^ k) f) := by
      simp only [neg_apply, sum_apply, smul_apply]
      rw [stage_neg_val, stage_sum_val]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stage_smul_val, stageOp_pow_val]
    rw [hR_val]
    have hsum_op : - ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • ((constDiffOp r ^ k) f) =
        constDiffOp (- ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) • multiConvPow r k) f := by
      simp_rw [constDiffOp_pow, ← LinearMap.smul_apply, ← constDiffOp_smul, ← LinearMap.sum_apply,
        ← LinearMap.neg_apply, ← constDiffOp_sum_Icc, ← constDiffOp_neg]
    rw [hsum_op, constDiffOp_def, constDiffOp_def, diffSeriesOp_apply_eq_sum,
      diffSeriesOp_apply_eq_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp hα
    have hdeg_f : f.totalDegree ≤ D :=
      (MvPolynomial.mem_restrictTotalDegree (Fin n) D _).mp x.val.2
    have hdegα : (α.sum fun _ m ↦ m) ≤ D :=
      (finsupp_degree_le_of_le' (Finset.mem_Iic.mp hαβ)).trans ((le_totalDegree hβ).trans hdeg_f)
    rw [logConstSeq_eq_sum_of_le hq0 hdegα]; dsimp only [f, r]; simp
  let xp : MvPolynomialLF.Stage n ℝ D :=
    (MvPolynomialLF.Stage.equivRestrictTotalDegree n ℝ D).symm
      ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) D p).mpr le_rfl⟩
  have hxp_val : (xp.val : MvPolynomial (Fin n) ℝ) = p := by
    have heq := MvPolynomialLF.Stage.equivRestrictTotalDegree_apply xp
    dsimp only [xp] at heq
    rw [LinearEquiv.apply_symm_apply] at heq
    exact congrArg Subtype.val heq.symm
  rw [← hxp_val, polyExp_eq_normedExp_stageOp (constDiffOp (logConstSeq q)) _ D hLV xp,
    show stageOp (constDiffOp (logConstSeq q)) D hLV = L_op from rfl,
    hL_eq, ← one_sub_eq_exp_neg_logSeries hN_pow, sub_apply, one_apply_eq_self,
    stage_sub_val, stageOp_val, hxp_val]
  have hq_eq : constDiffOp q = 1 - constDiffOp r := by
    simp [r, constDiffOp_sub, constDiffOp_single_zero_one]
  rw [hq_eq, LinearMap.sub_apply, one_apply_eq_self]

/-- Logarithm-exponential inverse identity $\log(\exp d) = d$ for every multi-index sequence $d$
with $d_0 = 0$. -/
theorem logConstSeq_expConstSeq {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0) :
    logConstSeq (expConstSeq d) = d :=
  expConstSeq_injective_of_zero (logConstSeq_zero_index _) hd0
    (expConstSeq_logConstSeq (expConstSeq_zero_index d))

/-- The formal operator logarithm $\log T = -\sum_{k=1}^\infty \frac{1}{k} (\mathbf{1} - T)^k$
on `Module.End ℝ (MvPolynomial (Fin n) ℝ)`, defined via `logConstSeq` of the constant parts of the
canonical differential coefficients of $T$. -/
def constLogOp (T : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  constDiffOp (logConstSeq (fun α ↦ MvPolynomial.eval 0 (canonicalCoeff T α)))

theorem constLogOp_def (T : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : constLogOp T =
    constDiffOp (logConstSeq (fun α ↦ MvPolynomial.eval 0 (canonicalCoeff T α))) := by rfl

@[simp, grind =]
theorem constLogOp_constDiffOp (q : (Fin n →₀ ℕ) → ℝ) :
    constLogOp (constDiffOp q) = constDiffOp (logConstSeq q) := by
  simp [constLogOp_def]

/-- For every operator $T$, `constLogOp T` lies in $\mathfrak{d}_c$ (`constDiffLieAlgSet n`). -/
theorem constLogOp_mem_constDiffLieAlgSet (T : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    constLogOp T ∈ constDiffLieAlgSet n := by
  rw [mem_constDiffLieAlgSet_iff]
  exact ⟨logConstSeq _, logConstSeq_zero_index _, rfl⟩

/-- Left inverse relation $\exp(\log T) = T$ for every $T \in \mathfrak{D}_c$. -/
theorem polyExp_constLogOp {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT : T ∈ constDiffGroupSet n)
    (hlog : constLogOp T ∈ polyExpGenSet n :=
      constDiffLieAlgSet_subset_polyExpGenSet (constLogOp_mem_constDiffLieAlgSet T)) :
    polyExp (constLogOp T) hlog = T := by
  rw [mem_constDiffGroupSet_iff] at hT
  rcases hT with ⟨q, hq0, rfl⟩
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExp (constLogOp (constDiffOp q)) hlog p
  have hterm : (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
      (((1 / (k.factorial : ℝ)) • ((constLogOp (constDiffOp q)) ^ k) p))) =
    fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
      (((1 / (k.factorial : ℝ)) • ((constDiffOp (logConstSeq q)) ^ k) p)) := by
    simp_rw [constLogOp_constDiffOp]
  rw [hterm] at h1
  have h2 := hasSum_polyExp (constDiffOp (logConstSeq q)) (constDiffOp_mem_polyExpGenSet _) p
  rw [polyExp_constDiffOp_of_zero (logConstSeq_zero_index _), expConstSeq_logConstSeq hq0] at h2
  exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)

/-- Right inverse relation $\log(\exp A) = A$ for every $A \in \mathfrak{d}_c$. -/
theorem constLogOp_polyExp {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    constLogOp (polyExp A hAg) = A := by
  rw [mem_constDiffLieAlgSet_iff] at hA
  rcases hA with ⟨d, hd0, rfl⟩
  rw [← polyExpSemigroup_one, polyExpSemigroup_constDiffOp_of_zero hd0 hAg 1, one_smul,
    constLogOp_constDiffOp, logConstSeq_expConstSeq hd0]

/-- LF-space series convergence
$\log T(p) = -\sum_{k=0}^\infty \frac{1}{k+1}(\mathbf{1} - T)^{k+1} p$
for every $T \in \mathfrak{D}_c$ and $p \in \mathbb{R}[x_1,\dots,x_n]$. -/
theorem hasSum_constLogOp {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT : T ∈ constDiffGroupSet n) (p : MvPolynomial (Fin n) ℝ) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (- ((1 / ((k + 1 : ℕ) : ℝ)) • ((1 - T) ^ (k + 1)) p)))
      (MvPolynomialLF.ofMvPolynomial (constLogOp T p)) := by
  rw [mem_constDiffGroupSet_iff] at hT
  rcases hT with ⟨q, hq0, rfl⟩
  let r : (Fin n →₀ ℕ) → ℝ := Pi.single 0 1 - q
  have hr0 : r 0 = 0 := by simp [r, hq0]
  have h1sub : (1 - constDiffOp q : Module.End ℝ (MvPolynomial (Fin n) ℝ)) = constDiffOp r := by
    simp [r, constDiffOp_sub, constDiffOp_single_zero_one]
  let N := p.totalDegree
  have hfin : HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (- ((1 / ((k + 1 : ℕ) : ℝ)) • ((1 - constDiffOp q) ^ (k + 1)) p)))
      (MvPolynomialLF.ofMvPolynomial
        (- ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) • ((constDiffOp r) ^ (k + 1)) p)) := by
    rw [← h1sub, ← Finset.sum_neg_distrib, MvPolynomialLF.ofMvPolynomial_sum]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    have hlt : p.totalDegree < k + 1 := by simp only [Finset.mem_range, not_lt, N] at hk; omega
    rw [h1sub, constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hr0 p hlt, smul_zero, neg_zero,
      MvPolynomialLF.ofMvPolynomial_zero]
  have hlim :
      - ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) • ((constDiffOp r) ^ (k + 1)) p =
        constLogOp (constDiffOp q) p := by
    have hreindex :
        - ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) • ((constDiffOp r) ^ (k + 1)) p =
          constDiffOp (- ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) • multiConvPow r k) p := by
      have hsum_rng :
          ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) • ((constDiffOp r) ^ (k + 1)) p =
            ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) • ((constDiffOp r) ^ k) p := by
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Finset.mem_range.mp hk⟩)
          (fun _ _ _ _ heq ↦ Nat.succ.inj heq)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
            have hk' := Finset.mem_Icc.mp hk; omega),
            Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_rng]
      simp_rw [constDiffOp_pow, ← LinearMap.smul_apply, ← constDiffOp_smul, ← LinearMap.sum_apply,
        ← LinearMap.neg_apply, ← constDiffOp_sum_Icc, ← constDiffOp_neg]
    rw [hreindex, constLogOp_constDiffOp, constDiffOp_def, constDiffOp_def,
      diffSeriesOp_apply_eq_sum, diffSeriesOp_apply_eq_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp hα
    have hdegα : (α.sum fun _ m ↦ m) ≤ N :=
      (finsupp_degree_le_of_le' (Finset.mem_Iic.mp hαβ)).trans (le_totalDegree hβ)
    rw [logConstSeq_eq_sum_of_le hq0 hdegα]; simp [r]
  rwa [hlim] at hfin

end InverseAndLogarithm

/-! ### Part 2: Convolution-factor moments and Theorem 6.5 -/

section ConvolutionMomentsAndTheorem65

variable {n : ℕ}

private lemma add_pow_le_two_pow_mul_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha m)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb m)
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) h1 m
    _ = (2 : ℝ) ^ m * (max a b) ^ m := mul_pow 2 (max a b) m
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma integrable_eval_of_forall_monomial {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) μ)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) μ := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ α ∈ p.support, p.coeff α * euclidMonomialEval α x := by
    ext x; conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, eval_monomial_eq_mul_euclidMonomialEval]
  rw [hfun]
  exact integrable_finsetSum p.support fun α _ ↦ (hmon α).const_mul _

private lemma integrable_norm_pow_two_mul {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) μ) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * k)) μ := by
  let P : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i ^ 2
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 * k)) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval z (P ^ k) := funext fun z ↦ by
    have hz2 : MvPolynomial.eval z P = ‖z‖ ^ 2 := by
      rw [norm_sq_eq_sum_euclidMonomialEval]
      simp only [P, map_sum, map_pow, eval_X, euclidMonomialEval_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by rw [Finsupp.single_eq_of_ne hji, pow_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), Finsupp.single_eq_same]
    rw [map_pow, hz2, ← pow_mul]
  rw [heq]
  exact integrable_eval_of_forall_monomial hmon (P ^ k)

/-- **Convolution-factor moment finiteness**: if two probability measures `ν₁` and `ν₂` on
`EuclideanSpace ℝ (Fin n)` have a convolution `ν₁ ∗ ν₂` with finite moments of all orders, then `ν₁`
also has finite moments of all orders. -/
theorem integrable_euclidMonomialEval_left_of_conv
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hconv : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) (ν₁ ∗ ν₂)) :
    ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) ν₁ := by
  have hball : ∃ R : ℝ, 0 < R ∧
      (1 / 2 : ℝ≥0∞) ≤ ν₂ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
    have hunion : (⋃ m : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) =
        Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact ⟨m, by simpa [Metric.mem_closedBall, dist_zero_right] using hm⟩
    have hmono : Monotone (fun m : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) :=
      fun a b hab ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
    have htend := tendsto_measure_iUnion_atTop (μ := ν₂) hmono
    rw [hunion, measure_univ] at htend
    have hev : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ≥0∞) < ν₂ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) :=
      htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
    obtain ⟨m, hm1, hm2⟩ := ((Filter.eventually_ge_atTop 1).and hev).exists
    exact ⟨(m : ℝ), Nat.cast_pos.mpr hm1, hm2.le⟩
  obtain ⟨R, hR, hν₂_ball⟩ := hball
  have hint_norm_pow : ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (2 * k)) ν₁ :=
    fun k ↦ by
    have hint_conv := integrable_norm_pow_two_mul hconv k
    have hfin_conv : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(ν₁ ∗ ν₂) < ⊤ := by
      rw [← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z ↦ by positivity)]
      exact hint_conv.hasFiniteIntegral
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
    have hmeas_pow :
        Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖z‖ ^ (2 * k))) :=
      ENNReal.measurable_ofReal.comp (continuous_norm.pow (2 * k)).measurable
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (2 * k)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
            ((∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂ν₂) + ENNReal.ofReal (R ^ (2 * k))) := by
      intro x
      calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (2 * k))
        _ ≤ ν₂ B * ENNReal.ofReal (‖x‖ ^ (2 * k)) := by gcongr
        _ = ∫⁻ _ in B, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₂ := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in B, ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (‖x + y‖ ^ (2 * k) + R ^ (2 * k)))
              ∂ν₂ := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_)
            have hyR : ‖y‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
            have hx_tri : ‖x‖ ≤ ‖x + y‖ + R := by
              calc ‖x‖ = ‖(x + y) - y‖ := by simp
                _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
                _ ≤ ‖x + y‖ + R := by gcongr
            have hpow : ‖x‖ ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (‖x + y‖ ^ (2 * k) + R ^ (2 * k)) :=
              (pow_le_pow_left₀ (norm_nonneg _) hx_tri (2 * k)).trans
                (add_pow_le_two_pow_mul_sum (norm_nonneg _) hR.le (2 * k))
            exact ENNReal.ofReal_le_ofReal hpow
        _ ≤ ∫⁻ y, ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (‖x + y‖ ^ (2 * k) + R ^ (2 * k))) ∂ν₂ :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
              ((∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂ν₂) + ENNReal.ofReal (R ^ (2 * k))) := by
            let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖x + y‖ ^ (2 * k))
            have hg_m : Measurable g := hmeas_pow.comp (measurable_const_add x)
            have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
                  ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (‖x + y‖ ^ (2 * k) + R ^ (2 * k)))) =
                fun y ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * (g y + ENNReal.ofReal (R ^ (2 * k))) :=
              funext fun y ↦ by
                rw [ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity)]
            rw [hfun, lintegral_const_mul _ (hg_m.add_const _),
              lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hlint_le : (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₁ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
          ((∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(ν₁ ∗ ν₂)) + ENNReal.ofReal (R ^ (2 * k))) := by
      let h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
        fun x ↦ ∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ (2 * k)) ∂ν₂
      have hh_m : Measurable h := (hmeas_pow.comp measurable_add).lintegral_prod_right'
      calc (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₁
        _ = ∫⁻ x, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₁ :=
            (lintegral_const_mul _ hmeas_pow).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * (h x + ENNReal.ofReal (R ^ (2 * k))) ∂ν₁ :=
            lintegral_mono hpoint
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
              ((∫⁻ x, h x ∂ν₁) + ENNReal.ofReal (R ^ (2 * k))) := by
            rw [lintegral_const_mul _ (hh_m.add_const _),
              lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ = _ := by rw [← Measure.lintegral_conv hmeas_pow]
    have htop_rhs : ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
        ((∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂(ν₁ ∗ ν₂)) + ENNReal.ofReal (R ^ (2 * k))) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hfin_conv, ENNReal.ofReal_lt_top⟩)
    have hhalf_ne0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hfin_ν₁ : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₁ < ⊤ := by
      have hmul_lt : (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * k)) ∂ν₁ < ⊤ :=
        lt_of_le_of_lt hlint_le htop_rhs
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hhalf_ne0] at hmul_lt
      exact lt_irrefl ⊤ hmul_lt
    refine ⟨(continuous_norm.pow (2 * k)).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ by positivity)]
  intro α
  let k : ℕ := α.sum fun _ m ↦ m
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hint_norm_pow k))
    (continuous_euclidMonomialEval α).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, euclidMonomialEval_apply, Finset.abs_prod]
  have hprod_le : (∏ i : Fin n, |x i ^ α i|) ≤ ‖x‖ ^ k := by
    calc (∏ i : Fin n, |x i ^ α i|)
      _ = ∏ i : Fin n, |x i| ^ α i := Finset.prod_congr rfl fun i _ ↦ abs_pow (x i) (α i)
      _ ≤ ∏ i : Fin n, ‖x‖ ^ α i := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (α i)
      _ = ‖x‖ ^ (∑ i : Fin n, α i) := Finset.prod_pow_eq_pow_sum Finset.univ _ _
      _ = ‖x‖ ^ k := by
          congr 1; simp only [k, Finsupp.sum]
          exact (Finset.sum_subset (Finset.subset_univ α.support)
            fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi).symm
  have hpow_le : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ (2 * k) := by
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · exact (pow_le_one₀ (norm_nonneg _) hx1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hx1.le (by omega : k ≤ 2 * k)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact hprod_le.trans hpow_le

/-- If a probability measure `ν` on `EuclideanSpace ℝ (Fin n)` has a convolution power
`ν.convolutionPower q` (`q ≥ 1`) with finite moments of all orders, then `ν` itself has finite
moments of all orders. -/
theorem integrable_euclidMonomialEval_of_convolutionPower
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] {q : ℕ} (hq : 1 ≤ q)
    (hpow : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) (ν.convolutionPower q)) :
    ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) ν := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  induction m with
  | zero => simpa [Measure.convolutionPower_one] using hpow
  | succ m _ =>
    rw [Measure.convolutionPower_succ, Measure.conv_comm] at hpow
    exact integrable_euclidMonomialEval_left_of_conv hpow

/-- `(iii) → (i)` in Theorem 6.5: if $A \in \mathfrak{d}_c$ and $\exp(t_0 A)$ admits an infinitely
divisible representing measure for some $t_0 > 0$, then $A \in \mathfrak{d}_{c,+}$. -/
theorem mem_constPosGeneratorSet_of_exists_pos_hasInfDivRepresentingMeasure
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hinf : HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t₀)) :
    A ∈ constPosGeneratorSet n := by
  rw [mem_constDiffLieAlgSet_iff] at hA
  rcases hA with ⟨d, hd0, rfl⟩
  let hAg' := constDiffOp_mem_polyExpGenSet d
  rw [hasInfDivRepresentingMeasure_iff] at hinf
  rcases hinf with ⟨μ, hμ_inf, hμ_rep⟩
  rw [isConstDiffRepresentingMeasure_iff] at hμ_rep
  rcases hμ_rep with ⟨q₀, hT_eq, hμ_rep⟩
  have hq₀_eq : q₀ = expConstSeq (t₀ • d) := by
    apply constDiffOp_injective
    rw [← hT_eq, polyExpSemigroup_constDiffOp_of_zero hd0 hAg t₀]
  rw [hq₀_eq] at hμ_rep
  have hroot_sem : ∀ (p q : ℕ), 1 ≤ q →
      polyExpSemigroup (constDiffOp d) hAg' ((p : ℝ) / (q : ℝ) * t₀) ∈ constPosPreserverSet n := by
    intro p q hq
    obtain ⟨ν, hν_prob, hν_pow⟩ := hμ_inf.exists_root hq
    have hint_pow : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) (ν.convolutionPower q) :=
      fun α ↦ hν_pow.symm ▸ hμ_rep.integrable α
    have hint_ν : ∀ α : Fin n →₀ ℕ, Integrable (euclidMonomialEval α) ν :=
      integrable_euclidMonomialEval_of_convolutionPower hq hint_pow
    let q_seq : (Fin n →₀ ℕ) → ℝ := fun α ↦
      (multiFactorial α : ℝ)⁻¹ * ∫ x, euclidMonomialEval α x ∂ν
    have hq_seq0 : q_seq 0 = 1 := by
      simp [q_seq, integral_const]
    have hν_rep : IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * q_seq α) ν := by
      rw [isKMomentRepresentingMeasure_iff]
      refine ⟨subset_univ _, fun α ↦ ?_⟩
      rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
      have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
      refine ⟨hint_ν α, ?_⟩
      dsimp only [q_seq]
      rw [mul_inv_cancel_left₀ hfac]
    let c_q := logConstSeq q_seq
    have hc_q0 : c_q 0 = 0 := logConstSeq_zero_index q_seq
    have hexp_cq : expConstSeq c_q = q_seq := expConstSeq_logConstSeq hq_seq0
    have hν_exp_rep : IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * expConstSeq c_q α) ν := by
      simpa only [hexp_cq] using hν_rep
    have hμ_cq_rep : IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * expConstSeq ((q : ℝ) • c_q) α) μ := by
      rw [← hν_pow, ← multiConvPow_expConstSeq hc_q0 q]
      exact constDiffOp_representingMeasure_convolutionPower hν_exp_rep q
    have hexp_eq : expConstSeq ((q : ℝ) • c_q) = expConstSeq (t₀ • d) := by
      ext α
      have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
      have h1 := hμ_cq_rep.eq_integral α
      have h2 := hμ_rep.eq_integral α
      exact mul_left_cancel₀ hfac (h1.trans h2.symm)
    have hqc_eq : (q : ℝ) • c_q = t₀ • d :=
      expConstSeq_injective_of_zero (by simp [hc_q0]) (by simp [hd0]) hexp_eq
    have hq_ne0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    have hcq_eq : c_q = (t₀ / (q : ℝ)) • d := by
      rw [← inv_smul_smul₀ hq_ne0 c_q, hqc_eq, smul_smul, inv_mul_eq_div]
    have hpow_p_rep : IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) *
          expConstSeq (((p : ℝ) / (q : ℝ) * t₀) • d) α) (ν.convolutionPower p) := by
      have hsmul : (p : ℝ) • c_q = ((p : ℝ) / (q : ℝ) * t₀) • d := by
        rw [hcq_eq, smul_smul]; congr 1; ring
      rw [← hsmul, ← multiConvPow_expConstSeq hc_q0 p]
      exact constDiffOp_representingMeasure_convolutionPower hν_exp_rep p
    rw [polyExpSemigroup_constDiffOp_of_zero hd0 hAg' _]
    refine (mem_constPosPreserverSet_iff_exists_representingMeasure
      (mem_constDiffGroupSet_iff.mpr
        ⟨expConstSeq (((p : ℝ) / (q : ℝ) * t₀) • d), expConstSeq_zero_index _, rfl⟩)).mpr ?_
    exact ⟨ν.convolutionPower p, inferInstance,
      (isConstDiffRepresentingMeasure_constDiffOp_iff _ _).mpr hpow_p_rep⟩
  rw [mem_constPosGeneratorSet_iff]
  refine ⟨mem_constDiffLieAlgSet_iff.mpr ⟨d, hd0, rfl⟩, fun t ht ↦ ?_⟩
  rw [mem_constPosPreserverSet_iff]
  refine ⟨polyExpSemigroup_mem_constDiffGroupSet
    (mem_constDiffLieAlgSet_iff.mpr ⟨d, hd0, rfl⟩) hAg' t, ?_⟩
  rw [isPositivityPreserver_iff]
  intro f hf
  rw [mem_euclidPosCone_iff]
  intro x _
  let N := f.totalDegree
  have heval_poly : ∀ s : ℝ,
      MvPolynomial.eval x (polyExpSemigroup (constDiffOp d) hAg' s f) =
        ∑ m ∈ Finset.range (N + 1),
          (s ^ m / (m.factorial : ℝ)) * MvPolynomial.eval x (((constDiffOp d) ^ m) f) := by
    intro s
    have h1 := hasSum_polyExpSemigroup (constDiffOp d) hAg' s f
    have h2 : HasSum
        (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
          (((s ^ k / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) f)))
        (MvPolynomialLF.ofMvPolynomial
          (∑ k ∈ Finset.range (N + 1),
            (s ^ k / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) f)) := by
      rw [MvPolynomialLF.ofMvPolynomial_sum]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hlt : f.totalDegree < k := by simp only [Finset.mem_range, not_lt, N] at hk; omega
      rw [constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hd0 f hlt, smul_zero,
        MvPolynomialLF.ofMvPolynomial_zero]
    have hf_eq := MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)
    rw [hf_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hcont : Continuous fun s : ℝ ↦
      MvPolynomial.eval x (polyExpSemigroup (constDiffOp d) hAg' s f) := by
    simp_rw [heval_poly]
    exact continuous_finsetSum (Finset.range (N + 1)) fun m _ ↦
      ((continuous_pow m).div_const _).mul continuous_const
  let qk : ℕ → ℕ := fun k ↦ k + 1
  let pk : ℕ → ℕ := fun k ↦ Nat.floor ((t / t₀) * (qk k : ℝ))
  let sk : ℕ → ℝ := fun k ↦ ((pk k : ℝ) / (qk k : ℝ)) * t₀
  have hsk_tend : Tendsto sk atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun k : ℕ ↦ t₀ / (qk k : ℝ)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [div_eq_mul_inv, qk, mul_zero] using hnat.const_mul t₀
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
    have hqk_pos : (0 : ℝ) < (qk k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hfloor1 : (pk k : ℝ) ≤ (t / t₀) * (qk k : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg ht ht₀.le) hqk_pos.le)
    have hfloor2 : (t / t₀) * (qk k : ℝ) < (pk k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle_t : sk k ≤ t := by
      dsimp only [sk]
      calc ((pk k : ℝ) / (qk k : ℝ)) * t₀
        _ ≤ (((t / t₀) * (qk k : ℝ)) / (qk k : ℝ)) * t₀ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfloor1 hqk_pos.le) ht₀.le
        _ = t := by field_simp [hqk_pos.ne', ht₀.ne']
    have ht_lt : t - t₀ / (qk k : ℝ) < sk k := by
      dsimp only [sk]
      have h1 : (t / t₀) - 1 / (qk k : ℝ) < (pk k : ℝ) / (qk k : ℝ) := by
        rw [lt_div_iff₀ hqk_pos, sub_mul, div_mul_cancel₀ _ hqk_pos.ne']
        linarith
      calc t - t₀ / (qk k : ℝ)
        _ = ((t / t₀) - 1 / (qk k : ℝ)) * t₀ := by field_simp [ht₀.ne']
        _ < ((pk k : ℝ) / (qk k : ℝ)) * t₀ := mul_lt_mul_of_pos_right h1 ht₀
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_t)]
    linarith
  refine ge_of_tendsto ((hcont.tendsto t).comp hsk_tend) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hpos_k := hroot_sem (pk k) (qk k) (Nat.le_add_left 1 k)
  rw [mem_constPosPreserverSet_iff] at hpos_k
  exact mem_euclidPosCone_iff.mp ((isPositivityPreserver_iff.mp hpos_k.2) f hf) x (mem_univ x)

/-- **Theorem 6.5** of `arXiv:2602.00967v1`:
for any constant-coefficient differential operator $A \in \mathfrak{d}_c$ without zero-order term,
the following four conditions are equivalent:
1. $A \in \mathfrak{d}_{c,+}$ (`A ∈ constPosGeneratorSet n`),
2. $\exp A$ has an infinitely divisible representing measure,
3. $\exp(t A)$ has an infinitely divisible representing measure for some $t > 0$,
4. $\exp(t A)$ has an infinitely divisible representing measure for all $t > 0$. -/
theorem mem_constPosGeneratorSet_tfae
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    List.TFAE
      [A ∈ constPosGeneratorSet n,
       HasInfDivRepresentingMeasure (polyExp A hAg),
       ∃ t : ℝ, 0 < t ∧ HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t),
       ∀ t : ℝ, 0 < t → HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t)] := by
  tfae_have 1 → 4 := fun h _ ht ↦ hasInfDivRepresentingMeasure_of_mem_constPosGeneratorSet h hAg ht
  tfae_have 4 → 2 := fun h ↦ by rw [← polyExpSemigroup_one A hAg]; exact h 1 zero_lt_one
  tfae_have 2 → 3 := fun h ↦ ⟨1, zero_lt_one, by rwa [polyExpSemigroup_one]⟩
  tfae_have 3 → 1 := fun ⟨_, ht₀, hinf⟩ ↦
    mem_constPosGeneratorSet_of_exists_pos_hasInfDivRepresentingMeasure hA hAg ht₀ hinf
  tfae_finish

/-- Equivalence between $A \in \mathfrak{d}_{c,+}$ and existence of an infinitely divisible
representing measure for $\exp A$, for $A \in \mathfrak{d}_c$. -/
theorem mem_constPosGeneratorSet_iff_hasInfDivRepresentingMeasure_exp
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    A ∈ constPosGeneratorSet n ↔ HasInfDivRepresentingMeasure (polyExp A hAg) :=
  (mem_constPosGeneratorSet_tfae hA hAg).out 1 2

/-- Equivalence between $A \in \mathfrak{d}_{c,+}$ and existence of $t > 0$ such that
$\exp(t A)$ has an infinitely divisible representing measure, for $A \in \mathfrak{d}_c$. -/
theorem mem_constPosGeneratorSet_iff_exists_pos_hasInfDivRepresentingMeasure
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    A ∈ constPosGeneratorSet n ↔
      ∃ t : ℝ, 0 < t ∧ HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t) :=
  (mem_constPosGeneratorSet_tfae hA hAg).out 1 3

/-- Equivalence between $A \in \mathfrak{d}_{c,+}$ and $\exp(t A)$ having an infinitely divisible
representing measure for all $t > 0$, for $A \in \mathfrak{d}_c$. -/
theorem mem_constPosGeneratorSet_iff_forall_pos_hasInfDivRepresentingMeasure
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    A ∈ constPosGeneratorSet n ↔
      ∀ t : ℝ, 0 < t → HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t) :=
  (mem_constPosGeneratorSet_tfae hA hAg).out 1 4

end ConvolutionMomentsAndTheorem65

/-! ### Sharpness witness: $2\pi$-rotation on $\mathbb{R}[x_0]$ -/

section SharpnessRotationWitness

/-- Finite-rank generator on `MvPolynomial (Fin 1) ℝ` rotating $\mathrm{span}\{1, X_0\}$ by $2\pi$
and annihilating $X_0^k$ for $k \ge 2$. -/
def rotTwoPiOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  (MvPolynomial.basisMonomials (Fin 1) ℝ).constr ℝ fun α ↦
    if α 0 = 0 then -(2 * Real.pi) • MvPolynomial.X 0
    else if α 0 = 1 then MvPolynomial.C (2 * Real.pi)
    else 0

theorem rotTwoPiOp_def : rotTwoPiOp =
    (MvPolynomial.basisMonomials (Fin 1) ℝ).constr ℝ fun α ↦
      if α 0 = 0 then -(2 * Real.pi) • MvPolynomial.X 0
      else if α 0 = 1 then MvPolynomial.C (2 * Real.pi)
      else 0 := by rfl

@[simp]
theorem rotTwoPiOp_one :
    rotTwoPiOp (1 : MvPolynomial (Fin 1) ℝ) = -(2 * Real.pi) • MvPolynomial.X 0 := by
  have h1 : (1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.basisMonomials (Fin 1) ℝ 0 := by
    rw [MvPolynomial.coe_basisMonomials]; dsimp only; rw [MvPolynomial.monomial_zero', map_one]
  rw [h1, rotTwoPiOp_def, Module.Basis.constr_basis]; simp

@[simp]
theorem rotTwoPiOp_X :
    rotTwoPiOp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (2 * Real.pi) := by
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.basisMonomials (Fin 1) ℝ (Finsupp.single 0 1) := by
    rw [MvPolynomial.coe_basisMonomials]; dsimp only; rw [MvPolynomial.X]
  rw [hX, rotTwoPiOp_def, Module.Basis.constr_basis]; simp

theorem rotTwoPiOp_monomial_of_two_le {α : Fin 1 →₀ ℕ} (hα : 2 ≤ α 0) :
    rotTwoPiOp (MvPolynomial.monomial α (1 : ℝ)) = 0 := by
  have hm : MvPolynomial.monomial α (1 : ℝ) = MvPolynomial.basisMonomials (Fin 1) ℝ α := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [hm, rotTwoPiOp_def, Module.Basis.constr_basis]
  have h0 : α 0 ≠ 0 := by omega
  have h1 : α 0 ≠ 1 := by omega
  simp [h0, h1]

private lemma totalDegree_rotTwoPiOp_le_one (p : MvPolynomial (Fin 1) ℝ) :
    (rotTwoPiOp p).totalDegree ≤ 1 := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun α _ ↦ ?_
  have hmon : MvPolynomial.monomial α (p.coeff α) =
      p.coeff α • MvPolynomial.basisMonomials (Fin 1) ℝ α := by
    rw [MvPolynomial.coe_basisMonomials]; dsimp only
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [rotTwoPiOp_def, Module.Basis.constr_basis]
  split_ifs with h0 h1
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X (0 : Fin 1)).le
  · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
  · simp

/-- `rotTwoPiOp` belongs to `polyExpGenSet 1`. -/
theorem rotTwoPiOp_mem_polyExpGenSet : rotTwoPiOp ∈ polyExpGenSet 1 := by
  rw [mem_polyExpGenSet_iff_bddAbove_totalDegree]
  intro p
  refine ⟨max p.totalDegree 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  cases k with
  | zero => simp
  | succ k =>
      rw [pow_succ']
      exact (totalDegree_rotTwoPiOp_le_one _).trans (le_max_right _ _)

private lemma rotTwoPiOp_semigroup_one_and_X (t : ℝ) :
    polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet t 1 =
        Real.cos (2 * Real.pi * t) • (1 : MvPolynomial (Fin 1) ℝ) -
          Real.sin (2 * Real.pi * t) • MvPolynomial.X 0 ∧
      polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet t (MvPolynomial.X 0) =
        Real.sin (2 * Real.pi * t) • (1 : MvPolynomial (Fin 1) ℝ) +
          Real.cos (2 * Real.pi * t) • MvPolynomial.X 0 := by
  have hAV : ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1,
      rotTwoPiOp f ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 := fun f _ ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 _).mpr (totalDegree_rotTwoPiOp_le_one f)
  have hinv_t : ∀ s : ℝ, ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1,
      (s • rotTwoPiOp) f ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 :=
    fun s f hf ↦ (MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1).smul_mem s (hAV f hf)
  let R := stageOp rotTwoPiOp 1 hAV
  have h1V : (1 : MvPolynomial (Fin 1) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 _).mpr (by simp)
  have hXV : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 _).mpr
      (MvPolynomial.totalDegree_X (0 : Fin 1)).le
  let v₀ : MvPolynomialLF.Stage 1 ℝ 1 :=
    (MvPolynomialLF.Stage.equivRestrictTotalDegree 1 ℝ 1).symm ⟨1, h1V⟩
  let v₁ : MvPolynomialLF.Stage 1 ℝ 1 :=
    (MvPolynomialLF.Stage.equivRestrictTotalDegree 1 ℝ 1).symm ⟨MvPolynomial.X 0, hXV⟩
  have hv₀_val : (v₀.val : MvPolynomial (Fin 1) ℝ) = 1 := by
    have heq := MvPolynomialLF.Stage.equivRestrictTotalDegree_apply v₀
    dsimp only [v₀] at heq; rw [LinearEquiv.apply_symm_apply] at heq
    exact congrArg Subtype.val heq.symm
  have hv₁_val : (v₁.val : MvPolynomial (Fin 1) ℝ) = MvPolynomial.X 0 := by
    have heq := MvPolynomialLF.Stage.equivRestrictTotalDegree_apply v₁
    dsimp only [v₁] at heq; rw [LinearEquiv.apply_symm_apply] at heq
    exact congrArg Subtype.val heq.symm
  have hR_v₀ : R v₀ = -(2 * Real.pi) • v₁ := by
    apply stage_ext_val
    rw [stageOp_val, hv₀_val, rotTwoPiOp_one, stage_smul_val, hv₁_val]
  have hR_v₁ : R v₁ = (2 * Real.pi) • v₀ := by
    apply stage_ext_val
    rw [stageOp_val, hv₁_val, rotTwoPiOp_X, stage_smul_val, hv₀_val,
      MvPolynomial.smul_eq_C_mul, mul_one]
  let u : ℝ → MvPolynomialLF.Stage 1 ℝ 1 :=
    fun s ↦ Real.cos (2 * Real.pi * s) • v₀ - Real.sin (2 * Real.pi * s) • v₁
  let w : ℝ → MvPolynomialLF.Stage 1 ℝ 1 :=
    fun s ↦ Real.sin (2 * Real.pi * s) • v₀ + Real.cos (2 * Real.pi * s) • v₁
  have hdu : ∀ s : ℝ, HasDerivAt u (R (u s)) s := fun s ↦ by
    have hmul : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) s := by
      simpa using hasDerivAt_const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s hmul
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s hmul
    refine ((hcos.smul_const v₀).sub (hsin.smul_const v₁)).congr_deriv ?_
    have hRu : R (u s) = Real.cos (2 * Real.pi * s) • R v₀ - Real.sin (2 * Real.pi * s) • R v₁ := by
      simp [u, map_sub, map_smul]
    rw [hRu, hR_v₀, hR_v₁, smul_smul, smul_smul]
    simp only [mul_neg, neg_mul, neg_smul]; abel
  have hdw : ∀ s : ℝ, HasDerivAt w (R (w s)) s := fun s ↦ by
    have hmul : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) s := by
      simpa using hasDerivAt_const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s hmul
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s hmul
    refine ((hsin.smul_const v₀).add (hcos.smul_const v₁)).congr_deriv ?_
    have hRw : R (w s) = Real.sin (2 * Real.pi * s) • R v₀ + Real.cos (2 * Real.pi * s) • R v₁ := by
      simp [w, map_add, map_smul]
    rw [hRw, hR_v₀, hR_v₁, smul_smul, smul_smul]
    simp only [mul_neg, neg_mul, neg_smul]; abel
  have hsolve : ∀ (y : ℝ → MvPolynomialLF.Stage 1 ℝ 1),
      (∀ s : ℝ, HasDerivAt y (R (y s)) s) →
      NormedSpace.exp (t • R) (y 0) = y t := by
    intro y hdy
    let g : ℝ → MvPolynomialLF.Stage 1 ℝ 1 := fun s ↦ (NormedSpace.exp ((-s) • R)) (y s)
    have hdg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
      have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • R))
          ((-1 : ℝ) • (NormedSpace.exp ((-s) • R) * R)) s :=
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) R (-s)).scomp s (hasDerivAt_neg s)
      refine (hexp_d.clm_apply (hdy s)).congr_deriv ?_
      rw [smul_apply, neg_one_smul]
      change -((NormedSpace.exp ((-s) • R)) (R (y s))) + (NormedSpace.exp ((-s) • R)) (R (y s)) = 0
      rw [neg_add_cancel]
    have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (hdg s).differentiableAt) (fun s ↦ (hdg s).deriv) t 0
    have hg0 : g 0 = y 0 := by simp [g, NormedSpace.exp_zero]
    rw [hg0] at hg_const
    have hcomm : Commute (t • R) ((-t) • R) :=
      Commute.smul_left (Commute.smul_right (Commute.refl R) (-t)) t
    have hexp_add : NormedSpace.exp (t • R) * NormedSpace.exp ((-t) • R) =
        NormedSpace.exp (t • R + (-t) • R) := by
      refine (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm ?_ ?_).symm <;>
        simp [NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ)]
    calc NormedSpace.exp (t • R) (y 0)
      _ = NormedSpace.exp (t • R) ((NormedSpace.exp ((-t) • R)) (y t)) := by rw [← hg_const]
      _ = (NormedSpace.exp (t • R) * NormedSpace.exp ((-t) • R)) (y t) := rfl
      _ = NormedSpace.exp (t • R + (-t) • R) (y t) := by rw [hexp_add]
      _ = y t := by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
          one_apply_eq_self]
  have hrestr_t : stageOp (t • rotTwoPiOp) 1 (hinv_t t) = t • R := by
    refine ContinuousLinearMap.ext fun x ↦ stage_ext_val ?_
    have htr : (t • R) x = t • R x := rfl
    rw [stageOp_val, htr, stage_smul_val, stageOp_val]; rfl
  have hu0 : u 0 = v₀ := by simp [u]
  have hw0 : w 0 = v₁ := by simp [w]
  have hsu := hsolve u hdu
  have hsw := hsolve w hdw
  rw [hu0] at hsu
  rw [hw0] at hsw
  constructor
  · rw [polyExpSemigroup_def, ← hv₀_val,
      polyExp_eq_normedExp_stageOp (t • rotTwoPiOp) _ 1 (hinv_t t) v₀, hrestr_t, hsu,
      stage_sub_val, stage_smul_val, stage_smul_val, hv₀_val, hv₁_val]
  · rw [polyExpSemigroup_def, ← hv₁_val,
      polyExp_eq_normedExp_stageOp (t • rotTwoPiOp) _ 1 (hinv_t t) v₁, hrestr_t, hsw,
      stage_add_val, stage_smul_val, stage_smul_val, hv₀_val, hv₁_val]

theorem polyExpSemigroup_rotTwoPiOp_one (t : ℝ) :
    polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet t 1 =
      Real.cos (2 * Real.pi * t) • (1 : MvPolynomial (Fin 1) ℝ) -
        Real.sin (2 * Real.pi * t) • MvPolynomial.X 0 :=
  (rotTwoPiOp_semigroup_one_and_X t).1

theorem polyExpSemigroup_rotTwoPiOp_X (t : ℝ) :
    polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet t (MvPolynomial.X 0) =
      Real.sin (2 * Real.pi * t) • (1 : MvPolynomial (Fin 1) ℝ) +
        Real.cos (2 * Real.pi * t) • MvPolynomial.X 0 :=
  (rotTwoPiOp_semigroup_one_and_X t).2

/-- At $t = 1$, $\exp(\mathrm{rotTwoPiOp}) = \mathbf{1}$ on `MvPolynomial (Fin 1) ℝ`. -/
theorem polyExp_rotTwoPiOp_eq_one :
    polyExp rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet = 1 := by
  rw [← polyExpSemigroup_one]
  refine (MvPolynomial.basisMonomials (Fin 1) ℝ).ext fun α ↦ ?_
  rw [MvPolynomial.coe_basisMonomials]; dsimp only; rw [one_apply_eq_self]
  by_cases h0 : α 0 = 0
  · have hα0 : α = 0 := Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact h0
    subst hα0
    rw [MvPolynomial.monomial_zero', map_one, polyExpSemigroup_rotTwoPiOp_one]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  · by_cases h1 : α 0 = 1
    · have hα1 : α = Finsupp.single 0 1 := Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i, Finsupp.single_eq_same]; exact h1
      subst hα1
      change polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet 1 (MvPolynomial.X 0) =
        MvPolynomial.X 0
      rw [polyExpSemigroup_rotTwoPiOp_X]
      simp [Real.cos_two_pi, Real.sin_two_pi]
    · have h2 : 2 ≤ α 0 := by omega
      have hpow0 : ∀ k : ℕ, 1 ≤ k → (rotTwoPiOp ^ k) (MvPolynomial.monomial α (1 : ℝ)) = 0 := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [pow_succ]
        change (rotTwoPiOp ^ j) (rotTwoPiOp (MvPolynomial.monomial α (1 : ℝ))) = 0
        rw [rotTwoPiOp_monomial_of_two_le h2, map_zero]
      have hsum1 := hasSum_polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet 1
        (MvPolynomial.monomial α 1)
      have hsum2 : HasSum
          (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
            ((((1 : ℝ) ^ k / (k.factorial : ℝ)) • (rotTwoPiOp ^ k)
              (MvPolynomial.monomial α 1))))
          (MvPolynomialLF.ofMvPolynomial (MvPolynomial.monomial α 1)) := by
        convert hasSum_single 0 (fun k hk ↦ ?_)
        · simp
        · rw [hpow0 k (Nat.pos_of_ne_zero hk), smul_zero, MvPolynomialLF.ofMvPolynomial_zero]
      exact MvPolynomialLF.ofMvPolynomial_inj.mp (hsum1.unique hsum2)

/-- `polyExp rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet = 1` has the infinitely divisible
representing measure `Measure.dirac 0`. -/
theorem hasInfDivRepresentingMeasure_polyExp_rotTwoPiOp :
    HasInfDivRepresentingMeasure (polyExp rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet) := by
  rw [polyExp_rotTwoPiOp_eq_one, hasInfDivRepresentingMeasure_iff]
  refine ⟨Measure.dirac 0, ProbabilityTheory.isInfinitelyDivisible_dirac_zero,
    isConstDiffRepresentingMeasure_iff.mpr
      ⟨Pi.single 0 1, constDiffOp_single_zero_one.symm, isKMomentRepresentingMeasure_dirac_zero⟩⟩

/-- At $t = 1/2$, $\exp(\frac{1}{2}\mathrm{rotTwoPiOp})(1) = -1$, so it is not a positivity
preserver. -/
theorem not_isPositivityPreserver_polyExpSemigroup_rotTwoPiOp_half :
    ¬ IsPositivityPreserver
      (polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet (1 / 2)) := by
  intro hpos
  have heval : polyExpSemigroup rotTwoPiOp rotTwoPiOp_mem_polyExpGenSet (1 / 2) 1 = -1 := by
    rw [polyExpSemigroup_rotTwoPiOp_one]
    have hpi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    rw [hpi, Real.cos_pi, Real.sin_pi, zero_smul, sub_zero, neg_one_smul]
  have hneg1 : (-1 : MvPolynomial (Fin 1) ℝ) ∈ euclidPosCone Set.univ := by
    rw [← heval]
    exact (isPositivityPreserver_iff.mp hpos) 1 (one_mem_euclidPosCone Set.univ)
  have hnonneg : (0 : ℝ) ≤ MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 1)) (-1) :=
    mem_euclidPosCone_iff.mp hneg1 0 (mem_univ 0)
  simp at hnonneg; linarith

/-- `rotTwoPiOp` is NOT a positivity-preserving semigroup generator, witnessing that the hypothesis
`hA : A ∈ constDiffLieAlgSet n` cannot be omitted in Theorem 6.5. -/
theorem not_isPositivitySemigroupGenerator_rotTwoPiOp :
    ¬ IsPositivitySemigroupGenerator rotTwoPiOp := by
  intro hgen
  have hpos := (isPositivitySemigroupGenerator_iff_of_mem rotTwoPiOp_mem_polyExpGenSet).mp hgen
    (1 / 2) (by norm_num)
  exact not_isPositivityPreserver_polyExpSemigroup_rotTwoPiOp_half hpos

theorem rotTwoPiOp_not_mem_constPosGeneratorSet :
    rotTwoPiOp ∉ constPosGeneratorSet 1 := by
  intro hmem
  exact not_isPositivitySemigroupGenerator_rotTwoPiOp
    (mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator.mp hmem).2

theorem rotTwoPiOp_not_mem_constDiffLieAlgSet :
    rotTwoPiOp ∉ constDiffLieAlgSet 1 := by
  intro hmem
  rw [mem_constDiffLieAlgSet_iff] at hmem
  rcases hmem with ⟨d, _, hd⟩
  have h1 := congrArg (fun T : Module.End ℝ (MvPolynomial (Fin 1) ℝ) ↦ T 1) hd
  have hdiff : constDiffOp d (1 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (d 0) := by
    rw [← map_one MvPolynomial.C, ← MvPolynomial.monomial_zero', constDiffOp_def,
      diffSeriesOp_monomial]
    have hIic0 : Finset.Iic (0 : Fin 1 →₀ ℕ) = {0} := by ext α; simp
    simp [hIic0]
  rw [rotTwoPiOp_one, hdiff] at h1
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 1) ℝ ↦ p.coeff (Finsupp.single 0 1)) h1
  have hne : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) ≠ 0 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, mul_one,
    MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hcoeff
  exact Real.pi_ne_zero (by linarith)

end SharpnessRotationWitness

end Papers.arxiv_2602_00967

end
