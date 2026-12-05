module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29835.PrivacyFoundations
public import Papers.arxiv_2606_29835.QuadratureSieve

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Source Discrepancy Counterexamples and Table 1 Lattice Verification

This module formalizes compiling counterexamples on genuine discrete Gaussian carriers for the
Section 4 statement discrepancies in Su, Su, and Wang (*A Sieve-Accelerated Quadrature Method for
Exact Privacy Accounting in the 2020 U.S. Decennial Census*, `arXiv:2606.29835v1`), together with
the exact lattice-scaling verification for the 80-entry Table 1 (`tab:PLB_typical`) privacy budget
allocation (Edgeworth threshold-regime counterexamples live in `EdgeworthErrata.lean`):

1. **Lower summation limit discrepancy (`prop:fourier`, `eqn:F`, `thm:method`)**: Using
   $\lceil t_0 L \rceil$ instead of $\lfloor t_0 L \rfloor + 1$ in `F_source_real` creates an
   exact discrepancy equal to $\mathbb{P}(\sum_i w_i X_i = t_0 L)$ whenever $t_0 L \in \mathbb{Z}$
   and $t_0 L \le U$ (`integral_F_source_real_sub_F_real`). At $m = 1$, $a = \sigma = w = (1)$,
   $t_0 = 0$, $L = 1$, $\Delta = 1/10$, $U = 3$, this strictly exceeds $\Delta$ for both
   `prop:fourier` (`erratum_ceil_prop_fourier`) and `thm:method` (`erratum_ceil_thm_method`).
2. **Threshold domain bounds (`prop:choice_N`, `thm:method`)**: Even with the repaired integrand
   `F_real`, omitting $-(U : \mathbb{R}) \le t_0 L$ breaks both `prop:choice_N`
   (`erratum_neg_t0_prop_choice_N`) and `thm:method` (`erratum_neg_t0_thm_method`) at
   $t_0 = -200$, $N = 10$, $\Delta = 1/10$, $U = 3$; and when $t_0 L \ge U$, the unguarded
   closed-form Dirichlet weight identity in `thm:method` fails (`erratum_empty_sum_weightTrig`).
3. **Table 1 lattice scaling (`tab:PLB_typical`)**: Proves `dhcTypicalNumerator_gcd` and
   establishes via `existsUnique_latticeScale` that $L = 49622$ is the unique rational lattice
   scaling constant for `dhcNormalizedWeight` (`tab_PLB_typical_latticeScale`).

## Main declarations

- `Papers.arxiv_2606_29835.F_source_real`, `Papers.arxiv_2606_29835.F_source_real_eq_F_real`,
  `Papers.arxiv_2606_29835.integral_F_source_real_sub_F_real`
- `Papers.arxiv_2606_29835.erratumWitness_practicalU`,
  `Papers.arxiv_2606_29835.one_third_lt_discreteGaussianMeasure_zero`,
  `Papers.arxiv_2606_29835.erratum_ceil_prop_fourier`,
  `Papers.arxiv_2606_29835.erratum_ceil_thm_method`
- `Papers.arxiv_2606_29835.erratumWitness_practicalNLowerBound_lt`,
  `Papers.arxiv_2606_29835.erratum_neg_t0_mem_candidateSet`,
  `Papers.arxiv_2606_29835.erratum_neg_t0_prop_choice_N`,
  `Papers.arxiv_2606_29835.erratum_neg_t0_thm_method`,
  `Papers.arxiv_2606_29835.erratum_empty_sum_weightTrig`
- `Papers.arxiv_2606_29835.dhcTypicalNumerator_gcd`,
  `Papers.arxiv_2606_29835.dhcNormalizedWeight`,
  `Papers.arxiv_2606_29835.dhcNormalizedWeight_pos`,
  `Papers.arxiv_2606_29835.dhcNormalizedWeight_sum`,
  `Papers.arxiv_2606_29835.dhcNormalizedWeight_mul`,
  `Papers.arxiv_2606_29835.dhcNormalizedWeight_gcd`,
  `Papers.arxiv_2606_29835.tab_PLB_typical_latticeScale`

## Source correspondence

- `arxiv_sections/04_numerical.tex` (`eqn:F`, `prop:fourier`, `prop:choice_N`, `alg:char_filter`,
  `thm:method`) and `arxiv_sections/02_background.tex` (`tab:PLB_typical`).

## Formalization Notes

See `README.md#formalization-notes` Items 1–2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Discrepancy 1: $\lceil t_0 L \rceil$ vs $\lfloor t_0 L \rfloor + 1$ in `prop:fourier` -/

section CeilDiscrepancy

/-- Cosine-weighted discrete Fourier integrand (`eqn:F`) using the paper's unadjusted lower
summation limit $\lceil t_0 L \rceil$. -/
def F_source_real {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) (ζ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∑ t ∈ Finset.Icc ⌈t₀ * L⌉ (U : ℤ), Real.cos (ζ * (t : ℝ))) *
    ∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re

/-- Definitional formula for `F_source_real`. -/
lemma F_source_real_def {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ) :
    F_source_real w σ t₀ L U = fun ζ : ℝ ↦
      (1 / (2 * Real.pi)) *
        (∑ t ∈ Finset.Icc ⌈t₀ * L⌉ (U : ℤ), Real.cos (ζ * (t : ℝ))) *
        ∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re := rfl

/-- Pointwise evaluation formula for `F_source_real`. -/
@[simp]
lemma F_source_real_apply {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ) (t₀ L : ℝ) (U : ℕ)
    (ζ : ℝ) :
    F_source_real w σ t₀ L U ζ =
      Real.pi⁻¹ * 2⁻¹ *
        (∑ t ∈ Finset.Icc ⌈t₀ * L⌉ (U : ℤ), Real.cos (ζ * (t : ℝ))) *
        ∏ i : Fin m, (discreteGaussianCharFun (σ i) ((w i : ℂ) * (ζ : ℂ))).re := by
  rw [F_source_real_def]
  simp only [one_div, mul_inv_rev]

/-- When $t_0 L = k \in \mathbb{Z}$, `F_source_real` coincides identically with the repaired
integrand `F_real` evaluated at threshold $k - 1 / 2$ and scale $1$. -/
theorem F_source_real_eq_F_real {m : ℕ} (w : Fin m → ℕ) (σ : Fin m → ℝ)
    {t₀ L : ℝ} {k : ℤ} (hk : t₀ * L = (k : ℝ)) (U : ℕ) :
    F_source_real w σ t₀ L U = F_real w σ ((k : ℝ) - 1 / 2) 1 U := by
  ext ζ
  rw [F_source_real_def, F_real_eq, hk, Int.ceil_intCast]
  have hfl : ⌊((k : ℝ) - 1 / 2) * 1⌋ + 1 = k := by
    have h1 : ⌊(k : ℝ) - 1 / 2⌋ = k - 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [mul_one, h1]; ring
  rw [hfl]

private lemma isProbabilityMeasure_censusNull {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) : IsProbabilityMeasure (censusNullMeasure σ) := by
  rw [show censusNullMeasure σ = Measure.pi fun i ↦ discreteGaussianMeasure 0 (σ i) from rfl]
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  infer_instance

/-- **Exact boundary-atom discrepancy**: whenever $t_0 L = k \in \mathbb{Z}$ with $k \le U$ and
$\sigma_i > 0$, integrating `F_source_real` over $[-\pi, \pi]$ exceeds the integral of the
repaired integrand `F_real` by exactly $\mathbb{P}(\sum_i w_i X_i = k)$. -/
theorem integral_F_source_real_sub_F_real {m : ℕ} (w : Fin m → ℕ) {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) {t₀ L : ℝ} {k : ℤ} (hk : t₀ * L = (k : ℝ)) {U : ℕ}
    (hkU : k ≤ (U : ℤ)) :
    (∫ ζ in (-Real.pi)..Real.pi, F_source_real w σ t₀ L U ζ) -
        ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ =
      (censusNullMeasure σ).real {x | ∑ i, (w i : ℤ) * x i = k} := by
  have := isProbabilityMeasure_censusNull hσ
  let S : (Fin m → ℤ) → ℤ := fun x ↦ ∑ i, (w i : ℤ) * x i
  let A : Set (Fin m → ℤ) := {x | ((k : ℝ) - 1 / 2) * 1 < (S x : ℝ) ∧ S x ≤ (U : ℤ)}
  let B : Set (Fin m → ℤ) := {x | t₀ * L < (S x : ℝ) ∧ S x ≤ (U : ℤ)}
  have hB_sub : B ⊆ A := fun x hx ↦ by
    dsimp only [A, B] at hx ⊢
    rw [hk] at hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hdiff : A \ B = {x | S x = k} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, A, B, hk]
    constructor
    · rintro ⟨⟨hx1, hxU⟩, hxnot⟩
      have hxle : S x ≤ k := by
        by_contra hlt
        exact hxnot ⟨by exact_mod_cast (not_le.mp hlt), hxU⟩
      have hxge : k ≤ S x := by
        by_contra hlt
        have hle1 : (S x : ℝ) ≤ (k : ℝ) - 1 := by
          have hlt' : S x ≤ k - 1 := by omega
          exact_mod_cast hlt'
        linarith
      omega
    · intro hxk
      refine ⟨⟨by rw [hxk]; linarith, hxk ▸ hkU⟩, ?_⟩
      rintro ⟨hlt, _⟩
      rw [hxk] at hlt
      exact lt_irrefl _ hlt
  rw [show (fun ζ ↦ F_source_real w σ t₀ L U ζ) = F_real w σ ((k : ℝ) - 1 / 2) 1 U from
      F_source_real_eq_F_real w σ hk U,
    ← prop_fourier w hσ ((k : ℝ) - 1 / 2) 1 U, ← prop_fourier w hσ t₀ L U]
  change (censusNullMeasure σ).real A - (censusNullMeasure σ).real B =
    (censusNullMeasure σ).real {x | S x = k}
  rw [← measureReal_sdiff hB_sub MeasurableSet.of_discrete, hdiff]

private lemma log_80_gt_four : (4 : ℝ) < Real.log 80 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < (2.8 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp4 : Real.exp 4 < (2.8 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  exact hexp4.trans (by norm_num)

private lemma log_80_lt_nine_halves : Real.log 80 < 9 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 :=
    (by norm_num : (2.7 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hexp9 : (6400 : ℝ) < Real.exp 9 := by
    have hpow : (2.7 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at hpow
    exact (by norm_num : (6400 : ℝ) < (2.7 : ℝ) ^ 9).trans hpow
  have hsq : (80 : ℝ) ^ 2 < Real.exp (9 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact hexp9
  nlinarith [Real.exp_pos (9 / 2)]

/-- Concrete truncation level check for the unit-weight counterexample parameters:
`practicalU = 3`. -/
lemma erratumWitness_practicalU :
    practicalU (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 10) = 3 := by
  have hthresh : truncationThresholdReal
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 10) =
      Real.sqrt (2 * Real.log 80) := by
    rw [truncationThresholdReal_def]
    simp only [Fin.sum_univ_one, one_pow, mul_one, one_mul]
    rw [show (1 / 10 : ℝ) / 8 = (80 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring_nf
  have hlt3 : Real.sqrt (2 * Real.log 80) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [log_80_lt_nine_halves]
  have hgt2 : (2 : ℝ) < Real.sqrt (2 * Real.log 80) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [log_80_gt_four]
  have hfl : ⌊truncationThresholdReal
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 10)⌋ = 2 := by
    rw [hthresh]
    exact Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [practicalU_def, hfl]
  norm_num

private lemma gaussianLatticeSum_zero_one_lt_three :
    Real.gaussianLatticeSum 0 1 < 3 := by
  let f : ℤ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ 2 / 2)
  have hsumm : Summable f := by
    simpa [f] using (Real.hasSum_gaussianLatticeSum 0 one_ne_zero).summable
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k : ℤ ↦ by simp [f]) hsumm
  have hpnat : (∑' k : ℕ+, f (k : ℤ)) =
      ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2) :=
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))).trans
      (tsum_congr fun n ↦ by simp only [f]; push_cast; rfl)
  have hsumm_nat : Summable fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by
    have hfn : (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) =
        fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) := by
      ext n; simp [f]
    rw [hfn]
    exact hsumm.comp_injective fun _ _ h ↦ by omega
  have hexp_half : Real.exp (-1 / 2) < 0.62 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (0.62 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_neg_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (-1 / 2)]
  have hexp_three_halves : Real.exp (-3 / 2) < 0.23 := by
    have hsq : Real.exp (-3 / 2) ^ 2 < (0.23 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul,
        show (2 : ℕ) * (-3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      have hpow : Real.exp (-1) ^ 3 < (0.37 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (Real.exp_neg_one_lt_d9.trans (by norm_num))
          (Real.exp_pos (-1)).le (by norm_num)
      exact hpow.trans (by norm_num)
    nlinarith [Real.exp_pos (-3 / 2)]
  have hterm_le (n : ℕ) :
      Real.exp (-((n : ℝ) + 1) ^ 2 / 2) ≤ (0.62 : ℝ) * (0.23 : ℝ) ^ n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_ge : (1 : ℝ) + 3 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rcases n with _ | n
      · norm_num
      · push_cast; nlinarith
    have hexp_le : Real.exp (-((n : ℝ) + 1) ^ 2 / 2) ≤
        Real.exp (-1 / 2) * Real.exp (-3 / 2) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith
    exact hexp_le.trans (mul_le_mul hexp_half.le
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_three_halves.le n)
      (pow_nonneg (Real.exp_pos _).le n) (by norm_num))
  have hgeom : Summable fun n : ℕ ↦ (0.62 : ℝ) * (0.23 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_le : (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) ≤ 62 / 77 := by
    calc (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2))
        ≤ ∑' n : ℕ, (0.62 : ℝ) * (0.23 : ℝ) ^ n :=
          hsumm_nat.tsum_le_tsum hterm_le hgeom
      _ = 0.62 / (1 - 0.23) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      _ = 62 / 77 := by norm_num
  have hsum_eq : Real.gaussianLatticeSum 0 1 =
      1 + 2 * ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by
    rw [Real.gaussianLatticeSum_def]
    have hZ : (∑' n : ℤ, Real.exp (-((n : ℝ) - 0) ^ 2 / (2 * 1 ^ 2))) = ∑' n : ℤ, f n := by
      refine tsum_congr fun n ↦ ?_; simp [f]
    rw [hZ, hsplit, hpnat]
    simp [f]
  linarith

/-- Under the unit-scale discrete Gaussian $\mathcal{N}_{\mathbb{Z}}(0, 1)$, the point mass at
`0` strictly exceeds `1 / 3`. -/
lemma one_third_lt_discreteGaussianMeasure_zero :
    (1 / 3 : ℝ) < (discreteGaussianMeasure 0 1).real {0} := by
  have hgauss := gaussianLatticeSum_zero_one_lt_three
  rw [discreteGaussianMeasure_real_singleton 0 zero_lt_one 0, discreteGaussianWeightReal_def,
    show -(((0 : ℤ) : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2) = 0 by norm_num, Real.exp_zero]
  exact (lt_div_iff₀ (Real.gaussianLatticeSum_pos 0 one_ne_zero)).mpr (by linarith)

private lemma censusNullMeasure_fin1_singleton_zero :
    (censusNullMeasure (fun _ : Fin 1 ↦ (1 : ℝ))).real
        {x | ∑ i : Fin 1, ((1 : ℕ) : ℤ) * x i = 0} =
      (discreteGaussianMeasure 0 1).real {0} := by
  have hset : {x : Fin 1 → ℤ | ∑ i : Fin 1, ((1 : ℕ) : ℤ) * x i = 0} = {fun _ ↦ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one, Nat.cast_one,
      one_mul]
    exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩
  have : IsProbabilityMeasure (discreteGaussianMeasure 0 1) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 zero_lt_one
  rw [hset, show censusNullMeasure (fun _ : Fin 1 ↦ (1 : ℝ)) =
      Measure.pi fun _ : Fin 1 ↦ discreteGaussianMeasure 0 1 from rfl,
    measureReal_def, Measure.pi_singleton, Fin.prod_univ_one, measureReal_def]

/-- **Counterexample to unadjusted `prop:fourier` (`eqn:F`)**: there exist parameters satisfying
every standing and local assumption of `prop:fourier` and `prop:choice_U` (including $U =
\mathrm{practicalU}$ and $-(U : \mathbb{R}) \le t_0 L$) for which the integral of `F_source_real`
differs from the truncated tail probability by strictly more than $\Delta$. -/
theorem erratum_ceil_prop_fourier :
    ∃ (m : ℕ) (a σ : Fin m → ℝ) (w : Fin m → ℕ) (t₀ L Δ : ℝ) (U : ℕ),
      0 < m ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < σ i) ∧ 0 < L ∧ 0 < Δ ∧ Δ < 8 ∧
      0 < ∑ i, a i ^ 2 * σ i ^ 2 ∧ (∀ i, a i * L = (w i : ℝ)) ∧ (∀ i, 0 < w i) ∧
      Finset.univ.gcd w = 1 ∧ U = practicalU a σ L Δ ∧ -(U : ℝ) ≤ t₀ * L ∧
      Δ < |(censusNullMeasure σ).real
            {x | t₀ * L < ((∑ i, (w i : ℤ) * x i : ℤ) : ℝ) ∧
              ∑ i, (w i : ℤ) * x i ≤ (U : ℤ)} -
          ∫ ζ in (-Real.pi)..Real.pi, F_source_real w σ t₀ L U ζ| := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℕ := fun _ ↦ 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ zero_lt_one
  refine ⟨1, a, σ, w, 0, 1, 1 / 10, 3, by decide, fun _ ↦ zero_lt_one, hσ,
    zero_lt_one, by norm_num, by norm_num, by simp [a, σ], fun _ ↦ by simp [a, w],
    fun _ ↦ Nat.one_pos, by decide, erratumWitness_practicalU.symm, by norm_num, ?_⟩
  have hprob := prop_fourier w hσ 0 1 3
  have hdiff := integral_F_source_real_sub_F_real w hσ
    (k := 0) (by norm_num : (0 : ℝ) * 1 = ((0 : ℤ) : ℝ)) (by norm_num : (0 : ℤ) ≤ (3 : ℕ))
  have hzero : (1 / 3 : ℝ) < (censusNullMeasure σ).real {x | ∑ i, (w i : ℤ) * x i = 0} := by
    dsimp only [σ, w]
    exact censusNullMeasure_fin1_singleton_zero ▸ one_third_lt_discreteGaussianMeasure_zero
  rw [← hdiff] at hzero
  rw [hprob, abs_sub_comm]
  rw [abs_of_pos (by linarith)]
  linarith

/-- **Counterexample to unadjusted `thm:method` (`eqn:F`)**: under the same valid unit-scale
parameters, for **every** node count
$N \ge \mathrm{practicalNLowerBound}(a, \sigma, L, \Delta, U)$, the sieved trapezoidal sum formed
from `F_source_real` misses the true tail probability by strictly more than $\Delta$. -/
theorem erratum_ceil_thm_method :
    ∃ (m : ℕ) (a σ : Fin m → ℝ) (w : Fin m → ℕ) (t₀ L Δ : ℝ) (U : ℕ),
      0 < m ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < σ i) ∧ 0 < L ∧ 0 < Δ ∧ Δ < 8 ∧
      0 < ∑ i, a i ^ 2 * σ i ^ 2 ∧ (∀ i, a i * L = (w i : ℝ)) ∧ (∀ i, 0 < w i) ∧
      Finset.univ.gcd w = 1 ∧ U = practicalU a σ L Δ ∧ -(U : ℝ) ≤ t₀ * L ∧
      ∀ N : ℕ, practicalNLowerBound a σ L Δ U ≤ (N : ℝ) →
        Δ < |(censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} -
          (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N U Δ,
            F_source_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℕ := fun _ ↦ 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ zero_lt_one
  have hV : 0 < ∑ i : Fin 1, a i ^ 2 * σ i ^ 2 := by simp [a, σ]
  have hw : ∀ i : Fin 1, a i * 1 = (w i : ℝ) := fun _ ↦ by simp [a, w]
  have hw_pos : ∀ i : Fin 1, 0 < w i := fun _ ↦ Nat.one_pos
  have hU_lt : truncationThresholdReal a σ 1 (1 / 10) < (3 : ℝ) := by
    dsimp only [a, σ]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← erratumWitness_practicalU]
    exact truncationThresholdReal_lt_practicalU _ _ zero_le_one
  refine ⟨1, a, σ, w, 0, 1, 1 / 10, 3, by decide, fun _ ↦ zero_lt_one, hσ,
    zero_lt_one, by norm_num, by norm_num, hV, hw, hw_pos, by decide,
    erratumWitness_practicalU.symm, by norm_num, fun N hN ↦ ?_⟩
  have h1 := prop_choice_U hσ (t₀ := (0 : ℝ)) zero_lt_one (by norm_num) (by norm_num)
    hw hU_lt.le
  have hfou := prop_fourier w hσ 0 1 3
  have hdiff := integral_F_source_real_sub_F_real w hσ
    (k := 0) (by norm_num : (0 : ℝ) * 1 = ((0 : ℤ) : ℝ)) (by norm_num : (0 : ℤ) ≤ (3 : ℕ))
  have hzero : (1 / 3 : ℝ) < (censusNullMeasure σ).real {x | ∑ i, (w i : ℤ) * x i = 0} := by
    dsimp only [σ, w]
    exact censusNullMeasure_fin1_singleton_zero ▸ one_third_lt_discreteGaussianMeasure_zero
  rw [← hdiff] at hzero
  have hFeq : F_source_real w σ 0 1 3 = F_real w σ (-1 / 2) 1 3 := by
    rw [show (-1 / 2 : ℝ) = ((0 : ℤ) : ℝ) - 1 / 2 by norm_num]
    exact F_source_real_eq_F_real w σ (t₀ := (0 : ℝ)) (L := (1 : ℝ)) (k := 0) (by norm_num) 3
  have hN_err := (prop_choice_N hσ zero_lt_one (by norm_num) (by norm_num) hV hw
    hU_lt.le (t₀ := (-1 / 2 : ℝ)) (by norm_num) hN).2
  have hC_err := prop_C hσ hw_pos (-1 / 2) 1
    (one_le_of_le_practicalNLowerBound zero_lt_one (by norm_num) (by norm_num) hV hN)
    (U := 3) (by decide) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  rw [Quadrature.periodicTrapezoidalSumReal_def, ← hFeq] at hN_err
  simp_rw [← hFeq] at hC_err
  have h1' : |(censusNullMeasure σ).real {x | (0 : ℝ) < ∑ i, a i * (x i : ℝ)} -
      ∫ ζ in (-Real.pi)..Real.pi, F_real w σ 0 1 3 ζ| ≤ (1 / 10 : ℝ) / 4 := by
    rwa [hfou] at h1
  have htri : (∫ ζ in (-Real.pi)..Real.pi, F_source_real w σ 0 1 3 ζ) -
        (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N 3 (1 / 10),
          F_source_real w σ 0 1 3 (2 * Real.pi * (k : ℝ) / (N : ℝ)) ≤
      (1 / 10 : ℝ) / 4 + (1 / 10 : ℝ) / 4 := by
    have ha1 := (abs_le.mp hN_err).1
    have ha2 := (abs_le.mp hC_err).2
    linarith
  have hlow : (1 / 10 : ℝ) <
      (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N 3 (1 / 10),
          F_source_real w σ 0 1 3 (2 * Real.pi * (k : ℝ) / (N : ℝ)) -
        (censusNullMeasure σ).real {x | (0 : ℝ) < ∑ i, a i * (x i : ℝ)} := by
    have hb1 := (abs_le.mp h1').2
    linarith
  exact hlow.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))

end CeilDiscrepancy

/-! ### Discrepancy 2: omitted $-U \le t_0 L$ lower bound in `prop:choice_N` & `thm:method` -/

section NegativeThresholdDiscrepancy

/-- Concrete node-count lower bound check at $U = 3$, $\Delta = 1 / 10$:
`practicalNLowerBound < 8`. -/
lemma erratumWitness_practicalNLowerBound_lt :
    practicalNLowerBound (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (1 / 10) 3 <
      8 := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  have hd_pos : 0 < dOpt a σ (1 / 10) :=
    dOpt_pos (by norm_num) (by norm_num) (by simp [a, σ])
  have hd_sq : dOpt a σ (1 / 10) ^ 2 = 1 / (2 * Real.log 80) := by
    rw [sq_dOpt a σ (by norm_num) (by norm_num)]
    simp only [Fin.sum_univ_one, one_pow, mul_one, a, σ]
    rw [show (1 / 10 : ℝ) / 8 = (80 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hd_lt_half : dOpt a σ (1 / 10) < 1 / 2 := by
    have hsq : dOpt a σ (1 / 10) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hd_sq]
      have h8 : (8 : ℝ) < 2 * Real.log 80 := by linarith [log_80_gt_four]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    nlinarith
  have hlog_neg : Real.log (2 * dOpt a σ (1 / 10) * 1) < 0 :=
    Real.log_neg (by positivity) (by linarith)
  have hprod_neg : dOpt a σ (1 / 10) * 1 * Real.log (2 * dOpt a σ (1 / 10) * 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hlog_neg
  rw [practicalNLowerBound_def]
  linarith

private lemma sum_Icc_neg199_zero_cos_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∑ t ∈ Finset.Icc (-199 : ℤ) 0,
      Real.cos ((2 * Real.pi * (k : ℝ) / 10) * (t : ℝ)) = 0 := by
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / 10
  let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    have him_lhs : ((θ : ℂ) * Complex.I).im = θ := by simp
    have him_rhs : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by simp
    rw [him_lhs, him_rhs] at him
    have hkn : (k : ℝ) = 10 * (n : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp only [θ] at him
      field_simp [hpi] at him ⊢
      linarith
    have hk_int : (k : ℤ) = 10 * n := by exact_mod_cast hkn
    omega
  have hω_pow : ω ^ 200 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : ((200 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((20 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : (∑ j ∈ Finset.range 200, ω ^ j) = 0 := by
    rw [geom_sum_eq hω_ne 200, hω_pow, sub_self, zero_div]
  have hre : ∑ j ∈ Finset.range 200, Real.cos (θ * (j : ℝ)) = 0 := by
    have hterm (j : ℕ) : Real.cos (θ * (j : ℝ)) = (ω ^ j).re := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, show ((j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((θ * (j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    simp_rw [hterm, ← Complex.re_sum, hgeom, Complex.zero_re]
  have hbij : ∑ t ∈ Finset.Icc (-199 : ℤ) 0, Real.cos (θ * (t : ℝ)) =
      ∑ j ∈ Finset.range 200, Real.cos (θ * (j : ℝ)) := by
    refine Finset.sum_bij (fun t _ ↦ (-t).toNat) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨-(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have hcast : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -t)
      rw [hcast, mul_neg, Real.cos_neg]
  exact hbij.trans hre

private lemma F_real_neg200_at_two_pi :
    (2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * 10 / 10) =
      203 / 10 := by
  have hnode : 2 * Real.pi * (10 : ℝ) / 10 = 2 * Real.pi := by norm_num
  have hfloor : ⌊(-200 : ℝ) * 1⌋ + 1 = -199 := by norm_num
  have hcos : ∑ t ∈ Finset.Icc (-199 : ℤ) ((3 : ℕ) : ℤ),
      Real.cos (2 * Real.pi * (t : ℝ)) = 203 := by
    have h1 (t : ℤ) : Real.cos (2 * Real.pi * (t : ℝ)) = 1 := by
      simpa [mul_comm] using Real.cos_periodic.int_mul t 0
    simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    norm_num
  have hchar : (discreteGaussianCharFun 1 ((1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ))).re = 1 := by
    have hper := discreteGaussianCharFun_periodic 1 0
    rw [show (1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 0 + 2 * (Real.pi : ℂ) by push_cast; ring,
      hper, discreteGaussianCharFun_zero zero_lt_one, Complex.one_re]
  rw [hnode, F_real_eq, hfloor, hcos, Fin.prod_univ_one, Nat.cast_one, hchar, mul_one]
  field_simp [Real.pi_ne_zero]

private lemma abs_F_real_neg200_node_le {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    |(2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * (k : ℝ) / 10)| ≤
      3 / 10 := by
  let ζk : ℝ := 2 * Real.pi * (k : ℝ) / 10
  have hfloor : ⌊(-200 : ℝ) * 1⌋ + 1 = -199 := by norm_num
  have hIcc : Finset.Icc (-199 : ℤ) ((3 : ℕ) : ℤ) =
      Finset.Icc (-199 : ℤ) 0 ∪ Finset.Icc (1 : ℤ) 3 := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-199 : ℤ) 0) (Finset.Icc (1 : ℤ) 3) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hcos_eq : ∑ t ∈ Finset.Icc (-199 : ℤ) ((3 : ℕ) : ℤ), Real.cos (ζk * (t : ℝ)) =
      ∑ t ∈ Finset.Icc (1 : ℤ) 3, Real.cos (ζk * (t : ℝ)) := by
    rw [hIcc, Finset.sum_union hdisj, sum_Icc_neg199_zero_cos_eq_zero hk1 hk9, zero_add]
  have hcos_le : |∑ t ∈ Finset.Icc (1 : ℤ) 3, Real.cos (ζk * (t : ℝ))| ≤ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    norm_num
  have hchar_le : |(discreteGaussianCharFun 1 ((1 : ℂ) * (ζk : ℂ))).re| ≤ 1 := by
    rw [one_mul, abs_of_pos (discreteGaussianCharFun_re_pos zero_lt_one ζk)]
    exact discreteGaussianCharFun_re_le_one zero_lt_one ζk
  rw [F_real_eq, hfloor, hcos_eq, Fin.prod_univ_one, Nat.cast_one]
  have hsimp : (2 * Real.pi / 10) * ((1 / (2 * Real.pi)) *
        (∑ t ∈ Finset.Icc (1 : ℤ) 3, Real.cos (ζk * (t : ℝ))) *
        (discreteGaussianCharFun 1 ((1 : ℂ) * (ζk : ℂ))).re) =
      (1 / 10 : ℝ) * (∑ t ∈ Finset.Icc (1 : ℤ) 3, Real.cos (ζk * (t : ℝ))) *
        (discreteGaussianCharFun 1 ((1 : ℂ) * (ζk : ℂ))).re := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  calc (1 / 10 : ℝ) * |∑ t ∈ Finset.Icc (1 : ℤ) 3, Real.cos (ζk * (t : ℝ))| *
        |(discreteGaussianCharFun 1 ((1 : ℂ) * (ζk : ℂ))).re|
      ≤ (1 / 10 : ℝ) * 3 * 1 := by gcongr
    _ = 3 / 10 := by norm_num

private lemma abs_sum_neg200_tail_le {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 9) :
    |∑ k ∈ s, (2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * (k : ℝ) / 10)| ≤
      27 / 10 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ k ∈ s, |(2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * (k : ℝ) / 10)| ≤
      ∑ _k ∈ s, (3 / 10 : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp (hs hk)
    exact abs_F_real_neg200_node_le hk_mem.1 hk_mem.2
  refine hterm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ 9 := by
    exact_mod_cast (Finset.card_le_card hs).trans_eq (by decide : (Finset.Icc 1 9).card = 9)
  nlinarith

/-- Node `k = 10` belongs to `charFilterCandidateSet` when $N = 10$, $U = 3$, $\Delta = 1/10$,
$w_0 = 1$, and $\sigma_0 = 1$. -/
lemma erratum_neg_t0_mem_candidateSet :
    10 ∈ charFilterCandidateSet (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) 10 3 (1 / 10) := by
  rw [mem_charFilterCandidateSet]
  refine ⟨by simp, fun i ↦ ⟨1, by simp, ?_⟩⟩
  have hr : 0 ≤ sieveRadius 1 1 (1 / 10) 3 := by
    rw [sieveRadius_eq_sieveRadiusPow_one]
    exact sieveRadiusPow_nonneg 1 1 1 (1 / 10) 3
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one]
  rw [show 2 * Real.pi * (10 : ℝ) / (10 : ℝ) = 2 * Real.pi by norm_num,
    show 2 * Real.pi * 1 = 2 * Real.pi by ring]
  exact ⟨by linarith, by linarith⟩

/-- **Counterexample to unguarded `prop:choice_N` when $t_0 L < -U$**: there exist valid
parameters satisfying every assumption of `prop:choice_N` except $-(U : \mathbb{R}) \le t_0 L$
for which the periodic trapezoidal error of the repaired integrand `F_real` strictly exceeds
$\Delta / 4$ on both $[0, 2\pi]$ and $[-\pi, \pi]$. -/
theorem erratum_neg_t0_prop_choice_N :
    ∃ (m : ℕ) (a σ : Fin m → ℝ) (w : Fin m → ℕ) (t₀ L Δ : ℝ) (U N : ℕ),
      0 < m ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < σ i) ∧ 0 < L ∧ 0 < Δ ∧ Δ < 8 ∧
      0 < ∑ i, a i ^ 2 * σ i ^ 2 ∧ (∀ i, a i * L = (w i : ℝ)) ∧ (∀ i, 0 < w i) ∧
      Finset.univ.gcd w = 1 ∧ U = practicalU a σ L Δ ∧
      practicalNLowerBound a σ L Δ U ≤ (N : ℝ) ∧ 1 ≤ N ∧
      Δ / 4 < |Quadrature.periodicTrapezoidalSumReal (F_real w σ t₀ L U) N -
        ∫ ζ in (0 : ℝ)..2 * Real.pi, F_real w σ t₀ L U ζ| ∧
      Δ / 4 < |Quadrature.periodicTrapezoidalSumReal (F_real w σ t₀ L U) N -
        ∫ ζ in (-Real.pi)..Real.pi, F_real w σ t₀ L U ζ| := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℕ := fun _ ↦ 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ zero_lt_one
  have := isProbabilityMeasure_censusNull hσ
  have hN_le : practicalNLowerBound a σ 1 (1 / 10) 3 ≤ (10 : ℕ) :=
    erratumWitness_practicalNLowerBound_lt.le.trans (by norm_num)
  refine ⟨1, a, σ, w, -200, 1, 1 / 10, 3, 10, by decide, fun _ ↦ zero_lt_one, hσ,
    zero_lt_one, by norm_num, by norm_num, by simp [a, σ], fun _ ↦ by simp [a, w],
    fun _ ↦ Nat.one_pos, by decide, erratumWitness_practicalU.symm, hN_le, by decide, ?_⟩
  have hsplit : Finset.Icc (1 : ℕ) 10 = insert 10 (Finset.Icc (1 : ℕ) 9) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (10 : ℕ) ∉ Finset.Icc (1 : ℕ) 9 := by simp
  have hsum_eq : Quadrature.periodicTrapezoidalSumReal (F_real w σ (-200) 1 3) 10 =
      203 / 10 + ∑ k ∈ Finset.Icc (1 : ℕ) 9, (2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * (k : ℝ) / 10) := by
    rw [Quadrature.periodicTrapezoidalSumReal_def, Finset.mul_sum, hsplit, Finset.sum_insert hnot]
    dsimp only [w, σ]
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, F_real_neg200_at_two_pi]
  have htail := abs_sum_neg200_tail_le (Finset.Subset.refl (Finset.Icc 1 9))
  have hint_eq : ∫ ζ in (-Real.pi)..Real.pi, F_real w σ (-200) 1 3 ζ =
      ∫ ζ in (0 : ℝ)..2 * Real.pi, F_real w σ (-200) 1 3 ζ := by
    have hper := (periodic_F_real w σ (-200) 1 3).intervalIntegral_add_eq (-Real.pi) 0
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hper
  have hint_le : ∫ ζ in (-Real.pi)..Real.pi, F_real w σ (-200) 1 3 ζ ≤ 1 := by
    rw [← prop_fourier w hσ (-200) 1 3]
    exact measureReal_le_one
  have hgt : (1 / 10 : ℝ) / 4 <
      Quadrature.periodicTrapezoidalSumReal (F_real w σ (-200) 1 3) 10 -
        ∫ ζ in (-Real.pi)..Real.pi, F_real w σ (-200) 1 3 ζ := by
    have h1 := (abs_le.mp htail).1
    linarith
  have hgt_abs : (1 / 10 : ℝ) / 4 <
      |Quadrature.periodicTrapezoidalSumReal (F_real w σ (-200) 1 3) 10 -
        ∫ ζ in (-Real.pi)..Real.pi, F_real w σ (-200) 1 3 ζ| :=
    hgt.trans_le (le_abs_self _)
  have hgt_abs0 := hgt_abs
  rw [hint_eq] at hgt_abs0
  exact ⟨hgt_abs0, hgt_abs⟩

/-- **Counterexample to unguarded `thm:method` when $t_0 L < -U$**: under the same parameters
($t_0 = -200$, $L = 1$, $U = 3$, $N = 10$, $\Delta = 1/10$), the sieved candidate sum over
`charFilterCandidateSet` differs from $\mathbb{P}(\sum_i a_i X_i > t_0)$ by strictly more than
$\Delta$. -/
theorem erratum_neg_t0_thm_method :
    ∃ (m : ℕ) (a σ : Fin m → ℝ) (w : Fin m → ℕ) (t₀ L Δ : ℝ) (U N : ℕ),
      0 < m ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < σ i) ∧ 0 < L ∧ 0 < Δ ∧ Δ < 8 ∧
      0 < ∑ i, a i ^ 2 * σ i ^ 2 ∧ (∀ i, a i * L = (w i : ℝ)) ∧ (∀ i, 0 < w i) ∧
      Finset.univ.gcd w = 1 ∧ U = practicalU a σ L Δ ∧
      practicalNLowerBound a σ L Δ U ≤ (N : ℝ) ∧ 1 ≤ N ∧
      Δ < |(censusNullMeasure σ).real {x | t₀ < ∑ i, a i * (x i : ℝ)} -
        (2 * Real.pi / (N : ℝ)) * ∑ k ∈ charFilterCandidateSet w σ N U Δ,
          F_real w σ t₀ L U (2 * Real.pi * (k : ℝ) / (N : ℝ))| := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℕ := fun _ ↦ 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ zero_lt_one
  have := isProbabilityMeasure_censusNull hσ
  have hN_le : practicalNLowerBound a σ 1 (1 / 10) 3 ≤ (10 : ℕ) :=
    erratumWitness_practicalNLowerBound_lt.le.trans (by norm_num)
  refine ⟨1, a, σ, w, -200, 1, 1 / 10, 3, 10, by decide, fun _ ↦ zero_lt_one, hσ,
    zero_lt_one, by norm_num, by norm_num, by simp [a, σ], fun _ ↦ by simp [a, w],
    fun _ ↦ Nat.one_pos, by decide, erratumWitness_practicalU.symm, hN_le, by decide, ?_⟩
  let C : Finset ℕ := charFilterCandidateSet w σ 10 3 (1 / 10)
  have h10 : 10 ∈ C := erratum_neg_t0_mem_candidateSet
  have hsub : C.erase 10 ⊆ Finset.Icc 1 9 := by
    intro k hk
    have hk_sub := Finset.mem_Icc.mp (charFilterCandidateSet_subset w σ 10 3 (1 / 10)
      (Finset.mem_of_mem_erase hk))
    have hne : k ≠ 10 := Finset.ne_of_mem_erase hk
    exact Finset.mem_Icc.mpr ⟨hk_sub.1, by omega⟩
  have hsum_eq : (2 * Real.pi / ((10 : ℕ) : ℝ)) * ∑ k ∈ C,
        F_real w σ (-200) 1 3 (2 * Real.pi * (k : ℝ) / ((10 : ℕ) : ℝ)) =
      203 / 10 + ∑ k ∈ C.erase 10, (2 * Real.pi / 10) *
        F_real (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (-200) 1 3
          (2 * Real.pi * (k : ℝ) / 10) := by
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.insert_erase h10, Finset.sum_insert (Finset.notMem_erase 10 C)]
    dsimp only [w, σ]
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, F_real_neg200_at_two_pi]
  have htail := abs_sum_neg200_tail_le hsub
  have hp_le : (censusNullMeasure σ).real {x | (-200 : ℝ) < ∑ i, a i * (x i : ℝ)} ≤ 1 :=
    measureReal_le_one
  have hlow : (1 / 10 : ℝ) <
      (2 * Real.pi / ((10 : ℕ) : ℝ)) * ∑ k ∈ C,
          F_real w σ (-200) 1 3 (2 * Real.pi * (k : ℝ) / ((10 : ℕ) : ℝ)) -
        (censusNullMeasure σ).real {x | (-200 : ℝ) < ∑ i, a i * (x i : ℝ)} := by
    have h1 := (abs_le.mp htail).1
    linarith
  exact hlow.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))

/-- **Counterexample to unguarded closed-form Dirichlet weight (`thm:method`)**: when $t_0 L > U$,
the discrete cosine sum vanishes (empty interval), whereas the closed-form trigonometric expression
at $\zeta = \pi / 2 \notin \{0, 2\pi\}$ evaluates to `-1` for both $\lceil t_0 L \rceil$ and
$\lfloor t_0 L \rfloor + 1$. -/
theorem erratum_empty_sum_weightTrig :
    ∃ (t₀ L : ℝ) (U : ℕ) (ζ : ℝ),
      0 < L ∧ 0 < U ∧ -(U : ℝ) ≤ t₀ * L ∧ 0 < ζ ∧ ζ < 2 * Real.pi ∧
      Real.sin (ζ / 2) ≠ 0 ∧
      ∑ t ∈ Finset.Icc ⌈t₀ * L⌉ (U : ℤ), Real.cos (ζ * (t : ℝ)) = 0 ∧
      (1 / 2 : ℝ) * (Real.cos ((⌈t₀ * L⌉ : ℝ) * ζ) + Real.cos ((U : ℝ) * ζ) +
        (Real.cos (ζ / 2) / Real.sin (ζ / 2)) *
          (Real.sin ((U : ℝ) * ζ) - Real.sin ((⌈t₀ * L⌉ : ℝ) * ζ))) = -1 ∧
      ∑ t ∈ Finset.Icc (⌊t₀ * L⌋ + 1) (U : ℤ), Real.cos (ζ * (t : ℝ)) = 0 ∧
      (1 / 2 : ℝ) * (Real.cos (((⌊t₀ * L⌋ + 1 : ℤ) : ℝ) * ζ) + Real.cos ((U : ℝ) * ζ) +
        (Real.cos (ζ / 2) / Real.sin (ζ / 2)) *
          (Real.sin ((U : ℝ) * ζ) - Real.sin (((⌊t₀ * L⌋ + 1 : ℤ) : ℝ) * ζ))) = -1 := by
  refine ⟨5, 1, 3, Real.pi / 2, zero_lt_one, by decide, by norm_num, by positivity,
    by linarith [Real.pi_pos], ?_, ?_⟩
  · rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    positivity
  · have hceil : ⌈(5 : ℝ) * 1⌉ = 5 := by norm_num
    have hfl : ⌊(5 : ℝ) * 1⌋ + 1 = 6 := by norm_num
    have hemp1 : Finset.Icc (5 : ℤ) ((3 : ℕ) : ℤ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    have hemp2 : Finset.Icc (6 : ℤ) ((3 : ℕ) : ℤ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    have h5c : Real.cos (((5 : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [show ((5 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by norm_num; ring,
        Real.cos_add_two_pi, Real.cos_pi_div_two]
    have h5s : Real.sin (((5 : ℤ) : ℝ) * (Real.pi / 2)) = 1 := by
      rw [show ((5 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by norm_num; ring,
        Real.sin_add_two_pi, Real.sin_pi_div_two]
    have h3c : Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by norm_num; ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have h3s : Real.sin (((3 : ℕ) : ℝ) * (Real.pi / 2)) = -1 := by
      rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by norm_num; ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    have h6c : Real.cos (((6 : ℤ) : ℝ) * (Real.pi / 2)) = -1 := by
      rw [show ((6 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi + 2 * Real.pi by norm_num; ring,
        Real.cos_add_two_pi, Real.cos_pi]
    have h6s : Real.sin (((6 : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
      rw [show ((6 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi + 2 * Real.pi by norm_num; ring,
        Real.sin_add_two_pi, Real.sin_pi]
    have hcot : Real.cos ((Real.pi / 2) / 2) / Real.sin ((Real.pi / 2) / 2) = 1 := by
      rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
        Real.sin_pi_div_four, div_self (by positivity)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hceil, hemp1, Finset.sum_empty]
    · rw [hceil, h5c, h3c, hcot, h3s, h5s]; norm_num
    · rw [hfl, hemp2, Finset.sum_empty]
    · rw [hfl, h6c, h3c, hcot, h3s, h6s]; norm_num

end NegativeThresholdDiscrepancy

/-! ### Table 1 (`tab:PLB_typical`) rational lattice scaling verification -/

section Table1LatticeScale

/-- The 80 privacy-budget numerators in Table 1 (`tab:PLB_typical`) are coprime overall. -/
theorem dhcTypicalNumerator_gcd : Finset.univ.gcd dhcTypicalNumerator = 1 := by
  decide

/-- Normalized Table 1 (`tab:PLB_typical`) privacy weights
$a_i = \rho_i / \sum_{j=1}^{80} \rho_j$ summing to `1`. -/
def dhcNormalizedWeight (i : Fin 80) : ℚ :=
  dhcTypicalAllocation i / (24811 / 5000)

/-- Definitional formula for `dhcNormalizedWeight`. -/
lemma dhcNormalizedWeight_def (i : Fin 80) :
    dhcNormalizedWeight i = dhcTypicalAllocation i / (24811 / 5000) := rfl

private lemma dhcTypicalAllocation_eq (i : Fin 80) :
    dhcTypicalAllocation i = (dhcTypicalNumerator i : ℚ) / 10000 := rfl

/-- Every normalized Table 1 privacy weight is strictly positive. -/
theorem dhcNormalizedWeight_pos (i : Fin 80) : 0 < dhcNormalizedWeight i := by
  rw [dhcNormalizedWeight_def]
  exact div_pos (dhcTypicalAllocation_pos i) (by norm_num)

/-- The 80 normalized Table 1 privacy weights sum to `1`. -/
theorem dhcNormalizedWeight_sum : ∑ i : Fin 80, dhcNormalizedWeight i = 1 := by
  simp_rw [dhcNormalizedWeight_def]
  rw [← Finset.sum_div, dhcTypicalAllocation_sum]
  norm_num

/-- Multiplying each normalized Table 1 weight by `49622` produces the corresponding positive
integer numerator in `dhcTypicalNumerator`. -/
theorem dhcNormalizedWeight_mul (i : Fin 80) :
    dhcNormalizedWeight i * 49622 =
      ((⟨dhcTypicalNumerator i, dhcTypicalNumerator_pos i⟩ : ℕ+) : ℚ) := by
  rw [dhcNormalizedWeight_def, dhcTypicalAllocation_eq]
  change ((dhcTypicalNumerator i : ℚ) / 10000) / (24811 / 5000) * 49622 =
    (dhcTypicalNumerator i : ℚ)
  ring

/-- The integer-scaled weights `dhcNormalizedWeight i * 49622` are coprime overall. -/
theorem dhcNormalizedWeight_gcd :
    Finset.univ.gcd (fun i : Fin 80 ↦ (dhcNormalizedWeight i * 49622).num.toNat) = 1 := by
  have hfn : (fun i : Fin 80 ↦ (dhcNormalizedWeight i * 49622).num.toNat) =
      dhcTypicalNumerator := by
    ext i
    rw [dhcNormalizedWeight_mul i]
    change (((dhcTypicalNumerator i : ℤ) : ℚ).num).toNat = dhcTypicalNumerator i
    rw [Rat.num_intCast, Int.toNat_natCast]
  rw [hfn, dhcTypicalNumerator_gcd]

/-- **Unique Table 1 (`tab:PLB_typical`) lattice scaling**: `L = 49622` is the unique rational
lattice scaling constant for the normalized 80-entry 2020 Census DHC privacy budget allocation. -/
theorem tab_PLB_typical_latticeScale :
    (∑ i : Fin 80, dhcNormalizedWeight i = 1) ∧
    (∀ i : Fin 80, dhcNormalizedWeight i * 49622 =
      ((⟨dhcTypicalNumerator i, dhcTypicalNumerator_pos i⟩ : ℕ+) : ℚ)) ∧
    Finset.univ.gcd (fun i : Fin 80 ↦ (dhcNormalizedWeight i * 49622).num.toNat) = 1 ∧
    ∀ L : ℚ, (0 < L ∧ (∀ i : Fin 80, ∃ k : ℕ+, dhcNormalizedWeight i * L = (k : ℚ)) ∧
      Finset.univ.gcd (fun i : Fin 80 ↦ (dhcNormalizedWeight i * L).num.toNat) = 1) ↔
      L = 49622 := by
  refine ⟨dhcNormalizedWeight_sum, dhcNormalizedWeight_mul, dhcNormalizedWeight_gcd, fun L ↦ ?_⟩
  obtain ⟨L₀, _hL₀, huniq⟩ :=
    existsUnique_latticeScale (by decide : 0 < 80) dhcNormalizedWeight_pos
  have h49622 : 0 < (49622 : ℚ) ∧
      (∀ i : Fin 80, ∃ k : ℕ+, dhcNormalizedWeight i * 49622 = (k : ℚ)) ∧
      Finset.univ.gcd (fun i : Fin 80 ↦ (dhcNormalizedWeight i * 49622).num.toNat) = 1 :=
    ⟨by norm_num, fun i ↦ ⟨⟨dhcTypicalNumerator i, dhcTypicalNumerator_pos i⟩,
      dhcNormalizedWeight_mul i⟩, dhcNormalizedWeight_gcd⟩
  have hL₀_eq : (49622 : ℚ) = L₀ := huniq 49622 h49622
  constructor
  · intro hL
    exact (huniq L hL).trans hL₀_eq.symm
  · rintro rfl
    exact h49622

end Table1LatticeScale

end Papers.arxiv_2606_29835

end
