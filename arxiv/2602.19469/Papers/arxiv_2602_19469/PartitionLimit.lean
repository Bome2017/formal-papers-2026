module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.GaussianHamiltonian
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Multinomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Sparse Scaling Limit and Partition Stability

Formalizes the sparse Poisson-jump scaling limit and $\alpha \to 1^-$ partition stability
analysis from Subsection 4.6 (`\label{mult:133}`, and lines 1772–1810) of
Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `sparseCoordProb`, `sparseStepDist`, `groupedEigenval_sparseStepDist`,
  `tendsto_groupedEigenval_sparseStepDist_uniform`, `tendsto_groupedEigenval_sparseStepDist`:
  sparse Poisson-jump family and uniform convergence to $\exp(-|z|)$ (lines 1772–1779).
- `multinomial_uniform_wlln`, `tendsto_multinomial_expectation_of_uniform`, `truncatedSparseZ`,
  `tendsto_expectation_two_div_q_pow_log_partitionFunction`,
  `tendsto_expectation_two_div_q_pow_log_partitionFunction_sparse`,
  `tendsto_two_div_q_pow_log_partitionFunction_sparse`: multinomial Chebyshev WLLN and
  quenched random-environment free-energy limit (`mult:133`, `final:88`, lines 1761–1797).
- `limitNegLogIntegrand`, `neg_log_one_sub_exp_neg_bounds`,
  `tendsto_lintegral_neg_log_within_Iio_one`, `lintegral_limitNegLogIntegrand_lt_top_iff`,
  `condition_1234_convergence_iff`, `condition_1234_convergence_iff_of_integrable`,
  `condition_1234_convergence_iff_of_pos_ae`, `condition_1234_divergence`: $\alpha \to 1^-$
  monotone convergence and stability criteria (lines 1798–1810).

## Source correspondence

- `GaussianCircle21SPARevision.tex` Subsection 4.6 lines 1738–1810 (`\label{mult:133}` at line
  1761, `\label{final:88}` at line 1796, and stability at lines 1798–1810).

## Formalization notes

- Lines 1772–1797 simplify
  $\frac{1}{q}\sum_{k=1}^{q-1}(-|z| + \sum_{j=1}^{q-1} z_j \theta_k^j)$ to $-\frac{2q-1}{q}|z|$;
  its true value is $-|z|$, proved directly here via `sum_rootOfUnityPow_mul_eq_ite`.
- Line 1810 omits $|Z| > 0$ a.e. and upper-tail integrability: `condition_1234_convergence_iff`
  proves stability holds iff $0 < |Z|$ a.e. and `max (-Real.log |Z|) 0` is integrable, while
  `condition_1234_convergence_iff_of_integrable` assumes `Integrable |Z| P` (which bounds
  $\max(\log |Z|, 0)$) to obtain equivalence with `(0 < |Z| a.e.) ∧ Integrable (-Real.log |Z|) P`.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter MeasureTheory

public section

/-! ### 1. Sparse Poisson-Jump Regime (`GaussianCircle21SPARevision.tex:1772-1779`) -/

private lemma prod_zmod_ne_zero_local {q : ℕ} [NeZero q] {M : Type*} [CommMonoid M]
    (f : ZMod q → M) :
    ∏ j : ZMod q, f j = f 0 * ∏ k : {k : ZMod q // k ≠ 0}, f k.1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  congr 1
  refine Finset.prod_bij
    (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finallimit_exponent_identity_aux {q : ℕ} [NeZero q]
    (z : {k : ZMod q // k ≠ 0} → ℂ) :
    (q : ℂ)⁻¹ * ∑ k : {k : ZMod q // k ≠ 0},
      (-(∑ j : {k : ZMod q // k ≠ 0}, z j) +
        ∑ j : {k : ZMod q // k ≠ 0}, z j * rootOfUnityPow q (j.1 * k.1)) =
      -∑ j : {k : ZMod q // k ≠ 0}, z j := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hq1 : 1 ≤ q := NeZero.pos q
  have hcard : (Fintype.card {k : ZMod q // k ≠ 0} : ℂ) = (q : ℂ) - 1 := by
    have hsum1 := sum_zmod_ne_zero (fun _ : ZMod q ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at hsum1
    have hsub : Fintype.card {k : ZMod q // k ≠ 0} = q - 1 := by
      have : Fintype.card {k : ZMod q // k ≠ 0} = ∑ _k : {k : ZMod q // k ≠ 0}, 1 := by simp
      omega
    rw [hsub, Nat.cast_sub hq1, Nat.cast_one]
  have hroot_sum : ∀ j : {k : ZMod q // k ≠ 0},
      ∑ k : {k : ZMod q // k ≠ 0}, rootOfUnityPow q (j.1 * k.1) = -1 := fun j ↦ by
    have h := sum_rootOfUnityPow_mul_eq_ite j.1
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 j.2), sum_zmod_ne_zero, mul_zero,
      rootOfUnityPow_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hcross : ∑ k : {k : ZMod q // k ≠ 0},
        ∑ j : {k : ZMod q // k ≠ 0}, z j * rootOfUnityPow q (j.1 * k.1) =
      -∑ j : {k : ZMod q // k ≠ 0}, z j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hroot_sum, mul_neg_one, Finset.sum_neg_distrib]
  rw [hcross, show ((q : ℂ) - 1) * (-∑ j : {k : ZMod q // k ≠ 0}, z j) +
      -∑ j : {k : ZMod q // k ≠ 0}, z j = -(q : ℂ) * ∑ j : {k : ZMod q // k ≠ 0}, z j by ring]
  field_simp [hq0]

/-- Single-coordinate step probability for the sparse Poisson-jump family with parameter vector
`z`: $p^{(d)}(j) = z_j / d$ for $j \neq 0$ and $p^{(d)}(0) = 1 - |z|/d$. -/
noncomputable def sparseCoordProb {q : ℕ} [NeZero q] (d : ℕ)
    (z : {k : ZMod q // k ≠ 0} → ℝ) (j : ZMod q) : ℝ :=
  if hj : j = 0 then 1 - (∑ k : {k : ZMod q // k ≠ 0}, z k) / (d : ℝ) else z ⟨j, hj⟩ / (d : ℝ)

theorem sparseCoordProb_def {q : ℕ} [NeZero q] (d : ℕ)
    (z : {k : ZMod q // k ≠ 0} → ℝ) (j : ZMod q) :
    sparseCoordProb d z j =
      if hj : j = 0 then 1 - (∑ k : {k : ZMod q // k ≠ 0}, z k) / (d : ℝ)
      else z ⟨j, hj⟩ / (d : ℝ) := (rfl)

@[simp]
theorem sparseCoordProb_zero {q : ℕ} [NeZero q] (d : ℕ) (z : {k : ZMod q // k ≠ 0} → ℝ) :
    sparseCoordProb d z 0 = 1 - (∑ k : {k : ZMod q // k ≠ 0}, z k) / (d : ℝ) := by
  simp [sparseCoordProb_def]

@[simp]
theorem sparseCoordProb_of_ne_zero {q : ℕ} [NeZero q] (d : ℕ) (z : {k : ZMod q // k ≠ 0} → ℝ)
    {j : ZMod q} (hj : j ≠ 0) :
    sparseCoordProb d z j = z ⟨j, hj⟩ / (d : ℝ) := by
  simp [sparseCoordProb_def, hj]

private lemma sparseCoordProb_nonneg {q d : ℕ} [NeZero q] (hd : 1 ≤ d)
    {z : {k : ZMod q // k ≠ 0} → ℝ} (hz_nn : ∀ k, 0 ≤ z k)
    (hz_le : ∑ k : {k : ZMod q // k ≠ 0}, z k ≤ d) (j : ZMod q) :
    0 ≤ sparseCoordProb d z j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [sparseCoordProb_def]
  split_ifs with hj
  · rw [sub_nonneg, div_le_one hd_pos]; exact hz_le
  · exact div_nonneg (hz_nn _) hd_pos.le

private lemma sum_sparseCoordProb {q d : ℕ} [NeZero q] (z : {k : ZMod q // k ≠ 0} → ℝ) :
    ∑ j : ZMod q, sparseCoordProb d z j = 1 := by
  rw [sum_zmod_ne_zero, sparseCoordProb_zero]
  have hsub : ∑ k : {k : ZMod q // k ≠ 0}, sparseCoordProb d z k.1 =
      (∑ k : {k : ZMod q // k ≠ 0}, z k) / (d : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ sparseCoordProb_of_ne_zero d z k.2
  rw [hsub, sub_add_cancel]

/-- Product sparse Poisson-jump step distribution $p^{(d)}(v) = \prod_{i=1}^d p^{(d)}(v_i)$
on $\mathbb{Z}_q^d$. -/
noncomputable def sparseStepDist {q : ℕ} [NeZero q] (d : ℕ)
    (z : {k : ZMod q // k ≠ 0} → ℝ) (v : Fin d → ZMod q) : ℝ :=
  ∏ i : Fin d, sparseCoordProb d z (v i)

theorem sparseStepDist_def {q : ℕ} [NeZero q] (d : ℕ) (z : {k : ZMod q // k ≠ 0} → ℝ) :
    sparseStepDist d z = fun v ↦ ∏ i : Fin d, sparseCoordProb d z (v i) := (rfl)

@[simp]
theorem sparseStepDist_apply {q : ℕ} [NeZero q] (d : ℕ)
    (z : {k : ZMod q // k ≠ 0} → ℝ) (v : Fin d → ZMod q) :
    sparseStepDist d z v = ∏ i : Fin d, sparseCoordProb d z (v i) := (rfl)

/-- Exchangeable probability distribution instance for `sparseStepDist d z` when `0 ≤ z` and
$|z| \le d$. -/
theorem isExchangeableProbDist_sparseStepDist {q d : ℕ} [NeZero q] (hd : 1 ≤ d)
    {z : {k : ZMod q // k ≠ 0} → ℝ} (hz_nn : ∀ k, 0 ≤ z k)
    (hz_le : ∑ k : {k : ZMod q // k ≠ 0}, z k ≤ d) :
    IsExchangeableProbDist q d (sparseStepDist d z) := by
  rw [isExchangeableProbDist_iff]
  refine ⟨?_, fun σ v ↦ ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun v ↦ Finset.prod_nonneg fun i _ ↦
      sparseCoordProb_nonneg hd hz_nn hz_le (v i), ?_⟩
    simp_rw [sparseStepDist_apply]
    rw [← Fintype.prod_sum (fun (_i : Fin d) (u : ZMod q) ↦ sparseCoordProb d z u)]
    simp_rw [sum_sparseCoordProb, Finset.prod_const, one_pow]
  · simp_rw [sparseStepDist_apply, Function.comp_apply]
    exact Equiv.prod_comp σ (fun i ↦ sparseCoordProb d z (v i))

/-- Symmetry of the transition matrix induced by `sparseStepDist d z` under `z (-k) = z k`. -/
theorem isSymm_sparseTransitionMatrix {q d : ℕ} [NeZero q]
    {z : {k : ZMod q // k ≠ 0} → ℝ}
    (hz_symm : ∀ k : {k : ZMod q // k ≠ 0}, z ⟨-k.1, neg_ne_zero.mpr k.2⟩ = z k) :
    (Matrix.of (fun x y : Fin d → ZMod q ↦ sparseStepDist d z (y - x))).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.of_apply, sparseStepDist_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, (neg_sub (y i) (x i)).symm]
  by_cases hij : y i - x i = 0
  · simp [hij]
  · rw [sparseCoordProb_of_ne_zero d z hij, sparseCoordProb_of_ne_zero d z (neg_ne_zero.mpr hij),
      hz_symm ⟨y i - x i, hij⟩]

private lemma charFuncZMod_sparseStepDist {q d : ℕ} [NeZero q] (hd : 1 ≤ d)
    (z : {k : ZMod q // k ≠ 0} → ℝ) (r : Fin d → ZMod q) :
    charFuncZMod (sparseStepDist d z) r =
      ∏ k : {k : ZMod q // k ≠ 0},
        (1 + (-(∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ)) +
          ∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ) * rootOfUnityPow q (j.1 * k.1)) / (d : ℂ)) ^
          (nonzeroCounts r k) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ZMod q → ℂ := fun a ↦
    ∑ u : ZMod q, (sparseCoordProb d z u : ℂ) * rootOfUnityPow q (u * a)
  have hφ0 : φ 0 = 1 := by
    simp only [φ, mul_zero, rootOfUnityPow_zero, mul_one, ← Complex.ofReal_sum,
      sum_sparseCoordProb, Complex.ofReal_one]
  have hφk : ∀ k : {k : ZMod q // k ≠ 0},
      φ k.1 = 1 + (-(∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ)) +
        ∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ) * rootOfUnityPow q (j.1 * k.1)) / (d : ℂ) := by
    intro k
    dsimp only [φ]
    rw [sum_zmod_ne_zero, sparseCoordProb_zero, zero_mul, rootOfUnityPow_zero, mul_one]
    have hrest : ∑ j : {k : ZMod q // k ≠ 0},
          (sparseCoordProb d z j.1 : ℂ) * rootOfUnityPow q (j.1 * k.1) =
        (∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ) * rootOfUnityPow q (j.1 * k.1)) / (d : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sparseCoordProb_of_ne_zero d z j.2]; push_cast; ring
    rw [hrest]; push_cast; field_simp [hdC]; ring
  have hprod : charFuncZMod (sparseStepDist d z) r = ∏ i : Fin d, φ (r i) := by
    rw [charFuncZMod_def]
    have hterm : ∀ v : Fin d → ZMod q,
        (sparseStepDist d z v : ℂ) * rootOfUnityPow q (innerZMod v r) =
        ∏ i : Fin d, (sparseCoordProb d z (v i) : ℂ) * rootOfUnityPow q (v i * r i) := fun v ↦ by
      rw [sparseStepDist_apply, Complex.ofReal_prod, rootOfUnityPow_innerZMod_eq_prod,
        ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum
      (fun i u ↦ (sparseCoordProb d z u : ℂ) * rootOfUnityPow q (u * r i))).symm
  rw [hprod]
  have hfib : ∏ i : Fin d, φ (r i) = ∏ j : ZMod q, φ j ^ (counts r j) := by
    have huni : (Finset.univ : Finset (Fin d)) =
        Finset.univ.biUnion (fun j : ZMod q ↦ Finset.univ.filter fun i : Fin d ↦ r i = j) := by
      ext i; simp
    conv_lhs => rw [huni]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.prod_const, counts_apply]
    · exact fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  rw [hfib, prod_zmod_ne_zero_local, hφ0, one_pow, one_mul]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hφk k, counts_apply, nonzeroCounts_apply]

/-- Closed-form grouped eigenvalue $\kappa_l^{(d)}$ of the sparse Poisson-jump walk
(`GaussianCircle21SPARevision.tex:1774-1779`). -/
theorem groupedEigenval_sparseStepDist {q d : ℕ} [NeZero q] (hd : 1 ≤ d)
    (z : {k : ZMod q // k ≠ 0} → ℝ) {l : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    groupedEigenval (sparseStepDist d z) l =
      ∏ k : {k : ZMod q // k ≠ 0},
        (1 + (-(∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ)) +
          ∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ) * rootOfUnityPow q (j.1 * k.1)) / (d : ℂ)) ^
          (l k) := by
  rw [groupedEigenval_def, dite_eq_left_of_eq_true (eq_true hl), charFuncZMod_sparseStepDist hd z,
    nonzeroCounts_canonicalIndexVec l hl]

/-- Unit norm bound for the discrete Fourier characteristic function of any probability
distribution on $\mathbb{Z}_q^d$. -/
theorem abs_charFuncZMod_le_one {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : ProbabilityTheory.IsProbDist p) (r : Fin d → ZMod q) :
    ‖charFuncZMod p r‖ ≤ 1 := by
  have hp' := ProbabilityTheory.isProbDist_iff.mp hp
  rw [charFuncZMod_def]
  calc ‖∑ v : Fin d → ZMod q, (p v : ℂ) * rootOfUnityPow q (innerZMod v r)‖
      ≤ ∑ v : Fin d → ZMod q, ‖(p v : ℂ) * rootOfUnityPow q (innerZMod v r)‖ :=
        norm_sum_le _ _
    _ = ∑ v : Fin d → ZMod q, p v := Finset.sum_congr rfl fun v _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp'.1 v),
          norm_rootOfUnityPow, mul_one]
    _ = 1 := hp'.2

/-- Real-part bound $|\mathrm{Re}(\kappa_l)| \le 1$ for any probability distribution $p$. -/
theorem abs_re_groupedEigenval_le_one {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    |(groupedEigenval p l).re| ≤ 1 := by
  rw [groupedEigenval_def]
  split_ifs with hl
  · exact (Complex.abs_re_le_norm _).trans (abs_charFuncZMod_le_one hp _)
  · simp

/-- Uniform convergence of `groupedEigenval (sparseStepDist d z) (restrictNonzero lPlus)` on
typical $\delta$-neighborhoods of $1/q$ (`GaussianCircle21SPARevision.tex:1772-1779`, repaired
limit $\exp(-|z|)$). -/
theorem tendsto_groupedEigenval_sparseStepDist_uniform {q : ℕ} [NeZero q]
    (z : {k : ZMod q // k ≠ 0} → ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∃ D : ℕ, ∀ d ≥ D,
      ∀ lPlus ∈ Finset.piAntidiag Finset.univ d,
        (∀ j : ZMod q, |(lPlus j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ) →
        ‖groupedEigenval (sparseStepDist d z) (restrictNonzero lPlus) -
          (Real.exp (-∑ j : {k : ZMod q // k ≠ 0}, z j) : ℂ)‖ < ε := by
  let c : {k : ZMod q // k ≠ 0} → ℂ := fun k ↦
    -(∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ)) +
      ∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ) * rootOfUnityPow q (j.1 * k.1)
  let target : ℂ := -∑ j : {k : ZMod q // k ≠ 0}, (z j : ℂ)
  have hexp_target : Complex.exp target = (Real.exp (-∑ j : {k : ZMod q // k ≠ 0}, z j) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; simp [target]
  have hsum_target : ∑ k : {k : ZMod q // k ≠ 0}, (q : ℂ)⁻¹ * c k = target := by
    rw [← Finset.mul_sum]; exact finallimit_exponent_identity_aux (fun j ↦ (z j : ℂ))
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp
    (Complex.continuous_exp.continuousAt (x := target)).tendsto ε hε
  let M : ℝ := 1 + ∑ k : {k : ZMod q // k ≠ 0}, (‖c k‖ + 1)
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ by positivity)
  let δ : ℝ := η / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hlog_lim : ∀ k : {k : ZMod q // k ≠ 0},
      Tendsto (fun d : ℕ ↦ (d : ℂ) * Complex.log (1 + c k / (d : ℂ))) atTop (𝓝 (c k)) := fun k ↦
    Complex.tendsto_nat_mul_log_one_add_of_tendsto (Tendsto.congr'
      ((eventually_ge_atTop 1).mono fun d hd ↦
        (mul_div_cancel₀ (c k) (Nat.cast_ne_zero.mpr (by omega))).symm)
      tendsto_const_nhds)
  have hD_k : ∀ k : {k : ZMod q // k ≠ 0}, ∃ Dk : ℕ, ∀ d ≥ Dk,
      1 ≤ d ∧ ‖c k / (d : ℂ)‖ < 1 ∧
      ‖(d : ℂ) * Complex.log (1 + c k / (d : ℂ))‖ ≤ ‖c k‖ + 1 ∧
      ‖(q : ℂ)⁻¹ * ((d : ℂ) * Complex.log (1 + c k / (d : ℂ)) - c k)‖ <
        η / (2 * ((q : ℝ) + 1)) := by
    intro k
    have hdiv0 : Tendsto (fun d : ℕ ↦ ‖c k / (d : ℂ)‖) atTop (𝓝 0) := by
      rw [show (fun d : ℕ ↦ ‖c k / (d : ℂ)‖) = fun d : ℕ ↦ ‖c k‖ / (d : ℝ) from
        funext fun d ↦ by simp]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun d : ℕ ↦
        ‖(q : ℂ)⁻¹ * ((d : ℂ) * Complex.log (1 + c k / (d : ℂ)) - c k)‖) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, norm_zero] using
        ((tendsto_const_nhds (x := (q : ℂ)⁻¹)).mul
          ((hlog_lim k).sub (tendsto_const_nhds (x := c k)))).norm
    exact Filter.eventually_atTop.mp ((eventually_ge_atTop 1).and
      ((hdiv0.eventually (Iio_mem_nhds zero_lt_one)).and
        (((hlog_lim k).norm.eventually (Iic_mem_nhds (lt_add_one ‖c k‖))).and
          (h0.eventually (Iio_mem_nhds (by positivity))))))
  choose Dk hDk using hD_k
  refine ⟨δ, hδ_pos, 1 + Finset.univ.sup Dk, fun d hd lPlus hlPlus hball ↦ ?_⟩
  have hd_Dk : ∀ k : {k : ZMod q // k ≠ 0}, Dk k ≤ d := fun k ↦
    le_trans (Finset.le_sup (Finset.mem_univ k)) (by omega)
  have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, restrictNonzero lPlus k ≤ d :=
    sum_restrictNonzero_le ((mem_piAntidiag_univ_iff lPlus d).mp hlPlus)
  have hpow_exp : groupedEigenval (sparseStepDist d z) (restrictNonzero lPlus) =
      Complex.exp (∑ k : {k : ZMod q // k ≠ 0},
        (restrictNonzero lPlus k : ℂ) * Complex.log (1 + c k / (d : ℂ))) := by
    rw [groupedEigenval_sparseStepDist (by omega) z hl_le, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hnorm_lt : ‖c k / (d : ℂ)‖ < 1 := (hDk k d (hd_Dk k)).2.1
    have hne : 1 + c k / (d : ℂ) ≠ 0 := fun h0 ↦ by
      have hceq : c k / (d : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hceq, norm_neg, norm_one] at hnorm_lt; exact lt_irrefl 1 hnorm_lt
    rw [Complex.exp_nat_mul, Complex.exp_log hne]
  rw [hpow_exp, ← hexp_target, ← Complex.dist_eq]
  apply hη
  rw [Complex.dist_eq, ← hsum_target, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k : {k : ZMod q // k ≠ 0},
      ‖(restrictNonzero lPlus k : ℂ) * Complex.log (1 + c k / (d : ℂ)) - (q : ℂ)⁻¹ * c k‖ ≤
        δ * (‖c k‖ + 1) + η / (2 * ((q : ℝ) + 1)) := by
    intro k
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdecomp : (restrictNonzero lPlus k : ℂ) * Complex.log (1 + c k / (d : ℂ)) -
          (q : ℂ)⁻¹ * c k =
        (((restrictNonzero lPlus k : ℂ) / (d : ℂ) - (q : ℂ)⁻¹) *
            ((d : ℂ) * Complex.log (1 + c k / (d : ℂ)))) +
          (q : ℂ)⁻¹ * ((d : ℂ) * Complex.log (1 + c k / (d : ℂ)) - c k) := by
      field_simp [hdC]; ring
    rw [hdecomp]
    have hdiff_ball : ‖(restrictNonzero lPlus k : ℂ) / (d : ℂ) - (q : ℂ)⁻¹‖ ≤ δ := by
      have hreal : ((restrictNonzero lPlus k : ℂ) / (d : ℂ) - (q : ℂ)⁻¹) =
          (((lPlus k.1 : ℝ) / (d : ℝ) - (q : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp [restrictNonzero_apply]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]; exact hball k.1
    have h1 := mul_le_mul hdiff_ball (hDk k d (hd_Dk k)).2.2.1 (norm_nonneg _) hδ_pos.le
    rw [← norm_mul] at h1
    exact (norm_add_le _ _).trans (add_le_add h1 (hDk k d (hd_Dk k)).2.2.2.le)
  have hcard_le : (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) ≤ (q : ℝ) := by
    have h1 : Fintype.card {k : ZMod q // k ≠ 0} ≤ Fintype.card (ZMod q) :=
      Fintype.card_subtype_le _
    rw [ZMod.card] at h1; exact_mod_cast h1
  calc ‖∑ k : {k : ZMod q // k ≠ 0},
          ((restrictNonzero lPlus k : ℂ) * Complex.log (1 + c k / (d : ℂ)) - (q : ℂ)⁻¹ * c k)‖
      ≤ ∑ k : {k : ZMod q // k ≠ 0},
          ‖(restrictNonzero lPlus k : ℂ) * Complex.log (1 + c k / (d : ℂ)) - (q : ℂ)⁻¹ * c k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : {k : ZMod q // k ≠ 0}, (δ * (‖c k‖ + 1) + η / (2 * ((q : ℝ) + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = δ * ∑ k : {k : ZMod q // k ≠ 0}, (‖c k‖ + 1) +
          (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) * (η / (2 * ((q : ℝ) + 1))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ < η / 2 + η / 2 := by
        have hpart1 : δ * ∑ k : {k : ZMod q // k ≠ 0}, (‖c k‖ + 1) < η / 2 := by
          calc δ * ∑ k : {k : ZMod q // k ≠ 0}, (‖c k‖ + 1)
              < δ * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) hδ_pos
            _ = η / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
        have hpart2 : (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) * (η / (2 * ((q : ℝ) + 1))) <
            η / 2 := by
          have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
          calc (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) * (η / (2 * ((q : ℝ) + 1)))
              < ((q : ℝ) + 1) * (η / (2 * ((q : ℝ) + 1))) :=
                mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = η / 2 := by field_simp [hq1]
        linarith
    _ = η := add_halves η

/-- **Pointwise sparse eigenvalue limit (`GaussianCircle21SPARevision.tex:1772-1779`, repaired
exponent $-|z|$)**: for any sequence $l^{(d)}$ with $\sum_{k \neq 0} l^{(d)}_k \le d$ and
$l^{(d)}_k / d \to 1/q$, $\kappa_{l^{(d)}}^{(d)} \to \exp(-|z|)$. -/
theorem tendsto_groupedEigenval_sparseStepDist {q : ℕ} [NeZero q]
    (z : {k : ZMod q // k ≠ 0} → ℝ) (lSeq : ℕ → {k : ZMod q // k ≠ 0} → ℕ)
    (hl_le : ∀ᶠ d in atTop, ∑ k : {k : ZMod q // k ≠ 0}, lSeq d k ≤ d)
    (hl_lim : ∀ k : {k : ZMod q // k ≠ 0},
      Tendsto (fun d : ℕ ↦ (lSeq d k : ℝ) / (d : ℝ)) atTop (𝓝 (q : ℝ)⁻¹)) :
    Tendsto (fun d : ℕ ↦ (groupedEigenval (sparseStepDist d z) (lSeq d)).re)
      atTop (𝓝 (Real.exp (-∑ k : {k : ZMod q // k ≠ 0}, z k))) := by
  have hsum_lim : Tendsto (fun d : ℕ ↦
      ((d - ∑ k : {k : ZMod q // k ≠ 0}, lSeq d k : ℕ) : ℝ) / (d : ℝ)) atTop (𝓝 (q : ℝ)⁻¹) := by
    have hq_sub : (q : ℝ)⁻¹ = 1 - ∑ _k : {k : ZMod q // k ≠ 0}, (q : ℝ)⁻¹ := by
      have h1 : (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) = (q : ℝ) - 1 := by
        have hsum1 := sum_zmod_ne_zero (fun _ : ZMod q ↦ (1 : ℕ))
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at hsum1
        have hcard : Fintype.card {k : ZMod q // k ≠ 0} = ∑ _k : {k : ZMod q // k ≠ 0}, 1 := by
          simp
        have hq1 : 1 ≤ q := NeZero.pos q
        have hsub : Fintype.card {k : ZMod q // k ≠ 0} = q - 1 := by omega
        rw [hsub, Nat.cast_sub hq1, Nat.cast_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      field_simp [hq0]; ring
    rw [hq_sub]
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ ↦ hl_lim k))
    filter_upwards [hl_le, eventually_ge_atTop 1] with d hle hd1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hle, Nat.cast_sum, ← Finset.sum_div, sub_div, div_self hd0]
  have hC : Tendsto (fun d : ℕ ↦ groupedEigenval (sparseStepDist d z) (lSeq d))
      atTop (𝓝 (Real.exp (-∑ k : {k : ZMod q // k ≠ 0}, z k) : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, D₀, hD₀⟩ := tendsto_groupedEigenval_sparseStepDist_uniform z ε hε
    have hball : ∀ᶠ d in atTop,
        ∀ j : ZMod q, |((extendZero d (lSeq d) j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹)| ≤ δ := by
      have h0 : ∀ᶠ d in atTop,
          |((extendZero d (lSeq d) 0 : ℝ) / (d : ℝ) - (q : ℝ)⁻¹)| ≤ δ := by
        have hlim0 : Tendsto (fun d : ℕ ↦
            |((d - ∑ k : {k : ZMod q // k ≠ 0}, lSeq d k : ℕ) : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|)
            atTop (𝓝 0) := by
          simpa only [sub_self, abs_zero] using
            (hsum_lim.sub (tendsto_const_nhds (x := (q : ℝ)⁻¹))).abs
        filter_upwards [hlim0.eventually (Iio_mem_nhds hδ_pos)] with d hd
        simpa [extendZero_zero] using hd.le
      have hk : ∀ k : {k : ZMod q // k ≠ 0}, ∀ᶠ d in atTop,
          |((extendZero d (lSeq d) k.1 : ℝ) / (d : ℝ) - (q : ℝ)⁻¹)| ≤ δ := fun k ↦ by
        have hlimk : Tendsto (fun d : ℕ ↦ |(lSeq d k : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|)
            atTop (𝓝 0) := by
          simpa only [sub_self, abs_zero] using
            ((hl_lim k).sub (tendsto_const_nhds (x := (q : ℝ)⁻¹))).abs
        filter_upwards [hlimk.eventually (Iio_mem_nhds hδ_pos)] with d hd
        simpa [extendZero_of_ne_zero d (lSeq d) k.2] using hd.le
      filter_upwards [h0, eventually_all.mpr hk] with d hd0 hdk j
      by_cases hj : j = 0
      · subst hj; exact hd0
      · exact hdk ⟨j, hj⟩
    obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop D₀).and (hl_le.and hball))
    refine ⟨D, fun d hd ↦ ?_⟩
    obtain ⟨hd0, hle, hball_d⟩ := hD d hd
    have hres := hD₀ d hd0 (extendZero d (lSeq d)) (extendZero_mem_piAntidiag hle) hball_d
    rw [restrictNonzero_extendZero] at hres
    rw [Complex.dist_eq]; exact hres
  exact (Complex.continuous_re.continuousAt.tendsto.comp hC).congr (fun _ ↦ rfl)

/-! ### 2. Multinomial Chebyshev WLLN and Free-Energy Limit (`mult:133`, `final:88`) -/

private lemma uniformStdSimplexZMod_weights_coe {q : ℕ} [NeZero q] (j : ZMod q) :
    ((uniformStdSimplexZMod q).weights j : ℝ) = (q : ℝ)⁻¹ := by
  let m : ZMod q → ℕ := Pi.single j 1
  have hm : ∑ i : ZMod q, m i = 1 := by simp [m, Pi.single_apply]
  have heq := uniformMultinomialProb_eq_multinomialMeasure_real (q := q) (d := 1) hm
  rw [uniformMultinomialProb_def, Nat.multinomial_single, Nat.cast_one, pow_one, one_div,
    TauCeti.Probability.multinomialMeasure_real_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hm h)] at heq
  have hprod_fact : ∏ i : ZMod q, ((m i).factorial : ℝ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = j <;> simp [m, hi]
  have hprod_w :
      ∏ i : ZMod q, ((uniformStdSimplexZMod q).weights i : ℝ) ^ m i =
        ((uniformStdSimplexZMod q).weights j : ℝ) := by
    rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [m, hi])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [m]
  rw [Nat.factorial_one, Nat.cast_one, hprod_fact, div_one, one_mul, hprod_w] at heq
  exact heq.symm

/-- **Multinomial Chebyshev Weak Law of Large Numbers**: under the uniform multinomial
distribution $\mathfrak{p}(l^+; d)$ on $\mathcal{P}_{d,q}$, for any $\delta > 0$ the mass
outside the $\delta$-cube around $(1/q, \dots, 1/q)$ vanishes as $d \to \infty$
(`GaussianCircle21SPARevision.tex:1761-1766`). -/
theorem multinomial_uniform_wlln (q : ℕ) [NeZero q] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun d : ℕ ↦
      ∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter
          (fun m : ZMod q → ℕ ↦ ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|),
        uniformMultinomialProb q d lPlus) atTop (𝓝 0) := by
  have hbound : ∀ᶠ d : ℕ in atTop,
      (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter
          (fun m : ZMod q → ℕ ↦ ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|),
        uniformMultinomialProb q d lPlus) ≤ (q : ℝ) / (δ ^ 2 * (d : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    let μ := TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)
    have hμ_prob : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure d (uniformStdSimplexZMod q)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hmeas_j : ∀ j : ZMod q, Measurable (fun m : ZMod q → ℕ ↦ (m j : ℝ)) := fun j ↦
      (measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp (measurable_pi_apply j)
    have hmean_j : ∀ j : ZMod q, μ[fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)] = (q : ℝ)⁻¹ := by
      intro j
      rw [show (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) = fun m ↦ (d : ℝ)⁻¹ * (m j : ℝ) from
        funext fun m ↦ div_eq_inv_mul _ _, integral_const_mul,
        TauCeti.Probability.integral_cast_apply_multinomialMeasure,
        uniformStdSimplexZMod_weights_coe]
      field_simp [hd0, hq0]
    have hvar_j : ∀ j : ZMod q, ProbabilityTheory.variance
        (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) μ ≤ (d : ℝ)⁻¹ := by
      intro j
      rw [show (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) = fun m ↦ (d : ℝ)⁻¹ * (m j : ℝ) from
        funext fun m ↦ div_eq_inv_mul _ _, ProbabilityTheory.variance_const_mul]
      have hcov : ProbabilityTheory.variance (fun m : ZMod q → ℕ ↦ (m j : ℝ)) μ =
          (d : ℝ) * ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2) := by
        rw [← ProbabilityTheory.covariance_self (hmeas_j j).aemeasurable,
          TauCeti.Probability.covariance_cast_apply_multinomialMeasure,
          uniformStdSimplexZMod_weights_coe]
        simp only [↓reduceIte]
        ring
      rw [hcov]
      have hq_inv_le : (q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2 ≤ 1 := by
        have hq_inv_one : (q : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos q)
        nlinarith [sq_nonneg ((q : ℝ)⁻¹), inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) q)]
      calc ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2))
          ≤ ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * 1) := by gcongr
        _ = (d : ℝ)⁻¹ := by field_simp [hd0]
    have hmem_j : ∀ j : ZMod q, MemLp (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) 2 μ := fun j ↦ by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp'
        (TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure
          d (uniformStdSimplexZMod q))
      have hm := (TauCeti.Probability.measurableEmbedding_multinomialToEuclidean
        (ι := ZMod q)).memLp_map_measure_iff.mp hcomp
      have hcoord : MemLp (fun m : ZMod q → ℕ ↦ (m j : ℝ)) 2 μ := by
        simpa [Function.comp_def, TauCeti.Probability.multinomialToEuclidean_apply] using hm
      simpa [div_eq_inv_mul] using hcoord.const_mul (d : ℝ)⁻¹
    have hcheb : ∀ j : ZMod q,
        μ.real {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|} ≤
          (δ ^ 2 * (d : ℝ))⁻¹ := fun j ↦ by
      have h := ProbabilityTheory.meas_ge_le_variance_div_sq (hmem_j j) hδ
      rw [hmean_j j] at h
      have hreal : μ.real {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|} ≤
          ProbabilityTheory.variance
            (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) μ / δ ^ 2 := by
        rw [MeasureTheory.measureReal_def]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        have hnn := div_nonneg
          (ProbabilityTheory.variance_nonneg (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) μ)
          (sq_nonneg δ)
        rwa [ENNReal.toReal_ofReal hnn] at hto
      calc μ.real {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|}
          ≤ ProbabilityTheory.variance
              (fun m : ZMod q → ℕ ↦ (m j : ℝ) / (d : ℝ)) μ / δ ^ 2 := hreal
        _ ≤ (d : ℝ)⁻¹ / δ ^ 2 := by gcongr; exact hvar_j j
        _ = (δ ^ 2 * (d : ℝ))⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
    let badSet : Set (ZMod q → ℕ) :=
      {m : ZMod q → ℕ | m ∈ Finset.piAntidiag Finset.univ d ∧
        ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|}
    have hsum_eq : ∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter
          (fun m : ZMod q → ℕ ↦ ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|),
          uniformMultinomialProb q d lPlus = μ.real badSet := by
      have hind := TauCeti.Probability.integral_multinomialMeasure
        (badSet.indicator (1 : (ZMod q → ℕ) → ℝ)) d (uniformStdSimplexZMod q)
      have hbad_eq : badSet = ↑(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d) ∩
          ⋃ j : ZMod q, {m : ZMod q → ℕ | δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|} := by
        ext m; simp [badSet]
      have hmeas : MeasurableSet badSet := by
        rw [hbad_eq]
        exact (Finset.measurableSet _).inter (MeasurableSet.iUnion fun j ↦
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (((hmeas_j j).div_const _).sub_const _)))
      have hind' : μ.real badSet = ∑ k ∈ Finset.piAntidiag Finset.univ d,
          TauCeti.Probability.multinomialWeightReal (uniformStdSimplexZMod q).weights k •
            badSet.indicator (1 : (ZMod q → ℕ) → ℝ) k := by
        rw [← MeasureTheory.integral_indicator_one hmeas]
        convert hind
      rw [hind', Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hbad : ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbad h]
        have hm_bad : m ∈ badSet := ⟨hm, hbad⟩
        change uniformMultinomialProb q d m =
          TauCeti.Probability.multinomialWeightReal (uniformStdSimplexZMod q).weights m •
            badSet.indicator (1 : (ZMod q → ℕ) → ℝ) m
        rw [Set.indicator_of_mem hm_bad, Pi.one_apply, smul_eq_mul, mul_one,
          TauCeti.Probability.multinomialWeightReal_def]
        have hw : ∏ j : ZMod q, ((uniformStdSimplexZMod q).weights j : ℝ) ^ m j =
            ((q : ℝ) ^ d)⁻¹ := by
          have h1 : ∀ j : ZMod q, ((uniformStdSimplexZMod q).weights j : ℝ) ^ m j =
              ((q : ℝ)⁻¹) ^ m j := fun j ↦ by rw [uniformStdSimplexZMod_weights_coe]
          simp_rw [h1, Finset.prod_pow_eq_pow_sum, (mem_piAntidiag_univ_iff m d).mp hm, inv_pow]
        rw [hw, uniformMultinomialProb_def, div_eq_mul_inv]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbad]
        change (0 : ℝ) =
          TauCeti.Probability.multinomialWeightReal (uniformStdSimplexZMod q).weights m •
            badSet.indicator (1 : (ZMod q → ℕ) → ℝ) m
        rw [Set.indicator_of_notMem (fun (h : m ∈ badSet) ↦ hbad h.2), smul_zero]
    have hsub_union : badSet ⊆ ⋃ j : ZMod q,
        {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|} := by
      rintro m ⟨_, j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, hj.le⟩
    calc ∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter
            (fun m : ZMod q → ℕ ↦ ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|),
            uniformMultinomialProb q d lPlus
        = μ.real badSet := hsum_eq
      _ ≤ μ.real (⋃ j : ZMod q,
            {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|}) :=
          MeasureTheory.measureReal_mono hsub_union
      _ ≤ ∑ j : ZMod q,
            μ.real {m : ZMod q → ℕ | δ ≤ |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|} :=
          MeasureTheory.measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : ZMod q, (δ ^ 2 * (d : ℝ))⁻¹ := Finset.sum_le_sum fun j _ ↦ hcheb j
      _ = (q : ℝ) / (δ ^ 2 * (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have hlim0 : Tendsto (fun d : ℕ ↦ (q : ℝ) / (δ ^ 2 * (d : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_pos hδ) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Filter.Eventually.of_forall fun d ↦
      Finset.sum_nonneg fun m _ ↦ uniformMultinomialProb_nonneg q d m) hbound

/-- Uniform multinomial expectation limit: any uniformly bounded sequence `fSeq d` converging
uniformly on $\delta$-balls around $(1/q, \dots, 1/q)$ to $L$ satisfies
$\sum_{l^+} \mathfrak{p}(l^+; d) f_d(l^+) \to L$. -/
theorem tendsto_multinomial_expectation_of_uniform (q : ℕ) [NeZero q]
    (fSeq : ℕ → (ZMod q → ℕ) → ℝ) (L M : ℝ)
    (hbound : ∀ d : ℕ, ∀ m ∈ Finset.piAntidiag Finset.univ d, |fSeq d m| ≤ M)
    (hunif : ∀ ε > 0, ∃ δ > 0, ∃ D : ℕ, ∀ d ≥ D,
      ∀ m ∈ Finset.piAntidiag Finset.univ d,
        (∀ j : ZMod q, |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ) → |fSeq d m - L| ≤ ε) :
    Tendsto (fun d : ℕ ↦
      ∑ lPlus ∈ Finset.piAntidiag Finset.univ d, uniformMultinomialProb q d lPlus * fSeq d lPlus)
      atTop (𝓝 L) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, D₀, hD₀⟩ := hunif (ε / 2) (by positivity)
  let C : ℝ := M + |L| + 1
  have hC_pos : 0 < C := by
    have hm0 : (0 : ZMod q → ℕ) ∈ Finset.piAntidiag Finset.univ 0 :=
      Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
    have h0 : 0 ≤ M := le_trans (abs_nonneg _) (hbound 0 0 hm0)
    have : 0 ≤ |L| := abs_nonneg _
    dsimp only [C]; linarith
  obtain ⟨D₁, hD₁⟩ := (Metric.tendsto_atTop.mp (multinomial_uniform_wlln q hδ_pos))
    (ε / (2 * C)) (by positivity)
  refine ⟨max D₀ D₁, fun d hd ↦ ?_⟩
  have hd0 : D₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : D₁ ≤ d := le_trans (le_max_right _ _) hd
  rw [Real.dist_eq]
  have hsub : (∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus * fSeq d lPlus) - L =
      ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus * (fSeq d lPlus - L) := by
    have hsum1 : L = ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus * L := by
      rw [← Finset.sum_mul, sum_uniformMultinomialProb, one_mul]
    conv_lhs => rhs; rw [hsum1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun lPlus _ ↦ by ring
  rw [hsub]
  let P : (ZMod q → ℕ) → Prop := fun m ↦ ∀ j : ZMod q, |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ
  have hnotP : (Finset.piAntidiag Finset.univ d).filter (fun m ↦ ¬ P m) =
      (Finset.piAntidiag Finset.univ d).filter
        (fun m ↦ ∃ j : ZMod q, δ < |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹|) := by
    ext m; simp only [Finset.mem_filter, P, not_forall, not_le]
  have hgood_sum_le : ∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter P,
      uniformMultinomialProb q d lPlus ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ ↦ uniformMultinomialProb_nonneg q d m)).trans_eq sum_uniformMultinomialProb
  have hbad_lt : ∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter (fun m ↦ ¬ P m),
      uniformMultinomialProb q d lPlus < ε / (2 * C) := by
    rw [hnotP]
    have h := hD₁ d hd1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
      uniformMultinomialProb_nonneg q d m)] at h
  calc |∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
          uniformMultinomialProb q d lPlus * (fSeq d lPlus - L)|
      ≤ ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
          |uniformMultinomialProb q d lPlus * (fSeq d lPlus - L)| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter P,
            uniformMultinomialProb q d lPlus * |fSeq d lPlus - L|) +
          (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter (fun m ↦ ¬ P m),
            uniformMultinomialProb q d lPlus * |fSeq d lPlus - L|) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag Finset.univ d) P]
        congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by
          rw [abs_mul, abs_of_nonneg (uniformMultinomialProb_nonneg q d m)]
    _ ≤ (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter P,
            uniformMultinomialProb q d lPlus * (ε / 2)) +
          (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter (fun m ↦ ¬ P m),
            uniformMultinomialProb q d lPlus * C) := by
        refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_) (Finset.sum_le_sum fun m hm ↦ ?_)
        · exact mul_le_mul_of_nonneg_left (hD₀ d hd0 m (Finset.mem_filter.mp hm).1
            (Finset.mem_filter.mp hm).2) (uniformMultinomialProb_nonneg q d m)
        · have htri : |fSeq d m - L| ≤ C := by
            have := (abs_sub (fSeq d m) L).trans
              (add_le_add (hbound d m (Finset.mem_filter.mp hm).1) le_rfl)
            dsimp only [C]; linarith
          exact mul_le_mul_of_nonneg_left htri (uniformMultinomialProb_nonneg q d m)
    _ ≤ 1 * (ε / 2) + (∑ lPlus ∈ (Finset.piAntidiag Finset.univ d).filter (fun m ↦ ¬ P m),
            uniformMultinomialProb q d lPlus) * C := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hgood_sum_le (by positivity)) le_rfl
    _ < ε / 2 + (ε / (2 * C)) * C := by rw [one_mul]; gcongr
    _ = ε := by field_simp [hC_pos.ne']; ring

private lemma abs_log_one_sub_mul_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : |x| ≤ 1) :
    |Real.log (1 - α * x)| ≤ -Real.log (1 - α) := by
  have hx' := abs_le.mp hx
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hlo : 1 - α ≤ 1 - α * x := by nlinarith
  have hhi : 1 - α * x ≤ 1 + α := by nlinarith
  have hpos_mid : 0 < 1 - α * x := lt_of_lt_of_le h1α_pos hlo
  have hlog_lo : Real.log (1 - α) ≤ Real.log (1 - α * x) := Real.log_le_log h1α_pos hlo
  have hlog_hi : Real.log (1 - α * x) ≤ Real.log (1 + α) := Real.log_le_log hpos_mid hhi
  have hsum_nonpos : Real.log (1 - α) + Real.log (1 + α) ≤ 0 := by
    rw [← Real.log_mul h1α_pos.ne' (by linarith)]
    exact Real.log_nonpos (by nlinarith) (by nlinarith [sq_nonneg α])
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma neg_log_one_sub_mul_exp_neg_nonneg {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 ≤ r) :
    0 ≤ -Real.log (1 - α * Real.exp (-r)) := by
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos _
  have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hpos : 0 < 1 - α * Real.exp (-r) := by nlinarith
  have hle1 : 1 - α * Real.exp (-r) ≤ 1 := by nlinarith
  linarith [Real.log_nonpos hpos.le hle1]

private lemma integrable_neg_log_one_sub_mul_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun ω ↦ -Real.log (1 - α * Real.exp (-R ω))) P := by
  refine Integrable.of_bound ?_ (-Real.log (1 - α)) ?_
  · exact (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.sub (aemeasurable_const.mul
        (Real.continuous_exp.measurable.comp_aemeasurable hR_meas.neg)))).aestronglyMeasurable.neg
  · filter_upwards [hR_nn] with ω hnn
    have habs : |Real.exp (-R ω)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
    rw [Real.norm_eq_abs, abs_neg]; exact abs_log_one_sub_mul_le hα0 hα1 habs

private lemma isStochasticMatrix_of_isProbDist {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsStochasticMatrix
      (Matrix.of (fun x y : Fin d → ZMod q ↦ p (y - x))) := by
  have hp' := ProbabilityTheory.isProbDist_iff.mp hp
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun x y ↦ hp'.1 (y - x), fun x ↦ ?_⟩
  calc ∑ y : Fin d → ZMod q, Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a)) x y
      = ∑ y : Fin d → ZMod q, p (y - x) := rfl
    _ = ∑ v : Fin d → ZMod q, p v := Equiv.sum_comp (Equiv.subRight x) p
    _ = 1 := hp'.2

private lemma charFuncZMod_im_eq_zero_of_symm {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ}
    (hp_symm : (Matrix.of (fun x y : Fin d → ZMod q ↦ p (y - x))).IsSymm)
    (r : Fin d → ZMod q) :
    (charFuncZMod p r).im = 0 := by
  let P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ := Matrix.of fun x y ↦ p (y - x)
  have hcirc : ∀ x y, circulantKernel (charFuncZMod p) x y = (P x y : ℂ) :=
    fun x y ↦ circulantKernel_of_charFuncZMod p x y
  exact (circulantKernel_symm_iff_real (charFuncZMod p) P hcirc).mp
    (fun x y ↦ (hp_symm.apply x y).symm) r

/-- **General Quenched Random-Environment `final:88`
(`GaussianCircle21SPARevision.tex:1792-1797`)**:
for any exchangeable random step family `(pSeq d ω)` satisfying the uniform-on-$\delta$-balls
convergence to `exp (-absZ ω)`,
$\lim_{d\to\infty} \mathbb{E}[\frac{2}{q^d} \log Z_d] =
\log\left(\frac{2\pi\alpha}{\beta}\right) + \mathbb{E}[-\log(1 - \alpha e^{-|Z|})]$. -/
theorem tendsto_expectation_two_div_q_pow_log_partitionFunction {q : ℕ} [NeZero q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (pSeq : (d : ℕ) → Ω → (Fin d → ZMod q) → ℝ) (absZ : Ω → ℝ)
    (hp_exch : ∀ d ≥ 1, ∀ ω, IsExchangeableProbDist q d (pSeq d ω))
    (hp_symm : ∀ d ≥ 1, ∀ ω,
      (Matrix.of (fun x y : Fin d → ZMod q ↦ pSeq d ω (y - x))).IsSymm)
    (hp_meas : ∀ d ≥ 1, ∀ v : Fin d → ZMod q, AEStronglyMeasurable (fun ω ↦ pSeq d ω v) P)
    (habsZ_nn : ∀ᵐ ω ∂P, 0 ≤ absZ ω) (habsZ_meas : AEStronglyMeasurable absZ P)
    (hfinallimit : ∀ᵐ ω ∂P, ∀ ε > 0, ∃ δ > 0, ∃ D : ℕ, ∀ d ≥ D,
      ∀ lPlus ∈ Finset.piAntidiag Finset.univ d,
        (∀ j : ZMod q, |(lPlus j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ) →
        |(groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re - Real.exp (-absZ ω)| ≤ ε)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Tendsto (fun d : ℕ ↦
      ∫ ω, (2 / (q : ℝ) ^ d) * Real.log
        (partitionFunction (Matrix.of (fun x y : Fin d → ZMod q ↦ pSeq d ω (y - x))) α β) ∂P)
      atTop
      (𝓝 (Real.log (2 * Real.pi * α / β) +
        ∫ ω, -Real.log (1 - α * Real.exp (-absZ ω)) ∂P)) := by
  let F : ℕ → Ω → ℝ := fun d ω ↦
    (2 / (q : ℝ) ^ d) * Real.log
      (partitionFunction (Matrix.of (fun x y : Fin d → ZMod q ↦ pSeq d ω (y - x))) α β)
  let f : Ω → ℝ := fun ω ↦ Real.log (2 * Real.pi * α / β) - Real.log (1 - α * Real.exp (-absZ ω))
  let M : ℝ := |Real.log (2 * Real.pi * α / β)| + (-Real.log (1 - α))
  have hrew : ∀ d ≥ 1, ∀ ω, F d ω = Real.log (2 * Real.pi * α / β) -
      ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus *
          Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re) :=
    fun d hd1 ω ↦ two_div_q_pow_log_partitionFunction_eq (hp_exch d hd1 ω) _ (hp_symm d hd1 ω)
      (isStochasticMatrix_of_isProbDist (hp_exch d hd1 ω).isProbDist) (fun _ _ ↦ rfl)
      (fun r ↦ charFuncZMod_im_eq_zero_of_symm (hp_symm d hd1 ω) r) hα0 hα1 hβ
  have hF_meas : ∀ᶠ d in atTop, AEStronglyMeasurable (F d) P := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    rw [show F d = fun ω ↦ Real.log (2 * Real.pi * α / β) -
        ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
          uniformMultinomialProb q d lPlus *
            Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re) from
      funext (hrew d hd1)]
    refine aestronglyMeasurable_const.sub
      (Finset.aestronglyMeasurable_fun_sum _ fun lPlus hlPlus ↦ ?_)
    have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, restrictNonzero lPlus k ≤ d :=
      sum_restrictNonzero_le ((mem_piAntidiag_univ_iff lPlus d).mp hlPlus)
    have hκ_meas : AEStronglyMeasurable
        (fun ω ↦ (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re) P := by
      have hκ_eq : (fun ω ↦ (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re) =
          fun ω ↦ (∑ v : Fin d → ZMod q, (pSeq d ω v : ℂ) * rootOfUnityPow q
            (innerZMod v (canonicalIndexVec q d (restrictNonzero lPlus) hl_le))).re :=
        funext fun ω ↦ by
          rw [groupedEigenval_def, dite_eq_left_of_eq_true (eq_true hl_le), charFuncZMod_def]
      rw [hκ_eq]
      exact Complex.continuous_re.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hp_meas d hd1 v)).mul
            aestronglyMeasurable_const)
    exact aestronglyMeasurable_const.mul
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.sub
          (aemeasurable_const.mul hκ_meas.aemeasurable))).aestronglyMeasurable
  have hF_bound : ∀ᶠ d in atTop, ∀ᵐ ω ∂P, ‖F d ω‖ ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [hrew d hd1 ω, Real.norm_eq_abs]
    have hsum_le : |∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus *
          Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re)| ≤
        -Real.log (1 - α) := by
      calc |∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
              uniformMultinomialProb q d lPlus *
                Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re)|
          ≤ ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
              uniformMultinomialProb q d lPlus *
                |Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun lPlus _ ↦ by
              rw [abs_mul, abs_of_nonneg (uniformMultinomialProb_nonneg q d lPlus)])
        _ ≤ ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
              uniformMultinomialProb q d lPlus * (-Real.log (1 - α)) :=
            Finset.sum_le_sum fun lPlus _ ↦ mul_le_mul_of_nonneg_left
              (abs_log_one_sub_mul_le hα0 hα1
                (abs_re_groupedEigenval_le_one (hp_exch d hd1 ω).isProbDist _))
              (uniformMultinomialProb_nonneg q d lPlus)
        _ = -Real.log (1 - α) := by
            rw [← Finset.sum_mul, sum_uniformMultinomialProb, one_mul]
    exact (abs_sub _ _).trans (add_le_add le_rfl hsum_le)
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun d ↦ F d ω) atTop (𝓝 (f ω)) := by
    filter_upwards [habsZ_nn, hfinallimit] with ω hnn hlim
    have hexp_le1 : Real.exp (-absZ ω) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
    have h1αe_pos : 0 < 1 - α * Real.exp (-absZ ω) := by nlinarith
    have hlin : ContinuousAt (fun x : ℝ ↦ 1 - α * x) (Real.exp (-absZ ω)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.log (1 - α * x)) (Real.exp (-absZ ω)) :=
      hlin.log h1αe_pos.ne'
    let gSeq : ℕ → (ZMod q → ℕ) → ℝ := fun d lPlus ↦
      if 1 ≤ d then Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re)
      else 0
    have hg_bound : ∀ d : ℕ, ∀ m ∈ Finset.piAntidiag Finset.univ d,
        |gSeq d m| ≤ -Real.log (1 - α) := fun d m _ ↦ by
      dsimp only [gSeq]
      split_ifs with hd1
      · exact abs_log_one_sub_mul_le hα0 hα1
          (abs_re_groupedEigenval_le_one (hp_exch d hd1 ω).isProbDist _)
      · have : Real.log (1 - α) ≤ 0 := Real.log_nonpos (sub_pos.mpr hα1).le (by linarith)
        rw [abs_zero]; linarith
    have hg_unif : ∀ ε > 0, ∃ δ > 0, ∃ D : ℕ, ∀ d ≥ D,
        ∀ m ∈ Finset.piAntidiag Finset.univ d,
          (∀ j : ZMod q, |(m j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ) →
          |gSeq d m - Real.log (1 - α * Real.exp (-absZ ω))| ≤ ε := by
      intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto ε hε
      obtain ⟨δ, hδ_pos, D₀, hD₀⟩ := hlim (η / 2) (by positivity)
      refine ⟨δ, hδ_pos, max 1 D₀, fun d hd m hm hball ↦ ?_⟩
      have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
      rw [show gSeq d m =
          Real.log (1 - α * (groupedEigenval (pSeq d ω) (restrictNonzero m)).re) from
        ite_eq_left_iff.mpr fun hnot ↦ absurd hd1 hnot]
      have hκ := hD₀ d (le_trans (le_max_right _ _) hd) m hm hball
      exact (hη (show dist (groupedEigenval (pSeq d ω) (restrictNonzero m)).re
          (Real.exp (-absZ ω)) < η by rw [Real.dist_eq]; linarith)).le
    have hsum_tend := tendsto_multinomial_expectation_of_uniform q gSeq
      (Real.log (1 - α * Real.exp (-absZ ω))) (-Real.log (1 - α)) hg_bound hg_unif
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub hsum_tend)
    filter_upwards [eventually_ge_atTop 1] with d hd1
    rw [hrew d hd1 ω]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by simp [gSeq, hd1]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω ↦ M) hF_meas hF_bound (integrable_const M) hF_lim
  have hf_int := integrable_neg_log_one_sub_mul_exp_neg absZ habsZ_meas.aemeasurable
    habsZ_nn hα0 hα1
  have hint_f : ∫ ω, f ω ∂P =
      Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-absZ ω)) ∂P := by
    have hadd : f = fun ω ↦
        Real.log (2 * Real.pi * α / β) + (-Real.log (1 - α * Real.exp (-absZ ω))) :=
      funext fun ω ↦ sub_eq_add_neg _ _
    rw [hadd, integral_add (integrable_const _) hf_int, integral_const, probReal_univ, one_smul]
  rwa [← hint_f]

/-- Truncated sparse parameter vector agreeing with $Z(\omega)$ for all $d \ge |Z(\omega)|$ and
remaining a valid symmetric step distribution for all $d \ge 1$ and $\omega \in \Omega$. -/
noncomputable def truncatedSparseZ {q : ℕ} [NeZero q] {Ω : Type*} (d : ℕ)
    (Z : Ω → {k : ZMod q // k ≠ 0} → ℝ) (ω : Ω) : {k : ZMod q // k ≠ 0} → ℝ :=
  if ∑ k : {k : ZMod q // k ≠ 0}, Z ω k ≤ (d : ℝ) then Z ω else 0

theorem truncatedSparseZ_def {q : ℕ} [NeZero q] {Ω : Type*} (d : ℕ)
    (Z : Ω → {k : ZMod q // k ≠ 0} → ℝ) (ω : Ω) :
    truncatedSparseZ d Z ω =
      if ∑ k : {k : ZMod q // k ≠ 0}, Z ω k ≤ (d : ℝ) then Z ω else 0 := (rfl)

@[simp]
theorem truncatedSparseZ_apply {q : ℕ} [NeZero q] {Ω : Type*} (d : ℕ)
    (Z : Ω → {k : ZMod q // k ≠ 0} → ℝ) (ω : Ω) (k : {k : ZMod q // k ≠ 0}) :
    truncatedSparseZ d Z ω k =
      if ∑ j : {k : ZMod q // k ≠ 0}, Z ω j ≤ (d : ℝ) then Z ω k else 0 := by
  rw [truncatedSparseZ_def]; split_ifs <;> rfl

/-- **Canonical Non-Vacuous Random Sparse Poisson `final:88`**: for any measurable non-negative
symmetric random vector $Z : \Omega \to \mathbb{R}^{q-1}$ (possibly unbounded and without finite
moment assumptions), the quenched free-energy limit $\lim_{d \to \infty} \mathbb{E}[\frac{2}{q^d}
\log Z_d]$ equals $\log\left(\frac{2\pi\alpha}{\beta}\right) + \mathbb{E}[-\log(1 - \alpha
e^{-|Z|})]$. -/
theorem tendsto_expectation_two_div_q_pow_log_partitionFunction_sparse {q : ℕ} [NeZero q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → {k : ZMod q // k ≠ 0} → ℝ)
    (hZ_meas : ∀ k : {k : ZMod q // k ≠ 0}, AEStronglyMeasurable (fun ω ↦ Z ω k) P)
    (hZ_nn : ∀ ω k, 0 ≤ Z ω k)
    (hZ_symm : ∀ ω (k : {k : ZMod q // k ≠ 0}), Z ω ⟨-k.1, neg_ne_zero.mpr k.2⟩ = Z ω k)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Tendsto (fun d : ℕ ↦
      ∫ ω, (2 / (q : ℝ) ^ d) * Real.log (partitionFunction (Matrix.of
        (fun x y : Fin d → ZMod q ↦ sparseStepDist d (truncatedSparseZ d Z ω) (y - x))) α β) ∂P)
      atTop
      (𝓝 (Real.log (2 * Real.pi * α / β) +
        ∫ ω, -Real.log (1 - α * Real.exp (-∑ k : {k : ZMod q // k ≠ 0}, Z ω k)) ∂P)) := by
  let pSeq : (d : ℕ) → Ω → (Fin d → ZMod q) → ℝ :=
    fun d ω ↦ sparseStepDist d (truncatedSparseZ d Z ω)
  let absZ : Ω → ℝ := fun ω ↦ ∑ k : {k : ZMod q // k ≠ 0}, Z ω k
  have hp_exch : ∀ d ≥ 1, ∀ ω, IsExchangeableProbDist q d (pSeq d ω) := fun d hd1 ω ↦ by
    refine isExchangeableProbDist_sparseStepDist hd1 ?_ ?_
    · intro k; rw [truncatedSparseZ_apply]
      split_ifs
      · exact hZ_nn ω k
      · exact le_rfl
    · rw [truncatedSparseZ_def]
      split_ifs with hle
      · exact hle
      · simp
  have hp_symm : ∀ d ≥ 1, ∀ ω,
      (Matrix.of (fun x y : Fin d → ZMod q ↦ pSeq d ω (y - x))).IsSymm := fun d _ ω ↦ by
    refine isSymm_sparseTransitionMatrix fun k ↦ ?_
    rw [truncatedSparseZ_apply, truncatedSparseZ_apply]
    split_ifs
    · exact hZ_symm ω k
    · rfl
  have habsZ_meas : AEStronglyMeasurable absZ P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hZ_meas k
  have hp_meas : ∀ d ≥ 1, ∀ v : Fin d → ZMod q, AEStronglyMeasurable (fun ω ↦ pSeq d ω v) P := by
    intro d _ v
    have hset_meas : NullMeasurableSet {ω | absZ ω ≤ (d : ℝ)} P :=
      habsZ_meas.aemeasurable.nullMeasurable measurableSet_Iic
    have hcoord_meas : ∀ j : ZMod q,
        AEStronglyMeasurable (fun ω ↦ sparseCoordProb d (truncatedSparseZ d Z ω) j) P := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hfun : (fun ω ↦ sparseCoordProb d (truncatedSparseZ d Z ω) 0) =
            fun ω ↦ 1 - ({ω | absZ ω ≤ (d : ℝ)}.indicator absZ ω) / (d : ℝ) := by
          ext ω; rw [sparseCoordProb_zero, truncatedSparseZ_def, Set.indicator_apply]
          by_cases hle : absZ ω ≤ (d : ℝ) <;> simp [absZ, hle]
        rw [hfun]
        have hind : AEStronglyMeasurable ({ω | absZ ω ≤ (d : ℝ)}.indicator absZ) P :=
          habsZ_meas.indicator₀ hset_meas
        exact aestronglyMeasurable_const.sub
          ((continuous_id.div_const (d : ℝ)).comp_aestronglyMeasurable hind)
      · have hfun : (fun ω ↦ sparseCoordProb d (truncatedSparseZ d Z ω) j) =
            fun ω ↦ ({ω | absZ ω ≤ (d : ℝ)}.indicator (fun ω ↦ Z ω ⟨j, hj⟩) ω) / (d : ℝ) := by
          ext ω
          rw [sparseCoordProb_of_ne_zero d _ hj, truncatedSparseZ_apply, Set.indicator_apply]
          by_cases hle : absZ ω ≤ (d : ℝ) <;> simp [absZ, hle]
        rw [hfun]
        have hind : AEStronglyMeasurable
            ({ω | absZ ω ≤ (d : ℝ)}.indicator fun ω ↦ Z ω ⟨j, hj⟩) P :=
          (hZ_meas ⟨j, hj⟩).indicator₀ hset_meas
        exact (continuous_id.div_const (d : ℝ)).comp_aestronglyMeasurable hind
    rw [show (fun ω ↦ pSeq d ω v) =
        fun ω ↦ ∏ i : Fin d, sparseCoordProb d (truncatedSparseZ d Z ω) (v i) from
      funext fun ω ↦ sparseStepDist_apply d _ v]
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hcoord_meas (v i)
  have habsZ_nn : ∀ᵐ ω ∂P, 0 ≤ absZ ω :=
    Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ hZ_nn ω k
  have hfinallimit : ∀ᵐ ω ∂P, ∀ ε > 0, ∃ δ > 0, ∃ D : ℕ, ∀ d ≥ D,
      ∀ lPlus ∈ Finset.piAntidiag Finset.univ d,
        (∀ j : ZMod q, |(lPlus j : ℝ) / (d : ℝ) - (q : ℝ)⁻¹| ≤ δ) →
        |(groupedEigenval (pSeq d ω) (restrictNonzero lPlus)).re - Real.exp (-absZ ω)| ≤ ε := by
    refine Filter.Eventually.of_forall fun ω ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, D₀, hD₀⟩ := tendsto_groupedEigenval_sparseStepDist_uniform (Z ω) ε hε
    refine ⟨δ, hδ_pos, max D₀ ⌈absZ ω⌉₊, fun d hd lPlus hlPlus hball ↦ ?_⟩
    have hle : absZ ω ≤ (d : ℝ) :=
      (Nat.le_ceil (absZ ω)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hd))
    have htrunc : truncatedSparseZ d Z ω = Z ω :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot
    have hκ := hD₀ d (le_trans (le_max_left _ _) hd) lPlus hlPlus hball
    rw [show pSeq d ω = sparseStepDist d (Z ω) from by simp [pSeq, htrunc]]
    have hre_eq : (groupedEigenval (sparseStepDist d (Z ω)) (restrictNonzero lPlus)).re -
          Real.exp (-absZ ω) =
        (groupedEigenval (sparseStepDist d (Z ω)) (restrictNonzero lPlus) -
          (Real.exp (-absZ ω) : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [hre_eq]
    exact (Complex.abs_re_le_norm _).trans hκ.le
  exact tendsto_expectation_two_div_q_pow_log_partitionFunction pSeq absZ hp_exch hp_symm hp_meas
    habsZ_nn habsZ_meas hfinallimit hα0 hα1 hβ

/-- **Deterministic `final:88` (`GaussianCircle21SPARevision.tex:1792-1797`, repaired exponent
$-|z|$)**: for the symmetric sparse Poisson-jump family with weights `z`,
$\lim_{d \to \infty} \frac{2}{q^d} \log Z_d =
\log\left(\frac{2\pi\alpha}{\beta}\right) - \log\left(1 - \alpha e^{-|z|}\right)$. -/
theorem tendsto_two_div_q_pow_log_partitionFunction_sparse {q : ℕ} [NeZero q]
    (z : {k : ZMod q // k ≠ 0} → ℝ) (hz_nn : ∀ k, 0 ≤ z k)
    (hz_symm : ∀ k : {k : ZMod q // k ≠ 0}, z ⟨-k.1, neg_ne_zero.mpr k.2⟩ = z k)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Tendsto (fun d : ℕ ↦
      (2 / (q : ℝ) ^ d) * Real.log (partitionFunction
        (Matrix.of (fun x y : Fin d → ZMod q ↦ sparseStepDist d z (y - x))) α β))
      atTop
      (𝓝 (Real.log (2 * Real.pi * α / β) +
        (-Real.log (1 - α * Real.exp (-∑ k : {k : ZMod q // k ≠ 0}, z k))))) := by
  have h := tendsto_expectation_two_div_q_pow_log_partitionFunction_sparse
    (Ω := Unit) (P := Measure.dirac ()) (fun _ ↦ z)
    (fun _ ↦ aestronglyMeasurable_const) (fun _ k ↦ hz_nn k) (fun _ k ↦ hz_symm k) hα0 hα1 hβ
  simp only [integral_dirac] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop ⌈∑ k : {k : ZMod q // k ≠ 0}, z k⌉₊] with d hd
  have hle : ∑ k : {k : ZMod q // k ≠ 0}, z k ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have htrunc : truncatedSparseZ d (fun _ : Unit ↦ z) () = z := by
    rw [truncatedSparseZ_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot
  rw [htrunc]

/-! ### 3. Asymptotic Stability as $\alpha \to 1^-$ (`GaussianCircle21SPARevision.tex:1798-1810`) -/

/-- Extended-nonnegative integrand for the $\alpha \to 1^-$ limit of
$-\log(1 - \alpha e^{-r})$: equals `⊤` at $r = 0$ and `ENNReal.ofReal (-Real.log (1 - exp(-r)))`
for $r \neq 0$. -/
noncomputable def limitNegLogIntegrand (r : ℝ) : ℝ≥0∞ :=
  if r = 0 then ⊤ else ENNReal.ofReal (-Real.log (1 - Real.exp (-r)))

theorem limitNegLogIntegrand_def (r : ℝ) :
    limitNegLogIntegrand r =
      if r = 0 then ⊤ else ENNReal.ofReal (-Real.log (1 - Real.exp (-r))) := (rfl)

@[simp]
theorem limitNegLogIntegrand_zero : limitNegLogIntegrand 0 = ⊤ := by
  simp [limitNegLogIntegrand_def]

@[simp]
theorem limitNegLogIntegrand_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    limitNegLogIntegrand r = ENNReal.ofReal (-Real.log (1 - Real.exp (-r))) := by
  simp [limitNegLogIntegrand_def, hr]

private lemma measurable_limitNegLogIntegrand : Measurable limitNegLogIntegrand := by
  rw [show limitNegLogIntegrand =
      fun r : ℝ ↦ if r = 0 then ⊤ else ENNReal.ofReal (-Real.log (1 - Real.exp (-r))) from
    funext limitNegLogIntegrand_def]
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_log.comp (measurable_const.sub (Real.continuous_exp.measurable.comp
      measurable_neg))).neg

/-- Exact two-sided comparison for $r > 0$:
$\max(-\log r, 0) \le -\log(1 - e^{-r}) \le \max(-\log r, 0) + \log 2$
(`GaussianCircle21SPARevision.tex:1801-1805`). -/
theorem neg_log_one_sub_exp_neg_bounds {r : ℝ} (hr : 0 < r) :
    max (-Real.log r) 0 ≤ -Real.log (1 - Real.exp (-r)) ∧
      -Real.log (1 - Real.exp (-r)) ≤ max (-Real.log r) 0 + Real.log 2 := by
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have h1e_pos : 0 < 1 - Real.exp (-r) := sub_pos.mpr hexp_lt
  have h1e_le1 : 1 - Real.exp (-r) ≤ 1 := by linarith [Real.exp_pos (-r)]
  have h0_le : 0 ≤ -Real.log (1 - Real.exp (-r)) := by
    have := Real.log_nonpos h1e_pos.le h1e_le1; linarith
  have h1e_le_r : 1 - Real.exp (-r) ≤ r := by linarith [Real.one_sub_le_exp_neg r]
  have hneg_log_le : -Real.log r ≤ -Real.log (1 - Real.exp (-r)) := by
    have := Real.log_le_log h1e_pos h1e_le_r; linarith
  have hexp_neg_le : Real.exp (-r) ≤ (1 + r)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp r])
  have h1e_ge_frac : r / (1 + r) ≤ 1 - Real.exp (-r) := by
    have h1r : 0 < 1 + r := by linarith
    have hcalc : r / (1 + r) = 1 - (1 + r)⁻¹ := by field_simp [h1r.ne']; ring
    linarith
  refine ⟨max_le hneg_log_le h0_le, ?_⟩
  by_cases hr1 : r ≤ 1
  · have hr2_le : r / 2 ≤ 1 - Real.exp (-r) := by
      have h1r2 : 1 + r ≤ 2 := by linarith
      exact (by gcongr : r / 2 ≤ r / (1 + r)).trans h1e_ge_frac
    have hlog_ge : Real.log r - Real.log 2 ≤ Real.log (1 - Real.exp (-r)) := by
      rw [← Real.log_div hr.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) hr2_le
    linarith [le_max_left (-Real.log r) 0]
  · have hr_gt : 1 < r := lt_of_not_ge hr1
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 - Real.exp (-r) := by
      have h1r_pos : 0 < 1 + r := by linarith
      have hfrac : (1 / 2 : ℝ) ≤ r / (1 + r) := by
        rw [div_le_div_iff₀ (by norm_num) h1r_pos]; linarith
      exact hfrac.trans h1e_ge_frac
    have hlog_ge : -Real.log 2 ≤ Real.log (1 - Real.exp (-r)) := by
      rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      exact Real.log_le_log (by positivity) hhalf_le
    linarith [le_max_right (-Real.log r) 0]

private lemma monotone_neg_log_one_sub_mul {r : ℝ} (hr : 0 ≤ r) :
    ∀ ⦃α₁ α₂ : ℝ⦄, 0 < α₁ → α₁ ≤ α₂ → α₂ < 1 →
      -Real.log (1 - α₁ * Real.exp (-r)) ≤ -Real.log (1 - α₂ * Real.exp (-r)) := by
  intro α₁ α₂ _ h12 hα₂1
  have hexp_le1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have h2_pos : 0 < 1 - α₂ * Real.exp (-r) := by nlinarith [Real.exp_pos (-r)]
  have h_le : 1 - α₂ * Real.exp (-r) ≤ 1 - α₁ * Real.exp (-r) := by
    have := Real.exp_pos (-r); nlinarith
  linarith [Real.log_le_log h2_pos h_le]

private lemma neg_log_one_sub_mul_le_limit {r α : ℝ} (hr : 0 ≤ r) (hα1 : α < 1) :
    ENNReal.ofReal (-Real.log (1 - α * Real.exp (-r))) ≤ limitNegLogIntegrand r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [limitNegLogIntegrand_of_ne_zero hr0]
    apply ENNReal.ofReal_le_ofReal
    have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (lt_of_le_of_ne hr (Ne.symm hr0)))
    have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr hexp_lt1
    have hle : 1 - Real.exp (-r) ≤ 1 - α * Real.exp (-r) := by nlinarith
    linarith [Real.log_le_log hpos hle]

private lemma tendsto_ofReal_neg_log_pointwise {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun α : ℝ ↦ ENNReal.ofReal (-Real.log (1 - α * Real.exp (-r))))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (limitNegLogIntegrand r)) := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [limitNegLogIntegrand_zero]
    have h1 : Tendsto (fun α : ℝ ↦ 1 - α) (nhdsWithin 1 (Set.Iio 1)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.mpr hα⟩
      have hc : ContinuousAt (fun α : ℝ ↦ 1 - α) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have hlim : Tendsto (fun α : ℝ ↦ -Real.log (1 - α)) (nhdsWithin 1 (Set.Iio 1)) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_one] using
      ENNReal.tendsto_ofReal_atTop.comp hlim
  · rw [limitNegLogIntegrand_of_ne_zero hr0]
    have hpos : 0 < 1 - 1 * Real.exp (-r) := by
      rw [one_mul, sub_pos, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (lt_of_le_of_ne hr (Ne.symm hr0))
    have hlin : ContinuousAt (fun α : ℝ ↦ 1 - α * Real.exp (-r)) 1 :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    have hcont : ContinuousAt
        (fun α : ℝ ↦ ENNReal.ofReal (-Real.log (1 - α * Real.exp (-r)))) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp (hlin.log hpos.ne').neg
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- Monotone Convergence Theorem as $\alpha \to 1^-$ for the `ℝ≥0∞`-valued integrand
$-\log(1 - \alpha e^{-R})$. -/
theorem tendsto_lintegral_neg_log_within_Iio_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : Ω → ℝ) (hR_meas : AEMeasurable R P) (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) :
    Tendsto (fun α : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (-Real.log (1 - α * Real.exp (-R ω))) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (∫⁻ ω, limitNegLogIntegrand (R ω) ∂P)) := by
  let I : ℝ → ℝ≥0∞ := fun α ↦ ∫⁻ ω, ENNReal.ofReal (-Real.log (1 - α * Real.exp (-R ω))) ∂P
  let L : ℝ≥0∞ := ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P
  let αSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hαSeq_mem : ∀ n : ℕ, 0 < αSeq n ∧ αSeq n < 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · dsimp only [αSeq]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    · dsimp only [αSeq]; rw [sub_lt_self_iff]; positivity
  have hαSeq_mono : Monotone αSeq := fun m n hmn ↦ by
    dsimp only [αSeq]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by gcongr
    linarith
  have hαSeq_tend : Tendsto αSeq atTop (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ (hαSeq_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [αSeq] using tendsto_const_nhds.sub h0
  have hmeas_n : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal (-Real.log (1 - αSeq n * Real.exp (-R ω)))) P := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.sub (aemeasurable_const.mul
          (Real.continuous_exp.measurable.comp_aemeasurable hR_meas.neg)))).neg
  have hseq_tend : Tendsto (fun n : ℕ ↦ I (αSeq n)) atTop (𝓝 L) :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hmeas_n
      (hR_nn.mono fun _ hω m n hmn ↦ ENNReal.ofReal_le_ofReal
        (monotone_neg_log_one_sub_mul hω (hαSeq_mem m).1 (hαSeq_mono hmn) (hαSeq_mem n).2))
      (hR_nn.mono fun _ hω ↦ (tendsto_ofReal_neg_log_pointwise hω).comp hαSeq_tend)
  have hI_le_L : ∀ α : ℝ, α < 1 → I α ≤ L := fun α hα1 ↦
    lintegral_mono_ae (hR_nn.mono fun _ hω ↦ neg_log_one_sub_mul_le_limit hω hα1)
  have hI_mono : ∀ ⦃α₁ α₂ : ℝ⦄, 0 < α₁ → α₁ ≤ α₂ → α₂ < 1 → I α₁ ≤ I α₂ := fun α₁ α₂ h1 h12 h2 ↦
    lintegral_mono_ae (hR_nn.mono fun _ hω ↦
      ENNReal.ofReal_le_ofReal (monotone_neg_log_one_sub_mul hω h1 h12 h2))
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hseq_tend.eventually (Ioi_mem_nhds hb)).exists
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT (hαSeq_mem N).2)
      fun α hα ↦ lt_of_lt_of_le hN (hI_mono (hαSeq_mem N).1 hα.1.le hα.2)
  · exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun α hα ↦ lt_of_le_of_lt (hI_le_L α hα.2) hc

/-- Bridge between the Bochner integral and the `ℝ≥0∞` lintegral for $0 < \alpha < 1$. -/
theorem tendsto_ofReal_integral_neg_log_within_Iio_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) :
    Tendsto (fun α : ℝ ↦ ENNReal.ofReal (∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (∫⁻ ω, limitNegLogIntegrand (R ω) ∂P)) := by
  refine (tendsto_lintegral_neg_log_within_Iio_one R hR_meas hR_nn).congr' ?_
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun α hα ↦ ?_
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_neg_log_one_sub_mul_exp_neg R hR_meas hR_nn hα.1 hα.2)
    (hR_nn.mono fun _ hω ↦ neg_log_one_sub_mul_exp_neg_nonneg hα.1 hα.2 hω)).symm

private lemma tendsto_log_const_mul_div {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α : ℝ ↦ Real.log (2 * Real.pi * α / β))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (Real.log (2 * Real.pi / β))) := by
  have hlin : ContinuousAt (fun α : ℝ ↦ 2 * Real.pi * α / β) 1 :=
    ((continuous_const.mul continuous_id).div_const β).continuousAt
  simpa [mul_one] using tendsto_nhdsWithin_of_tendsto_nhds (hlin.log (by positivity)).tendsto

/-- When $\int \mathrm{limitNegLogIntegrand}(R)\,dP < \infty$, the $\alpha \to 1^-$ limit exists
in $\mathbb{R}$ and equals $\log(2\pi/\beta) + \mathbb{E}[-\log(1 - e^{-R})]$. -/
theorem tendsto_integral_neg_log_within_Iio_one_of_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) {β : ℝ} (hβ : 0 < β)
    (hfin : ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P < ⊤) :
    Integrable (fun ω ↦ -Real.log (1 - Real.exp (-R ω))) P ∧
      Tendsto (fun α : ℝ ↦
          Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
        (nhdsWithin 1 (Set.Iio 1))
        (𝓝 (Real.log (2 * Real.pi / β) + ∫ ω, -Real.log (1 - Real.exp (-R ω)) ∂P)) := by
  have hae_ne_top : ∀ᵐ ω ∂P, limitNegLogIntegrand (R ω) ≠ ⊤ :=
    (ae_lt_top' (measurable_limitNegLogIntegrand.comp_aemeasurable hR_meas) hfin.ne).mono
      fun _ h ↦ h.ne
  have hR_pos : ∀ᵐ ω ∂P, 0 < R ω := by
    filter_upwards [hR_nn, hae_ne_top] with ω hnn hne
    exact lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ by simp [h0] at hne)
  have hF_meas : AEStronglyMeasurable (fun ω ↦ -Real.log (1 - Real.exp (-R ω))) P :=
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.sub
        (Real.continuous_exp.measurable.comp_aemeasurable hR_meas.neg))).aestronglyMeasurable.neg
  have hF_nn : ∀ᵐ ω ∂P, 0 ≤ -Real.log (1 - Real.exp (-R ω)) := by
    filter_upwards [hR_pos] with ω hω
    have hpos : 0 < 1 - Real.exp (-R ω) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hω))
    have hle1 : 1 - Real.exp (-R ω) ≤ 1 := by linarith [Real.exp_pos (-R ω)]
    linarith [Real.log_nonpos hpos.le hle1]
  have hF_lint_eq : ∫⁻ ω, ENNReal.ofReal (-Real.log (1 - Real.exp (-R ω))) ∂P =
      ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P :=
    lintegral_congr_ae (hR_pos.mono fun _ hω ↦ (limitNegLogIntegrand_of_ne_zero hω.ne').symm)
  have hF_hasFin : HasFiniteIntegral (fun ω ↦ -Real.log (1 - Real.exp (-R ω))) P := by
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : ∫⁻ ω, ENNReal.ofReal ‖-Real.log (1 - Real.exp (-R ω))‖ ∂P =
        ∫⁻ ω, ENNReal.ofReal (-Real.log (1 - Real.exp (-R ω))) ∂P :=
      lintegral_congr_ae (hF_nn.mono fun _ hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω])
    rw [hcongr, hF_lint_eq]; exact hfin
  have hF_int : Integrable (fun ω ↦ -Real.log (1 - Real.exp (-R ω))) P := ⟨hF_meas, hF_hasFin⟩
  have hofReal_int : ENNReal.ofReal (∫ ω, -Real.log (1 - Real.exp (-R ω)) ∂P) =
      ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int hF_nn, hF_lint_eq]
  have htend_int : Tendsto (fun α : ℝ ↦ ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (∫ ω, -Real.log (1 - Real.exp (-R ω)) ∂P)) := by
    have htoReal := (ENNReal.tendsto_toReal hfin.ne).comp
      (tendsto_ofReal_integral_neg_log_within_Iio_one R hR_meas hR_nn)
    have hI_nn : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
        0 ≤ ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun α hα ↦
        integral_nonneg_of_ae (hR_nn.mono fun _ hω ↦
          neg_log_one_sub_mul_exp_neg_nonneg hα.1 hα.2 hω)
    rw [← hofReal_int, ENNReal.toReal_ofReal (integral_nonneg_of_ae hF_nn)] at htoReal
    exact htoReal.congr' (hI_nn.mono fun _ hα ↦ ENNReal.toReal_ofReal hα)
  exact ⟨hF_int, (tendsto_log_const_mul_div hβ).add htend_int⟩

/-- When $\int \mathrm{limitNegLogIntegrand}(R)\,dP = \infty$, the $\alpha \to 1^-$ limit
diverges to $+\infty$. -/
theorem tendsto_integral_neg_log_within_Iio_one_of_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) {β : ℝ} (hβ : 0 < β)
    (htop : ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P = ⊤) :
    Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have htend_ofReal := tendsto_ofReal_integral_neg_log_within_Iio_one R hR_meas hR_nn
  rw [htop] at htend_ofReal
  have htend_int : Tendsto (fun α : ℝ ↦ ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    rw [tendsto_atTop]
    intro b
    have hlt : ENNReal.ofReal b < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [htend_ofReal.eventually (Ioi_mem_nhds hlt)] with α hα
    by_contra hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_le.mp hle).le) hα
  rw [tendsto_atTop]
  intro b
  have hlog_ge : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
      Real.log (2 * Real.pi / β) - 1 ≤ Real.log (2 * Real.pi * α / β) :=
    ((tendsto_log_const_mul_div hβ).eventually (Ioi_mem_nhds (sub_one_lt _))).mono fun _ h ↦ h.le
  filter_upwards [hlog_ge,
    htend_int.eventually_ge_atTop (b - (Real.log (2 * Real.pi / β) - 1))] with α h1 h2
  linarith

/-- **Unconditional finiteness characterization (`GaussianCircle21SPARevision.tex:1798-1810`)**:
$\int \mathrm{limitNegLogIntegrand}(R)\,dP < \infty$ if and only if $R > 0$ a.e. and
$\max(-\log R, 0) \in L^1(P)$. -/
theorem lintegral_limitNegLogIntegrand_lt_top_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) :
    ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P < ⊤ ↔
      (∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ max (-Real.log (R ω)) 0) P := by
  have hmax_meas : AEStronglyMeasurable (fun ω ↦ max (-Real.log (R ω)) 0) P :=
    ((Real.measurable_log.comp_aemeasurable hR_meas).neg.max
      aemeasurable_const).aestronglyMeasurable
  constructor
  · intro hfin
    have hae_ne_top : ∀ᵐ ω ∂P, limitNegLogIntegrand (R ω) ≠ ⊤ :=
      (ae_lt_top' (measurable_limitNegLogIntegrand.comp_aemeasurable hR_meas) hfin.ne).mono
        fun _ h ↦ h.ne
    have hR_pos : ∀ᵐ ω ∂P, 0 < R ω := by
      filter_upwards [hR_nn, hae_ne_top] with ω hnn hne
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ by simp [h0] at hne)
    refine ⟨hR_pos, ⟨hmax_meas, ?_⟩⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : ∫⁻ ω, ENNReal.ofReal ‖max (-Real.log (R ω)) 0‖ ∂P ≤
        ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P := by
      refine lintegral_mono_ae (hR_pos.mono fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), limitNegLogIntegrand_of_ne_zero hω.ne']
      exact ENNReal.ofReal_le_ofReal (neg_log_one_sub_exp_neg_bounds hω).1
    exact lt_of_le_of_lt hle hfin
  · rintro ⟨hR_pos, hint⟩
    have hfin_bound : ∫⁻ ω, ENNReal.ofReal (max (-Real.log (R ω)) 0 + Real.log 2) ∂P < ⊤ := by
      have hbound : Integrable (fun ω ↦ max (-Real.log (R ω)) 0 + Real.log 2) P := by
        simpa using hint.add (integrable_const (Real.log 2))
      have hnn : ∀ ω, 0 ≤ max (-Real.log (R ω)) 0 + Real.log 2 := fun ω ↦
        add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hbound
        (Filter.Eventually.of_forall hnn)]
      exact ENNReal.ofReal_lt_top
    have hle : ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (max (-Real.log (R ω)) 0 + Real.log 2) ∂P := by
      refine lintegral_mono_ae (hR_pos.mono fun ω hω ↦ ?_)
      rw [limitNegLogIntegrand_of_ne_zero hω.ne']
      exact ENNReal.ofReal_le_ofReal (neg_log_one_sub_exp_neg_bounds hω).2
    exact lt_of_le_of_lt hle hfin_bound

/-- Finiteness equivalence under $\mathbb{E}[\log_+ R] < \infty$:
$\int \mathrm{limitNegLogIntegrand}(R)\,dP < \infty \iff (R > 0\text{ a.e.}) \wedge
(-\log R \in L^1(P))$. -/
theorem lintegral_limitNegLogIntegrand_lt_top_iff_of_integrable_posLog {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ)
    (hR_meas : AEMeasurable R P) (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hposLog : Integrable (fun ω ↦ max (Real.log (R ω)) 0) P) :
    ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P < ⊤ ↔
      (∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ -Real.log (R ω)) P := by
  rw [lintegral_limitNegLogIntegrand_lt_top_iff R hR_meas hR_nn]
  have hsplit : (fun ω ↦ -Real.log (R ω)) =
      fun ω ↦ max (-Real.log (R ω)) 0 - max (Real.log (R ω)) 0 := by
    ext ω
    by_cases h : 0 ≤ Real.log (R ω)
    · rw [max_eq_right (by linarith), max_eq_left h, zero_sub]
    · have hlt := not_le.mp h; rw [max_eq_left (by linarith), max_eq_right hlt.le, sub_zero]
  refine and_congr_right fun _ ↦ ⟨fun hneg ↦ ?_, fun hlog ↦ ?_⟩
  · rw [hsplit]; exact hneg.sub hposLog
  · have hsum : (fun ω ↦ max (-Real.log (R ω)) 0) =
        fun ω ↦ (-Real.log (R ω)) + max (Real.log (R ω)) 0 := by
      ext ω; linarith [congrFun hsplit ω]
    rw [hsum]; exact hlog.add hposLog

/-- Finiteness equivalence under `Integrable R P`:
$\int \mathrm{limitNegLogIntegrand}(R)\,dP < \infty \iff (R > 0\text{ a.e.}) \wedge
(-\log R \in L^1(P))$. -/
theorem lintegral_limitNegLogIntegrand_lt_top_iff_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hR_int : Integrable R P) :
    ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P < ⊤ ↔
      (∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ -Real.log (R ω)) P := by
  have hposLog : Integrable (fun ω ↦ max (Real.log (R ω)) 0) P := by
    refine Integrable.mono' hR_int ?_ ?_
    · exact ((Real.measurable_log.comp_aemeasurable hR_int.aemeasurable).max
        aemeasurable_const).aestronglyMeasurable
    · filter_upwards [hR_nn] with ω hω
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases eq_or_lt_of_le hω with h0 | hpos
      · rw [← h0, Real.log_zero, max_self]
      · exact max_le ((Real.log_le_sub_one_of_pos hpos).trans (by linarith)) hω
  exact lintegral_limitNegLogIntegrand_lt_top_iff_of_integrable_posLog
    R hR_int.aemeasurable hR_nn hposLog

/-- **Asymptotic stability criterion (`GaussianCircle21SPARevision.tex:1798-1810`)**:
for a non-negative random variable $R$ independent of $\alpha$, the limit
$\lim_{\alpha \to 1^-} \left(\log(2\pi\alpha/\beta) + \mathbb{E}[-\log(1 - \alpha e^{-R})]\right)$
exists in $\mathbb{R}$ if and only if $R > 0$ a.e. and $\max(-\log R, 0) \in L^1(P)$. -/
theorem condition_1234_convergence_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) {β : ℝ} (hβ : 0 < β) :
    (∃ L : ℝ, Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 L)) ↔
      (∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ max (-Real.log (R ω)) 0) P := by
  rw [← lintegral_limitNegLogIntegrand_lt_top_iff R hR_meas hR_nn]
  refine ⟨?_, fun hfin ↦ ⟨_, (tendsto_integral_neg_log_within_Iio_one_of_lt_top R
    hR_meas hR_nn hβ hfin).2⟩⟩
  rintro ⟨L, hL⟩
  by_contra hnot
  have htop : ∫⁻ ω, limitNegLogIntegrand (R ω) ∂P = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
  have hdiv := tendsto_integral_neg_log_within_Iio_one_of_eq_top R hR_meas hR_nn hβ htop
  have hne : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    nhdsWithin_Iio_neBot (le_rfl : (1 : ℝ) ≤ 1)
  obtain ⟨α, h1, h2⟩ := ((hdiv.eventually_gt_atTop (L + 1)).and
    (hL.eventually (Iio_mem_nhds (lt_add_one L)))).exists
  exact lt_asymm h1 h2

/-- Paper-statement corollary of `condition_1234_convergence_iff` under `Integrable R P`
(avoiding $R \to \infty$ integrability obstruction on $\log_+ R$). -/
theorem condition_1234_convergence_iff_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hR_int : Integrable R P) {β : ℝ} (hβ : 0 < β) :
    (∃ L : ℝ, Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 L)) ↔
      (∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ -Real.log (R ω)) P := by
  rw [condition_1234_convergence_iff R hR_int.aemeasurable hR_nn hβ,
    ← lintegral_limitNegLogIntegrand_lt_top_iff R hR_int.aemeasurable hR_nn,
    lintegral_limitNegLogIntegrand_lt_top_iff_of_integrable R hR_nn hR_int]

/-- Verbatim stability equivalence (`GaussianCircle21SPARevision.tex:1808-1810`) when $R > 0$
a.e. and $R \in L^1(P)$: convergence holds if and only if $-\log R \in L^1(P)$. -/
theorem condition_1234_convergence_iff_of_pos_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_pos : ∀ᵐ ω ∂P, 0 < R ω)
    (hR_int : Integrable R P) {β : ℝ} (hβ : 0 < β) :
    (∃ L : ℝ, Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 L)) ↔
      Integrable (fun ω ↦ -Real.log (R ω)) P := by
  rw [condition_1234_convergence_iff_of_integrable R (hR_pos.mono fun _ h ↦ h.le) hR_int hβ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR_pos, h⟩⟩

/-- Divergence half of the stability criterion (`GaussianCircle21SPARevision.tex:1808-1810`):
whenever $(R > 0\text{ a.e.}) \wedge (\max(-\log R, 0) \in L^1(P))$ fails, the $\alpha \to 1^-$
limit diverges to $+\infty$. -/
theorem condition_1234_divergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R : Ω → ℝ) (hR_meas : AEMeasurable R P)
    (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω) {β : ℝ} (hβ : 0 < β)
    (hfail : ¬ ((∀ᵐ ω ∂P, 0 < R ω) ∧ Integrable (fun ω ↦ max (-Real.log (R ω)) 0) P)) :
    Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.pi * α / β) + ∫ ω, -Real.log (1 - α * Real.exp (-R ω)) ∂P)
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hnot_lt : ¬ (∫⁻ ω, limitNegLogIntegrand (R ω) ∂P < ⊤) := by
    rwa [lintegral_limitNegLogIntegrand_lt_top_iff R hR_meas hR_nn]
  exact tendsto_integral_neg_log_within_Iio_one_of_eq_top R hR_meas hR_nn hβ
    (top_le_iff.mp (le_of_not_gt hnot_lt))

end

end Papers.arxiv_2602_19469
