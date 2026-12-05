module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Negative-index
   $u$-deformed homogeneous functions and Ramanujan partial theta functions", arXiv:2607.19622v1,
   https://arxiv.org/abs/2607.19622. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19622.DeformedHomogeneous
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Negative-Index Deformed Homogeneous Functions and Ramanujan Partial Theta Functions

Formalization of Section 6 of `arXiv:2607.19622v1` (Ronald Orozco López, *Negative-index
$u$-deformed homogeneous functions and Ramanujan partial theta functions*), establishing the finite
triangular correspondence between negative-index $\mathrm{R}_{-n - 1}(x, y; u \mid q)$ and
shifted Ramanujan partial theta functions $\Theta(-y / (q^{n + 1 - i} x), u / q)$, its
characteristic-free triangular $q$-binomial inversion, explicit low-order identities, and the
locally uniform scaled asymptotic limit as $n \to \infty$.

## Main declarations

* `formalDeformedHomogeneous_neg_succ_eq_sum_partialTheta`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta'`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt'`,
  `deformedHomogeneous_neg_succ_cauchy_boundary`,
  `deformedHomogeneous_neg_succ_cauchy_boundary'`: finite partial-theta decomposition of
  negative-index $u$-deformed homogeneous functions in `ℂ⟦X⟧` and analytically on
  $\lVert u \rVert < q$ and the threshold regime $\lVert u \rVert = q$, $\lVert y / x \rVert <
  q^{n + 1}$, together with the geometric specialization at $u = q$.
* `qBinom_triangular_inversion`, `qBinom_triangular_inversion_of_le`,
  `formalPartialTheta_eq_sum_formalDeformedHomogeneous_neg`,
  `partialTheta_eq_sum_deformedHomogeneous_neg`,
  `partialTheta_eq_sum_deformedHomogeneous_neg_of_lt`: characteristic-free triangular $q$-binomial
  inversion over arbitrary commutative rings and modules, and the inverse representation of shifted
  partial theta functions in terms of negative-index $\mathrm{R}_{-n + k - 1}(x, y; u \mid q)$.
* `deformedHomogeneous_neg_two`, `deformedHomogeneous_neg_three`,
  `deformedHomogeneous_neg_four`, `partialTheta_shift_one_eq_deformedHomogeneous`,
  `partialTheta_shift_two_eq_deformedHomogeneous`: explicit low-order direct and inverse formulas.
* `asymptoticThetaTerm`, `summable_norm_asymptoticThetaTerm`, `summable_asymptoticThetaTerm`,
  `tendstoLocallyUniformly_deformedHomogeneous_neg_scaled`,
  `tendsto_deformedHomogeneous_neg_scaled`: locally uniform and pointwise scaled asymptotic limits
  for $x^{n + 1} \mathrm{R}_{-n - 1}(x, q^n y; u \mid q)$ when $\lVert u \rVert < q$.

## Source correspondence

* Section 6.2 (`main.tex` lines 857–931, Theorem 3 `\label{theo_rr_theta}`):
  `formalDeformedHomogeneous_neg_succ_eq_sum_partialTheta`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta`,
  `deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt`,
  `deformedHomogeneous_neg_succ_cauchy_boundary`.
* Section 6.3 (`main.tex` lines 933–960, Corollary 2): `qBinom_triangular_inversion`,
  `qBinom_triangular_inversion_of_le`,
  `formalPartialTheta_eq_sum_formalDeformedHomogeneous_neg`,
  `partialTheta_eq_sum_deformedHomogeneous_neg`,
  `partialTheta_eq_sum_deformedHomogeneous_neg_of_lt`.
* Section 6.4 (`main.tex` lines 961–990, Examples 4 and 5): `deformedHomogeneous_neg_two`,
  `deformedHomogeneous_neg_three`, `deformedHomogeneous_neg_four`,
  `partialTheta_shift_one_eq_deformedHomogeneous`, `partialTheta_shift_two_eq_deformedHomogeneous`.
* Section 6.5 (`main.tex` lines 991–1012, Theorem 4): `asymptoticThetaTerm`,
  `summable_norm_asymptoticThetaTerm`, `summable_asymptoticThetaTerm`,
  `tendstoLocallyUniformly_deformedHomogeneous_neg_scaled`,
  `tendsto_deformedHomogeneous_neg_scaled` (generalizing the paper's $0 < |u| < q$ to
  $\lVert u \rVert < q$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2607_19622

/-! ### Private algebraic, summability, and $q$-Pochhammer helpers -/

private lemma choose_two_succ'' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma self_le_choose_two_succ : ∀ i : ℕ, i ≤ (i + 1).choose 2
  | 0 => le_rfl
  | i + 1 => by rw [choose_two_succ'' (i + 1)]; exact Nat.le_add_left _ _

private lemma norm_ofReal_lt_one' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma cpow_neg_nat_sub_one (x : ℂ) (n : ℕ) :
    x ^ (-(n : ℂ) - 1) = (x ^ (n + 1))⁻¹ := by
  rw [show -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_neg,
    Complex.cpow_natCast]

private lemma summable_partialThetaTerm_of_norm_le_one {z Q : ℂ} (hQ : ‖Q‖ ≤ 1) (hz : ‖z‖ < 1) :
    Summable (partialThetaTerm z Q) := by
  refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded fun k ↦ ?_
  rw [partialThetaTerm_def, norm_mul, norm_pow, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k) (pow_le_one₀ (norm_nonneg Q) hQ)

private lemma summable_partialThetaTerm_shift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n i : ℕ)
    {x y u : ℂ} (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ (n + 1))) :
    Summable (partialThetaTerm (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) (u / (q : ℂ))) := by
  rcases h with hu | ⟨hu, hy⟩
  · refine summable_partialThetaTerm ?_ _
    rw [norm_div, Complex.norm_of_nonneg hq0.le, div_lt_one hq0]
    exact hu
  · refine summable_partialThetaTerm_of_norm_le_one ?_ ?_
    · rw [norm_div, Complex.norm_of_nonneg hq0.le, hu, div_self hq0.ne']
    · have hpow : q ^ (n + 1) ≤ q ^ (n + 1 - i) :=
        pow_le_pow_of_le_one hq0.le hq1.le (Nat.sub_le (n + 1) i)
      rw [norm_neg, div_mul_eq_div_div_swap, norm_div, norm_pow, Complex.norm_of_nonneg hq0.le,
        div_lt_one (pow_pos hq0 _)]
      exact hy.trans_le hpow

private lemma qPochhammer_real_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    0 < TauCeti.qPochhammer q q m :=
  TauCeti.qPochhammer_pos hq1 hq0 hq1.le m

private lemma qPochhammer_real_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Antitone (TauCeti.qPochhammer q q) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [TauCeti.qPochhammer_succ]
  refine mul_le_of_le_one_right (qPochhammer_real_pos hq0 hq1 m).le ?_
  exact sub_le_self 1 (mul_nonneg hq0 (pow_nonneg hq0 m))

private lemma qPochhammerInf_real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf q q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hnorm q)
      (Filter.Eventually.of_forall fun m ↦ (qPochhammer_real_pos hq0.le hq1 m).le)
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma qPochhammerInf_real_le_qPochhammer {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q m := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  exact (qPochhammer_real_antitone hq0.le hq1).le_of_tendsto
    (TauCeti.tendsto_qPochhammer hnorm q) m

private lemma ofReal_qPochhammerInf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
  have hnormR : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnormC : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have h1 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer q q m : ℝ) : ℂ)) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf q q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hnormR q)
  have h2 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer q q m : ℝ) : ℂ)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))) := by
    refine (TauCeti.tendsto_qPochhammer hnormC (q : ℂ)).congr fun m ↦ ?_
    exact (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
  exact tendsto_nhds_unique h1 h2

/-! ### Section 6.2: Finite partial-theta decomposition of negative-index functions -/

section FiniteThetaDecomposition

private lemma coeff_formalDeformedHomogeneous_neg_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x : ℂ} (hx : x ≠ 0) (u : ℂ) (k : ℕ) :
    PowerSeries.coeff k (formalDeformedHomogeneous (-(n : ℂ) - 1) x u q) =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2)) *
            ((-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k * (u / (q : ℂ)) ^ (k.choose 2)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm k
  have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
  have hadd : TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n + k) =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
        TauCeti.qPochhammer ((q : ℂ) ^ (k + 1)) (q : ℂ) n := by
    rw [add_comm n k, TauCeti.qPochhammer_add, pow_succ']
  have hqbinom : QAnalogue.qBinom (q : ℂ) (n + k) k =
      TauCeti.qPochhammer ((q : ℂ) ^ (k + 1)) (q : ℂ) n /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq_norm (by omega : k ≤ n + k),
      Nat.add_sub_cancel, hadd, mul_div_mul_left _ _ hqqk]
  have hlhs : PowerSeries.coeff k (formalDeformedHomogeneous (-(n : ℂ) - 1) x u q) =
      x ^ (-(n : ℂ) - 1) * QAnalogue.qBinom (q : ℂ) (n + k) k * (-1 : ℂ) ^ k *
        ((q : ℂ) ^ ((n + 1) * k))⁻¹ * ((q : ℂ) ^ (k.choose 2))⁻¹ *
        u ^ (k.choose 2) * (x ^ k)⁻¹ := by
    have hxpow : x ^ (-(n : ℂ) - 1 - (k : ℂ)) = x ^ (-(n : ℂ) - 1) * (x ^ k)⁻¹ := by
      rw [Complex.cpow_sub _ _ hx, Complex.cpow_natCast, div_eq_mul_inv]
    rw [coeff_formalDeformedHomogeneous, hxpow,
      show -(n : ℂ) - 1 = -((n : ℂ) + 1) by ring,
      genQBinom_neg hqC ((n : ℂ) + 1) k,
      show (n : ℂ) + 1 + (k : ℂ) - 1 = ((n + k : ℕ) : ℂ) by push_cast; ring,
      genQBinom_natCast hq_norm (n + k) k,
      show -((n : ℂ) + 1) = -((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg (q : ℂ), Complex.cpow_natCast,
      show -((q : ℂ) ^ (n + 1))⁻¹ = (-1 : ℂ) * ((q : ℂ) ^ (n + 1))⁻¹ by ring,
      mul_pow (-1 : ℂ), inv_pow, ← pow_mul (q : ℂ) (n + 1) k]
    ring
  have hrhs_term : ∀ i ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2)) *
        ((-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k * (u / (q : ℂ)) ^ (k.choose 2)) =
      ((-1 : ℂ) ^ k * ((q : ℂ) ^ ((n + 1) * k))⁻¹ * ((q : ℂ) ^ (k.choose 2))⁻¹ *
        u ^ (k.choose 2) * (x ^ k)⁻¹) *
        (QAnalogue.qBinom (q : ℂ) n i * (-((q : ℂ) ^ (k + 1))) ^ i * (q : ℂ) ^ (i.choose 2)) := by
    intro i hi; rw [Finset.mem_range] at hi
    have hqpow : (q : ℂ) ^ ((i + 1).choose 2) * ((q : ℂ) ^ ((n + 1 - i) * k))⁻¹ =
        (q : ℂ) ^ (i.choose 2) * ((q : ℂ) ^ (k + 1)) ^ i * ((q : ℂ) ^ ((n + 1) * k))⁻¹ := by
      have hexp : (n + 1 - i) * k + i.choose 2 + (k + 1) * i =
          (i + 1).choose 2 + (n + 1) * k := by
        have hmul : (k + 1) * i + (n + 1 - i) * k = i + (n + 1) * k := by
          calc (k + 1) * i + (n + 1 - i) * k
              = i + (i + (n + 1 - i)) * k := by ring
            _ = i + (n + 1) * k := by rw [show i + (n + 1 - i) = n + 1 by omega]
        rw [choose_two_succ'']; linear_combination hmul
      have hne1 : (q : ℂ) ^ ((n + 1 - i) * k) ≠ 0 := pow_ne_zero _ hqC
      have hne2 : (q : ℂ) ^ ((n + 1) * k) ≠ 0 := pow_ne_zero _ hqC
      rw [← pow_mul (q : ℂ) (k + 1) i]
      field_simp [hne1, hne2]
      rw [← pow_add, ← pow_add, ← pow_add, hexp]
    have hneg_pow : (-((q : ℂ) ^ (k + 1))) ^ i = (-1 : ℂ) ^ i * ((q : ℂ) ^ (k + 1)) ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hresc : (-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k =
        (-1 : ℂ) ^ k * ((q : ℂ) ^ ((n + 1 - i) * k))⁻¹ * (x ^ k)⁻¹ := by
      rw [one_div, mul_inv, neg_eq_neg_one_mul, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul]
      ring
    rw [hresc, div_pow, div_eq_mul_inv (u ^ k.choose 2), hneg_pow]
    linear_combination (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (-1 : ℂ) ^ k *
      (x ^ k)⁻¹ * u ^ (k.choose 2) * ((q : ℂ) ^ (k.choose 2))⁻¹ * hqpow
  rw [hlhs, Finset.sum_congr rfl hrhs_term, ← Finset.mul_sum,
    ← qPochhammer_eq_sum_qBinom ((q : ℂ) ^ (k + 1)) (q : ℂ) n, hqbinom]
  ring

/-- Formal power series theta decomposition of negative-index $u$-deformed homogeneous functions
in `ℂ⟦X⟧` for $0 < q < 1$ and $x \ne 0$. -/
theorem formalDeformedHomogeneous_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    formalDeformedHomogeneous (-(n : ℂ) - 1) x u q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) •
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2)) •
            PowerSeries.rescale (-(1 / ((q : ℂ) ^ (n + 1 - i) * x)))
              (formalPartialTheta (u / (q : ℂ))) := by
  ext k
  rw [coeff_formalDeformedHomogeneous_neg_succ hq0 hq1 n hx u k, PowerSeries.coeff_smul,
    map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, coeff_formalPartialTheta, smul_eq_mul]

/-- Analytic finite partial-theta decomposition of $\mathrm{R}_{-n - 1}(x, y; u \mid q)$ for
$0 < q < 1$ and $x \ne 0$ across both the sub-threshold regime $\lVert u \rVert < q$ and the
threshold disk $\lVert u \rVert = q$, $\lVert y / x \rVert < q^{n + 1}$. -/
theorem deformedHomogeneous_neg_succ_eq_sum_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ (n + 1))) :
    deformedHomogeneous (-(n : ℂ) - 1) x y u q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) (u / (q : ℂ)) := by
  let c : ℕ → ℂ := fun i ↦
    (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2)
  let z : ℕ → ℂ := fun i ↦ -(y / ((q : ℂ) ^ (n + 1 - i) * x))
  have hs : ∀ i ∈ Finset.range (n + 1),
      Summable fun k : ℕ ↦ c i * partialThetaTerm (z i) (u / (q : ℂ)) k := fun i _ ↦
    (summable_partialThetaTerm_shift hq0 hq1 n i h).mul_left (c i)
  have hexch :
      (∑ i ∈ Finset.range (n + 1), c i * partialTheta (z i) (u / (q : ℂ))) =
        ∑' k : ℕ, ∑ i ∈ Finset.range (n + 1), c i * partialThetaTerm (z i) (u / (q : ℂ)) k := by
    simp_rw [partialTheta_def, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum hs).symm
  rw [deformedHomogeneous_def, hexch, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hc := congrArg (· * y ^ k) (coeff_formalDeformedHomogeneous_neg_succ hq0 hq1 n hx u k)
  rw [← deformedHomogeneousTerm_eq_coeff_mul_pow] at hc
  rw [hc, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialThetaTerm_def]
  have hzpow : (-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k * y ^ k = (z i) ^ k := by
    rw [← mul_pow]; congr 1; simp only [z]; ring
  calc c i * ((-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k * (u / (q : ℂ)) ^ (k.choose 2)) * y ^ k
      = c i * ((u / (q : ℂ)) ^ (k.choose 2) *
          ((-(1 / ((q : ℂ) ^ (n + 1 - i) * x))) ^ k * y ^ k)) := by ring
    _ = c i * ((u / (q : ℂ)) ^ (k.choose 2) * (z i) ^ k) := by rw [hzpow]

/-- Convenience form of `deformedHomogeneous_neg_succ_eq_sum_partialTheta` with prefactor
$(x^{n + 1})^{-1} / (q; q)_n$. -/
theorem deformedHomogeneous_neg_succ_eq_sum_partialTheta' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ (n + 1))) :
    deformedHomogeneous (-(n : ℂ) - 1) x y u q =
      ((x ^ (n + 1))⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) (u / (q : ℂ)) := by
  rw [deformedHomogeneous_neg_succ_eq_sum_partialTheta hq0 hq1 n hx h, cpow_neg_nat_sub_one]

/-- Analytic finite partial-theta decomposition of $\mathrm{R}_{-n - 1}(x, y; u \mid q)$ for
$0 < q < 1$, $x \ne 0$, and $\lVert u \rVert < q$, valid for every $y \in \mathbb{C}$. -/
theorem deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    deformedHomogeneous (-(n : ℂ) - 1) x y u q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) (u / (q : ℂ)) :=
  deformedHomogeneous_neg_succ_eq_sum_partialTheta hq0 hq1 n hx (Or.inl hu)

/-- Convenience form of `deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt` with prefactor
$(x^{n + 1})^{-1} / (q; q)_n$. -/
theorem deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt' {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    deformedHomogeneous (-(n : ℂ) - 1) x y u q =
      ((x ^ (n + 1))⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-(y / ((q : ℂ) ^ (n + 1 - i) * x))) (u / (q : ℂ)) :=
  deformedHomogeneous_neg_succ_eq_sum_partialTheta' hq0 hq1 n hx (Or.inl hu)

/-- Cauchy boundary specialization ($u = q$) of the negative-index finite decomposition: for
$0 < q < 1$, $x \ne 0$, and $\lVert y / x \rVert < q^{n + 1}$, the partial theta terms collapse to
geometric rational functions $(1 + y / (q^{n + 1 - i} x))^{-1}$. -/
theorem deformedHomogeneous_neg_succ_cauchy_boundary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q ^ (n + 1)) :
    deformedHomogeneous (-(n : ℂ) - 1) x y (q : ℂ) q =
      (x ^ (-(n : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            (1 + y / ((q : ℂ) ^ (n + 1 - i) * x))⁻¹ := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [deformedHomogeneous_neg_succ_eq_sum_partialTheta hq0 hq1 n hx
    (Or.inr ⟨Complex.norm_of_nonneg hq0.le, hy⟩), div_self hqC]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hz : ‖-(y / ((q : ℂ) ^ (n + 1 - i) * x))‖ < 1 := by
    have hpow : q ^ (n + 1) ≤ q ^ (n + 1 - i) :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.sub_le (n + 1) i)
    rw [norm_neg, div_mul_eq_div_div_swap, norm_div, norm_pow, Complex.norm_of_nonneg hq0.le,
      div_lt_one (pow_pos hq0 _)]
    exact hy.trans_le hpow
  rw [partialTheta_one_right hz, sub_neg_eq_add]

/-- Convenience form of `deformedHomogeneous_neg_succ_cauchy_boundary` with prefactor
$(x^{n + 1})^{-1} / (q; q)_n$. -/
theorem deformedHomogeneous_neg_succ_cauchy_boundary' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : ‖y / x‖ < q ^ (n + 1)) :
    deformedHomogeneous (-(n : ℂ) - 1) x y (q : ℂ) q =
      ((x ^ (n + 1))⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            (1 + y / ((q : ℂ) ^ (n + 1 - i) * x))⁻¹ := by
  rw [deformedHomogeneous_neg_succ_cauchy_boundary hq0 hq1 n hx hy, cpow_neg_nat_sub_one]

end FiniteThetaDecomposition

/-! ### Section 6.3: Characteristic-free $q$-binomial triangular inversion -/

section TriangularInversion

private lemma qBinom_mul_qBinom_sub {R : Type*} [CommRing R] (q : R) {n k j : ℕ}
    (hkj : k + j ≤ n) :
    QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) j =
      QAnalogue.qBinom q n (k + j) * QAnalogue.qBinom q (k + j) k := by
  let m : ℕ := n - (k + j)
  let F : ℕ → Polynomial ℤ := QAnalogue.polyQFactorial ℤ
  let B : ℕ → ℕ → Polynomial ℤ := QAnalogue.polyQBinom ℤ
  have hm1 : (n - k) - j = m := by omega
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : Polynomial ℤ)
    (by omega : k ≤ n)
  have h2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : Polynomial ℤ)
    (by omega : j ≤ n - k)
  have h3 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : Polynomial ℤ)
    (by omega : k + j ≤ n)
  have h4 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : Polynomial ℤ)
    (by omega : k ≤ k + j)
  change B n k * F k * F (n - k) = F n at h1
  change B (n - k) j * F j * F ((n - k) - j) = F (n - k) at h2
  change B n (k + j) * F (k + j) * F (n - (k + j)) = F n at h3
  change B (k + j) k * F k * F (k + j - k) = F (k + j) at h4
  rw [hm1] at h2; rw [Nat.add_sub_cancel_left] at h4
  have hpoly :
      (B n k * B (n - k) j) * (F k * F j * F m) =
        (B n (k + j) * B (k + j) k) * (F k * F j * F m) := by
    calc (B n k * B (n - k) j) * (F k * F j * F m)
        = B n k * F k * (B (n - k) j * F j * F m) := by ring
      _ = B n k * F k * F (n - k) := by rw [h2]
      _ = F n := h1
      _ = B n (k + j) * F (k + j) * F m := h3.symm
      _ = B n (k + j) * (B (k + j) k * F k * F j) * F m := by rw [h4]
      _ = (B n (k + j) * B (k + j) k) * (F k * F j * F m) := by ring
  have hreg : IsRegular (F k * F j * F m) :=
    ((QAnalogue.isRegular_polyQFactorial ℤ k).mul
      (QAnalogue.isRegular_polyQFactorial ℤ j)).mul
      (QAnalogue.isRegular_polyQFactorial ℤ m)
  have hid := congrArg (Polynomial.aeval q) (hreg.right hpoly)
  simpa only [B, map_mul, QAnalogue.aeval_polyQBinom] using hid

private lemma sum_range_sum_range_sub_eq {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1), F k j) =
      ∑ s ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (s + 1), F k (s - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k + 1), F k j) =
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1), F k j) +
            ∑ k ∈ Finset.range (n + 1), F k (n + 1 - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k + 1 = (n - k + 1) + 1 by omega, Finset.sum_range_succ,
        show n - k + 1 = n + 1 - k by omega]
    rw [Finset.sum_range_succ (fun k ↦ ∑ j ∈ Finset.range (n + 1 - k + 1), F k j) (n + 1),
      Nat.sub_self, Finset.sum_range_one, hsplit, ih, Finset.sum_range_succ (fun s ↦
        ∑ k ∈ Finset.range (s + 1), F k (s - k)) (n + 1), Finset.sum_range_succ _ (n + 1),
      Nat.sub_self, add_assoc]

private lemma qBinom_triangular_orthogonality {R : Type*} [CommRing R] (q : R) (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1),
        (-1 : R) ^ j * QAnalogue.qBinom q s j * q ^ ((j + 1).choose 2) * q ^ (s - j)) =
      if s = 0 then 1 else 0 := by
  have hsum :
      (∑ j ∈ Finset.range (s + 1),
          (-1 : R) ^ j * QAnalogue.qBinom q s j * q ^ ((j + 1).choose 2) * q ^ (s - j)) =
        q ^ s * TauCeti.qPochhammer 1 q s := by
    rw [qPochhammer_eq_sum_qBinom 1 q s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : (j + 1).choose 2 + (s - j) = s + j.choose 2 := by
      rw [choose_two_succ'']; omega
    rw [mul_assoc _ (q ^ ((j + 1).choose 2)), ← pow_add, hexp, pow_add]
    ring
  rw [hsum]
  rcases s with _ | s <;> simp

/-- General triangular $q$-binomial inversion equivalence over any commutative ring `R` and
`R`-module `M`: for sequences `A T : ℕ → M`,
$A_n = \sum_{j = 0}^n (-1)^j \binom{n}{j}_q q^{\binom{j + 1}{2}} T_{n - j}$ for all $n$ if and
only if $T_n = \sum_{k = 0}^n q^k \binom{n}{k}_q A_{n - k}$ for all $n$. -/
theorem qBinom_triangular_inversion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : R) (A T : ℕ → M) :
    (∀ n : ℕ, A n = ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ j * QAnalogue.qBinom q n j * q ^ ((j + 1).choose 2)) • T (n - j)) ↔
      (∀ n : ℕ, T n = ∑ k ∈ Finset.range (n + 1),
        (q ^ k * QAnalogue.qBinom q n k) • A (n - k)) := by
  constructor
  · intro hA n
    have hsub :
        (∑ k ∈ Finset.range (n + 1), (q ^ k * QAnalogue.qBinom q n k) • A (n - k)) =
          ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
            ((q ^ k * QAnalogue.qBinom q n k) *
              ((-1 : R) ^ j * QAnalogue.qBinom q (n - k) j * q ^ ((j + 1).choose 2))) •
              T (n - (k + j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hA (n - k), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, Nat.sub_sub]
    rw [hsub, sum_range_sum_range_sub_eq]
    have hdiag : ∀ s ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (s + 1),
          ((q ^ k * QAnalogue.qBinom q n k) *
            ((-1 : R) ^ (s - k) * QAnalogue.qBinom q (n - k) (s - k) *
              q ^ ((s - k + 1).choose 2))) • T (n - (k + (s - k)))) =
          if s = 0 then T n else 0 := by
      intro s hs; rw [Finset.mem_range] at hs
      have hterm : ∀ k ∈ Finset.range (s + 1),
          ((q ^ k * QAnalogue.qBinom q n k) *
            ((-1 : R) ^ (s - k) * QAnalogue.qBinom q (n - k) (s - k) *
              q ^ ((s - k + 1).choose 2))) • T (n - (k + (s - k))) =
            (QAnalogue.qBinom q n s *
              ((-1 : R) ^ (s - k) * QAnalogue.qBinom q s (s - k) *
                q ^ ((s - k + 1).choose 2) * q ^ (s - (s - k)))) • T (n - s) := by
        intro k hk; rw [Finset.mem_range] at hk
        have hks : k ≤ s := Nat.lt_succ_iff.mp hk
        have hks_add : k + (s - k) = s := Nat.add_sub_of_le hks
        have hsub_sub : s - (s - k) = k := Nat.sub_sub_self hks
        have hqb := qBinom_mul_qBinom_sub q (by omega : k + (s - k) ≤ n)
        rw [hks_add, ← QAnalogue.qBinom_sub_self q (by omega : k ≤ s)] at hqb
        rw [hks_add, hsub_sub]
        congr 1
        linear_combination q ^ k * (-1 : R) ^ (s - k) * q ^ ((s - k + 1).choose 2) * hqb
      have hrefl :
          (∑ k ∈ Finset.range (s + 1),
            (-1 : R) ^ (s - k) * QAnalogue.qBinom q s (s - k) *
              q ^ ((s - k + 1).choose 2) * q ^ (s - (s - k))) =
            ∑ j ∈ Finset.range (s + 1),
              (-1 : R) ^ j * QAnalogue.qBinom q s j * q ^ ((j + 1).choose 2) * q ^ (s - j) := by
        rw [← Finset.sum_range_reflect (fun j ↦ (-1 : R) ^ j * QAnalogue.qBinom q s j *
          q ^ ((j + 1).choose 2) * q ^ (s - j)) (s + 1)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum, hrefl,
        qBinom_triangular_orthogonality q s]
      rcases s with _ | s <;> simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp
  · intro hT n
    have hsub :
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ j * QAnalogue.qBinom q n j * q ^ ((j + 1).choose 2)) • T (n - j)) =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
            (((-1 : R) ^ j * QAnalogue.qBinom q n j * q ^ ((j + 1).choose 2)) *
              (q ^ k * QAnalogue.qBinom q (n - j) k)) • A (n - (j + k)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hT (n - j), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, Nat.sub_sub]
    rw [hsub, sum_range_sum_range_sub_eq]
    have hdiag : ∀ s ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (s + 1),
          (((-1 : R) ^ j * QAnalogue.qBinom q n j * q ^ ((j + 1).choose 2)) *
            (q ^ (s - j) * QAnalogue.qBinom q (n - j) (s - j))) • A (n - (j + (s - j)))) =
          if s = 0 then A n else 0 := by
      intro s hs; rw [Finset.mem_range] at hs
      have hterm : ∀ j ∈ Finset.range (s + 1),
          (((-1 : R) ^ j * QAnalogue.qBinom q n j * q ^ ((j + 1).choose 2)) *
            (q ^ (s - j) * QAnalogue.qBinom q (n - j) (s - j))) • A (n - (j + (s - j))) =
            (QAnalogue.qBinom q n s *
              ((-1 : R) ^ j * QAnalogue.qBinom q s j * q ^ ((j + 1).choose 2) * q ^ (s - j))) •
              A (n - s) := by
        intro j hj; rw [Finset.mem_range] at hj
        have hjs_add : j + (s - j) = s := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)
        have hqb := qBinom_mul_qBinom_sub q (by omega : j + (s - j) ≤ n)
        rw [hjs_add] at hqb
        rw [hjs_add]
        congr 1
        linear_combination (-1 : R) ^ j * q ^ ((j + 1).choose 2) * q ^ (s - j) * hqb
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum,
        qBinom_triangular_orthogonality q s]
      rcases s with _ | s <;> simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp

/-- Prefix-bounded version of `qBinom_triangular_inversion` requiring the forward decomposition only
for indices $m \le n$. -/
theorem qBinom_triangular_inversion_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : R) (A T : ℕ → M) {n : ℕ}
    (h : ∀ m ≤ n, A m = ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ j * QAnalogue.qBinom q m j * q ^ ((j + 1).choose 2)) • T (m - j)) :
    T n = ∑ k ∈ Finset.range (n + 1), (q ^ k * QAnalogue.qBinom q n k) • A (n - k) := by
  let T' : ℕ → M := fun m ↦ if m ≤ n then T m else 0
  let A' : ℕ → M := fun m ↦ ∑ j ∈ Finset.range (m + 1),
    ((-1 : R) ^ j * QAnalogue.qBinom q m j * q ^ ((j + 1).choose 2)) • T' (m - j)
  have hinv := (qBinom_triangular_inversion q A' T').mp (fun _ ↦ rfl) n
  have hTn : T' n = T n := ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn
  rw [← hTn, hinv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hAm : A' (n - k) = A (n - k) := by
    rw [h (n - k) (Nat.sub_le n k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [T']
    rw [ite_eq_left_iff.mpr fun hnot ↦
      absurd (Nat.le_trans (Nat.sub_le (n - k) j) (Nat.sub_le n k)) hnot]
  rw [hAm]

/-- Formal power series triangular inverse: expresses $\Theta(-X / (q^{n + 1} x), u / q)$ in
`ℂ⟦X⟧` as a finite linear combination of negative-index `formalDeformedHomogeneous`. -/
theorem formalPartialTheta_eq_sum_formalDeformedHomogeneous_neg {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    PowerSeries.rescale (-(1 / ((q : ℂ) ^ (n + 1) * x))) (formalPartialTheta (u / (q : ℂ))) =
      ∑ k ∈ Finset.range (n + 1),
        ((q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1)) •
          formalDeformedHomogeneous (-(n : ℂ) + (k : ℂ) - 1) x u q := by
  let A : ℕ → ℂ⟦X⟧ := fun m ↦
    (TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * x ^ (m + 1)) •
      formalDeformedHomogeneous (-(m : ℂ) - 1) x u q
  let T : ℕ → ℂ⟦X⟧ := fun m ↦
    PowerSeries.rescale (-(1 / ((q : ℂ) ^ (m + 1) * x))) (formalPartialTheta (u / (q : ℂ)))
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hA : ∀ m : ℕ, A m = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ j * QAnalogue.qBinom (q : ℂ) m j * (q : ℂ) ^ ((j + 1).choose 2)) •
        T (m - j) := fun m ↦ by
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm m
    have hxpow : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    have hc : (TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * x ^ (m + 1)) *
        (x ^ (-(m : ℂ) - 1) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) = 1 := by
      rw [cpow_neg_nat_sub_one, mul_comm (TauCeti.qPochhammer (q : ℂ) (q : ℂ) m)]
      field_simp [hqqm, hxpow]
    dsimp only [A]
    rw [formalDeformedHomogeneous_neg_succ_eq_sum_partialTheta hq0 hq1 m hx u, smul_smul, hc,
      one_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show m + 1 - j = (m - j) + 1 by omega]
  have hT := (qBinom_triangular_inversion (q : ℂ) A T).mp hA n
  dsimp only [T, A] at hT
  rw [hT]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  rw [smul_smul, Nat.cast_sub hkn,
    show -((n : ℂ) - (k : ℂ)) - 1 = -(n : ℂ) + (k : ℂ) - 1 by ring]
  congr 1; ring

/-- Analytic triangular inverse: for $0 < q < 1$ and $x \ne 0$, expresses
$\Theta(-y / (q^{n + 1} x), u / q)$ as a finite linear combination of negative-index
$\mathrm{R}_{-n + k - 1}(x, y; u \mid q)$ on both $\lVert u \rVert < q$ and the threshold disk
$\lVert u \rVert = q$, $\lVert y / x \rVert < q^{n + 1}$. -/
theorem partialTheta_eq_sum_deformedHomogeneous_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ (n + 1))) :
    partialTheta (-(y / ((q : ℂ) ^ (n + 1) * x))) (u / (q : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1) *
          deformedHomogeneous (-(n : ℂ) + (k : ℂ) - 1) x y u q := by
  let A : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * x ^ (m + 1) *
      deformedHomogeneous (-(m : ℂ) - 1) x y u q
  let T : ℕ → ℂ := fun m ↦ partialTheta (-(y / ((q : ℂ) ^ (m + 1) * x))) (u / (q : ℂ))
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hA : ∀ m ≤ n, A m = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ j * QAnalogue.qBinom (q : ℂ) m j * (q : ℂ) ^ ((j + 1).choose 2)) •
        T (m - j) := fun m hm ↦ by
    have hm_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ (m + 1)) := by
      rcases h with hu | ⟨hu, hy⟩
      · exact Or.inl hu
      · refine Or.inr ⟨hu, hy.trans_le ?_⟩
        exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.add_le_add_right hm 1)
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm m
    have hxpow : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    have hc : (TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * x ^ (m + 1)) *
        ((x ^ (m + 1))⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) = 1 := by
      field_simp [hqqm, hxpow]
    dsimp only [A]
    rw [deformedHomogeneous_neg_succ_eq_sum_partialTheta' hq0 hq1 m hx hm_cond, ← mul_assoc, hc,
      one_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [smul_eq_mul, show m + 1 - j = (m - j) + 1 by omega]
  have hT := qBinom_triangular_inversion_of_le (q : ℂ) A T hA
  dsimp only [T, A] at hT
  rw [hT]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  rw [smul_eq_mul, Nat.cast_sub hkn,
    show -((n : ℂ) - (k : ℂ)) - 1 = -(n : ℂ) + (k : ℂ) - 1 by ring]; ring

/-- Analytic triangular inverse for $\lVert u \rVert < q$, valid for every $y \in \mathbb{C}$. -/
theorem partialTheta_eq_sum_deformedHomogeneous_neg_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    partialTheta (-(y / ((q : ℂ) ^ (n + 1) * x))) (u / (q : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        (q : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) n k *
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - k) * x ^ (n - k + 1) *
          deformedHomogeneous (-(n : ℂ) + (k : ℂ) - 1) x y u q :=
  partialTheta_eq_sum_deformedHomogeneous_neg hq0 hq1 n hx (Or.inl hu)

end TriangularInversion

/-! ### Section 6.4: Explicit low-order direct and inverse formulas -/

section LowOrderExamples

/-- Explicit partial-theta formula for $\mathrm{R}_{-2}(x, y; u \mid q)$. -/
theorem deformedHomogeneous_neg_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ 2)) :
    deformedHomogeneous (-2) x y u q =
      ((x ^ 2)⁻¹ / (1 - (q : ℂ))) *
        (partialTheta (-(y / ((q : ℂ) ^ 2 * x))) (u / (q : ℂ)) -
          (q : ℂ) * partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ))) := by
  have h3 := deformedHomogeneous_neg_succ_eq_sum_partialTheta' hq0 hq1 1 hx h
  norm_num at h3
  rw [h3]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
  norm_num; ring

/-- Explicit partial-theta formula for $\mathrm{R}_{-3}(x, y; u \mid q)$. -/
theorem deformedHomogeneous_neg_three {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ 3)) :
    deformedHomogeneous (-3) x y u q =
      ((x ^ 3)⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) 2) *
        (partialTheta (-(y / ((q : ℂ) ^ 3 * x))) (u / (q : ℂ)) -
          (1 + (q : ℂ)) * (q : ℂ) * partialTheta (-(y / ((q : ℂ) ^ 2 * x))) (u / (q : ℂ)) +
          (q : ℂ) ^ 3 * partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ))) := by
  have h3 := deformedHomogeneous_neg_succ_eq_sum_partialTheta' hq0 hq1 2 hx h
  norm_num at h3
  rw [h3]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, QAnalogue.qInt_succ,
    QAnalogue.qInt_zero, QAnalogue.qBinom_self]
  norm_num; ring

/-- Explicit partial-theta formula for $\mathrm{R}_{-4}(x, y; u \mid q)$. -/
theorem deformedHomogeneous_neg_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ 4)) :
    deformedHomogeneous (-4) x y u q =
      ((x ^ 4)⁻¹ / TauCeti.qPochhammer (q : ℂ) (q : ℂ) 3) *
        (partialTheta (-(y / ((q : ℂ) ^ 4 * x))) (u / (q : ℂ)) -
          (1 + (q : ℂ) + (q : ℂ) ^ 2) * (q : ℂ) *
            partialTheta (-(y / ((q : ℂ) ^ 3 * x))) (u / (q : ℂ)) +
          (1 + (q : ℂ) + (q : ℂ) ^ 2) * (q : ℂ) ^ 3 *
            partialTheta (-(y / ((q : ℂ) ^ 2 * x))) (u / (q : ℂ)) -
          (q : ℂ) ^ 6 * partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ))) := by
  have h3 := deformedHomogeneous_neg_succ_eq_sum_partialTheta' hq0 hq1 3 hx h
  norm_num at h3
  rw [h3]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hqb32 : QAnalogue.qBinom (q : ℂ) 3 2 = 1 + (q : ℂ) + (q : ℂ) ^ 2 := by
    rw [show (2 : ℕ) = 3 - 1 by rfl, QAnalogue.qBinom_sub_self (q : ℂ) (by omega : 1 ≤ 3),
      QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right]; ring
  have hch4 : (4 : ℕ).choose 2 = 6 := by decide
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, QAnalogue.qInt_succ,
    QAnalogue.qInt_zero, QAnalogue.qBinom_self]
  rw [hqb32, show (3 + 1 : ℕ) = 4 from rfl, hch4]
  norm_num; ring

/-- Lowest-order inverse identity $\Theta(-y / (q x), u / q) = x \mathrm{R}_{-1}(x, y; u \mid q)$,
valid unconditionally in $y$ and $u$. -/
theorem partialTheta_shift_one_eq_deformedHomogeneous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℂ} (hx : x ≠ 0) (y u : ℂ) :
    partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ)) =
      x * deformedHomogeneous (-1) x y u q := by
  rw [deformedHomogeneous_neg_one hq0 hq1 hx y u, mul_inv_cancel_left₀ hx]

/-- Second inverse identity $\Theta(-y / (q^2 x), u / q) = (1 - q) x^2 \mathrm{R}_{-2}(x, y; u
\mid q) + q x \mathrm{R}_{-1}(x, y; u \mid q)$. -/
theorem partialTheta_shift_two_eq_deformedHomogeneous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x y u : ℂ} (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q ^ 2)) :
    partialTheta (-(y / ((q : ℂ) ^ 2 * x))) (u / (q : ℂ)) =
      (1 - (q : ℂ)) * x ^ 2 * deformedHomogeneous (-2) x y u q +
        (q : ℂ) * x * deformedHomogeneous (-1) x y u q := by
  have h2 := partialTheta_eq_sum_deformedHomogeneous_neg hq0 hq1 1 hx h
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
  norm_num

end LowOrderExamples

/-! ### Section 6.5: Scaled asymptotic limit -/

section AsymptoticLimit

/-- The $i$-th summand $(-1)^i \frac{q^{\binom{i + 1}{2}}}{(q; q)_i}
\Theta(-q^{i - 1} y / x, u / q)$ in the scaled asymptotic limit of
$x^{n + 1} \mathrm{R}_{-n - 1}(x, q^n y; u \mid q)$. -/
noncomputable def asymptoticThetaTerm (x y u : ℂ) (q : ℝ) (i : ℕ) : ℂ :=
  (-1 : ℂ) ^ i * ((q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
    partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ))

/-- Defining formula for `asymptoticThetaTerm`. -/
theorem asymptoticThetaTerm_def (x y u : ℂ) (q : ℝ) (i : ℕ) :
    asymptoticThetaTerm x y u q i =
      (-1 : ℂ) ^ i * ((q : ℂ) ^ ((i + 1).choose 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
        partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ)) := rfl

private lemma norm_ofReal_qPochhammer (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) m‖ = TauCeti.qPochhammer q q m := by
  have hcast : TauCeti.qPochhammer (q : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer q q m : ℝ) : ℂ) := by
    simpa using (TauCeti.map_qPochhammer Complex.ofRealHom q q m).symm
  rw [hcast, Complex.norm_of_nonneg (qPochhammer_real_pos hq0 hq1 m).le]

private lemma norm_asymptoticThetaTerm_le_of_norm_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x u : ℂ) (hu : ‖u‖ < q) {R : ℝ} {y : ℂ} (hy : ‖y‖ ≤ R) (i : ℕ) :
    ‖asymptoticThetaTerm x y u q i‖ ≤
      (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, ‖u / (q : ℂ)‖ ^ (k.choose 2) * (q⁻¹ * (R / ‖x‖)) ^ k := by
  have hQ : ‖u / (q : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg hq0.le, div_lt_one hq0]; exact hu
  have hz : ‖-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))‖ ≤ q⁻¹ * (R / ‖x‖) := by
    have hqpow : q ^ ((i : ℤ) - 1) ≤ q⁻¹ := by
      rw [← zpow_neg_one q]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    rw [norm_neg, norm_mul, norm_zpow, Complex.norm_of_nonneg hq0.le, norm_div]
    exact mul_le_mul hqpow (div_le_div_of_nonneg_right hy (norm_nonneg x))
      (div_nonneg (norm_nonneg y) (norm_nonneg x)) (inv_nonneg.mpr hq0.le)
  have htheta := norm_partialTheta_le hQ hz
  have hqinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_real_pos hq0 hq1
  have hdiv : q ^ ((i + 1).choose 2) / TauCeti.qPochhammer q q i ≤
      q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q :=
    div_le_div_of_nonneg_left (pow_nonneg hq0.le _) hqinf_pos
      (qPochhammerInf_real_le_qPochhammer hq0 hq1 i)
  have htheta_nn : 0 ≤ ‖partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ))‖ :=
    norm_nonneg _
  rw [asymptoticThetaTerm_def, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_div, norm_pow, Complex.norm_of_nonneg hq0.le, norm_ofReal_qPochhammer q hq0.le hq1 i]
  exact mul_le_mul hdiv htheta htheta_nn (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le)

private lemma summable_real_pow_choose_two_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun i : ℕ ↦ q ^ ((i + 1).choose 2) :=
  (summable_geometric_of_lt_one hq0 hq1).of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _)
    fun i ↦ pow_le_pow_of_le_one hq0 hq1.le (self_le_choose_two_succ i)

/-- Absolute summability of `asymptoticThetaTerm x y u q` for $0 < q < 1$, $\lVert u \rVert < q$,
and every $x, y \in \mathbb{C}$. -/
theorem summable_norm_asymptoticThetaTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x y : ℂ)
    {u : ℂ} (hu : ‖u‖ < q) :
    Summable fun i : ℕ ↦ ‖asymptoticThetaTerm x y u q i‖ := by
  let C : ℝ :=
    (TauCeti.qPochhammerInf q q)⁻¹ *
      ∑' k : ℕ, ‖u / (q : ℂ)‖ ^ (k.choose 2) * (q⁻¹ * (‖y‖ / ‖x‖)) ^ k
  refine ((summable_real_pow_choose_two_succ hq0.le hq1).mul_right C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  calc ‖asymptoticThetaTerm x y u q i‖
      ≤ (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, ‖u / (q : ℂ)‖ ^ (k.choose 2) * (q⁻¹ * (‖y‖ / ‖x‖)) ^ k :=
        norm_asymptoticThetaTerm_le_of_norm_le hq0 hq1 x u hu le_rfl i
    _ = q ^ ((i + 1).choose 2) * C := by simp only [C, div_eq_mul_inv]; ring

/-- Summability of `asymptoticThetaTerm x y u q` for $0 < q < 1$, $\lVert u \rVert < q$, and
every $x, y \in \mathbb{C}$. -/
theorem summable_asymptoticThetaTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x y : ℂ)
    {u : ℂ} (hu : ‖u‖ < q) : Summable (asymptoticThetaTerm x y u q) :=
  (summable_norm_asymptoticThetaTerm hq0 hq1 x y hu).of_norm

private lemma scaled_deformedHomogeneous_neg_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    x ^ (n + 1) * deformedHomogeneous (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) u q =
      ∑' i : ℕ,
        (if i ≤ n then (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ else 0) *
          asymptoticThetaTerm x y u q i := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
  have hxpow : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
  rw [deformedHomogeneous_neg_succ_eq_sum_partialTheta_of_lt' hq0 hq1 n hx ((q : ℂ) ^ n * y) hu,
    ← mul_assoc, mul_div_assoc', mul_inv_cancel₀ hxpow, one_div, Finset.mul_sum]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp hi
    have hqqi := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm i
    have hqqni := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm (n - i)
    have hqb := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq_norm hin
    have hqbin_eq : (TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ * QAnalogue.qBinom (q : ℂ) n i =
        (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ *
          (TauCeti.qPochhammer (q : ℂ) (q : ℂ) i)⁻¹ := by
      rw [hqb]; field_simp [hqqn, hqqi, hqqni]
    have hpow : (q : ℂ) ^ n / (q : ℂ) ^ (n + 1 - i) = (q : ℂ) ^ ((i : ℤ) - 1) := by
      rw [← zpow_natCast (q : ℂ) n, ← zpow_natCast (q : ℂ) (n + 1 - i), ← zpow_sub₀ hqC,
        Nat.cast_sub (by omega : i ≤ n + 1)]
      congr 1; push_cast; ring
    have harg : -((q : ℂ) ^ n * y / ((q : ℂ) ^ (n + 1 - i) * x)) =
        -((q : ℂ) ^ ((i : ℤ) - 1) * (y / x)) := by
      rw [mul_div_mul_comm, hpow]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hin hnot, asymptoticThetaTerm_def, harg]
    calc (TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ *
          ((-1 : ℂ) ^ i * QAnalogue.qBinom (q : ℂ) n i * (q : ℂ) ^ ((i + 1).choose 2) *
            partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ)))
        = ((-1 : ℂ) ^ i * ((TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)⁻¹ *
            QAnalogue.qBinom (q : ℂ) n i) * (q : ℂ) ^ ((i + 1).choose 2)) *
            partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ)) := by ring
      _ = (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ *
            ((-1 : ℂ) ^ i * ((q : ℂ) ^ ((i + 1).choose 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) i) *
              partialTheta (-((q : ℂ) ^ ((i : ℤ) - 1) * (y / x))) (u / (q : ℂ))) := by
          rw [hqbin_eq, div_eq_mul_inv]; ring
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hi), zero_mul]

private lemma tendstoUniformlyOn_deformedHomogeneous_neg_scaled_closedBall {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ < q) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * deformedHomogeneous (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) u q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, asymptoticThetaTerm x y u q i)
      Filter.atTop (Metric.closedBall (0 : ℂ) R) := by
  let cInf : ℂ := (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹
  let d : ℕ → ℕ → ℂ := fun n i ↦
    if i ≤ n then (TauCeti.qPochhammer (q : ℂ) (q : ℂ) (n - i))⁻¹ else 0
  let C_M : ℝ := ∑' k : ℕ, ‖u / (q : ℂ)‖ ^ (k.choose 2) * (q⁻¹ * (R / ‖x‖)) ^ k
  let B : ℕ → ℝ := fun i ↦ (q ^ ((i + 1).choose 2) / TauCeti.qPochhammerInf q q) * C_M
  have hq_normC : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hqinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_real_pos hq0 hq1
  have hC_M_nn : 0 ≤ C_M := tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (mul_nonneg (inv_nonneg.mpr hq0.le) (div_nonneg hR (norm_nonneg x))) k)
  have hB_sum : Summable B := by
    refine (summable_real_pow_choose_two_succ hq0.le hq1).mul_right
      ((TauCeti.qPochhammerInf q q)⁻¹ * C_M) |>.congr fun i ↦ ?_
    dsimp only [B]; rw [div_eq_mul_inv]; ring
  have hcInf_norm : ‖cInf‖ = (TauCeti.qPochhammerInf q q)⁻¹ := by
    dsimp only [cInf]
    rw [norm_inv, ← ofReal_qPochhammerInf hq0 hq1, Complex.norm_of_nonneg hqinf_pos.le]
  have hd_norm : ∀ n i : ℕ, ‖d n i‖ ≤ (TauCeti.qPochhammerInf q q)⁻¹ := fun n i ↦ by
    dsimp only [d]; split_ifs
    · rw [norm_inv, norm_ofReal_qPochhammer q hq0.le hq1 (n - i)]
      exact inv_anti₀ hqinf_pos (qPochhammerInf_real_le_qPochhammer hq0 hq1 (n - i))
    · rw [norm_zero]; exact inv_nonneg.mpr hqinf_pos.le
  have hdiff_le : ∀ n i : ℕ, ‖cInf - d n i‖ ≤ 2 * (TauCeti.qPochhammerInf q q)⁻¹ := fun n i ↦
    (norm_sub_le cInf (d n i)).trans (by linarith [hcInf_norm, hd_norm n i])
  have hdom_sum : Summable fun i : ℕ ↦ (2 * (TauCeti.qPochhammerInf q q)⁻¹) * B i :=
    hB_sum.mul_left _
  have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ ∑' i : ℕ, ‖cInf - d n i‖ * B i) Filter.atTop
      (nhds 0) := by
    have hpt : ∀ i : ℕ, Filter.Tendsto (fun n : ℕ ↦ ‖cInf - d n i‖ * B i) Filter.atTop (nhds 0) :=
      fun i ↦ by
        have hsub_top : Filter.Tendsto (fun n : ℕ ↦ n - i) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun n hn ↦ by omega⟩
        have hqinf_ne : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
          TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_normC hq_normC
        have hd_lim : Filter.Tendsto (fun n : ℕ ↦ d n i) Filter.atTop (nhds cInf) := by
          refine ((TauCeti.tendsto_qPochhammer hq_normC (q : ℂ)).comp hsub_top |>.inv₀
            hqinf_ne).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop i] with n hn
          dsimp only [d]
          rw [Function.comp_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot]
        have hn0 : Filter.Tendsto (fun n : ℕ ↦ ‖cInf - d n i‖) Filter.atTop (nhds 0) := by
          simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := cInf)).sub hd_lim).norm
        simpa only [zero_mul] using hn0.mul_const (B i)
    have hts := tendsto_tsum_of_dominated_convergence (G := ℝ) hdom_sum hpt
      (Filter.Eventually.of_forall fun n i ↦ by
        have hB_nn : 0 ≤ B i := mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB_nn)]
        exact mul_le_mul_of_nonneg_right (hdiff_le n i) hB_nn)
    simpa only [tsum_zero] using hts
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim_zero.eventually (gt_mem_nhds hε)] with n hn y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [dist_eq_norm, scaled_deformedHomogeneous_neg_eq_tsum hq0 hq1 n hx y hu]
  have hs_f := (summable_asymptoticThetaTerm hq0 hq1 x y hu).mul_left cInf
  have hs_F : Summable fun i : ℕ ↦ d n i * asymptoticThetaTerm x y u q i :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      dsimp only [d]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hi), zero_mul]
  have hs_diff : Summable fun i : ℕ ↦ (cInf - d n i) * asymptoticThetaTerm x y u q i :=
    (hs_f.sub hs_F).congr fun i ↦ (sub_mul cInf (d n i) _).symm
  have hdiff_tsum :
      cInf * (∑' i : ℕ, asymptoticThetaTerm x y u q i) -
          ∑' i : ℕ, d n i * asymptoticThetaTerm x y u q i =
        ∑' i : ℕ, (cInf - d n i) * asymptoticThetaTerm x y u q i := by
    rw [← tsum_mul_left, ← hs_f.tsum_sub hs_F]
    exact tsum_congr fun i ↦ (sub_mul cInf (d n i) _).symm
  have hs_err : Summable fun i : ℕ ↦ ‖cInf - d n i‖ * B i :=
    hdom_sum.of_nonneg_of_le (fun i ↦ mul_nonneg (norm_nonneg _)
      (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn))
      fun i ↦ mul_le_mul_of_nonneg_right (hdiff_le n i)
        (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) hqinf_pos.le) hC_M_nn)
  have hnorm_le :
      ‖∑' i : ℕ, (cInf - d n i) * asymptoticThetaTerm x y u q i‖ ≤
        ∑' i : ℕ, ‖cInf - d n i‖ * B i := by
    refine (norm_tsum_le_tsum_norm hs_diff.norm).trans (hs_diff.norm.tsum_le_tsum (fun i ↦ ?_)
      hs_err)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_asymptoticThetaTerm_le_of_norm_le hq0 hq1 x u hu hy i) (norm_nonneg _)
  exact (hdiff_tsum ▸ hnorm_le).trans_lt hn

/-- Scaled asymptotic limit of negative-index $u$-deformed homogeneous functions, converging locally
uniformly in $y \in \mathbb{C}$ for $0 < q < 1$, $\lVert u \rVert < q$, and $x \ne 0$. -/
theorem tendstoLocallyUniformly_deformedHomogeneous_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ < q) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (y : ℂ) ↦
        x ^ (n + 1) * deformedHomogeneous (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) u q)
      (fun y : ℂ ↦
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ * ∑' i : ℕ, asymptoticThetaTerm x y u q i)
      Filter.atTop := by
  refine tendstoLocallyUniformly_of_forall_exists_nhds fun y ↦ ?_
  refine ⟨Metric.closedBall (0 : ℂ) (‖y‖ + 1), ?_,
    tendstoUniformlyOn_deformedHomogeneous_neg_scaled_closedBall hq0 hq1 hx hu (‖y‖ + 1)
      (by positivity)⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y one_pos) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ = ‖(z - y) + y‖ := by ring_nf
    _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ 1 + ‖y‖ := by linarith
    _ = ‖y‖ + 1 := add_comm 1 ‖y‖

/-- Pointwise scaled asymptotic limit of $x^{n + 1} \mathrm{R}_{-n - 1}(x, q^n y; u \mid q)$ for
$0 < q < 1$, $\lVert u \rVert < q$, $x \ne 0$, and $y \in \mathbb{C}$. -/
theorem tendsto_deformedHomogeneous_neg_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x u : ℂ}
    (hx : x ≠ 0) (hu : ‖u‖ < q) (y : ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        x ^ (n + 1) * deformedHomogeneous (-(n : ℂ) - 1) x ((q : ℂ) ^ n * y) u q)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        ∑' i : ℕ, asymptoticThetaTerm x y u q i)) :=
  (tendstoLocallyUniformly_deformedHomogeneous_neg_scaled
    hq0 hq1 hx hu).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ y)

end AsymptoticLimit

end Papers.arxiv_2607_19622
