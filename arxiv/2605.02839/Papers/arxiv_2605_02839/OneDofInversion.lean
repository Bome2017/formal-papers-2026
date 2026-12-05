module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.OneDegreeOfFreedom
public import Papers.arxiv_2605_02839.OneDofNormalForm
import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# One-Degree-of-Freedom Normal Form Inversion Formulas ($N_m$)

This module formalizes Equation (2.4) (`\label{Nm}`, `hamcomb05.tex:285-290`) and low-order
inversion formulas from Section 2.1 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839`):

- Weighted partition indices (`totalCount`, `prodFactorial`, `weightedPartitions`).
- Explicit low-order normal form coefficients (`eq_N2`, `eq_N3`, `eq_N4`, `eq_N2_N3_N4_lam_one`).
- **Equation (2.4) (sharp exponent repair)** (`\label{Nm}`, `eq_Nm_general`, `eq_Nm_lam_one`)
  and its Case 1 exponent discrepancy witness (`eq_Nm_literal_exponent_discrepancy`) for
  $\lambda^{|\alpha| - m}$ vs. $\lambda^{|\alpha| - 1}$.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators
open MvPowerSeries

public section

/-! ## 1. Equation (2.4): Explicit Inversion Formulas for $N_m$ -/

/-- Total multiplicity $|\alpha| = \sum_j \alpha_j$ of $\alpha : \mathbb{N} \to_0 \mathbb{N}$. -/
def totalCount (α : ℕ →₀ ℕ) : ℕ := α.sum fun _ c => c
theorem totalCount_def (α : ℕ →₀ ℕ) : totalCount α = α.sum fun _ c => c := by rfl

/-- Product of factorials $\alpha! = \prod_j (\alpha_j)!$ of a multi-index $\alpha$. -/
def prodFactorial (α : ℕ →₀ ℕ) : ℕ := α.prod fun _ c => c.factorial
theorem prodFactorial_def (α : ℕ →₀ ℕ) : prodFactorial α = α.prod fun _ c => c.factorial := by rfl

/-- The finite set of weighted partitions $\alpha : \mathbb{N} \to_0 \mathbb{N}$ supported on
$\{2, \dots, r + 1\}$ satisfying $\sum_{j=2}^{r+1} (j - 1) \alpha_j = r$ (equation (2.4), with
$r = m - 1$). -/
def weightedPartitions (r : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.range (r + 1)).biUnion fun k => Finset.finsuppAntidiag (Finset.Icc 2 (r + 1)) k).filter
    fun α => (∑ j ∈ Finset.Icc 2 (r + 1), (j - 1) * α j) = r
theorem mem_weightedPartitions (r : ℕ) (α : ℕ →₀ ℕ) :
    α ∈ weightedPartitions r ↔
      α.support ⊆ Finset.Icc 2 (r + 1) ∧
      (∑ j ∈ Finset.Icc 2 (r + 1), (j - 1) * α j) = r := by
  simp only [weightedPartitions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag]
  refine ⟨fun ⟨⟨_, _, _, hsupp⟩, hw⟩ => ⟨hsupp, hw⟩, fun ⟨hsupp, hw⟩ => ?_⟩
  refine ⟨⟨∑ j ∈ Finset.Icc 2 (r + 1), α j, ?_, rfl, hsupp⟩, hw⟩
  have hle : ∑ j ∈ Finset.Icc 2 (r + 1), α j ≤ ∑ j ∈ Finset.Icc 2 (r + 1), (j - 1) * α j :=
    Finset.sum_le_sum fun j hj => Nat.le_mul_of_pos_left (α j) (by rw [Finset.mem_Icc] at hj; omega)
  omega

private theorem coeff_N_star_eq_sum_pow {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.coeff m N_star =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        ((lam / (m : ℂ)) * (Nat.choose (m - 1 + k) k : ℂ) * lam⁻¹ ^ k) *
          PowerSeries.coeff (m - 1) ((shiftDivX (opS lam H₀)) ^ k) := by
  let S := opS lam H₀; let ν : PowerSeries ℂ := PowerSeries.C lam * PowerSeries.X + N_star
  let nuInv : PowerSeries ℂ := PowerSeries.C lam⁻¹ * PowerSeries.X -
    PowerSeries.C lam⁻¹ * S.subst (PowerSeries.C lam⁻¹ * PowerSeries.X)
  have hinv := theo_NF_1dof_inv hlam hH₀ hN0 hN1 hflow hinit hend
  let P : PowerSeries ℂ := PowerSeries.X - PowerSeries.C lam⁻¹ * S
  let Q : PowerSeries ℂ := PowerSeries.C lam⁻¹ * ν
  have hQ0 : PowerSeries.constantCoeff Q = 0 := by
    simp [Q, ν, show PowerSeries.constantCoeff N_star = 0 by simpa using hN0]
  have hP_eq : P = nuInv.subst (PowerSeries.C lam * PowerSeries.X) := by
    ext k; rw [coeff_subst_C_mul_X]
    simp only [P, nuInv, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_subst_C_mul_X]
    by_cases hk1 : k = 1
    · subst hk1; simp only [↓reduceIte, mul_one, pow_one, S, coeff_opS_one, mul_zero, sub_zero]
      field_simp [hlam]
    · simp only [hk1, ↓reduceIte, mul_zero, zero_sub]
      rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_right_comm (lam ^ k), ← mul_pow,
        mul_inv_cancel₀ hlam, one_pow, one_mul]
  have hPQ : P.subst Q = PowerSeries.X := by
    have hhsQ : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ0
    have hhsL : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.X : PowerSeries ℂ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [hP_eq, PowerSeries.subst_comp_subst_apply hhsL hhsQ, ← PowerSeries.coe_substAlgHom hhsQ,
      map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C, PowerSeries.subst_X hhsQ]
    change nuInv.subst (PowerSeries.C lam * Q) = PowerSeries.X
    rw [show PowerSeries.C lam * Q = ν by simp [Q, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam]]
    exact hinv.2
  let σ : PowerSeries ℂ := PowerSeries.C lam⁻¹ * shiftDivX S
  have hσ0 : PowerSeries.constantCoeff σ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [σ, S]
  have hP_fac : P = PowerSeries.X * (1 - σ) := by
    simp only [P, σ, mul_sub, mul_one]; rw [mul_left_comm, X_mul_shiftDivX (coeff_opS_zero lam H₀)]
  rcases exists_inv_of_isUnit_constantCoeff
      (by simp [hσ0] : IsUnit (PowerSeries.constantCoeff (1 - σ))) with ⟨φ, hφ_mul, hφ_unit⟩
  have hQ_eq_T : Q = PowerSeries.lagrangeSeries φ hφ_unit := by
    rw [PowerSeries.eq_lagrangeSeries_iff]; refine ⟨hQ0, ?_⟩
    have hhsQ : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ0
    have h1 : (1 - σ).subst Q * φ.subst Q = 1 := by
      rw [← PowerSeries.coe_substAlgHom hhsQ, ← map_mul, mul_comm (1 - σ) φ, hφ_mul, map_one]
    have h2 : Q * (1 - σ).subst Q = PowerSeries.X := by
      rw [← hPQ, hP_fac, ← PowerSeries.coe_substAlgHom hhsQ, map_mul, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_X hhsQ]
    calc Q = (Q * (1 - σ).subst Q) * φ.subst Q := by rw [mul_assoc, h1, mul_one]
      _ = PowerSeries.X * φ.subst Q := by rw [h2]
  have hlag := PowerSeries.coeff_succ_lagrangeSeries φ hφ_unit (m - 1)
  have hm_eq : (m - 1) + 1 = m := by omega
  rw [hm_eq, ← hQ_eq_T] at hlag
  have hneg0 : PowerSeries.constantCoeff (-σ) = 0 := by simp [hσ0]
  have hφ_pow : φ ^ m = negBinomSeries m (-σ) :=
    eq_negBinomSeries_of_mul_one_add_pow (by omega) hneg0
      (by rw [← mul_pow, ← sub_eq_add_neg, mul_comm (1 - σ) φ, hφ_mul, one_pow])
  have hNm : PowerSeries.coeff m N_star =
      (lam / (m : ℂ)) * PowerSeries.coeff (m - 1) (negBinomSeries m (-σ)) := by
    have hQ_m : PowerSeries.coeff m Q = lam⁻¹ * PowerSeries.coeff m N_star := by
      simp only [Q, ν, mul_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        show m ≠ 1 by omega, ↓reduceIte, mul_zero, zero_add]
    have hcast : algebraMap ℚ ℂ (1 / ((m - 1 : ℕ) + 1 : ℚ)) = 1 / (m : ℂ) := by
      simp only [map_div₀, map_one, map_add, map_natCast]
      rw [← Nat.cast_one, ← Nat.cast_add, hm_eq]
    rw [hQ_m, hcast, hφ_pow] at hlag
    have hmul := congrArg (lam * ·) hlag
    rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul] at hmul; rw [hmul]; ring
  rw [hNm, coeff_negBinomSeries_eq_sum_Icc hneg0 (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hneg_pow : (-σ) ^ k = PowerSeries.C ((-1 : ℂ) ^ k * lam⁻¹ ^ k) * (shiftDivX S) ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, show σ = PowerSeries.C lam⁻¹ * shiftDivX S from rfl,
      mul_pow, ← mul_assoc, show (-1 : PowerSeries ℂ) = PowerSeries.C (-1) by simp,
      ← map_pow, ← map_pow, ← map_mul]
  rw [hneg_pow, PowerSeries.coeff_C_mul]
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (lam / (m : ℂ) * (Nat.choose (m - 1 + k) k : ℂ) * lam⁻¹ ^ k *
    PowerSeries.coeff (m - 1) (shiftDivX S ^ k)) * hsq

/-- Explicit degree-$2$ normal form coefficient: $N_2 = S_2$. -/
theorem eq_N2 {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) :
    PowerSeries.coeff 2 N_star = PowerSeries.coeff 2 (opS lam H₀) := by
  rw [coeff_N_star_eq_sum_pow hlam hH₀ hN0 hN1 hflow hinit hend (by omega),
    show Finset.Icc 1 (2 - 1) = {1} from rfl, Finset.sum_singleton]
  norm_num [Nat.choose, coeff_shiftDivX]; field_simp [hlam]

/-- Explicit degree-$3$ normal form coefficient: $N_3 = S_3 + \frac{2}{\lambda} S_2^2$. -/
theorem eq_N3 {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) :
    PowerSeries.coeff 3 N_star =
      PowerSeries.coeff 3 (opS lam H₀) + (2 / lam) * (PowerSeries.coeff 2 (opS lam H₀)) ^ 2 := by
  rw [coeff_N_star_eq_sum_pow hlam hH₀ hN0 hN1 hflow hinit hend (by omega),
    show Finset.Icc 1 (3 - 1) = {1, 2} from rfl, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, pow_one]
  have hsq : PowerSeries.coeff 2 (shiftDivX (opS lam H₀) ^ 2) =
      (PowerSeries.coeff 2 (opS lam H₀)) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_shiftDivX, sq]
  rw [coeff_shiftDivX, hsq, show Nat.choose 3 1 = 3 by decide, show Nat.choose 4 2 = 6 by decide]
  norm_num; field_simp [hlam]; ring

/-- Explicit degree-$4$ normal form coefficient:
$N_4 = S_4 + \frac{5}{\lambda} S_2 S_3 + \frac{5}{\lambda^2} S_2^3$. -/
theorem eq_N4 {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) :
    PowerSeries.coeff 4 N_star =
      PowerSeries.coeff 4 (opS lam H₀) +
        (5 / lam) * PowerSeries.coeff 2 (opS lam H₀) * PowerSeries.coeff 3 (opS lam H₀) +
        (5 / lam ^ 2) * (PowerSeries.coeff 2 (opS lam H₀)) ^ 3 := by
  rw [coeff_N_star_eq_sum_pow hlam hH₀ hN0 hN1 hflow hinit hend (by omega),
    show Finset.Icc 1 (4 - 1) = {1, 2, 3} from rfl, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, pow_one]
  let u := shiftDivX (opS lam H₀)
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [u]
  have hsq2 : PowerSeries.coeff 2 (u ^ 2) = (PowerSeries.coeff 2 (opS lam H₀)) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, u, sq]
  have hsq3 : PowerSeries.coeff 3 (u ^ 2) =
      2 * PowerSeries.coeff 2 (opS lam H₀) * PowerSeries.coeff 3 (opS lam H₀) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, u]; ring
  have hcub : PowerSeries.coeff 3 (u ^ 3) = (PowerSeries.coeff 2 (opS lam H₀)) ^ 3 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_pow_eq_zero_of_constantCoeff_zero hu0 2 0 (by omega),
      coeff_pow_eq_zero_of_constantCoeff_zero hu0 2 1 (by omega), hsq2, u]; ring
  change _ * PowerSeries.coeff 3 u +
    (_ * PowerSeries.coeff 3 (u ^ 2) + _ * PowerSeries.coeff 3 (u ^ 3)) = _
  rw [show PowerSeries.coeff 3 u = PowerSeries.coeff 4 (opS lam H₀) by simp [u], hsq3, hcub,
    show Nat.choose 4 1 = 4 by decide, show Nat.choose 5 2 = 10 by decide,
    show Nat.choose 6 3 = 20 by decide]
  norm_num; field_simp [hlam]; ring

/-- Specialization of the low-order inversion formulas to $\lambda = 1$:
$N_2 = S_2$, $N_3 = S_3 + 2 S_2^2$, $N_4 = S_4 + 5 S_2 S_3 + 5 S_2^3$. -/
theorem eq_N2_N3_N4_lam_one {F γ : ℝ → FormalSeries 1} {H₀ : FormalSeries 1}
    (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ} (hN0 : PowerSeries.coeff 0 N_star = 0)
    (hN1 : PowerSeries.coeff 1 N_star = 0) (hflow : IsFormalHamFlow F γ)
    (hinit : γ 0 = quadHamiltonian (lam1 1) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 1) + liftXY N_star) :
    PowerSeries.coeff 2 N_star = PowerSeries.coeff 2 (opS 1 H₀) ∧
    PowerSeries.coeff 3 N_star =
      PowerSeries.coeff 3 (opS 1 H₀) + 2 * (PowerSeries.coeff 2 (opS 1 H₀)) ^ 2 ∧
    PowerSeries.coeff 4 N_star =
      PowerSeries.coeff 4 (opS 1 H₀) +
        5 * PowerSeries.coeff 2 (opS 1 H₀) * PowerSeries.coeff 3 (opS 1 H₀) +
        5 * (PowerSeries.coeff 2 (opS 1 H₀)) ^ 3 :=
  ⟨eq_N2 one_ne_zero hH₀ hN0 hN1 hflow hinit hend,
    by simpa using eq_N3 one_ne_zero hH₀ hN0 hN1 hflow hinit hend,
    by simpa using eq_N4 one_ne_zero hH₀ hN0 hN1 hflow hinit hend⟩

private theorem coeff_pow_congr_of_le {f g : PowerSeries ℂ} {r : ℕ}
    (h : ∀ j ≤ r, PowerSeries.coeff j f = PowerSeries.coeff j g) :
    ∀ (k n : ℕ), n ≤ r → PowerSeries.coeff n (f ^ k) = PowerSeries.coeff n (g ^ k) := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro n hn; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp => by
      rw [Finset.mem_antidiagonal] at hp; rw [ih p.1 (by omega), h p.2 (by omega)]
private theorem sum_pow_eq_sum_finsuppAntidiag {R : Type*} [CommSemiring R]
    (s : Finset ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ j ∈ s, f j) ^ k =
      ∑ α ∈ Finset.finsuppAntidiag s k, (Nat.multinomial s α : R) * ∏ j ∈ s, f j ^ (α j) := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]; symm
  refine Finset.sum_bij (fun α _ => (α : ℕ → ℕ))
    (fun α hα => by
      rw [Finset.mem_finsuppAntidiag] at hα; rw [Finset.mem_piAntidiag]
      exact ⟨hα.1, fun i hi => hα.2 (Finsupp.mem_support_iff.mpr hi)⟩)
    (fun _ _ _ _ h => DFunLike.coe_injective h)
    (fun g hg => by
      rw [Finset.mem_piAntidiag] at hg
      refine ⟨Finsupp.onFinset s g hg.2, ?_, by ext i; rfl⟩
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨hg.1, fun i hi => hg.2 i (Finsupp.mem_support_iff.mp hi)⟩)
    (fun _ _ => rfl)

/-- **Equation (2.4) (Sharp Exponent Repair, Section 2.1, `hamcomb05.tex:285-290`)**:
For any $\lambda \ne 0$ and any $m \ge 2$, writing $S_j = [w^j] S[H_0]$ and $N_m = [z^m] N_*$,
$$N_m = \sum_{\alpha \in \mathrm{weightedPartitions}(m - 1)}
  \frac{(m - 1 + |\alpha|)!}{\alpha!\, m!\, \lambda^{|\alpha| - 1}}
  \prod_{j=2}^m S_j^{\alpha_j}.$$ -/
theorem eq_Nm_general {lam : ℂ} (hlam : lam ≠ 0) {F γ : ℝ → FormalSeries 1}
    {H₀ : FormalSeries 1} (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ}
    (hN0 : PowerSeries.coeff 0 N_star = 0) (hN1 : PowerSeries.coeff 1 N_star = 0)
    (hflow : IsFormalHamFlow F γ) (hinit : γ 0 = quadHamiltonian (lam1 lam) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 lam) + liftXY N_star) {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.coeff m N_star =
      ∑ α ∈ weightedPartitions (m - 1),
        (((m - 1 + totalCount α).factorial : ℂ) /
          ((prodFactorial α : ℂ) * (m.factorial : ℂ) * lam ^ (totalCount α - 1))) *
          ∏ j ∈ Finset.Icc 2 m, (PowerSeries.coeff j (opS lam H₀)) ^ (α j) := by
  rw [coeff_N_star_eq_sum_pow hlam hH₀ hN0 hN1 hflow hinit hend hm]
  let S := opS lam H₀; let s := Finset.Icc 2 m
  let T : PowerSeries ℂ := ∑ j ∈ s, PowerSeries.C (PowerSeries.coeff j S) * PowerSeries.X ^ (j - 1)
  have hT_eq : ∀ j ≤ m - 1, PowerSeries.coeff j (shiftDivX S) = PowerSeries.coeff j T := by
    intro j hj; cases j with
    | zero =>
      simp only [coeff_shiftDivX, zero_add, S, coeff_opS_one, T, map_sum, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      exact (Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega : 0 ≠ i - 1), mul_zero]).symm
    | succ r =>
      rw [coeff_shiftDivX]; simp only [T, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      symm; rw [Finset.sum_eq_single (r + 2)
        (fun i hi _ => by rw [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega), mul_zero])
        (fun h => (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim)]; simp
  have hpart : weightedPartitions (m - 1) =
      (Finset.Icc 1 (m - 1)).biUnion fun k =>
        (Finset.finsuppAntidiag s k).filter fun α => (∑ j ∈ s, (j - 1) * α j) = m - 1 := by
    ext α; have hm1 : (m - 1) + 1 = m := by omega
    rw [mem_weightedPartitions, hm1, Finset.mem_biUnion]
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_finsuppAntidiag, s]
    refine ⟨fun ⟨hsupp, hw⟩ => ⟨∑ j ∈ Finset.Icc 2 m, α j, ⟨?_, ?_⟩, ⟨rfl, hsupp⟩, hw⟩,
      fun ⟨_, _, ⟨_, hsupp⟩, hw⟩ => ⟨hsupp, hw⟩⟩
    · by_contra h0
      have hz := Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.Icc 2 m, α j = 0)
      have : ∑ j ∈ Finset.Icc 2 m, (j - 1) * α j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
      omega
    · have hle : ∑ j ∈ Finset.Icc 2 m, α j ≤ ∑ j ∈ Finset.Icc 2 m, (j - 1) * α j :=
        Finset.sum_le_sum fun j hj =>
          Nat.le_mul_of_pos_left (α j) (by rw [Finset.mem_Icc] at hj; omega)
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (m - 1)) : Set ℕ)
      (fun k => (Finset.finsuppAntidiag s k).filter
        fun α => (∑ j ∈ s, (j - 1) * α j) = m - 1) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun α h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at h1 h2
      exact hne (h1.1.1.symm.trans h2.1.1)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_Icc] at hk
  have hcoeff_term : ∀ α ∈ Finset.finsuppAntidiag s k,
      PowerSeries.coeff (m - 1) ((Nat.multinomial s α : PowerSeries ℂ) *
        ∏ j ∈ s, (PowerSeries.C (PowerSeries.coeff j S) * PowerSeries.X ^ (j - 1)) ^ (α j)) =
      if (∑ j ∈ s, (j - 1) * α j) = m - 1 then
        (Nat.multinomial s α : ℂ) * ∏ j ∈ s, (PowerSeries.coeff j S) ^ (α j) else 0 := by
    intro α _
    have hprod :
        (∏ j ∈ s, (PowerSeries.C (PowerSeries.coeff j S) * PowerSeries.X ^ (j - 1)) ^ (α j)) =
        PowerSeries.C (∏ j ∈ s, (PowerSeries.coeff j S) ^ (α j)) *
          PowerSeries.X ^ (∑ j ∈ s, (j - 1) * α j) := by
      simp only [mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib, map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hprod, show (Nat.multinomial s α : PowerSeries ℂ) = PowerSeries.C (Nat.multinomial s α : ℂ)
        from by simp, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hw : (∑ j ∈ s, (j - 1) * α j) = m - 1 <;> simp [Ne.symm, hw]
  rw [coeff_pow_congr_of_le hT_eq k (m - 1) le_rfl, sum_pow_eq_sum_finsuppAntidiag, map_sum,
    Finset.sum_congr rfl hcoeff_term, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hα
  have htc : totalCount α = k := by
    rw [totalCount_def, Finsupp.sum_of_support_subset α hα.1.2 (fun _ c => c) (fun _ _ => rfl)]
    exact hα.1.1
  have hpf : prodFactorial α = ∏ j ∈ s, (α j).factorial :=
    Finsupp.prod_of_support_subset α hα.1.2 (fun _ c => c.factorial) (fun _ _ => rfl)
  have hmult : (Nat.multinomial s α : ℂ) * (prodFactorial α : ℂ) = (k.factorial : ℂ) := by
    rw [mul_comm, hpf, ← Nat.cast_mul, Nat.multinomial_spec, hα.1.1]
  have hmfac : (m.factorial : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, Nat.factorial_succ, Nat.cast_mul, ← hm1]
  have hpf0 : (prodFactorial α : ℂ) ≠ 0 := by
    rw [hpf]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  have hlam_k : lam⁻¹ ^ k = lam⁻¹ * (lam ^ (k - 1))⁻¹ := by
    rw [← inv_pow]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [← mul_assoc]; congr 1
  rw [htc, hmfac, hlam_k, choose_eq_factorial_div (m - 1) k,
    show (Nat.multinomial s α : ℂ) = (k.factorial : ℂ) / (prodFactorial α : ℂ) from
      (eq_div_iff hpf0).mpr hmult]
  field_simp [hlam, (Nat.cast_ne_zero.mpr (by omega) : (m : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1)) : ((m - 1).factorial : ℂ) ≠ 0), hpf0]

/-- **Equation (2.4) specialized to $\lambda = 1$** (`\label{Nm}`, Section 2.1,
`hamcomb05.tex:285-290`):
$$N_m = \sum_{\alpha \in \mathrm{weightedPartitions}(m - 1)}
  \frac{(m - 1 + |\alpha|)!}{\alpha!\, m!} \prod_{j=2}^m S_j^{\alpha_j}.$$ -/
theorem eq_Nm_lam_one {F γ : ℝ → FormalSeries 1} {H₀ : FormalSeries 1}
    (hH₀ : H₀ ∈ HigherOrderSeries 1) {N_star : PowerSeries ℂ} (hN0 : PowerSeries.coeff 0 N_star = 0)
    (hN1 : PowerSeries.coeff 1 N_star = 0) (hflow : IsFormalHamFlow F γ)
    (hinit : γ 0 = quadHamiltonian (lam1 1) + H₀)
    (hend : γ 1 = quadHamiltonian (lam1 1) + liftXY N_star) {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.coeff m N_star =
      ∑ α ∈ weightedPartitions (m - 1),
        (((m - 1 + totalCount α).factorial : ℂ) /
          ((prodFactorial α : ℂ) * (m.factorial : ℂ))) *
          ∏ j ∈ Finset.Icc 2 m, (PowerSeries.coeff j (opS 1 H₀)) ^ (α j) := by
  simpa using eq_Nm_general one_ne_zero hH₀ hN0 hN1 hflow hinit hend hm

/-! ## 2. Case 1 Discrepancy Counterexample (Section 2.1) -/

private theorem coeff_two_opS_liftXY_X_sq {lam : ℂ} (hlam : lam ≠ 0) :
    PowerSeries.coeff 2 (opS lam (liftXY (PowerSeries.X ^ 2))) = 1 := by
  rw [coeff_two_opS lam hlam
    (by rw [liftXY_mem_higherOrderSeries_iff]; simp [PowerSeries.coeff_X_pow])]
  simp [PowerSeries.coeff_X_pow]

/-- **Case 1 Discrepancy for Equation (2.4) (`\label{Nm}`, `hamcomb05.tex:288`)**:
Equation (2.4) prints $\lambda^{|\alpha| - m}$ in place of $\lambda^{|\alpha| - 1}$ in the
denominator. At $m = 2$, $\lambda = 2$, and $H_0 = x^2 y^2 = \mathrm{liftXY}(X^2)$ (where
$N_* = X^2$), we have $N_2 = 1$, whereas the literal equation (2.4) sum with exponent
$|\alpha| - 2$ evaluates to $2 \ne 1$. -/
theorem eq_Nm_literal_exponent_discrepancy :
    let H₀ : FormalSeries 1 := liftXY (PowerSeries.X ^ 2)
    let N_star : PowerSeries ℂ := PowerSeries.X ^ 2
    let litNm : ℂ :=
      ∑ α ∈ weightedPartitions (2 - 1),
        (((2 - 1 + totalCount α).factorial : ℂ) /
          ((prodFactorial α : ℂ) * (Nat.factorial 2 : ℂ) *
            (2 : ℂ) ^ ((totalCount α : ℤ) - 2))) *
          ∏ j ∈ Finset.Icc 2 2, (PowerSeries.coeff j (opS 2 H₀)) ^ (α j)
    H₀ ∈ HigherOrderSeries 1 ∧
    IsFormalHamFlow (fun _ => 0) (fun _ => quadHamiltonian (lam1 2) + H₀) ∧
    PowerSeries.coeff 0 N_star = 0 ∧
    PowerSeries.coeff 1 N_star = 0 ∧
    PowerSeries.coeff 2 N_star = 1 ∧
    litNm = 2 ∧
    PowerSeries.coeff 2 N_star ≠ litNm := by
  intro H₀ N_star litNm
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hS2 : PowerSeries.coeff 2 (opS 2 H₀) = 1 := coeff_two_opS_liftXY_X_sq h2ne
  have hN2 : PowerSeries.coeff 2 N_star = 1 := by simp [N_star, PowerSeries.coeff_X_pow]
  let α₀ : ℕ →₀ ℕ := Finsupp.single 2 1
  have hpart : weightedPartitions (2 - 1) = {α₀} := by
    ext α
    rw [mem_weightedPartitions, Finset.mem_singleton]
    have hIcc : Finset.Icc 2 (2 - 1 + 1) = {2} := rfl
    rw [hIcc, Finset.sum_singleton]
    constructor
    · rintro ⟨hsupp, hw⟩
      have hα2 : α 2 = 1 := by omega
      ext j
      by_cases hj : j = 2
      · subst hj
        simp [α₀, hα2]
      · have hj0 : α j = 0 := by
          by_contra h0
          exact hj (Finset.mem_singleton.mp (hsupp (Finsupp.mem_support_iff.mpr h0)))
        rw [hj0]
        simp [α₀, Ne.symm hj]
    · rintro rfl
      refine ⟨Finsupp.support_single_subset, ?_⟩
      simp [α₀]
  have htc : totalCount α₀ = 1 := by
    rw [totalCount_def, Finsupp.sum_of_support_subset α₀ Finsupp.support_single_subset
      (fun _ c => c) (fun _ _ => rfl), Finset.sum_singleton]
    simp [α₀]
  have hpf : prodFactorial α₀ = 1 := by
    rw [prodFactorial_def, Finsupp.prod_of_support_subset α₀ Finsupp.support_single_subset
      (fun _ c => c.factorial) (fun _ _ => rfl), Finset.prod_singleton]
    simp [α₀]
  have hlit : litNm = 2 := by
    dsimp [litNm]
    rw [hpart, Finset.sum_singleton, htc, hpf]
    have hIcc2 : Finset.Icc 2 2 = {2} := rfl
    rw [hIcc2, Finset.prod_singleton]
    simp only [α₀, Finsupp.single_eq_same, pow_one, hS2, mul_one]
    rw [show (((1 : ℕ) : ℤ) - 2 : ℤ) = -1 by norm_num, zpow_neg_one]
    norm_num [Nat.factorial]
  refine ⟨by rw [liftXY_mem_higherOrderSeries_iff]; simp [PowerSeries.coeff_X_pow],
    (isFormalHamFlow_iff _ _).mpr ⟨fun _ _ => (HigherOrderSeries 1).zero_mem, fun d t _ => by
      rw [poissonBracket_zero_left, map_zero]; exact hasDerivWithinAt_const t (Set.Icc 0 1) _⟩,
    by simp [N_star, PowerSeries.coeff_X_pow], by simp [N_star, PowerSeries.coeff_X_pow],
    hN2, hlit, by rw [hN2, hlit]; norm_num⟩

end

end Papers.arxiv_2605_02839
