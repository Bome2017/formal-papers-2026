module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2606_29190.QuantumTorusRefutations

import Mathlib.Analysis.SpecificLimits.Normed

namespace Papers.arxiv_2606_29190

/-!
# All-Orders `|m| = 1` Quantum Pentagon Identity (`arXiv:2606.29190v3`)

Case-1 repair of the `|m| = 1` branch of Lemma 6.2 (`lem:local`, `main.tex:262–266`, Qiang
Wang, `arXiv:2606.29190v3`). Using `QAnalogue`, we prove the noncommutative `q`-binomial theorem,
define `coneSeriesDilog qHalf`, prove product convergence for `‖(qHalf : ℂ) ^ 2‖ < 1`, and
prove `m = ±1` and pairing-`±1` pentagon identities for regular `qHalf : ℂˣ` + `coneDilog`.

## Main declarations

* `qBinom_mul_qPochhammer`, `qBinom_add_pow`, `coneDilogCoeff`, `coneDilogCoeff_zero`,
  `qReg_of_norm_lt_one`, `coneDilogCoeff_qdiff`, `coneDilogCoeff_mul_qBinom`,
  `coneDilogCoeff_qHalfHalfUnit`, `rayDilogLimitCoeff_mul_qBinom`, `coneSeriesDilog`,
  `coneSeriesDilog_eq_coneDilog`, `coneSeriesDilog_monomial_eq_raySeries`,
  `coneSeriesDilog_neg_monomial`, `coneDilog_neg_monomial`,
  `tendsto_coneAffineUnit_prod_of_norm_lt_one`, `coneSeriesDilog_monomial10_mul_monomial01`,
  `coneSeriesDilog_monomial10_mul_monomial01_pow`, `coneSeriesDilog_pentagon_m_eq_one`,
  `transposeEquiv`, `transposeEquiv_coeff`, `transposeEquiv_coneMonomial`,
  `transposeEquiv_coneSeriesDilog`, `coneSeriesDilog_pentagon_m_eq_neg_one`, `conePairHom`,
  `coneSeriesDilog_pentagon_of_pairing_eq_one`, `coneSeriesDilog_pentagon_of_pairing_eq_neg_one`,
  `coneDilog_monomial10_mul_monomial01`, `coneDilog_monomial10_mul_monomial01_pow`,
  `coneDilog_pentagon_m_eq_one`, `coneDilog_pentagon_m_eq_neg_one`.

## Formalization notes

Case-1 repair for `lem:local` (`|m| = 1`, `main.tex:262–266`) restoring `-U_{Γ₁ + Γ₂}` required
by `E(x) = ∏_{n=0}^∞ (1 - q^{n+1/2} x)⁻¹`; see `Papers/arxiv_2606_29190/README.md`.
-/

noncomputable section
open scoped Topology
@[expose] public section

section QBinomial
/-- `QAnalogue.qBinom q n k * (q; q)_k * (q; q)_{n - k} = (q; q)_n` for `k ≤ n`. -/
theorem qBinom_mul_qPochhammer {A : Type*} [CommRing A] (q : A) {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom q n k * QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer q q (n - k) =
      QAnalogue.qPochhammer q q n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih => cases k with
    | zero => simp
    | succ k =>
      by_cases hkn : k = n; · subst hkn; simp
      · have hk_lt : k < n := by omega
        rw [QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ, QAnalogue.qPochhammer_succ_right q q n]
        have h1 := ih hk_lt.le; have h2 := ih hk_lt
        have hlhs : (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k) *
            QAnalogue.qPochhammer q q (k + 1) * QAnalogue.qPochhammer q q (n - k) =
            (QAnalogue.qBinom q n k * QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer q q
              (n - k)) * (1 - q ^ (k + 1)) + (QAnalogue.qBinom q n (k + 1) *
              QAnalogue.qPochhammer q q (k + 1) * QAnalogue.qPochhammer q q (n - (k + 1))) *
              (q ^ (k + 1) * (1 - q ^ (n - (k + 1) + 1))) := by
          rw [QAnalogue.qPochhammer_succ_right q q k, show n - k = n - (k + 1) + 1 by omega,
            QAnalogue.qPochhammer_succ_right q q (n - (k + 1))]; simp only [← pow_succ']; ring
        have hexp : q ^ (k + 1) * q ^ (n - (k + 1) + 1) = q * q ^ n := by
          rw [← pow_add, show (k + 1) + (n - (k + 1) + 1) = n + 1 by omega, pow_succ']
        rw [hlhs, h1, h2]; linear_combination -QAnalogue.qPochhammer q q n * hexp

private lemma pow_mul_comm_q {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R] (q : K)
    {A B : R} (hAB : A * B = q • (B * A)) : ∀ k : ℕ, A ^ k * B = q ^ k • (B * A ^ k)
  | 0 => by simp
  | k + 1 => by rw [pow_succ', mul_assoc, pow_mul_comm_q q hAB k, Algebra.mul_smul_comm,
    ← mul_assoc, hAB, Algebra.smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ',
    mul_comm (q ^ k) q, ← pow_succ']

/-- Noncommutative `q`-binomial theorem in a `K`-algebra `R` for `A * B = q • (B * A)`. -/
theorem qBinom_add_pow {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R] (q : K) {A B : R}
    (hAB : A * B = q • (B * A)) (n : ℕ) : (A + B) ^ n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (B ^ (n - k) * A ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hA : (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (B ^ (n - k) * A ^ k) * A) =
        ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (B ^ (n - k) * A ^ (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_mul_assoc, mul_assoc, ← pow_succ]
    have hB : (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (B ^ (n - k) * A ^ k) * B) =
        B ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), (q ^ (k + 1) *
          QAnalogue.qBinom q n (k + 1)) • (B ^ (n - k) * A ^ (k + 1)) := by
      rw [Finset.sum_range_succ', show QAnalogue.qBinom q n 0 • (B ^ (n - 0) * A ^ 0) * B =
        B ^ (n + 1) by simp [pow_succ], add_comm]; congr 1
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      rw [Algebra.smul_mul_assoc, mul_assoc, pow_mul_comm_q q hAB (k + 1), Algebra.mul_smul_comm,
        smul_smul, ← mul_assoc, ← pow_succ, mul_comm (QAnalogue.qBinom q n (k + 1)),
        show n - (k + 1) + 1 = n - k by omega]
    rw [hA, hB, add_left_comm, ← Finset.sum_add_distrib]
    symm; rw [Finset.sum_range_succ', add_comm]; congr 1; · simp
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, add_comm (QAnalogue.qBinom q n k),
      ← QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ]
end QBinomial

section DilogCoefficients
/-- Taylor coefficients `(qHalf)^k / (q; q)_k` (`q = (qHalf : ℂ) ^ 2`) of the quantum dilog. -/
def coneDilogCoeff (qHalf : ℂˣ) (k : ℕ) : ℂ :=
  (qHalf : ℂ) ^ k / QAnalogue.qPochhammer ((qHalf : ℂ) ^ 2) ((qHalf : ℂ) ^ 2) k
@[simp] theorem coneDilogCoeff_zero (qHalf : ℂˣ) : coneDilogCoeff qHalf 0 = 1 := by
  simp [coneDilogCoeff]
/-- Any parameter `qHalf : ℂˣ` with `‖(qHalf : ℂ) ^ 2‖ < 1` is regular. -/
theorem qReg_of_norm_lt_one (qHalf : ℂˣ) (hq : ‖(qHalf : ℂ) ^ 2‖ < 1) :
    ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1 := fun k heq ↦
  (pow_lt_one₀ (norm_nonneg ((qHalf : ℂ) ^ 2)) hq (Nat.succ_ne_zero k)).ne
    (by rw [← norm_pow, heq, norm_one])
private lemma qPochhammer_sq_ne_zero (qHalf : ℂˣ) (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) :
    ∀ n : ℕ, QAnalogue.qPochhammer ((qHalf : ℂ) ^ 2) ((qHalf : ℂ) ^ 2) n ≠ 0
  | 0 => by simp
  | n + 1 => by
    rw [QAnalogue.qPochhammer_succ_right, ← pow_succ']
    exact mul_ne_zero (qPochhammer_sq_ne_zero qHalf hq n) (sub_ne_zero.mpr (hq n).symm)
/-- First-order `q`-difference recurrence satisfied by `coneDilogCoeff` for regular `qHalf`. -/
theorem coneDilogCoeff_qdiff (qHalf : ℂˣ) (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1)
    (k : ℕ) : (1 - ((qHalf : ℂ) ^ 2) ^ (k + 1)) * coneDilogCoeff qHalf (k + 1) =
      (qHalf : ℂ) * coneDilogCoeff qHalf k := by
  have h1 : 1 - (qHalf : ℂ) ^ 2 * ((qHalf : ℂ) ^ 2) ^ k ≠ 0 := by
    rw [← pow_succ']; exact sub_ne_zero.mpr (hq k).symm
  have h2 := qPochhammer_sq_ne_zero qHalf hq k; dsimp only [coneDilogCoeff]
  rw [QAnalogue.qPochhammer_succ_right, pow_succ']; field_simp [h1, h2]; rw [pow_succ']
/-- `q`-binomial factorization `c_n * qBinom q n k = c_{n - k} * c_k` for `coneDilogCoeff`. -/
theorem coneDilogCoeff_mul_qBinom (qHalf : ℂˣ) (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1)
    (n k : ℕ) (hk : k ≤ n) : coneDilogCoeff qHalf n * QAnalogue.qBinom ((qHalf : ℂ) ^ 2) n k =
      coneDilogCoeff qHalf (n - k) * coneDilogCoeff qHalf k := by
  set q : ℂ := (qHalf : ℂ) ^ 2
  have hn := qPochhammer_sq_ne_zero qHalf hq n; have hk0 := qPochhammer_sq_ne_zero qHalf hq k
  have hnk := qPochhammer_sq_ne_zero qHalf hq (n - k)
  dsimp only [coneDilogCoeff]; rw [div_mul_eq_mul_div, div_mul_div_comm,
    div_eq_div_iff hn (mul_ne_zero hnk hk0), ← pow_add, Nat.sub_add_cancel hk]
  linear_combination (qHalf : ℂ) ^ n * qBinom_mul_qPochhammer q hk
private lemma qHalfHalfUnit_val : (qHalfHalfUnit : ℂ) = 1 / 2 := rfl
private lemma qHalfHalfUnit_sq : (qHalfHalfUnit : ℂ) ^ 2 = 1 / 4 := by
  rw [qHalfHalfUnit_val]; norm_num
private lemma qHalfHalfUnit_reg : ∀ k : ℕ, ((qHalfHalfUnit : ℂ) ^ 2) ^ (k + 1) ≠ 1 :=
  qReg_of_norm_lt_one qHalfHalfUnit (by rw [qHalfHalfUnit_sq]; norm_num)
/-- At `qHalf = qHalfHalfUnit`, `coneDilogCoeff` agrees with `(rayDilogLimitCoeff k : ℂ)`. -/
theorem coneDilogCoeff_qHalfHalfUnit (k : ℕ) :
    coneDilogCoeff qHalfHalfUnit k = (rayDilogLimitCoeff k : ℂ) := by
  induction k with
  | zero => simp [rayDilogLimitCoeff_zero]
  | succ k ih =>
    have hdiff := coneDilogCoeff_qdiff qHalfHalfUnit qHalfHalfUnit_reg k
    have hrec : (1 - (1 / 4 : ℂ) ^ (k + 1)) * (rayDilogLimitCoeff (k + 1) : ℂ) =
        (1 / 2 : ℂ) * (rayDilogLimitCoeff k : ℂ) := by
      simpa using congrArg (Complex.ofReal : ℝ → ℂ) (rayDilogLimitCoeff_recurrence k)
    rw [qHalfHalfUnit_sq, qHalfHalfUnit_val, ih] at hdiff; exact mul_left_cancel₀
      (sub_ne_zero.mpr (by simpa [qHalfHalfUnit_sq] using (qHalfHalfUnit_reg k).symm))
      (hdiff.trans hrec.symm)
/-- `q`-binomial factorization of `rayDilogLimitCoeff` at `q = 1 / 4`. -/
theorem rayDilogLimitCoeff_mul_qBinom (n k : ℕ) (hk : k ≤ n) :
    (rayDilogLimitCoeff n : ℂ) * QAnalogue.qBinom (1 / 4 : ℂ) n k =
      (rayDilogLimitCoeff (n - k) : ℂ) * (rayDilogLimitCoeff k : ℂ) := by
  rw [← coneDilogCoeff_qHalfHalfUnit n, ← coneDilogCoeff_qHalfHalfUnit (n - k),
    ← coneDilogCoeff_qHalfHalfUnit k, ← qHalfHalfUnit_sq]
  exact coneDilogCoeff_mul_qBinom qHalfHalfUnit qHalfHalfUnit_reg n k hk
end DilogCoefficients

section SeriesDilogAndConvergence
/-- Formal quantum dilogarithm series `E(x) = ∑_{k ≥ 0} coneDilogCoeff qHalf k * x^k` on
`{x | x.coeff (0, 0) = 0}` in `CompletedConeQT m qHalf`. -/
def coneSeriesDilog {m : ℤ} (qHalf : ℂˣ) (x : CompletedConeQT m qHalf) :
    CompletedConeQT m qHalf := ⟨fun p ↦ if x.coeff (0, 0) = 0 then
  ∑ k ∈ Finset.range (p.1 + p.2 + 1), coneDilogCoeff qHalf k * (x ^ k).coeff p else 0⟩
private lemma coneSeriesDilog_coeff {m : ℤ} (qHalf : ℂˣ) (x : CompletedConeQT m qHalf)
    (p : ℕ × ℕ) : (coneSeriesDilog qHalf x).coeff p = if x.coeff (0, 0) = 0 then
      ∑ k ∈ Finset.range (p.1 + p.2 + 1), coneDilogCoeff qHalf k * (x ^ k).coeff p else 0 := rfl
private lemma coneDilog_coeff {m : ℤ} {qHalf : ℂˣ} (x : CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (coneDilog x).coeff p = if x.coeff (0, 0) = 0 then
      ∑ k ∈ Finset.range (p.1 + p.2 + 1), (rayDilogLimitCoeff k : ℂ) * (x ^ k).coeff p else 0 := rfl
/-- At `qHalf = qHalfHalfUnit`, `coneSeriesDilog` coincides with `coneDilog`. -/
theorem coneSeriesDilog_eq_coneDilog {m : ℤ} (x : CompletedConeQT m qHalfHalfUnit) :
    coneSeriesDilog qHalfHalfUnit x = coneDilog x := CompletedConeQT.ext (funext fun p ↦ by
  simp only [coneSeriesDilog_coeff, coneDilog_coeff, coneDilogCoeff_qHalfHalfUnit])
private lemma raySeries_smul_monomial_sum {m : ℤ} {qHalf : ℂˣ} (w : ℕ → ℂ) (c : ℂ)
    {γ : ℕ × ℕ} (p : ℕ × ℕ) : (∑ k ∈ Finset.range (p.1 + p.2 + 1),
      w k * ((c • coneMonomial (m := m) (qHalf := qHalf) γ) ^ k).coeff p) =
      (raySeries (m := m) (qHalf := qHalf) γ (fun k ↦ c ^ k * w k)).coeff p := by
  rw [raySeries_coeff]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, coneMonomial_pow, cone_smul_coeff, coneMonomial_coeff]
  by_cases hk : scaleBideg k γ = p
  · subst hk; simp [mul_comm]
  · simp only [hk, Ne.symm hk, ↓reduceIte, mul_zero]
private lemma coneSeriesDilog_smul_monomial {m : ℤ} {qHalf : ℂˣ} (c : ℂ) (γ : ℕ × ℕ)
    (hγ : γ ≠ (0, 0)) : coneSeriesDilog qHalf (c • coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (fun k ↦ c ^ k * coneDilogCoeff qHalf k) :=
  CompletedConeQT.ext (funext fun p ↦ by
    have hc0 : (c • coneMonomial (m := m) (qHalf := qHalf) γ).coeff (0, 0) = 0 := by
      simp [Ne.symm hγ]
    rw [coneSeriesDilog_coeff]; simp only [hc0, ↓reduceIte]
    exact raySeries_smul_monomial_sum (coneDilogCoeff qHalf) c p)
/-- On nonzero `U_γ`, `coneSeriesDilog qHalf (U_γ)` equals `raySeries γ (coneDilogCoeff qHalf)`. -/
theorem coneSeriesDilog_monomial_eq_raySeries {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    coneSeriesDilog qHalf (coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (coneDilogCoeff qHalf) := by
  simpa using coneSeriesDilog_smul_monomial (m := m) (qHalf := qHalf) 1 γ hγ
/-- Ray-series formula `coneSeriesDilog qHalf (-U_γ) = ∑_{k ≥ 0} (-1)^k c_k U_{k γ}`. -/
theorem coneSeriesDilog_neg_monomial {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    coneSeriesDilog qHalf (-coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (fun k ↦ (-1 : ℂ) ^ k * coneDilogCoeff qHalf k) := by
  simpa using coneSeriesDilog_smul_monomial (m := m) (qHalf := qHalf) (-1) γ hγ
/-- Ray-series formula `E(-U_γ) = ∑_{k ≥ 0} (-1)^k c_k U_{k γ}`. -/
theorem coneDilog_neg_monomial {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    coneDilog (-coneMonomial (m := m) (qHalf := qHalf) γ) =
      raySeries γ (fun k ↦ (-1 : ℂ) ^ k * (rayDilogLimitCoeff k : ℂ)) :=
  CompletedConeQT.ext (funext fun p ↦ by
    have hc0 : (-coneMonomial (m := m) (qHalf := qHalf) γ).coeff (0, 0) = 0 := by simp [Ne.symm hγ]
    rw [coneDilog_coeff]; simp only [hc0, ↓reduceIte]
    rw [← neg_one_smul ℂ (coneMonomial (m := m) (qHalf := qHalf) γ)]
    exact raySeries_smul_monomial_sum (fun k ↦ (rayDilogLimitCoeff k : ℂ)) (-1) p)
private def dilogPartialCoeffQ (qHalf : ℂˣ) : ℕ → ℕ → ℂ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, k => ∑ x ∈ Finset.antidiagonal k,
      dilogPartialCoeffQ qHalf N x.1 * (((qHalf : ℂ) ^ 2) ^ N * (qHalf : ℂ)) ^ x.2
private lemma partial_prod_coneAffineUnit_q {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0))
    (N : ℕ) : ((List.range N).map (fun n : ℕ ↦ (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
        (((qHalf : ℂ) ^ 2) ^ n * (qHalf : ℂ)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
        CompletedConeQT m qHalf))).prod = raySeries γ (dilogPartialCoeffQ qHalf N) := by
  induction N with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil]
    refine CompletedConeQT.ext (funext fun p ↦ ?_); rw [cone_one_coeff, raySeries_coeff]
    by_cases hp : p = (0, 0)
    · subst hp; rw [Finset.sum_eq_single 0] <;> simp [dilogPartialCoeffQ]
    · simp only [hp, ↓reduceIte]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hk0 : k = 0 <;> [subst hk0; simp [dilogPartialCoeffQ, hk0]]; simp [Ne.symm hp]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih]
    change raySeries γ (dilogPartialCoeffQ qHalf N) *
        raySeries γ (fun k ↦ (((qHalf : ℂ) ^ 2) ^ N * (qHalf : ℂ)) ^ k) =
      raySeries γ (dilogPartialCoeffQ qHalf (N + 1))
    rw [raySeries_mul hγ]; rfl
section CauchyQBinom
open QAnalogue (qBinom qPochhammer qBinom_zero_right qBinom_succ_succ qBinom_eq_zero_of_lt
  qPochhammer_zero qPochhammer_succ_right qPochhammer_succ_left)

private lemma qBinom_qPochhammer_cauchy {A : Type*} [CommRing A] (a q : A) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), qBinom q k j * a ^ (k - j) * qPochhammer a q j *
      qPochhammer q q (k - j)) = qPochhammer (a * q) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let T : ℕ → A :=
      fun j ↦ qBinom q k j * a ^ (k - j) * qPochhammer a q j * qPochhammer q q (k - j)
    rw [Finset.sum_range_succ']
    have h0 : qBinom q (k + 1) 0 * a ^ (k + 1 - 0) * qPochhammer a q 0 *
        qPochhammer q q (k + 1 - 0) = T 0 * (a * q ^ 0 - a * q ^ (k + 1)) := by
      simp only [T, qBinom_zero_right, qPochhammer_zero, Nat.sub_zero, one_mul, mul_one,
        qPochhammer_succ_right, ← pow_succ', pow_zero]; ring
    have hsplit : ∀ j ∈ Finset.range (k + 1), qBinom q (k + 1) (j + 1) * a ^ (k + 1 - (j + 1)) *
        qPochhammer a q (j + 1) * qPochhammer q q (k + 1 - (j + 1)) = (qBinom q k (j + 1) *
        a ^ (k - j) * qPochhammer a q (j + 1) * qPochhammer q q (k - j) * q ^ (j + 1)) +
        T j * (1 - a * q ^ j) := fun j _ ↦ by
      rw [qBinom_succ_succ, Nat.succ_sub_succ, qPochhammer_succ_right a q j]; ring
    have htail : (∑ j ∈ Finset.range (k + 1), qBinom q k (j + 1) * a ^ (k - j) *
        qPochhammer a q (j + 1) * qPochhammer q q (k - j) * q ^ (j + 1)) =
        ∑ j ∈ Finset.range k, T (j + 1) * (a * q ^ (j + 1) - a * q ^ (k + 1)) := by
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self k)]
      simp only [zero_mul, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj; dsimp only [T]
      rw [show k - j = (k - (j + 1)) + 1 by omega, qPochhammer_succ_right q q (k - (j + 1)),
        ← pow_succ', pow_succ a (k - (j + 1)), ← show q ^ (j + 1) * q ^ (k - (j + 1) + 1) =
          q ^ (k + 1) by rw [← pow_add, show (j + 1) + (k - (j + 1) + 1) = k + 1 by omega]]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, htail, h0, add_right_comm,
      add_comm _ (T 0 * _), show T 0 * (a * q ^ 0 - a * q ^ (k + 1)) + ∑ j ∈ Finset.range k,
        T (j + 1) * (a * q ^ (j + 1) - a * q ^ (k + 1)) = ∑ j ∈ Finset.range (k + 1),
        T j * (a * q ^ j - a * q ^ (k + 1)) from by rw [Finset.sum_range_succ', add_comm],
      ← Finset.sum_add_distrib, show (∑ j ∈ Finset.range (k + 1),
        (T j * (a * q ^ j - a * q ^ (k + 1)) + T j * (1 - a * q ^ j))) =
        (∑ j ∈ Finset.range (k + 1), T j) * (1 - a * q * q ^ k) from by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring,
      ih, qPochhammer_succ_right]

private lemma dilogPartialCoeffQ_eq_coneDilogCoeff_mul_qPochhammer (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) (N k : ℕ) :
    dilogPartialCoeffQ qHalf N k = coneDilogCoeff qHalf k *
        qPochhammer (((qHalf : ℂ) ^ 2) ^ N) ((qHalf : ℂ) ^ 2) k := by
  set q : ℂ := (qHalf : ℂ) ^ 2
  induction N generalizing k with
  | zero => cases k <;> simp [dilogPartialCoeffQ, qPochhammer_succ_left]
  | succ N ih =>
    have hqk := qPochhammer_sq_ne_zero qHalf hq k; refine mul_right_cancel₀ hqk ?_
    dsimp only [dilogPartialCoeffQ]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ dilogPartialCoeffQ qHalf N i * (q ^ N * (qHalf : ℂ)) ^ j) k]
    have hterm : ∀ j ∈ Finset.range (k + 1), dilogPartialCoeffQ qHalf N j *
        (q ^ N * (qHalf : ℂ)) ^ (k - j) * qPochhammer q q k = (qHalf : ℂ) ^ k *
        (qBinom q k j * (q ^ N) ^ (k - j) * qPochhammer (q ^ N) q j * qPochhammer q q (k - j)) :=
      fun j hj ↦ by
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hqj := qPochhammer_sq_ne_zero qHalf hq j
        rw [ih j, ← qBinom_mul_qPochhammer q hj_le, mul_pow]; dsimp only [coneDilogCoeff]
        field_simp [hqj]; rw [show (qHalf : ℂ) ^ k = (qHalf : ℂ) ^ j * (qHalf : ℂ) ^ (k - j) by
          rw [← pow_add, Nat.add_sub_of_le hj_le]]; ring
    rw [Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.mul_sum, qBinom_qPochhammer_cauchy,
      ← pow_succ]; dsimp only [coneDilogCoeff]; rw [mul_right_comm, div_mul_cancel₀ _ hqk]
end CauchyQBinom
private lemma tendsto_dilogPartialCoeffQ (qHalf : ℂˣ) (hq : ‖(qHalf : ℂ) ^ 2‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ dilogPartialCoeffQ qHalf N k)
      Filter.atTop (nhds (coneDilogCoeff qHalf k)) := by
  simp_rw [dilogPartialCoeffQ_eq_coneDilogCoeff_mul_qPochhammer qHalf
    (qReg_of_norm_lt_one qHalf hq)]
  have hqpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hpoch : Filter.Tendsto (fun N : ℕ ↦ QAnalogue.qPochhammer (((qHalf : ℂ) ^ 2) ^ N)
      ((qHalf : ℂ) ^ 2) k) Filter.atTop (nhds 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [QAnalogue.qPochhammer_succ_right]; simpa only [zero_mul, sub_zero, mul_one] using
        ih.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub (hqpow.mul_const (((qHalf : ℂ) ^ 2) ^ k)))
  simpa only [mul_one] using Filter.Tendsto.const_mul (coneDilogCoeff qHalf k) hpoch
/-- Convergence of `∏_{n=0}^{N-1} (1 - q^n qHalf U_γ)⁻¹` to `coneSeriesDilog qHalf (U_γ)` for
`‖(qHalf : ℂ) ^ 2‖ < 1` and `γ ≠ (0, 0)`. -/
theorem tendsto_coneAffineUnit_prod_of_norm_lt_one {m : ℤ} {qHalf : ℂˣ}
    (hq : ‖(qHalf : ℂ) ^ 2‖ < 1) (γ : ℕ × ℕ) (hγ : γ ≠ (0, 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ((List.range N).map (fun n : ℕ ↦
        (((coneAffineUnit (m := m) (qHalf := qHalf) γ hγ
          (((qHalf : ℂ) ^ 2) ^ n * (qHalf : ℂ)))⁻¹ : (CompletedConeQT m qHalf)ˣ) :
          CompletedConeQT m qHalf))).prod)
      Filter.atTop (nhds (coneSeriesDilog qHalf (coneMonomial (m := m) (qHalf := qHalf) γ))) := by
  rw [coneSeriesDilog_monomial_eq_raySeries γ hγ]; simp_rw [partial_prod_coneAffineUnit_q γ hγ]
  have hind : Topology.IsInducing (CompletedConeQT.coeff (m := m) (qHalf := qHalf)) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]; intro p; simp_rw [Function.comp_apply,
    raySeries_coeff]
  induction Finset.range (p.1 + p.2 + 1) using Finset.induction_on with
  | empty => simp
  | insert k J hk ih =>
    simp_rw [Finset.sum_insert hk]; refine Filter.Tendsto.add ?_ ih
    by_cases hkp : scaleBideg k γ = p <;> simp only [hkp, ↓reduceIte]
    · exact tendsto_dilogPartialCoeffQ qHalf hq k
    · exact tendsto_const_nhds
end SeriesDilogAndConvergence

section AllOrdersPentagon
open Finset (antidiagonal mem_antidiagonal mem_range range_mono sum_eq_single
  sum_eq_single_of_mem sum_eq_zero sum_congr sum_subset)
private lemma raySeries_10_coeff {m : ℤ} {qHalf : ℂˣ} (s : ℕ → ℂ) (i j : ℕ) :
    (raySeries (m := m) (qHalf := qHalf) (1, 0) s).coeff (i, j) = if j = 0 then s i else 0 := by
  rw [raySeries_coeff]; by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; rw [sum_eq_single i] <;> simp_all
  · simp only [hj, ↓reduceIte]; exact sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
private lemma coeff_finset_sum_qt {m : ℤ} {qHalf : ℂˣ} {ι : Type*} (I : Finset ι)
    (F : ι → CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (∑ i ∈ I, F i).coeff p = ∑ i ∈ I, (F i).coeff p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cone_add_coeff, ih]
private lemma cone_mul_coeff_congr {m : ℤ} {qHalf : ℂˣ} {f f' g g' : CompletedConeQT m qHalf}
    {p : ℕ × ℕ} (hf : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ p.1 + p.2 → f.coeff q = f'.coeff q)
    (hg : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ p.1 + p.2 → g.coeff q = g'.coeff q) :
    (f * g).coeff p = (f' * g').coeff p := by
  simp only [cone_mul_coeff]; refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  have := mem_antidiagonal.mp ha; have := mem_antidiagonal.mp hb
  rw [hf (a.1, b.1) (by omega), hg (a.2, b.2) (by omega)]
private lemma coneTwist_one_zpow (qHalf : ℂˣ) (a b c d : ℕ) :
    coneTwist 1 qHalf (a, b) (c, d) = (qHalf : ℂ) ^ ((a : ℤ) * d - c * b) := by
  rw [coneTwist_def, one_mul, Units.val_zpow_eq_zpow_val]
/-- Exact commutation `E(U_{(1, 0)}) * U_{(0, 1)} = (U_{(0, 1)} - U_{(1, 1)}) * E(U_{(1, 0)})`
in `CompletedConeQT 1 qHalf` for every regular `qHalf : ℂˣ`. -/
theorem coneSeriesDilog_monomial10_mul_monomial01 (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) :
    coneSeriesDilog qHalf (coneMonomial (m := 1) (qHalf := qHalf) (1, 0)) * coneMonomial (0, 1) =
      (coneMonomial (0, 1) - coneMonomial (1, 1)) *
        coneSeriesDilog qHalf (coneMonomial (1, 0)) := by
  rw [coneSeriesDilog_monomial_eq_raySeries (1, 0) (by decide)]
  refine CompletedConeQT.ext (funext fun ⟨a, b⟩ ↦ ?_); rw [cone_mul_coeff, cone_mul_coeff]
  by_cases hb : b = 1
  · subst hb; rw [sum_eq_single (a, 0) (fun x hx hne ↦ sum_eq_zero fun d _ ↦ by
        have := mem_antidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        simp [coneMonomial_coeff, show (x.2, d.2) ≠ (0, 1) from fun h ↦ by simp [hx2] at h])
      (fun h ↦ absurd (mem_antidiagonal.mpr (Nat.add_zero a)) h), sum_antidiagonal_one_nat]
    simp only [raySeries_10_coeff, coneMonomial_coeff, ↓reduceIte, Prod.mk.injEq,
      Nat.one_ne_zero, mul_zero, zero_mul, add_zero, mul_one]
    cases a with
    | zero => rw [sum_antidiagonal_zero_nat, sum_antidiagonal_one_nat]; simp [coneTwist_def]
    | succ k =>
      symm; rw [Finset.Nat.sum_antidiagonal_succ]; dsimp only
      conv_lhs =>
        arg 2
        rw [sum_eq_single (0, k) (fun x hx hne ↦ sum_eq_zero fun d _ ↦ by
            have := mem_antidiagonal.mp hx
            have hx1 : x.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
            simp [cone_sub_coeff, coneMonomial_coeff, show (x.1 + 1, d.1) ≠ (0, 1) by simp,
              show (x.1 + 1, d.1) ≠ (1, 1) from fun h ↦ by simp [hx1] at h])
          (fun h ↦ absurd (mem_antidiagonal.mpr (Nat.zero_add k)) h), sum_antidiagonal_one_nat]
        simp [cone_sub_coeff, coneMonomial_coeff]
      rw [sum_antidiagonal_one_nat]
      simp only [cone_sub_coeff, coneMonomial_coeff, Prod.mk.injEq, Nat.zero_ne_one, and_false,
        and_true, ↓reduceIte, sub_zero, mul_zero, zero_mul, zero_add, mul_one, coneTwist_one_zpow,
        Nat.cast_one, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
      have hinv_sq : (qHalf : ℂ)⁻¹ ^ (k + 1) * ((qHalf : ℂ) ^ 2) ^ (k + 1) =
          (qHalf : ℂ) ^ (k + 1) := by
        rw [← mul_pow, sq, ← mul_assoc, inv_mul_cancel₀ qHalf.ne_zero, one_mul]
      have hinv_q : (qHalf : ℂ)⁻¹ ^ (k + 1) * (qHalf : ℂ) = (qHalf : ℂ)⁻¹ ^ k := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ qHalf.ne_zero, mul_one]
      linear_combination (qHalf : ℂ)⁻¹ ^ (k + 1) * coneDilogCoeff_qdiff qHalf hq k +
        hinv_sq * coneDilogCoeff qHalf (k + 1) + hinv_q * coneDilogCoeff qHalf k
  · rw [sum_eq_zero fun x _ ↦ sum_eq_zero fun d hd ↦ by
        have := mem_antidiagonal.mp hd; by_cases hd1 : d.1 = 0
        · simp [coneMonomial_coeff, show (x.2, d.2) ≠ (0, 1) from fun h ↦ by simp at h; omega]
        · rw [raySeries_10_coeff]; simp [hd1],
      sum_eq_zero fun x _ ↦ sum_eq_zero fun d hd ↦ by
        have := mem_antidiagonal.mp hd; by_cases hd2 : d.2 = 0
        · simp [cone_sub_coeff, coneMonomial_coeff, show ¬(x.1 = 0 ∧ d.1 = 1) by omega,
            show ¬(x.1 = 1 ∧ d.1 = 1) by omega]
        · rw [raySeries_10_coeff]; simp [hd2]]
/-- Iterated `E(U_{(1, 0)}) * U_{(0, 1)}^n = (U_{(0, 1)} - U_{(1, 1)})^n * E(U_{(1, 0)})`. -/
theorem coneSeriesDilog_monomial10_mul_monomial01_pow (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) (n : ℕ) :
    coneSeriesDilog qHalf (coneMonomial (m := 1) (qHalf := qHalf) (1, 0)) *
        coneMonomial (0, 1) ^ n = (coneMonomial (0, 1) - coneMonomial (1, 1)) ^ n *
      coneSeriesDilog qHalf (coneMonomial (1, 0)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mul_assoc, coneSeriesDilog_monomial10_mul_monomial01 qHalf hq,
    mul_assoc, ih, ← mul_assoc, ← pow_succ']
private lemma neg_monomial11_mul_monomial01 (qHalf : ℂˣ) :
    (-coneMonomial (m := 1) (qHalf := qHalf) (1, 1)) * coneMonomial (0, 1) =
      ((qHalf : ℂ) ^ 2) • (coneMonomial (0, 1) * (-coneMonomial (1, 1))) := by
  rw [neg_mul, mul_neg, coneMonomial_mul, coneMonomial_mul, smul_neg, smul_smul]
  have h1 : coneTwist 1 qHalf (1, 1) (0, 1) = (qHalf : ℂ) := by simp [coneTwist_def]
  have h2 : coneTwist 1 qHalf (0, 1) (1, 1) = ((qHalf⁻¹ : ℂˣ) : ℂ) := by simp [coneTwist_def]
  rw [h1, h2, sq, mul_assoc, Units.mul_inv, mul_one,
    show (1 + 0, 1 + 1) = (0 + 1, 1 + 1) by decide]
private lemma monomial01_pow_mul_neg_monomial11_pow (qHalf : ℂˣ) (i k : ℕ) :
    (coneDilogCoeff qHalf i • coneMonomial (m := 1) (qHalf := qHalf) (0, 1) ^ i) *
      (coneDilogCoeff qHalf k • (-coneMonomial (1, 1)) ^ k) = (coneDilogCoeff qHalf i *
        coneDilogCoeff qHalf k * (-1 : ℂ) ^ k * coneTwist 1 qHalf (0, i) (k, k)) •
        coneMonomial (k, i + k) := by
  have hneg : (-coneMonomial (m := 1) (qHalf := qHalf) (1, 1)) ^ k =
      (-1 : ℂ) ^ k • coneMonomial (k, k) := by
    rw [← neg_one_smul ℂ (coneMonomial (m := 1) (qHalf := qHalf) (1, 1)), smul_pow,
      coneMonomial_pow]; simp
  have h01 : coneMonomial (m := 1) (qHalf := qHalf) (0, 1) ^ i = coneMonomial (0, i) := by
    rw [coneMonomial_pow]; simp
  rw [h01, hneg, smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    coneMonomial_mul, smul_smul, zero_add]; congr 1; ring
private lemma coneSeriesDilog_smul_monomial_trunc {m : ℤ} (qHalf : ℂˣ) (c : ℂ) {γ : ℕ × ℕ}
    (hγ : γ ≠ (0, 0)) (N : ℕ) {q : ℕ × ℕ} (hq : q.1 + q.2 < N) :
    (coneSeriesDilog qHalf (c • coneMonomial (m := m) (qHalf := qHalf) γ)).coeff q =
      (∑ k ∈ Finset.range N,
        coneDilogCoeff qHalf k • (c • coneMonomial (m := m) (qHalf := qHalf) γ) ^ k).coeff q := by
  have hγ_pos : 0 < γ.1 + γ.2 := Nat.pos_of_ne_zero fun h ↦ hγ (Prod.ext (by omega) (by omega))
  have hc0 : (c • coneMonomial (m := m) (qHalf := qHalf) γ).coeff (0, 0) = 0 := by
    simp [Ne.symm hγ]
  rw [coneSeriesDilog_coeff, coeff_finset_sum_qt]; simp only [hc0, ↓reduceIte]
  refine (sum_subset (range_mono (Nat.succ_le_of_lt hq)) fun k hkN hkq ↦ ?_).trans
    (sum_congr rfl fun k _ ↦ by rw [cone_smul_coeff])
  rw [mem_range] at hkN hkq; rw [smul_pow, coneMonomial_pow, cone_smul_coeff, coneMonomial_coeff]
  have hne : q ≠ scaleBideg k γ := fun h ↦ by
    have := congrArg Prod.fst h; have := congrArg Prod.snd h
    simp only [scaleBideg_apply] at *; nlinarith
  simp only [hne, ↓reduceIte, mul_zero]
/-- All-orders `m = 1` pentagon identity in `CompletedConeQT 1 qHalf` for regular `qHalf`. -/
theorem coneSeriesDilog_pentagon_m_eq_one (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) :
    coneSeriesDilog qHalf (coneMonomial (m := 1) (qHalf := qHalf) (1, 0)) *
        coneSeriesDilog qHalf (coneMonomial (0, 1)) =
      coneSeriesDilog qHalf (coneMonomial (0, 1)) *
        coneSeriesDilog qHalf (-coneMonomial (1, 1)) *
        coneSeriesDilog qHalf (coneMonomial (1, 0)) := by
  refine CompletedConeQT.ext (funext fun p ↦ ?_); set N : ℕ := p.1 + p.2 + 1
  let U₁ : CompletedConeQT 1 qHalf := coneMonomial (1, 0)
  let U₂ : CompletedConeQT 1 qHalf := coneMonomial (0, 1)
  let U₁₂ : CompletedConeQT 1 qHalf := coneMonomial (1, 1)
  let P₂ : CompletedConeQT 1 qHalf := ∑ j ∈ Finset.range N, coneDilogCoeff qHalf j • U₂ ^ j
  let P₁₂ : CompletedConeQT 1 qHalf := ∑ k ∈ Finset.range N, coneDilogCoeff qHalf k • (-U₁₂) ^ k
  let Q : CompletedConeQT 1 qHalf := ∑ j ∈ Finset.range N, coneDilogCoeff qHalf j • (U₂ - U₁₂) ^ j
  have hU₂ : ∀ q, q.1 + q.2 ≤ p.1 + p.2 → (coneSeriesDilog qHalf U₂).coeff q = P₂.coeff q :=
    fun _ _ ↦ by simpa [U₂, P₂] using
      coneSeriesDilog_smul_monomial_trunc (m := 1) qHalf 1 (γ := (0, 1)) (by decide) N (by omega)
  have hLHS : (coneSeriesDilog qHalf U₁ * coneSeriesDilog qHalf U₂).coeff p =
      (coneSeriesDilog qHalf U₁ * P₂).coeff p := cone_mul_coeff_congr (fun _ _ ↦ rfl) hU₂
  have hComm : coneSeriesDilog qHalf U₁ * P₂ = Q * coneSeriesDilog qHalf U₁ := by
    dsimp only [P₂, Q]; rw [Finset.mul_sum, Finset.sum_mul]; exact sum_congr rfl fun j _ ↦ by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        coneSeriesDilog_monomial10_mul_monomial01_pow qHalf hq j]
  have hRHS : ((coneSeriesDilog qHalf U₂ * coneSeriesDilog qHalf (-U₁₂)) *
      coneSeriesDilog qHalf U₁).coeff p = ((P₂ * P₁₂) * coneSeriesDilog qHalf U₁).coeff p :=
    cone_mul_coeff_congr (fun _ hq' ↦ cone_mul_coeff_congr (fun _ hr ↦ hU₂ _ (by omega))
      fun _ _ ↦ by
        simpa [U₁₂, P₁₂] using coneSeriesDilog_smul_monomial_trunc (m := 1) qHalf (-1)
          (γ := (1, 1)) (by decide) N (by omega)) (fun _ _ ↦ rfl)
  let C : ℕ → ℕ → ℂ := fun i k ↦
    coneDilogCoeff qHalf i * coneDilogCoeff qHalf k * (-1 : ℂ) ^ k * coneTwist 1 qHalf (0, i) (k, k)
  have hQ_expand : Q = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1),
      C (j - k) k • coneMonomial (m := 1) (qHalf := qHalf) (k, j) := by
    dsimp only [Q]; refine sum_congr rfl fun j _ ↦ ?_
    rw [show U₂ - U₁₂ = (-U₁₂) + U₂ by abel,
      qBinom_add_pow ((qHalf : ℂ) ^ 2) (neg_monomial11_mul_monomial01 qHalf) j, Finset.smul_sum]
    refine sum_congr rfl fun k hk ↦ ?_; have hk_le : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [smul_smul, coneDilogCoeff_mul_qBinom qHalf hq j k hk_le, ← smul_mul_smul_comm,
      monomial01_pow_mul_neg_monomial11_pow qHalf (j - k) k, Nat.sub_add_cancel hk_le]
  have hP_expand : P₂ * P₁₂ = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
      C i k • coneMonomial (m := 1) (qHalf := qHalf) (k, i + k) := by
    dsimp only [P₂, P₁₂]; rw [Finset.sum_mul]; refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact sum_congr rfl fun k _ ↦
      monomial01_pow_mul_neg_monomial11_pow qHalf i k
  have hQP : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ p.1 + p.2 → Q.coeff q = (P₂ * P₁₂).coeff q := by
    rintro ⟨q₁, q₂⟩ hq'; rw [hQ_expand, hP_expand, coeff_finset_sum_qt, coeff_finset_sum_qt]
    simp_rw [coeff_finset_sum_qt, cone_smul_coeff, coneMonomial_coeff]
    by_cases hle : q₁ ≤ q₂
    · rw [sum_eq_single_of_mem q₂ (mem_range.mpr (by omega))
          (fun j _ hj ↦ sum_eq_zero fun k _ ↦ by simp [hj.symm]),
        sum_eq_single_of_mem q₁ (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk.symm]),
        sum_eq_single_of_mem (q₂ - q₁) (mem_range.mpr (by omega)) (fun i _ hi ↦ sum_eq_zero
          fun k _ ↦ by simp [show ¬(q₁ = k ∧ q₂ = i + k) by omega]),
        sum_eq_single_of_mem q₁ (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk.symm])]
      simp [show q₂ - q₁ + q₁ = q₂ by omega]
    · rw [sum_eq_zero fun j _ ↦ sum_eq_zero fun k hk ↦ by
          rw [mem_range] at hk; simp [show ¬(q₁ = k ∧ q₂ = j) by omega],
        sum_eq_zero fun i _ ↦ sum_eq_zero fun k _ ↦ by
          simp [show ¬(q₁ = k ∧ q₂ = i + k) by omega]]
  rw [hLHS, hComm, hRHS]; exact cone_mul_coeff_congr hQP (fun _ _ ↦ rfl)
/-- Bidegree-swapping `ℂ`-algebra equivalence `(a, b) ↔ (b, a)`. -/
def transposeEquiv (m : ℤ) (qHalf : ℂˣ) :
    CompletedConeQT m qHalf ≃ₐ[ℂ] CompletedConeQT (-m) qHalf where
  toFun f := ⟨fun p ↦ f.coeff (p.2, p.1)⟩
  invFun g := ⟨fun p ↦ g.coeff (p.2, p.1)⟩
  left_inv _ := CompletedConeQT.ext rfl
  right_inv _ := CompletedConeQT.ext rfl
  map_mul' f g := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff]; rw [Finset.sum_comm]; refine sum_congr rfl fun b _ ↦
      sum_congr rfl fun a _ ↦ by rw [show coneTwist m qHalf (a.1, b.1) (a.2, b.2) =
        coneTwist (-m) qHalf (b.1, a.1) (b.2, a.2) by simp only [coneTwist_def]; congr 2; ring])
  map_add' _ _ := CompletedConeQT.ext rfl
  commutes' r := CompletedConeQT.ext (funext fun ⟨a, b⟩ ↦ by
    change (coneAlgebraMap m qHalf r).coeff (b, a) = (coneAlgebraMap (-m) qHalf r).coeff (a, b)
    simp [coneAlgebraMap_coeff, and_comm])
@[simp] theorem transposeEquiv_coeff (m : ℤ) (qHalf : ℂˣ) (f : CompletedConeQT m qHalf)
    (p : ℕ × ℕ) : (transposeEquiv m qHalf f).coeff p = f.coeff (p.2, p.1) := rfl
@[simp] theorem transposeEquiv_coneMonomial (m : ℤ) (qHalf : ℂˣ) (γ : ℕ × ℕ) :
    transposeEquiv m qHalf (coneMonomial (m := m) (qHalf := qHalf) γ) =
      coneMonomial (γ.2, γ.1) :=
  CompletedConeQT.ext (funext fun ⟨a, b⟩ ↦ by simp [Prod.ext_iff, and_comm])
/-- `transposeEquiv` commutes with `coneSeriesDilog`. -/
theorem transposeEquiv_coneSeriesDilog (m : ℤ) (qHalf : ℂˣ) (x : CompletedConeQT m qHalf) :
    transposeEquiv m qHalf (coneSeriesDilog qHalf x) =
      coneSeriesDilog qHalf (transposeEquiv m qHalf x) := CompletedConeQT.ext (funext fun p ↦ by
  simp only [transposeEquiv_coeff, coneSeriesDilog_coeff]
  by_cases h : x.coeff (0, 0) = 0 <;> simp [h, ← map_pow, add_comm p.2 p.1])
/-- All-orders `m = -1` pentagon identity in `CompletedConeQT (-1) qHalf` for regular `qHalf`. -/
theorem coneSeriesDilog_pentagon_m_eq_neg_one (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) :
    coneSeriesDilog qHalf (coneMonomial (m := -1) (qHalf := qHalf) (0, 1)) *
        coneSeriesDilog qHalf (coneMonomial (1, 0)) =
      coneSeriesDilog qHalf (coneMonomial (1, 0)) *
        coneSeriesDilog qHalf (-coneMonomial (1, 1)) *
        coneSeriesDilog qHalf (coneMonomial (0, 1)) := by
  have h := congrArg (transposeEquiv 1 qHalf) (coneSeriesDilog_pentagon_m_eq_one qHalf hq)
  simpa [map_mul, map_neg, transposeEquiv_coneSeriesDilog] using h
end AllOrdersPentagon
end

section PairHomAndCorollaries
public section
section Helpers
open Finset (antidiagonal mem_antidiagonal mem_image mem_product mem_range range_mono
  sum_product' sum_subset sum_image sum_congr sum_eq_zero)
private def pairMap (γ₁ γ₂ q : ℕ × ℕ) : ℕ × ℕ :=
  (q.1 * γ₁.1 + q.2 * γ₂.1, q.1 * γ₁.2 + q.2 * γ₂.2)
private def pairPre (m : ℤ) (γ₁ γ₂ p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let a := m * ((p.1 : ℤ) * γ₂.2 - γ₂.1 * p.2)
  let b := m * ((γ₁.1 : ℤ) * p.2 - p.1 * γ₁.2)
  if 0 ≤ a ∧ 0 ≤ b then some (a.toNat, b.toNat) else none
private lemma pairMap_add (γ₁ γ₂ q₁ q₂ : ℕ × ℕ) : pairMap γ₁ γ₂ (q₁.1 + q₂.1, q₁.2 + q₂.2) =
    ((pairMap γ₁ γ₂ q₁).1 + (pairMap γ₁ γ₂ q₂).1,
     (pairMap γ₁ γ₂ q₁).2 + (pairMap γ₁ γ₂ q₂).2) := by ext <;> dsimp only [pairMap] <;> ring
private lemma pairPre_pairMap {m : ℤ} {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) (q : ℕ × ℕ) :
    pairPre m γ₁ γ₂ (pairMap γ₁ γ₂ q) = some q := by
  have ha : m * (((pairMap γ₁ γ₂ q).1 : ℤ) * γ₂.2 - γ₂.1 * (pairMap γ₁ γ₂ q).2) = q.1 := by
    dsimp only [pairMap]; push_cast; linear_combination (q.1 : ℤ) * hdet
  have hb : m * ((γ₁.1 : ℤ) * (pairMap γ₁ γ₂ q).2 - (pairMap γ₁ γ₂ q).1 * γ₁.2) = q.2 := by
    dsimp only [pairMap]; push_cast; linear_combination (q.2 : ℤ) * hdet
  simp [pairPre, ha, hb]
private lemma pairMap_eq_of_pairPre {m : ℤ} {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) {p q : ℕ × ℕ}
    (hp : pairPre m γ₁ γ₂ p = some q) : pairMap γ₁ γ₂ q = p := by
  dsimp only [pairPre] at hp; split_ifs at hp with h; obtain rfl := Option.some.inj hp
  refine Prod.ext (Int.natCast_inj.mp ?_) (Int.natCast_inj.mp ?_) <;>
    (dsimp only [pairMap]; push_cast; rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2])
  · linear_combination (p.1 : ℤ) * hdet
  · linear_combination (p.2 : ℤ) * hdet
private lemma pairMap_inj {m : ℤ} {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) {q₁ q₂ : ℕ × ℕ}
    (heq : pairMap γ₁ γ₂ q₁ = pairMap γ₁ γ₂ q₂) : q₁ = q₂ :=
  Option.some.inj (by rw [← pairPre_pairMap hdet q₁, heq, pairPre_pairMap hdet q₂])
private lemma coneTwist_pairMap {m : ℤ} (qHalf : ℂˣ) {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) (q₁ q₂ : ℕ × ℕ) :
    coneTwist m qHalf (pairMap γ₁ γ₂ q₁) (pairMap γ₁ γ₂ q₂) = coneTwist 1 qHalf q₁ q₂ := by
  simp only [coneTwist_def, pairMap]; congr 2; push_cast
  linear_combination ((q₁.1 : ℤ) * q₂.2 - q₂.1 * q₁.2) * hdet
private lemma pairPre_zero_iff {m : ℤ} {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) {p q : ℕ × ℕ}
    (h : pairPre m γ₁ γ₂ p = some q) : q = (0, 0) ↔ p = (0, 0) :=
  have hpm := pairMap_eq_of_pairPre hdet h
  ⟨fun hq ↦ by rw [← hpm, hq]; simp [pairMap],
   fun hp ↦ pairMap_inj hdet (by rw [hpm, hp]; simp [pairMap])⟩
private lemma conePairHom_mul {m : ℤ} (qHalf : ℂˣ) {γ₁ γ₂ : ℕ × ℕ}
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) (f g : CompletedConeQT 1 qHalf)
    (p : ℕ × ℕ) : (pairPre m γ₁ γ₂ p).elim 0 (f * g).coeff =
      (⟨fun r ↦ (pairPre m γ₁ γ₂ r).elim 0 f.coeff⟩ *
        ⟨fun r ↦ (pairPre m γ₁ γ₂ r).elim 0 g.coeff⟩ : CompletedConeQT m qHalf).coeff p := by
  simp only [cone_mul_coeff]; rcases hp : pairPre m γ₁ γ₂ p with _ | q
  · refine (sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_).symm
    rcases h1 : pairPre m γ₁ γ₂ (a.1, b.1) with _ | q₁; · simp
    rcases h2 : pairPre m γ₁ γ₂ (a.2, b.2) with _ | q₂; · simp
    have hpq : pairMap γ₁ γ₂ (q₁.1 + q₂.1, q₁.2 + q₂.2) = p := by rw [pairMap_add,
      pairMap_eq_of_pairPre hdet h1, pairMap_eq_of_pairPre hdet h2, mem_antidiagonal.mp ha,
      mem_antidiagonal.mp hb]
    simp [← hpq, pairPre_pairMap hdet] at hp
  · have hqp := pairMap_eq_of_pairPre hdet hp
    let φ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun uv ↦
      ((uv.1.1 * γ₁.1 + uv.2.1 * γ₂.1, uv.1.2 * γ₁.1 + uv.2.2 * γ₂.1),
       (uv.1.1 * γ₁.2 + uv.2.1 * γ₂.2, uv.1.2 * γ₁.2 + uv.2.2 * γ₂.2))
    let S := antidiagonal q.1 ×ˢ antidiagonal q.2; let T := antidiagonal p.1 ×ˢ antidiagonal p.2
    rw [Option.elim_some, cone_mul_coeff, ← sum_product', ← sum_product']
    have hsub : S.image φ ⊆ T := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨⟨u, v⟩, huv, rfl⟩; rcases mem_product.mp huv with ⟨hu, hv⟩
      have := mem_antidiagonal.mp hu; have := mem_antidiagonal.mp hv
      have := congrArg Prod.fst hqp; have := congrArg Prod.snd hqp
      exact mem_product.mpr ⟨mem_antidiagonal.mpr (by dsimp [φ, pairMap] at *; nlinarith),
        mem_antidiagonal.mpr (by dsimp [φ, pairMap] at *; nlinarith)⟩
    have hzero : ∀ x ∈ T, x ∉ S.image φ → coneTwist m qHalf (x.1.1, x.2.1) (x.1.2, x.2.2) *
        (pairPre m γ₁ γ₂ (x.1.1, x.2.1)).elim 0 f.coeff *
        (pairPre m γ₁ γ₂ (x.1.2, x.2.2)).elim 0 g.coeff = 0 := fun x hxT hxS ↦ by
      rcases mem_product.mp hxT with ⟨hx1, hx2⟩
      rcases h1 : pairPre m γ₁ γ₂ (x.1.1, x.2.1) with _ | q₁; · simp
      rcases h2 : pairPre m γ₁ γ₂ (x.1.2, x.2.2) with _ | q₂; · simp
      have hpm1 := pairMap_eq_of_pairPre hdet h1; have hpm2 := pairMap_eq_of_pairPre hdet h2
      have hqeq : (q₁.1 + q₂.1, q₁.2 + q₂.2) = q := pairMap_inj hdet
        (by rw [hqp, pairMap_add, hpm1, hpm2, mem_antidiagonal.mp hx1, mem_antidiagonal.mp hx2])
      refine absurd (mem_image.mpr ⟨((q₁.1, q₂.1), (q₁.2, q₂.2)), mem_product.mpr
        ⟨mem_antidiagonal.mpr (congrArg Prod.fst hqeq),
         mem_antidiagonal.mpr (congrArg Prod.snd hqeq)⟩, ?_⟩) hxS
      have := congrArg Prod.fst hpm1; have := congrArg Prod.snd hpm1
      have := congrArg Prod.fst hpm2; have := congrArg Prod.snd hpm2
      dsimp only [φ, pairMap] at *; ext <;> omega
    have hinj : Set.InjOn φ S := fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq ↦ by
      have qL : (u₁.1, v₁.1) = (u₂.1, v₂.1) :=
        pairMap_inj hdet (Prod.ext (congrArg (·.1.1) heq) (congrArg (·.2.1) heq))
      have qR : (u₁.2, v₁.2) = (u₂.2, v₂.2) :=
        pairMap_inj hdet (Prod.ext (congrArg (·.1.2) heq) (congrArg (·.2.2) heq))
      have ⟨hu1, hv1⟩ := Prod.mk.inj qL; have ⟨hu2, hv2⟩ := Prod.mk.inj qR
      exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext hv1 hv2)
    rw [← sum_subset hsub hzero, sum_image hinj]; refine sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    change coneTwist 1 qHalf (u.1, v.1) (u.2, v.2) * f.coeff (u.1, v.1) * g.coeff (u.2, v.2) =
      coneTwist m qHalf (pairMap γ₁ γ₂ (u.1, v.1)) (pairMap γ₁ γ₂ (u.2, v.2)) *
        (pairPre m γ₁ γ₂ (pairMap γ₁ γ₂ (u.1, v.1))).elim 0 f.coeff *
        (pairPre m γ₁ γ₂ (pairMap γ₁ γ₂ (u.2, v.2))).elim 0 g.coeff
    rw [coneTwist_pairMap qHalf hdet, pairPre_pairMap hdet, pairPre_pairMap hdet]; rfl
private lemma pow_coeff_eq_zero_of_lt {m : ℤ} {qHalf : ℂˣ} {x : CompletedConeQT m qHalf}
    (hx : x.coeff (0, 0) = 0) : ∀ (k : ℕ) {q : ℕ × ℕ}, q.1 + q.2 < k → (x ^ k).coeff q = 0
  | 0, _, hq => absurd hq (Nat.not_lt_zero _)
  | k + 1, q, hq => by
    rw [pow_succ, cone_mul_coeff]; refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
    have := mem_antidiagonal.mp ha; have := mem_antidiagonal.mp hb
    by_cases h0 : (a.2, b.2) = (0, 0); · rw [h0, hx, mul_zero]
    · have : 0 < a.2 + b.2 := Nat.pos_of_ne_zero fun h ↦ h0 (Prod.ext (by omega) (by omega))
      rw [pow_coeff_eq_zero_of_lt hx k (by omega), mul_zero, zero_mul]
end Helpers
/-- `ℂ`-algebra embedding `CompletedConeQT 1 qHalf →ₐ[ℂ] CompletedConeQT m qHalf`. -/
def conePairHom {m : ℤ} (qHalf : ℂˣ) (γ₁ γ₂ : ℕ × ℕ) (_h₁ : γ₁ ≠ (0, 0)) (_h₂ : γ₂ ≠ (0, 0))
    (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) :
    CompletedConeQT 1 qHalf →ₐ[ℂ] CompletedConeQT m qHalf where
  toFun f := ⟨fun p ↦ (pairPre m γ₁ γ₂ p).elim 0 f.coeff⟩
  map_one' := CompletedConeQT.ext (funext fun p ↦ by
    dsimp; rcases h : pairPre m γ₁ γ₂ p with _ | q
    · by_cases hp0 : p = (0, 0) <;> [simp [pairPre, hp0] at h; simp [hp0]]
    · simp [pairPre_zero_iff hdet h])
  map_mul' f g := CompletedConeQT.ext (funext (conePairHom_mul qHalf hdet f g))
  map_zero' := CompletedConeQT.ext (funext fun p ↦ by dsimp; cases pairPre m γ₁ γ₂ p <;> rfl)
  map_add' f g := CompletedConeQT.ext (funext fun p ↦ by dsimp; cases pairPre m γ₁ γ₂ p <;> simp)
  commutes' r := CompletedConeQT.ext (funext fun p ↦ by
    change (pairPre m γ₁ γ₂ p).elim 0 (coneAlgebraMap 1 qHalf r).coeff =
      (coneAlgebraMap m qHalf r).coeff p
    rcases h : pairPre m γ₁ γ₂ p with _ | q
    · by_cases hp0 : p = (0, 0) <;> [simp [pairPre, hp0] at h; simp [coneAlgebraMap_coeff, hp0]]
    · simp [coneAlgebraMap_coeff, pairPre_zero_iff hdet h])
private lemma conePairHom_coeff {m : ℤ} (qHalf : ℂˣ) (γ₁ γ₂ : ℕ × ℕ) (h₁ : γ₁ ≠ (0, 0))
    (h₂ : γ₂ ≠ (0, 0)) (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1)
    (f : CompletedConeQT 1 qHalf) (p : ℕ × ℕ) :
    (conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet f).coeff p = (pairPre m γ₁ γ₂ p).elim 0 f.coeff := rfl
private lemma conePairHom_coneMonomial {m : ℤ} (qHalf : ℂˣ) (γ₁ γ₂ : ℕ × ℕ) (h₁ : γ₁ ≠ (0, 0))
    (h₂ : γ₂ ≠ (0, 0)) (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) (q : ℕ × ℕ) :
    conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet (coneMonomial q) =
      coneMonomial (pairMap γ₁ γ₂ q) := by
  refine CompletedConeQT.ext (funext fun p ↦ ?_); rw [conePairHom_coeff]
  rcases h : pairPre m γ₁ γ₂ p with _ | q'
  · simp [coneMonomial_coeff, show p ≠ pairMap γ₁ γ₂ q from fun heq ↦ by
      rw [heq, pairPre_pairMap hdet] at h; simp at h]
  · have hpm := pairMap_eq_of_pairPre hdet h; simp [coneMonomial_coeff, show q' = q ↔
      p = pairMap γ₁ γ₂ q from ⟨fun hq ↦ by rw [← hpm, hq], fun hp ↦ pairMap_inj hdet
        (by rw [hpm, hp])⟩]
private lemma conePairHom_coneSeriesDilog {m : ℤ} (qHalf : ℂˣ) (γ₁ γ₂ : ℕ × ℕ) (h₁ : γ₁ ≠ (0, 0))
    (h₂ : γ₂ ≠ (0, 0)) (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1)
    (x : CompletedConeQT 1 qHalf) :
    conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet (coneSeriesDilog qHalf x) =
      coneSeriesDilog qHalf (conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet x) := by
  have h00 : (conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet x).coeff (0, 0) = x.coeff (0, 0) := by
    simp [conePairHom_coeff, pairPre]
  have h1_pos : 0 < γ₁.1 + γ₁.2 := Nat.pos_of_ne_zero fun h ↦ h₁ (Prod.ext (by omega) (by omega))
  have h2_pos : 0 < γ₂.1 + γ₂.2 := Nat.pos_of_ne_zero fun h ↦ h₂ (Prod.ext (by omega) (by omega))
  refine CompletedConeQT.ext (funext fun p ↦ ?_); rw [conePairHom_coeff, coneSeriesDilog_coeff, h00]
  by_cases hx : x.coeff (0, 0) = 0
  · simp only [hx, ↓reduceIte]; rcases hp : pairPre m γ₁ γ₂ p with _ | q
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm; rw [← map_pow, conePairHom_coeff, hp]; simp
    · have hqp := pairMap_eq_of_pairPre hdet hp
      have hdeg : q.1 + q.2 ≤ p.1 + p.2 := by
        have := congrArg Prod.fst hqp; have := congrArg Prod.snd hqp
        dsimp only [pairMap] at *; nlinarith
      rw [Option.elim_some, coneSeriesDilog_coeff]; simp only [hx, ↓reduceIte]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkQ ↦ ?_).trans
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      · rw [Finset.mem_range] at hkQ; rw [pow_coeff_eq_zero_of_lt hx k (by omega), mul_zero]
      · rw [← map_pow, conePairHom_coeff, hp]; rfl
  · simp only [hx, ↓reduceIte]; cases pairPre m γ₁ γ₂ p <;> simp [coneSeriesDilog_coeff, hx]
/-- All-orders pentagon for nonzero `γ₁, γ₂` with pairing `1` and regular `qHalf : ℂˣ`. -/
theorem coneSeriesDilog_pentagon_of_pairing_eq_one {m : ℤ} (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) (γ₁ γ₂ : ℕ × ℕ) (h₁ : γ₁ ≠ (0, 0))
    (h₂ : γ₂ ≠ (0, 0)) (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = 1) :
    coneSeriesDilog qHalf (coneMonomial (m := m) (qHalf := qHalf) γ₁) *
        coneSeriesDilog qHalf (coneMonomial γ₂) = coneSeriesDilog qHalf (coneMonomial γ₂) *
      coneSeriesDilog qHalf (-coneMonomial (γ₁.1 + γ₂.1, γ₁.2 + γ₂.2)) *
      coneSeriesDilog qHalf (coneMonomial γ₁) := by
  simpa [map_mul, map_neg, conePairHom_coneSeriesDilog, conePairHom_coneMonomial, pairMap] using
    congrArg (conePairHom qHalf γ₁ γ₂ h₁ h₂ hdet) (coneSeriesDilog_pentagon_m_eq_one qHalf hq)
/-- All-orders pentagon for nonzero `γ₁, γ₂` with pairing `-1` and regular `qHalf : ℂˣ`. -/
theorem coneSeriesDilog_pentagon_of_pairing_eq_neg_one {m : ℤ} (qHalf : ℂˣ)
    (hq : ∀ k : ℕ, ((qHalf : ℂ) ^ 2) ^ (k + 1) ≠ 1) (γ₁ γ₂ : ℕ × ℕ) (h₁ : γ₁ ≠ (0, 0))
    (h₂ : γ₂ ≠ (0, 0)) (hdet : m * ((γ₁.1 : ℤ) * γ₂.2 - γ₂.1 * γ₁.2) = -1) :
    coneSeriesDilog qHalf (coneMonomial (m := m) (qHalf := qHalf) γ₂) *
        coneSeriesDilog qHalf (coneMonomial γ₁) = coneSeriesDilog qHalf (coneMonomial γ₁) *
      coneSeriesDilog qHalf (-coneMonomial (γ₁.1 + γ₂.1, γ₁.2 + γ₂.2)) *
      coneSeriesDilog qHalf (coneMonomial γ₂) := by
  have hdet' : m * ((γ₂.1 : ℤ) * γ₁.2 - γ₁.1 * γ₂.2) = 1 := by linear_combination -hdet
  have h := coneSeriesDilog_pentagon_of_pairing_eq_one qHalf hq γ₂ γ₁ h₂ h₁ hdet'
  rwa [add_comm γ₂.1 γ₁.1, add_comm γ₂.2 γ₁.2] at h
/-- `E(U_{(1, 0)}) * U_{(0, 1)} = (U_{(0, 1)} - U_{(1, 1)}) * E(U_{(1, 0)})` at `qHalfHalfUnit`. -/
theorem coneDilog_monomial10_mul_monomial01 :
    coneDilog (coneMonomial (m := 1) (qHalf := qHalfHalfUnit) (1, 0)) * coneMonomial (0, 1) =
      (coneMonomial (0, 1) - coneMonomial (1, 1)) * coneDilog (coneMonomial (1, 0)) := by
  simp only [← coneSeriesDilog_eq_coneDilog]
  exact coneSeriesDilog_monomial10_mul_monomial01 qHalfHalfUnit qHalfHalfUnit_reg
/-- Iterated commutation `E(U_{(1, 0)}) * U_{(0, 1)}^m` at `qHalfHalfUnit`. -/
theorem coneDilog_monomial10_mul_monomial01_pow (m : ℕ) :
    coneDilog (coneMonomial (m := 1) (qHalf := qHalfHalfUnit) (1, 0)) * coneMonomial (0, 1) ^ m =
      (coneMonomial (0, 1) - coneMonomial (1, 1)) ^ m * coneDilog (coneMonomial (1, 0)) := by
  simp only [← coneSeriesDilog_eq_coneDilog]
  exact coneSeriesDilog_monomial10_mul_monomial01_pow qHalfHalfUnit qHalfHalfUnit_reg m
/-- All-orders `m = 1` quantum pentagon identity in `CompletedConeQT 1 qHalfHalfUnit`. -/
theorem coneDilog_pentagon_m_eq_one :
    coneDilog (coneMonomial (m := 1) (qHalf := qHalfHalfUnit) (1, 0)) *
        coneDilog (coneMonomial (0, 1)) = coneDilog (coneMonomial (0, 1)) *
      coneDilog (-coneMonomial (1, 1)) * coneDilog (coneMonomial (1, 0)) := by
  simp only [← coneSeriesDilog_eq_coneDilog]
  exact coneSeriesDilog_pentagon_m_eq_one qHalfHalfUnit qHalfHalfUnit_reg
/-- All-orders `m = -1` swapped-role quantum pentagon identity in `coneQuantumDilogRep1`. -/
theorem coneDilog_pentagon_m_eq_neg_one : heisenbergPairing1 (0, 1) (1, 0) = -1 ∧
    coneQuantumDilogRep1.dilog (coneQuantumDilogRep1.chargeMonomial (1, 0)) *
      coneQuantumDilogRep1.dilog (coneQuantumDilogRep1.chargeMonomial (0, 1)) =
      coneQuantumDilogRep1.dilog (coneQuantumDilogRep1.chargeMonomial (0, 1)) *
        coneQuantumDilogRep1.dilog (-coneQuantumDilogRep1.chargeMonomial ((0, 1) + (1, 0))) *
        coneQuantumDilogRep1.dilog (coneQuantumDilogRep1.chargeMonomial (1, 0)) :=
  ⟨rfl, by rw [show ((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (1 : ℤ)) by decide]
           exact coneDilog_pentagon_m_eq_one⟩
end
end PairHomAndCorollaries
end
end Papers.arxiv_2606_29190
