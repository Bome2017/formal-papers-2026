module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04802.ConnectionPrefactors

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Askey--Wilson Band, Gauge Transformation, and Appendix Identities

This module formalizes the $q$-Racah connection parameter dictionary, the
tridiagonal Askey--Wilson band coefficients $\mathfrak{b}_k, \mathfrak{a}_k, \mathfrak{d}_k$, the
cumulative gauge sequence $\widehat{c}_k = \prod_{j=0}^{k-1} \rho_j$, Lemma 5.3, and Appendix
Propositions A.1--A.4 together with the master rational
partial-fraction tridiagonal identity `step1H_eq_tridiag_rat` under standard Lean axioms.

## Main declarations

* `connAlpha`, `connBeta`, `connGamma`, `connDelta`, `connNode`, `connEigenvalue`: the $q$-Racah
  parameter dictionary.
* `bandB`, `bandA`, `bandD`, `gaugeRho`, `gaugeSeq`, `gaugedB`, `gaugedD`: tridiagonal band and
  gauged $q$-Racah forward/backward coefficients.
* `HypothesesH.bandD_ne_zero`, `HypothesesH.bandB_ne_zero`, `HypothesesH.gaugeSeq_ne_zero`,
  `HypothesesH.injOn_connEigenvalue`: denominator nonvanishing and simple-spectrum control.
* `prop_residues_bandD`, `prop_residues_bandB`, `prop_BD_gaugedB`, `prop_BD_gaugedD`, `prop_diag`,
  `prop_telescope`, `step1H_eq_tridiag_rat`: Appendix Propositions A.1--A.4 and the rational
  tridiagonal identity for Step 1 of Theorem 5.1.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 5 (`\label{eq:params}`, Step 1--Step 5 parameters)
* Appendix A

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

/-! ### Connection Parameters, Band, Gauge, and Denominator Control (Lemma 5.3) -/

/-- Parameter $\alpha = ad / q$ of the $q$-Racah connection dictionary. -/
noncomputable def connAlpha (a d q : ℂ) : ℂ := a * d / q

/-- Explicit formula for `connAlpha`. -/
@[simp] theorem connAlpha_def (a d q : ℂ) : connAlpha a d q = a * d / q := by rfl

/-- Parameter $\beta = bc / q$ of the $q$-Racah connection dictionary. -/
noncomputable def connBeta (b c q : ℂ) : ℂ := b * c / q

/-- Explicit formula for `connBeta`. -/
@[simp] theorem connBeta_def (b c q : ℂ) : connBeta b c q = b * c / q := by rfl

/-- Truncation parameter $\gamma = q^{-n-1}$ of the $q$-Racah connection dictionary. -/
noncomputable def connGamma (q : ℂ) (n : ℕ) : ℂ := q ^ (-(n : ℤ) - 1)

/-- Explicit formula for `connGamma`. -/
@[simp] theorem connGamma_def (q : ℂ) (n : ℕ) : connGamma q n = q ^ (-(n : ℤ) - 1) := by rfl

/-- Ratio parameter $\delta = a / b$ of the $q$-Racah connection dictionary. -/
noncomputable def connDelta (a b : ℂ) : ℂ := a / b

/-- Explicit formula for `connDelta`. -/
@[simp] theorem connDelta_def (a b : ℂ) : connDelta a b = a / b := by rfl

/-- Discrete $q$-quadratic node $\mu(k) = q^{-k} + \gamma \delta q^{k+1}$. -/
noncomputable def connNode (a b q : ℂ) (n k : ℕ) : ℂ :=
  q ^ (-(k : ℤ)) + connGamma q n * connDelta a b * q ^ ((k : ℤ) + 1)

/-- Explicit formula for `connNode`. -/
theorem connNode_def (a b q : ℂ) (n k : ℕ) :
    connNode a b q n k =
      q ^ (-(k : ℤ)) + connGamma q n * connDelta a b * q ^ ((k : ℤ) + 1) := by
  rfl

/-- Simplified form $\mu(k) = q^{-k} + (a / b) q^{k - n}$ for `q ≠ 0`. -/
theorem connNode_eq {a b q : ℂ} (hq : q ≠ 0) (n k : ℕ) :
    connNode a b q n k = q ^ (-(k : ℤ)) + (a / b) * q ^ ((k : ℤ) - (n : ℤ)) := by
  rw [connNode_def, connGamma_def, connDelta_def, mul_comm (q ^ _), mul_assoc, ← zpow_add₀ hq,
    show -(n : ℤ) - 1 + ((k : ℤ) + 1) = (k : ℤ) - (n : ℤ) by omega]

/-- Askey--Wilson eigenvalue $\lambda_m = (q^{-m} - 1)(1 - abcd \, q^{m-1})$. -/
noncomputable def connEigenvalue (a b c d q : ℂ) (m : ℕ) : ℂ :=
  (q ^ (-(m : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((m : ℤ) - 1))

/-- Explicit formula for `connEigenvalue`. -/
theorem connEigenvalue_def (a b c d q : ℂ) (m : ℕ) :
    connEigenvalue a b c d q m =
      (q ^ (-(m : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((m : ℤ) - 1)) := by
  rfl

/-- Vanishing of `connEigenvalue` at `m = 0`. -/
@[simp] theorem connEigenvalue_zero (a b c d q : ℂ) : connEigenvalue a b c d q 0 = 0 := by
  simp [connEigenvalue_def]

/-- Agreement of `connEigenvalue` with $(q^{-m} - 1)(1 - \alpha\beta q^{m+1})$. -/
theorem connEigenvalue_eq_qRacah {a b c d q : ℂ} (hq : q ≠ 0) (m : ℕ) :
    connEigenvalue a b c d q m =
      (q ^ (-(m : ℤ)) - 1) * (1 - connAlpha a d q * connBeta b c q * q ^ ((m : ℤ) + 1)) := by
  rw [connEigenvalue_def, connAlpha_def, connBeta_def,
    show q ^ ((m : ℤ) + 1) = q ^ ((m : ℤ) - 1) * q ^ 2 by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq]; congr 1; omega]
  congr 1; field_simp [hq]

/-- Lower subdiagonal entry $\mathfrak{d}_k$ of the tridiagonal Askey--Wilson action. -/
noncomputable def bandD (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  (a / b) * q ^ (2 * (k : ℤ) - 2 * (n : ℤ) - 1) *
    ((1 - q ^ k) * (1 - (a / b) * q ^ k) *
      (1 - a * c * q ^ ((k : ℤ) - 1)) * (1 - a * d * q ^ ((k : ℤ) - 1))) /
    ((1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) *
      (1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ))))

/-- Explicit formula for `bandD`. -/
theorem bandD_def (a b c d q : ℂ) (n k : ℕ) :
    bandD a b c d q n k =
      (a / b) * q ^ (2 * (k : ℤ) - 2 * (n : ℤ) - 1) *
        ((1 - q ^ k) * (1 - (a / b) * q ^ k) *
          (1 - a * c * q ^ ((k : ℤ) - 1)) * (1 - a * d * q ^ ((k : ℤ) - 1))) /
        ((1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ) - 1)) *
          (1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ)))) := by
  rfl

/-- Upper superdiagonal entry $\mathfrak{b}_k$ of the tridiagonal Askey--Wilson action. -/
noncomputable def bandB (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  (b / a) * q ^ (-2 * (k : ℤ) - 1) *
    ((1 - q ^ ((n : ℤ) - (k : ℤ))) * (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) *
      (1 - b * c * q ^ ((n : ℤ) - (k : ℤ) - 1)) *
      (1 - b * d * q ^ ((n : ℤ) - (k : ℤ) - 1))) /
    ((1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) *
      (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ) - 1)))

/-- Explicit formula for `bandB`. -/
theorem bandB_def (a b c d q : ℂ) (n k : ℕ) :
    bandB a b c d q n k =
      (b / a) * q ^ (-2 * (k : ℤ) - 1) *
        ((1 - q ^ ((n : ℤ) - (k : ℤ))) * (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) *
          (1 - b * c * q ^ ((n : ℤ) - (k : ℤ) - 1)) *
          (1 - b * d * q ^ ((n : ℤ) - (k : ℤ) - 1))) /
        ((1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) *
          (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ) - 1))) := by
  rfl

/-- Asymptotic value $H(\infty) = (abcd / q)(q^n - 1) + (q^{-n} - 1)$. -/
noncomputable def step1HInf (a b c d q : ℂ) (n : ℕ) : ℂ :=
  (a * b * c * d / q) * (q ^ n - 1) + (q ^ (-(n : ℤ)) - 1)

/-- Explicit formula for `step1HInf`. -/
theorem step1HInf_def (a b c d q : ℂ) (n : ℕ) :
    step1HInf a b c d q n = (a * b * c * d / q) * (q ^ n - 1) + (q ^ (-(n : ℤ)) - 1) := by
  rfl

/-- Asymptotic value $T_+(\infty) = (a / b) q^{2k - n + 1}$. -/
noncomputable def step1TPlusInf (a b q : ℂ) (n k : ℕ) : ℂ :=
  (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ) + 1)

/-- Explicit formula for `step1TPlusInf`. -/
theorem step1TPlusInf_def (a b q : ℂ) (n k : ℕ) :
    step1TPlusInf a b q n k = (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ) + 1) := by
  rfl

/-- Asymptotic value $T_-(\infty) = (b / a) q^{n - 2k + 1}$. -/
noncomputable def step1TMinusInf (a b q : ℂ) (n k : ℕ) : ℂ :=
  (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ) + 1)

/-- Explicit formula for `step1TMinusInf`. -/
theorem step1TMinusInf_def (a b q : ℂ) (n k : ℕ) :
    step1TMinusInf a b q n k = (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ) + 1) := by
  rfl

/-- Diagonal entry
$\mathfrak{a}_k = -(\mathfrak{b}_k T_+(\infty) + \mathfrak{d}_k T_-(\infty) - H(\infty))$. -/
noncomputable def bandA (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  -(bandB a b c d q n k * step1TPlusInf a b q n k +
    bandD a b c d q n k * step1TMinusInf a b q n k - step1HInf a b c d q n)

/-- Explicit formula for `bandA`. -/
theorem bandA_def (a b c d q : ℂ) (n k : ℕ) :
    bandA a b c d q n k =
      -(bandB a b c d q n k * step1TPlusInf a b q n k +
        bandD a b c d q n k * step1TMinusInf a b q n k - step1HInf a b c d q n) := by
  rfl

/-- Step ratio $\rho_k$ of the gauge sequence. -/
noncomputable def gaugeRho (a b q : ℂ) (n k : ℕ) : ℂ :=
  q⁻¹ * ((1 - q ^ ((n : ℤ) - (k : ℤ))) * (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) *
    (1 - (a / b) * q ^ (2 * (k : ℤ) + 2 - (n : ℤ)))) /
    ((1 - q ^ (k + 1)) * (1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ))) *
      (1 - (a / b) * q ^ (k + 1)))

/-- Explicit formula for `gaugeRho`. -/
theorem gaugeRho_def (a b q : ℂ) (n k : ℕ) :
    gaugeRho a b q n k =
      q⁻¹ * ((1 - q ^ ((n : ℤ) - (k : ℤ))) * (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) *
        (1 - (a / b) * q ^ (2 * (k : ℤ) + 2 - (n : ℤ)))) /
        ((1 - q ^ (k + 1)) * (1 - (a / b) * q ^ (2 * (k : ℤ) - (n : ℤ))) *
          (1 - (a / b) * q ^ (k + 1))) := by
  rfl

/-- Cumulative gauge sequence $\widehat{c}_k = \prod_{j=0}^{k-1} \rho_j$. -/
noncomputable def gaugeSeq (a b q : ℂ) (n k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, gaugeRho a b q n j

/-- Explicit formula for `gaugeSeq`. -/
theorem gaugeSeq_def (a b q : ℂ) (n k : ℕ) :
    gaugeSeq a b q n k = ∏ j ∈ Finset.range k, gaugeRho a b q n j := by
  rfl

/-- Initial value $\widehat{c}_0 = 1$ of `gaugeSeq`. -/
@[simp] theorem gaugeSeq_zero (a b q : ℂ) (n : ℕ) : gaugeSeq a b q n 0 = 1 := by
  simp [gaugeSeq_def]

/-- Step recurrence $\widehat{c}_{k+1} = \widehat{c}_k \rho_k$ of `gaugeSeq`. -/
@[simp] theorem gaugeSeq_succ (a b q : ℂ) (n k : ℕ) :
    gaugeSeq a b q n (k + 1) = gaugeSeq a b q n k * gaugeRho a b q n k := by
  simp [gaugeSeq_def, Finset.prod_range_succ]

/-- Gauged $q$-Racah forward coefficient $B(k)$. -/
noncomputable def gaugedB (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  ((1 - connAlpha a d q * q ^ (k + 1)) * (1 - connBeta b c q * connDelta a b * q ^ (k + 1)) *
    (1 - connGamma q n * q ^ (k + 1)) * (1 - connGamma q n * connDelta a b * q ^ (k + 1))) /
    ((1 - connGamma q n * connDelta a b * q ^ (2 * k + 1)) *
      (1 - connGamma q n * connDelta a b * q ^ (2 * k + 2)))

/-- Explicit formula for `gaugedB`. -/
theorem gaugedB_def (a b c d q : ℂ) (n k : ℕ) :
    gaugedB a b c d q n k =
      ((1 - connAlpha a d q * q ^ (k + 1)) * (1 - connBeta b c q * connDelta a b * q ^ (k + 1)) *
        (1 - connGamma q n * q ^ (k + 1)) * (1 - connGamma q n * connDelta a b * q ^ (k + 1))) /
        ((1 - connGamma q n * connDelta a b * q ^ (2 * k + 1)) *
          (1 - connGamma q n * connDelta a b * q ^ (2 * k + 2))) := by
  rfl

/-- Gauged $q$-Racah backward coefficient $D(k)$. -/
noncomputable def gaugedD (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  q * ((1 - q ^ k) * (1 - connDelta a b * q ^ k) *
    (connBeta b c q - connGamma q n * q ^ k) *
    (connAlpha a d q - connGamma q n * connDelta a b * q ^ k)) /
    ((1 - connGamma q n * connDelta a b * q ^ (2 * k)) *
      (1 - connGamma q n * connDelta a b * q ^ (2 * k + 1)))

/-- Explicit formula for `gaugedD`. -/
theorem gaugedD_def (a b c d q : ℂ) (n k : ℕ) :
    gaugedD a b c d q n k =
      q * ((1 - q ^ k) * (1 - connDelta a b * q ^ k) *
        (connBeta b c q - connGamma q n * q ^ k) *
        (connAlpha a d q - connGamma q n * connDelta a b * q ^ k)) /
        ((1 - connGamma q n * connDelta a b * q ^ (2 * k)) *
          (1 - connGamma q n * connDelta a b * q ^ (2 * k + 1))) := by
  rfl

/-- Boundary vanishing $\mathfrak{d}_0 = 0$. -/
@[simp] theorem bandD_zero (a b c d q : ℂ) (n : ℕ) : bandD a b c d q n 0 = 0 := by simp [bandD_def]

/-- Boundary vanishing $\mathfrak{b}_n = 0$. -/
@[simp] theorem bandB_self (a b c d q : ℂ) (n : ℕ) : bandB a b c d q n n = 0 := by simp [bandB_def]

/-- Boundary vanishing $D(0) = 0$. -/
@[simp] theorem gaugedD_zero (a b c d q : ℂ) (n : ℕ) : gaugedD a b c d q n 0 = 0 := by
  simp [gaugedD_def]

/-- Boundary vanishing $B(n) = 0$ for `q ≠ 0`. -/
theorem gaugedB_self {a b c d q : ℂ} (hq : q ≠ 0) (n : ℕ) : gaugedB a b c d q n n = 0 := by
  rw [gaugedB_def, connGamma_def, show q ^ (-(n : ℤ) - 1) * q ^ (n + 1) = 1 by
    rw [← zpow_natCast, ← zpow_add₀ hq]; push_cast
    rw [show -(n : ℤ) - 1 + ((n : ℤ) + 1) = 0 by ring, zpow_zero]]
  ring

/-- Symmetry $\mathfrak{b}_k(a, b) = \mathfrak{d}_{n-k}(b, a)$ for `k ≤ n`. -/
theorem bandB_eq_bandD_swap (a b c d q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    bandB a b c d q n k = bandD b a c d q n (n - k) := by
  rw [bandB_def, bandD_def, ← zpow_natCast q (n - k), Int.ofNat_sub hk]
  rw [show -2 * (k : ℤ) - 1 = 2 * ((n : ℤ) - (k : ℤ)) - 2 * (n : ℤ) - 1 by omega,
    show (n : ℤ) - 2 * (k : ℤ) = 2 * ((n : ℤ) - (k : ℤ)) - (n : ℤ) by omega]
  ring

/-- Nonvanishing of the combined denominator of `piPrefactor` under `HypothesesH` for `k ≤ n`. -/
theorem HypothesesH.piPrefactor_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) (n - k) *
      (1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) *
      TauCeti.qPochhammer (a / b * (q : ℂ)) (q : ℂ) k ≠ 0 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h.piPrefactor_denom_factors_ne_zero hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Nonvanishing of `piPrefactor` under `HypothesesH` for `k ≤ n`. -/
theorem HypothesesH.piPrefactor_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) : piPrefactor a b (q : ℂ) n k ≠ 0 := by
  rw [h.piPrefactor_eq_piPrefactorContinued hk]
  exact h.toBasisHypotheses.piPrefactorContinued_ne_zero hk

/-- Nonvanishing of the denominator of `bandD` under `HypothesesH` for `k ≤ n`. -/
theorem HypothesesH.bandD_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (1 - (a / b) * (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ) - 1)) *
      (1 - (a / b) * (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ))) ≠ 0 :=
  mul_ne_zero (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))
    (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))

/-- Nonvanishing of the denominator of `bandB` under `HypothesesH` for `k ≤ n`. -/
theorem HypothesesH.bandB_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ))) *
      (1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1)) ≠ 0 :=
  mul_ne_zero (one_sub_mul_zpow_ne_zero_of_ne h.hb_div_a (by omega) (by omega))
    (one_sub_mul_zpow_ne_zero_of_ne h.hb_div_a (by omega) (by omega))

/-- Interior nonvanishing of `bandD` for `1 ≤ k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.bandD_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk0 : 1 ≤ k) (hk : k ≤ n) : bandD a b c d (q : ℂ) n k ≠ 0 := by
  rw [bandD_def]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero h.ha h.hb)
    (zpow_ne_zero _ h.q_ne_zero)) ?_) (h.bandD_denom_ne_zero hk)
  have hkm1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  have hab_k : 1 - a / b * (q : ℂ) ^ k ≠ 0 := by
    rw [← zpow_natCast]
    exact one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero
    (one_sub_q_pow_ne_zero h.hq_pos h.hq_lt_one hk0) hab_k) ?_) ?_
  · rw [hkm1]; exact one_sub_mul_zpow_ne_zero_of_ne (lo := -((n : ℤ) - 1)) (hi := 0)
      (fun j _ _ ↦ by obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = -(t : ℤ) := ⟨(-j).toNat, by omega⟩
                      exact h.hac t (by omega)) (by omega) (by omega)
  · rw [hkm1]; exact one_sub_mul_zpow_ne_zero_of_ne (lo := -((n : ℤ) - 1)) (hi := 0)
      (fun j _ _ ↦ by obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = -(t : ℤ) := ⟨(-j).toNat, by omega⟩
                      exact h.had t (by omega)) (by omega) (by omega)

/-- Interior nonvanishing of `bandB` for `k < n` under `HypothesesH`. -/
theorem HypothesesH.bandB_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) : bandB a b c d (q : ℂ) n k ≠ 0 := by
  rw [bandB_eq_bandD_swap _ _ _ _ _ hk.le]
  exact h.symm_ab.bandD_ne_zero (by omega) (Nat.sub_le n k)

/-- Nonvanishing of the denominator of `gaugeRho` for `k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.gaugeRho_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (1 - (q : ℂ) ^ (k + 1)) * (1 - (a / b) * (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ))) *
      (1 - (a / b) * (q : ℂ) ^ (k + 1)) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (one_sub_q_pow_ne_zero h.hq_pos h.hq_lt_one (Nat.succ_pos k))
    (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))) ?_
  rw [← zpow_natCast]; exact one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)

/-- Nonvanishing of the numerator of `gaugeRho` for `k < n` under `HypothesesH`. -/
theorem HypothesesH.gaugeRho_num_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) :
    (q : ℂ)⁻¹ * ((1 - (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) *
      (1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) *
      (1 - (a / b) * (q : ℂ) ^ (2 * (k : ℤ) + 2 - (n : ℤ)))) ≠ 0 :=
  mul_ne_zero (inv_ne_zero h.q_ne_zero)
    (mul_ne_zero (mul_ne_zero (one_sub_q_zpow_ne_zero h.hq_pos h.hq_lt_one (by omega))
      (one_sub_mul_zpow_ne_zero_of_ne h.hb_div_a (by omega) (by omega)))
      (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)))

/-- Nonvanishing of `gaugeRho` for `k < n` under `HypothesesH`. -/
theorem HypothesesH.gaugeRho_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) : gaugeRho a b (q : ℂ) n k ≠ 0 :=
  div_ne_zero (h.gaugeRho_num_ne_zero hk) (h.gaugeRho_denom_ne_zero hk.le)

/-- Nonvanishing of `gaugeSeq` for `k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.gaugeSeq_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) : gaugeSeq a b (q : ℂ) n k ≠ 0 := by
  rw [gaugeSeq_def, Finset.prod_ne_zero_iff]
  intro j hj; exact h.gaugeRho_ne_zero (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)

private lemma gamma_delta_pow_eq {a b q : ℂ} (hq : q ≠ 0) (n m : ℕ) :
    connGamma q n * connDelta a b * q ^ m = (a / b) * q ^ ((m : ℤ) - (n : ℤ) - 1) := by
  rw [connGamma_def, connDelta_def, mul_comm (q ^ _), mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]
  congr 2; ring

/-- Nonvanishing of the denominator of `gaugedB` for `k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.gaugedB_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * k + 1)) *
      (1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * k + 2)) ≠ 0 := by
  rw [gamma_delta_pow_eq h.q_ne_zero, gamma_delta_pow_eq h.q_ne_zero]
  exact mul_ne_zero (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))
    (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))

/-- Nonvanishing of the denominator of `gaugedD` for `k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.gaugedD_denom_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * k)) *
      (1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * k + 1)) ≠ 0 := by
  rw [gamma_delta_pow_eq h.q_ne_zero, gamma_delta_pow_eq h.q_ne_zero]
  exact mul_ne_zero (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))
    (one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega))

/-- Injectivity of `m ↦ connEigenvalue a b c d (q : ℂ) m` on `{m | m ≤ n}` under `HypothesesH`. -/
theorem HypothesesH.injOn_connEigenvalue {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) :
    Set.InjOn (connEigenvalue a b c d (q : ℂ)) {m : ℕ | m ≤ n} := by
  intro m hm m' hm' heq
  by_contra hne
  have hqc := h.q_ne_zero
  have hm_le : m ≤ n := hm
  have hm'_le : m' ≤ n := hm'
  have hdiff : connEigenvalue a b c d (q : ℂ) m - connEigenvalue a b c d (q : ℂ) m' =
      ((q : ℂ) ^ (-(m : ℤ)) - (q : ℂ) ^ (-(m' : ℤ))) *
        (1 - a * b * c * d * (q : ℂ) ^ ((m : ℤ) + (m' : ℤ) - 1)) := by
    rw [connEigenvalue_def, connEigenvalue_def,
      show (q : ℂ) ^ ((m : ℤ) - 1) = ((q : ℂ) ^ (-(m : ℤ)))⁻¹ * (q : ℂ)⁻¹ by
        rw [← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hqc]; congr 1; ring,
      show (q : ℂ) ^ ((m' : ℤ) - 1) = ((q : ℂ) ^ (-(m' : ℤ)))⁻¹ * (q : ℂ)⁻¹ by
        rw [← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hqc]; congr 1; ring,
      show (q : ℂ) ^ ((m : ℤ) + (m' : ℤ) - 1) =
          ((q : ℂ) ^ (-(m : ℤ)))⁻¹ * ((q : ℂ) ^ (-(m' : ℤ)))⁻¹ * (q : ℂ)⁻¹ by
        rw [← zpow_neg, ← zpow_neg, ← zpow_neg_one]
        rw [← zpow_add₀ hqc, ← zpow_add₀ hqc]; congr 1; ring]
    field_simp [zpow_ne_zero _ hqc, hqc]; ring
  rw [heq, sub_self] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hpow | hprod
  · have hz : 1 - (q : ℂ) ^ ((m' : ℤ) - (m : ℤ)) = 0 := by
      have := congr_arg (· * (q : ℂ) ^ (m' : ℤ)) (sub_eq_zero.mp hpow)
      simp only [← zpow_add₀ hqc, neg_add_cancel, zpow_zero] at this
      rw [show -(m : ℤ) + (m' : ℤ) = (m' : ℤ) - (m : ℤ) by ring] at this
      exact sub_eq_zero.mpr this.symm
    exact one_sub_q_zpow_ne_zero h.hq_pos h.hq_lt_one (by omega) hz
  · apply h.habcd (m + m') (by omega) (by omega)
    have hmul := eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hprod).symm
    rw [← zpow_neg] at hmul; convert hmul using 2; push_cast; ring

/-! ### Rational Normal Forms and Appendix Propositions A.1--A.4 -/

private lemma bandD_eq_km {a b c d q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (n k : ℕ) :
    bandD a b c d q n k =
      let K := q ^ (k : ℤ); let M := q ^ ((n : ℤ) - (k : ℤ))
      a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * a - M * q * b)) := by
  dsimp only
  set K := q ^ (k : ℤ); set M := q ^ ((n : ℤ) - (k : ℤ))
  have hM : M ≠ 0 := zpow_ne_zero _ hq
  have hu : (b ^ 2 * M ^ 2 * q ^ 3)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hM))
      (pow_ne_zero 3 hq))
  have e1 : q ^ (2 * (k : ℤ) - 2 * (n : ℤ) - 1) = (M ^ 2 * q)⁻¹ := by
    dsimp only [M]
    rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_add_one₀ hq, ← zpow_neg]
    congr 1; omega
  have e2 : q ^ (2 * (k : ℤ) - (n : ℤ) - 1) = K * (M * q)⁻¹ := by
    dsimp only [K, M]
    rw [← zpow_add_one₀ hq, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; omega
  have e3 : q ^ (2 * (k : ℤ) - (n : ℤ)) = K * M⁻¹ := by
    dsimp only [K, M]
    rw [← zpow_neg, ← zpow_add₀ hq]
    congr 1; omega
  have ek : q ^ k = K := (zpow_natCast q k).symm
  rw [bandD_def, e1, zpow_sub_one₀ hq k, e2, e3, ek,
    show a / b * (M ^ 2 * q)⁻¹ *
        ((1 - K) * (1 - a / b * K) * (1 - a * c * (K * q⁻¹)) * (1 - a * d * (K * q⁻¹))) =
      (b ^ 2 * M ^ 2 * q ^ 3)⁻¹ *
        (a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q)) by
      field_simp [hb, hq, hM]; ring,
    show (1 - a / b * (K * (M * q)⁻¹)) * (1 - a / b * (K * M⁻¹)) =
      (b ^ 2 * M ^ 2 * q ^ 3)⁻¹ * (q ^ 2 * (K * a - M * b) * (K * a - M * q * b)) by
      field_simp [hb, hq, hM]; ring,
    mul_div_mul_left _ _ hu]

private lemma bandB_eq_km {a b c d q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n k : ℕ) :
    bandB a b c d q n k =
      let K := q ^ (k : ℤ); let M := q ^ ((n : ℤ) - (k : ℤ))
      b * (M - 1) * (M * b - a) * (M * b * c - q) * (M * b * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * q * a - M * b)) := by
  dsimp only
  set K := q ^ (k : ℤ); set M := q ^ ((n : ℤ) - (k : ℤ))
  have hK : K ≠ 0 := zpow_ne_zero _ hq
  have hu : (a ^ 2 * K ^ 2 * q ^ 3)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hK))
      (pow_ne_zero 3 hq))
  have e1 : q ^ (-2 * (k : ℤ) - 1) = (K ^ 2 * q)⁻¹ := by
    dsimp only [K]
    rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_add_one₀ hq, ← zpow_neg]
    congr 1; omega
  have e2 : q ^ ((n : ℤ) - 2 * (k : ℤ)) = M * K⁻¹ := by
    dsimp only [K, M]
    rw [← zpow_neg, ← zpow_add₀ hq]
    congr 1; omega
  have e3 : q ^ ((n : ℤ) - 2 * (k : ℤ) - 1) = M * (K * q)⁻¹ := by
    dsimp only [K, M]
    rw [← zpow_add_one₀ hq, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; omega
  rw [bandB_def, e1, zpow_sub_one₀ hq ((n : ℤ) - (k : ℤ)), e2, e3,
    show b / a * (K ^ 2 * q)⁻¹ *
        ((1 - M) * (1 - b / a * M) * (1 - b * c * (M * q⁻¹)) * (1 - b * d * (M * q⁻¹))) =
      (a ^ 2 * K ^ 2 * q ^ 3)⁻¹ *
        (b * (M - 1) * (M * b - a) * (M * b * c - q) * (M * b * d - q)) by
      field_simp [ha, hq, hK]; ring,
    show (1 - b / a * (M * K⁻¹)) * (1 - b / a * (M * (K * q)⁻¹)) =
      (a ^ 2 * K ^ 2 * q ^ 3)⁻¹ * (q ^ 2 * (K * a - M * b) * (K * q * a - M * b)) by
      field_simp [ha, hq, hK],
    mul_div_mul_left _ _ hu]

private lemma gaugedB_eq_km {a b c d q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (n k : ℕ) :
    gaugedB a b c d q n k =
      let K := q ^ (k : ℤ); let M := q ^ ((n : ℤ) - (k : ℤ))
      b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
        ((K * a - M * b) * (K * q * a - M * b)) := by
  dsimp only
  set K := q ^ (k : ℤ); set M := q ^ ((n : ℤ) - (k : ℤ))
  have hM : M ≠ 0 := zpow_ne_zero _ hq
  have hu : (b ^ 2 * M ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hM))
  have ek1 : q ^ (k + 1) = K * q := by
    dsimp only [K]; rw [pow_succ, ← zpow_natCast]
  have em1 : q ^ (-(n : ℤ) - 1) * (K * q) = M⁻¹ := by
    dsimp only [K, M]; rw [← zpow_add_one₀ hq, ← zpow_add₀ hq, ← zpow_neg]; congr 1; omega
  have em2 : q ^ (-(n : ℤ) - 1) * (a / b) * (K * q) = a / b * M⁻¹ := by
    rw [mul_right_comm, em1, mul_comm]
  have em3 : q ^ (-(n : ℤ) - 1) * (a / b) * q ^ (2 * k + 1) = a / b * K * M⁻¹ := by
    have hpow : q ^ (-(n : ℤ) - 1) * q ^ (2 * k + 1) = K * M⁻¹ := by
      dsimp only [K, M]
      rw [← zpow_natCast q (2 * k + 1), ← zpow_add₀ hq, ← zpow_neg, ← zpow_add₀ hq]
      congr 1; omega
    linear_combination (a / b) * hpow
  have em4 : q ^ (-(n : ℤ) - 1) * (a / b) * q ^ (2 * k + 2) = a / b * K * q * M⁻¹ := by
    have hpow : q ^ (-(n : ℤ) - 1) * q ^ (2 * k + 2) = K * q * M⁻¹ := by
      dsimp only [K, M]
      rw [← zpow_natCast q (2 * k + 2), ← zpow_add₀ hq, ← zpow_neg, ← zpow_add_one₀ hq,
        ← zpow_add₀ hq]
      congr 1; omega
    linear_combination (a / b) * hpow
  rw [gaugedB_def, connAlpha_def, connBeta_def, connGamma_def, connDelta_def,
    em3, em4, ek1, em1, em2,
    show (1 - a * d / q * (K * q)) * (1 - b * c / q * (a / b) * (K * q)) * (1 - M⁻¹) *
        (1 - a / b * M⁻¹) =
      (b ^ 2 * M ^ 2)⁻¹ *
        (b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1)) by
      field_simp [hb, hq, hM]; ring,
    show (1 - a / b * K * M⁻¹) * (1 - a / b * K * q * M⁻¹) =
      (b ^ 2 * M ^ 2)⁻¹ * ((K * a - M * b) * (K * q * a - M * b)) by
      field_simp [hb, hM]; ring,
    mul_div_mul_left _ _ hu]

private lemma gaugedD_eq_km {a b c d q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (n k : ℕ) :
    gaugedD a b c d q n k =
      let K := q ^ (k : ℤ); let M := q ^ ((n : ℤ) - (k : ℤ))
      a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) /
        ((K * a - M * b) * (K * a - M * q * b)) := by
  dsimp only
  set K := q ^ (k : ℤ); set M := q ^ ((n : ℤ) - (k : ℤ))
  have hM : M ≠ 0 := zpow_ne_zero _ hq
  have hu : (b ^ 2 * M ^ 2 * q)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hM)) hq)
  have ek : q ^ k = K := (zpow_natCast q k).symm
  have em1 : q ^ (-(n : ℤ) - 1) * K = (M * q)⁻¹ := by
    dsimp only [K, M]; rw [← zpow_add₀ hq, ← zpow_add_one₀ hq, ← zpow_neg]; congr 1; omega
  have em2 : q ^ (-(n : ℤ) - 1) * (a / b) * K = a / b * (M * q)⁻¹ := by
    rw [mul_right_comm, em1, mul_comm]
  have em3 : q ^ (-(n : ℤ) - 1) * (a / b) * q ^ (2 * k) = a / b * K * (M * q)⁻¹ := by
    have hpow : q ^ (-(n : ℤ) - 1) * q ^ (2 * k) = K * (M * q)⁻¹ := by
      dsimp only [K, M]
      rw [← zpow_natCast q (2 * k), ← zpow_add₀ hq, ← zpow_add_one₀ hq, ← zpow_neg, ← zpow_add₀ hq]
      congr 1; omega
    linear_combination (a / b) * hpow
  have em4 : q ^ (-(n : ℤ) - 1) * (a / b) * q ^ (2 * k + 1) = a / b * K * M⁻¹ := by
    have hpow : q ^ (-(n : ℤ) - 1) * q ^ (2 * k + 1) = K * M⁻¹ := by
      dsimp only [K, M]
      rw [← zpow_natCast q (2 * k + 1), ← zpow_add₀ hq, ← zpow_neg, ← zpow_add₀ hq]
      congr 1; omega
    linear_combination (a / b) * hpow
  rw [gaugedD_def, connAlpha_def, connBeta_def, connGamma_def, connDelta_def,
    em3, em4, ek, em1, em2,
    show q * ((1 - K) * (1 - a / b * K) * (b * c / q - (M * q)⁻¹) *
        (a * d / q - a / b * (M * q)⁻¹)) =
      (b ^ 2 * M ^ 2 * q)⁻¹ *
        (a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1)) by
      field_simp [hb, hq, hM]; ring,
    show (1 - a / b * K * (M * q)⁻¹) * (1 - a / b * K * M⁻¹) =
      (b ^ 2 * M ^ 2 * q)⁻¹ * ((K * a - M * b) * (K * a - M * q * b)) by
      field_simp [hb, hq, hM]; ring,
    mul_div_mul_left _ _ hu]

private lemma ka_sub_mb_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (q : ℂ) ^ (k : ℤ) * a - (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * b ≠ 0 := by
  intro heq; apply h.ha_div_b ((n : ℤ) - 2 * (k : ℤ)) (by omega) (by omega)
  rw [div_eq_iff h.hb, show (n : ℤ) - 2 * (k : ℤ) = ((n : ℤ) - (k : ℤ)) - (k : ℤ) by omega,
    zpow_sub₀ h.q_ne_zero, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ h.q_ne_zero)]
  linear_combination heq

private lemma kqa_sub_mb_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (q : ℂ) ^ (k : ℤ) * (q : ℂ) * a - (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * b ≠ 0 := by
  intro heq; apply h.ha_div_b ((n : ℤ) - 2 * (k : ℤ) - 1) (by omega) (by omega)
  have h1 : a * (q : ℂ) ^ ((k : ℤ) + 1) = b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) := by
    rw [zpow_add_one₀ h.q_ne_zero]; linear_combination heq
  rw [div_eq_iff h.hb,
    show (n : ℤ) - 2 * (k : ℤ) - 1 = ((n : ℤ) - (k : ℤ)) - ((k : ℤ) + 1) by omega,
    zpow_sub₀ h.q_ne_zero, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ h.q_ne_zero)]
  linear_combination h1

private lemma ka_sub_mqb_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (q : ℂ) ^ (k : ℤ) * a - (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * (q : ℂ) * b ≠ 0 := by
  intro heq; apply h.ha_div_b ((n : ℤ) - 2 * (k : ℤ) + 1) (by omega) (by omega)
  have h1 : a * (q : ℂ) ^ (k : ℤ) = b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) + 1) := by
    rw [zpow_add_one₀ h.q_ne_zero]; linear_combination heq
  rw [div_eq_iff h.hb,
    show (n : ℤ) - 2 * (k : ℤ) + 1 = ((n : ℤ) - (k : ℤ) + 1) - (k : ℤ) by omega,
    zpow_sub₀ h.q_ne_zero, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ h.q_ne_zero)]
  linear_combination h1

private lemma prop_BD_gaugedB_alg {a b c d q K M : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (hM : M ≠ 0) (hd1 : K * a - M * b ≠ 0) (hd2 : K * q * a - M * b ≠ 0)
    (hd3 : K * q * a - M * q⁻¹ * b ≠ 0) (hr1 : 1 - K * q ≠ 0)
    (hr2 : 1 - a / b * (K * M⁻¹) ≠ 0) (hr3 : 1 - a / b * (K * q) ≠ 0) :
    (a * (K * q - 1) * (K * q * a - b) * (K * q * a * c - q) * (K * q * a * d - q) /
        (q ^ 2 * (K * q * a - M * q⁻¹ * b) * (K * q * a - M * q⁻¹ * q * b))) *
      (q⁻¹ * ((1 - M) * (1 - b / a * M) * (1 - a / b * (K * q ^ 2 * M⁻¹))) /
        ((1 - K * q) * (1 - a / b * (K * M⁻¹)) * (1 - a / b * (K * q)))) =
      b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
        ((K * a - M * b) * (K * q * a - M * b)) := by
  have hd4 : K * q * a - M * q⁻¹ * q * b ≠ 0 := by
    rwa [mul_assoc _ q⁻¹ q, inv_mul_cancel₀ hq, mul_one]
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd3) hd4)
      (mul_ne_zero (mul_ne_zero hr1 hr2) hr3)) (mul_ne_zero hd1 hd2)]
  field_simp [ha, hb, hq, hM]; ring

/-- Gauged forward coefficient identity $\mathfrak{d}_{k+1} \rho_k = B(k)$ for `k < n`. -/
theorem prop_BD_gaugedB {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) :
    bandD a b c d (q : ℂ) n (k + 1) * gaugeRho a b (q : ℂ) n k = gaugedB a b c d (q : ℂ) n k := by
  have hqc := h.q_ne_zero
  rw [bandD_eq_km h.hb hqc n (k + 1), gaugedB_eq_km h.hb hqc n k, gaugeRho_def]
  have eK : (q : ℂ) ^ ((k + 1 : ℕ) : ℤ) = (q : ℂ) ^ (k : ℤ) * (q : ℂ) := by
    rw [Nat.cast_succ, zpow_add_one₀ hqc]
  have eM : (q : ℂ) ^ ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) =
      (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * (q : ℂ)⁻¹ := by
    rw [Nat.cast_succ, show (n : ℤ) - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) - 1 by ring,
      zpow_sub_one₀ hqc]
  have e1 : (q : ℂ) ^ (2 * (k : ℤ) + 2 - (n : ℤ)) =
      (q : ℂ) ^ (k : ℤ) * (q : ℂ) ^ 2 * ((q : ℂ) ^ ((n : ℤ) - (k : ℤ)))⁻¹ := by
    rw [← zpow_natCast (q : ℂ) 2, ← zpow_neg, ← zpow_add₀ hqc, ← zpow_add₀ hqc]
    congr 1; ring
  have e2 : (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ)) =
      (q : ℂ) ^ (k : ℤ) * ((q : ℂ) ^ ((n : ℤ) - (k : ℤ)))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hqc]; congr 1; ring
  have e3 : (q : ℂ) ^ (k + 1) = (q : ℂ) ^ (k : ℤ) * (q : ℂ) := by rw [pow_succ, zpow_natCast]
  have hd3 := ka_sub_mb_ne_zero h hk
  rw [eK, eM] at hd3
  have hden := h.gaugeRho_denom_ne_zero hk.le
  rw [e2, e3] at hden
  rw [eK, eM, e1, e2, e3]
  exact prop_BD_gaugedB_alg h.ha h.hb hqc (zpow_ne_zero _ hqc) (ka_sub_mb_ne_zero h hk.le)
    (kqa_sub_mb_ne_zero h hk.le) hd3 (left_ne_zero_of_mul (left_ne_zero_of_mul hden))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hden)) (right_ne_zero_of_mul hden)

private lemma prop_BD_gaugedD_alg {a b c d q K M : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (hM : M ≠ 0) (hd1 : K * a - M * b ≠ 0) (hd2 : K * a - M * q * b ≠ 0)
    (hd3 : K * q⁻¹ * a - M * q * b ≠ 0) (hd4 : K * q⁻¹ * q * a - M * q * b ≠ 0)
    (hr1 : 1 - K ≠ 0) (hr2 : 1 - a / b * (K * (M * q ^ 2)⁻¹) ≠ 0) (hr3 : 1 - a / b * K ≠ 0) :
    b * (M * q - 1) * (M * q * b - a) * (M * q * b * c - q) * (M * q * b * d - q) /
        (q ^ 2 * (K * q⁻¹ * a - M * q * b) * (K * q⁻¹ * q * a - M * q * b)) =
      (a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) /
        ((K * a - M * b) * (K * a - M * q * b))) *
      (q⁻¹ * ((1 - M * q) * (1 - b / a * (M * q)) * (1 - a / b * (K * M⁻¹))) /
        ((1 - K) * (1 - a / b * (K * (M * q ^ 2)⁻¹)) * (1 - a / b * K))) := by
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd3) hd4)
    (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero (mul_ne_zero hr1 hr2) hr3))]
  field_simp [ha, hb, hq, hM]; ring

/-- Gauged backward coefficient identity $\mathfrak{b}_{k-1} / \rho_{k-1} = D(k)$ for `1 ≤ k ≤ n`.
-/
theorem prop_BD_gaugedD {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk0 : 1 ≤ k) (hk : k ≤ n) :
    bandB a b c d (q : ℂ) n (k - 1) / gaugeRho a b (q : ℂ) n (k - 1) =
      gaugedD a b c d (q : ℂ) n k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < n := by omega
  simp only [Nat.add_sub_cancel]
  rw [div_eq_iff (h.gaugeRho_ne_zero hj)]
  have hqc := h.q_ne_zero
  rw [bandB_eq_km h.ha hqc n j, gaugedD_eq_km h.hb hqc n (j + 1), gaugeRho_def]
  have eK : (q : ℂ) ^ (j : ℤ) = (q : ℂ) ^ ((j + 1 : ℕ) : ℤ) * (q : ℂ)⁻¹ := by
    rw [Nat.cast_succ, zpow_add_one₀ hqc, mul_assoc, mul_inv_cancel₀ hqc, mul_one]
  have eM : (q : ℂ) ^ ((n : ℤ) - (j : ℤ)) =
      (q : ℂ) ^ ((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * (q : ℂ) := by
    rw [Nat.cast_succ, show (n : ℤ) - (j : ℤ) = ((n : ℤ) - ((j : ℤ) + 1)) + 1 by ring,
      zpow_add_one₀ hqc]
  have e1 : (q : ℂ) ^ (2 * (j : ℤ) + 2 - (n : ℤ)) =
      (q : ℂ) ^ ((j + 1 : ℕ) : ℤ) * ((q : ℂ) ^ ((n : ℤ) - ((j + 1 : ℕ) : ℤ)))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hqc]; congr 1; omega
  have e2 : (q : ℂ) ^ (2 * (j : ℤ) - (n : ℤ)) =
      (q : ℂ) ^ ((j + 1 : ℕ) : ℤ) *
        ((q : ℂ) ^ ((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * (q : ℂ) ^ 2)⁻¹ := by
    rw [← zpow_natCast (q : ℂ) 2, ← zpow_add₀ hqc, ← zpow_neg, ← zpow_add₀ hqc]
    congr 1; omega
  have e3 : (q : ℂ) ^ (j + 1) = (q : ℂ) ^ ((j + 1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
  have hj1 := ka_sub_mb_ne_zero h hj.le
  have hj2 := kqa_sub_mb_ne_zero h hj.le
  rw [eK, eM] at hj1 hj2
  have hden := h.gaugeRho_denom_ne_zero hj.le
  rw [e2, e3] at hden
  rw [eK, eM, e1, e2, e3]
  exact prop_BD_gaugedD_alg h.ha h.hb hqc (zpow_ne_zero _ hqc)
    (ka_sub_mb_ne_zero h hk) (ka_sub_mqb_ne_zero h hk) hj1 hj2
    (left_ne_zero_of_mul (left_ne_zero_of_mul hden))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hden)) (right_ne_zero_of_mul hden)

/-- Nonvanishing of `gaugedB` for `k < n` under `HypothesesH`. -/
theorem HypothesesH.gaugedB_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) : gaugedB a b c d (q : ℂ) n k ≠ 0 := by
  rw [← prop_BD_gaugedB h hk]
  exact mul_ne_zero (h.bandD_ne_zero (Nat.succ_pos k) hk) (h.gaugeRho_ne_zero hk)

/-- Nonvanishing of `gaugedD` for `1 ≤ k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.gaugedD_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk0 : 1 ≤ k) (hk : k ≤ n) : gaugedD a b c d (q : ℂ) n k ≠ 0 := by
  rw [← prop_BD_gaugedD h hk0 hk]
  exact div_ne_zero (h.bandB_ne_zero (by omega)) (h.gaugeRho_ne_zero (by omega))

private lemma prop_diag_alg {a b c d q K M : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (hK : K ≠ 0) (hM : M ≠ 0) (hd0 : K * a - M * b ≠ 0) (hd1 : K * q * a - M * b ≠ 0)
    (hd2 : K * a - M * q * b ≠ 0) :
    (b * (M - 1) * (M * b - a) * (M * b * c - q) * (M * b * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * q * a - M * b))) * (a / b * K * q * M⁻¹) +
      (a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * a - M * q * b))) * (b / a * M * q * K⁻¹) -
      (K * M - 1) * (K * M * a * b * c * d - q) / (K * M * q) =
      b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
          ((K * a - M * b) * (K * q * a - M * b)) +
        a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) /
          ((K * a - M * b) * (K * a - M * q * b)) := by
  have h1 : (b * (M - 1) * (M * b - a) * (M * b * c - q) * (M * b * d - q) /
      (q ^ 2 * (K * a - M * b) * (K * q * a - M * b))) * (a / b * K * q * M⁻¹) -
      b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
        ((K * a - M * b) * (K * q * a - M * b)) =
      -(M - 1) * (a - M * b) * (q - K * M * a * b * c * d) / (M * q * (K * a - M * b)) := by
    rw [div_mul_eq_mul_div,
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd1)
        (mul_ne_zero hd0 hd1),
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd1) (mul_ne_zero hd0 hd1))
        (mul_ne_zero (mul_ne_zero hM hq) hd0)]
    field_simp [hb, hM]; ring
  have h2 : (a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
      (q ^ 2 * (K * a - M * b) * (K * a - M * q * b))) * (b / a * M * q * K⁻¹) -
      a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) /
        ((K * a - M * b) * (K * a - M * q * b)) =
      -(K - 1) * (K * a - b) * (q - K * M * a * b * c * d) / (K * q * (K * a - M * b)) := by
    rw [div_mul_eq_mul_div,
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd2)
        (mul_ne_zero hd0 hd2),
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd2) (mul_ne_zero hd0 hd2))
        (mul_ne_zero (mul_ne_zero hK hq) hd0)]
    field_simp [ha, hK]; ring
  have h3 : -(M - 1) * (a - M * b) * (q - K * M * a * b * c * d) / (M * q * (K * a - M * b)) +
      -(K - 1) * (K * a - b) * (q - K * M * a * b * c * d) / (K * q * (K * a - M * b)) -
      (K * M - 1) * (K * M * a * b * c * d - q) / (K * M * q) = 0 := by
    rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero hM hq) hd0)
        (mul_ne_zero (mul_ne_zero hK hq) hd0),
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hM hq) hd0)
        (mul_ne_zero (mul_ne_zero hK hq) hd0)) (mul_ne_zero (mul_ne_zero hK hM) hq),
      div_eq_zero_iff]
    left; ring
  linear_combination h1 + h2 + h3

/-- Diagonal identity $\mathfrak{a}_k = -(B(k) + D(k))$ for `0 ≤ k ≤ n` under `HypothesesH`. -/
theorem prop_diag {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    bandA a b c d (q : ℂ) n k = -(gaugedB a b c d (q : ℂ) n k + gaugedD a b c d (q : ℂ) n k) := by
  have hqc := h.q_ne_zero
  rw [bandA_def, neg_inj, bandB_eq_km h.ha hqc n k, bandD_eq_km h.hb hqc n k,
    gaugedB_eq_km h.hb hqc n k, gaugedD_eq_km h.hb hqc n k,
    show step1TPlusInf a b (q : ℂ) n k = a / b * (q : ℂ) ^ (k : ℤ) * (q : ℂ) *
        ((q : ℂ) ^ ((n : ℤ) - (k : ℤ)))⁻¹ by
      rw [step1TPlusInf_def, mul_assoc (a / b) ((q : ℂ) ^ (k : ℤ)) (q : ℂ),
        mul_assoc (a / b) _ _]
      congr 1
      rw [← zpow_add_one₀ hqc, ← zpow_neg, ← zpow_add₀ hqc]
      congr 1; omega,
    show step1TMinusInf a b (q : ℂ) n k = b / a * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * (q : ℂ) *
        ((q : ℂ) ^ (k : ℤ))⁻¹ by
      rw [step1TMinusInf_def, mul_assoc (b / a) ((q : ℂ) ^ ((n : ℤ) - (k : ℤ))) (q : ℂ),
        mul_assoc (b / a) _ _]
      congr 1
      rw [← zpow_add_one₀ hqc, ← zpow_neg, ← zpow_add₀ hqc]
      congr 1; omega,
    show step1HInf a b c d (q : ℂ) n =
        ((q : ℂ) ^ (k : ℤ) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) - 1) *
          ((q : ℂ) ^ (k : ℤ) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * a * b * c * d - (q : ℂ)) /
          ((q : ℂ) ^ (k : ℤ) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * (q : ℂ)) by
      have hKM : (q : ℂ) ^ (k : ℤ) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) = (q : ℂ) ^ n := by
        rw [← zpow_add₀ hqc, add_sub_cancel, zpow_natCast]
      rw [step1HInf_def, hKM,
        show (q : ℂ) ^ (-(n : ℤ)) = ((q : ℂ) ^ n)⁻¹ by rw [zpow_neg, zpow_natCast]]
      field_simp [pow_ne_zero n hqc, hqc]; ring]
  exact prop_diag_alg h.ha h.hb hqc (zpow_ne_zero _ hqc) (zpow_ne_zero _ hqc)
    (ka_sub_mb_ne_zero h hk) (kqa_sub_mb_ne_zero h hk) (ka_sub_mqb_ne_zero h hk)

/-- Rational coefficient $A(z)$ of the Askey--Wilson divided-difference operator. -/
noncomputable def step1A (a b c d q z : ℂ) : ℂ :=
  ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)) / ((1 - z ^ 2) * (1 - q * z ^ 2))

/-- Explicit formula for `step1A`. -/
theorem step1A_def (a b c d q z : ℂ) :
    step1A a b c d q z =
      ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)) /
        ((1 - z ^ 2) * (1 - q * z ^ 2)) := by
  rfl

/-- Shifted quotient $R(z) = \Phi_k(qz) / \Phi_k(z)$. -/
noncomputable def step1R (a b q : ℂ) (n k : ℕ) (z : ℂ) : ℂ :=
  ((1 - a * q ^ (k : ℤ) * z) * (1 - (a / q) * z⁻¹) *
    (1 - b * q ^ ((n : ℤ) - (k : ℤ)) * z) * (1 - (b / q) * z⁻¹)) /
    ((1 - a * z) * (1 - a * q ^ ((k : ℤ) - 1) * z⁻¹) *
      (1 - b * z) * (1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) * z⁻¹))

/-- Explicit formula for `step1R`. -/
theorem step1R_def (a b q : ℂ) (n k : ℕ) (z : ℂ) :
    step1R a b q n k z =
      ((1 - a * q ^ (k : ℤ) * z) * (1 - (a / q) * z⁻¹) *
        (1 - b * q ^ ((n : ℤ) - (k : ℤ)) * z) * (1 - (b / q) * z⁻¹)) /
        ((1 - a * z) * (1 - a * q ^ ((k : ℤ) - 1) * z⁻¹) *
          (1 - b * z) * (1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) * z⁻¹)) := by
  rfl

/-- Half-term $G(z) = A(z)(R(z) - 1)$. -/
noncomputable def step1G (a b c d q : ℂ) (n k : ℕ) (z : ℂ) : ℂ :=
  step1A a b c d q z * (step1R a b q n k z - 1)

/-- Explicit formula for `step1G`. -/
theorem step1G_def (a b c d q : ℂ) (n k : ℕ) (z : ℂ) :
    step1G a b c d q n k z = step1A a b c d q z * (step1R a b q n k z - 1) := by
  rfl

/-- Symmetric divided-difference quotient $H(z) = G(z) + G(z^{-1})$. -/
noncomputable def step1H (a b c d q : ℂ) (n k : ℕ) (z : ℂ) : ℂ :=
  step1G a b c d q n k z + step1G a b c d q n k z⁻¹

/-- Explicit formula for `step1H`. -/
theorem step1H_def (a b c d q : ℂ) (n k : ℕ) (z : ℂ) :
    step1H a b c d q n k z = step1G a b c d q n k z + step1G a b c d q n k z⁻¹ := by
  rfl

/-- Upper neighbor quotient $T_+(z) = \Phi_{k+1}(z) / \Phi_k(z)$. -/
noncomputable def step1TPlus (a b q : ℂ) (n k : ℕ) (z : ℂ) : ℂ :=
  ((1 - a * q ^ (k : ℤ) * z) * (1 - a * q ^ (k : ℤ) / z)) /
    ((1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) * z) * (1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) / z))

/-- Explicit formula for `step1TPlus`. -/
theorem step1TPlus_def (a b q : ℂ) (n k : ℕ) (z : ℂ) :
    step1TPlus a b q n k z =
      ((1 - a * q ^ (k : ℤ) * z) * (1 - a * q ^ (k : ℤ) / z)) /
        ((1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) * z) *
          (1 - b * q ^ ((n : ℤ) - (k : ℤ) - 1) / z)) := by
  rfl

/-- Lower neighbor quotient $T_-(z) = \Phi_{k-1}(z) / \Phi_k(z)$. -/
noncomputable def step1TMinus (a b q : ℂ) (n k : ℕ) (z : ℂ) : ℂ :=
  ((1 - b * q ^ ((n : ℤ) - (k : ℤ)) * z) * (1 - b * q ^ ((n : ℤ) - (k : ℤ)) / z)) /
    ((1 - a * q ^ ((k : ℤ) - 1) * z) * (1 - a * q ^ ((k : ℤ) - 1) / z))

/-- Explicit formula for `step1TMinus`. -/
theorem step1TMinus_def (a b q : ℂ) (n k : ℕ) (z : ℂ) :
    step1TMinus a b q n k z =
      ((1 - b * q ^ ((n : ℤ) - (k : ℤ)) * z) * (1 - b * q ^ ((n : ℤ) - (k : ℤ)) / z)) /
        ((1 - a * q ^ ((k : ℤ) - 1) * z) * (1 - a * q ^ ((k : ℤ) - 1) / z)) := by
  rfl

/-- Symmetry $T_+(z; a, b, k) = T_-(z; b, a, n - k)$ for `k ≤ n`. -/
theorem step1TPlus_eq_step1TMinus_swap (a b q : ℂ) {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    step1TPlus a b q n k z = step1TMinus b a q n (n - k) z := by
  rw [step1TPlus_def, step1TMinus_def, Int.ofNat_sub hk]
  rw [show (n : ℤ) - ((n : ℤ) - (k : ℤ)) = (k : ℤ) by ring]

private lemma prop_residues_bandD_alg {a b c d q K M : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hK : K ≠ 0)
    (hd0 : K * a - M * b ≠ 0) (hd2 : K * a - M * q * b ≠ 0)
    (hc1 : 1 - (a * K * q⁻¹) ^ 2 ≠ 0) (hc2 : 1 - q * (a * K * q⁻¹) ^ 2 ≠ 0)
    (hc3 : 1 - a * (a * K * q⁻¹) ≠ 0) (hc4 : 1 - b * (a * K * q⁻¹) ≠ 0)
    (hc5 : 1 - b * M * (a * K * q⁻¹) ≠ 0) (hc6 : 1 - b * M * (a * K * q⁻¹)⁻¹ ≠ 0)
    (hc7 : 1 - b * (M * q⁻¹) * (a * K * q⁻¹)⁻¹ ≠ 0) :
    ((1 - a * (a * K * q⁻¹)) * (1 - b * (a * K * q⁻¹)) * (1 - c * (a * K * q⁻¹)) *
        (1 - d * (a * K * q⁻¹))) /
        ((1 - (a * K * q⁻¹) ^ 2) * (1 - q * (a * K * q⁻¹) ^ 2)) *
      (((1 - a * K * (a * K * q⁻¹)) * (1 - a / q * (a * K * q⁻¹)⁻¹) *
        (1 - b * M * (a * K * q⁻¹)) * (1 - b / q * (a * K * q⁻¹)⁻¹)) /
        ((1 - a * (a * K * q⁻¹)) * (1 - b * (a * K * q⁻¹)) *
          (1 - b * (M * q⁻¹) * (a * K * q⁻¹)⁻¹))) *
      ((1 - a * (K * q⁻¹) * (a * K * q⁻¹)) /
        ((1 - b * M * (a * K * q⁻¹)) * (1 - b * M * (a * K * q⁻¹)⁻¹))) =
      a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * a - M * q * b)) := by
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) (mul_ne_zero (mul_ne_zero hc3 hc4) hc7))
      (mul_ne_zero hc5 hc6))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd2)]
  field_simp [ha, hq, hK]; ring

/-- Residue-quotient evaluation at $z_0 = a q^{k-1}$ to $\mathfrak{d}_k$ (Proposition A.1). -/
theorem prop_residues_bandD {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n)
    (hz2 : (a * (q : ℂ) ^ ((k : ℤ) - 1)) ^ 2 ≠ 1)
    (hqz2 : (q : ℂ) * (a * (q : ℂ) ^ ((k : ℤ) - 1)) ^ 2 ≠ 1)
    (haz : a * (a * (q : ℂ) ^ ((k : ℤ) - 1)) ≠ 1)
    (hbz : b * (a * (q : ℂ) ^ ((k : ℤ) - 1)) ≠ 1)
    (hbmz : b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * (a * (q : ℂ) ^ ((k : ℤ) - 1)) ≠ 1) :
    let z₀ := a * (q : ℂ) ^ ((k : ℤ) - 1)
    step1A a b c d (q : ℂ) z₀ *
      (((1 - a * (q : ℂ) ^ (k : ℤ) * z₀) * (1 - (a / (q : ℂ)) * z₀⁻¹) *
        (1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * z₀) * (1 - (b / (q : ℂ)) * z₀⁻¹)) /
        ((1 - a * z₀) * (1 - b * z₀) *
          (1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) * z₀⁻¹))) *
      ((1 - a * (q : ℂ) ^ ((k : ℤ) - 1) * z₀) /
        ((1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * z₀) *
          (1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * z₀⁻¹))) =
      bandD a b c d (q : ℂ) n k := by
  intro z₀
  have hqc := h.q_ne_zero
  set K := (q : ℂ) ^ (k : ℤ)
  set M := (q : ℂ) ^ ((n : ℤ) - (k : ℤ))
  have hK : K ≠ 0 := zpow_ne_zero _ hqc
  have hd0 : K * a - M * b ≠ 0 := ka_sub_mb_ne_zero h hk
  have hd2 : K * a - M * (q : ℂ) * b ≠ 0 := ka_sub_mqb_ne_zero h hk
  have ez : z₀ = a * K * (q : ℂ)⁻¹ := by
    dsimp only [z₀, K]; rw [zpow_sub_one₀ hqc k, mul_assoc]
  have hc1 : 1 - (a * K * (q : ℂ)⁻¹) ^ 2 ≠ 0 := by rw [← ez]; exact sub_ne_zero.mpr hz2.symm
  have hc2 : 1 - (q : ℂ) * (a * K * (q : ℂ)⁻¹) ^ 2 ≠ 0 := by
    rw [← ez]; exact sub_ne_zero.mpr hqz2.symm
  have hc3 : 1 - a * (a * K * (q : ℂ)⁻¹) ≠ 0 := by rw [← ez]; exact sub_ne_zero.mpr haz.symm
  have hc4 : 1 - b * (a * K * (q : ℂ)⁻¹) ≠ 0 := by rw [← ez]; exact sub_ne_zero.mpr hbz.symm
  have hc5 : 1 - b * M * (a * K * (q : ℂ)⁻¹) ≠ 0 := by rw [← ez]; exact sub_ne_zero.mpr hbmz.symm
  have hc6 : 1 - b * M * (a * K * (q : ℂ)⁻¹)⁻¹ ≠ 0 := by
    intro heq; apply hd2
    have hmul := congr_arg (· * (a * K)) heq
    field_simp [h.ha, hK, hqc] at hmul; linear_combination hmul
  have hc7 : 1 - b * (M * (q : ℂ)⁻¹) * (a * K * (q : ℂ)⁻¹)⁻¹ ≠ 0 := by
    intro heq; apply hd0
    have hmul := congr_arg (· * (a * K)) heq
    field_simp [h.ha, hK, hqc] at hmul; linear_combination hmul
  have hk1 : (q : ℂ) ^ ((k : ℤ) - 1) = K * (q : ℂ)⁻¹ := zpow_sub_one₀ hqc k
  have hm1 : (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) = M * (q : ℂ)⁻¹ :=
    zpow_sub_one₀ hqc ((n : ℤ) - (k : ℤ))
  rw [step1A_def, bandD_eq_km h.hb hqc n k, ez, hk1, hm1]
  exact prop_residues_bandD_alg h.ha hqc hK hd0 hd2 hc1 hc2 hc3 hc4 hc5 hc6 hc7

/-- Residue-quotient evaluation at $w_0 = b q^{n-k-1}$ to $\mathfrak{b}_k$ (Proposition A.1). -/
theorem prop_residues_bandB {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n)
    (hz2 : (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) ^ 2 ≠ 1)
    (hqz2 : (q : ℂ) * (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) ^ 2 ≠ 1)
    (hbz : b * (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) ≠ 1)
    (haz : a * (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) ≠ 1)
    (hakz : a * (q : ℂ) ^ (k : ℤ) * (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) ≠ 1) :
    let w₀ := b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)
    step1A a b c d (q : ℂ) w₀ *
      (((1 - a * (q : ℂ) ^ (k : ℤ) * w₀) * (1 - (a / (q : ℂ)) * w₀⁻¹) *
        (1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) * w₀) * (1 - (b / (q : ℂ)) * w₀⁻¹)) /
        ((1 - a * w₀) * (1 - b * w₀) * (1 - a * (q : ℂ) ^ ((k : ℤ) - 1) * w₀⁻¹))) *
      ((1 - b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) * w₀) /
        ((1 - a * (q : ℂ) ^ (k : ℤ) * w₀) * (1 - a * (q : ℂ) ^ (k : ℤ) * w₀⁻¹))) =
      bandB a b c d (q : ℂ) n k := by
  have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hk
  have hsub2 : (n : ℤ) - ((n : ℤ) - (k : ℤ)) = (k : ℤ) := by omega
  have hd := prop_residues_bandD h.symm_ab (Nat.sub_le n k)
    (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub, hsub2])
  dsimp only at hd ⊢
  rw [bandB_eq_bandD_swap _ _ _ _ _ hk, ← hd, hsub, hsub2]
  simp only [step1A_def]; ring

private noncomputable def step1QG (a b q K M z : ℂ) : ℂ :=
  a * b * (1 - K * M) * (1 + q * z ^ 2) +
    z * (a * b * (a * (K * M - K) + b * (K * M - M)) + q * (a * (K - 1) + b * (M - 1)))

private lemma step1G_eq_cancelled {a b c d q : ℂ} (hq : q ≠ 0) {n k : ℕ} {z : ℂ}
    (hz0 : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (hqz2 : q * z ^ 2 ≠ 1) (haz : a * z ≠ 1) (hbz : b * z ≠ 1)
    (hz_ak : z ≠ a * q ^ ((k : ℤ) - 1)) (hz_bk : z ≠ b * q ^ ((n : ℤ) - (k : ℤ) - 1)) :
    step1G a b c d q n k z =
      let K := q ^ (k : ℤ); let M := q ^ ((n : ℤ) - (k : ℤ))
      (1 - c * z) * (1 - d * z) * step1QG a b q K M z /
        ((1 - z ^ 2) * (q * z - a * K) * (q * z - b * M)) := by
  dsimp only
  set K := q ^ (k : ℤ); set M := q ^ ((n : ℤ) - (k : ℤ))
  have hqzak : q * z - a * K ≠ 0 := fun heq ↦ hz_ak <| by
    rw [zpow_sub_one₀ hq k]; field_simp [hq]; linear_combination heq
  have hqzbm : q * z - b * M ≠ 0 := fun heq ↦ hz_bk <| by
    rw [zpow_sub_one₀ hq _]; field_simp [hq]; linear_combination heq
  have h1akz : 1 - a * (K * q⁻¹) * z⁻¹ ≠ 0 := fun heq ↦ hqzak <| by
    have := congr_arg (· * (q * z)) heq; field_simp [hq, hz0] at this; linear_combination this
  have h1bmz : 1 - b * (M * q⁻¹) * z⁻¹ ≠ 0 := fun heq ↦ hqzbm <| by
    have := congr_arg (· * (q * z)) heq; field_simp [hq, hz0] at this; linear_combination this
  rw [step1G_def, step1A_def, step1R_def, step1QG, zpow_sub_one₀ hq k, zpow_sub_one₀ hq _]
  have hc1 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hc2 : 1 - q * z ^ 2 ≠ 0 := sub_ne_zero.mpr hqz2.symm
  have hc3 : 1 - a * z ≠ 0 := sub_ne_zero.mpr haz.symm
  have hc4 : 1 - b * z ≠ 0 := sub_ne_zero.mpr hbz.symm
  rw [div_sub_one (mul_ne_zero (mul_ne_zero (mul_ne_zero hc3 h1akz) hc4) h1bmz),
    div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hc1 hc2)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc3 h1akz) hc4) h1bmz))
      (mul_ne_zero (mul_ne_zero hc1 hqzak) hqzbm)]
  field_simp [hq, hz0]; ring

private lemma frac_sumG {X Y Q z s d0 p1 p2 : ℂ} (hz : z ≠ 0) (hs : s ≠ 0)
    (hd0 : d0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0) (h : z * p2 * X - p1 * Y = s * Q) :
    X / (s * d0 * p1) + (-Y) / (z * s * d0 * p2) = Q / (z * d0 * p1 * p2) := by
  field_simp [hz, hs, hd0, hp1, hp2]; linear_combination h

private lemma frac_comb {A B C R z d0 d2 p1 p2 : ℂ} (hz : z ≠ 0) (hd0 : d0 ≠ 0)
    (hd2 : d2 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (h : d2 * A - z * B + z * p1 * p2 * C = d2 * p1 * p2 * R) :
    A / (z * d0 * p1 * p2) - (B / (d0 * d2 * p2 * p1) - C / (d0 * d2)) = R / (z * d0) := by
  field_simp [hz, hd0, hd2, hp1, hp2]; linear_combination h

private lemma step1_half_sum_poly (a b c d q K M z : ℂ) :
    let R₀ := a * b * (1 - K * M)
    let S := a * b * (a * (K * M - K) + b * (K * M - M)) + q * (a * (K - 1) + b * (M - 1))
    let q0 := K * q * R₀ * a * c * d
    let q1 := -K * q * R₀ * a * (c + d) + K * S * a * c * d - q ^ 2 * R₀ * c * d + q * R₀
    let q2 := K * q * R₀ * a * (c * d + 1) + K * R₀ * a * (c * d - 1) - K * S * a * (c + d) +
      (q ^ 2 - q) * R₀ * (c + d) + q * S * (1 - c * d)
    let Q_half := q0 * (z ^ 4 + 1) + q1 * (z ^ 3 + z) + q2 * z ^ 2
    (z * (q - a * K * z) * ((1 - c * z) * (1 - d * z) * step1QG a b q K M z) -
      (q * z - a * K) * ((z - c) * (z - d) * (R₀ * (z ^ 2 + q) + z * S)) = (1 - z ^ 2) * Q_half) ∧
    ((K * a - M * q * b) * Q_half -
      z * (a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) *
        ((1 - b * M * z) * (z - b * M))) +
      z * (q * z - a * K) * (q - a * K * z) *
        (a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1)) =
      (K * a - M * q * b) * (q * z - a * K) * (q - a * K * z) *
        ((K * M - 1) * a * b * c * d * (z ^ 2 + 1) -
          z * ((K * M - 1) * a * b * (c + d) + (K - 1) * a * (c * d - 1) +
            (M - 1) * b * (c * d - 1)))) := by
  intro R₀ S q0 q1 q2 Q_half
  constructor
  · have hQG : step1QG a b q K M z = R₀ * (1 + q * z ^ 2) + z * S := by simp [step1QG, R₀, S]
    rw [hQG]; simp only [Q_half, q0, q1, q2]; ring
  · have hc0 : (K * a - M * q * b) * q0 =
        (K * M - 1) * a * b * c * d * (K * a - M * q * b) * (-a * K * q) := by
      simp only [q0, R₀]; ring
    have hc1 : (K * a - M * q * b) * q1 =
        -a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) * (b * M) -
        a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) * (-a * K * q) +
        (K * a - M * q * b) * ((K * M - 1) * a * b * c * d * (a ^ 2 * K ^ 2 + q ^ 2) +
          ((K * M - 1) * a * b * (c + d) + (K - 1) * a * (c * d - 1) +
            (M - 1) * b * (c * d - 1)) * (a * K * q)) := by
      simp only [q1, R₀, S]; ring
    have hc2 : (K * a - M * q * b) * q2 =
        a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) * (1 + b ^ 2 * M ^ 2) -
        a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) * (a ^ 2 * K ^ 2 + q ^ 2) +
        (K * a - M * q * b) * (2 * (K * M - 1) * a * b * c * d * (-a * K * q) -
          ((K * M - 1) * a * b * (c + d) + (K - 1) * a * (c * d - 1) +
            (M - 1) * b * (c * d - 1)) * (a ^ 2 * K ^ 2 + q ^ 2)) := by
      simp only [q2, R₀, S]; ring
    rw [show (K * a - M * q * b) * Q_half = (K * a - M * q * b) * q0 * (z ^ 4 + 1) +
        (K * a - M * q * b) * q1 * (z ^ 3 + z) + (K * a - M * q * b) * q2 * z ^ 2 by
      simp only [Q_half]; ring, hc0, hc1, hc2]
    ring

private lemma step1_half_identity {a b c d q K M z : ℂ}
    (hq : q ≠ 0) (hz0 : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (hd0 : K * a - M * b ≠ 0)
    (hd2 : K * a - M * q * b ≠ 0) (hqzak : q * z - a * K ≠ 0) (hqakz : q - a * K * z ≠ 0) :
    (1 - c * z) * (1 - d * z) * step1QG a b q K M z /
        ((1 - z ^ 2) * (K * a - M * b) * (q * z - a * K)) +
      (1 - c * z⁻¹) * (1 - d * z⁻¹) * step1QG a b q K M z⁻¹ /
        ((1 - (z⁻¹) ^ 2) * (K * a - M * b) * (q * z⁻¹ - a * K)) -
      ((a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
          (q ^ 2 * (K * a - M * b) * (K * a - M * q * b))) *
        (((1 - b * M * z) * (1 - b * M / z)) /
          ((1 - a * (K * q⁻¹) * z) * (1 - a * (K * q⁻¹) / z))) -
        a * (K - 1) * (K * a - b) * (M * b * c - 1) * (M * b * d - 1) /
          ((K * a - M * b) * (K * a - M * q * b))) =
      ((K * M - 1) * a * b * c * d * (z ^ 2 + 1) -
        z * ((K * M - 1) * a * b * (c + d) + (K - 1) * a * (c * d - 1) +
          (M - 1) * b * (c * d - 1))) / (z * (K * a - M * b)) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have h1zi2 : 1 - (z⁻¹) ^ 2 ≠ 0 := fun heq ↦ hz2 <| by
    have := congr_arg (· * z ^ 2) heq; field_simp [hz0] at this; linear_combination this
  have hqzak' : q * z⁻¹ - a * K ≠ 0 := fun heq ↦ hqakz <| by
    have := congr_arg (· * z) heq; field_simp [hz0] at this; linear_combination this
  have h1 : 1 - a * (K * q⁻¹) * z ≠ 0 := fun heq ↦ hqakz <| by
    have := congr_arg (· * q) heq; field_simp [hq] at this; linear_combination this
  have h2 : 1 - a * (K * q⁻¹) / z ≠ 0 := fun heq ↦ hqzak <| by
    have := congr_arg (· * (q * z)) heq; field_simp [hq, hz0] at this; linear_combination this
  obtain ⟨hnum, hmatch⟩ := step1_half_sum_poly a b c d q K M z
  have hinv : (1 - c * z⁻¹) * (1 - d * z⁻¹) * step1QG a b q K M z⁻¹ /
      ((1 - (z⁻¹) ^ 2) * (K * a - M * b) * (q * z⁻¹ - a * K)) =
      -((z - c) * (z - d) * (a * b * (1 - K * M) * (z ^ 2 + q) +
        z * (a * b * (a * (K * M - K) + b * (K * M - M)) + q * (a * (K - 1) + b * (M - 1))))) /
        (z * (1 - z ^ 2) * (K * a - M * b) * (q - a * K * z)) := by
    have hQG_inv : step1QG a b q K M z⁻¹ = (a * b * (1 - K * M) * (z ^ 2 + q) +
        z * (a * b * (a * (K * M - K) + b * (K * M - M)) + q * (a * (K - 1) + b * (M - 1)))) /
        z ^ 2 := by simp only [step1QG]; field_simp [hz0]
    rw [hQG_inv, mul_div_assoc', div_div, mul_comm (z ^ 2) _, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h1zi2 hd0) hqzak') (pow_ne_zero 2 hz0))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 h1z2) hd0) hqakz)]
    field_simp [hz0]; ring
  have hTm : (a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) /
        (q ^ 2 * (K * a - M * b) * (K * a - M * q * b))) *
      (((1 - b * M * z) * (1 - b * M / z)) /
        ((1 - a * (K * q⁻¹) * z) * (1 - a * (K * q⁻¹) / z))) =
      a * (K - 1) * (K * a - b) * (K * a * c - q) * (K * a * d - q) *
        ((1 - b * M * z) * (z - b * M)) /
        ((K * a - M * b) * (K * a - M * q * b) * (q - a * K * z) * (q * z - a * K)) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hd0) hd2) (mul_ne_zero h1 h2))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd2) hqakz) hqzak)]
    field_simp [hq, hz0]
  have hsumG := frac_sumG hz0 h1z2 hd0 hqzak hqakz hnum
  change _ + -(_ * _) / _ = _ at hsumG
  rw [hinv, hsumG, hTm]
  exact frac_comb hz0 hd0 hd2 hqzak hqakz hmatch

private lemma partial_frac_split (N s A B : ℂ) (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : A - B ≠ 0) :
    N / (s * A * B) = N / (s * (B - A) * A) + N / (s * (A - B) * B) := by
  have hd' : B - A ≠ 0 := fun heq ↦ hd (by linear_combination -heq)
  rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero hs hd') hA) (mul_ne_zero (mul_ne_zero hs hd) hB),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hs hA) hB)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hs hd') hA) (mul_ne_zero (mul_ne_zero hs hd) hB))]
  ring

/-- Master rational tridiagonal identity $H(z) = \mathfrak{b}_k T_+(z) + \mathfrak{a}_k +
\mathfrak{d}_k T_-(z)$ away from the finitely many denominator zeros. -/
theorem step1H_eq_tridiag_rat {a b c d : ℂ} {q : ℝ} {n k : ℕ} {z : ℂ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n)
    (hz0 : z ≠ 0) (hz2 : z ^ 2 ≠ 1)
    (hqz2 : (q : ℂ) * z ^ 2 ≠ 1) (hqzi2 : (q : ℂ) * (z⁻¹) ^ 2 ≠ 1)
    (haz : a * z ≠ 1) (hbz : b * z ≠ 1)
    (hazi : a * z⁻¹ ≠ 1) (hbzi : b * z⁻¹ ≠ 1)
    (hz_ak : z ≠ a * (q : ℂ) ^ ((k : ℤ) - 1)) (hzi_ak : z⁻¹ ≠ a * (q : ℂ) ^ ((k : ℤ) - 1))
    (hz_bk : z ≠ b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1))
    (hzi_bk : z⁻¹ ≠ b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1)) :
    step1H a b c d (q : ℂ) n k z =
      bandB a b c d (q : ℂ) n k * step1TPlus a b (q : ℂ) n k z +
        bandA a b c d (q : ℂ) n k +
        bandD a b c d (q : ℂ) n k * step1TMinus a b (q : ℂ) n k z := by
  have hqc := h.q_ne_zero
  set K := (q : ℂ) ^ (k : ℤ); set M := (q : ℂ) ^ ((n : ℤ) - (k : ℤ))
  have hz0i : z⁻¹ ≠ 0 := inv_ne_zero hz0
  have hz2i : (z⁻¹) ^ 2 ≠ 1 := fun heq ↦ hz2 (by rw [inv_pow, inv_eq_one] at heq; exact heq)
  rw [step1H_def, step1G_eq_cancelled hqc hz0 hz2 hqz2 haz hbz hz_ak hz_bk,
    step1G_eq_cancelled hqc hz0i hz2i hqzi2 hazi hbzi hzi_ak hzi_bk,
    prop_diag h hk, bandB_eq_km h.ha hqc n k, bandD_eq_km h.hb hqc n k,
    gaugedB_eq_km h.hb hqc n k, gaugedD_eq_km h.hb hqc n k, step1TPlus_def, step1TMinus_def,
    show (q : ℂ) ^ ((k : ℤ) - 1) = K * (q : ℂ)⁻¹ from zpow_sub_one₀ hqc k,
    show (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) = M * (q : ℂ)⁻¹ from zpow_sub_one₀ hqc _]
  have hd0 : K * a - M * b ≠ 0 := ka_sub_mb_ne_zero h hk
  have hd1 : K * (q : ℂ) * a - M * b ≠ 0 := kqa_sub_mb_ne_zero h hk
  have hd2 : K * a - M * (q : ℂ) * b ≠ 0 := ka_sub_mqb_ne_zero h hk
  have hd0_sw : M * b - K * a ≠ 0 := fun heq ↦ hd0 (by linear_combination -heq)
  have hd2_sw : M * b - K * (q : ℂ) * a ≠ 0 := fun heq ↦ hd1 (by linear_combination -heq)
  have hqzak : (q : ℂ) * z - a * K ≠ 0 := fun heq ↦ hz_ak <| by
    rw [zpow_sub_one₀ hqc k]; field_simp [hqc]; linear_combination heq
  have hqakz : (q : ℂ) - a * K * z ≠ 0 := fun heq ↦ hzi_ak <| by
    rw [zpow_sub_one₀ hqc k]; field_simp [hqc, hz0]; linear_combination heq
  have hqzbm : (q : ℂ) * z - b * M ≠ 0 := fun heq ↦ hz_bk <| by
    rw [zpow_sub_one₀ hqc _]; field_simp [hqc]; linear_combination heq
  have hqbmz : (q : ℂ) - b * M * z ≠ 0 := fun heq ↦ hzi_bk <| by
    rw [zpow_sub_one₀ hqc _]; field_simp [hqc, hz0]; linear_combination heq
  have hA := step1_half_identity (c := c) (d := d) hqc hz0 hz2 hd0 hd2 hqzak hqakz
  have hB := step1_half_identity (a := b) (b := a) (c := c) (d := d) (K := M) (M := K)
    hqc hz0 hz2 hd0_sw hd2_sw hqzbm hqbmz
  have hQG_symm : ∀ w : ℂ, step1QG b a (q : ℂ) M K w = step1QG a b (q : ℂ) K M w := fun w ↦ by
    simp only [step1QG]; ring
  rw [hQG_symm z, hQG_symm z⁻¹] at hB
  have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have h1zi2 : 1 - (z⁻¹) ^ 2 ≠ 0 := sub_ne_zero.mpr hz2i.symm
  have hqzak' : (q : ℂ) * z⁻¹ - a * K ≠ 0 := fun heq ↦ hqakz <| by
    have := congr_arg (· * z) heq; field_simp [hz0] at this; linear_combination this
  have hqzbm' : (q : ℂ) * z⁻¹ - b * M ≠ 0 := fun heq ↦ hqbmz <| by
    have := congr_arg (· * z) heq; field_simp [hz0] at this; linear_combination this
  have hdiff_z : ((q : ℂ) * z - a * K) - ((q : ℂ) * z - b * M) = M * b - K * a := by ring
  have hdiff_zi : ((q : ℂ) * z⁻¹ - a * K) - ((q : ℂ) * z⁻¹ - b * M) = M * b - K * a := by ring
  have hdiff_z' : ((q : ℂ) * z - b * M) - ((q : ℂ) * z - a * K) = K * a - M * b := by ring
  have hdiff_zi' : ((q : ℂ) * z⁻¹ - b * M) - ((q : ℂ) * z⁻¹ - a * K) = K * a - M * b := by ring
  have hsplit_z := partial_frac_split ((1 - c * z) * (1 - d * z) * step1QG a b (q : ℂ) K M z)
    (1 - z ^ 2) ((q : ℂ) * z - a * K) ((q : ℂ) * z - b * M) h1z2 hqzak hqzbm
    (hdiff_z ▸ hd0_sw)
  rw [hdiff_z, hdiff_z'] at hsplit_z
  have hsplit_zi := partial_frac_split
    ((1 - c * z⁻¹) * (1 - d * z⁻¹) * step1QG a b (q : ℂ) K M z⁻¹)
    (1 - (z⁻¹) ^ 2) ((q : ℂ) * z⁻¹ - a * K) ((q : ℂ) * z⁻¹ - b * M) h1zi2 hqzak' hqzbm'
    (hdiff_zi ▸ hd0_sw)
  rw [hdiff_zi, hdiff_zi'] at hsplit_zi
  have hbk_eq : b * (M - 1) * (M * b - a) * (M * b * c - (q : ℂ)) * (M * b * d - (q : ℂ)) /
      ((q : ℂ) ^ 2 * (M * b - K * a) * (M * b - K * (q : ℂ) * a)) =
      b * (M - 1) * (M * b - a) * (M * b * c - (q : ℂ)) * (M * b * d - (q : ℂ)) /
        ((q : ℂ) ^ 2 * (K * a - M * b) * (K * (q : ℂ) * a - M * b)) := by congr 1; ring
  have hBq_eq : b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
      ((M * b - K * a) * (M * b - K * (q : ℂ) * a)) =
      b * (M - 1) * (M * b - a) * (K * a * c - 1) * (K * a * d - 1) /
        ((K * a - M * b) * (K * (q : ℂ) * a - M * b)) := by congr 1; ring
  have hrhs_cancel : ((K * M - 1) * a * b * c * d * (z ^ 2 + 1) -
      z * ((K * M - 1) * a * b * (c + d) + (K - 1) * a * (c * d - 1) +
        (M - 1) * b * (c * d - 1))) / (z * (K * a - M * b)) +
    ((M * K - 1) * b * a * c * d * (z ^ 2 + 1) -
      z * ((M * K - 1) * b * a * (c + d) + (M - 1) * b * (c * d - 1) +
        (K - 1) * a * (c * d - 1))) / (z * (M * b - K * a)) = 0 := by
    rw [div_add_div _ _ (mul_ne_zero hz0 hd0) (mul_ne_zero hz0 hd0_sw), div_eq_zero_iff]
    left; ring
  rw [hbk_eq, hBq_eq] at hB
  dsimp only at hsplit_z hsplit_zi hA hB ⊢
  rw [hsplit_z, hsplit_zi]
  linear_combination hA + hB + hrhs_cancel

private lemma prod_one_sub_ba_shift (u q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.range k, (1 - u * q ^ (n - j))) * (1 - u * q ^ (n - k)) *
      TauCeti.qPochhammer u q (n - k) = (1 - u * q ^ n) * TauCeti.qPochhammer u q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk), hsub, TauCeti.qPochhammer_succ]; ring

private lemma prod_even_sublattice_div {r q : ℂ} {n k : ℕ}
    (hden : ∀ j ≤ k, 1 - r * q ^ (2 * (j : ℤ) - (n : ℤ)) ≠ 0) :
    (∏ j ∈ Finset.range k,
      (1 - r * q ^ (2 * (j : ℤ) + 2 - (n : ℤ))) / (1 - r * q ^ (2 * (j : ℤ) - (n : ℤ)))) =
      (1 - r * q ^ (2 * (k : ℤ) - (n : ℤ))) / (1 - r * q ^ (-(n : ℤ))) := by
  induction k with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, mul_zero, zero_sub]
    exact (div_self (by simpa using hden 0 le_rfl)).symm
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (fun j hj ↦ hden j (Nat.le_succ_of_le hj))]
    have hexp : 2 * ((k + 1 : ℕ) : ℤ) - (n : ℤ) = 2 * (k : ℤ) + 2 - (n : ℤ) := by
      push_cast; ring
    rw [hexp, div_mul_div_cancel₀' (hden k (Nat.le_succ k))]

/-- Telescoped gauge product $\widehat{c}_k = (ab; q)_n (b / a; q)_n \binom{n}{k} \pi_{n,k}$
for `0 ≤ k ≤ n` under `HypothesesH` (Proposition A.4). -/
theorem prop_telescope {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    gaugeSeq a b (q : ℂ) n k =
      TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) n *
        (n.choose k : ℂ) * piPrefactor a b (q : ℂ) n k := by
  have hqc := h.q_ne_zero
  obtain ⟨hch, hab_n, hba_nk, hba_diff, habq_k⟩ := h.piPrefactor_denom_factors_ne_zero hk
  have hrw : ∀ j ∈ Finset.range k, gaugeRho a b (q : ℂ) n j =
      (q : ℂ)⁻¹ * (((1 - (q : ℂ) ^ (n - j)) / (1 - (q : ℂ) ^ (j + 1))) *
        ((1 - (b / a) * (q : ℂ) ^ (n - j)) *
          (((1 - (a / b) * (q : ℂ) ^ (2 * (j : ℤ) + 2 - (n : ℤ))) /
            (1 - (a / b) * (q : ℂ) ^ (2 * (j : ℤ) - (n : ℤ)))) *
            (1 - (a / b) * (q : ℂ) ^ (j + 1))⁻¹))) := by
    intro j hj
    have hj_le : j ≤ n := le_trans (Finset.mem_range.mp hj).le hk
    have hab_j1 : 1 - a / b * (q : ℂ) ^ (j + 1) ≠ 0 := by
      rw [← zpow_natCast]
      exact one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)
    rw [gaugeRho_def, ← zpow_natCast (q : ℂ) (n - j), Int.ofNat_sub hj_le]
    field_simp [one_sub_q_pow_ne_zero h.hq_pos h.hq_lt_one (Nat.succ_pos j),
      one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (m := 2 * (j : ℤ) - (n : ℤ))
        (by omega) (by omega), hab_j1]
  rw [gaugeSeq_def, Finset.prod_congr rfl hrw]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_inv_distrib]
  rw [prod_one_sub_div_eq_qBinom (q : ℂ) hk
      (fun j _ ↦ one_sub_q_pow_ne_zero h.hq_pos h.hq_lt_one (Nat.succ_pos j)),
    prod_even_sublattice_div (fun j hj ↦
      one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)),
    show (∏ x ∈ Finset.range k, (1 - a / b * (q : ℂ) ^ (x + 1))) =
      TauCeti.qPochhammer (a / b * (q : ℂ)) (q : ℂ) k by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']; ring]
  have hba_n : 1 - (b / a) * (q : ℂ) ^ n ≠ 0 := by
    rw [← zpow_natCast]; exact one_sub_mul_zpow_ne_zero_of_ne h.hb_div_a (by omega) (by omega)
  have hab_neg_n : 1 - (a / b) * (q : ℂ) ^ (-(n : ℤ)) ≠ 0 :=
    one_sub_mul_zpow_ne_zero_of_ne h.ha_div_b (by omega) (by omega)
  have hba_sub_cast : (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) = (q : ℂ) ^ (n - k) := by
    rw [← Int.ofNat_sub hk, zpow_natCast]
  have hconv : (1 - (a / b) * (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ))) /
      (1 - (a / b) * (q : ℂ) ^ (-(n : ℤ))) =
      (q : ℂ) ^ (2 * k) * (1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ))) /
        (1 - (b / a) * (q : ℂ) ^ n) := by
    rw [div_eq_div_iff hab_neg_n hba_n,
      show (q : ℂ) ^ (2 * (k : ℤ) - (n : ℤ)) = (q : ℂ) ^ (2 * k) * ((q : ℂ) ^ n)⁻¹ by
        rw [← zpow_natCast (q : ℂ) (2 * k), ← zpow_natCast (q : ℂ) n, ← zpow_neg,
          ← zpow_add₀ hqc]
        congr 1,
      show (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ)) = (q : ℂ) ^ n * ((q : ℂ) ^ (2 * k))⁻¹ by
        rw [← zpow_natCast (q : ℂ) n, ← zpow_natCast (q : ℂ) (2 * k), ← zpow_neg,
          ← zpow_add₀ hqc]
        congr 1,
      show (q : ℂ) ^ (-(n : ℤ)) = ((q : ℂ) ^ n)⁻¹ by rw [zpow_neg, zpow_natCast]]
    field_simp [h.ha, h.hb, pow_ne_zero n hqc, pow_ne_zero (2 * k) hqc]; ring
  have hprod_val : (∏ x ∈ Finset.range k, (1 - b / a * (q : ℂ) ^ (n - x))) =
      (1 - b / a * (q : ℂ) ^ n) * TauCeti.qPochhammer (b / a) (q : ℂ) n /
        ((1 - b / a * (q : ℂ) ^ (n - k)) * TauCeti.qPochhammer (b / a) (q : ℂ) (n - k)) := by
    rw [eq_div_iff (mul_ne_zero (by rwa [← hba_sub_cast]) hba_nk)]
    linear_combination prod_one_sub_ba_shift (b / a) (q : ℂ) hk
  have hqk : (q : ℂ)⁻¹ ^ k * (q : ℂ) ^ (2 * k) = (q : ℂ) ^ k := by
    rw [inv_pow, show 2 * k = k + k by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero k hqc)]
  rw [hconv, piPrefactor_def, hba_sub_cast, hprod_val]
  set QB := QAnalogue.qBinom (q : ℂ) n k
  set Pab := TauCeti.qPochhammer (a * b) (q : ℂ) n
  set Pba := TauCeti.qPochhammer (b / a) (q : ℂ) n
  set Pbank := TauCeti.qPochhammer (b / a) (q : ℂ) (n - k)
  set Pabq := TauCeti.qPochhammer (a / b * (q : ℂ)) (q : ℂ) k
  set f1 := 1 - b / a * (q : ℂ) ^ n
  set f2 := 1 - b / a * (q : ℂ) ^ (n - k)
  set f3 := 1 - b / a * (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℤ))
  have hf2 : f2 ≠ 0 := by dsimp only [f2]; rwa [← hba_sub_cast]
  have hL : (q : ℂ)⁻¹ ^ k *
      (QB * (f1 * Pba / (f2 * Pbank) *
        ((q : ℂ) ^ (2 * k) * f3 / f1 * Pabq⁻¹))) =
      ((q : ℂ)⁻¹ ^ k * (q : ℂ) ^ (2 * k)) * (f1 / f1) * (Pab / Pab) *
        ((n.choose k : ℂ) / (n.choose k : ℂ)) *
        (QB * Pba * f3 / (f2 * Pbank * Pabq)) := by
    field_simp [hba_n, hab_n, hch, hf2, hba_nk, habq_k]
  rw [hL, hqk, div_self hba_n, div_self hab_n, div_self hch]
  field_simp [hab_n, hch, hf2, hba_nk, habq_k]

end Papers.arxiv_2608_04802
