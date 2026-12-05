module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2603_12438.RootData
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.ChiralDeRham.EllipticGenus
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.Probability.RandomMatrix.CircularMorris
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# $q$-Sklyanin--Whittaker Integrals, Elliptic Vandermonde Determinants, and Toeplitz--Hankel Forms

This module formalizes Subsection 2.4 and Appendix A (theta product identities) of Taro Kimura,
*Determinantal formulas for Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`), under standard
Lean axioms:

* `thetaQ` and `thetaQ_shift`: Jacobi theta product $\theta(z; q) = (z; q)_\infty (q/z; q)_\infty$
  and integer shift identity $\theta(z q^m; q) = (-z)^{-m} q^{-\binom{m}{2}} \theta(z; q)$.
* `ellipticVandermondeA`, `ellipticVandermondeB`, `ellipticVandermondeC`, `ellipticVandermondeD`:
  elliptic Vandermonde products $W_G(x)$ for $G = A_{n-1}, B_n, C_n, D_n$ (eqs. 2.34a–2.34d),
  together with the product-to-determinant bridges (eqs. 2.39a–2.39d).
* `rosengren_schlosser_A`, `rosengren_schlosser_B`, `rosengren_schlosser_C`,
  `rosengren_schlosser_D`: Proposition 2.11 (Rosengren--Schlosser elliptic Vandermonde
  determinant formulas, eqs. 2.35a–2.35d).
* `thetaInvCoeff`, `thetaInvCoeff_neg_eq`, `thetaQ_inv_coeff`: Lemma 2.12 (Laurent expansion of
  $1 / \theta(z; q)$ on $\lVert q \rVert < \lVert z \rVert < 1$, with negative-index exponent
  repaired from $\binom{n}{2} + (|m| - 1)(n + 1)$ to $\binom{n+1}{2} + |m|(n + 1)$).
* `qSklyaninWhittakerIntegral`, `qSklyaninWhittakerIntegral_A_eq_det`,
  `qSklyaninWhittakerIntegral_B_eq_det`, `qSklyaninWhittakerIntegral_C_eq_det`,
  `qSklyaninWhittakerIntegral_D_eq_det`, and `qSklyaninWhittakerIntegral_zero`: Definition
  (eqs. 1.11, 2.32–2.33), Proposition 2.13 Toeplitz--Hankel determinant formulas (eqs. 2.38a–2.38d,
  with type-$B_n$ period repaired from $2n + 1$ to $2n - 1$), and $q = 0$ specialization (eq. 2.40).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators Real

/-! ### Jacobi theta product and shift identity (eqs. A.3–A.4) -/

/-- Jacobi theta product $\theta(z; q) = (z; q)_\infty (q/z; q)_\infty$ (eq. A.3). -/
noncomputable def thetaQ (q z : ℂ) : ℂ := TauCeti.qTheta q z

/-- Definitional unfolding of `thetaQ` in terms of `TauCeti.qTheta`. -/
theorem thetaQ_def (q z : ℂ) : thetaQ q z = TauCeti.qTheta q z := rfl

/-- At $z = 1$, $\theta(1; q) = 0$. -/
@[simp]
theorem thetaQ_one (q : ℂ) : thetaQ q 1 = 0 := TauCeti.qTheta_one q

/-- At $q = 0$, $\theta(z; 0) = 1 - z$. -/
@[simp]
theorem thetaQ_zero_left (z : ℂ) : thetaQ 0 z = 1 - z := by
  simp [thetaQ_def, TauCeti.qTheta_def]

/-- Multiplicative inversion identity $\theta(z^{-1}; q) = -z^{-1} \theta(z; q)$ for $z \ne 0$. -/
theorem thetaQ_inv (q : ℂ) {z : ℂ} (hz : z ≠ 0) : thetaQ q z⁻¹ = -z⁻¹ * thetaQ q z :=
  TauCeti.qTheta_inv q hz

private lemma int_mul_pred_div_two_add (n : ℕ) :
    -((n : ℤ) + (n : ℤ) * ((n : ℤ) - 1) / 2) =
      -(((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) := by
  push_cast
  have h1 : (n : ℤ) * ((n : ℤ) - 1) + 2 * (n : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) := by ring
  omega

private lemma thetaQ_shift_nat {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    thetaQ q (z * q ^ n) =
      (-z) ^ (-(n : ℤ)) * q ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) * thetaQ q z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : z * q ^ n ≠ 0 := mul_ne_zero hz (pow_ne_zero n hq₀)
    have hnegz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [show z * q ^ (n + 1) = q * (z * q ^ n) by ring, thetaQ_def,
      TauCeti.qTheta_mul_left hq hq₀ hzn, ← thetaQ_def, ih,
      show -(z * q ^ n)⁻¹ = (-z)⁻¹ * q ^ (-(n : ℤ)) by
        rw [mul_inv, zpow_neg, zpow_natCast]; ring,
      show -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(n : ℤ) by push_cast; ring,
      zpow_add₀ hnegz, zpow_neg_one]
    have h1 : (-z)⁻¹ * q ^ (-(n : ℤ)) *
        ((-z) ^ (-(n : ℤ)) * q ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) * thetaQ q z) =
      ((-z)⁻¹ * (-z) ^ (-(n : ℤ))) *
        (q ^ (-(n : ℤ)) * q ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2))) * thetaQ q z := by ring
    rw [h1, ← zpow_add₀ hq₀, ← neg_add, int_mul_pred_div_two_add]

/-- **Eq. (A.4)**: integer shift identity
$\theta(z q^m; q) = (-z)^{-m} q^{-\binom{m}{2}} \theta(z; q)$ for $\lVert q \rVert < 1$,
$q \ne 0$, $z \ne 0$, and $m \in \mathbb{Z}$. -/
theorem thetaQ_shift {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hz : z ≠ 0) (m : ℤ) :
    thetaQ q (z * q ^ m) = (-z) ^ (-m) * q ^ (-(m * (m - 1) / 2)) * thetaQ q z := by
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using thetaQ_shift_nat hq hq₀ hz n
  | negSucc n =>
    set k : ℕ := n + 1
    change thetaQ q (z * q ^ (-(k : ℤ))) =
      (-z) ^ (-(-(k : ℤ))) * q ^ (-(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) * thetaQ q z
    have hzk : z * q ^ (-(k : ℤ)) ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hq₀)
    have hinv := thetaQ_inv q (inv_ne_zero hzk)
    rw [inv_inv, mul_inv, zpow_neg, zpow_natCast, inv_inv,
      thetaQ_shift_nat hq hq₀ (inv_ne_zero hz) k, thetaQ_inv q hz] at hinv
    have hnegz : -z ≠ 0 := neg_ne_zero.mpr hz
    have h1 : -z⁻¹ = (-z)⁻¹ := by field_simp
    have h2 : ((-z)⁻¹) ^ (-(k : ℤ)) = (-z) ^ (k : ℤ) := by rw [inv_zpow, zpow_neg, inv_inv]
    have hexp : -((k : ℤ) * ((k : ℤ) - 1) / 2) + -(k : ℤ) =
        -(-(k : ℤ) * (-(k : ℤ) - 1) / 2) := by
      have hneg : (-(k : ℤ)) * (-(k : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ) := by ring
      rw [hneg]; omega
    rw [h1, h2] at hinv
    rw [zpow_neg, zpow_natCast, hinv, neg_neg]
    have hq_inv : (q ^ k)⁻¹ = q ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]
    have h3 : -(z * (q ^ k)⁻¹) * ((-z) ^ (k : ℤ) *
        q ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2)) * ((-z)⁻¹ * thetaQ q z)) =
      ((-z) * (-z)⁻¹ * (-z) ^ (k : ℤ)) *
        (q ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2)) * q ^ (-(k : ℤ))) * thetaQ q z := by
      rw [← hq_inv]; ring
    rw [h3, mul_inv_cancel₀ hnegz, one_mul, ← zpow_add₀ hq₀, hexp]

/-- Vanishing of $\theta(q^k; q)$ for every $k \in \mathbb{Z}$ when $\lVert q \rVert < 1$ and
$q \ne 0$. -/
theorem thetaQ_zpow_eq_zero {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (k : ℤ) :
    thetaQ q (q ^ k) = 0 := by
  simpa using thetaQ_shift hq hq₀ one_ne_zero k

/-! ### Elliptic Vandermonde products and product-to-determinant bridges (eqs. 2.34 & 2.39) -/

/-- Elliptic Vandermonde product $W_{A_{n-1}}(x) = \prod_{1 \le i < j \le n} x_j \theta(x_i/x_j; q)$
(eq. 2.34a). -/
noncomputable def ellipticVandermondeA {n : ℕ} (q : ℂ) (x : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, x j * thetaQ q (x i / x j)

/-- Definitional unfolding of `ellipticVandermondeA`. -/
theorem ellipticVandermondeA_def {n : ℕ} (q : ℂ) (x : Fin n → ℂ) :
    ellipticVandermondeA q x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, x j * thetaQ q (x i / x j) := rfl

/-- Elliptic Vandermonde product
$W_{B_n}(x) = \prod_{i=1}^n \theta(x_i; q)
\prod_{1 \le i < j \le n} x_i^{-1} \theta(x_i/x_j; q) \theta(x_i x_j; q)$ (eq. 2.34b). -/
noncomputable def ellipticVandermondeB {n : ℕ} (q : ℂ) (x : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, thetaQ q (x i)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j)

/-- Definitional unfolding of `ellipticVandermondeB`. -/
theorem ellipticVandermondeB_def {n : ℕ} (q : ℂ) (x : Fin n → ℂ) :
    ellipticVandermondeB q x =
      (∏ i : Fin n, thetaQ q (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j) := rfl

/-- Elliptic Vandermonde product
$W_{C_n}(x) = \prod_{i=1}^n x_i^{-1} \theta(x_i^2; q)
\prod_{1 \le i < j \le n} x_i^{-1} \theta(x_i/x_j; q) \theta(x_i x_j; q)$ (eq. 2.34c). -/
noncomputable def ellipticVandermondeC {n : ℕ} (q : ℂ) (x : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, (x i)⁻¹ * thetaQ q (x i ^ 2)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j)

/-- Definitional unfolding of `ellipticVandermondeC`. -/
theorem ellipticVandermondeC_def {n : ℕ} (q : ℂ) (x : Fin n → ℂ) :
    ellipticVandermondeC q x =
      (∏ i : Fin n, (x i)⁻¹ * thetaQ q (x i ^ 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j) := rfl

/-- Elliptic Vandermonde product
$W_{D_n}(x) = \prod_{1 \le i < j \le n} x_i^{-1} \theta(x_i/x_j; q) \theta(x_i x_j; q)$
(eq. 2.34d). -/
noncomputable def ellipticVandermondeD {n : ℕ} (q : ℂ) (x : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j)

/-- Definitional unfolding of `ellipticVandermondeD`. -/
theorem ellipticVandermondeD_def {n : ℕ} (q : ℂ) (x : Fin n → ℂ) :
    ellipticVandermondeD q x =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x i)⁻¹ * thetaQ q (x i / x j) * thetaQ q (x i * x j) := rfl

/-- Full root product $\prod_{\alpha \in R_G} (z^\alpha; q)_\infty$ for classical root systems. -/
noncomputable def qRootProd {n : ℕ} : ClassicalRootType → ℂ → (Fin n → ℂ) → ℂ
  | .A, q, z => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q
  | .B, q, z =>
      (∏ i : Fin n, TauCeti.qPochhammerInf (z i) q * TauCeti.qPochhammerInf (z i)⁻¹ q) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
            TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q
  | .C, q, z =>
      (∏ i : Fin n,
          TauCeti.qPochhammerInf (z i ^ 2) q * TauCeti.qPochhammerInf (z i ^ 2)⁻¹ q) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
            TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q
  | .D, q, z =>
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
          TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q

/-- Definitional unfolding of `qRootProd`. -/
theorem qRootProd_def {n : ℕ} (G : ClassicalRootType) (q : ℂ) (z : Fin n → ℂ) :
    qRootProd G q z = match G with
      | .A => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q
      | .B =>
          (∏ i : Fin n, TauCeti.qPochhammerInf (z i) q * TauCeti.qPochhammerInf (z i)⁻¹ q) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
                TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q
      | .C =>
          (∏ i : Fin n,
              TauCeti.qPochhammerInf (z i ^ 2) q * TauCeti.qPochhammerInf (z i ^ 2)⁻¹ q) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
                TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q
      | .D =>
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
              TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q := by
  cases G <;> rfl

private lemma qPochhammerInf_mul_inv {q u : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf u⁻¹ q = (1 - u⁻¹) * thetaQ q u := by
  rw [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq u,
    TauCeti.qPochhammerInf_eq_mul_shift hq u⁻¹, mul_comm u⁻¹ q]
  ring

/-- **Eq. (2.33)**: rewriting $\prod_{\alpha \in R_G} (z^\alpha; q)_\infty$ as
$\prod_{\alpha \in R_G^+} (1 - z^{-\alpha}) \theta(z^\alpha; q)$ for $\lVert q \rVert < 1$. -/
theorem qRootProd_eq_mul_thetaQ (G : ClassicalRootType) {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1)
    (z : Fin n → ℂ) :
    qRootProd G q z = match G with
      | .A => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - z j / z i) * thetaQ q (z i / z j)
      | .B => (∏ i : Fin n, (1 - (z i)⁻¹) * thetaQ q (z i)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)
      | .C => (∏ i : Fin n, (1 - (z i ^ 2)⁻¹) * thetaQ q (z i ^ 2)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)
      | .D => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j) := by
  have hinv_div (i j : Fin n) : (z i / z j)⁻¹ = z j / z i := inv_div (z i) (z j)
  have hpair (i j : Fin n) :
      TauCeti.qPochhammerInf (z i / z j) q * TauCeti.qPochhammerInf (z j / z i) q *
          TauCeti.qPochhammerInf (z i * z j) q * TauCeti.qPochhammerInf (z i * z j)⁻¹ q =
        (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j) := by
    rw [← hinv_div i j, mul_assoc (_ * _), qPochhammerInf_mul_inv hq, qPochhammerInf_mul_inv hq]
    ring
  cases G with
  | A =>
    simp only [qRootProd]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hinv_div i j, qPochhammerInf_mul_inv hq]
  | B => simp only [qRootProd, qPochhammerInf_mul_inv hq, hpair]
  | C => simp only [qRootProd, qPochhammerInf_mul_inv hq, hpair]
  | D => simp only [qRootProd, hpair]

private noncomputable def chebRec (p0 p1 : ℂ[X]) : ℕ → ℂ[X]
  | 0 => p0
  | 1 => p1
  | k + 2 => X * chebRec p0 p1 (k + 1) - chebRec p0 p1 k

private lemma chebRec_monic_deg (p0 p1 : ℂ[X]) (h0m : p0.Monic) (h0d : p0.natDegree = 0)
    (h1m : p1.Monic) (h1d : p1.natDegree = 1) (k : ℕ) :
    (chebRec p0 p1 k).Monic ∧ (chebRec p0 p1 k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨h0m, h0d⟩
    · exact ⟨h1m, h1d⟩
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨_, hd0⟩ := ih k (by omega)
      rw [chebRec]
      have hX1 : (X * chebRec p0 p1 (k + 1)).Monic := Polynomial.monic_X.mul hm1
      have hdeg1 : (X * chebRec p0 p1 (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
        ring
      have hdeg2 : (chebRec p0 p1 k).natDegree < (X * chebRec p0 p1 (k + 1)).natDegree := by
        rw [hdeg1, hd0]; omega
      exact ⟨hX1.sub_of_left (Polynomial.degree_lt_degree hdeg2),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdeg1]⟩

private lemma chebRec_eval (p0 p1 : ℂ[X]) (A B : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h0 : p0.eval (z + z⁻¹) = A + B) (h1 : p1.eval (z + z⁻¹) = A * z + B * z⁻¹) (k : ℕ) :
    (chebRec p0 p1 k).eval (z + z⁻¹) = A * z ^ (k : ℤ) + B * z ^ (-(k : ℤ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa [chebRec] using h0
    · simpa [chebRec] using h1
    · rw [chebRec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      have hz1 : z * z ^ ((k + 1 : ℕ) : ℤ) = z ^ ((k + 2 : ℕ) : ℤ) := by
        rw [← zpow_one_add₀ hz]; congr 1; push_cast; ring
      have hz2 : z⁻¹ * z ^ (-((k + 1 : ℕ) : ℤ)) = z ^ (-((k + 2 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      have hz3 : z * z ^ (-((k + 1 : ℕ) : ℤ)) = z ^ (-(k : ℤ)) := by
        rw [← zpow_one_add₀ hz]; congr 1; push_cast; ring
      have hz4 : z⁻¹ * z ^ ((k + 1 : ℕ) : ℤ) = z ^ (k : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      calc (z + z⁻¹) * (A * z ^ ((k + 1 : ℕ) : ℤ) + B * z ^ (-((k + 1 : ℕ) : ℤ))) -
            (A * z ^ (k : ℤ) + B * z ^ (-(k : ℤ)))
        _ = A * (z * z ^ ((k + 1 : ℕ) : ℤ)) + B * (z⁻¹ * z ^ (-((k + 1 : ℕ) : ℤ))) +
              A * (z⁻¹ * z ^ ((k + 1 : ℕ) : ℤ) - z ^ (k : ℤ)) +
              B * (z * z ^ (-((k + 1 : ℕ) : ℤ)) - z ^ (-(k : ℤ))) := by ring
        _ = A * z ^ ((k + 2 : ℕ) : ℤ) + B * z ^ (-((k + 2 : ℕ) : ℤ)) := by
            rw [hz1, hz2, hz3, hz4]; ring

private noncomputable def chebLaurentSecond : ℕ → ℂ[X] := chebRec 1 X
private noncomputable def chebLaurentOdd : ℕ → ℂ[X] := chebRec 1 (X + 1)

private noncomputable def chebLaurent : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => chebLaurentSecond (k + 2) - chebLaurentSecond k

private lemma chebLaurentSecond_monic_deg (k : ℕ) :
    (chebLaurentSecond k).Monic ∧ (chebLaurentSecond k).natDegree = k :=
  chebRec_monic_deg 1 X Polynomial.monic_one Polynomial.natDegree_one Polynomial.monic_X
    Polynomial.natDegree_X k

private lemma chebLaurentOdd_monic_deg (k : ℕ) :
    (chebLaurentOdd k).Monic ∧ (chebLaurentOdd k).natDegree = k :=
  chebRec_monic_deg 1 (X + 1) Polynomial.monic_one Polynomial.natDegree_one
    (Polynomial.monic_X_add_C _) (Polynomial.natDegree_X_add_C _) k

private lemma chebLaurent_monic_deg (k : ℕ) :
    (chebLaurent k).Monic ∧ (chebLaurent k).natDegree = k := by
  rcases k with _ | _ | k
  · simp [chebLaurent]
  · exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
  · obtain ⟨hm2, hd2⟩ := chebLaurentSecond_monic_deg (k + 2)
    obtain ⟨_, hd0⟩ := chebLaurentSecond_monic_deg k
    have hlt : (chebLaurentSecond k).natDegree < (chebLaurentSecond (k + 2)).natDegree := by omega
    exact ⟨hm2.sub_of_left (Polynomial.degree_lt_degree hlt),
      by rw [chebLaurent, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd2]⟩

private lemma chebLaurentSecond_eval_sin (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (chebLaurentSecond k).eval (z + z⁻¹) * (z - z⁻¹) =
      z ^ ((k + 1 : ℕ) : ℤ) - z ^ (-((k + 1 : ℕ) : ℤ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebLaurentSecond, chebRec]
    · simp only [chebLaurentSecond, chebRec, Polynomial.eval_X]
      have h1 : z * z = z ^ ((2 : ℕ) : ℤ) := by norm_cast; ring
      have h2 : z⁻¹ * z⁻¹ = z ^ (-((2 : ℕ) : ℤ)) := by rw [zpow_neg]; norm_cast; ring
      rw [← h1, ← h2]; ring
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [chebLaurentSecond] at ih1 ih0 ⊢
      rw [chebRec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        sub_mul, mul_assoc, ih1, ih0]
      have h1 : z * z ^ ((k + 2 : ℕ) : ℤ) = z ^ ((k + 3 : ℕ) : ℤ) := by
        rw [← zpow_one_add₀ hz]; congr 1; push_cast; ring
      have h2 : z⁻¹ * z ^ (-((k + 2 : ℕ) : ℤ)) = z ^ (-((k + 3 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      have h3 : z * z ^ (-((k + 2 : ℕ) : ℤ)) = z ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [← zpow_one_add₀ hz]; congr 1
      have h4 : z⁻¹ * z ^ ((k + 2 : ℕ) : ℤ) = z ^ ((k + 1 : ℕ) : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      calc (z + z⁻¹) * (z ^ ((k + 2 : ℕ) : ℤ) - z ^ (-((k + 2 : ℕ) : ℤ))) -
            (z ^ ((k + 1 : ℕ) : ℤ) - z ^ (-((k + 1 : ℕ) : ℤ)))
        _ = z * z ^ ((k + 2 : ℕ) : ℤ) - z⁻¹ * z ^ (-((k + 2 : ℕ) : ℤ)) +
              (z⁻¹ * z ^ ((k + 2 : ℕ) : ℤ) - z ^ ((k + 1 : ℕ) : ℤ)) +
              (z ^ (-((k + 1 : ℕ) : ℤ)) - z * z ^ (-((k + 2 : ℕ) : ℤ))) := by ring
        _ = z ^ ((k + 3 : ℕ) : ℤ) - z ^ (-((k + 3 : ℕ) : ℤ)) := by rw [h1, h2, h3, h4]; ring

private lemma chebLaurent_eval_cos (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (chebLaurent k).eval (z + z⁻¹) =
      if k = 0 then 1 else z ^ (k : ℤ) + z ^ (-(k : ℤ)) := by
  rcases k with _ | _ | k
  · simp [chebLaurent]
  · simp [chebLaurent]
  · simp only [chebLaurent, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Polynomial.eval_sub]
    by_cases h1 : z - z⁻¹ = 0
    · have hsq : z ^ 2 = 1 := by
        have : z = z⁻¹ := sub_eq_zero.mp h1
        calc z ^ 2 = z * z := sq z
          _ = z * z⁻¹ := by nth_rw 2 [this]
          _ = 1 := mul_inv_cancel₀ hz
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · have hS (m : ℕ) : (chebLaurentSecond m).eval 2 = (m : ℂ) + 1 := by
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            rcases m with _ | _ | m
            · simp [chebLaurentSecond, chebRec]
            · simp [chebLaurentSecond, chebRec]; norm_num
            · simp only [chebLaurentSecond] at ih ⊢
              rw [chebRec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
                ih (m + 1) (by omega), ih m (by omega)]
              push_cast; ring
        simp only [inv_one, one_add_one_eq_two, one_zpow, hS]
        push_cast; ring
      · have hS (m : ℕ) : (chebLaurentSecond m).eval (-2) = (-1 : ℂ) ^ m * ((m : ℂ) + 1) := by
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            rcases m with _ | _ | m
            · simp [chebLaurentSecond, chebRec]
            · simp [chebLaurentSecond, chebRec]; ring
            · simp only [chebLaurentSecond] at ih ⊢
              rw [chebRec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
                ih (m + 1) (by omega), ih m (by omega), pow_succ, pow_succ]
              push_cast; ring
        have hneg2 : (-1 : ℂ) + (-1 : ℂ)⁻¹ = -2 := by norm_num
        rw [hneg2, hS, hS, pow_add, pow_two]
        have hzp : (-1 : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 2) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
        rw [hzp, zpow_natCast]; push_cast; ring
    · apply mul_right_cancel₀ h1
      rw [sub_mul, chebLaurentSecond_eval_sin (k + 2) hz, chebLaurentSecond_eval_sin k hz]
      have ha : z ^ ((k + 3 : ℕ) : ℤ) = z ^ ((k + 2 : ℕ) : ℤ) * z := by
        rw [← zpow_add_one₀ hz]; congr 1
      have hb : z ^ (-((k + 3 : ℕ) : ℤ)) = z ^ (-((k + 2 : ℕ) : ℤ)) * z⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1
      have hc : z ^ ((k + 1 : ℕ) : ℤ) = z ^ ((k + 2 : ℕ) : ℤ) * z⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
      have hd : z ^ (-((k + 1 : ℕ) : ℤ)) = z ^ (-((k + 2 : ℕ) : ℤ)) * z := by
        rw [← zpow_add_one₀ hz]; congr 1
      rw [ha, hb, hc, hd]; ring

private lemma chebLaurentOdd_eval_mul (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (chebLaurentOdd k).eval (z + z⁻¹) * (1 - z⁻¹) =
      z ^ (k : ℤ) - z ^ (-((k + 1 : ℕ) : ℤ)) := by
  by_cases h1 : z = 1
  · subst h1; simp [chebLaurentOdd]
  · have hne : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_comm.mp (inv_ne_one.mpr h1))
    have h := chebRec_eval 1 (X + 1) (1 / (1 - z⁻¹)) (-z⁻¹ / (1 - z⁻¹)) hz
      (by simp; field_simp [hne]; ring) (by simp; field_simp [hz, hne]; ring) k
    simp only [chebLaurentOdd]; rw [h]; field_simp [hne]
    have h2 : z⁻¹ * z ^ (-(k : ℤ)) = z ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
    have h3 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [← h2]; linear_combination z ^ (-(k : ℤ)) * h3

private lemma det_eval_rev_eq_prod_Ioi {n : ℕ} (w : Fin n → ℂ) (P : ℕ → ℂ[X])
    (hdeg : ∀ k, (P k).natDegree = k) (hmon : ∀ k, (P k).Monic) :
    (Matrix.of fun i j : Fin n ↦ (P (n - 1 - j.1)).eval (w i)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i - w j) := by
  have hrev1 : (Matrix.of fun i j : Fin n ↦ (P (n - 1 - j.1)).eval (w i)) =
      (Matrix.of fun i j : Fin n ↦ (P j.1).eval (w i)).submatrix id Fin.revPerm := by
    ext i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      Fin.val_rev]; congr 2; omega
  have hrev2 : (Matrix.of fun i j : Fin n ↦ w i ^ (n - 1 - j.1)) =
      (Matrix.vandermonde w).submatrix id Fin.revPerm := by
    ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply,
      id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  have hdetW := congrArg Matrix.det hrev2
  rw [← Matrix.det_transpose ((Matrix.vandermonde w).submatrix id Fin.revPerm),
    Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
    ← additiveRootProd_A_eq_det] at hdetW
  rw [hrev1, ← Matrix.det_transpose ((Matrix.of fun i j : Fin n ↦ (P j.1).eval (w i)).submatrix
      _ _), Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w
      (fun j : Fin n ↦ P j.1) (fun j ↦ hdeg j.1) (fun j ↦ hmon j.1)]
  exact hdetW.symm

private lemma prod_Ioi_thetaQ_BCD_split {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)) =
      ellipticVandermondeD q z *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z i + (z i)⁻¹) - (z j + (z j)⁻¹)) := by
  simp only [ellipticVandermondeD, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hzi := hz i; have hzj := hz j; field_simp [hzi, hzj]; ring

/-- **Eq. (2.39a)**: product-to-determinant bridge for type $A_{n-1}$. -/
theorem prod_thetaQ_A_eq_det {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - z j / z i) * thetaQ q (z i / z j)) =
      ellipticVandermondeA q z *
        (Matrix.of fun i j : Fin n ↦ (z i) ^ (-(j.1 : ℤ))).det := by
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - z j / z i) * thetaQ q (z i / z j)) =
      ellipticVandermondeA q z *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z j)⁻¹ - (z i)⁻¹) := by
    simp only [ellipticVandermondeA, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hzi := hz i; have hzj := hz j; field_simp [hzi, hzj]
  rw [hsplit]
  congr 1
  rw [← Matrix.det_vandermonde (fun i : Fin n ↦ (z i)⁻¹)]
  congr 1; ext i j
  simp only [Matrix.vandermonde_apply, Matrix.of_apply, zpow_neg, zpow_natCast, inv_pow]

/-- **Eq. (2.39b)**: product-to-determinant bridge for type $B_n$. -/
theorem prod_thetaQ_B_eq_det {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    ((∏ i : Fin n, (1 - (z i)⁻¹) * thetaQ q (z i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)) =
      ellipticVandermondeB q z *
        (Matrix.of fun i j : Fin n ↦
          (z i) ^ ((n - 1 - j.1 : ℕ) : ℤ) - (z i) ^ (-((n - j.1 : ℕ) : ℤ))).det := by
  rw [prod_Ioi_thetaQ_BCD_split q hz, ellipticVandermondeB, Finset.prod_mul_distrib]
  have halg : ((∏ x : Fin n, (1 - (z x)⁻¹)) * ∏ x : Fin n, thetaQ q (z x)) *
        (ellipticVandermondeD q z *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z i + (z i)⁻¹) - (z j + (z j)⁻¹))) =
      ((∏ x : Fin n, thetaQ q (z x)) * ellipticVandermondeD q z) *
        ((∏ x : Fin n, (1 - (z x)⁻¹)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z i + (z i)⁻¹) - (z j + (z j)⁻¹))) := by ring
  rw [halg]; congr 1
  rw [← det_eval_rev_eq_prod_Ioi (fun i ↦ z i + (z i)⁻¹) chebLaurentOdd
      (fun k ↦ (chebLaurentOdd_monic_deg k).2) (fun k ↦ (chebLaurentOdd_monic_deg k).1),
    ← Matrix.det_mul_column]
  congr 1; ext i j
  simp only [Matrix.of_apply]
  rw [mul_comm, chebLaurentOdd_eval_mul _ (hz i)]
  have hj : j.1 < n := j.2; congr 2; omega

/-- **Eq. (2.39c)**: product-to-determinant bridge for type $C_n$. -/
theorem prod_thetaQ_C_eq_det {n : ℕ} (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    ((∏ i : Fin n, (1 - (z i ^ 2)⁻¹) * thetaQ q (z i ^ 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)) =
      ellipticVandermondeC q z *
        (Matrix.of fun i j : Fin n ↦
          (z i) ^ ((n - j.1 : ℕ) : ℤ) - (z i) ^ (-((n - j.1 : ℕ) : ℤ))).det := by
  have hdiag : (∏ i : Fin n, (1 - (z i ^ 2)⁻¹) * thetaQ q (z i ^ 2)) =
      (∏ i : Fin n, (z i)⁻¹ * thetaQ q (z i ^ 2)) * ∏ i : Fin n, (z i - (z i)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hzi := hz i; field_simp [hzi]
  rw [hdiag, prod_Ioi_thetaQ_BCD_split q hz, ellipticVandermondeC]
  have halg : (((∏ i : Fin n, (z i)⁻¹ * thetaQ q (z i ^ 2)) * ∏ i : Fin n, (z i - (z i)⁻¹)) *
        (ellipticVandermondeD q z *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z i + (z i)⁻¹) - (z j + (z j)⁻¹)))) =
      ((∏ i : Fin n, (z i)⁻¹ * thetaQ q (z i ^ 2)) * ellipticVandermondeD q z) *
        ((∏ i : Fin n, (z i - (z i)⁻¹)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((z i + (z i)⁻¹) - (z j + (z j)⁻¹))) := by ring
  rw [halg]; congr 1
  rw [← det_eval_rev_eq_prod_Ioi (fun i ↦ z i + (z i)⁻¹) chebLaurentSecond
      (fun k ↦ (chebLaurentSecond_monic_deg k).2) (fun k ↦ (chebLaurentSecond_monic_deg k).1),
    ← Matrix.det_mul_column]
  congr 1; ext i j
  simp only [Matrix.of_apply]
  rw [mul_comm, chebLaurentSecond_eval_sin _ (hz i)]
  have hj : j.1 < n := j.2; congr 2 <;> congr 1 <;> omega

/-- **Eq. (2.39d)**: product-to-determinant bridge for type $D_n$ (`1 ≤ n`). -/
theorem prod_thetaQ_D_eq_det {n : ℕ} (hn : 1 ≤ n) (q : ℂ) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - z j / z i) * (1 - (z i * z j)⁻¹) * thetaQ q (z i / z j) * thetaQ q (z i * z j)) =
      (1 / 2 : ℂ) * ellipticVandermondeD q z *
        (Matrix.of fun i j : Fin n ↦
          (z i) ^ ((n - 1 - j.1 : ℕ) : ℤ) + (z i) ^ (-((n - 1 - j.1 : ℕ) : ℤ))).det := by
  rw [prod_Ioi_thetaQ_BCD_split q hz]
  have hdet : (Matrix.of fun i j : Fin n ↦
        (z i) ^ ((n - 1 - j.1 : ℕ) : ℤ) + (z i) ^ (-((n - 1 - j.1 : ℕ) : ℤ))).det =
      2 * (Matrix.of fun i j : Fin n ↦ (chebLaurent (n - 1 - j.1)).eval (z i + (z i)⁻¹)).det := by
    have hmat : (Matrix.of fun i j : Fin n ↦
          (z i) ^ ((n - 1 - j.1 : ℕ) : ℤ) + (z i) ^ (-((n - 1 - j.1 : ℕ) : ℤ))) =
        Matrix.of fun i j : Fin n ↦
          (if j.1 = n - 1 then (2 : ℂ) else 1) *
            (chebLaurent (n - 1 - j.1)).eval (z i + (z i)⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, chebLaurent_eval_cos _ (hz i)]
      have hj : j.1 < n := j.2
      split_ifs with h1 h2 <;> [ (simp [h1]; norm_num); omega; omega; ring ]
    rw [hmat, Matrix.det_mul_row (fun j : Fin n ↦ if j.1 = n - 1 then (2 : ℂ) else 1)
      (fun i j : Fin n ↦ (chebLaurent (n - 1 - j.1)).eval (z i + (z i)⁻¹))]
    congr 1
    have hprod : ∏ j : Fin n, (if j.1 = n - 1 then (2 : ℂ) else 1) =
        ∏ j : Fin n, (if j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then (2 : ℂ) else 1) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [Fin.ext_iff]
    rw [hprod, Finset.prod_ite_eq']; simp
  rw [hdet, det_eval_rev_eq_prod_Ioi (fun i ↦ z i + (z i)⁻¹) chebLaurent
    (fun k ↦ (chebLaurent_monic_deg k).2) (fun k ↦ (chebLaurent_monic_deg k).1)]
  ring

/-! ### Elliptic Liouville helpers and Proposition 2.11 (eqs. 2.35a–2.35d) -/

private lemma elliptic_liouville {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hd : Differentiable ℂ H) (hτ_per : ∀ u, H (u + τ) = H u)
    (h1_per : ∀ u, H (u + 1) = H u) (u v : ℂ) : H u = H v := by
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have hperL : ∀ w ∈ L.lattice, Function.Periodic H w := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hp1 : Function.Periodic H τ := hτ_per
    have hp2 : Function.Periodic H 1 := h1_per
    intro u
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    rw [add_comm ((m : ℂ) * τ), ← add_assoc, hp1.int_mul m, hp2.int_mul n]
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice H hd.continuous
      fun z w hw ↦ hperL w hw z).isBounded u v

private lemma exists_tau_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ cexp (2 * π * I * τ) = q := by
  refine ⟨Complex.log q / (2 * π * I), ?_, ?_⟩
  · have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have hlog : (Complex.log q).re < 0 := by
      rw [Complex.log_re]; exact Real.log_neg (norm_pos_iff.mpr hq₀) hq
    have him : (Complex.log q / (2 * π * I)).im = -(Complex.log q).re / (2 * π) := by
      rw [show (2 : ℂ) * π * I = I * ((2 * π : ℝ) : ℂ) by push_cast; ring,
        ← div_div, Complex.div_ofReal_im, Complex.div_I]
      simp [Complex.neg_im, Complex.mul_im]
    rw [him]; exact div_pos (neg_pos.mpr hlog) (by positivity)
  · have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq₀]

private lemma prod_range_mul_fin {M : ℕ} (f : ℕ → ℂ) (N : ℕ) :
    (∏ m ∈ Finset.range (M * N), f m) = ∏ j : Fin M, ∏ k ∈ Finset.range N, f (M * k + j.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, ← Fin.prod_univ_eq_prod_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_range_succ]

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (l : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tprod_qPochhammerInf_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) (u : ℂ) :
    (∏ j : Fin M, TauCeti.qPochhammerInf (u * q ^ j.1) (q ^ M)) = TauCeti.qPochhammerInf u q := by
  have hM₀ : M ≠ 0 := by omega
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hM₀
  have hf := TauCeti.multipliable_one_sub_pow_mul hq u
  have hm := fun j : Fin M ↦ TauCeti.multipliable_one_sub_pow_mul hqM (u * q ^ j.1)
  have ht1 : Tendsto (fun N : ℕ ↦ (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1),
      (1 - q ^ (m + 1) * u)) atTop (𝓝 ((1 - u) * ∏' m : ℕ, (1 - q ^ (m + 1) * u))) :=
    (hf.hasProd.tendsto_prod_nat.comp (Filter.tendsto_atTop_mono (fun N ↦ by
      rw [id_eq]; have : 1 * (N + 1) ≤ M * (N + 1) := Nat.mul_le_mul_right _ hM; omega)
      tendsto_id)).const_mul (1 - u)
  have ht2 : Tendsto (fun N : ℕ ↦
      ∏ j : Fin M, (1 - u * q ^ j.1) *
        ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)))
      atTop (𝓝 (∏ j : Fin M,
        (1 - u * q ^ j.1) * ∏' k : ℕ, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)))) :=
    tendsto_finset_prod' _ _ _ fun j _ ↦ (hm j).hasProd.tendsto_prod_nat.const_mul _
  have hfin (N : ℕ) :
      (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1), (1 - q ^ (m + 1) * u) =
        ∏ j : Fin M, (1 - u * q ^ j.1) *
          ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)) := by
    have hpos : 1 ≤ M * (N + 1) := Nat.mul_pos (by omega) (Nat.succ_pos N)
    have hl : (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1), (1 - q ^ (m + 1) * u) =
        ∏ m ∈ Finset.range (M * (N + 1)), (1 - u * q ^ m) := by
      rw [show M * (N + 1) = (M * (N + 1) - 1) + 1 by omega, Finset.prod_range_succ']
      simp only [pow_zero, mul_one, mul_comm (1 - u)]
      congr 1; exact Finset.prod_congr rfl fun m _ ↦ by ring
    have hr : (∏ j : Fin M, (1 - u * q ^ j.1) *
          ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1))) =
        ∏ j : Fin M, ∏ k ∈ Finset.range (N + 1), (1 - u * q ^ (M * k + j.1)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_range_succ', mul_comm (1 - u * q ^ j.1)]
      simp only [Nat.mul_zero, zero_add]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [← pow_mul, mul_left_comm, ← pow_add]
    rw [hl, hr, ← prod_range_mul_fin (fun m ↦ 1 - u * q ^ m)]
  simp_rw [hfin] at ht1
  simp only [TauCeti.qPochhammerInf_def]
  exact tendsto_nhds_unique ht2 ht1

private lemma prod_thetaQ_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) (w : ℂ) :
    (∏ j : Fin M, thetaQ (q ^ M) (w * q ^ j.1)) = thetaQ q w := by
  have hM₀ : M ≠ 0 := by omega
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hM₀
  simp only [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hqM,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq, Finset.prod_mul_distrib]
  rw [tprod_qPochhammerInf_mul_pow hq hM w]
  congr 1
  rw [← Equiv.prod_comp (Fin.revPerm (n := M))
      (fun j : Fin M ↦ TauCeti.qPochhammerInf (q ^ M * (w * q ^ j.1)⁻¹) (q ^ M)),
    ← tprod_qPochhammerInf_mul_pow hq hM (q * w⁻¹)]
  refine Finset.prod_congr rfl fun j _ ↦ congrArg (TauCeti.qPochhammerInf · (q ^ M)) ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [zero_pow hM₀]
  · have hj : j.1 < M := j.2
    rw [mul_inv]; field_simp [hq₀]; congr 1; rw [← pow_succ, ← pow_add]; congr 1; omega

private lemma prod_Ico_one_sub_root_of_unity {M : ℕ} (hM : 1 ≤ M) (y : ℂ) :
    (∏ r ∈ Finset.Ico 1 M, (1 - y * cexp (2 * π * I * r / M))) * (1 - y) = 1 - y ^ M := by
  have hM₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := cexp (2 * π * I / M)
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (2 * π * I * r / M) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζM : ζ ^ M = 1 := by
    rw [hζ_pow, show (2 : ℂ) * π * I * M / M = 2 * π * I by field_simp [hM₀],
      Complex.exp_two_pi_mul_I]
  have hinj : Function.Injective fun r : Fin M ↦ ζ ^ r.1 := by
    intro a b hab
    dsimp only at hab
    rw [hζ_pow, hζ_pow, Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨k, hk⟩ := hab
    have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hint : (a.1 : ℤ) - b.1 = k * M := by
      have h1 : ((a.1 : ℂ) - b.1) / M = k := by apply mul_left_cancel₀ h2piI; linear_combination hk
      have h2 := congrArg (· * (M : ℂ)) h1
      rw [div_mul_cancel₀ _ hM₀] at h2; exact_mod_cast h2
    have ha : a.1 < M := a.2; have hb : b.1 < M := b.2; ext
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : k * (M : ℤ) ≤ (-1) * (M : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega
    · have : 1 * (M : ℤ) ≤ k * (M : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hpoly : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ r.1))) = Polynomial.X ^ M - 1 := by
    rw [← map_one Polynomial.C]
    have hdvd : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ r.1))) ∣
        Polynomial.X ^ M - Polynomial.C 1 := by
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ (Polynomial.pairwise_coprime_X_sub_C (K := ℂ) hinj) hab) fun r _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, ← pow_mul, mul_comm r.1 M, pow_mul, hζM, one_pow,
        sub_self]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_X_pow_sub_C (R := ℂ) 1 (by omega : M ≠ 0)) hdvd ?_).symm
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
      Polynomial.natDegree_X_pow_sub_C]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, le_refl]
  have hprod_fin : (∏ r : Fin M, (1 - y * ζ ^ r.1)) = 1 - y ^ M := by
    by_cases hy : y = 0
    · subst hy; simp [zero_pow (by omega : M ≠ 0)]
    · have hev := congrArg (fun p : ℂ[X] ↦ y ^ M * p.eval y⁻¹) hpoly
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at hev
      have hl : y ^ M * ∏ r : Fin M, (y⁻¹ - ζ ^ r.1) = ∏ r : Fin M, (1 - y * ζ ^ r.1) := by
        rw [show y ^ M = ∏ _r : Fin M, y by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ ↦ by field_simp [hy]
      rw [hl] at hev
      rw [hev, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero M hy)]
  rcases M with _ | m
  · omega
  · rw [← hprod_fin, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, mul_comm (1 - y)]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      Fin.prod_univ_eq_prod_range (fun k ↦ 1 - y * ζ ^ (k + 1))]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [← hζ_pow]; congr 2; ring

private lemma multipliable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Multipliable (f i)) : Multipliable fun k : ℕ ↦ ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multipliable_one]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tprod_finset_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Multipliable (f i)) :
    (∏ i ∈ s, ∏' k : ℕ, f i k) = ∏' k : ℕ, ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← (hf a (Finset.mem_insert_self a s)).tprod_mul
        (multipliable_finset_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_qPochhammerInf_roots_of_unity {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) :
    (∏ r ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (q * cexp (2 * π * I * r / M)) q) =
      TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q := by
  have hM₀ : M ≠ 0 := by omega
  apply eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  simp only [TauCeti.qPochhammerInf_def, Finset.prod_mul_distrib]
  have hm := fun r (_ : r ∈ Finset.Ico 1 M) ↦
    TauCeti.multipliable_one_sub_pow_mul hq (q * cexp (2 * π * I * r / M))
  have hm0 := TauCeti.multipliable_one_sub_pow_mul hq q
  rw [tprod_finset_prod_eq _ _ hm,
    show ((∏ r ∈ Finset.Ico 1 M, (1 - q * cexp (2 * π * I * r / M))) *
        ∏' k : ℕ, ∏ r ∈ Finset.Ico 1 M, (1 - q ^ (k + 1) * (q * cexp (2 * π * I * r / M)))) *
      ((1 - q) * ∏' n : ℕ, (1 - q ^ (n + 1) * q)) =
      ((∏ r ∈ Finset.Ico 1 M, (1 - q * cexp (2 * π * I * r / M))) * (1 - q)) *
        ((∏' k : ℕ, ∏ r ∈ Finset.Ico 1 M, (1 - q ^ (k + 1) * (q * cexp (2 * π * I * r / M)))) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * q)) by ring,
    ← (multipliable_finset_prod _ _ hm).tprod_mul hm0]
  congr 1
  · convert prod_Ico_one_sub_root_of_unity hM q using 2 with r
  · refine tprod_congr fun k ↦ ?_
    convert prod_Ico_one_sub_root_of_unity hM (q ^ (k + 2)) using 2
    · exact Finset.prod_congr rfl fun r _ ↦ by ring
    · ring
    · rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring

end Papers.arxiv_2603_12438
