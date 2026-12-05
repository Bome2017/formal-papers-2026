module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.Defs
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Specialized Gasper Integral on the Unit Circle

Proves the specialized Gasper (4.11.3) contour integral `\eqref{gci}` on `circleCycle 0 1`
under generic unit-disk assumptions via Ramanujan's ${}_1\psi_1$ summation, the $q$-binomial
theorem, term-by-term Fourier integration, and Heine's first ${}_2\phi_1$ transformation.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Metric Set TauCeti TauCeti.Contour
open scoped Real

/-! ### Algebraic balancing identities and nonvanishing helpers -/

private lemma norm_mul_lt_one {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy.le).trans_lt hx

private lemma one_sub_mul_zpow_ne_zero {x q : ℂ} (hq0 : q ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k)
    (n : ℤ) : 1 - x * q ^ n ≠ 0 := by
  intro h
  have h1 : x * q ^ n = 1 := sub_eq_zero.mp h |>.symm
  have hqn : q ^ n ≠ 0 := zpow_ne_zero n hq0
  have h2 : x = q ^ (-n) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h1
  exact hx (-n) h2

private lemma one_sub_div_mul_zpow_ne_zero {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (n : ℤ) : 1 - (q / x) * q ^ n ≠ 0 := by
  intro h
  have h1 : (q / x) * q ^ n = 1 := sub_eq_zero.mp h |>.symm
  have h2 : x = q ^ (n + 1) := by
    rw [zpow_add₀ hq0, zpow_one]
    calc x = x * ((q / x) * q ^ n) := by rw [h1, mul_one]
      _ = q ^ n * q := by field_simp [hx0]
  exact hx (n + 1) h2

private lemma qPochhammer_ne_zero_of_all_zpow {x q : ℂ}
    (hx : ∀ k : ℤ, 1 - x * q ^ k ≠ 0) (m : ℕ) : qPochhammer x q m ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ hk
  have h0 := hx (k : ℤ)
  rw [zpow_natCast, hk, sub_self] at h0
  exact h0 rfl

private lemma qPochhammer_div_pow_ne_zero {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, 1 - x * q ^ k ≠ 0) (l m : ℕ) :
    qPochhammer (q / (x * q ^ l)) q m ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ hk
  have h0 := hx ((l : ℤ) - (k : ℤ) - 1)
  have hmul : x * q ^ ((l : ℤ) - (k : ℤ) - 1) = 1 := by
    have hql : q ^ (l : ℤ) ≠ 0 := zpow_ne_zero l hq0
    have hqk : q ^ (k : ℤ) ≠ 0 := zpow_ne_zero k hq0
    have hq1 : q ^ (1 : ℤ) = q := zpow_one q
    rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, hq1]
    calc x * (q ^ l / q ^ k / q)
        = (q / (x * q ^ l) * q ^ k)⁻¹ := by field_simp [hq0, hx0, hql, hqk]
      _ = 1 := by rw [hk, inv_one]
  rw [hmul, sub_self] at h0
  exact h0 rfl

private lemma bal_B_eq_div {q : ℂ} {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    a 1 * a 2 * b 0 * b 1 = q / (a 0 * b 2) := by
  rw [← hbal, Fin.prod_univ_three]
  field_simp [ha0 0, hb0 2]

private lemma bal_div_A_eq {q : ℂ} {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    q / (a 2 * b 0) = a 0 * a 1 * b 1 * b 2 := by
  rw [← hbal, Fin.prod_univ_three]
  field_simp [ha0 2, hb0 0]

private lemma choose_two_add_eq (m r : ℕ) :
    (m + r + 1).choose 2 + m.choose 2 = (r + 1).choose 2 + (m + r) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1 + r + 1).choose 2 = (m + r + 1).choose 2 + (m + r + 1) := by
      rw [show m + 1 + r + 1 = (m + r + 1) + 1 by omega,
        Nat.choose_succ_succ' (m + r + 1) 1, Nat.choose_one_right, add_comm]
    have h2 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    rw [h1, h2]
    linarith [show (m + 1 + r) * (m + 1) = (m + r) * m + (m + r + 1) + m by ring]

/-! ### Prefactors, triple series expansion, and term-by-term circle integration -/

private noncomputable def gasperC0 (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  (qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q * qPochhammerInf (q * (a 2)⁻¹ * (b 0)⁻¹) q) /
    (qPochhammerInf q q * qPochhammerInf (a 1 * b 1) q)

private noncomputable def gasperC1 (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  qPochhammerInf (q * (a 1)⁻¹ * (b 0)⁻¹) q / qPochhammerInf (a 2 * b 1) q

private noncomputable def tripleCoeff (q : ℂ) (a b : Fin 3 → ℂ) : ℤ × ℕ × ℕ → ℂ
  | (n, k, l) =>
      QCalculus.psi11Ratio (a 2 * b 0) (a 1 * a 2 * b 0 * b 1) q n *
        (qPochhammer (q / (a 2 * b 0)) q k / qPochhammer q q k) *
        (qPochhammer (q / (a 0 * b 2)) q l / qPochhammer q q l) *
        a 1 ^ n * a 2 ^ k * b 2 ^ l

private noncomputable def factorTerm (q : ℂ) (a b : Fin 3 → ℂ) (m r : ℕ) : ℂ :=
  gasperC1 q a b *
    (qPochhammer (a 1 * b 0) q r / qPochhammer q q r * (a 2 * b 2) ^ r) *
    (qPochhammer (a 2 * b 1) q m / qPochhammer q q m * (a 1 * b 2) ^ m)

private lemma summable_norm_tripleCoeff {q : ℂ} {a b : Fin 3 → ℂ} (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (ha1 : ∀ i, ‖a i‖ < 1) (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, ‖b i‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    Summable fun p : ℤ × ℕ × ℕ ↦ ‖tripleCoeff q a b p‖ := by
  set A := a 2 * b 0
  set B := a 1 * a 2 * b 0 * b 1
  have hB_eq : B = q / (a 0 * b 2) := bal_B_eq_div ha0 hb0 hbal
  have hqA_eq : q / A = a 0 * a 1 * b 1 * b 2 := bal_div_A_eq ha0 hb0 hbal
  have hB_lt : ‖B‖ < 1 :=
    norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one (ha1 1) (ha1 2)) (hb1 0)) (hb1 1)
  have hqA_lt : ‖q / A‖ < 1 := by
    rw [hqA_eq]
    exact norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one (ha1 0) (ha1 1)) (hb1 1)) (hb1 2)
  have hBa1 : ‖B‖ < ‖A * a 1‖ := by
    have hAa1 : 0 < ‖A * a 1‖ :=
      norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (ha0 2) (hb0 0)) (ha0 1))
    rw [show B = A * a 1 * b 1 by dsimp only [A, B]; ring, norm_mul]
    exact mul_lt_of_lt_one_right hAa1 (hb1 1)
  have h1 : Summable fun n : ℤ ↦ ‖QCalculus.psi11Ratio A B q n * a 1 ^ n‖ :=
    QCalculus.summable_norm_ramanujan_psi11 hq1 hBa1 (ha1 1)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hB_lt)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hqA_lt)
  have h2 : Summable fun k : ℕ ↦ ‖qPochhammer (q / A) q k / qPochhammer q q k * a 2 ^ k‖ :=
    QCalculus.summable_norm_qBinomial_term (q / A) hq1 (ha1 2)
  have h3 : Summable fun l : ℕ ↦
      ‖qPochhammer (q / (a 0 * b 2)) q l / qPochhammer q q l * b 2 ^ l‖ :=
    QCalculus.summable_norm_qBinomial_term (q / (a 0 * b 2)) hq1 (hb1 2)
  have h23 : Summable fun kl : ℕ × ℕ ↦
      ‖qPochhammer (q / A) q kl.1 / qPochhammer q q kl.1 * a 2 ^ kl.1‖ *
        ‖qPochhammer (q / (a 0 * b 2)) q kl.2 / qPochhammer q q kl.2 * b 2 ^ kl.2‖ :=
    h2.mul_of_nonneg h3 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h123 := h1.mul_of_nonneg h23 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine h123.congr fun p ↦ ?_
  rcases p with ⟨n, k, l⟩
  simp only [tripleCoeff, norm_mul]
  ring

private lemma gasperIntegrand_eq_tsum_on_sphere {q : ℂ} {a b : Fin 3 → ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (ha0 : ∀ i, a i ≠ 0) (ha1 : ∀ i, ‖a i‖ < 1) (hb0 : ∀ i, b i ≠ 0)
    (hb1 : ∀ i, ‖b i‖ < 1) (hbal : ∏ i : Fin 3, a i * b i = q) {z : ℂ} (hz : ‖z‖ = 1) :
    gasperIntegrand q a b z =
      gasperC0 q a b *
        ∑' p : ℤ × ℕ × ℕ, tripleCoeff q a b p * z ^ (p.1 + (p.2.1 : ℤ) - p.2.2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  have hzinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  set A := a 2 * b 0
  set B := a 1 * a 2 * b 0 * b 1
  have hA0 : A ≠ 0 := mul_ne_zero (ha0 2) (hb0 0)
  have hB_eq : B = q / (a 0 * b 2) := bal_B_eq_div ha0 hb0 hbal
  have hqA_eq : q / A = a 0 * a 1 * b 1 * b 2 := bal_div_A_eq ha0 hb0 hbal
  have hB_lt : ‖B‖ < 1 :=
    norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one (ha1 1) (ha1 2)) (hb1 0)) (hb1 1)
  have hqA_lt : ‖q / A‖ < 1 := by
    rw [hqA_eq]
    exact norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one (ha1 0) (ha1 1)) (hb1 1)) (hb1 2)
  have ha1z_lt : ‖a 1 * z‖ < 1 := by simpa [norm_mul, hz] using ha1 1
  have ha2z_lt : ‖a 2 * z‖ < 1 := by simpa [norm_mul, hz] using ha1 2
  have hb2z_lt : ‖b 2 * z⁻¹‖ < 1 := by simpa [norm_mul, hzinv] using hb1 2
  have hb1z_lt : ‖b 1 * z⁻¹‖ < 1 := by simpa [norm_mul, hzinv] using hb1 1
  have hBa1z : ‖B‖ < ‖A * (a 1 * z)‖ := by
    have hpos : 0 < ‖A * (a 1 * z)‖ :=
      norm_pos_iff.mpr (mul_ne_zero hA0 (mul_ne_zero (ha0 1) hz0))
    rw [show B = A * (a 1 * z) * (b 1 * z⁻¹) by dsimp only [A, B]; field_simp [hz0], norm_mul]
    exact mul_lt_of_lt_one_right hpos hb1z_lt
  have hB_inf : qPochhammerInf B q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq1 hB_lt
  have hqA_inf : qPochhammerInf (q / A) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq1 hqA_lt
  have hq_inf : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have ha1b1_inf : qPochhammerInf (a 1 * b 1) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (norm_mul_lt_one (ha1 1) (hb1 1))
  have ha1z_inf : qPochhammerInf (z * a 1) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by rw [mul_comm]; exact ha1z_lt)
  have ha2z_inf : qPochhammerInf (z * a 2) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by rw [mul_comm]; exact ha2z_lt)
  have hb1z_inf : qPochhammerInf (b 1 * z⁻¹) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 hb1z_lt
  have hb2z_inf : qPochhammerInf (b 2 * z⁻¹) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 hb2z_lt
  have hram := QCalculus.tsum_ramanujan_psi11 hq0 hq1 hA0 hBa1z ha1z_lt hB_inf hqA_inf
  have hqb1 := QCalculus.tsum_qBinomial (q / A) hq1 ha2z_lt
  have hqb2 := QCalculus.tsum_qBinomial (q / (a 0 * b 2)) hq1 hb2z_lt
  have harg1 : A * (a 1 * z) = z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹ := by
    dsimp only [A]; rw [← hbal, Fin.prod_univ_three]; field_simp [ha0 0, hb0 1, hb0 2]
  have harg3 : B / (A * (a 1 * z)) = b 1 * z⁻¹ := by
    dsimp only [A, B]; field_simp [ha0 1, ha0 2, hb0 0, hz0]
  have harg4 : B / A = a 1 * b 1 := by dsimp only [A, B]; field_simp [ha0 2, hb0 0]
  have htheta_eq : qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹) /
      (qPochhammerInf (z * a 1) q * qPochhammerInf (b 1 * z⁻¹) q) =
      gasperC0 q a b * ∑' n : ℤ, QCalculus.psi11Ratio A B q n * (a 1 * z) ^ n := by
    rw [hram, qTheta_eq_qPochhammerInf_mul hq1, ← harg1, ← div_eq_mul_inv q (A * (a 1 * z)),
      harg3, harg4, mul_comm (a 1) z, gasperC0,
      show q * (a 0)⁻¹ * (b 2)⁻¹ = B by rw [hB_eq]; ring,
      show q * (a 2)⁻¹ * (b 0)⁻¹ = q / A by dsimp only [A]; ring]
    field_simp [hq_inf, ha1b1_inf, ha1z_inf, hb1z_inf, hB_inf, hqA_inf]
  have hbin1_eq : qPochhammerInf (z * q * (b 0)⁻¹) q / qPochhammerInf (z * a 2) q =
      ∑' k : ℕ, qPochhammer (q / A) q k / qPochhammer q q k * (a 2 * z) ^ k := by
    rw [hqb1, mul_comm z (a 2)]
    congr 2
    dsimp only [A]; field_simp [ha0 2, hb0 0]
  have hbin2_eq : qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q / qPochhammerInf (b 2 * z⁻¹) q =
      ∑' l : ℕ, qPochhammer (q / (a 0 * b 2)) q l / qPochhammer q q l * (b 2 * z⁻¹) ^ l := by
    rw [hqb2]
    congr 2
    field_simp [ha0 0, hb0 2]
  have hs1 : Summable fun n : ℤ ↦ ‖QCalculus.psi11Ratio A B q n * (a 1 * z) ^ n‖ :=
    QCalculus.summable_norm_ramanujan_psi11 hq1 hBa1z ha1z_lt hB_inf hqA_inf
  have hs2 : Summable fun k : ℕ ↦ ‖qPochhammer (q / A) q k / qPochhammer q q k * (a 2 * z) ^ k‖ :=
    QCalculus.summable_norm_qBinomial_term (q / A) hq1 ha2z_lt
  have hs3 : Summable fun l : ℕ ↦
      ‖qPochhammer (q / (a 0 * b 2)) q l / qPochhammer q q l * (b 2 * z⁻¹) ^ l‖ :=
    QCalculus.summable_norm_qBinomial_term (q / (a 0 * b 2)) hq1 hb2z_lt
  have hs23 : Summable fun kl : ℕ × ℕ ↦
      ‖(qPochhammer (q / A) q kl.1 / qPochhammer q q kl.1 * (a 2 * z) ^ kl.1) *
        (qPochhammer (q / (a 0 * b 2)) q kl.2 / qPochhammer q q kl.2 *
          (b 2 * z⁻¹) ^ kl.2)‖ := by
    simpa only [norm_mul] using
      hs2.mul_of_nonneg hs3 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  rw [gasperIntegrand_def]
  calc (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
          qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q)
      = (qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹) /
          (qPochhammerInf (z * a 1) q * qPochhammerInf (b 1 * z⁻¹) q)) *
          ((qPochhammerInf (z * q * (b 0)⁻¹) q / qPochhammerInf (z * a 2) q) *
            (qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q / qPochhammerInf (b 2 * z⁻¹) q)) := by
        field_simp [ha1z_inf, ha2z_inf, hb1z_inf, hb2z_inf]
    _ = gasperC0 q a b * ((∑' n : ℤ, QCalculus.psi11Ratio A B q n * (a 1 * z) ^ n) *
          ((∑' k : ℕ, qPochhammer (q / A) q k / qPochhammer q q k * (a 2 * z) ^ k) *
            (∑' l : ℕ, qPochhammer (q / (a 0 * b 2)) q l / qPochhammer q q l *
              (b 2 * z⁻¹) ^ l))) := by
        rw [htheta_eq, hbin1_eq, hbin2_eq, mul_assoc]
    _ = gasperC0 q a b *
          ∑' p : ℤ × ℕ × ℕ, tripleCoeff q a b p * z ^ (p.1 + (p.2.1 : ℤ) - p.2.2) := by
        rw [tsum_mul_tsum_of_summable_norm hs2 hs3, tsum_mul_tsum_of_summable_norm hs1 hs23]
        congr 1
        refine tsum_congr fun ⟨n, k, l⟩ ↦ ?_
        dsimp only [tripleCoeff, A, B]
        rw [mul_zpow (a 1) z n, mul_pow, mul_pow, inv_pow, ← zpow_natCast z k, ← zpow_natCast z l,
          zpow_sub₀ hz0, zpow_add₀ hz0, div_eq_mul_inv]
        ring

private lemma circleIntegral_zpow_div_two_pi_I (m : ℤ) :
    (∮ z in C(0, 1), (2 * π * Complex.I * z)⁻¹ * z ^ m) = if m = 0 then 1 else 0 := by
  have hcongr : (∮ z in C(0, 1), (2 * π * Complex.I * z)⁻¹ * z ^ m) =
      (2 * π * Complex.I)⁻¹ • ∮ z in C(0, 1), (z - 0) ^ (m - 1) := by
    rw [← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    have hz0 : z ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact zero_lt_one)
    rw [smul_eq_mul, sub_zero, zpow_sub₀ hz0, zpow_one, mul_inv]
    ring
  rw [hcongr, smul_eq_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, zero_sub, zpow_neg_one, sub_zero]
    have hinv := circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
    simp only [sub_zero] at hinv
    rw [hinv, inv_mul_cancel₀]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  · simp only [hm, ↓reduceIte]
    have hm1 : m - 1 ≠ -1 := by omega
    rw [circleIntegral.integral_sub_zpow_of_ne hm1 0 0 1, mul_zero]

private lemma contourIntegral_tsum_circle {q : ℂ} {a b : Fin 3 → ℂ}
    (hsum : Summable fun p : ℤ × ℕ × ℕ ↦ ‖tripleCoeff q a b p‖) :
    contourIntegral (circleCycle 0 1)
        (fun z ↦ ∑' p : ℤ × ℕ × ℕ,
          tripleCoeff q a b p * z ^ (p.1 + (p.2.1 : ℤ) - p.2.2)) =
      ∑' kl : ℕ × ℕ, tripleCoeff q a b ((kl.2 : ℤ) - kl.1, kl.1, kl.2) := by
  let term : ℤ × ℕ × ℕ → ℝ → ℂ := fun p θ ↦
    (2 * (Real.pi : ℂ))⁻¹ *
      (tripleCoeff q a b p * (circleMap 0 1 θ) ^ (p.1 + (p.2.1 : ℤ) - p.2.2))
  have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi0
  have hderiv : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ • ((2 * π * Complex.I * circleMap 0 1 θ)⁻¹ *
          ∑' p : ℤ × ℕ × ℕ, tripleCoeff q a b p *
            (circleMap 0 1 θ) ^ (p.1 + (p.2.1 : ℤ) - p.2.2)) =
        ∑' p : ℤ × ℕ × ℕ, term p θ := fun θ ↦ by
    have hcz : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_circleMap, smul_eq_mul, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term]
    field_simp [h2pi0, I_ne_zero, hcz]
  have hmeas : ∀ p : ℤ × ℕ × ℕ,
      MeasureTheory.AEStronglyMeasurable (term p)
        (MeasureTheory.volume.restrict (Icc 0 (2 * π))) := fun p ↦ by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_circleMap 0 1).zpow₀ _ fun θ ↦ Or.inl (circleMap_ne_center one_ne_zero)
  have hnorm_term : ∀ p : ℤ × ℕ × ℕ, ∀ θ : ℝ,
      ‖term p θ‖ₑ = ENNReal.ofReal ((2 * π)⁻¹ * ‖tripleCoeff q a b p‖) := fun p θ ↦ by
    have hcm : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    rw [← ofReal_norm]
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_zpow, hcm, one_zpow, mul_one, norm_inv,
      show (2 * (Real.pi : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  have hlint : (∑' p : ℤ × ℕ × ℕ, ∫⁻ θ in Icc 0 (2 * π), ‖term p θ‖ₑ) ≠ ⊤ := by
    have hterm_int : ∀ p : ℤ × ℕ × ℕ,
        (∫⁻ θ in Icc 0 (2 * π), ‖term p θ‖ₑ) = ENNReal.ofReal ‖tripleCoeff q a b p‖ := fun p ↦ by
      simp_rw [hnorm_term p]
      rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (norm_nonneg _)),
        mul_comm ((2 * π)⁻¹), mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', mul_one]
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hterm_val : ∀ p : ℤ × ℕ × ℕ,
      (∫ θ in Icc 0 (2 * π), term p θ) =
        if p.1 = (p.2.2 : ℤ) - p.2.1 then tripleCoeff q a b p else 0 := fun p ↦ by
    have hback : (∫ θ in Icc 0 (2 * π), term p θ) =
        tripleCoeff q a b p * ∮ z in C(0, 1), (2 * π * Complex.I * z)⁻¹ *
          z ^ (p.1 + (p.2.1 : ℤ) - p.2.2) := by
      have hterm_eq : ∀ θ : ℝ, term p θ = tripleCoeff q a b p *
          (deriv (circleMap 0 1) θ • ((2 * π * Complex.I * circleMap 0 1 θ)⁻¹ *
            (circleMap 0 1 θ) ^ (p.1 + (p.2.1 : ℤ) - p.2.2))) := fun θ ↦ by
        have hcz : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
        dsimp only [term]
        rw [deriv_circleMap, smul_eq_mul]
        field_simp [h2pi0, I_ne_zero, hcz]
      simp_rw [hterm_eq]
      rw [MeasureTheory.integral_const_mul, circleIntegral_def_Icc]
    rw [hback, circleIntegral_zpow_div_two_pi_I]
    by_cases hp : p.1 = (p.2.2 : ℤ) - p.2.1
    · simp [hp]
    · have hp' : p.1 + (p.2.1 : ℤ) - p.2.2 ≠ 0 := by omega
      simp [hp, hp']
  rw [contourIntegral_circleCycle, circleIntegral_def_Icc]
  simp_rw [hderiv]
  rw [MeasureTheory.integral_tsum hmeas hlint]
  simp_rw [hterm_val]
  let g : (ℕ × ℕ) × ℤ → ℂ := fun x ↦
    if x.2 = (x.1.2 : ℤ) - x.1.1 then tripleCoeff q a b (x.2, x.1.1, x.1.2) else 0
  have hg_sum : Summable g := by
    have heq := (Equiv.prodComm (ℕ × ℕ) ℤ).summable_iff.mpr hsum
    refine Summable.of_norm_bounded heq fun x ↦ ?_
    rcases x with ⟨⟨k, l⟩, n⟩
    dsimp only [g, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
    split_ifs <;> simp
  have hg_inner : ∀ kl : ℕ × ℕ, Summable fun n : ℤ ↦ g (kl, n) := fun kl ↦ by
    refine summable_of_ne_finset_zero (s := {(kl.2 : ℤ) - kl.1}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    dsimp only [g]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have hswap : (∑' p : ℤ × ℕ × ℕ, if p.1 = (p.2.2 : ℤ) - p.2.1 then tripleCoeff q a b p else 0) =
      ∑' x : (ℕ × ℕ) × ℤ, g x :=
    ((Equiv.prodComm (ℕ × ℕ) ℤ).tsum_eq fun p : ℤ × ℕ × ℕ ↦
      if p.1 = (p.2.2 : ℤ) - p.2.1 then tripleCoeff q a b p else 0).symm
  rw [hswap, hg_sum.tsum_prod' hg_inner]
  refine tsum_congr fun kl ↦ ?_
  dsimp only [g]
  exact tsum_ite_eq ((kl.2 : ℤ) - kl.1) (fun n ↦ tripleCoeff q a b (n, kl.1, kl.2))

/-! ### Bilateral reduction and Heine transformation -/

private lemma psi11Ratio_sub_eq {A B q : ℂ} (hq0 : q ≠ 0) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : ∀ n : ℤ, 1 - A * q ^ n ≠ 0) (hB : ∀ n : ℤ, 1 - B * q ^ n ≠ 0) (l k : ℕ) :
    QCalculus.psi11Ratio A B q ((l : ℤ) - k) =
      (qPochhammer A q l / qPochhammer B q l) *
        (qPochhammer (q / (B * q ^ l)) q k / qPochhammer (q / (A * q ^ l)) q k) *
        (B / A) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, QCalculus.psi11Ratio_ofNat, qPochhammer_zero, div_one,
      pow_zero, mul_one]
  | succ k ih =>
    set n : ℤ := (l : ℤ) - (k + 1 : ℕ)
    have hn1 : n + 1 = (l : ℤ) - k := by dsimp only [n]; push_cast; ring
    have hstep := QCalculus.psi11Ratio_add_one hq0 (fun _ ↦ hA n) (fun _ ↦ hB n)
    rw [hn1, ih] at hstep
    have h1A : 1 - A * q ^ n ≠ 0 := hA n
    have h1B : 1 - B * q ^ n ≠ 0 := hB n
    have hqn0 : q ^ n ≠ 0 := zpow_ne_zero n hq0
    have hql0 : q ^ l ≠ 0 := pow_ne_zero l hq0
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
    have hrat : (1 - B * q ^ n) / (1 - A * q ^ n) =
        (B / A) * ((1 - (q / (B * q ^ l)) * q ^ k) / (1 - (q / (A * q ^ l)) * q ^ k)) := by
      have hqn_eq : q ^ n = q ^ l * (q ^ k * q)⁻¹ := by
        dsimp only [n]
        rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, pow_succ, div_eq_mul_inv]
      have hB_fac : 1 - B * q ^ n = -(B * q ^ n) * (1 - (q / (B * q ^ l)) * q ^ k) := by
        rw [hqn_eq]
        field_simp [hq0, hB0, hql0, hqk0]
        ring
      have hA_fac : 1 - A * q ^ n = -(A * q ^ n) * (1 - (q / (A * q ^ l)) * q ^ k) := by
        rw [hqn_eq]
        field_simp [hq0, hA0, hql0, hqk0]
        ring
      rw [hB_fac, hA_fac]
      field_simp [hA0, hB0, hqn0]
    have hinv_step : QCalculus.psi11Ratio A B q n =
        QCalculus.psi11Ratio A B q n * ((1 - A * q ^ n) / (1 - B * q ^ n)) *
          ((1 - B * q ^ n) / (1 - A * q ^ n)) := by
      rw [mul_assoc, div_mul_div_comm, mul_comm (1 - A * q ^ n),
        div_self (mul_ne_zero h1B h1A), mul_one]
    rw [hinv_step, ← hstep, hrat, qPochhammer_succ (q / (B * q ^ l)) q k,
      qPochhammer_succ (q / (A * q ^ l)) q k, pow_succ (B / A) k]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private lemma heine_collapsed_term_eq {q : ℂ} {a b : Fin 3 → ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hsep : ∀ i j : Fin 3, ∀ k : ℤ, a i * b j ≠ q ^ k) (m r : ℕ) :
    (qPochhammer (a 2 * b 0) q (m + r) / qPochhammer q q (m + r) * (a 1 * b 2) ^ (m + r)) *
        ((qPochhammerInf (q / (a 2 * b 0)) q *
            qPochhammerInf (q / (a 1 * b 0 * q ^ (m + r))) q) /
          (qPochhammerInf (q / (a 2 * b 0 * q ^ (m + r))) q *
            qPochhammerInf (a 2 * b 1) q)) *
        ((qPochhammer ((q ^ (m + r))⁻¹) q m * qPochhammer (a 2 * b 1) q m /
            (qPochhammer q q m * qPochhammer (q / (a 1 * b 0 * q ^ (m + r))) q m)) *
          (q / (a 2 * b 0)) ^ m) =
      factorTerm q a b m r := by
  set A := a 2 * b 0
  have hA0 : A ≠ 0 := mul_ne_zero (ha0 2) (hb0 0)
  have ha1b0_0 : a 1 * b 0 ≠ 0 := mul_ne_zero (ha0 1) (hb0 0)
  have hA_zpow : ∀ n : ℤ, 1 - A * q ^ n ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq0 (fun n ↦ hsep 2 0 n)
  have ha1b0_zpow : ∀ n : ℤ, 1 - a 1 * b 0 * q ^ n ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq0 (fun n ↦ hsep 1 0 n)
  have hsplit_A : qPochhammerInf (q / (A * q ^ (m + r))) q =
      qPochhammer ((q / A) * (q ^ (m + r))⁻¹) q (m + r) * qPochhammerInf (q / A) q := by
    have h1 := qPochhammerInf_eq_qPochhammer_mul hq1 (q / (A * q ^ (m + r))) (m + r)
    have harg1 : q / (A * q ^ (m + r)) = (q / A) * (q ^ (m + r))⁻¹ := by
      field_simp [hA0, pow_ne_zero (m + r) hq0]
    have harg2 : q / (A * q ^ (m + r)) * q ^ (m + r) = q / A := by
      field_simp [hA0, pow_ne_zero (m + r) hq0]
    rw [harg2] at h1
    calc qPochhammerInf (q / (A * q ^ (m + r))) q
        = qPochhammer (q / (A * q ^ (m + r))) q (m + r) * qPochhammerInf (q / A) q := h1
      _ = qPochhammer ((q / A) * (q ^ (m + r))⁻¹) q (m + r) * qPochhammerInf (q / A) q := by
          rw [harg1]
  have hrev_A := QCalculus.qPochhammer_mul_inv_pow_eq hq0 (div_ne_zero hq0 hA0) (m + r)
  rw [show q / (q / A) = A by field_simp [hq0, hA0]] at hrev_A
  have hsplit_m : qPochhammerInf (q / (a 1 * b 0 * q ^ (m + r))) q =
      qPochhammer (q / (a 1 * b 0 * q ^ (m + r))) q m *
        qPochhammerInf (q / (a 1 * b 0 * q ^ r)) q := by
    have h1 := qPochhammerInf_eq_qPochhammer_mul hq1 (q / (a 1 * b 0 * q ^ (m + r))) m
    have harg : q / (a 1 * b 0 * q ^ (m + r)) * q ^ m = q / (a 1 * b 0 * q ^ r) := by
      rw [pow_add]; field_simp [ha1b0_0, pow_ne_zero m hq0, pow_ne_zero r hq0]
    rwa [harg] at h1
  have hsplit_r : qPochhammerInf (q / (a 1 * b 0 * q ^ r)) q =
      qPochhammer ((q / (a 1 * b 0)) * (q ^ r)⁻¹) q r * qPochhammerInf (q / (a 1 * b 0)) q := by
    have h1 := qPochhammerInf_eq_qPochhammer_mul hq1 (q / (a 1 * b 0 * q ^ r)) r
    have harg1 : q / (a 1 * b 0 * q ^ r) = (q / (a 1 * b 0)) * (q ^ r)⁻¹ := by
      field_simp [ha1b0_0, pow_ne_zero r hq0]
    have harg2 : q / (a 1 * b 0 * q ^ r) * q ^ r = q / (a 1 * b 0) := by
      field_simp [ha1b0_0, pow_ne_zero r hq0]
    rw [harg2] at h1
    calc qPochhammerInf (q / (a 1 * b 0 * q ^ r)) q
        = qPochhammer (q / (a 1 * b 0 * q ^ r)) q r * qPochhammerInf (q / (a 1 * b 0)) q := h1
      _ = qPochhammer ((q / (a 1 * b 0)) * (q ^ r)⁻¹) q r *
            qPochhammerInf (q / (a 1 * b 0)) q := by
          rw [harg1]
  have hrev_r := QCalculus.qPochhammer_mul_inv_pow_eq hq0 (div_ne_zero hq0 ha1b0_0) r
  rw [show q / (q / (a 1 * b 0)) = a 1 * b 0 by field_simp [hq0, ha1b0_0]] at hrev_r
  have hqqr_ne : qPochhammer q q r ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 r
  have hinv_mr := QCalculus.qPochhammer_inv_pow_eq hq0 (Nat.le_add_right m r) (by
    rw [Nat.add_sub_cancel_left]; exact hqqr_ne)
  rw [Nat.add_sub_cancel_left] at hinv_mr
  have hqA_inf : qPochhammerInf (q / A) q ≠ 0 :=
    qPochhammerInf_ne_zero hq1 fun k hk ↦ by
      have h0 := hA_zpow (-(k : ℤ) - 1)
      have hm1 : A * q ^ (-(k : ℤ) - 1) = 1 := by
        rw [zpow_sub₀ hq0, zpow_neg, zpow_natCast, zpow_one]
        calc A * ((q ^ k)⁻¹ / q) = ((q / A) * q ^ k)⁻¹ := by
              field_simp [hq0, hA0, pow_ne_zero k hq0]
          _ = 1 := by rw [hk, inv_one]
      rw [hm1, sub_self] at h0
      exact h0 rfl
  have hA_poch : qPochhammer A q (m + r) ≠ 0 := qPochhammer_ne_zero_of_all_zpow hA_zpow (m + r)
  have ha1b0_m_poch : qPochhammer (q / (a 1 * b 0 * q ^ (m + r))) q m ≠ 0 :=
    qPochhammer_div_pow_ne_zero hq0 ha1b0_0 ha1b0_zpow (m + r) m
  have hqqmr_ne : qPochhammer q q (m + r) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (m + r)
  have hqqm_ne : qPochhammer q q m ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 m
  have ha2b1_inf : qPochhammerInf (a 2 * b 1) q ≠ 0 :=
    qPochhammerInf_ne_zero hq1 fun k hk ↦ by
      have h0 := hsep 2 1 (-(k : ℤ))
      rw [zpow_neg, zpow_natCast] at h0
      exact h0 (eq_inv_of_mul_eq_one_left hk)
  have hqch_mr : q ^ ((m + r + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
  have hqch_r : q ^ ((r + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
  have hqmrm : q ^ ((m + r) * m) ≠ 0 := pow_ne_zero _ hq0
  have hqA_pow : (q / A) ^ (m + r) ≠ 0 := pow_ne_zero _ (div_ne_zero hq0 hA0)
  have hneg1_mr : (-1 : ℂ) ^ (m + r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hqA_eq : q / (a 1 * b 0) = q * (a 1)⁻¹ * (b 0)⁻¹ := by field_simp [ha0 1, hb0 0]
  have hpow_q : q ^ ((m + r + 1).choose 2) * q ^ m.choose 2 =
      q ^ ((r + 1).choose 2) * q ^ ((m + r) * m) := by
    rw [← pow_add, ← pow_add, choose_two_add_eq]
  rw [hsplit_A, hrev_A, hsplit_m, hsplit_r, hrev_r, hinv_mr]
  dsimp only [factorTerm, gasperC1]
  rw [← hqA_eq]
  simp only [div_pow]
  field_simp [hqA_inf, hA_poch, ha1b0_m_poch, hqqmr_ne, hqqm_ne, hqqr_ne, ha2b1_inf,
    hqch_mr, hqch_r, hqmrm, hqA_pow, hneg1_mr, hA0, ha1b0_0, ha0 1, ha0 2, hb0 0, hb0 2, hq0]
  dsimp only [A]
  simp only [mul_pow, pow_add]
  linear_combination (q ^ r * q ^ m * (a 1 ^ m * a 1 ^ r) * (a 2 ^ m * a 2 ^ r) *
    (b 0 ^ m * b 0 ^ r) * (b 2 ^ m * b 2 ^ r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ m) *
    qPochhammer (a 1 * b 0) q r * qPochhammer (a 2 * b 1) q m *
    qPochhammerInf (q / (a 1 * b 0)) q) * hpow_q

private lemma inner_k_tsum_eq {q : ℂ} {a b : Fin 3 → ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (ha1 : ∀ i, ‖a i‖ < 1) (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, ‖b i‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q) (hsep : ∀ i j : Fin 3, ∀ k : ℤ, a i * b j ≠ q ^ k)
    (l : ℕ) :
    (∑' k : ℕ, tripleCoeff q a b ((l : ℤ) - k, k, l)) =
      ∑ m ∈ Finset.range (l + 1), factorTerm q a b m (l - m) := by
  set A := a 2 * b 0
  set B := a 1 * a 2 * b 0 * b 1
  have hA0 : A ≠ 0 := mul_ne_zero (ha0 2) (hb0 0)
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (ha0 1) (ha0 2)) (hb0 0)) (hb0 1)
  have ha1b0_0 : a 1 * b 0 ≠ 0 := mul_ne_zero (ha0 1) (hb0 0)
  have hB_eq : B = q / (a 0 * b 2) := bal_B_eq_div ha0 hb0 hbal
  have hqA_eq : q / A = a 0 * a 1 * b 1 * b 2 := bal_div_A_eq ha0 hb0 hbal
  have hA_zpow : ∀ n : ℤ, 1 - A * q ^ n ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq0 (fun n ↦ hsep 2 0 n)
  have hB_zpow : ∀ n : ℤ, 1 - B * q ^ n ≠ 0 := by
    rw [hB_eq]
    exact one_sub_div_mul_zpow_ne_zero hq0 (mul_ne_zero (ha0 0) (hb0 2)) (fun n ↦ hsep 0 2 n)
  have ha1b0_zpow : ∀ n : ℤ, 1 - a 1 * b 0 * q ^ n ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq0 (fun n ↦ hsep 1 0 n)
  have hBl_ne : qPochhammer B q l ≠ 0 := qPochhammer_ne_zero_of_all_zpow hB_zpow l
  have hterm : ∀ k : ℕ, tripleCoeff q a b ((l : ℤ) - k, k, l) =
      (qPochhammer A q l / qPochhammer q q l * (a 1 * b 2) ^ l) *
        ((qPochhammer (q / (B * q ^ l)) q k * qPochhammer (q / A) q k /
            (qPochhammer q q k * qPochhammer (q / (A * q ^ l)) q k)) *
          (a 2 * b 1) ^ k) := fun k ↦ by
    dsimp only [tripleCoeff]
    rw [← hB_eq, psi11Ratio_sub_eq hq0 hA0 hB0 hA_zpow hB_zpow l k,
      zpow_sub₀ (ha0 1), zpow_natCast, zpow_natCast, show B / A = a 1 * b 1 by
        dsimp only [A, B]; field_simp [ha0 2, hb0 0]]
    rw [mul_pow, mul_pow, mul_pow]
    field_simp [hBl_ne, ha0 1]
    ring
  simp_rw [hterm, tsum_mul_left, ← QCalculus.phi21_eq_tsum]
  have hqA_lt : ‖q / A‖ < 1 := by
    rw [hqA_eq]
    exact norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one (ha1 0) (ha1 1)) (hb1 1)) (hb1 2)
  have hc_ne : ∀ k : ℕ, (q / (A * q ^ l)) * q ^ k ≠ 1 := fun k hk ↦ by
    have h0 := hA_zpow ((l : ℤ) - k - 1)
    have hmul : A * q ^ ((l : ℤ) - k - 1) = 1 := by
      have hql : q ^ (l : ℤ) ≠ 0 := zpow_ne_zero l hq0
      have hqk : q ^ (k : ℤ) ≠ 0 := zpow_ne_zero k hq0
      rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, zpow_one]
      calc A * (q ^ l / q ^ k / q) = ((q / (A * q ^ l)) * q ^ k)⁻¹ := by
            field_simp [hq0, hA0, hql, hqk]
        _ = 1 := by rw [hk, inv_one]
    rw [hmul, sub_self] at h0
    exact h0 rfl
  have haz_eq : (q / (B * q ^ l)) * (a 2 * b 1) = q / (a 1 * b 0 * q ^ l) := by
    dsimp only [B]; field_simp [ha0 1, ha0 2, hb0 0, hb0 1, pow_ne_zero l hq0]
  have haz_ne : ∀ k : ℕ, (q / (B * q ^ l)) * (a 2 * b 1) * q ^ k ≠ 1 := fun k hk ↦ by
    rw [haz_eq] at hk
    have h0 := ha1b0_zpow ((l : ℤ) - k - 1)
    have hmul : a 1 * b 0 * q ^ ((l : ℤ) - k - 1) = 1 := by
      have hql : q ^ (l : ℤ) ≠ 0 := zpow_ne_zero l hq0
      have hqk : q ^ (k : ℤ) ≠ 0 := zpow_ne_zero k hq0
      rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, zpow_one]
      calc a 1 * b 0 * (q ^ l / q ^ k / q) = ((q / (a 1 * b 0 * q ^ l)) * q ^ k)⁻¹ := by
            field_simp [hq0, ha1b0_0, hql, hqk]
        _ = 1 := by rw [hk, inv_one]
    rw [hmul, sub_self] at h0
    exact h0 rfl
  have hheine := QCalculus.heine_first_transform (q / (B * q ^ l)) hq1
    (norm_mul_lt_one (ha1 2) (hb1 1)) hqA_lt (div_ne_zero hq0 hA0) hc_ne haz_ne
  rw [haz_eq, show (q / (A * q ^ l)) / (q / A) = (q ^ l)⁻¹ by
    field_simp [hq0, hA0, pow_ne_zero l hq0],
    QCalculus.phi21_inv_pow_eq_sum_range hq0 l] at hheine
  rw [hheine, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsplit : m + (l - m) = l := Nat.add_sub_cancel' hml
  have hcol := heine_collapsed_term_eq hq0 hq1 ha0 hb0 hsep m (l - m)
  rw [hsplit] at hcol
  exact hcol

/-! ### Main theorem -/

/-- Evaluation of the specialized Gasper contour integral on the unit circle under generic
unit-disk parameter bounds, the balancing condition $\prod_i a_i b_i = q$, and pole separation
$a_i b_j \notin q^{\mathbb{Z}}$. -/
theorem gasperIntegral_circle_generic {q : ℂ} {a b : Fin 3 → ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (ha1 : ∀ i, ‖a i‖ < 1)
    (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, ‖b i‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : ∀ i j : Fin 3, ∀ k : ℤ, a i * b j ≠ q ^ k) :
    contourIntegral (circleCycle 0 1) (gasperIntegrand q a b) = gasperRHS q a b := by
  have hsum := summable_norm_tripleCoeff hq1 ha0 ha1 hb0 hb1 hbal
  have hcongr : EqOn (gasperIntegrand q a b)
      (fun z ↦ gasperC0 q a b * ∑' p : ℤ × ℕ × ℕ,
        tripleCoeff q a b p * z ^ (p.1 + (p.2.1 : ℤ) - p.2.2))
      (Cycle.trace (circleCycle 0 1)) := fun z hz ↦ by
    rw [Cycle.trace_circleCycle, abs_one, mem_sphere_zero_iff_norm] at hz
    exact gasperIntegrand_eq_tsum_on_sphere hq0 hq1 ha0 ha1 hb0 hb1 hbal hz
  have hstep1 : contourIntegral (circleCycle 0 1) (gasperIntegrand q a b) =
      gasperC0 q a b * ∑' kl : ℕ × ℕ, tripleCoeff q a b ((kl.2 : ℤ) - kl.1, kl.1, kl.2) := by
    rw [contourIntegral_congr hcongr, contourIntegral_const_mul, contourIntegral_tsum_circle hsum]
  have hdiag_inj : Function.Injective fun kl : ℕ × ℕ ↦ ((kl.2 : ℤ) - kl.1, kl.1, kl.2) := by
    intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  have hdiag_sum : Summable fun kl : ℕ × ℕ ↦ tripleCoeff q a b ((kl.2 : ℤ) - kl.1, kl.1, kl.2) :=
    (hsum.comp_injective hdiag_inj).of_norm
  have hswap1 : (∑' kl : ℕ × ℕ, tripleCoeff q a b ((kl.2 : ℤ) - kl.1, kl.1, kl.2)) =
      ∑' l : ℕ, ∑' k : ℕ, tripleCoeff q a b ((l : ℤ) - k, k, l) := by
    have hdiag_swap : Summable fun kl : ℕ × ℕ ↦
        tripleCoeff q a b (((Equiv.prodComm ℕ ℕ kl).1 : ℤ) - (Equiv.prodComm ℕ ℕ kl).2,
          (Equiv.prodComm ℕ ℕ kl).2, (Equiv.prodComm ℕ ℕ kl).1) :=
      hdiag_sum.congr fun ⟨k, l⟩ ↦ by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    have hsum' : Summable fun lk : ℕ × ℕ ↦ tripleCoeff q a b ((lk.1 : ℤ) - lk.2, lk.2, lk.1) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mp hdiag_swap
    have hinner : ∀ l : ℕ, Summable fun k : ℕ ↦ tripleCoeff q a b ((l : ℤ) - k, k, l) := fun l ↦
      hsum'.comp_injective (i := fun k ↦ (l, k)) fun k₁ k₂ h ↦ (Prod.mk.inj h).2
    calc (∑' kl : ℕ × ℕ, tripleCoeff q a b ((kl.2 : ℤ) - kl.1, kl.1, kl.2))
        = ∑' kl : ℕ × ℕ,
            tripleCoeff q a b (((Equiv.prodComm ℕ ℕ kl).1 : ℤ) - (Equiv.prodComm ℕ ℕ kl).2,
              (Equiv.prodComm ℕ ℕ kl).2, (Equiv.prodComm ℕ ℕ kl).1) := by
          refine tsum_congr fun ⟨k, l⟩ ↦ ?_
          simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      _ = ∑' lk : ℕ × ℕ, tripleCoeff q a b ((lk.1 : ℤ) - lk.2, lk.2, lk.1) :=
          (Equiv.prodComm ℕ ℕ).tsum_eq
            (fun lk : ℕ × ℕ ↦ tripleCoeff q a b ((lk.1 : ℤ) - lk.2, lk.2, lk.1))
      _ = ∑' l : ℕ, ∑' k : ℕ, tripleCoeff q a b ((l : ℤ) - k, k, l) :=
          hsum'.tsum_prod' hinner
  have hfm_sum : Summable fun m : ℕ ↦
      ‖qPochhammer (a 2 * b 1) q m / qPochhammer q q m * (a 1 * b 2) ^ m‖ :=
    QCalculus.summable_norm_qBinomial_term (a 2 * b 1) hq1 (norm_mul_lt_one (ha1 1) (hb1 2))
  have hfr_sum : Summable fun r : ℕ ↦
      ‖qPochhammer (a 1 * b 0) q r / qPochhammer q q r * (a 2 * b 2) ^ r‖ :=
    QCalculus.summable_norm_qBinomial_term (a 1 * b 0) hq1 (norm_mul_lt_one (ha1 2) (hb1 2))
  have hfac_sum : Summable fun p : ℕ × ℕ ↦ factorTerm q a b p.1 p.2 := by
    have hprod := hfm_sum.mul_of_nonneg hfr_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod' := hprod.mul_left ‖gasperC1 q a b‖
    refine Summable.of_norm_bounded hprod' fun p ↦ ?_
    have hnorm : ‖factorTerm q a b p.1 p.2‖ =
        ‖gasperC1 q a b‖ *
          (‖qPochhammer (a 2 * b 1) q p.1 / qPochhammer q q p.1 * (a 1 * b 2) ^ p.1‖ *
            ‖qPochhammer (a 1 * b 0) q p.2 / qPochhammer q q p.2 * (a 2 * b 2) ^ p.2‖) := by
      dsimp only [factorTerm]
      rw [norm_mul, norm_mul]
      ring
    exact hnorm.le
  let φ : ℕ × ℕ ≃ (l : ℕ) × Fin (l + 1) :=
    { toFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      invFun := fun x ↦ (x.2.1, x.1 - x.2.1)
      left_inv := fun p ↦ Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)
      right_inv := fun x ↦ by
        rcases x with ⟨l, m⟩
        have hm : (m : ℕ) ≤ l := Nat.lt_succ_iff.mp m.isLt
        exact Sigma.ext (Nat.add_sub_cancel' hm)
          ((Fin.heq_ext_iff (congrArg (· + 1) (Nat.add_sub_cancel' hm))).mpr rfl) }
  have hreidx : (∑' l : ℕ, ∑ m ∈ Finset.range (l + 1), factorTerm q a b m (l - m)) =
      ∑' p : ℕ × ℕ, factorTerm q a b p.1 p.2 := by
    have hsig_sum :
        Summable fun x : (l : ℕ) × Fin (l + 1) ↦ factorTerm q a b x.2.1 (x.1 - x.2.1) :=
      φ.symm.summable_iff.mpr hfac_sum
    have hsig_in : ∀ l : ℕ, Summable fun m : Fin (l + 1) ↦ factorTerm q a b m.1 (l - m.1) :=
      fun _ ↦ Summable.of_finite
    calc (∑' l : ℕ, ∑ m ∈ Finset.range (l + 1), factorTerm q a b m (l - m))
        = ∑' l : ℕ, ∑ m : Fin (l + 1), factorTerm q a b m.1 (l - m.1) := by
          refine tsum_congr fun l ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range (fun m ↦ factorTerm q a b m (l - m)) (l + 1)]
      _ = ∑' l : ℕ, ∑' m : Fin (l + 1), factorTerm q a b m.1 (l - m.1) := by
          refine tsum_congr fun l ↦ ?_
          rw [tsum_fintype]
      _ = ∑' x : (l : ℕ) × Fin (l + 1), factorTerm q a b x.2.1 (x.1 - x.2.1) :=
          (hsig_sum.tsum_sigma' hsig_in).symm
      _ = ∑' p : ℕ × ℕ, factorTerm q a b (φ p).2.1 ((φ p).1 - (φ p).2.1) :=
          (φ.tsum_eq fun x : (l : ℕ) × Fin (l + 1) ↦
            factorTerm q a b x.2.1 (x.1 - x.2.1)).symm
      _ = ∑' p : ℕ × ℕ, factorTerm q a b p.1 p.2 := by
          refine tsum_congr fun p ↦ ?_
          change factorTerm q a b p.1 (p.1 + p.2 - p.1) = factorTerm q a b p.1 p.2
          rw [Nat.add_sub_cancel_left]
  have hfac_eval : (∑' p : ℕ × ℕ, factorTerm q a b p.1 p.2) =
      gasperC1 q a b *
        ((qPochhammerInf (q * (a 0)⁻¹ * (b 0)⁻¹) q / qPochhammerInf (a 1 * b 2) q) *
          (qPochhammerInf (q * (a 0)⁻¹ * (b 1)⁻¹) q / qPochhammerInf (a 2 * b 2) q)) := by
    have hqbin_m := QCalculus.tsum_qBinomial (a 2 * b 1) hq1 (norm_mul_lt_one (ha1 1) (hb1 2))
    have hqbin_r := QCalculus.tsum_qBinomial (a 1 * b 0) hq1 (norm_mul_lt_one (ha1 2) (hb1 2))
    have harg_m : a 2 * b 1 * (a 1 * b 2) = q * (a 0)⁻¹ * (b 0)⁻¹ := by
      rw [← hbal, Fin.prod_univ_three]; field_simp [ha0 0, hb0 0]
    have harg_r : a 1 * b 0 * (a 2 * b 2) = q * (a 0)⁻¹ * (b 1)⁻¹ := by
      rw [← hbal, Fin.prod_univ_three]; field_simp [ha0 0, hb0 1]
    rw [harg_m] at hqbin_m
    rw [harg_r] at hqbin_r
    have heq_mul : (∑' p : ℕ × ℕ, factorTerm q a b p.1 p.2) =
        gasperC1 q a b * ∑' p : ℕ × ℕ,
          (qPochhammer (a 2 * b 1) q p.1 / qPochhammer q q p.1 * (a 1 * b 2) ^ p.1) *
            (qPochhammer (a 1 * b 0) q p.2 / qPochhammer q q p.2 * (a 2 * b 2) ^ p.2) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p ↦ by dsimp only [factorTerm]; ring
    rw [heq_mul, ← tsum_mul_tsum_of_summable_norm hfm_sum hfr_sum, hqbin_m, hqbin_r]
  rw [hstep1, hswap1, tsum_congr (inner_k_tsum_eq hq0 hq1 ha0 ha1 hb0 hb1 hbal hsep),
    hreidx, hfac_eval, gasperRHS_def]
  dsimp only [gasperC0, gasperC1]
  have hq_inf : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have ha1b1_inf : qPochhammerInf (a 1 * b 1) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (norm_mul_lt_one (ha1 1) (hb1 1))
  have ha2b1_inf : qPochhammerInf (a 2 * b 1) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (norm_mul_lt_one (ha1 2) (hb1 1))
  have ha1b2_inf : qPochhammerInf (a 1 * b 2) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (norm_mul_lt_one (ha1 1) (hb1 2))
  have ha2b2_inf : qPochhammerInf (a 2 * b 2) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq1 (norm_mul_lt_one (ha1 2) (hb1 2))
  field_simp [hq_inf, ha1b1_inf, ha2b1_inf, ha1b2_inf, ha2b2_inf]

end Papers.arxiv_2606_29409
