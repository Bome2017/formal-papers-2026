module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.Summation

/-!
# Ramanujan Theta Functions and Preliminary Identities

This module formalizes Section 2 of Dipika Sarkar, S. N. Fathima, and M. P. Thejitha,
*Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`),
building on `TauCeti.qPochhammerInf` and `QCalculus` identities from
`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`, `PaperLib.Analysis.QCalculus.QGauss`,
and `PaperLib.Analysis.QCalculus.Summation`.

## Main declarations

* `Papers.arxiv_2607_13600.ramanujanTheta`: Ramanujan's general two-variable theta function
  $f(a, b) = \sum_{n=-\infty}^\infty a^{n(n+1)/2} b^{n(n-1)/2}$.
* `Papers.arxiv_2607_13600.ramanujanPhi`, `Papers.arxiv_2607_13600.ramanujanPsi`,
  `Papers.arxiv_2607_13600.ramanujanFNeg`, `Papers.arxiv_2607_13600.ramanujanChi`:
  Ramanujan's univariate theta functions $\phi(q)$, $\psi(q)$, $f(-q)$, and $\chi(q)$.
* `Papers.arxiv_2607_13600.ramanujanTheta_eq_qPochhammerInf`: Jacobi's triple product identity
  $f(a, b) = (-a, -b, ab; ab)_\infty$.
* `Papers.arxiv_2607_13600.ramanujanTheta_even_odd_decomp`: Lemma 2.1,
  $f(a, b) = f(a^3 b, a b^3) + a f(b/a, a^5 b^3)$.
* `Papers.arxiv_2607_13600.ramanujanTheta_mul_psi` and
  `Papers.arxiv_2607_13600.ramanujanTheta_mul_neg`: Lemma 2.2,
  $f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(ab)$ and $f(a, b) f(-a, -b) = f(-a^2, -b^2) \phi(-ab)$.
* `Papers.arxiv_2607_13600.ramanujanTheta_sq`: Lemma 2.3,
  $f(a, b)^2 = f(a^2, b^2) \phi(ab) + 2 a f(b/a, a^3 b) \psi(a^2 b^2)$.

## Source correspondence

* Section 1: `qPochhammerInf₂`, `qPochhammerInf₃`.
* Section 2: `ramanujanTheta`, `ramanujanTheta_eq_qPochhammerInf`.
* Section 2 (`\label{a2.1}`–`\label{a2.3}`): `ramanujanPhi`, `ramanujanPsi`, `ramanujanFNeg`,
  `ramanujanChi` and their series/product forms.
* Lemma 2.1 (`\label{al2.1}`, `\label{a2.4}`–`\label{a2.5}`): `ramanujanTheta_add_neg`,
  `ramanujanTheta_sub_neg`, `ramanujanTheta_even_odd_decomp`.
* Lemma 2.2 (`\label{al2.2}`, `\label{a2.6}`–`\label{a2.7}`): `ramanujanTheta_mul_psi`,
  `ramanujanTheta_mul_neg`.
* Lemma 2.3: `ramanujanTheta_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators
open TauCeti

/-! ### Multi-parameter infinite $q$-Pochhammer products -/

/-- Two-parameter shorthand $(a, b; q)_\infty = (a; q)_\infty (b; q)_\infty$. -/
@[expose] noncomputable def qPochhammerInf₂ {𝕜 : Type*} [NormedField 𝕜] (a b q : 𝕜) : 𝕜 :=
  qPochhammerInf a q * qPochhammerInf b q

/-- Three-parameter shorthand $(a, b, c; q)_\infty = (a; q)_\infty (b; q)_\infty (c; q)_\infty$. -/
@[expose] noncomputable def qPochhammerInf₃ {𝕜 : Type*} [NormedField 𝕜] (a b c q : 𝕜) : 𝕜 :=
  qPochhammerInf a q * qPochhammerInf b q * qPochhammerInf c q

/-- Unfolding lemma for `qPochhammerInf₂`. -/
theorem qPochhammerInf₂_def {𝕜 : Type*} [NormedField 𝕜] (a b q : 𝕜) :
    qPochhammerInf₂ a b q = qPochhammerInf a q * qPochhammerInf b q :=
  rfl

/-- Unfolding lemma for `qPochhammerInf₃`. -/
theorem qPochhammerInf₃_def {𝕜 : Type*} [NormedField 𝕜] (a b c q : 𝕜) :
    qPochhammerInf₃ a b c q = qPochhammerInf a q * qPochhammerInf b q * qPochhammerInf c q :=
  rfl

/-! ### Triangular exponents -/

/-- The nonnegative integer triangular exponent $n(n + 1) / 2$ for $n \in \mathbb{Z}$. -/
@[expose] def triPos : ℤ → ℕ
  | .ofNat n => n * (n + 1) / 2
  | .negSucc n => n * (n + 1) / 2

/-- The nonnegative integer triangular exponent $n(n - 1) / 2$ for $n \in \mathbb{Z}$. -/
@[expose] def triNeg : ℤ → ℕ
  | .ofNat n => n * (n - 1) / 2
  | .negSucc n => (n + 1) * (n + 2) / 2

/-- Value of `triPos` at `0`. -/
@[simp]
theorem triPos_zero : triPos 0 = 0 := rfl

/-- Value of `triNeg` at `0`. -/
@[simp]
theorem triNeg_zero : triNeg 0 = 0 := rfl

/-- Value of `triPos` at `1`. -/
@[simp]
theorem triPos_one : triPos 1 = 1 := rfl

/-- Value of `triNeg` at `1`. -/
@[simp]
theorem triNeg_one : triNeg 1 = 0 := rfl

/-- Value of `triPos` at `-1`. -/
@[simp]
theorem triPos_neg_one : triPos (-1) = 0 := rfl

/-- Value of `triNeg` at `-1`. -/
@[simp]
theorem triNeg_neg_one : triNeg (-1) = 1 := rfl

/-- Natural-number evaluation `triPos n = n * (n + 1) / 2`. -/
theorem triPos_natCast (n : ℕ) : triPos n = n * (n + 1) / 2 := rfl

/-- Natural-number evaluation `triNeg n = n * (n - 1) / 2`. -/
theorem triNeg_natCast (n : ℕ) : triNeg n = n * (n - 1) / 2 := rfl

/-- Negation symmetry `triPos (-n) = triNeg n`. -/
theorem triPos_neg (n : ℤ) : triPos (-n) = triNeg n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ m =>
      change triPos (.negSucc m) = (m + 1) * m / 2
      simp only [triPos, mul_comm]
  | negSucc k =>
    change triPos (.ofNat (k + 1)) = (k + 1) * (k + 2) / 2
    simp only [triPos]

/-- Negation symmetry `triNeg (-n) = triPos n`. -/
theorem triNeg_neg (n : ℤ) : triNeg (-n) = triPos n := by
  simpa using (triPos_neg (-n)).symm

private lemma int_mul_succ_div_two (n : ℤ) : n * (n + 1) / 2 = (triPos n : ℤ) := by
  cases n with
  | ofNat k =>
    simp only [triPos, Int.ofNat_eq_natCast]
    norm_cast
  | negSucc k =>
    simp only [triPos, Int.negSucc_eq]
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    have hm' : (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) = 2 * (m : ℤ) := by
      have hzk : (k : ℤ) * ((k : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
      linear_combination hzk
    rw [hm', hm, Int.mul_ediv_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ two_pos]

private lemma int_mul_pred_div_two (n : ℤ) : n * (n - 1) / 2 = (triNeg n : ℤ) := by
  have h := int_mul_succ_div_two (-n)
  rw [triPos_neg] at h
  have heq : (-n) * (-n + 1) = n * (n - 1) := by ring
  rwa [heq] at h

/-- Difference identity `(triPos n : ℤ) - (triNeg n : ℤ) = n`. -/
theorem triPos_sub_triNeg (n : ℤ) : (triPos n : ℤ) - (triNeg n : ℤ) = n := by
  rw [← int_mul_succ_div_two, ← int_mul_pred_div_two]
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hm2 : n * (n + 1) = 2 * (m + n) := by linear_combination hm
  rw [hm, hm2, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- Sum identity `triPos n + triNeg n = n.natAbs ^ 2`. -/
theorem triPos_add_triNeg (n : ℤ) : triPos n + triNeg n = n.natAbs ^ 2 := by
  zify
  rw [← int_mul_succ_div_two, ← int_mul_pred_div_two]
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hm2 : n * (n + 1) = 2 * (m + n) := by linear_combination hm
  rw [hm, hm2, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), sq_abs]
  linear_combination -hm

/-- Doubling identity `triPos (2 * m) = 3 * triPos m + triNeg m`. -/
theorem triPos_two_mul (m : ℤ) : triPos (2 * m) = 3 * triPos m + triNeg m := by
  zify
  rw [← int_mul_succ_div_two, ← int_mul_succ_div_two, ← int_mul_pred_div_two]
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self m).two_dvd
  have hr2 : m * (m + 1) = 2 * (r + m) := by linear_combination hr
  have hr3 : (2 * m) * (2 * m + 1) = 2 * (4 * r + 3 * m) := by linear_combination 4 * hr
  rw [hr, hr2, hr3, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- Doubling identity `triNeg (2 * m) = triPos m + 3 * triNeg m`. -/
theorem triNeg_two_mul (m : ℤ) : triNeg (2 * m) = triPos m + 3 * triNeg m := by
  have h := triPos_two_mul (-m)
  rw [mul_neg, triPos_neg, triPos_neg, triNeg_neg] at h
  omega

/-- Odd-shift identity `triPos (1 - 2 * m) + triPos m = 1 + 5 * triNeg m`. -/
theorem triPos_one_sub_two_mul_add (m : ℤ) :
    triPos (1 - 2 * m) + triPos m = 1 + 5 * triNeg m := by
  zify
  rw [← int_mul_succ_div_two, ← int_mul_succ_div_two, ← int_mul_pred_div_two]
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self m).two_dvd
  have hr2 : m * (m + 1) = 2 * (r + m) := by linear_combination hr
  have hr3 : (1 - 2 * m) * ((1 - 2 * m) + 1) = 2 * (4 * r - m + 1) := by
    linear_combination 4 * hr
  rw [hr, hr2, hr3, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- Odd-shift identity `triNeg (1 - 2 * m) = triPos m + 3 * triNeg m`. -/
theorem triNeg_one_sub_two_mul (m : ℤ) :
    triNeg (1 - 2 * m) = triPos m + 3 * triNeg m := by
  zify
  rw [← int_mul_pred_div_two, ← int_mul_succ_div_two, ← int_mul_pred_div_two]
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self m).two_dvd
  have hr2 : m * (m + 1) = 2 * (r + m) := by linear_combination hr
  have hr3 : (1 - 2 * m) * ((1 - 2 * m) - 1) = 2 * (4 * r + m) := by linear_combination 4 * hr
  rw [hr, hr2, hr3, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

private lemma triPos_add_add_sub (j k : ℤ) :
    triPos (j + k) + triPos (j - k) = 2 * triPos j + k.natAbs ^ 2 := by
  zify
  rw [← int_mul_succ_div_two, ← int_mul_succ_div_two, ← int_mul_succ_div_two]
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self j).two_dvd
  have hr2 : j * (j + 1) = 2 * (r + j) := by linear_combination hr
  obtain ⟨s, hs⟩ := (Int.even_mul_pred_self (j + k)).two_dvd
  have hs2 : (j + k) * (j + k + 1) = 2 * (s + j + k) := by linear_combination hs
  have hs3 : (j - k) * (j - k + 1) = 2 * (2 * r + 2 * j + k ^ 2 - (s + j + k)) := by
    linear_combination 2 * hr - hs
  rw [hr2, hs2, hs3, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num), sq_abs]
  ring

private lemma triNeg_add_add_sub (j k : ℤ) :
    triNeg (j + k) + triNeg (j - k) = 2 * triNeg j + k.natAbs ^ 2 := by
  have h := triPos_add_add_sub (-j) (-k)
  have h1 : -j + -k = -(j + k) := by ring
  have h2 : -j - -k = -(j - k) := by ring
  rw [h1, h2, triPos_neg, triPos_neg, triPos_neg, Int.natAbs_neg] at h
  exact h

private lemma triPos_eq_zero_iff (n : ℤ) : triPos n = 0 ↔ n = 0 ∨ n = -1 := by
  constructor
  · intro h
    have hz : (triPos n : ℤ) = 0 := by exact_mod_cast h
    rw [← int_mul_succ_div_two] at hz
    obtain ⟨r, hr⟩ := (Int.even_mul_pred_self n).two_dvd
    have hr2 : n * (n + 1) = 2 * (r + n) := by linear_combination hr
    rw [hr2, Int.mul_ediv_cancel_left _ (by norm_num)] at hz
    have hmul : n * (n + 1) = 0 := by omega
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> simp

private lemma triNeg_eq_zero_iff (n : ℤ) : triNeg n = 0 ↔ n = 0 ∨ n = 1 := by
  simpa [triPos_neg, neg_eq_iff_eq_neg] using triPos_eq_zero_iff (-n)

/-! ### Ramanujan's general theta function and Jacobi triple product -/

/-- Ramanujan's general two-variable theta function
$f(a, b) = \sum_{n=-\infty}^{\infty} a^{n(n+1)/2} b^{n(n-1)/2}$. -/
@[expose] noncomputable def ramanujanTheta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, a ^ triPos n * b ^ triNeg n

/-- Defining bilateral series for `ramanujanTheta`. -/
theorem ramanujanTheta_def (a b : ℂ) :
    ramanujanTheta a b = ∑' n : ℤ, a ^ triPos n * b ^ triNeg n :=
  rfl

/-- Symmetry $f(a, b) = f(b, a)$ obtained by re-indexing $n \mapsto -n$. -/
theorem ramanujanTheta_comm (a b : ℂ) : ramanujanTheta a b = ramanujanTheta b a := by
  simp only [ramanujanTheta_def]
  have heq : (∑' n : ℤ, b ^ triPos (-n) * a ^ triNeg (-n)) =
      ∑' n : ℤ, b ^ triPos n * a ^ triNeg n :=
    (Equiv.neg ℤ).tsum_eq (fun n ↦ b ^ triPos n * a ^ triNeg n)
  rw [← heq]
  refine tsum_congr fun n ↦ ?_
  simp [triPos_neg, triNeg_neg, mul_comm]

private lemma ramanujanTheta_term_eq_jtp {a b : ℂ} (ha : a ≠ 0) (n : ℤ) :
    a ^ triPos n * b ^ triNeg n = (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
  have h1 : (a * b) ^ (n * (n - 1) / 2) * a ^ n =
      a ^ ((n * (n - 1) / 2) + n) * b ^ (n * (n - 1) / 2) := by
    rw [mul_zpow, mul_assoc, mul_comm (b ^ _), ← mul_assoc, ← zpow_add₀ ha]
  rw [h1, int_mul_pred_div_two, ← zpow_natCast a (triPos n), ← zpow_natCast b (triNeg n)]
  have hexp : (triNeg n : ℤ) + n = (triPos n : ℤ) := by
    have := triPos_sub_triNeg n
    omega
  rw [hexp]

private lemma summable_ramanujanTheta_zero_left (b : ℂ) :
    Summable fun n : ℤ ↦ (0 : ℂ) ^ triPos n * b ^ triNeg n := by
  refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
  have hnz : triPos n ≠ 0 := by
    rw [ne_eq, triPos_eq_zero_iff]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hn
  rw [zero_pow hnz, zero_mul]

private lemma summable_ramanujanTheta_zero_right (a : ℂ) :
    Summable fun n : ℤ ↦ a ^ triPos n * (0 : ℂ) ^ triNeg n := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
  have hnz : triNeg n ≠ 0 := by
    rw [ne_eq, triNeg_eq_zero_iff]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hn
  rw [zero_pow hnz, mul_zero]

/-- Absolute summability of the bilateral series defining `ramanujanTheta a b` for `‖a * b‖ < 1`. -/
theorem summable_norm_ramanujanTheta {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ ‖a ^ triPos n * b ^ triNeg n‖ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (summable_ramanujanTheta_zero_left b).norm
  rcases eq_or_ne b 0 with rfl | _hb0
  · exact (summable_ramanujanTheta_zero_right a).norm
  have hjtp := QCalculus.summable_norm_jacobi_triple_product hab ha0
  refine hjtp.congr fun n ↦ ?_
  rw [ramanujanTheta_term_eq_jtp ha0 n, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg,
    norm_one, one_zpow, one_mul]

/-- Summability of the bilateral series defining `ramanujanTheta a b` for `‖a * b‖ < 1`. -/
theorem summable_ramanujanTheta {a b : ℂ} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ a ^ triPos n * b ^ triNeg n :=
  (summable_norm_ramanujanTheta hab).of_norm

/-- Jacobi's triple product identity for `‖a * b‖ < 1`:
$f(a, b) = (-a; ab)_\infty (-b; ab)_\infty (ab; ab)_\infty = (-a, -b, ab; ab)_\infty$. -/
theorem ramanujanTheta_eq_qPochhammerInf {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b = qPochhammerInf₃ (-a) (-b) (a * b) (a * b) := by
  rw [qPochhammerInf₃_def, ramanujanTheta_def]
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul, neg_zero, qPochhammerInf_zero_left, one_mul, qPochhammerInf_zero_right,
      mul_one, sub_neg_eq_add]
    rw [tsum_eq_sum (s := {0, -1}) fun n hn ↦ ?_]
    · simp [add_comm]
    · have hnz : triPos n ≠ 0 := by
        rw [ne_eq, triPos_eq_zero_iff]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hn
      rw [zero_pow hnz, zero_mul]
  rcases eq_or_ne b 0 with rfl | _hb0
  · rw [mul_zero, neg_zero, qPochhammerInf_zero_right, qPochhammerInf_zero_left, mul_one,
      mul_one, sub_neg_eq_add]
    rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ ?_]
    · simp
    · have hnz : triNeg n ≠ 0 := by
        rw [ne_eq, triNeg_eq_zero_iff]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hn
      rw [zero_pow hnz, mul_zero]
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hab ha0
  have hdiv : -(a * b) / a = -b := by field_simp [ha0]
  rw [hdiv] at hjtp
  calc (∑' n : ℤ, a ^ triPos n * b ^ triNeg n)
      = ∑' n : ℤ, (a * b) ^ (n * (n - 1) / 2) * a ^ n :=
        tsum_congr (ramanujanTheta_term_eq_jtp ha0)
    _ = qPochhammerInf (a * b) (a * b) * qPochhammerInf (-a) (a * b) *
          qPochhammerInf (-b) (a * b) := hjtp
    _ = qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) *
          qPochhammerInf (a * b) (a * b) := by ring

/-! ### Univariate specializations $\phi$, $\psi$, $f(-q)$, and $\chi$ -/

/-- Ramanujan's theta function $\phi(q) := f(q, q) = \sum_{n=-\infty}^\infty q^{n^2}$. -/
@[expose] noncomputable def ramanujanPhi (q : ℂ) : ℂ :=
  ramanujanTheta q q

/-- Ramanujan's theta function $\psi(q) := f(q, q^3) = \sum_{n=0}^\infty q^{n(n+1)/2}$. -/
@[expose] noncomputable def ramanujanPsi (q : ℂ) : ℂ :=
  ramanujanTheta q (q ^ 3)

/-- Euler's function $f(-q) := f(-q, -q^2) = \sum_{n=-\infty}^\infty (-1)^n q^{n(3n-1)/2}$. -/
@[expose] noncomputable def ramanujanFNeg (q : ℂ) : ℂ :=
  ramanujanTheta (-q) (-q ^ 2)

/-- Ramanujan's function $\chi(q) := (-q; q^2)_\infty$. -/
@[expose] noncomputable def ramanujanChi (q : ℂ) : ℂ :=
  qPochhammerInf (-q) (q ^ 2)

/-- Series representation $\phi(q) = \sum_{n=-\infty}^\infty q^{n^2}$. -/
theorem ramanujanPhi_eq_tsum (q : ℂ) :
    ramanujanPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) := by
  simp only [ramanujanPhi, ramanujanTheta_def]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_add, triPos_add_triNeg]

/-- Product representation $\phi(q) = (-q; q^2)_\infty^2 (q^2; q^2)_\infty$ for `‖q‖ < 1`. -/
theorem ramanujanPhi_eq_qPochhammerInf_sq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q * q‖ < 1 := by
    rw [← sq, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [ramanujanPhi, ramanujanTheta_eq_qPochhammerInf hq2, qPochhammerInf₃_def, ← sq q]
  ring

/-- Alternating $q$-product representation $\phi(q) = (-q; -q)_\infty / (q; -q)_\infty$ for
`‖q‖ < 1`. -/
theorem ramanujanPhi_eq_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = qPochhammerInf (-q) (-q) / qPochhammerInf q (-q) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hnq
  have h2 := QCalculus.qPochhammerInf_eq_mul_even_odd q hnq
  have heul := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hne_negq2 : qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq2)
  have hne_q2 : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hne_den : qPochhammerInf q (-q) ≠ 0 := by
    rw [h2, show (-q) ^ 2 = q ^ 2 by ring, show q * (-q) = -(q ^ 2) by ring]
    exact mul_ne_zero hne_q2 hne_negq2
  rw [ramanujanPhi_eq_qPochhammerInf_sq hq, eq_div_iff hne_den, h1, h2,
    show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring, show q * -q = -(q ^ 2) by ring]
  calc qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) *
        (qPochhammerInf q (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2))
      = qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
          (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) *
            qPochhammerInf q (q ^ 2)) := by ring
    _ = qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
          (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) := by
          have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
          rw [show -q * q = -(q ^ 2) by ring] at hs
          rw [← hs]
    _ = qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
          rw [heul, mul_one]

/-- Alternating sign formula $\phi(-q) = (q; q)_\infty^2 / (q^2; q^2)_\infty$ for `‖q‖ < 1`. -/
theorem ramanujanPhi_neg_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) = qPochhammerInf q q ^ 2 / qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  have hne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  rw [ramanujanPhi_eq_qPochhammerInf_sq hnq, neg_neg, neg_sq, hsplit, eq_div_iff hne]
  rw [show q * q = q ^ 2 by ring]
  ring

/-- Product representation $\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty$ for `‖q‖ < 1`. -/
theorem ramanujanPsi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q * q ^ 3‖ < 1 := by
    rw [show q * q ^ 3 = (q ^ 2) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hq2 two_ne_zero
  have hne : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have heul := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hodd : qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2 ^ 2) =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 3)) (q ^ 4) := rfl
  rw [ramanujanPsi, ramanujanTheta_eq_qPochhammerInf hq4, qPochhammerInf₃_def]
  have hcomb : qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-(q ^ 3)) (q ^ 4) =
      qPochhammerInf (-q) (q ^ 2) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -(q ^ 3) by ring] using hs.symm
  have hnegq : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    simpa only [show -q * q = -(q ^ 2) by ring] using hs
  have hdiff : qPochhammerInf (q ^ 4) (q ^ 4) =
      qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    have hd := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hd
  rw [show q * q ^ 3 = q ^ 4 by ring, hcomb, hdiff, eq_div_iff hne]
  calc qPochhammerInf (-q) (q ^ 2) *
        (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2)) *
        qPochhammerInf q (q ^ 2)
      = qPochhammerInf (q ^ 2) (q ^ 2) *
          ((qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2)) *
            qPochhammerInf q (q ^ 2)) := by ring
    _ = qPochhammerInf (q ^ 2) (q ^ 2) * (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) := by
          rw [← hnegq]
    _ = qPochhammerInf (q ^ 2) (q ^ 2) := by rw [heul, mul_one]

/-- One-sided triangular series $\psi(q) = \sum_{n=0}^\infty q^{n(n+1)/2}$. -/
theorem ramanujanPsi_eq_tsum (q : ℂ) :
    ramanujanPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  let e : ℕ ≃ ℤ :=
    { toFun := fun k ↦ if Even k then -((k / 2 : ℕ) : ℤ) else ((k / 2 + 1 : ℕ) : ℤ)
      invFun := fun n ↦ if 0 ≤ n then if n = 0 then 0 else 2 * n.natAbs - 1 else 2 * n.natAbs
      left_inv := fun k ↦ by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hev : Even (m + m) := ⟨m, rfl⟩
          simp only [hev, ↓reduceIte, show (m + m) / 2 = m by omega]
          cases m with
          | zero => simp
          | succ r =>
            have hneg : ¬(0 ≤ -((r + 1 : ℕ) : ℤ)) := by omega
            simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
            omega
        · have hodd : ¬Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
          simp only [hodd, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]
          have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
          have hnz : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
          simp only [hpos, ↓reduceIte, hnz, Int.natAbs_natCast]
          omega
      right_inv := fun n ↦ by
        cases n with
        | ofNat k =>
          rw [Int.ofNat_eq_natCast]
          cases k with
          | zero => simp
          | succ m =>
            have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
            have hnz : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have hodd : ¬Even (2 * (m + 1) - 1) := fun ⟨r, hr⟩ ↦ by omega
            simp only [hpos, ↓reduceIte, hnz, Int.natAbs_natCast, hodd,
              show (2 * (m + 1) - 1) / 2 = m by omega]
        | negSucc m =>
          rw [Int.negSucc_eq]
          have hneg : ¬((0 : ℤ) ≤ -(↑m + 1 : ℤ)) := by omega
          have hev : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
          simp only [hneg, ↓reduceIte, show (-(↑m + 1 : ℤ)).natAbs = m + 1 by omega, hev,
            show 2 * (m + 1) / 2 = m + 1 by omega]
          omega }
  rw [ramanujanPsi, ramanujanTheta_def, ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : Even (m + m) := ⟨m, rfl⟩
    simp only [e, Equiv.coe_fn_mk, hm, ↓reduceIte, show (m + m) / 2 = m by omega]
    have hpos : triPos (-(m : ℤ)) = m * (m - 1) / 2 := by rw [triPos_neg, triNeg_natCast]
    have hneg : triNeg (-(m : ℤ)) = m * (m + 1) / 2 := by rw [triNeg_neg, triPos_natCast]
    rw [hpos, hneg]
    cases m with
    | zero => simp
    | succ n =>
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
      have hr1 : (n + 1) * (n + 1 - 1) = 2 * r := by
        rw [Nat.add_sub_cancel, mul_comm]; exact hr
      have hr2 : (n + 1) * (n + 1 + 1) = 2 * (r + n + 1) := by
        calc (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
          _ = 2 * r + 2 * (n + 1) := by rw [hr]
          _ = 2 * (r + n + 1) := by ring
      have hr3 : (n + 1 + (n + 1)) * (n + 1 + (n + 1) + 1) =
          2 * (4 * r + 3 * n + 3) := by
        calc (n + 1 + (n + 1)) * (n + 1 + (n + 1) + 1)
            = 4 * (n * (n + 1)) + 6 * n + 6 := by ring
          _ = 4 * (2 * r) + 6 * n + 6 := by rw [hr]
          _ = 2 * (4 * r + 3 * n + 3) := by ring
      rw [hr1, hr2, hr3, Nat.mul_div_cancel_left _ two_pos,
        Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      ring
  · have hm : ¬Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
    simp only [e, Equiv.coe_fn_mk, hm, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]
    rw [triPos_natCast, triNeg_natCast]
    obtain ⟨r, hr⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
    have hr1 : (m + 1) * (m + 1 + 1) = 2 * (r + m + 1) := by
      calc (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        _ = 2 * r + 2 * (m + 1) := by rw [hr]
        _ = 2 * (r + m + 1) := by ring
    have hr2 : (m + 1) * (m + 1 - 1) = 2 * r := by
      rw [Nat.add_sub_cancel, mul_comm]; exact hr
    have hr3 : (2 * m + 1) * (2 * m + 1 + 1) = 2 * (4 * r + m + 1) := by
      calc (2 * m + 1) * (2 * m + 1 + 1)
          = 4 * (m * (m + 1)) + 2 * m + 2 := by ring
        _ = 4 * (2 * r) + 2 * m + 2 := by rw [hr]
        _ = 2 * (4 * r + m + 1) := by ring
    rw [hr1, hr2, hr3, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    ring

/-- Euler's product representation $f(-q) = (q; q)_\infty$ for `‖q‖ < 1`. -/
theorem ramanujanFNeg_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanFNeg q = qPochhammerInf q q := by
  have hq3 : ‖(-q) * (-(q ^ 2))‖ < 1 := by
    rw [neg_mul_neg, show q * q ^ 2 = q ^ 3 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [ramanujanFNeg, ramanujanTheta_eq_qPochhammerInf hq3, qPochhammerInf₃_def, neg_neg, neg_neg,
    neg_mul_neg, show q * q ^ 2 = q ^ 3 by ring]
  simpa only [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] using
    (QCalculus.qPochhammerInf_eq_mul_cube q hq).symm

/-- Pentagonal series representation
$f(-q) = \sum_{n=-\infty}^\infty (-1)^n q^{n(3n-1)/2}$ for `‖q‖ < 1`. -/
theorem ramanujanFNeg_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanFNeg q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) := by
  rw [ramanujanFNeg_eq_qPochhammerInf hq, QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]

/-- Unfolding lemma for `ramanujanChi`. -/
theorem ramanujanChi_eq (q : ℂ) : ramanujanChi q = qPochhammerInf (-q) (q ^ 2) := rfl

/-! ### Lemmas 2.1, 2.2, and 2.3 -/

/-- Even-part theta identity $f(a, b) + f(-a, -b) = 2 f(a^3 b, a b^3)$ for `‖a * b‖ < 1`. -/
theorem ramanujanTheta_add_neg {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b + ramanujanTheta (-a) (-b) =
      2 * ramanujanTheta (a ^ 3 * b) (a * b ^ 3) := by
  have hsum1 := summable_ramanujanTheta hab
  have hsum2 := summable_ramanujanTheta (a := -a) (b := -b) (by rw [neg_mul_neg]; exact hab)
  have hadd : ramanujanTheta a b + ramanujanTheta (-a) (-b) =
      ∑' n : ℤ, (a ^ triPos n * b ^ triNeg n + (-a) ^ triPos n * (-b) ^ triNeg n) := by
    rw [ramanujanTheta_def, ramanujanTheta_def, hsum1.tsum_add hsum2]
  have hsign : ∀ n : ℤ, (-a) ^ triPos n * (-b) ^ triNeg n =
      (-1 : ℂ) ^ (n.natAbs ^ 2) * (a ^ triPos n * b ^ triNeg n) := fun n ↦ by
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow, ← triPos_add_triNeg n,
      pow_add]
    ring
  let term : ℤ → ℂ := fun n ↦ a ^ triPos n * b ^ triNeg n + (-a) ^ triPos n * (-b) ^ triNeg n
  have hzero_odd : ∀ n : ℤ, ¬Even n → term n = 0 := fun n hodd ↦ by
    have ho : ¬Even n.natAbs := fun ⟨k, hk⟩ ↦ by
      rcases Int.natAbs_eq n with h1 | h1
      · exact hodd ⟨(k : ℤ), by omega⟩
      · exact hodd ⟨-(k : ℤ), by omega⟩
    rcases Nat.even_or_odd n.natAbs with hev | ⟨k, hk⟩
    · exact False.elim (ho hev)
    · have hodd_abs : Odd (n.natAbs ^ 2) := ⟨2 * k ^ 2 + 2 * k, by rw [hk]; ring⟩
      simp only [term, hsign, hodd_abs.neg_one_pow]
      ring
  let dbl : ℤ → ℤ := fun m ↦ 2 * m
  have hinj : Function.Injective dbl := fun x y h ↦ by dsimp [dbl] at h; omega
  have hrange : ∀ n ∉ Set.range dbl, term n = 0 := fun n hn ↦ hzero_odd n fun ⟨m, hm⟩ ↦
    hn ⟨m, by dsimp [dbl]; omega⟩
  have hfull_dbl : (∑' n : ℤ, term n) = ∑' m : ℤ, term (2 * m) :=
    (hinj.tsum_eq fun n hn ↦ by by_contra hnot; exact hn (hrange n hnot)).symm
  have heven : ∀ m : ℤ, term (2 * m) =
      2 * ((a ^ 3 * b) ^ triPos m * (a * b ^ 3) ^ triNeg m) := fun m ↦ by
    simp only [term, hsign, show (2 * m).natAbs ^ 2 = 4 * m.natAbs ^ 2 by
      rw [Int.natAbs_mul]; norm_num; ring,
      show (-1 : ℂ) ^ (4 * m.natAbs ^ 2) = 1 by
        rw [pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow],
      one_mul, triPos_two_mul, triNeg_two_mul]
    ring
  calc ramanujanTheta a b + ramanujanTheta (-a) (-b)
      = ∑' n : ℤ, term n := hadd
    _ = ∑' m : ℤ, term (2 * m) := hfull_dbl
    _ = ∑' m : ℤ, 2 * ((a ^ 3 * b) ^ triPos m * (a * b ^ 3) ^ triNeg m) := tsum_congr heven
    _ = 2 * ramanujanTheta (a ^ 3 * b) (a * b ^ 3) := by rw [tsum_mul_left, ramanujanTheta_def]

/-- Odd-part theta identity $f(a, b) - f(-a, -b) = 2 a f(b / a, a^5 b^3)$ for `a ≠ 0` and
`‖a * b‖ < 1`. -/
theorem ramanujanTheta_sub_neg {a b : ℂ} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b - ramanujanTheta (-a) (-b) =
      2 * a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) := by
  have hsum1 := summable_ramanujanTheta hab
  have hsum2 := summable_ramanujanTheta (a := -a) (b := -b) (by rw [neg_mul_neg]; exact hab)
  have hsub : ramanujanTheta a b - ramanujanTheta (-a) (-b) =
      ∑' n : ℤ, (a ^ triPos n * b ^ triNeg n - (-a) ^ triPos n * (-b) ^ triNeg n) := by
    rw [ramanujanTheta_def, ramanujanTheta_def, hsum1.tsum_sub hsum2]
  have hsign : ∀ n : ℤ, (-a) ^ triPos n * (-b) ^ triNeg n =
      (-1 : ℂ) ^ (n.natAbs ^ 2) * (a ^ triPos n * b ^ triNeg n) := fun n ↦ by
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow, ← triPos_add_triNeg n,
      pow_add]
    ring
  let term : ℤ → ℂ := fun n ↦ a ^ triPos n * b ^ triNeg n - (-a) ^ triPos n * (-b) ^ triNeg n
  have hzero_even : ∀ n : ℤ, Even n → term n = 0 := fun n ⟨k, hk⟩ ↦ by
    have hev_abs : Even (n.natAbs ^ 2) := ⟨2 * k.natAbs ^ 2, by
      have hna : n.natAbs = 2 * k.natAbs := by omega
      rw [hna]; ring⟩
    simp only [term, hsign, hev_abs.neg_one_pow]
    ring
  let oddMap : ℤ → ℤ := fun m ↦ 1 - 2 * m
  have hinj : Function.Injective oddMap := fun x y h ↦ by dsimp [oddMap] at h; omega
  have hrange : ∀ n ∉ Set.range oddMap, term n = 0 := fun n hn ↦ by
    refine hzero_even n ?_
    by_contra hodd
    obtain ⟨m, hm⟩ : ∃ m : ℤ, n = 1 - 2 * m := by
      rcases Int.even_or_odd n with hev | ⟨k, rfl⟩
      · exact False.elim (hodd hev)
      · exact ⟨-k, by omega⟩
    exact hn ⟨m, by dsimp [oddMap]; omega⟩
  have hfull_odd : (∑' n : ℤ, term n) = ∑' m : ℤ, term (1 - 2 * m) :=
    (hinj.tsum_eq fun n hn ↦ by by_contra hnot; exact hn (hrange n hnot)).symm
  have hodd : ∀ m : ℤ, term (1 - 2 * m) =
      2 * a * ((b / a) ^ triPos m * (a ^ 5 * b ^ 3) ^ triNeg m) := fun m ↦ by
    have hnot : ¬Even (1 - 2 * m).natAbs := fun ⟨k, hk⟩ ↦ by
      rcases Int.natAbs_eq (1 - 2 * m) with h | h <;> omega
    obtain ⟨k, hk⟩ : Odd (1 - 2 * m).natAbs := by
      rcases Nat.even_or_odd (1 - 2 * m).natAbs with hev | hodd
      · exact False.elim (hnot hev)
      · exact hodd
    have ho : Odd ((1 - 2 * m).natAbs ^ 2) := ⟨2 * k ^ 2 + 2 * k, by rw [hk]; ring⟩
    simp only [term, hsign, ho.neg_one_pow]
    have hcoeff : a ^ triPos (1 - 2 * m) * b ^ triNeg (1 - 2 * m) =
        a * ((b / a) ^ triPos m * (a ^ 5 * b ^ 3) ^ triNeg m) := by
      rw [div_pow, mul_pow, ← pow_mul a 5, ← pow_mul b 3]
      have ha1 : a ^ triPos (1 - 2 * m) * a ^ triPos m = a ^ (1 + 5 * triNeg m) := by
        rw [← pow_add, triPos_one_sub_two_mul_add]
      have hb1 : triNeg (1 - 2 * m) = triPos m + 3 * triNeg m := triNeg_one_sub_two_mul m
      have ha_pow : a ^ triPos m ≠ 0 := pow_ne_zero _ ha
      field_simp [ha, ha_pow]
      calc a ^ triPos (1 - 2 * m) * b ^ triNeg (1 - 2 * m) * a ^ triPos m
          = (a ^ triPos (1 - 2 * m) * a ^ triPos m) * b ^ triNeg (1 - 2 * m) := by ring
        _ = a ^ (1 + 5 * triNeg m) * b ^ (triPos m + 3 * triNeg m) := by rw [ha1, hb1]
        _ = a * b ^ triPos m * a ^ (5 * triNeg m) * b ^ (3 * triNeg m) := by
              rw [pow_add, pow_add, pow_one]; ring
    calc a ^ triPos (1 - 2 * m) * b ^ triNeg (1 - 2 * m) -
          -1 * (a ^ triPos (1 - 2 * m) * b ^ triNeg (1 - 2 * m))
        = 2 * (a ^ triPos (1 - 2 * m) * b ^ triNeg (1 - 2 * m)) := by ring
      _ = 2 * a * ((b / a) ^ triPos m * (a ^ 5 * b ^ 3) ^ triNeg m) := by rw [hcoeff]; ring
  calc ramanujanTheta a b - ramanujanTheta (-a) (-b)
      = ∑' n : ℤ, term n := hsub
    _ = ∑' m : ℤ, term (1 - 2 * m) := hfull_odd
    _ = ∑' m : ℤ, 2 * a * ((b / a) ^ triPos m * (a ^ 5 * b ^ 3) ^ triNeg m) := tsum_congr hodd
    _ = 2 * a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) := by rw [tsum_mul_left, ramanujanTheta_def]

/-- Even-odd decomposition $f(a, b) = f(a^3 b, a b^3) + a f(b / a, a^5 b^3)$ for `a ≠ 0` and
`‖a * b‖ < 1`. -/
theorem ramanujanTheta_even_odd_decomp {a b : ℂ} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3) + a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) := by
  have h1 := ramanujanTheta_add_neg hab
  have h2 := ramanujanTheta_sub_neg ha hab
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-- Theta-product identity $f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(ab)$ for `‖a * b‖ < 1`. -/
theorem ramanujanTheta_mul_psi {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a (a * b ^ 2) * ramanujanTheta b (a ^ 2 * b) =
      ramanujanTheta a b * ramanujanPsi (a * b) := by
  have hab2 : ‖(a * b) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
  have ha_arg : ‖a * (a * b ^ 2)‖ < 1 := by
    rwa [show a * (a * b ^ 2) = (a * b) ^ 2 by ring]
  have hb_arg : ‖b * (a ^ 2 * b)‖ < 1 := by
    rwa [show b * (a ^ 2 * b) = (a * b) ^ 2 by ring]
  rw [ramanujanTheta_eq_qPochhammerInf ha_arg, ramanujanTheta_eq_qPochhammerInf hb_arg,
    ramanujanTheta_eq_qPochhammerInf hab, ramanujanPsi_eq_qPochhammerInf hab,
    qPochhammerInf₃_def, qPochhammerInf₃_def, qPochhammerInf₃_def,
    show a * (a * b ^ 2) = (a * b) ^ 2 by ring,
    show b * (a ^ 2 * b) = (a * b) ^ 2 by ring]
  have ha_split : qPochhammerInf (-a) ((a * b) ^ 2) *
      qPochhammerInf (-(a ^ 2 * b)) ((a * b) ^ 2) = qPochhammerInf (-a) (a * b) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (-a) hab
    simpa only [show -a * (a * b) = -(a ^ 2 * b) by ring] using hs.symm
  have hb_split : qPochhammerInf (-b) ((a * b) ^ 2) *
      qPochhammerInf (-(a * b ^ 2)) ((a * b) ^ 2) = qPochhammerInf (-b) (a * b) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (-b) hab
    simpa only [show -b * (a * b) = -(a * b ^ 2) by ring] using hs.symm
  have hne : qPochhammerInf (a * b) ((a * b) ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hab2 hab
  have hab_split : qPochhammerInf (a * b) (a * b) =
      qPochhammerInf (a * b) ((a * b) ^ 2) * qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (a * b) hab
    simpa only [show a * b * (a * b) = (a * b) ^ 2 by ring] using hs
  rw [hab_split, ← mul_div_assoc, eq_div_iff hne]
  calc qPochhammerInf (-a) ((a * b) ^ 2) * qPochhammerInf (-(a * b ^ 2)) ((a * b) ^ 2) *
        qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) *
        (qPochhammerInf (-b) ((a * b) ^ 2) * qPochhammerInf (-(a ^ 2 * b)) ((a * b) ^ 2) *
          qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2)) *
        qPochhammerInf (a * b) ((a * b) ^ 2)
      = (qPochhammerInf (-a) ((a * b) ^ 2) * qPochhammerInf (-(a ^ 2 * b)) ((a * b) ^ 2)) *
          (qPochhammerInf (-b) ((a * b) ^ 2) * qPochhammerInf (-(a * b ^ 2)) ((a * b) ^ 2)) *
          (qPochhammerInf (a * b) ((a * b) ^ 2) * qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2)) *
          qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by ring
    _ = qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) *
          (qPochhammerInf (a * b) ((a * b) ^ 2) * qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2)) *
          qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by rw [ha_split, hb_split]
    _ = _ := by ring

/-- Theta-product identity $f(a, b) f(-a, -b) = f(-a^2, -b^2) \phi(-ab)$ for `‖a * b‖ < 1`. -/
theorem ramanujanTheta_mul_neg {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b * ramanujanTheta (-a) (-b) =
      ramanujanTheta (-a ^ 2) (-b ^ 2) * ramanujanPhi (-(a * b)) := by
  have hneg : ‖(-a) * (-b)‖ < 1 := by simpa only [neg_mul_neg] using hab
  have hneg_ab : ‖-(a * b)‖ < 1 := by simpa only [norm_neg] using hab
  have hsq : ‖(-a ^ 2) * (-b ^ 2)‖ < 1 := by
    rw [neg_mul_neg, show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
  rw [ramanujanTheta_eq_qPochhammerInf hab, ramanujanTheta_eq_qPochhammerInf hneg,
    ramanujanTheta_eq_qPochhammerInf hsq, ramanujanPhi_eq_qPochhammerInf_sq hneg_ab,
    qPochhammerInf₃_def, qPochhammerInf₃_def, qPochhammerInf₃_def]
  simp only [neg_neg, neg_mul_neg, neg_sq]
  rw [show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring]
  have ha_sq : qPochhammerInf (-a) (a * b) * qPochhammerInf a (a * b) =
      qPochhammerInf (a ^ 2) ((a * b) ^ 2) := by
    have hd := QCalculus.qPochhammerInf_sq_eq_mul_neg a hab
    simpa only [mul_comm (qPochhammerInf a _)] using hd.symm
  have hb_sq : qPochhammerInf (-b) (a * b) * qPochhammerInf b (a * b) =
      qPochhammerInf (b ^ 2) ((a * b) ^ 2) := by
    have hd := QCalculus.qPochhammerInf_sq_eq_mul_neg b hab
    simpa only [mul_comm (qPochhammerInf b _)] using hd.symm
  have hab_split : qPochhammerInf (a * b) (a * b) =
      qPochhammerInf (a * b) ((a * b) ^ 2) * qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (a * b) hab
    simpa only [show a * b * (a * b) = (a * b) ^ 2 by ring] using hs
  calc qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) * qPochhammerInf (a * b) (a * b) *
        (qPochhammerInf a (a * b) * qPochhammerInf b (a * b) * qPochhammerInf (a * b) (a * b))
      = (qPochhammerInf (-a) (a * b) * qPochhammerInf a (a * b)) *
          (qPochhammerInf (-b) (a * b) * qPochhammerInf b (a * b)) *
          qPochhammerInf (a * b) (a * b) ^ 2 := by ring
    _ = qPochhammerInf (a ^ 2) ((a * b) ^ 2) * qPochhammerInf (b ^ 2) ((a * b) ^ 2) *
          (qPochhammerInf (a * b) ((a * b) ^ 2) * qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2)) ^ 2
        := by rw [ha_sq, hb_sq, hab_split]
    _ = _ := by ring

private lemma even_natAbs_iff (n : ℤ) : Even n.natAbs ↔ Even n := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq n with h | h
    · exact ⟨(k : ℤ), by omega⟩
    · exact ⟨-(k : ℤ), by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.natAbs, by omega⟩

private lemma ramanujanTheta_sq_add_neg_sq {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b ^ 2 + ramanujanTheta (-a) (-b) ^ 2 =
      2 * (ramanujanTheta (a ^ 2) (b ^ 2) * ramanujanPhi (a * b)) := by
  have hsum1 := summable_norm_ramanujanTheta hab
  have hsum2 : Summable fun n : ℤ ↦ ‖(-a) ^ triPos n * (-b) ^ triNeg n‖ :=
    summable_norm_ramanujanTheta (a := -a) (b := -b) (by rw [neg_mul_neg]; exact hab)
  have hprod1 : Summable fun p : ℤ × ℤ ↦
      (a ^ triPos p.1 * b ^ triNeg p.1) * (a ^ triPos p.2 * b ^ triNeg p.2) :=
    summable_mul_of_summable_norm hsum1 hsum1
  have hprod2 : Summable fun p : ℤ × ℤ ↦
      ((-a) ^ triPos p.1 * (-b) ^ triNeg p.1) * ((-a) ^ triPos p.2 * (-b) ^ triNeg p.2) :=
    summable_mul_of_summable_norm hsum2 hsum2
  let term : ℤ × ℤ → ℂ := fun p ↦
    (a ^ triPos p.1 * b ^ triNeg p.1) * (a ^ triPos p.2 * b ^ triNeg p.2) +
      ((-a) ^ triPos p.1 * (-b) ^ triNeg p.1) * ((-a) ^ triPos p.2 * (-b) ^ triNeg p.2)
  have hsum_sq : ramanujanTheta a b ^ 2 + ramanujanTheta (-a) (-b) ^ 2 = ∑' p : ℤ × ℤ, term p := by
    rw [sq, sq, ramanujanTheta_def, ramanujanTheta_def,
      tsum_mul_tsum_of_summable_norm hsum1 hsum1,
      tsum_mul_tsum_of_summable_norm hsum2 hsum2, ← hprod1.tsum_add hprod2]
  have hsign : ∀ p : ℤ × ℤ,
      ((-a) ^ triPos p.1 * (-b) ^ triNeg p.1) * ((-a) ^ triPos p.2 * (-b) ^ triNeg p.2) =
      (-1 : ℂ) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) *
        ((a ^ triPos p.1 * b ^ triNeg p.1) * (a ^ triPos p.2 * b ^ triNeg p.2)) := fun p ↦ by
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow, mul_pow, mul_pow,
      ← triPos_add_triNeg p.1, ← triPos_add_triNeg p.2, pow_add, pow_add, pow_add]
    ring
  have hzero : ∀ p : ℤ × ℤ, ¬Even (p.1 + p.2) → term p = 0 := fun p hp ↦ by
    have hodd : Odd (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      rcases Int.even_or_odd p.1 with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
        rcases Int.even_or_odd p.2 with ⟨s, hs⟩ | ⟨s, hs⟩
      · exfalso; exact hp ⟨r + s, by omega⟩
      · obtain ⟨m, hm⟩ := (even_natAbs_iff p.1).mpr ⟨r, hr⟩
        have hns : ¬Even p.2.natAbs := fun h ↦ by
          obtain ⟨t, ht⟩ := (even_natAbs_iff p.2).mp h; omega
        rcases Nat.even_or_odd p.2.natAbs with hev | ⟨n, hn⟩
        · exact False.elim (hns hev)
        · exact ⟨2 * m ^ 2 + 2 * n ^ 2 + 2 * n, by rw [hm, hn]; ring⟩
      · have hnr : ¬Even p.1.natAbs := fun h ↦ by
          obtain ⟨t, ht⟩ := (even_natAbs_iff p.1).mp h; omega
        rcases Nat.even_or_odd p.1.natAbs with hev | ⟨m, hm⟩
        · exact False.elim (hnr hev)
        · obtain ⟨n, hn⟩ := (even_natAbs_iff p.2).mpr ⟨s, hs⟩
          exact ⟨2 * m ^ 2 + 2 * m + 2 * n ^ 2, by rw [hm, hn]; ring⟩
      · exfalso; exact hp ⟨r + s + 1, by omega⟩
    simp only [term, hsign, hodd.neg_one_pow]
    ring
  let evMap : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 + q.2, q.1 - q.2)
  have hinj : Function.Injective evMap := fun x y h ↦ by
    dsimp [evMap] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have hrange : ∀ p ∉ Set.range evMap, term p = 0 := fun p hp ↦ by
    refine hzero p ?_
    rintro ⟨j, hj⟩
    exact hp ⟨(j, j - p.2), by dsimp [evMap]; ext <;> omega⟩
  have hfull_ev : (∑' p : ℤ × ℤ, term p) = ∑' q : ℤ × ℤ, term (evMap q) :=
    (hinj.tsum_eq fun p hp ↦ by by_contra hnot; exact hp (hrange p hnot)).symm
  have hev_term : ∀ q : ℤ × ℤ, term (evMap q) =
      2 * (((a ^ 2) ^ triPos q.1 * (b ^ 2) ^ triNeg q.1) * (a * b) ^ (q.2.natAbs ^ 2)) :=
    fun ⟨j, k⟩ ↦ by
      have hev_abs : Even ((j + k).natAbs ^ 2 + (j - k).natAbs ^ 2) := by
        have hpar : ((j + k).natAbs + (j - k).natAbs) % 2 = 0 := by omega
        rcases Nat.even_or_odd (j + k).natAbs with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
          rcases Nat.even_or_odd (j - k).natAbs with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨2 * r ^ 2 + 2 * s ^ 2, by rw [hr, hs]; ring⟩
        · omega
        · omega
        · exact ⟨2 * r ^ 2 + 2 * r + 2 * s ^ 2 + 2 * s + 1, by rw [hr, hs]; ring⟩
      simp only [term, evMap, hsign, hev_abs.neg_one_pow, one_mul]
      have hterm_eq : (a ^ triPos (j + k) * b ^ triNeg (j + k)) *
          (a ^ triPos (j - k) * b ^ triNeg (j - k)) =
          ((a ^ 2) ^ triPos j * (b ^ 2) ^ triNeg j) * (a * b) ^ (k.natAbs ^ 2) := by
        calc (a ^ triPos (j + k) * b ^ triNeg (j + k)) *
              (a ^ triPos (j - k) * b ^ triNeg (j - k))
            = a ^ (triPos (j + k) + triPos (j - k)) *
                b ^ (triNeg (j + k) + triNeg (j - k)) := by
              rw [pow_add, pow_add]; ring
          _ = a ^ (2 * triPos j + k.natAbs ^ 2) * b ^ (2 * triNeg j + k.natAbs ^ 2) := by
              rw [triPos_add_add_sub, triNeg_add_add_sub]
          _ = ((a ^ 2) ^ triPos j * (b ^ 2) ^ triNeg j) * (a * b) ^ (k.natAbs ^ 2) := by
              rw [pow_add, pow_add, ← pow_mul a 2, ← pow_mul b 2, mul_pow]; ring
      rw [hterm_eq]
      ring
  have hsum_a2b2 : Summable fun j : ℤ ↦ ‖(a ^ 2) ^ triPos j * (b ^ 2) ^ triNeg j‖ :=
    summable_norm_ramanujanTheta (by
      rw [show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero)
  have hsum_phi : Summable fun k : ℤ ↦ ‖(a * b) ^ (k.natAbs ^ 2)‖ := by
    have hsp := summable_norm_ramanujanTheta (a := a * b) (b := a * b) (by
      rw [← sq, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero)
    refine hsp.congr fun k ↦ ?_
    rw [← pow_add, triPos_add_triNeg]
  calc ramanujanTheta a b ^ 2 + ramanujanTheta (-a) (-b) ^ 2
      = ∑' p : ℤ × ℤ, term p := hsum_sq
    _ = ∑' q : ℤ × ℤ, term (evMap q) := hfull_ev
    _ = ∑' q : ℤ × ℤ,
          2 * (((a ^ 2) ^ triPos q.1 * (b ^ 2) ^ triNeg q.1) * (a * b) ^ (q.2.natAbs ^ 2)) :=
        tsum_congr hev_term
    _ = 2 * ∑' q : ℤ × ℤ,
          ((a ^ 2) ^ triPos q.1 * (b ^ 2) ^ triNeg q.1) * (a * b) ^ (q.2.natAbs ^ 2) :=
        tsum_mul_left
    _ = 2 * (ramanujanTheta (a ^ 2) (b ^ 2) * ramanujanPhi (a * b)) := by
        rw [ramanujanTheta_def, ramanujanPhi_eq_tsum, tsum_mul_tsum_of_summable_norm hsum_a2b2
          hsum_phi]

/-- Theta-square identity
$f(a, b)^2 = f(a^2, b^2) \phi(ab) + 2 a f(b/a, a^3 b) \psi(a^2 b^2)$ for `a ≠ 0` and
`‖a * b‖ < 1`. -/
theorem ramanujanTheta_sq {a b : ℂ} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b ^ 2 =
      ramanujanTheta (a ^ 2) (b ^ 2) * ramanujanPhi (a * b) +
        2 * a * ramanujanTheta (b / a) (a ^ 3 * b) * ramanujanPsi (a ^ 2 * b ^ 2) := by
  have hsum_even := ramanujanTheta_add_neg hab
  have hsum_odd := ramanujanTheta_sub_neg ha hab
  have hdiff : ramanujanTheta a b ^ 2 - ramanujanTheta (-a) (-b) ^ 2 =
      4 * a * ramanujanTheta (b / a) (a ^ 3 * b) * ramanujanPsi (a ^ 2 * b ^ 2) := by
    have hmul : ramanujanTheta (b / a) (a ^ 5 * b ^ 3) * ramanujanTheta (a ^ 3 * b) (a * b ^ 3) =
        ramanujanTheta (b / a) (a ^ 3 * b) * ramanujanPsi (a ^ 2 * b ^ 2) := by
      have harg : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
        rw [show (b / a) * (a ^ 3 * b) = (a * b) ^ 2 by field_simp [ha], norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hab two_ne_zero
      have hpsi := ramanujanTheta_mul_psi harg
      rw [show (b / a) * (a ^ 3 * b) ^ 2 = a ^ 5 * b ^ 3 by field_simp [ha],
        show (b / a) ^ 2 * (a ^ 3 * b) = a * b ^ 3 by field_simp [ha],
        show (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 by field_simp [ha]] at hpsi
      exact hpsi
    calc ramanujanTheta a b ^ 2 - ramanujanTheta (-a) (-b) ^ 2
        = (ramanujanTheta a b + ramanujanTheta (-a) (-b)) *
            (ramanujanTheta a b - ramanujanTheta (-a) (-b)) := by ring
      _ = (2 * ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) *
            (2 * a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3)) := by rw [hsum_even, hsum_odd]
      _ = 4 * a * (ramanujanTheta (b / a) (a ^ 5 * b ^ 3) *
            ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) := by ring
      _ = 4 * a * ramanujanTheta (b / a) (a ^ 3 * b) * ramanujanPsi (a ^ 2 * b ^ 2) := by
            rw [hmul]; ring
  have hadd := ramanujanTheta_sq_add_neg_sq hab
  linear_combination (1 / 2 : ℂ) * hadd + (1 / 2 : ℂ) * hdiff

/-- Non-vacuity witness for the theta identities at `(a, b) = (1 / 2, 1 / 4)`. -/
theorem theta_nonvacuous_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1 ∧
      ramanujanTheta (1 / 2) (1 / 4) =
        ramanujanTheta ((1 / 2) ^ 3 * (1 / 4)) ((1 / 2) * (1 / 4) ^ 3) +
          (1 / 2) * ramanujanTheta ((1 / 4) / (1 / 2)) ((1 / 2) ^ 5 * (1 / 4) ^ 3) := by
  have ha : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hab : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1 := by norm_num
  exact ⟨ha, hab, ramanujanTheta_even_odd_decomp ha hab⟩

end Papers.arxiv_2607_13600
