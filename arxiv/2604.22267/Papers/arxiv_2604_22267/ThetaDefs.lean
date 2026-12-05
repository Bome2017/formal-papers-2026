module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Ramanujan Theta Functions, Eisenstein Series, and Level-10 Product Identities

Definitions and foundational product identities from Section 1 and Section 2 of
*On a new modular equation of degree five and Eisenstein series identities of associated levels*
(`arXiv:2604.22267`):

1. Ramanujan's general theta function `ramanujanF r s`, specialized theta functions `phi`, `psi`,
   `fSub1`, `fSub`, `chi`, level-2 Eisenstein series `eisensteinL`, `eisensteinM`, `eisensteinN`,
   `eisensteinL_n`, and level-10 theta quotients `gamma1`, `gamma2`, `omega1`, `omega2`.
2. Jacobi triple product representation of `ramanujanF` (`\eqref{t3}`) and infinite-product /
   series formulas for `phi` (`\eqref{t1}`), `psi` (`\eqref{t2}`), and `fSub1` (`\eqref{t4}`).
3. Remark 1: expressions for `φ(-q)`, `φ(q)`, `ψ(-q)`, `ψ(q)`, and `f(q)` in terms
   of `fₙ = (qⁿ; qⁿ)_∞`, together with nonvanishing and positivity lemmas.
4. General mod-`m` splitting of `TauCeti.qPochhammerInf` and Lemma 2.3.

## Source correspondence

* Section 1 (`\eqref{t3}`, `\eqref{t1}`, `\eqref{t2}`, `\eqref{t4}`, `\eqref{ESD}`):
  `ramanujanF`, `phi`, `psi`, `fSub1`, `fSub`, `chi`, `eisensteinL`, `eisensteinM`, `eisensteinN`,
  `eisensteinL_n`, `gamma1`, `gamma2`, `omega1`, `omega2`, `ramanujanF_eq_qPochhammerInf`,
  `phi_eq_qPochhammerInf`, `phi_eq_tsum`, `psi_eq_qPochhammerInf`, `psi_eq_tsum`,
  `fSub1_neg_eq_qPochhammerInf`, `fSub1_neg_eq_tsum`, `phi_neg_eq_fSub`, `phi_eq_fSub`,
  `psi_neg_eq_fSub`, `psi_eq_fSub`, `fSub1_eq_fSub`.
* Section 2 (`\label{LemmaB}`, `\eqref{Gamma}`, `\eqref{Omega}`):
  `lemmaB_i`, `lemmaB_ii`, `lemmaB_iii`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22267

open TauCeti

/-! ### Definitions of Ramanujan theta functions, Eisenstein series, and level-10 quotients -/

/-- Ramanujan's general theta function
$f(r, s) = \sum_{n=-\infty}^{\infty} r^{n(n+1)/2} s^{n(n-1)/2}$. -/
noncomputable def ramanujanF (r s : ℂ) : ℂ :=
  ∑' n : ℤ, r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2)

/-- Defining series for `ramanujanF`. -/
theorem ramanujanF_def (r s : ℂ) :
    ramanujanF r s = ∑' n : ℤ, r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) := rfl

/-- Ramanujan's theta function $\varphi(q) := f(q, q)$. -/
noncomputable def phi (q : ℂ) : ℂ := ramanujanF q q

/-- Defining relation for `phi`. -/
theorem phi_def (q : ℂ) : phi q = ramanujanF q q := rfl

/-- Ramanujan's theta function $\psi(q) := f(q, q^3)$. -/
noncomputable def psi (q : ℂ) : ℂ := ramanujanF q (q ^ 3)

/-- Defining relation for `psi`. -/
theorem psi_def (q : ℂ) : psi q = ramanujanF q (q ^ 3) := rfl

/-- Ramanujan's Euler-type theta function $f(q) := f(q, -q^2)$, satisfying
`fSub1 (-q) = f(-q, -q^2) = (q; q)_∞` and `fSub1 q = (-q; -q)_∞`. -/
noncomputable def fSub1 (q : ℂ) : ℂ := ramanujanF q (-(q ^ 2))

/-- Defining relation for `fSub1`. -/
theorem fSub1_def (q : ℂ) : fSub1 q = ramanujanF q (-(q ^ 2)) := rfl

/-- Shorthand $f_n(q) := f(-q^n) = \mathrm{fSub1}(-q^n)$ for $n \in \mathbb{N}$. -/
noncomputable def fSub (q : ℂ) (n : ℕ) : ℂ := fSub1 (-(q ^ n))

/-- Defining relation for `fSub`. -/
theorem fSub_def (q : ℂ) (n : ℕ) : fSub q n = fSub1 (-(q ^ n)) := rfl

/-- Ramanujan's function $\chi(q) := (-q; q^2)_\infty$, so $\chi(-q) = (q; q^2)_\infty$. -/
noncomputable def chi (q : ℂ) : ℂ := qPochhammerInf (-q) (q ^ 2)

/-- Defining relation for `chi`. -/
theorem chi_def (q : ℂ) : chi q = qPochhammerInf (-q) (q ^ 2) := rfl

/-- Ramanujan's weight-2 Eisenstein series
$L(q) = 1 - 24 \sum_{m=1}^\infty \frac{m q^m}{1 - q^m}$. -/
noncomputable def eisensteinL (q : ℂ) : ℂ :=
  1 - 24 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))

/-- Defining series for `eisensteinL`. -/
theorem eisensteinL_def (q : ℂ) :
    eisensteinL q =
      1 - 24 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1)) := rfl

/-- Ramanujan's weight-4 Eisenstein series
$M(q) = 1 + 240 \sum_{m=1}^\infty \frac{m^3 q^m}{1 - q^m}$. -/
noncomputable def eisensteinM (q : ℂ) : ℂ :=
  1 + 240 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 3 * q ^ (m + 1) / (1 - q ^ (m + 1))

/-- Defining series for `eisensteinM`. -/
theorem eisensteinM_def (q : ℂ) :
    eisensteinM q =
      1 + 240 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 3 * q ^ (m + 1) / (1 - q ^ (m + 1)) := rfl

/-- Ramanujan's weight-6 Eisenstein series
$N(q) = 1 - 504 \sum_{m=1}^\infty \frac{m^5 q^m}{1 - q^m}$. -/
noncomputable def eisensteinN (q : ℂ) : ℂ :=
  1 - 504 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 5 * q ^ (m + 1) / (1 - q ^ (m + 1))

/-- Defining series for `eisensteinN`. -/
theorem eisensteinN_def (q : ℂ) :
    eisensteinN q =
      1 - 504 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 5 * q ^ (m + 1) / (1 - q ^ (m + 1)) := rfl

/-- Level-$n$ Eisenstein series $L_n(q) := L(q^n)$. -/
noncomputable def eisensteinL_n (n : ℕ) (q : ℂ) : ℂ := eisensteinL (q ^ n)

/-- Defining relation for `eisensteinL_n`. -/
theorem eisensteinL_n_def (n : ℕ) (q : ℂ) : eisensteinL_n n q = eisensteinL (q ^ n) := rfl

/-- Level-10 quotient $\Gamma_1(q) := f(q, q^9) / f(-q, -q^9)$. -/
noncomputable def gamma1 (q : ℂ) : ℂ := ramanujanF q (q ^ 9) / ramanujanF (-q) (-(q ^ 9))

/-- Defining relation for `gamma1`. -/
theorem gamma1_def (q : ℂ) :
    gamma1 q = ramanujanF q (q ^ 9) / ramanujanF (-q) (-(q ^ 9)) := rfl

/-- Level-10 quotient $\Gamma_2(q) := f(q^3, q^7) / f(-q^3, -q^7)$. -/
noncomputable def gamma2 (q : ℂ) : ℂ :=
  ramanujanF (q ^ 3) (q ^ 7) / ramanujanF (-(q ^ 3)) (-(q ^ 7))

/-- Defining relation for `gamma2`. -/
theorem gamma2_def (q : ℂ) :
    gamma2 q = ramanujanF (q ^ 3) (q ^ 7) / ramanujanF (-(q ^ 3)) (-(q ^ 7)) := rfl

/-- Level-10 quotient $\Omega_1(q) := f(q^4, q^6) / f(-q, -q^9)$. -/
noncomputable def omega1 (q : ℂ) : ℂ :=
  ramanujanF (q ^ 4) (q ^ 6) / ramanujanF (-q) (-(q ^ 9))

/-- Defining relation for `omega1`. -/
theorem omega1_def (q : ℂ) :
    omega1 q = ramanujanF (q ^ 4) (q ^ 6) / ramanujanF (-q) (-(q ^ 9)) := rfl

/-- Level-10 quotient $\Omega_2(q) := q \, f(q^2, q^8) / f(-q^3, -q^7)$. -/
noncomputable def omega2 (q : ℂ) : ℂ :=
  q * ramanujanF (q ^ 2) (q ^ 8) / ramanujanF (-(q ^ 3)) (-(q ^ 7))

/-- Defining relation for `omega2`. -/
theorem omega2_def (q : ℂ) :
    omega2 q = q * ramanujanF (q ^ 2) (q ^ 8) / ramanujanF (-(q ^ 3)) (-(q ^ 7)) := rfl

/-! ### Exponent helpers, summability, and Jacobi triple product for `ramanujanF` -/

private lemma tri_add_self (n : ℤ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  rw [show n * (n - 1) / 2 = m by omega,
    show n * (n + 1) = 2 * (m + n) by linear_combination hm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma tri_add_tri_pred (n : ℤ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  rw [← tri_add_self n, show n * (n - 1) / 2 = m by omega]
  linear_combination -hm

private lemma tri_neg (n : ℤ) : (-n) * ((-n) + 1) / 2 = n * (n - 1) / 2 := by
  congr 1; ring

private lemma tri_pred_neg (n : ℤ) : (-n) * ((-n) - 1) / 2 = n * (n + 1) / 2 := by
  congr 1; ring

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hsq : n ^ 2 = n + 2 * m := by linear_combination hm
  rw [hsq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two, neg_one_mul, neg_neg,
    one_zpow, mul_one]

/-- Symmetry of Ramanujan's general theta function: `ramanujanF r s = ramanujanF s r`. -/
theorem ramanujanF_comm (r s : ℂ) : ramanujanF r s = ramanujanF s r := by
  rw [ramanujanF_def, ramanujanF_def, ← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, tri_neg, tri_pred_neg, mul_comm]

/-- Absolute summability of the defining series of `ramanujanF r s` whenever `‖r * s‖ < 1`. -/
theorem summable_norm_ramanujanF {r s : ℂ} (hrs : ‖r * s‖ < 1) :
    Summable fun n : ℤ ↦ ‖r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2)‖ := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : n * (n + 1) / 2 ≠ 0 := by
      have h2 : 2 ≤ n * (n + 1) := by
        rcases lt_or_gt_of_ne hn.1 with h | h <;> rcases lt_or_gt_of_ne hn.2 with h' | h' <;>
          nlinarith
      omega
    simp [zero_zpow _ hpos]
  · by_cases hs : s = 0
    · subst hs
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : n * (n - 1) / 2 ≠ 0 := by
        have h2 : 2 ≤ n * (n - 1) := by
          rcases lt_or_gt_of_ne hn.1 with h | h <;>
            rcases lt_or_gt_of_ne hn.2 with h' | h' <;> nlinarith
        omega
      simp [zero_zpow _ hpos]
    · refine (QCalculus.summable_norm_jacobi_triple_product hrs (neg_ne_zero.mpr hr)).congr
        fun n ↦ ?_
      have hterm : r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) =
          (r * s) ^ (n * (n - 1) / 2) * r ^ n := by
        rw [mul_zpow, mul_right_comm, ← zpow_add₀ hr, tri_add_self n]
      simp [hterm]

/-- Summability of the defining series of `ramanujanF r s` whenever `‖r * s‖ < 1`. -/
theorem summable_ramanujanF {r s : ℂ} (hrs : ‖r * s‖ < 1) :
    Summable fun n : ℤ ↦ r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) :=
  (summable_norm_ramanujanF hrs).of_norm

/-- Negating both arguments negates the odd-index terms of `ramanujanF`:
`ramanujanF (-r) (-s) = ∑' n : ℤ, (-1) ^ n * r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2)`. -/
theorem ramanujanF_neg_neg (r s : ℂ) :
    ramanujanF (-r) (-s) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) := by
  rw [ramanujanF_def]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul r, neg_eq_neg_one_mul s, mul_zpow, mul_zpow]
  have hsign : (-1 : ℂ) ^ (n * (n + 1) / 2) * (-1 : ℂ) ^ (n * (n - 1) / 2) = (-1 : ℂ) ^ n := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), tri_add_tri_pred n, neg_one_zpow_sq n]
  calc ((-1 : ℂ) ^ (n * (n + 1) / 2) * r ^ (n * (n + 1) / 2)) *
        ((-1 : ℂ) ^ (n * (n - 1) / 2) * s ^ (n * (n - 1) / 2))
      = ((-1 : ℂ) ^ (n * (n + 1) / 2) * (-1 : ℂ) ^ (n * (n - 1) / 2)) *
          r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) := by ring
    _ = _ := by rw [hsign]

/-- **Jacobi triple product** (`\eqref{t3}`): for `‖r * s‖ < 1`,
`ramanujanF r s = (-r; r * s)_∞ * (-s; r * s)_∞ * (r * s; r * s)_∞`. -/
theorem ramanujanF_eq_qPochhammerInf {r s : ℂ} (hrs : ‖r * s‖ < 1) :
    ramanujanF r s =
      qPochhammerInf (-r) (r * s) * qPochhammerInf (-s) (r * s) *
        qPochhammerInf (r * s) (r * s) := by
  by_cases hr : r = 0
  · subst hr
    rw [zero_mul, qPochhammerInf_zero_right, qPochhammerInf_zero_right,
      qPochhammerInf_zero_right, ramanujanF_def, tsum_eq_sum (s := {(0 : ℤ), -1})]
    · simp [Finset.sum_pair (by omega : (0 : ℤ) ≠ -1)]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : n * (n + 1) / 2 ≠ 0 := by
        have h2 : 2 ≤ n * (n + 1) := by
          rcases lt_or_gt_of_ne hn.1 with h | h <;> rcases lt_or_gt_of_ne hn.2 with h' | h' <;>
            nlinarith
        omega
      simp [zero_zpow _ hpos]
  · by_cases hs : s = 0
    · subst hs
      rw [mul_zero, qPochhammerInf_zero_right, qPochhammerInf_zero_right,
        qPochhammerInf_zero_right, ramanujanF_def, tsum_eq_sum (s := {(0 : ℤ), 1})]
      · simp [Finset.sum_pair (by omega : (0 : ℤ) ≠ 1)]
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have hpos : n * (n - 1) / 2 ≠ 0 := by
          have h2 : 2 ≤ n * (n - 1) := by
            rcases lt_or_gt_of_ne hn.1 with h | h <;>
              rcases lt_or_gt_of_ne hn.2 with h' | h' <;> nlinarith
          omega
        simp [zero_zpow _ hpos]
    · have hjtp := QCalculus.tsum_jacobi_triple_product_pos hrs hr
      have hdiv : -(r * s) / r = -s := by field_simp [hr]
      rw [hdiv] at hjtp
      have hsum : ramanujanF r s = ∑' n : ℤ, (r * s) ^ (n * (n - 1) / 2) * r ^ n := by
        rw [ramanujanF_def]
        refine tsum_congr fun n ↦ ?_
        rw [mul_zpow, mul_right_comm, ← zpow_add₀ hr, tri_add_self n]
      rw [hsum, hjtp]
      ring

/-! ### Specializations `\eqref{t1}`, `\eqref{t2}`, `\eqref{t4}` and Remark 1 -/

/-- Series expansion (`\eqref{t1}`): `φ(q) = ∑' n : ℤ, q ^ n.natAbs ^ 2`. -/
theorem phi_eq_tsum (q : ℂ) : phi q = ∑' n : ℤ, q ^ n.natAbs ^ 2 := by
  rw [phi_def, ramanujanF_def]
  refine tsum_congr fun n ↦ ?_
  by_cases hq0 : q = 0
  · subst hq0
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : n.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)
      have hor : n * (n + 1) / 2 ≠ 0 ∨ n * (n - 1) / 2 ≠ 0 := by
        rcases lt_or_gt_of_ne hn with h | h
        · right
          have h2 : 2 ≤ n * (n - 1) := by nlinarith
          omega
        · left
          have h2 : 2 ≤ n * (n + 1) := by nlinarith
          omega
      rcases hor with h | h <;> simp [zero_zpow _ h, zero_pow hpos]
  · rw [← zpow_add₀ hq0, tri_add_tri_pred n, ← Int.natAbs_sq n]
    norm_cast

/-- One-sided series expansion of `φ(q)`: `φ(q) = 1 + 2 * ∑' n : ℕ, q ^ (n + 1) ^ 2` for
`‖q‖ < 1`. -/
theorem phi_eq_one_add_two_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    phi q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  rw [phi_eq_tsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq,
    ← QSeries.one_add_two_mul_tsum_pow_succ_sq_eq_qPochhammerInf hq]

/-- Infinite-product representation (`\eqref{t1}`): `φ(q) = (-q; -q)_∞ / (q; -q)_∞` for
`‖q‖ < 1`. -/
theorem phi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    phi q = qPochhammerInf (-q) (-q) / qPochhammerInf q (-q) := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have h1 : phi q = qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [phi_eq_tsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq]
  have hev1 : qPochhammerInf (-q) (-q) =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hneg
    rwa [show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring] at h
  have hev2 : qPochhammerInf q (-q) =
      qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd q hneg
    rwa [show (-q) ^ 2 = q ^ 2 by ring, show q * -q = -q ^ 2 by ring] at h
  have heul : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hev3 : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    rwa [show -q * q = -q ^ 2 by ring] at h
  have hne_qneg : qPochhammerInf q (-q) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hneg hq
  have hprod : qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
      qPochhammerInf q (q ^ 2) = 1 := by
    rw [← hev3, heul]
  rw [h1, eq_div_iff hne_qneg, hev1, hev2]
  calc qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) *
        (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2))
      = (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
          qPochhammerInf q (q ^ 2)) *
          (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
    _ = qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by rw [hprod, one_mul]

/-- Infinite-product representation (`\eqref{t2}`):
`ψ(q) = (q ^ 2; q ^ 2)_∞ / (q; q ^ 2)_∞` for `‖q‖ < 1`. -/
theorem psi_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    psi q = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq (by decide : 4 ≠ 0)
  have hpsi : psi q =
      qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) *
        qPochhammerInf (q ^ 4) (q ^ 4) := by
    rw [psi_def, ramanujanF_eq_qPochhammerInf (by simpa [← pow_succ'] using hq4),
      show q * q ^ 3 = q ^ 4 by ring]
  have hev : qPochhammerInf (-q) (q ^ 2) =
      qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -q ^ 3 by ring] at h
  have hsq : qPochhammerInf (q ^ 4) (q ^ 4) =
      qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have hev3 : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    rwa [show -q * q = -q ^ 2 by ring] at h
  have heul : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hne : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  rw [hpsi, ← hev, hsq, eq_div_iff hne]
  have hprod : qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
      qPochhammerInf q (q ^ 2) = 1 := by
    rw [← hev3, heul]
  linear_combination qPochhammerInf (q ^ 2) (q ^ 2) * hprod

/-- Series expansion (`\eqref{t2}`): `ψ(q) = ∑' n : ℕ, q ^ (n * (n + 1) / 2)` for `‖q‖ < 1`. -/
theorem psi_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) : psi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hne : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have heul : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  rw [psi_eq_qPochhammerInf hq, QSeries.tsum_pow_tri_eq_qPochhammerInf hq]
  exact div_eq_of_eq_mul hne (by linear_combination qPochhammerInf (q ^ 2) (q ^ 2) * heul.symm)

/-- Infinite-product representation (`\eqref{t4}`): `f(-q) = (q; q)_∞` for `‖q‖ < 1`. -/
theorem fSub1_neg_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    fSub1 (-q) = qPochhammerInf q q := by
  have hq3 := norm_pow_lt_one hq (by decide : 3 ≠ 0)
  rw [fSub1_def, show -((-q) ^ 2) = -(q ^ 2) by ring,
    ramanujanF_eq_qPochhammerInf (by simpa [show -q * -(q ^ 2) = q ^ 3 by ring] using hq3),
    show -q * -(q ^ 2) = q ^ 3 by ring, neg_neg, neg_neg]
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hcube
  rw [hcube]

/-- Series expansion (`\eqref{t4}`):
`f(-q) = ∑' n : ℤ, (-1) ^ n * q ^ (n * (3 * n - 1) / 2)` for `‖q‖ < 1`. -/
theorem fSub1_neg_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    fSub1 (-q) = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) := by
  rw [fSub1_neg_eq_qPochhammerInf hq, QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]

/-- Infinite-product form of `fₙ(q)`: `fSub q n = (q ^ n; q ^ n)_∞` for `‖q ^ n‖ < 1`. -/
theorem fSub_eq_qPochhammerInf {q : ℂ} {n : ℕ} (hn : ‖q ^ n‖ < 1) :
    fSub q n = qPochhammerInf (q ^ n) (q ^ n) :=
  fSub1_neg_eq_qPochhammerInf hn

/-- `fSub q n ≠ 0` whenever `‖q‖ < 1` and `n ≠ 0`. -/
theorem fSub_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : fSub q n ≠ 0 := by
  have hqn := norm_pow_lt_one hq hn
  rw [fSub_eq_qPochhammerInf hqn]
  exact qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn

/-- `φ(q) ≠ 0` for `‖q‖ < 1`. -/
theorem phi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : phi q ≠ 0 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [phi_eq_tsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq]
  exact mul_ne_zero
    (pow_ne_zero 2 (qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [norm_neg] using hq)))
    (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)

/-- `φ(-q) ≠ 0` for `‖q‖ < 1`. -/
theorem phi_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : phi (-q) ≠ 0 :=
  phi_ne_zero (by simpa [norm_neg] using hq)

/-- `ψ(q) ≠ 0` for `‖q‖ < 1`. -/
theorem psi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : psi q ≠ 0 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [psi_eq_qPochhammerInf hq]
  exact div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)

/-- `ψ(-q) ≠ 0` for `‖q‖ < 1`. -/
theorem psi_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : psi (-q) ≠ 0 :=
  psi_ne_zero (by simpa [norm_neg] using hq)

/-- `χ(q) ≠ 0` for `‖q‖ < 1`. -/
theorem chi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : chi q ≠ 0 := by
  rw [chi_def]
  exact qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq two_ne_zero)
    (by simpa [norm_neg] using hq)

/-- `χ(-q) ≠ 0` for `‖q‖ < 1`. -/
theorem chi_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : chi (-q) ≠ 0 :=
  chi_ne_zero (by simpa [norm_neg] using hq)

/-! ### Remark 1: expressions in terms of `fSub q n` -/

private lemma qPochhammerInf_four_sq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 4) (q ^ 4) =
      qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have h := QSeries.qPochhammerInf_sq_eq_mul_neg (norm_pow_lt_one hq two_ne_zero)
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h

private lemma qPochhammerInf_neg_self {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (-q) =
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 /
        (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4)) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq (by decide : 4 ≠ 0)
  have hev : qPochhammerInf (-q) (-q) =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hneg
    rwa [show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring] at h
  have hneg2 : qPochhammerInf (-q) (q ^ 2) =
      qPochhammerInf (-q) q / qPochhammerInf (-q ^ 2) (q ^ 2) :=
    QSeries.qPochhammerInf_neg_odd_eq_div hq
  have hsq1 := QSeries.qPochhammerInf_sq_eq_mul_neg hq
  have hsq2 := qPochhammerInf_four_sq hq
  have hne1 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne4 : qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hne_n2 : qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [norm_neg] using hq2)
  rw [hev, hneg2, div_mul_eq_mul_div, div_eq_div_iff hne_n2 (mul_ne_zero hne1 hne4)]
  calc qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) *
        (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4))
      = (qPochhammerInf q q * qPochhammerInf (-q) q) * qPochhammerInf (q ^ 2) (q ^ 2) *
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) := by
        rw [hsq2]; ring
    _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * qPochhammerInf (-q ^ 2) (q ^ 2) := by
        rw [← hsq1]; ring

/-- Remark 1, part 1: `φ(-q) = f₁² / f₂` for `‖q‖ < 1`. -/
theorem phi_neg_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    phi (-q) = fSub q 1 ^ 2 / fSub q 2 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one,
    fSub_eq_qPochhammerInf hq2, phi_eq_qPochhammerInf (by simpa [norm_neg] using hq), neg_neg]
  have hsq : qPochhammerInf (q ^ 2) (q ^ 2) = qPochhammerInf q q * qPochhammerInf (-q) q :=
    QSeries.qPochhammerInf_sq_eq_mul_neg hq
  have hne2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne_neg : qPochhammerInf (-q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [norm_neg] using hq)
  rw [div_eq_div_iff hne_neg hne2, hsq]; ring

/-- Remark 1, part 2: `φ(q) = f₂⁵ / (f₁² f₄²)` for `‖q‖ < 1`. -/
theorem phi_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    phi q = fSub q 2 ^ 5 / (fSub q 1 ^ 2 * fSub q 4 ^ 2) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq (by decide : 4 ≠ 0)
  rw [fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one,
    fSub_eq_qPochhammerInf hq2, fSub_eq_qPochhammerInf hq4,
    phi_eq_qPochhammerInf hq, qPochhammerInf_neg_self hq]
  have hq_neg : qPochhammerInf q (-q) =
      qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd q hneg
    rwa [show (-q) ^ 2 = q ^ 2 by ring, show q * -q = -q ^ 2 by ring] at h
  have heul : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hsq1 := QSeries.qPochhammerInf_sq_eq_mul_neg hq
  have hsq2 := qPochhammerInf_four_sq hq
  have hne1 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne4 : qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hne_qneg : qPochhammerInf q (-q) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hneg hq
  rw [hq_neg] at hne_qneg ⊢
  have hprod : (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
      (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)) =
      qPochhammerInf (q ^ 4) (q ^ 4) := by
    calc (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
          (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))
        = (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) *
            (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) := by ring
      _ = 1 * qPochhammerInf (q ^ 4) (q ^ 4) := by rw [heul, hsq2]
      _ = qPochhammerInf (q ^ 4) (q ^ 4) := one_mul _
  rw [div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hne1 hne4) hne_qneg)
    (mul_ne_zero (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne4))]
  calc qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 *
        (qPochhammerInf q q ^ 2 * qPochhammerInf (q ^ 4) (q ^ 4) ^ 2)
      = qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * qPochhammerInf q q ^ 2 *
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
          ((qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
            (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2))) := by
        rw [hprod, hsq2]; ring
    _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 *
          (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) *
            (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2))) := by
        calc qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * qPochhammerInf q q ^ 2 *
              (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
              ((qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
                (qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)))
            = qPochhammerInf (q ^ 2) (q ^ 2) ^ 4 * (qPochhammerInf q q * qPochhammerInf (-q) q) *
                qPochhammerInf q q *
                (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
                (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) := by ring
          _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 *
                (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) *
                  (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2))) := by
            rw [← hsq1, ← hsq2]; ring

/-- Remark 1, part 3: `ψ(-q) = f₁ f₄ / f₂` for `‖q‖ < 1`. -/
theorem psi_neg_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    psi (-q) = fSub q 1 * fSub q 4 / fSub q 2 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one,
    fSub_eq_qPochhammerInf hq2, fSub_eq_qPochhammerInf (norm_pow_lt_one hq (by decide : 4 ≠ 0)),
    psi_eq_qPochhammerInf (by simpa [norm_neg] using hq), show (-q) ^ 2 = q ^ 2 by ring]
  have hq_neg := QSeries.qPochhammerInf_neg_odd_eq_div hq
  have hsq1 := QSeries.qPochhammerInf_sq_eq_mul_neg hq
  have hsq2 := qPochhammerInf_four_sq hq
  have hne2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne_neg : qPochhammerInf (-q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [norm_neg] using hq)
  rw [hq_neg, hsq2, div_div_eq_mul_div, div_eq_div_iff hne_neg hne2]
  linear_combination qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) * hsq1

/-- Remark 1, part 4: `ψ(q) = f₂² / f₁` for `‖q‖ < 1`. -/
theorem psi_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    psi q = fSub q 2 ^ 2 / fSub q 1 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one,
    fSub_eq_qPochhammerInf hq2, psi_eq_qPochhammerInf hq]
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at hev
  have hne1 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne_odd : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  rw [div_eq_div_iff hne_odd hne1, hev]; ring

/-- Remark 1, part 5: `f(q) = f₂³ / (f₁ f₄)` for `‖q‖ < 1`. -/
theorem fSub1_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    fSub1 q = fSub q 2 ^ 3 / (fSub q 1 * fSub q 4) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq (by decide : 4 ≠ 0)
  have h := qPochhammerInf_neg_self hq
  rw [← fSub1_neg_eq_qPochhammerInf hneg, neg_neg] at h
  rw [h, fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one,
    fSub_eq_qPochhammerInf hq2, fSub_eq_qPochhammerInf hq4]

/-- Also record `χ(-q) = f₁ / f₂` for `‖q‖ < 1`. -/
theorem chi_neg_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    chi (-q) = fSub q 1 / fSub q 2 := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  rw [chi_def, neg_neg, show (-q) ^ 2 = q ^ 2 by ring,
    fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one, fSub_eq_qPochhammerInf hq2]
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at hev
  exact eq_div_of_mul_eq (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) hev.symm

/-! ### General mod-`m` product splitting and Lemma 2.3 -/

private lemma qPochhammer_mul_eq_prod_range (a q : ℂ) {m : ℕ} (_hm : 0 < m) (k : ℕ) :
    qPochhammer a q (m * k) =
      ∏ r ∈ Finset.range m, qPochhammer (a * q ^ r) (q ^ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : m * (k + 1) = m * k + m := by ring
    rw [hsplit, qPochhammer_add, ih, Finset.prod_congr rfl fun r _ ↦ qPochhammer_succ _ _ k,
      Finset.prod_mul_distrib]
    congr 1
    rw [qPochhammer_def]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, mul_assoc a (q ^ r), ← pow_add, mul_assoc a (q ^ (m * k)), ← pow_add,
      add_comm (m * k) r]

private lemma tendsto_finset_range_prod {α : Type*} {l : Filter α} (m : ℕ)
    (f : ℕ → α → ℂ) (L : ℕ → ℂ) (hf : ∀ r, Filter.Tendsto (f r) l (nhds (L r))) :
    Filter.Tendsto (fun k ↦ ∏ r ∈ Finset.range m, f r k) l
      (nhds (∏ r ∈ Finset.range m, L r)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (hf m)

/-- General mod-`m` splitting of `TauCeti.qPochhammerInf`:
for `‖q‖ < 1` and `0 < m`, `(a; q)_∞ = ∏ r ∈ Finset.range m, (a * q ^ r; q ^ m)_∞`. -/
theorem qPochhammerInf_eq_prod_range (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    qPochhammerInf a q = ∏ r ∈ Finset.range m, qPochhammerInf (a * q ^ r) (q ^ m) := by
  have hqm := norm_pow_lt_one hq hm.ne'
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ qPochhammer a q (m * k)) Filter.atTop
      (nhds (qPochhammerInf a q)) :=
    (tendsto_qPochhammer hq a).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hm⟩)
  have ht2 := tendsto_finset_range_prod m (fun r k ↦ qPochhammer (a * q ^ r) (q ^ m) k)
    (fun r ↦ qPochhammerInf (a * q ^ r) (q ^ m)) fun r ↦ tendsto_qPochhammer hqm (a * q ^ r)
  exact tendsto_nhds_unique ht1 (ht2.congr fun k ↦ (qPochhammer_mul_eq_prod_range a q hm k).symm)

/-- Mod-5 splitting of `TauCeti.qPochhammerInf`. -/
theorem qPochhammerInf_eq_prod_five (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf a q =
      qPochhammerInf a (q ^ 5) * qPochhammerInf (a * q) (q ^ 5) *
        qPochhammerInf (a * q ^ 2) (q ^ 5) * qPochhammerInf (a * q ^ 3) (q ^ 5) *
        qPochhammerInf (a * q ^ 4) (q ^ 5) := by
  rw [qPochhammerInf_eq_prod_range a hq (by norm_num : 0 < 5)]
  simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, pow_zero, mul_one,
    pow_one]

/-- Mod-5 splitting of `(-q; q^2)_∞`: for `‖q‖ < 1`,
`(-q; q^2)_∞ = (-q; q^{10})_∞ (-q^3; q^{10})_∞ (-q^5; q^{10})_∞ (-q^7; q^{10})_∞ (-q^9; q^{10})_∞`.
-/
theorem qPochhammerInf_neg_odd_mod5 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 2) =
      qPochhammerInf (-q) (q ^ 10) * qPochhammerInf (-q ^ 3) (q ^ 10) *
        qPochhammerInf (-q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 7) (q ^ 10) *
        qPochhammerInf (-q ^ 9) (q ^ 10) := by
  have h := qPochhammerInf_eq_prod_five (-q) (norm_pow_lt_one hq two_ne_zero)
  rwa [show (q ^ 2) ^ 5 = q ^ 10 by ring, show -q * q ^ 2 = -q ^ 3 by ring,
    show -q * (q ^ 2) ^ 2 = -q ^ 5 by ring, show -q * (q ^ 2) ^ 3 = -q ^ 7 by ring,
    show -q * (q ^ 2) ^ 4 = -q ^ 9 by ring] at h

/-- **Lemma 2.3, part (i)**:
`f(q, q^4) * f(q^2, q^3) = φ(-q^5) * f₅ / χ(-q)` for `‖q‖ < 1`. -/
theorem lemmaB_i {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF q (q ^ 4) * ramanujanF (q ^ 2) (q ^ 3) =
      phi (-(q ^ 5)) * fSub q 5 / chi (-q) := by
  have hq5 := norm_pow_lt_one hq (by decide : 5 ≠ 0)
  have hq10 := norm_pow_lt_one hq (by decide : 10 ≠ 0)
  rw [ramanujanF_eq_qPochhammerInf (by simpa [← pow_succ'] using hq5),
    ramanujanF_eq_qPochhammerInf (by simpa [show q ^ 2 * q ^ 3 = q ^ 5 by ring] using hq5),
    show q * q ^ 4 = q ^ 5 by ring, show q ^ 2 * q ^ 3 = q ^ 5 by ring,
    phi_neg_eq_fSub hq5, fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2,
    pow_one, show (q ^ 5) ^ 2 = q ^ 10 by ring, ← fSub_def q 5, ← fSub_def q 10,
    fSub_eq_qPochhammerInf hq5, fSub_eq_qPochhammerInf hq10, chi_def, neg_neg,
    show (-q) ^ 2 = q ^ 2 by ring]
  have h5 := qPochhammerInf_eq_prod_five (-q) hq
  simp only [show -q * q = -q ^ 2 by ring, show -q * q ^ 2 = -q ^ 3 by ring,
    show -q * q ^ 3 = -q ^ 4 by ring, show -q * q ^ 4 = -q ^ 5 by ring] at h5
  have hsq5 : qPochhammerInf (q ^ 10) (q ^ 10) =
      qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf (-q ^ 5) (q ^ 5) := by
    have h := QSeries.qPochhammerInf_sq_eq_mul_neg hq5
    rwa [show (q ^ 5) ^ 2 = q ^ 10 by ring] at h
  have heul : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hne_chi : qPochhammerInf q (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq two_ne_zero) hq
  have hne_10 : qPochhammerInf (q ^ 10) (q ^ 10) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq10 hq10
  rw [eq_div_iff hne_chi, div_mul_eq_mul_div, eq_div_iff hne_10]
  have h5mul : qPochhammerInf (-q) (q ^ 5) * qPochhammerInf (-q ^ 4) (q ^ 5) *
      qPochhammerInf (-q ^ 2) (q ^ 5) * qPochhammerInf (-q ^ 3) (q ^ 5) *
      qPochhammerInf (-q ^ 5) (q ^ 5) * qPochhammerInf q (q ^ 2) = 1 := by
    calc qPochhammerInf (-q) (q ^ 5) * qPochhammerInf (-q ^ 4) (q ^ 5) *
          qPochhammerInf (-q ^ 2) (q ^ 5) * qPochhammerInf (-q ^ 3) (q ^ 5) *
          qPochhammerInf (-q ^ 5) (q ^ 5) * qPochhammerInf q (q ^ 2)
        = (qPochhammerInf (-q) (q ^ 5) * qPochhammerInf (-q ^ 2) (q ^ 5) *
            qPochhammerInf (-q ^ 3) (q ^ 5) * qPochhammerInf (-q ^ 4) (q ^ 5) *
            qPochhammerInf (-q ^ 5) (q ^ 5)) * qPochhammerInf q (q ^ 2) := by ring
      _ = qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) := by rw [← h5]
      _ = 1 := heul
  calc (qPochhammerInf (-q) (q ^ 5) * qPochhammerInf (-q ^ 4) (q ^ 5) *
          qPochhammerInf (q ^ 5) (q ^ 5)) *
        (qPochhammerInf (-q ^ 2) (q ^ 5) * qPochhammerInf (-q ^ 3) (q ^ 5) *
          qPochhammerInf (q ^ 5) (q ^ 5)) *
        qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 10) (q ^ 10)
      = (qPochhammerInf (-q) (q ^ 5) * qPochhammerInf (-q ^ 4) (q ^ 5) *
          qPochhammerInf (-q ^ 2) (q ^ 5) * qPochhammerInf (-q ^ 3) (q ^ 5) *
          qPochhammerInf (-q ^ 5) (q ^ 5) * qPochhammerInf q (q ^ 2)) *
          qPochhammerInf (q ^ 5) (q ^ 5) ^ 3 := by
        rw [hsq5]; ring
    _ = qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 * qPochhammerInf (q ^ 5) (q ^ 5) := by
        rw [h5mul]; ring

/-- **Lemma 2.3, part (ii)**:
`f(-q, -q^4) * f(-q^2, -q^3) = f₁ * f₅` for `‖q‖ < 1`. -/
theorem lemmaB_ii {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-q) (-(q ^ 4)) * ramanujanF (-(q ^ 2)) (-(q ^ 3)) =
      fSub q 1 * fSub q 5 := by
  have hq5 := norm_pow_lt_one hq (by decide : 5 ≠ 0)
  rw [ramanujanF_eq_qPochhammerInf (by simpa [show -q * -(q ^ 4) = q ^ 5 by ring] using hq5),
    ramanujanF_eq_qPochhammerInf (by simpa [show -(q ^ 2) * -(q ^ 3) = q ^ 5 by ring] using hq5),
    show -q * -(q ^ 4) = q ^ 5 by ring, show -(q ^ 2) * -(q ^ 3) = q ^ 5 by ring,
    neg_neg, neg_neg, neg_neg, neg_neg,
    fSub_eq_qPochhammerInf (n := 1) (by simpa using hq), pow_one, fSub_eq_qPochhammerInf hq5]
  have h5 := qPochhammerInf_eq_prod_five q hq
  simp only [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] at h5
  rw [h5]; ring

/-- **Lemma 2.3, part (iii)**:
`f(q, q^9) * f(q^3, q^7) = χ(q) * f₅ * f₂₀` for `‖q‖ < 1`. -/
theorem lemmaB_iii {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF q (q ^ 9) * ramanujanF (q ^ 3) (q ^ 7) =
      chi q * fSub q 5 * fSub q 20 := by
  have hq5 := norm_pow_lt_one hq (by decide : 5 ≠ 0)
  have hq10 := norm_pow_lt_one hq (by decide : 10 ≠ 0)
  have hq20 := norm_pow_lt_one hq (by decide : 20 ≠ 0)
  rw [ramanujanF_eq_qPochhammerInf (by simpa [show q * q ^ 9 = q ^ 10 by ring] using hq10),
    ramanujanF_eq_qPochhammerInf (by simpa [show q ^ 3 * q ^ 7 = q ^ 10 by ring] using hq10),
    show q * q ^ 9 = q ^ 10 by ring, show q ^ 3 * q ^ 7 = q ^ 10 by ring,
    chi_def, fSub_eq_qPochhammerInf hq5, fSub_eq_qPochhammerInf hq20]
  have h5 := qPochhammerInf_neg_odd_mod5 hq
  have hev5 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 5) hq5
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show q ^ 5 * q ^ 5 = q ^ 10 by ring] at hev5
  have hsq10 : qPochhammerInf (q ^ 20) (q ^ 20) =
      qPochhammerInf (q ^ 10) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10) := by
    have h := QSeries.qPochhammerInf_sq_eq_mul_neg hq10
    rwa [show (q ^ 10) ^ 2 = q ^ 20 by ring] at h
  have hev_n5 : qPochhammerInf (-q ^ 5) (q ^ 5) =
      qPochhammerInf (-q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q ^ 5) hq5
    rwa [show (q ^ 5) ^ 2 = q ^ 10 by ring, show -q ^ 5 * q ^ 5 = -q ^ 10 by ring] at h
  have heul5 : qPochhammerInf (-q ^ 5) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 10) = 1 := by
    have h := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq5
    rwa [show (q ^ 5) ^ 2 = q ^ 10 by ring] at h
  have hprod : qPochhammerInf (-q ^ 5) (q ^ 10) *
      (qPochhammerInf (q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10)) = 1 := by
    calc qPochhammerInf (-q ^ 5) (q ^ 10) *
          (qPochhammerInf (q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10))
        = (qPochhammerInf (-q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10)) *
            qPochhammerInf (q ^ 5) (q ^ 10) := by ring
      _ = qPochhammerInf (-q ^ 5) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 10) := by rw [← hev_n5]
      _ = 1 := heul5
  calc (qPochhammerInf (-q) (q ^ 10) * qPochhammerInf (-q ^ 9) (q ^ 10) *
          qPochhammerInf (q ^ 10) (q ^ 10)) *
        (qPochhammerInf (-q ^ 3) (q ^ 10) * qPochhammerInf (-q ^ 7) (q ^ 10) *
          qPochhammerInf (q ^ 10) (q ^ 10))
      = (qPochhammerInf (-q) (q ^ 10) * qPochhammerInf (-q ^ 3) (q ^ 10) *
          qPochhammerInf (-q ^ 5) (q ^ 10) * qPochhammerInf (-q ^ 7) (q ^ 10) *
          qPochhammerInf (-q ^ 9) (q ^ 10)) *
          (qPochhammerInf (q ^ 5) (q ^ 10) * qPochhammerInf (q ^ 10) (q ^ 10)) *
          (qPochhammerInf (q ^ 10) (q ^ 10) * qPochhammerInf (-q ^ 10) (q ^ 10)) := by
        linear_combination
          (qPochhammerInf (-q) (q ^ 10) * qPochhammerInf (-q ^ 9) (q ^ 10) *
            qPochhammerInf (q ^ 10) (q ^ 10) ^ 2 *
            qPochhammerInf (-q ^ 3) (q ^ 10) * qPochhammerInf (-q ^ 7) (q ^ 10)) * hprod.symm
    _ = qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 5) (q ^ 5) *
          qPochhammerInf (q ^ 20) (q ^ 20) := by
        rw [← h5, ← hev5, ← hsq10]

end Papers.arxiv_2604_22267
