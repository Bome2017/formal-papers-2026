module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.TernaryHeight
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Core Definitions and Arithmetic Coordinate APIs

This module introduces the paper-specific coefficient indexing, Chinese remainder coordinate
system, characteristic representability function, shifted coefficient sums, and modular parameters
used throughout Gennady Bachman's *On Heights and Diameters of Ternary Cyclotomic and
Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`), stated over the canonical
`Polynomial.inclusionExclusionTernary`, `Polynomial.coeffSet`, `Polynomial.coeffMax`,
`Polynomial.coeffMin`, `Polynomial.coeffHeight`, and `Polynomial.coeffDiameter` carriers.

## Main declarations

- `phiTriple`, `ieCoeff`: degree $\varphi(p,q,r) = (p-1)(q-1)(r-1)$ and integer-indexed
  coefficients $a_m$ (extended by $0$ for $m < 0$), together with constant-term, palindromicity,
  and sign-change lemmas.
- `leastResidue`: least nonnegative residue $\langle n \rangle_m \in [0, m)$.
- `xUnit`, `yUnit`, `zUnit`, `xCoord`, `yCoord`, `zCoord`, `deltaCoord`: unique CRT
  representation $n = x_n qr + y_n pr + z_n pq + \delta_n pqr$.
- `chi`, `fWeight`, `rInv`: representability indicator $\chi(n) = \mathbf{1}_{\delta_n = 0}$,
  weight $f_T(n) = x_n q + y_n p$, and inverse $r^*$ modulo $pq$.
- `subRange`, `argRange`, `shiftSum`, `memM`: intervals $I_x$, argument ranges $\mathcal{N}_M$,
  shifted sums $S(Q, R; M)$, and the admissible family $\mathcal{M}$.
- `sParam`, `utParam`, `usParam`, `vtaParam`, `etaParam`, `etaSigned`, `xPrime`, `yPrime`:
  Theorem 3 arithmetic parameters $s, \underline{t}, \underline{s}, \vartheta, \eta, \eta_R,
  x'_n, y'_n$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 2 (`main.tex:131-163`, `241-249`): `phiTriple`, `ieCoeff`, `sParam`, `utParam`,
    `usParam`, `coeffMin_inclusionExclusionTernary_le_neg_one`.
  - Section 4 (`main.tex:340-427`): `xUnit`, `yUnit`, `zUnit`, `xCoord`, `yCoord`, `zCoord`,
    `deltaCoord`, `chi`, `leastResidue`, `rInv`, `fWeight`, `subRange`, `argRange`.
  - Section 5 (`main.tex:490-593`): `shiftSum`, `memM`, `vtaParam`, `etaParam`, `etaSigned`,
    `xPrime`, `yPrime`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section InclusionExclusion

/-- Degree formula $\varphi(T) = (p - 1)(q - 1)(r - 1)$ for the ternary inclusion-exclusion
polynomial $Q_{\{p,q,r\}}$. -/
def phiTriple (p q r : ℕ) : ℕ :=
  (p - 1) * (q - 1) * (r - 1)

theorem phiTriple_def (p q r : ℕ) : phiTriple p q r = (p - 1) * (q - 1) * (r - 1) := by
  rfl

/-- For pairwise coprime $p, q, r \ge 1$, `phiTriple p q r` equals the degree of
`inclusionExclusionTernary p q r ℤ`. -/
theorem phiTriple_eq_natDegree {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    phiTriple p q r = (inclusionExclusionTernary p q r ℤ).natDegree := by
  rw [phiTriple_def, natDegree_inclusionExclusionTernary hp hq hr hpq hqr hrp ℤ]

/-- For $p, q, r \ge 1$, `phiTriple p q r < p * q * r`. -/
theorem phiTriple_lt_mul {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    phiTriple p q r < p * q * r := by
  rw [phiTriple_def]
  rcases eq_or_ne p 1 with rfl | hp1
  · simp only [Nat.sub_self, zero_mul]
    exact Nat.mul_pos (Nat.mul_pos hp hq) hr
  rcases eq_or_ne q 1 with rfl | hq1
  · simp only [Nat.sub_self, mul_zero, zero_mul]
    exact Nat.mul_pos (Nat.mul_pos hp hq) hr
  have hpq_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  calc
    (p - 1) * (q - 1) * (r - 1) < (p - 1) * (q - 1) * r :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hr Nat.zero_lt_one) hpq_pos
    _ ≤ p * q * r :=
        Nat.mul_le_mul_right r (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))

/-- The $m$-th coefficient $a_m$ of $Q_{\{p,q,r\}}$, extended by $0$ for $m < 0$. -/
noncomputable def ieCoeff (p q r : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (inclusionExclusionTernary p q r ℤ).coeff m.toNat else 0

theorem ieCoeff_def (p q r : ℕ) (m : ℤ) :
    ieCoeff p q r m = if 0 ≤ m then (inclusionExclusionTernary p q r ℤ).coeff m.toNat else 0 := by
  rfl

@[simp]
theorem ieCoeff_of_neg {p q r : ℕ} {m : ℤ} (hm : m < 0) : ieCoeff p q r m = 0 := by
  rw [ieCoeff_def]
  split_ifs with h
  · exact absurd h (not_le.2 hm)
  · rfl

@[simp]
theorem ieCoeff_ofNat (p q r m : ℕ) :
    ieCoeff p q r (m : ℤ) = (inclusionExclusionTernary p q r ℤ).coeff m := by
  rw [ieCoeff_def]
  split_ifs with h
  · rw [Int.toNat_natCast]
  · exact absurd (Int.natCast_nonneg m) h

/-- For $m \ge 0$, `ieCoeff p q r m` is the `m.toNat`-th coefficient of $Q_{\{p,q,r\}}$. -/
theorem ieCoeff_of_nonneg {p q r : ℕ} {m : ℤ} (hm : 0 ≤ m) :
    ieCoeff p q r m = (inclusionExclusionTernary p q r ℤ).coeff m.toNat := by
  rw [ieCoeff_def]
  split_ifs
  rfl

/-- The constant coefficient `ieCoeff p q r 0` equals $1$. -/
theorem ieCoeff_zero (p q r : ℕ) : ieCoeff p q r 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, ieCoeff_ofNat,
    coeff_zero_inclusionExclusionTernary p q r]

/-- For pairwise coprime $p, q, r \ge 1$, `ieCoeff p q r m = 0` whenever $m > \varphi(p, q, r)$. -/
theorem ieCoeff_eq_zero_of_phiTriple_lt {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : (phiTriple p q r : ℤ) < m) : ieCoeff p q r m = 0 := by
  have hm0 : 0 ≤ m := le_trans (Int.natCast_nonneg _) hm.le
  rw [ieCoeff_of_nonneg hm0]
  refine coeff_eq_zero_of_natDegree_lt ?_
  rw [← phiTriple_eq_natDegree hp hq hr hpq hqr hrp]
  omega

/-- Palindromicity of ternary inclusion-exclusion coefficients: $a_{\varphi(T)-m} = a_m$. -/
theorem ieCoeff_palindromic {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm0 : 0 ≤ m) (hm : m ≤ phiTriple p q r) :
    ieCoeff p q r ((phiTriple p q r : ℤ) - m) = ieCoeff p q r m := by
  have hdeg : (inclusionExclusionTernary p q r ℤ).natDegree = phiTriple p q r :=
    (phiTriple_eq_natDegree hp hq hr hpq hqr hrp).symm
  have hsub_nonneg : 0 ≤ (phiTriple p q r : ℤ) - m := by omega
  have hcast : ((phiTriple p q r : ℤ) - m).toNat = phiTriple p q r - m.toNat := by omega
  rw [ieCoeff_of_nonneg hsub_nonneg, ieCoeff_of_nonneg hm0, hcast]
  have hrev := reverse_inclusionExclusionTernary p q r
  have hcoeff := congrArg (fun f : ℤ[X] ↦ f.coeff m.toNat) hrev
  rw [coeff_reverse, hdeg, revAt_le (by omega)] at hcoeff
  exact hcoeff

/-- Evaluating $Q_{\{p,q,r\}}(1) = 1$ whenever $p$ and $q$ are coprime. -/
theorem eval_one_inclusionExclusionTernary {p q r : ℕ} (hpq : p.Coprime q) :
    (inclusionExclusionTernary p q r ℤ).eval 1 = 1 := by
  rw [inclusionExclusionTernary_def, eval_prod]
  refine Finset.prod_eq_one fun dp hdp ↦ ?_
  rw [eval_prod]
  refine Finset.prod_eq_one fun dq hdq ↦ ?_
  rw [eval_prod]
  refine Finset.prod_eq_one fun dr hdr ↦ ?_
  refine eval_one_cyclotomic_not_prime_pow fun {ℓ} hℓ k hk ↦ ?_
  have hdp_dvd : dp ∣ p := (Nat.mem_divisors.1 (Finset.mem_erase.1 hdp).2).1
  have hdq_dvd : dq ∣ q := (Nat.mem_divisors.1 (Finset.mem_erase.1 hdq).2).1
  have hdp1 : 1 < dp := by
    have hmem := Finset.mem_erase.1 hdp
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hdq1 : 1 < dq := by
    have hmem := Finset.mem_erase.1 hdq
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hcop : dp.Coprime dq := (hpq.coprime_dvd_left hdp_dvd).coprime_dvd_right hdq_dvd
  have hdp_pow : dp ∣ ℓ ^ k := hk ▸ Dvd.intro (dq * dr) (by ring)
  have hdq_pow : dq ∣ ℓ ^ k := hk ▸ Dvd.intro (dp * dr) (by ring)
  obtain ⟨p₁, hp₁_prime, hp₁_dvd⟩ := Nat.exists_prime_and_dvd hdp1.ne'
  obtain ⟨p₂, hp₂_prime, hp₂_dvd⟩ := Nat.exists_prime_and_dvd hdq1.ne'
  have hp₁_eq : p₁ = ℓ :=
    ((Nat.dvd_prime hℓ).1 (hp₁_prime.dvd_of_dvd_pow (hp₁_dvd.trans hdp_pow))).resolve_left
      hp₁_prime.ne_one
  have hp₂_eq : p₂ = ℓ :=
    ((Nat.dvd_prime hℓ).1 (hp₂_prime.dvd_of_dvd_pow (hp₂_dvd.trans hdq_pow))).resolve_left
      hp₂_prime.ne_one
  have hℓ_dvd_dp : ℓ ∣ dp := hp₁_eq ▸ hp₁_dvd
  have hℓ_dvd_dq : ℓ ∣ dq := hp₂_eq ▸ hp₂_dvd
  exact hℓ.ne_one (Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd hℓ_dvd_dp hℓ_dvd_dq))

/-- Every nontrivial ternary inclusion-exclusion polynomial has a negative coefficient $\le -1$. -/
theorem coeffMin_inclusionExclusionTernary_le_neg_one {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    (inclusionExclusionTernary p q r ℤ).coeffMin ≤ -1 := by
  let Q := inclusionExclusionTernary p q r ℤ
  have hdeg : Q.natDegree = phiTriple p q r :=
    (phiTriple_eq_natDegree (by omega) (by omega) (by omega) hpq hqr hrp).symm
  have hdeg_pos : 0 < Q.natDegree := by
    rw [hdeg, phiTriple_def]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have heval : Q.eval 1 = 1 := eval_one_inclusionExclusionTernary hpq
  rw [eval_eq_sum_range] at heval
  simp only [one_pow, mul_one] at heval
  have h0 : Q.coeff 0 = 1 := coeff_zero_inclusionExclusionTernary p q r ℤ
  have hlead : Q.coeff Q.natDegree = 1 := (inclusionExclusionTernary_monic p q r ℤ).leadingCoeff
  by_contra hnot
  have hmin0 : 0 ≤ Q.coeffMin := by
    change ¬ Q.coeffMin ≤ -1 at hnot
    omega
  have hnonneg : ∀ m ≤ Q.natDegree, 0 ≤ Q.coeff m := fun m hm ↦
    le_trans hmin0 (coeffMin_le_coeff (f := Q) hm)
  have hsplit : ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i =
      Q.coeff 0 + Q.coeff Q.natDegree +
        ∑ i ∈ ((Finset.range (Q.natDegree + 1)).erase 0).erase Q.natDegree, Q.coeff i := by
    have hm0 : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.2 (by omega)
    have hmd : Q.natDegree ∈ (Finset.range (Q.natDegree + 1)).erase 0 :=
      Finset.mem_erase.2 ⟨hdeg_pos.ne', Finset.mem_range.2 (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hmd]
    ring
  have hrest : 0 ≤ ∑ i ∈ ((Finset.range (Q.natDegree + 1)).erase 0).erase Q.natDegree,
      Q.coeff i := by
    refine Finset.sum_nonneg fun i hi ↦ hnonneg i ?_
    have hi' := Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2
    omega
  omega

theorem ieCoeff_mem_coeffSet_iff {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) {c : ℤ} :
    c ∈ (inclusionExclusionTernary p q r ℤ).coeffSet ↔
      ∃ m : ℤ, 0 ≤ m ∧ m ≤ phiTriple p q r ∧ ieCoeff p q r m = c := by
  rw [mem_coeffSet, ← phiTriple_eq_natDegree hp hq hr hpq hqr hrp]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, Int.natCast_nonneg m, Int.ofNat_le.2 hm, ieCoeff_ofNat p q r m⟩
  · rintro ⟨m, hm0, hm, rfl⟩
    refine ⟨m.toNat, by omega, ?_⟩
    rw [ieCoeff_of_nonneg hm0]

/-- Every integer-indexed coefficient `ieCoeff p q r m` is bounded above by `coeffMax`. -/
theorem ieCoeff_le_coeffMax {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (m : ℤ) :
    ieCoeff p q r m ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
  have h1 : 1 ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
    have hmem := (ieCoeff_mem_coeffSet_iff hp hq hr hpq hqr hrp).2
      ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r⟩
    exact le_coeffMax_of_mem hmem
  by_cases hm0 : 0 ≤ m
  · by_cases hm : m ≤ phiTriple p q r
    · exact le_coeffMax_of_mem
        ((ieCoeff_mem_coeffSet_iff hp hq hr hpq hqr hrp).2 ⟨m, hm0, hm, rfl⟩)
    · rw [ieCoeff_eq_zero_of_phiTriple_lt hp hq hr hpq hqr hrp (not_le.1 hm)]
      omega
  · rw [ieCoeff_of_neg (not_le.1 hm0)]
    omega

/-- For pairwise coprime $p, q, r \ge 2$, every `ieCoeff p q r m` is bounded below by `coeffMin`.
-/
theorem coeffMin_le_ieCoeff {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (m : ℤ) :
    (inclusionExclusionTernary p q r ℤ).coeffMin ≤ ieCoeff p q r m := by
  have hmin_neg : (inclusionExclusionTernary p q r ℤ).coeffMin ≤ -1 :=
    coeffMin_inclusionExclusionTernary_le_neg_one hp hq hr hpq hqr hrp
  by_cases hm0 : 0 ≤ m
  · by_cases hm : m ≤ phiTriple p q r
    · exact coeffMin_le_of_mem
        ((ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr hrp).2
          ⟨m, hm0, hm, rfl⟩)
    · rw [ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr hrp
        (not_le.1 hm)]
      omega
  · rw [ieCoeff_of_neg (not_le.1 hm0)]
    omega

/-- There exists an index $0 \le m \le \varphi(p, q, r)$ attaining `coeffMax`. -/
theorem exists_ieCoeff_eq_coeffMax {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ phiTriple p q r ∧
      ieCoeff p q r m = (inclusionExclusionTernary p q r ℤ).coeffMax :=
  (ieCoeff_mem_coeffSet_iff hp hq hr hpq hqr hrp).1 (coeffMax_mem _)

/-- There exists an index $0 \le m \le \varphi(p, q, r)$ attaining `coeffMin`. -/
theorem exists_ieCoeff_eq_coeffMin {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ phiTriple p q r ∧
      ieCoeff p q r m = (inclusionExclusionTernary p q r ℤ).coeffMin :=
  (ieCoeff_mem_coeffSet_iff hp hq hr hpq hqr hrp).1 (coeffMin_mem _)

end InclusionExclusion

section LeastResidue

/-- Least nonnegative residue $\langle n \rangle_m$ of $n \in \mathbb{Z}$ modulo
$m \in \mathbb{N}$. -/
def leastResidue (n : ℤ) (m : ℕ) : ℤ :=
  n % (m : ℤ)

theorem leastResidue_def (n : ℤ) (m : ℕ) : leastResidue n m = n % (m : ℤ) := by
  rfl

/-- For `m > 0`, `leastResidue n m` is nonnegative. -/
theorem leastResidue_nonneg (n : ℤ) {m : ℕ} (hm : 0 < m) : 0 ≤ leastResidue n m := by
  rw [leastResidue_def]
  exact Int.emod_nonneg n (by positivity)

/-- For `m > 0`, `leastResidue n m < m`. -/
theorem leastResidue_lt (n : ℤ) {m : ℕ} (hm : 0 < m) : leastResidue n m < m := by
  rw [leastResidue_def]
  exact Int.emod_lt_of_pos n (by positivity)

/-- `leastResidue n m` is congruent to `n` modulo `m`. -/
theorem leastResidue_modEq (n : ℤ) (m : ℕ) : leastResidue n m ≡ n [ZMOD m] := by
  rw [leastResidue_def]
  exact Int.mod_modEq n m

/-- Uniqueness of `leastResidue n m` as the representative `a ∈ [0, m)` congruent to `n`
modulo `m`. -/
theorem leastResidue_eq_of_modEq {n a : ℤ} {m : ℕ} (hmod : a ≡ n [ZMOD m])
    (ha0 : 0 ≤ a) (ham : a < m) : leastResidue n m = a := by
  have h : n % (m : ℤ) = a % (m : ℤ) := hmod.symm
  rw [leastResidue_def, h, Int.emod_eq_of_lt ha0 ham]

theorem leastResidue_eq_iff {n a : ℤ} {m : ℕ} (hm : 0 < m) :
    leastResidue n m = a ↔ a ≡ n [ZMOD m] ∧ 0 ≤ a ∧ a < m := by
  constructor
  · rintro rfl
    exact ⟨leastResidue_modEq n m, leastResidue_nonneg n hm, leastResidue_lt n hm⟩
  · rintro ⟨hmod, ha0, ham⟩
    exact leastResidue_eq_of_modEq hmod ha0 ham

/-- For `0 ≤ a < m`, `leastResidue a m = a`. -/
theorem leastResidue_of_nonneg_of_lt {a : ℤ} {m : ℕ} (ha0 : 0 ≤ a) (ham : a < m) :
    leastResidue a m = a := by
  rw [leastResidue_def, Int.emod_eq_of_lt ha0 ham]

/-- Congruent integers modulo `m` have the same `leastResidue` modulo `m`. -/
theorem leastResidue_eq_of_modEq_of_eq {a b : ℤ} {m : ℕ} (h : a ≡ b [ZMOD m]) :
    leastResidue a m = leastResidue b m := by
  rw [leastResidue_def, leastResidue_def]
  exact h

/-- Explicit formula for `leastResidue (-n) m` in terms of `leastResidue n m` when `m > 0`. -/
theorem leastResidue_neg {n : ℤ} {m : ℕ} (hm : 0 < m) :
    leastResidue (-n) m =
      if leastResidue n m = 0 then 0 else (m : ℤ) - leastResidue n m := by
  have hm0 : 0 ≤ leastResidue n m := leastResidue_nonneg n hm
  have hm_lt : leastResidue n m < m := leastResidue_lt n hm
  have hmod : leastResidue n m ≡ n [ZMOD m] := leastResidue_modEq n m
  split_ifs with h0
  · refine leastResidue_eq_of_modEq ?_ le_rfl (by positivity)
    simpa [h0] using hmod.neg
  · refine leastResidue_eq_of_modEq ?_ (by omega) (by omega)
    have hneg : -(leastResidue n m) ≡ -n [ZMOD m] := hmod.neg
    have hshift : (m : ℤ) - leastResidue n m ≡ -(leastResidue n m) [ZMOD m] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      ring
    exact hshift.trans hneg

end LeastResidue

section CRTCoordinates

/-- Fundamental unit coordinate $x_1 \in [0, p)$ with $x_1 qr \equiv 1 \pmod p$. -/
def xUnit (p q r : ℕ) : ℤ :=
  (((q * r : ZMod p)⁻¹).val : ℤ)

/-- Fundamental unit coordinate $y_1 \in [0, q)$ with $y_1 pr \equiv 1 \pmod q$. -/
def yUnit (p q r : ℕ) : ℤ :=
  (((p * r : ZMod q)⁻¹).val : ℤ)

/-- Fundamental unit coordinate $z_1 \in [0, r)$ with $z_1 pq \equiv 1 \pmod r$. -/
def zUnit (p q r : ℕ) : ℤ :=
  (((p * q : ZMod r)⁻¹).val : ℤ)

theorem xUnit_def (p q r : ℕ) : xUnit p q r = (((q * r : ZMod p)⁻¹).val : ℤ) := by
  rfl

theorem yUnit_def (p q r : ℕ) : yUnit p q r = (((p * r : ZMod q)⁻¹).val : ℤ) := by
  rfl

theorem zUnit_def (p q r : ℕ) : zUnit p q r = (((p * q : ZMod r)⁻¹).val : ℤ) := by
  rfl

/-- `xUnit p q r` is nonnegative. -/
theorem xUnit_nonneg (p q r : ℕ) : 0 ≤ xUnit p q r := by
  rw [xUnit_def]
  exact Int.natCast_nonneg _

/-- `yUnit p q r` is nonnegative. -/
theorem yUnit_nonneg (p q r : ℕ) : 0 ≤ yUnit p q r := by
  rw [yUnit_def]
  exact Int.natCast_nonneg _

/-- `zUnit p q r` is nonnegative. -/
theorem zUnit_nonneg (p q r : ℕ) : 0 ≤ zUnit p q r := by
  rw [zUnit_def]
  exact Int.natCast_nonneg _

/-- For `p > 0`, `xUnit p q r < p`. -/
theorem xUnit_lt {p : ℕ} (hp : 0 < p) (q r : ℕ) : xUnit p q r < p := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [xUnit_def]
  exact Int.ofNat_lt.2 (ZMod.val_lt _)

/-- For `q > 0`, `yUnit p q r < q`. -/
theorem yUnit_lt (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) : yUnit p q r < q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [yUnit_def]
  exact Int.ofNat_lt.2 (ZMod.val_lt _)

/-- For `r > 0`, `zUnit p q r < r`. -/
theorem zUnit_lt (p q : ℕ) {r : ℕ} (hr : 0 < r) : zUnit p q r < r := by
  have : NeZero r := ⟨hr.ne'⟩
  rw [zUnit_def]
  exact Int.ofNat_lt.2 (ZMod.val_lt _)

/-- When `p` is coprime to `q` and `r`, `xUnit p q r * (q * r) ≡ 1 [ZMOD p]`. -/
theorem xUnit_mul_modEq {p q r : ℕ} (hpq : p.Coprime q) (hrp : r.Coprime p) :
    xUnit p q r * ((q : ℤ) * r) ≡ 1 [ZMOD p] := by
  rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, xUnit_def]
  push_cast
  have hmul : (((q : ZMod p) * r)⁻¹).val * ((q : ZMod p) * r) = 1 := by
    rw [← Nat.cast_mul q r]
    exact ZMod.val_inv_mul (hpq.symm.mul_left hrp)
  rw [hmul, sub_self]

/-- When `q` is coprime to `p` and `r`, `yUnit p q r * (p * r) ≡ 1 [ZMOD q]`. -/
theorem yUnit_mul_modEq {p q r : ℕ} (hpq : p.Coprime q) (hqr : q.Coprime r) :
    yUnit p q r * ((p : ℤ) * r) ≡ 1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, yUnit_def]
  push_cast
  have hmul : (((p : ZMod q) * r)⁻¹).val * ((p : ZMod q) * r) = 1 := by
    rw [← Nat.cast_mul p r]
    exact ZMod.val_inv_mul (hpq.mul_left hqr.symm)
  rw [hmul, sub_self]

/-- When `r` is coprime to `p` and `q`, `zUnit p q r * (p * q) ≡ 1 [ZMOD r]`. -/
theorem zUnit_mul_modEq {p q r : ℕ} (hqr : q.Coprime r) (hrp : r.Coprime p) :
    zUnit p q r * ((p : ℤ) * q) ≡ 1 [ZMOD r] := by
  rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, zUnit_def]
  push_cast
  have hmul : (((p : ZMod r) * q)⁻¹).val * ((p : ZMod r) * q) = 1 := by
    rw [← Nat.cast_mul p q]
    exact ZMod.val_inv_mul (hrp.symm.mul_left hqr)
  rw [hmul, sub_self]

/-- CRT coordinate $x_n \in [0, p)$ in $n = x_n qr + y_n pr + z_n pq + \delta_n pqr$. -/
def xCoord (p q r : ℕ) (n : ℤ) : ℤ :=
  leastResidue (n * xUnit p q r) p

/-- CRT coordinate $y_n \in [0, q)$ in $n = x_n qr + y_n pr + z_n pq + \delta_n pqr$. -/
def yCoord (p q r : ℕ) (n : ℤ) : ℤ :=
  leastResidue (n * yUnit p q r) q

/-- CRT coordinate $z_n \in [0, r)$ in $n = x_n qr + y_n pr + z_n pq + \delta_n pqr$. -/
def zCoord (p q r : ℕ) (n : ℤ) : ℤ :=
  leastResidue (n * zUnit p q r) r

/-- CRT quotient coordinate $\delta_n \in \mathbb{Z}$ in
$n = x_n qr + y_n pr + z_n pq + \delta_n pqr$. -/
def deltaCoord (p q r : ℕ) (n : ℤ) : ℤ :=
  (n - (xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
    zCoord p q r n * (p * q))) / ((p * q * r : ℕ) : ℤ)

theorem xCoord_def (p q r : ℕ) (n : ℤ) :
    xCoord p q r n = leastResidue (n * xUnit p q r) p := by
  rfl

theorem yCoord_def (p q r : ℕ) (n : ℤ) :
    yCoord p q r n = leastResidue (n * yUnit p q r) q := by
  rfl

theorem zCoord_def (p q r : ℕ) (n : ℤ) :
    zCoord p q r n = leastResidue (n * zUnit p q r) r := by
  rfl

theorem deltaCoord_def (p q r : ℕ) (n : ℤ) :
    deltaCoord p q r n = (n - (xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
      zCoord p q r n * (p * q))) / ((p * q * r : ℕ) : ℤ) := by
  rfl

/-- For `p > 0`, `0 ≤ xCoord p q r n`. -/
theorem xCoord_nonneg {p : ℕ} (hp : 0 < p) (q r : ℕ) (n : ℤ) : 0 ≤ xCoord p q r n := by
  rw [xCoord_def]
  exact leastResidue_nonneg _ hp

/-- For `p > 0`, `xCoord p q r n < p`. -/
theorem xCoord_lt {p : ℕ} (hp : 0 < p) (q r : ℕ) (n : ℤ) : xCoord p q r n < p := by
  rw [xCoord_def]
  exact leastResidue_lt _ hp

/-- For `q > 0`, `0 ≤ yCoord p q r n`. -/
theorem yCoord_nonneg (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (n : ℤ) : 0 ≤ yCoord p q r n := by
  rw [yCoord_def]
  exact leastResidue_nonneg _ hq

/-- For `q > 0`, `yCoord p q r n < q`. -/
theorem yCoord_lt (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (n : ℤ) : yCoord p q r n < q := by
  rw [yCoord_def]
  exact leastResidue_lt _ hq

/-- For `r > 0`, `0 ≤ zCoord p q r n`. -/
theorem zCoord_nonneg (p q : ℕ) {r : ℕ} (hr : 0 < r) (n : ℤ) : 0 ≤ zCoord p q r n := by
  rw [zCoord_def]
  exact leastResidue_nonneg _ hr

/-- For `r > 0`, `zCoord p q r n < r`. -/
theorem zCoord_lt (p q : ℕ) {r : ℕ} (hr : 0 < r) (n : ℤ) : zCoord p q r n < r := by
  rw [zCoord_def]
  exact leastResidue_lt _ hr

/-- For `p > 0`, `xCoord p q r 1 = xUnit p q r`. -/
theorem xCoord_one {p : ℕ} (hp : 0 < p) (q r : ℕ) : xCoord p q r 1 = xUnit p q r := by
  rw [xCoord_def, one_mul, leastResidue_of_nonneg_of_lt (xUnit_nonneg p q r) (xUnit_lt hp q r)]

/-- For `q > 0`, `yCoord p q r 1 = yUnit p q r`. -/
theorem yCoord_one (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) : yCoord p q r 1 = yUnit p q r := by
  rw [yCoord_def, one_mul, leastResidue_of_nonneg_of_lt (yUnit_nonneg p q r) (yUnit_lt p hq r)]

/-- For `r > 0`, `zCoord p q r 1 = zUnit p q r`. -/
theorem zCoord_one (p q : ℕ) {r : ℕ} (hr : 0 < r) : zCoord p q r 1 = zUnit p q r := by
  rw [zCoord_def, one_mul, leastResidue_of_nonneg_of_lt (zUnit_nonneg p q r) (zUnit_lt p q hr)]

/-- For `p > 0`, `xCoord p q r n = leastResidue (n * xCoord p q r 1) p`. -/
theorem xCoord_eq_leastResidue {p : ℕ} (hp : 0 < p) (q r : ℕ) (n : ℤ) :
    xCoord p q r n = leastResidue (n * xCoord p q r 1) p := by
  rw [xCoord_def, xCoord_one hp q r]

/-- For `q > 0`, `yCoord p q r n = leastResidue (n * yCoord p q r 1) q`. -/
theorem yCoord_eq_leastResidue (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (n : ℤ) :
    yCoord p q r n = leastResidue (n * yCoord p q r 1) q := by
  rw [yCoord_def, yCoord_one p hq r]

/-- For `r > 0`, `zCoord p q r n = leastResidue (n * zCoord p q r 1) r`. -/
theorem zCoord_eq_leastResidue (p q : ℕ) {r : ℕ} (hr : 0 < r) (n : ℤ) :
    zCoord p q r n = leastResidue (n * zCoord p q r 1) r := by
  rw [zCoord_def, zCoord_one p q hr]

/-- When `p` is coprime to `q` and `r`, `n ≡ xCoord p q r n * (q * r) [ZMOD p]`. -/
theorem xCoord_modEq {p q r : ℕ} (hpq : p.Coprime q) (hrp : r.Coprime p) (n : ℤ) :
    n ≡ xCoord p q r n * ((q : ℤ) * r) [ZMOD p] := by
  rw [xCoord_def]
  have h1 : leastResidue (n * xUnit p q r) p * ((q : ℤ) * r) ≡
      (n * xUnit p q r) * ((q : ℤ) * r) [ZMOD p] :=
    (leastResidue_modEq _ p).mul_right _
  have h2 : n * (xUnit p q r * ((q : ℤ) * r)) ≡ n * 1 [ZMOD p] :=
    (xUnit_mul_modEq hpq hrp).mul_left n
  rw [mul_one] at h2
  have h1' : leastResidue (n * xUnit p q r) p * ((q : ℤ) * r) ≡
      n * (xUnit p q r * ((q : ℤ) * r)) [ZMOD p] := by
    simpa [mul_assoc] using h1
  exact (h1'.trans h2).symm

/-- When `q` is coprime to `p` and `r`, `n ≡ yCoord p q r n * (p * r) [ZMOD q]`. -/
theorem yCoord_modEq {p q r : ℕ} (hpq : p.Coprime q) (hqr : q.Coprime r) (n : ℤ) :
    n ≡ yCoord p q r n * ((p : ℤ) * r) [ZMOD q] := by
  rw [yCoord_def]
  have h1 : leastResidue (n * yUnit p q r) q * ((p : ℤ) * r) ≡
      (n * yUnit p q r) * ((p : ℤ) * r) [ZMOD q] :=
    (leastResidue_modEq _ q).mul_right _
  have h2 : n * (yUnit p q r * ((p : ℤ) * r)) ≡ n * 1 [ZMOD q] :=
    (yUnit_mul_modEq hpq hqr).mul_left n
  rw [mul_one] at h2
  have h1' : leastResidue (n * yUnit p q r) q * ((p : ℤ) * r) ≡
      n * (yUnit p q r * ((p : ℤ) * r)) [ZMOD q] := by
    simpa [mul_assoc] using h1
  exact (h1'.trans h2).symm

/-- When `r` is coprime to `p` and `q`, `n ≡ zCoord p q r n * (p * q) [ZMOD r]`. -/
theorem zCoord_modEq {p q r : ℕ} (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    n ≡ zCoord p q r n * ((p : ℤ) * q) [ZMOD r] := by
  rw [zCoord_def]
  have h1 : leastResidue (n * zUnit p q r) r * ((p : ℤ) * q) ≡
      (n * zUnit p q r) * ((p : ℤ) * q) [ZMOD r] :=
    (leastResidue_modEq _ r).mul_right _
  have h2 : n * (zUnit p q r * ((p : ℤ) * q)) ≡ n * 1 [ZMOD r] :=
    (zUnit_mul_modEq hqr hrp).mul_left n
  rw [mul_one] at h2
  have h1' : leastResidue (n * zUnit p q r) r * ((p : ℤ) * q) ≡
      n * (zUnit p q r * ((p : ℤ) * q)) [ZMOD r] := by
    simpa [mul_assoc] using h1
  exact (h1'.trans h2).symm

/-- Fundamental CRT representation (4.2): $n = x_n qr + y_n pr + z_n pq + \delta_n pqr$. -/
theorem crt_decomp {p q r : ℕ} (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (n : ℤ) :
    n = xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
      zCoord p q r n * (p * q) + deltaCoord p q r n * (p * q * r) := by
  let rem : ℤ := n - (xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
    zCoord p q r n * (p * q))
  have hp_dvd : (p : ℤ) ∣ rem := by
    have hx := Int.modEq_iff_dvd.1 (xCoord_modEq hpq hrp n)
    have hEq : rem = (xCoord p q r n * (q * r) - n) * (-1) -
        (yCoord p q r n * r + zCoord p q r n * q) * p := by
      simp only [rem]
      ring
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_left hx (-1)) (dvd_mul_left (p : ℤ) _)
  have hq_dvd : (q : ℤ) ∣ rem := by
    have hy := Int.modEq_iff_dvd.1 (yCoord_modEq hpq hqr n)
    have hEq : rem = (yCoord p q r n * (p * r) - n) * (-1) -
        (xCoord p q r n * r + zCoord p q r n * p) * q := by
      simp only [rem]
      ring
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_left hy (-1)) (dvd_mul_left (q : ℤ) _)
  have hr_dvd : (r : ℤ) ∣ rem := by
    have hz := Int.modEq_iff_dvd.1 (zCoord_modEq hqr hrp n)
    have hEq : rem = (zCoord p q r n * (p * q) - n) * (-1) -
        (xCoord p q r n * q + yCoord p q r n * p) * r := by
      simp only [rem]
      ring
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_left hz (-1)) (dvd_mul_left (r : ℤ) _)
  have hpqr_dvd : ((p * q * r : ℕ) : ℤ) ∣ rem := by
    rw [Int.natCast_dvd] at hp_dvd hq_dvd hr_dvd ⊢
    exact (hrp.symm.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd) hr_dvd
  have hdiv : rem / ((p * q * r : ℕ) : ℤ) * ((p * q * r : ℕ) : ℤ) = rem :=
    Int.ediv_mul_cancel hpqr_dvd
  have hdelta : deltaCoord p q r n = rem / ((p * q * r : ℕ) : ℤ) := by
    rw [deltaCoord_def]
  rw [hdelta]
  push_cast at hdiv ⊢
  have hrem_eq : rem = n - (xCoord p q r n * (q * r) + yCoord p q r n * (p * r) +
      zCoord p q r n * (p * q)) := rfl
  linarith

/-- Uniqueness of the CRT representation (4.2). -/
theorem crt_unique {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n x y z d : ℤ} (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y) (hyq : y < q)
    (hz0 : 0 ≤ z) (hzr : z < r)
    (heq : n = x * (q * r) + y * (p * r) + z * (p * q) + d * (p * q * r)) :
    x = xCoord p q r n ∧ y = yCoord p q r n ∧ z = zCoord p q r n ∧ d = deltaCoord p q r n := by
  have hx : x = xCoord p q r n := by
    have hmod_x : x * ((q : ℤ) * r) ≡ n [ZMOD p] := by
      rw [heq, Int.modEq_iff_dvd]
      refine ⟨y * r + z * q + d * (q * r), ?_⟩
      ring
    have hmod_cx : xCoord p q r n * ((q : ℤ) * r) ≡ n [ZMOD p] :=
      (xCoord_modEq hpq hrp n).symm
    have hdiff : ((q : ℤ) * r) * (x - xCoord p q r n) ≡ 0 [ZMOD p] := by
      have h1 := hmod_x.sub hmod_cx
      rw [sub_self] at h1
      simpa [mul_comm, mul_sub] using h1
    have hdvd : (p : ℤ) ∣ ((q : ℤ) * r) * (x - xCoord p q r n) := by
      simpa using Int.modEq_iff_dvd.1 hdiff.symm
    have hp_dvd : (p : ℤ) ∣ x - xCoord p q r n := by
      rw [Int.natCast_dvd] at hdvd ⊢
      have hdvd' : p ∣ (q * r) * (x - xCoord p q r n).natAbs := by
        simpa [Int.natAbs_mul] using hdvd
      exact (hpq.mul_right hrp.symm).dvd_of_dvd_mul_left hdvd'
    have h1 := xCoord_nonneg hp q r n
    have h2 := xCoord_lt hp q r n
    obtain ⟨k, hk⟩ := hp_dvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  have hy : y = yCoord p q r n := by
    have hmod_y : y * ((p : ℤ) * r) ≡ n [ZMOD q] := by
      rw [heq, Int.modEq_iff_dvd]
      refine ⟨x * r + z * p + d * (p * r), ?_⟩
      ring
    have hmod_cy : yCoord p q r n * ((p : ℤ) * r) ≡ n [ZMOD q] :=
      (yCoord_modEq hpq hqr n).symm
    have hdiff : ((p : ℤ) * r) * (y - yCoord p q r n) ≡ 0 [ZMOD q] := by
      have h1 := hmod_y.sub hmod_cy
      rw [sub_self] at h1
      simpa [mul_comm, mul_sub] using h1
    have hdvd : (q : ℤ) ∣ ((p : ℤ) * r) * (y - yCoord p q r n) := by
      simpa using Int.modEq_iff_dvd.1 hdiff.symm
    have hq_dvd : (q : ℤ) ∣ y - yCoord p q r n := by
      rw [Int.natCast_dvd] at hdvd ⊢
      have hdvd' : q ∣ (p * r) * (y - yCoord p q r n).natAbs := by
        simpa [Int.natAbs_mul] using hdvd
      exact (hpq.symm.mul_right hqr).dvd_of_dvd_mul_left hdvd'
    have h1 := yCoord_nonneg p hq r n
    have h2 := yCoord_lt p hq r n
    obtain ⟨k, hk⟩ := hq_dvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  have hz : z = zCoord p q r n := by
    have hmod_z : z * ((p : ℤ) * q) ≡ n [ZMOD r] := by
      rw [heq, Int.modEq_iff_dvd]
      refine ⟨x * q + y * p + d * (p * q), ?_⟩
      ring
    have hmod_cz : zCoord p q r n * ((p : ℤ) * q) ≡ n [ZMOD r] :=
      (zCoord_modEq hqr hrp n).symm
    have hdiff : ((p : ℤ) * q) * (z - zCoord p q r n) ≡ 0 [ZMOD r] := by
      have h1 := hmod_z.sub hmod_cz
      rw [sub_self] at h1
      simpa [mul_comm, mul_sub] using h1
    have hdvd : (r : ℤ) ∣ ((p : ℤ) * q) * (z - zCoord p q r n) := by
      simpa using Int.modEq_iff_dvd.1 hdiff.symm
    have hr_dvd : (r : ℤ) ∣ z - zCoord p q r n := by
      rw [Int.natCast_dvd] at hdvd ⊢
      have hdvd' : r ∣ (p * q) * (z - zCoord p q r n).natAbs := by
        simpa [Int.natAbs_mul] using hdvd
      exact (hrp.mul_right hqr.symm).dvd_of_dvd_mul_left hdvd'
    have h1 := zCoord_nonneg p q hr n
    have h2 := zCoord_lt p q hr n
    obtain ⟨k, hk⟩ := hr_dvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  refine ⟨hx, hy, hz, ?_⟩
  have hdec := crt_decomp hpq hqr hrp n
  rw [← hx, ← hy, ← hz] at hdec
  have hpqr_pos : (0 : ℤ) < (p : ℤ) * q * r := by positivity
  nlinarith

/-- For `p > 0`, `xCoord p q r 0 = 0`. -/
theorem xCoord_zero {p : ℕ} (hp : 0 < p) (q r : ℕ) : xCoord p q r 0 = 0 := by
  rw [xCoord_def, zero_mul, leastResidue_of_nonneg_of_lt le_rfl (by positivity)]

/-- For `q > 0`, `yCoord p q r 0 = 0`. -/
theorem yCoord_zero (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) : yCoord p q r 0 = 0 := by
  rw [yCoord_def, zero_mul, leastResidue_of_nonneg_of_lt le_rfl (by positivity)]

/-- For `r > 0`, `zCoord p q r 0 = 0`. -/
theorem zCoord_zero (p q : ℕ) {r : ℕ} (hr : 0 < r) : zCoord p q r 0 = 0 := by
  rw [zCoord_def, zero_mul, leastResidue_of_nonneg_of_lt le_rfl (by positivity)]

/-- Addition law for `xCoord` modulo `p`. -/
theorem xCoord_add (p q r : ℕ) (a b : ℤ) :
    xCoord p q r (a + b) = leastResidue (xCoord p q r a + xCoord p q r b) p := by
  rw [xCoord_def, xCoord_def, xCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  have h := (leastResidue_modEq (a * xUnit p q r) p).add (leastResidue_modEq (b * xUnit p q r) p)
  simpa [add_mul] using h.symm

/-- Addition law for `yCoord` modulo `q`. -/
theorem yCoord_add (p q r : ℕ) (a b : ℤ) :
    yCoord p q r (a + b) = leastResidue (yCoord p q r a + yCoord p q r b) q := by
  rw [yCoord_def, yCoord_def, yCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  have h := (leastResidue_modEq (a * yUnit p q r) q).add (leastResidue_modEq (b * yUnit p q r) q)
  simpa [add_mul] using h.symm

/-- Addition law for `zCoord` modulo `r`. -/
theorem zCoord_add (p q r : ℕ) (a b : ℤ) :
    zCoord p q r (a + b) = leastResidue (zCoord p q r a + zCoord p q r b) r := by
  rw [zCoord_def, zCoord_def, zCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  have h := (leastResidue_modEq (a * zUnit p q r) r).add (leastResidue_modEq (b * zUnit p q r) r)
  simpa [add_mul] using h.symm

/-- Negation formula for `xCoord` when `p > 0`. -/
theorem xCoord_neg {p : ℕ} (hp : 0 < p) (q r : ℕ) (n : ℤ) :
    xCoord p q r (-n) = if xCoord p q r n = 0 then 0 else (p : ℤ) - xCoord p q r n := by
  rw [xCoord_def, xCoord_def, neg_mul]
  exact leastResidue_neg hp

/-- Negation formula for `yCoord` when `q > 0`. -/
theorem yCoord_neg (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (n : ℤ) :
    yCoord p q r (-n) = if yCoord p q r n = 0 then 0 else (q : ℤ) - yCoord p q r n := by
  rw [yCoord_def, yCoord_def, neg_mul]
  exact leastResidue_neg hq

/-- Negation formula for `zCoord` when `r > 0`. -/
theorem zCoord_neg (p q : ℕ) {r : ℕ} (hr : 0 < r) (n : ℤ) :
    zCoord p q r (-n) = if zCoord p q r n = 0 then 0 else (r : ℤ) - zCoord p q r n := by
  rw [zCoord_def, zCoord_def, neg_mul]
  exact leastResidue_neg hr

/-- `xCoord` is invariant under shifts by multiples of `p`. -/
theorem xCoord_add_mul_left (p q r : ℕ) (n k : ℤ) :
    xCoord p q r (n + k * p) = xCoord p q r n := by
  rw [xCoord_def, xCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * xUnit p q r), ?_⟩
  ring

/-- `yCoord` is invariant under shifts by multiples of `q`. -/
theorem yCoord_add_mul_left (p q r : ℕ) (n k : ℤ) :
    yCoord p q r (n + k * q) = yCoord p q r n := by
  rw [yCoord_def, yCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * yUnit p q r), ?_⟩
  ring

/-- `zCoord` is invariant under shifts by multiples of `r`. -/
theorem zCoord_add_mul_left (p q r : ℕ) (n k : ℤ) :
    zCoord p q r (n + k * r) = zCoord p q r n := by
  rw [zCoord_def, zCoord_def]
  refine leastResidue_eq_of_modEq_of_eq ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * zUnit p q r), ?_⟩
  ring

/-- `xCoord` vanishes on multiples of `p`. -/
theorem xCoord_mul_left (p q r : ℕ) (k : ℤ) : xCoord p q r (k * p) = 0 := by
  rw [xCoord_def, leastResidue_def, mul_comm k (p : ℤ), mul_assoc, Int.mul_emod_right]

/-- `yCoord` vanishes on multiples of `q`. -/
theorem yCoord_mul_left (p q r : ℕ) (k : ℤ) : yCoord p q r (k * q) = 0 := by
  rw [yCoord_def, leastResidue_def, mul_comm k (q : ℤ), mul_assoc, Int.mul_emod_right]

/-- `zCoord` vanishes on multiples of `r`. -/
theorem zCoord_mul_left (p q r : ℕ) (k : ℤ) : zCoord p q r (k * r) = 0 := by
  rw [zCoord_def, leastResidue_def, mul_comm k (r : ℤ), mul_assoc, Int.mul_emod_right]

/-- Shifting `n` by `k * (p * q * r)` translates `deltaCoord` by `k` for pairwise coprime
`p, q, r > 0`. -/
theorem deltaCoord_add_mul_triple {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n k : ℤ) :
    deltaCoord p q r (n + k * (p * q * r)) = deltaCoord p q r n + k := by
  have hx : xCoord p q r (n + k * (p * q * r)) = xCoord p q r n := by
    have hEq : n + k * ((p : ℤ) * q * r) = n + (k * (q * r)) * p := by ring
    rw [hEq, xCoord_add_mul_left]
  have hy : yCoord p q r (n + k * (p * q * r)) = yCoord p q r n := by
    have hEq : n + k * ((p : ℤ) * q * r) = n + (k * (p * r)) * q := by ring
    rw [hEq, yCoord_add_mul_left]
  have hz : zCoord p q r (n + k * (p * q * r)) = zCoord p q r n := by
    have hEq : n + k * ((p : ℤ) * q * r) = n + (k * (p * q)) * r := by ring
    rw [hEq, zCoord_add_mul_left]
  have h1 := crt_decomp hpq hqr hrp (n + k * (p * q * r))
  have h2 := crt_decomp hpq hqr hrp n
  rw [hx, hy, hz] at h1
  have hpqr_pos : (0 : ℤ) < (p : ℤ) * q * r := by positivity
  nlinarith

/-- Characteristic function $\chi(n)$ of representable integers $n$ with $\delta_n = 0$
(equation `(4.5)`). -/
def chi (p q r : ℕ) (n : ℤ) : ℤ :=
  if deltaCoord p q r n = 0 then 1 else 0

theorem chi_def (p q r : ℕ) (n : ℤ) :
    chi p q r n = if deltaCoord p q r n = 0 then 1 else 0 := by
  rfl

@[simp]
theorem chi_eq_one_iff (p q r : ℕ) (n : ℤ) : chi p q r n = 1 ↔ deltaCoord p q r n = 0 := by
  rw [chi_def]
  split_ifs <;> simp [*]

@[simp]
theorem chi_eq_zero_iff (p q r : ℕ) (n : ℤ) : chi p q r n = 0 ↔ deltaCoord p q r n ≠ 0 := by
  rw [chi_def]
  split_ifs <;> simp [*]

/-- The indicator `chi p q r n` takes only the values $0$ and $1$. -/
theorem chi_zero_or_one (p q r : ℕ) (n : ℤ) : chi p q r n = 0 ∨ chi p q r n = 1 := by
  rw [chi_def]
  split_ifs <;> simp

/-- For pairwise coprime $p, q, r > 0$ and negative $n < 0$, `chi p q r n = 0`. -/
theorem chi_of_neg {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n : ℤ} (hn : n < 0) : chi p q r n = 0 := by
  rw [chi_eq_zero_iff]
  intro hd
  have hdec := crt_decomp hpq hqr hrp n
  rw [hd, zero_mul, add_zero] at hdec
  have hx : 0 ≤ xCoord p q r n * (q * r) :=
    mul_nonneg (xCoord_nonneg hp q r n) (by positivity)
  have hy : 0 ≤ yCoord p q r n * (p * r) :=
    mul_nonneg (yCoord_nonneg p hq r n) (by positivity)
  have hz : 0 ≤ zCoord p q r n * (p * q) :=
    mul_nonneg (zCoord_nonneg p q hr n) (by positivity)
  linarith

/-- Weight function $f(n) = f_T(n) = x_n q + y_n p$ (equation `(4.9)`). -/
def fWeight (p q r : ℕ) (n : ℤ) : ℤ :=
  xCoord p q r n * q + yCoord p q r n * p

theorem fWeight_def (p q r : ℕ) (n : ℤ) :
    fWeight p q r n = xCoord p q r n * q + yCoord p q r n * p := by
  rfl

/-- For `p, q > 0`, `fWeight p q r n` is nonnegative. -/
theorem fWeight_nonneg {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r : ℕ) (n : ℤ) :
    0 ≤ fWeight p q r n := by
  rw [fWeight_def]
  have hx := xCoord_nonneg hp q r n
  have hy := yCoord_nonneg p hq r n
  nlinarith

/-- For `p, q > 0`, `fWeight p q r n < 2 * (p * q)`. -/
theorem fWeight_lt_two_mul_pq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r : ℕ) (n : ℤ) :
    fWeight p q r n < 2 * (p * q) := by
  rw [fWeight_def]
  have hx := xCoord_lt hp q r n
  have hy := yCoord_lt p hq r n
  nlinarith

/-- Multiplicative inverse $r^* \in [0, pq)$ of $r$ modulo $pq$. -/
def rInv (p q r : ℕ) : ℤ :=
  (((r : ZMod (p * q))⁻¹).val : ℤ)

theorem rInv_def (p q r : ℕ) : rInv p q r = (((r : ZMod (p * q))⁻¹).val : ℤ) := by
  rfl

/-- `rInv p q r` is nonnegative. -/
theorem rInv_nonneg (p q r : ℕ) : 0 ≤ rInv p q r := by
  rw [rInv_def]
  exact Int.natCast_nonneg _

/-- For `p, q > 0`, `rInv p q r < p * q`. -/
theorem rInv_lt {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r : ℕ) : rInv p q r < p * q := by
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  rw [rInv_def]
  have hlt := ZMod.val_lt ((r : ZMod (p * q))⁻¹)
  exact_mod_cast hlt

/-- When `r` is coprime to `p` and `q`, `rInv p q r * r ≡ 1 [ZMOD p * q]`. -/
theorem rInv_mul_modEq {p q r : ℕ} (hqr : q.Coprime r) (hrp : r.Coprime p) :
    rInv p q r * r ≡ 1 [ZMOD (p * q : ℕ)] := by
  rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, rInv_def]
  push_cast
  have hmul : (((r : ZMod (p * q))⁻¹).val : ZMod (p * q)) * (r : ZMod (p * q)) = 1 :=
    ZMod.val_inv_mul (hrp.symm.mul_left hqr).symm
  rw [hmul, sub_self]

/-- Congruence `n * rInv p q r ≡ fWeight p q r n [ZMOD p * q]` for pairwise coprime `p, q, r`. -/
theorem fWeight_modEq {p q r : ℕ} (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (n : ℤ) :
    n * rInv p q r ≡ fWeight p q r n [ZMOD (p * q : ℕ)] := by
  have hdec := crt_decomp hpq hqr hrp n
  have hsub : fWeight p q r n * r - n =
      -(zCoord p q r n + deltaCoord p q r n * r) * ((p : ℤ) * q) := by
    rw [fWeight_def]
    linarith
  have hcong : n ≡ fWeight p q r n * r [ZMOD (p * q : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(zCoord p q r n + deltaCoord p q r n * r), ?_⟩
    push_cast
    linarith
  have hmul : n * rInv p q r ≡ fWeight p q r n * (rInv p q r * r) [ZMOD (p * q : ℕ)] := by
    have h1 := hcong.mul_right (rInv p q r)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  have hinv := (rInv_mul_modEq hqr hrp).mul_left (fWeight p q r n)
  rw [mul_one] at hinv
  exact hmul.trans hinv

/-- For pairwise coprime `p, q, r` with `p, q > 0`, `fWeight p q r n` equals
`leastResidue (n * rInv p q r) (p * q)` or that residue plus `p * q`. -/
theorem fWeight_eq_leastResidue_or {p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (n : ℤ) :
    fWeight p q r n = leastResidue (n * rInv p q r) (p * q) ∨
      fWeight p q r n = leastResidue (n * rInv p q r) (p * q) + (p * q : ℕ) := by
  have hmod : fWeight p q r n ≡ leastResidue (n * rInv p q r) (p * q) [ZMOD (p * q : ℕ)] :=
    (fWeight_modEq hpq hqr hrp n).symm.trans (leastResidue_modEq _ (p * q)).symm
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
  have h0 : 0 ≤ fWeight p q r n := fWeight_nonneg hp hq r n
  have hlt : fWeight p q r n < 2 * (p * q) := fWeight_lt_two_mul_pq hp hq r n
  have hr0 : 0 ≤ leastResidue (n * rInv p q r) (p * q) :=
    leastResidue_nonneg _ (Nat.mul_pos hp hq)
  have hrlt : leastResidue (n * rInv p q r) (p * q) < (p : ℤ) * q := by
    simpa [Nat.cast_mul] using leastResidue_lt (n * rInv p q r) (Nat.mul_pos hp hq)
  push_cast at hk
  have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hkl : k + 1 ≤ 0 := by omega
    have hmul : (p : ℤ) * q * (k + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpq_pos.le hkl
    linarith
  have hk2 : k < 2 := by
    by_contra hge
    have h2 : (2 : ℤ) ≤ k := by omega
    have hmul : 2 * ((p : ℤ) * q) ≤ (p : ℤ) * q * k := by nlinarith
    linarith
  have hk_range : k = 0 ∨ k = 1 := by omega
  rcases hk_range with rfl | rfl
  · left
    linarith
  · right
    push_cast
    linarith

end CRTCoordinates

section RangesAndShiftSums

/-- Half-open integer interval $I_x = (x - p, x] \cap \mathbb{Z}$. -/
def subRange (p : ℕ) (x : ℤ) : Finset ℤ :=
  Finset.Ioc (x - p) x

theorem subRange_def (p : ℕ) (x : ℤ) : subRange p x = Finset.Ioc (x - p) x := by
  rfl

@[simp]
theorem mem_subRange {p : ℕ} {x n : ℤ} : n ∈ subRange p x ↔ x - p < n ∧ n ≤ x := by
  rw [subRange_def, Finset.mem_Ioc]

/-- Argument range $\mathcal{N}_M = I_M \cup I_{M+Q} \cup I_{M+R} \cup I_{M+Q+R}$. -/
def argRange (p : ℕ) (Q R M : ℤ) : Finset ℤ :=
  subRange p M ∪ subRange p (M + Q) ∪ subRange p (M + R) ∪ subRange p (M + Q + R)

theorem argRange_def (p : ℕ) (Q R M : ℤ) :
    argRange p Q R M =
      subRange p M ∪ subRange p (M + Q) ∪ subRange p (M + R) ∪ subRange p (M + Q + R) := by
  rfl

@[simp]
theorem mem_argRange {p : ℕ} {Q R M n : ℤ} :
    n ∈ argRange p Q R M ↔
      n ∈ subRange p M ∨ n ∈ subRange p (M + Q) ∨ n ∈ subRange p (M + R) ∨
        n ∈ subRange p (M + Q + R) := by
  rw [argRange_def]
  simp only [Finset.mem_union]
  tauto

/-- Shifted coefficient sum $S(Q, R; M)$ defined in equation `(6.5)`. -/
def shiftSum (p q r : ℕ) (Q R M : ℤ) : ℤ :=
  ∑ n ∈ subRange p M,
    (chi p q r n - chi p q r (n + Q) - chi p q r (n + R) + chi p q r (n + Q + R))

theorem shiftSum_def (p q r : ℕ) (Q R M : ℤ) :
    shiftSum p q r Q R M =
      ∑ n ∈ subRange p M,
        (chi p q r n - chi p q r (n + Q) - chi p q r (n + R) + chi p q r (n + Q + R)) := by
  rfl

/-- Membership $(Q, R; M) \in \mathcal{M}$ of Section 5.1 (`main.tex:502-510`). -/
def memM (p q r : ℕ) (Q R M : ℤ) : Prop :=
  (Q = (q : ℤ) ∨ Q = -(q : ℤ)) ∧ (R = (r : ℤ) ∨ R = -(r : ℤ)) ∧ M ≤ phiTriple p q r ∧
    (∃ l ∈ subRange p M, (r : ℤ) ∣ l ∧ chi p q r l = 1 ∧ chi p q r (l + R) = 0) ∧
    (∃ l' ∈ subRange p M ∪ subRange p (M + Q + R),
      (q : ℤ) ∣ l' ∧ chi p q r l' = 1 ∧
        (l' + Q ∈ argRange p Q R M → chi p q r (l' + Q) = 0) ∧
        (l' - Q ∈ argRange p Q R M → chi p q r (l' - Q) = 0))

theorem memM_iff (p q r : ℕ) (Q R M : ℤ) :
    memM p q r Q R M ↔
      (Q = (q : ℤ) ∨ Q = -(q : ℤ)) ∧ (R = (r : ℤ) ∨ R = -(r : ℤ)) ∧ M ≤ phiTriple p q r ∧
        (∃ l ∈ subRange p M, (r : ℤ) ∣ l ∧ chi p q r l = 1 ∧ chi p q r (l + R) = 0) ∧
        (∃ l' ∈ subRange p M ∪ subRange p (M + Q + R),
          (q : ℤ) ∣ l' ∧ chi p q r l' = 1 ∧
            (l' + Q ∈ argRange p Q R M → chi p q r (l' + Q) = 0) ∧
            (l' - Q ∈ argRange p Q R M → chi p q r (l' - Q) = 0)) := by
  rfl

end RangesAndShiftSums

section Theorem3Parameters

/-- Inverse parameter $s \in [1, p - 1]$ satisfying $st \equiv 1 \pmod p$. -/
def sParam (p t : ℕ) : ℕ :=
  ((t : ZMod p)⁻¹).val

theorem sParam_def (p t : ℕ) : sParam p t = ((t : ZMod p)⁻¹).val := by
  rfl

/-- Reduced parameter $\underline{t} = \min(t, p - t)$. -/
def utParam (p t : ℕ) : ℕ :=
  min t (p - t)

theorem utParam_def (p t : ℕ) : utParam p t = min t (p - t) := by
  rfl

/-- Reduced parameter $\underline{s} = \min(s, p - s)$. -/
def usParam (p t : ℕ) : ℕ :=
  min (sParam p t) (p - sParam p t)

theorem usParam_def (p t : ℕ) : usParam p t = min (sParam p t) (p - sParam p t) := by
  rfl

/-- Quotient parameter $\vartheta = \lfloor q / p \rfloor$ in $q = \vartheta p + t$. -/
def vtaParam (p q : ℕ) : ℕ :=
  q / p

theorem vtaParam_def (p q : ℕ) : vtaParam p q = q / p := by
  rfl

/-- Quotient parameter $\eta = (st - 1) / p$ in $st = \eta p + 1$. -/
def etaParam (p t : ℕ) : ℕ :=
  (sParam p t * t - 1) / p

theorem etaParam_def (p t : ℕ) : etaParam p t = (sParam p t * t - 1) / p := by
  rfl

/-- Signed parameter $\eta_R$ with $\eta_r = \eta$ and $\eta_{-r} = t - \eta$. -/
def etaSigned (p t : ℕ) (R : ℤ) : ℤ :=
  if 0 < R then (etaParam p t : ℤ) else (t : ℤ) - (etaParam p t : ℤ)

theorem etaSigned_def (p t : ℕ) (R : ℤ) :
    etaSigned p t R = if 0 < R then (etaParam p t : ℤ) else (t : ℤ) - (etaParam p t : ℤ) := by
  rfl

@[simp]
theorem etaSigned_of_pos (p t : ℕ) {R : ℤ} (hR : 0 < R) :
    etaSigned p t R = etaParam p t := by
  rw [etaSigned_def]
  split_ifs
  rfl

@[simp]
theorem etaSigned_of_neg (p t : ℕ) {R : ℤ} (hR : R < 0) :
    etaSigned p t R = (t : ℤ) - (etaParam p t : ℤ) := by
  rw [etaSigned_def]
  split_ifs with h
  · exact absurd h (not_lt.2 hR.le)
  · rfl

/-- Complementary coordinate $x'_n = p - x_n$. -/
def xPrime (p q r : ℕ) (n : ℤ) : ℤ :=
  (p : ℤ) - xCoord p q r n

/-- Complementary coordinate $y'_n = q - y_n$. -/
def yPrime (p q r : ℕ) (n : ℤ) : ℤ :=
  (q : ℤ) - yCoord p q r n

theorem xPrime_def (p q r : ℕ) (n : ℤ) : xPrime p q r n = (p : ℤ) - xCoord p q r n := by
  rfl

theorem yPrime_def (p q r : ℕ) (n : ℤ) : yPrime p q r n = (q : ℤ) - yCoord p q r n := by
  rfl

/-- When `t.Coprime p`, `sParam p t` satisfies `sParam p t * t ≡ 1 [MOD p]`. -/
theorem sParam_mul_modEq {p t : ℕ} (ht_cop : t.Coprime p) : sParam p t * t ≡ 1 [MOD p] := by
  rw [Nat.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sParam_def]
  push_cast
  have hmul : (((t : ZMod p)⁻¹).val : ZMod p) * (t : ZMod p) = 1 := ZMod.val_inv_mul ht_cop
  rw [hmul, sub_self]

/-- For `3 ≤ p` and `t.Coprime p`, `1 ≤ sParam p t`. -/
theorem one_le_sParam {p t : ℕ} (hp : 3 ≤ p) (ht_cop : t.Coprime p) : 1 ≤ sParam p t := by
  by_contra h0
  have hs0 : sParam p t = 0 := by omega
  have hmod := sParam_mul_modEq ht_cop
  rw [hs0, zero_mul] at hmod
  have hdvd : p ∣ 1 := Nat.modEq_zero_iff_dvd.1 hmod.symm
  have hle := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- For `3 ≤ p`, `sParam p t < p`. -/
theorem sParam_lt {p : ℕ} (hp : 3 ≤ p) (t : ℕ) : sParam p t < p := by
  have : NeZero p := ⟨by omega⟩
  rw [sParam_def]
  exact ZMod.val_lt _

/-- When `t.Coprime p`, `sParam p t` is coprime to `p`. -/
theorem sParam_coprime {p t : ℕ} (ht_cop : t.Coprime p) : (sParam p t).Coprime p := by
  have hmod := sParam_mul_modEq ht_cop
  have hg : (sParam p t * t).gcd p = (1 : ℕ).gcd p := hmod.gcd_eq
  rw [Nat.gcd_one_left] at hg
  exact Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hg

/-- For `3 ≤ p`, `2 ≤ t ≤ p - 1`, and `t.Coprime p`, `2 ≤ sParam p t`. -/
theorem two_le_sParam {p t : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) : 2 ≤ sParam p t := by
  have hs1 := one_le_sParam hp ht_cop
  by_contra hlt
  have hs : sParam p t = 1 := by omega
  have hmod := sParam_mul_modEq ht_cop
  rw [hs, one_mul, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- Uniqueness of `sParam p t` as the inverse of `t` modulo `p` in `[1, p - 1]`. -/
theorem sParam_unique {p t s' : ℕ} (hp : 3 ≤ p) (ht_cop : t.Coprime p)
    (hs1 : 1 ≤ s') (hsp : s' ≤ p - 1) (hmod : s' * t ≡ 1 [MOD p]) :
    s' = sParam p t := by
  have hdiff : ((s' : ℤ) - (sParam p t : ℤ)) * t ≡ 0 [ZMOD p] := by
    have h1 := Int.natCast_modEq_iff.2 hmod
    have h2 := Int.natCast_modEq_iff.2 (sParam_mul_modEq ht_cop)
    simpa [sub_mul] using h1.sub h2
  have hdvd : p ∣ (s' - (sParam p t : ℤ)).natAbs * t := by
    have hz := Int.modEq_iff_dvd.1 hdiff.symm
    rw [Int.natCast_dvd] at hz
    simpa [Int.natAbs_mul] using hz
  have hps : p ∣ ((s' : ℤ) - (sParam p t : ℤ)).natAbs :=
    ht_cop.symm.dvd_of_dvd_mul_right hdvd
  have hs'_lt := sParam_lt hp t
  have hle := one_le_sParam hp ht_cop
  have hlt : ((s' : ℤ) - (sParam p t : ℤ)).natAbs < p := by omega
  have h0 : ((s' : ℤ) - (sParam p t : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hps hlt
  omega

/-- For `3 ≤ p`, `sParam p 1 = 1`. -/
theorem sParam_one {p : ℕ} (hp : 3 ≤ p) : sParam p 1 = 1 :=
  (sParam_unique hp (Nat.coprime_one_left p) le_rfl (by omega) rfl).symm

/-- Upper bounds `utParam p t ≤ t` and `utParam p t ≤ p - t`. -/
theorem utParam_le {p t : ℕ} : utParam p t ≤ t ∧ utParam p t ≤ p - t :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- Upper bounds `usParam p t ≤ sParam p t` and `usParam p t ≤ p - sParam p t`. -/
theorem usParam_le {p t : ℕ} : usParam p t ≤ sParam p t ∧ usParam p t ≤ p - sParam p t :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- Division identity `q = vtaParam p q * p + t` for `3 ≤ p`, `t ≤ p - 1`, and
`q ≡ t [MOD p]`. -/
theorem vtaParam_mul_add_t {p t q : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) : q = vtaParam p q * p + t := by
  rw [vtaParam_def]
  have hmod : q % p = t := by
    rw [hq_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv := Nat.div_add_mod q p
  rw [mul_comm] at hdiv
  omega

/-- For `3 ≤ p`, `t ≤ p - 1`, `q ≡ t [MOD p]`, and `p ^ 2 < q`, we have `p ≤ vtaParam p q`. -/
theorem p_le_vtaParam {p t q : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hpq : p ^ 2 < q) : p ≤ vtaParam p q := by
  have hq_eq := vtaParam_mul_add_t hp htp hq_mod
  by_contra hlt
  have hv : vtaParam p q ≤ p - 1 := by omega
  have h1 : vtaParam p q * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hv
  have h2 : (p - 1) * p + p = p ^ 2 := by
    zify [show 1 ≤ p by omega]
    ring
  nlinarith

/-- Exact division identity `sParam p t * t = etaParam p t * p + 1`. -/
theorem sParam_mul_t_eq {p t : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (ht_cop : t.Coprime p) :
    sParam p t * t = etaParam p t * p + 1 := by
  rw [etaParam_def]
  have hs1 := one_le_sParam hp ht_cop
  have hpos : 1 ≤ sParam p t * t := Nat.mul_pos hs1 ht1
  have hmod := sParam_mul_modEq ht_cop
  have hcast : ((sParam p t * t - 1 : ℕ) : ℤ) = (sParam p t : ℤ) * t - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one]
  have hdvd : p ∣ sParam p t * t - 1 := by
    rw [← Int.natCast_dvd_natCast, hcast]
    exact Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hmod).symm
  have hmul : (sParam p t * t - 1) / p * p = sParam p t * t - 1 := Nat.div_mul_cancel hdvd
  omega

/-- For `3 ≤ p`, `2 ≤ t ≤ p - 1`, and `t.Coprime p`, `0 < etaParam p t`. -/
theorem etaParam_pos {p t : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) : 0 < etaParam p t := by
  have hs2 := two_le_sParam hp ht2 htp ht_cop
  have heq := sParam_mul_t_eq hp (by omega) ht_cop
  nlinarith

/-- For `3 ≤ p`, `1 ≤ t`, and `t.Coprime p`, `etaParam p t < t`. -/
theorem etaParam_lt_t {p t : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (ht_cop : t.Coprime p) :
    etaParam p t < t := by
  have hs_lt := sParam_lt hp t
  have heq := sParam_mul_t_eq hp ht1 ht_cop
  nlinarith

/-- For `3 ≤ p`, `2 ≤ t ≤ p - 1`, and `t.Coprime p`, `0 < etaSigned p t R`. -/
theorem etaSigned_pos {p t : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (R : ℤ) : 0 < etaSigned p t R := by
  have h1 := etaParam_pos hp ht2 htp ht_cop
  have h2 := etaParam_lt_t hp (by omega) ht_cop
  rw [etaSigned_def]
  split_ifs <;> omega

/-- For `3 ≤ p`, `2 ≤ t ≤ p - 1`, and `t.Coprime p`, `etaSigned p t R < t`. -/
theorem etaSigned_lt_t {p t : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (R : ℤ) : etaSigned p t R < t := by
  have h1 := etaParam_pos hp ht2 htp ht_cop
  have h2 := etaParam_lt_t hp (by omega) ht_cop
  rw [etaSigned_def]
  split_ifs <;> omega

end Theorem3Parameters

end Papers.arxiv_2602_07727
