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

public import Papers.arxiv_2602_07727.KaplanShift

import Mathlib.Tactic.Zify

/-!
# Coprimality Reductions and CRT Coordinate Evaluations (Section 5.1, Lemmas 9–10)

This module formalizes the coprimality and modular reduction helpers together with the explicit
Chinese remainder coordinate evaluations `(6.17)-(6.29)` and **Lemmas 9–10** from Section 5.1 of
Gennady Bachman's *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion
Polynomials* (`arXiv:2602.07727`, `main.tex:455-625`).

## Main declarations

- `coprime_pq_of_hyp`, `coprime_rp_of_hyp`, `coprime_qr_of_hyp`, `coprime_tp_of_hyp`,
  `coprime_rp_of_neg_hyp`, `coprime_qr_of_neg_hyp`, `modEq_neg_of_mul_modEq`,
  `q_lt_of_mul_modEq_one`, `mul_modEq_one_add_mul`, `exists_gt_mul_same_coeffSet`:
  coprimality deductions and the Kaplan shift reduction $r \mapsto r + pq > pq$.
- `rInv_eq_t`, `xUnit_eq_one`, `yUnit_eq_sub_vta`, `xCoord_eq_leastResidue_self`,
  `yCoord_eq_leastResidue_neg_vta`, `fWeight_modEq_mul_t`, `fWeight_eq_leastResidue_or_add`,
  `chi_eq_one_iff_fWeight_le_ediv`, `chi_eq_one_iff_leastResidue_le_ediv`:
  coordinate specializations `(6.17)-(6.21)`.
- `xCoord_q`, `yCoord_q`, `yCoord_neg_q`, `yCoord_Q`, `xCoord_neg_q`, `xPrime_q`, `xPrime_neg_q`,
  `xCoord_r`, `xCoord_neg_r`, `xPrime_r`, `xPrime_neg_r`, `xCoord_Q_bounds`, `xPrime_Q_bounds`,
  `xCoord_R_bounds`, `xPrime_R_bounds`, `yCoord_R_bounds`: explicit coordinates and bounds on
  $Q \in \{\pm q\}$ and $R \in \{\pm r\}$.
- `fWeight_r_eq`, `xCoord_r_mul_vta_add_yCoord_r`, `fWeight_R_eq`,
  `xCoord_R_mul_vta_add_yCoord_R`, `yPrime_R_eq`, `yCoord_R_eq`: **Lemma 9**
  (`main.tex:580-602`, equations `(6.22)-(6.28)`).
- `fWeight_of_dvd_r_of_lt`, `fWeight_of_dvd_r`, `fWeight_add_R_of_dvd_r`: equation `(6.29)`.
- `chi_add_pos_eq_zero_of_dvd_r_le_mul`, `chi_add_pos_eq_zero_of_dvd_r`,
  `chi_add_R_add_pos_eq_zero_of_dvd_r`: **Lemma 10** (`main.tex:614-624`).

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 5.1 (`main.tex:455-625`): Kaplan shift reduction, `(6.17)-(6.29)`, Lemmas 9 and 10.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section HypothesesAndCoprimality

/-- Deduces `p.Coprime q` from `t.Coprime p` and `q ≡ t [MOD p]`. -/
theorem coprime_pq_of_hyp {p t q : ℕ} (ht_cop : t.Coprime p) (hq_mod : q ≡ t [MOD p]) :
    p.Coprime q := by
  have hg : q.gcd p = t.gcd p := hq_mod.gcd_eq
  rw [Nat.Coprime] at ht_cop ⊢
  rw [Nat.gcd_comm, hg, ht_cop]

private theorem coprime_mul_of_hyp {a b m : ℕ} (h : a * b ≡ 1 [MOD m]) :
    (a * b).Coprime m := by
  have hg : (a * b).gcd m = (1 : ℕ).gcd m := h.gcd_eq
  rwa [Nat.gcd_one_left] at hg

/-- Deduces `r.Coprime p` from `r * t ≡ 1 [MOD p * q]`. -/
theorem coprime_rp_of_hyp {p t q r : ℕ} (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    r.Coprime p :=
  Nat.Coprime.coprime_dvd_right (dvd_mul_right p q)
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right r t) (coprime_mul_of_hyp hrt_mod))

/-- Deduces `q.Coprime r` from `r * t ≡ 1 [MOD p * q]`. -/
theorem coprime_qr_of_hyp {p t q r : ℕ} (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    q.Coprime r :=
  (Nat.Coprime.coprime_dvd_right (dvd_mul_left q p)
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right r t) (coprime_mul_of_hyp hrt_mod))).symm

/-- Deduces `t.Coprime p` from `r * t ≡ 1 [MOD p * q]`. -/
theorem coprime_tp_of_hyp {p t q r : ℕ} (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    t.Coprime p :=
  Nat.Coprime.coprime_dvd_right (dvd_mul_right p q)
    (Nat.Coprime.coprime_dvd_left (dvd_mul_left t r) (coprime_mul_of_hyp hrt_mod))

private theorem coprime_triple_of_hyp {p t q r : ℕ} (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    p.Coprime q ∧ q.Coprime r ∧ r.Coprime p :=
  ⟨coprime_pq_of_hyp (coprime_tp_of_hyp hrt_mod) hq_mod,
    coprime_qr_of_hyp hrt_mod, coprime_rp_of_hyp hrt_mod⟩

/-- Deduces `r'.Coprime p` from `(r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]`. -/
theorem coprime_rp_of_neg_hyp {p t q r' : ℕ}
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    r'.Coprime p := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hr't_mod.symm
  refine Nat.coprime_of_dvd' fun d _ hdr' hdp ↦ ?_
  have hd_r't : (d : ℤ) ∣ (r' : ℤ) * t := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hdr') _
  have hd_pqk : (d : ℤ) ∣ ((p * q : ℕ) : ℤ) * k :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_left hdp q)) k
  have hd1 : (d : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = ((p * q : ℕ) : ℤ) * k - (r' : ℤ) * t by linarith only [hk]]
    exact dvd_sub hd_pqk hd_r't
  exact Int.natCast_dvd_natCast.1 hd1

/-- Deduces `q.Coprime r'` from `(r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]`. -/
theorem coprime_qr_of_neg_hyp {p t q r' : ℕ}
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    q.Coprime r' :=
  (coprime_rp_of_neg_hyp (by rwa [mul_comm q p] : (r' : ℤ) * t ≡ -1 [ZMOD (q * p : ℕ)])).symm

/-- From `r * t ≡ 1 [MOD p * q]` and `(r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]`, derives
`(r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]`. -/
theorem modEq_neg_of_mul_modEq {p t q r r' : ℕ} (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)] := by
  have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  have hsum : ((r' : ℤ) + r) * t ≡ 0 [ZMOD (p * q : ℕ)] := by
    simpa [add_mul] using hr't_mod.add hrt_z
  have hmul : (((r' : ℤ) + r) * t) * r ≡ 0 * r [ZMOD (p * q : ℕ)] := hsum.mul_right r
  rw [show (((r' : ℤ) + r) * t) * r = ((r' : ℤ) + r) * ((r : ℤ) * t) by ring, zero_mul] at hmul
  have hzero : (r' : ℤ) + r ≡ 0 [ZMOD (p * q : ℕ)] := by
    simpa using ((hrt_z.symm).mul_left ((r' : ℤ) + r)).trans hmul
  simpa using hzero.sub_right (r : ℤ)

/-- For $3 \le p$, $2 \le t \le p - 1$, $p^2 < q$, and $rt \equiv 1 \pmod{pq}$, implies $q < r$. -/
theorem q_lt_of_mul_modEq_one {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    q < r := by
  have hpq_gt1 : 1 < p * q := by nlinarith
  have hmod : (r * t) % (p * q) = 1 := by
    rw [Nat.ModEq] at hrt_mod; rw [hrt_mod, Nat.mod_eq_of_lt hpq_gt1]
  have hr_pos : 0 < r := by
    by_contra hr0; rw [show r = 0 by omega, zero_mul, Nat.zero_mod] at hmod; omega
  have hge : p * q < r * t := by
    by_contra hle
    rcases (by omega : r * t < p * q ∨ r * t = p * q) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      have := Nat.le_mul_of_pos_left t hr_pos; omega
    · rw [heq, Nat.mod_self] at hmod; omega
  have hpq_lt : q * p < r * p :=
    calc q * p = p * q := mul_comm q p
      _ < r * t := hge
      _ < r * p := Nat.mul_lt_mul_of_pos_left (by omega) hr_pos
  exact Nat.lt_of_mul_lt_mul_right hpq_lt

/-- Shifting `r` by `p * q` preserves `r * t ≡ 1 [MOD p * q]`. -/
theorem mul_modEq_one_add_mul {p t q r : ℕ} (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    (r + p * q) * t ≡ 1 [MOD p * q] := by
  rw [show (r + p * q) * t = r * t + t * (p * q) by ring]
  have h0 : r * t + t * (p * q) ≡ r * t + 0 [MOD p * q] :=
    Nat.ModEq.add_left _ (by rw [Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod])
  exact h0.trans hrt_mod

/-- Given $3 \le p$, $t$ coprime to $p$, $p^2 < q < r$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$, produces $r_1 = r + pq > pq$ preserving the congruence and all
coefficient-range invariants (`coeffSet`, `coeffMax`, `coeffMin`, `coeffHeight`). -/
theorem exists_gt_mul_same_coeffSet {p t q r : ℕ} (hp : 3 ≤ p) (ht_cop : t.Coprime p)
    (hp2q : p ^ 2 < q) (hqr_lt : q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    ∃ r₁ : ℕ, p * q < r₁ ∧ r₁ * t ≡ 1 [MOD p * q] ∧
      (inclusionExclusionTernary p q r₁ ℤ).coeffSet =
        (inclusionExclusionTernary p q r ℤ).coeffSet ∧
      (inclusionExclusionTernary p q r₁ ℤ).coeffMax =
        (inclusionExclusionTernary p q r ℤ).coeffMax ∧
      (inclusionExclusionTernary p q r₁ ℤ).coeffMin =
        (inclusionExclusionTernary p q r ℤ).coeffMin ∧
      (inclusionExclusionTernary p q r₁ ℤ).coeffHeight =
        (inclusionExclusionTernary p q r ℤ).coeffHeight := by
  have hpq_lt : p < q := by nlinarith
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  have hr2 : 2 ≤ r := by omega
  have hpq : p.Coprime q := coprime_pq_of_hyp ht_cop hq_mod
  have hqr : q.Coprime r := coprime_qr_of_hyp hrt_mod
  have hrp : r.Coprime p := coprime_rp_of_hyp hrt_mod
  have hmax : max p q < r := max_lt (lt_trans hpq_lt hqr_lt) hqr_lt
  refine ⟨r + p * q, by omega, mul_modEq_one_add_mul hrt_mod,
    coeffSet_inclusionExclusionTernary_add_mul hp2 hq2 hr2 hpq hqr hrp hmax,
    coeffMax_inclusionExclusionTernary_add_mul hp2 hq2 hr2 hpq hqr hrp hmax,
    coeffMin_inclusionExclusionTernary_add_mul hp2 hq2 hr2 hpq hqr hrp hmax,
    coeffHeight_inclusionExclusionTernary_add_mul hp2 hq2 hr2 hpq hqr hrp hmax⟩

end HypothesesAndCoprimality

section CoordinateEvaluationsAndLemmas9And10

private theorem r_pos_of_hyp {p t q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    0 < r := by
  have hpq_gt1 : 1 < p * q := by nlinarith
  by_contra hr0
  rw [show r = 0 by omega, zero_mul, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hpq_gt1] at hrt_mod
  omega

private theorem one_le_t_of_hyp {p t q r : ℕ} (hp : 3 ≤ p) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    1 ≤ t := by
  have ht_cop : t.Coprime p := coprime_tp_of_hyp hrt_mod
  by_contra h0
  rw [show t = 0 by omega, Nat.coprime_zero_left] at ht_cop
  omega

/-- Evaluates $r^* = t$ under $3 \le p$, $t \le p - 1$, $p^2 < q$, and $rt \equiv 1 \pmod{pq}$. -/
theorem rInv_eq_t {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    rInv p q r = (t : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by nlinarith
  have h1 := rInv_mul_modEq (coprime_qr_of_hyp hrt_mod) (coprime_rp_of_hyp hrt_mod)
  have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  have hmul : rInv p q r * ((r : ℤ) * t) ≡ 1 * t [ZMOD (p * q : ℕ)] := by
    simpa [mul_assoc] using h1.mul_right (t : ℤ)
  have hmod : rInv p q r ≡ (t : ℤ) [ZMOD (p * q : ℕ)] := by
    simpa using ((hrt_z.symm).mul_left (rInv p q r)).trans hmul
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
  have hr0 := rInv_nonneg p q r
  have hrlt := rInv_lt hp0 hq0 r
  have ht_lt : (t : ℤ) < (p : ℤ) * q := by
    have htpz : (t : ℤ) < p := by omega
    have hqz : (9 : ℤ) < q := by nlinarith
    nlinarith
  push_cast at hk
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; linarith

/-- Evaluates $x_1 = 1$ under $3 \le p$, $q \equiv t \pmod p$, and $rt \equiv 1 \pmod{pq}$. -/
theorem xUnit_eq_one {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xUnit p q r = 1 := by
  obtain ⟨hpq, _, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  have hx := xUnit_mul_modEq hpq hrp
  have hrt_pq : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  have hrt_p : (r : ℤ) * t ≡ 1 [ZMOD p] := hrt_pq.of_dvd (by exact_mod_cast dvd_mul_right p q)
  have hqr_p : (q : ℤ) * r ≡ 1 [ZMOD p] := by
    have hmul : (q : ℤ) * r ≡ (t : ℤ) * r [ZMOD p] := (Int.natCast_modEq_iff.2 hq_mod).mul_right r
    rw [mul_comm (t : ℤ) r] at hmul; exact hmul.trans hrt_p
  have hmod : xUnit p q r ≡ 1 [ZMOD p] := by
    simpa using ((hqr_p.symm).mul_left (xUnit p q r)).trans hx
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
  have hx0 := xUnit_nonneg p q r
  have hxp := xUnit_lt (p := p) (by omega) q r
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; linarith

/-- Evaluates $y_1 = q - \vartheta$ under $3 \le p$, $t \le p - 1$, $p^2 < q$, $q \equiv t \pmod p$,
and $rt \equiv 1 \pmod{pq}$. -/
theorem yUnit_eq_sub_vta {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    yUnit p q r = (q : ℤ) - vtaParam p q := by
  obtain ⟨hpq, hqr, _⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  have hy := yUnit_mul_modEq hpq hqr
  have hq_eq_z : (q : ℤ) = (vtaParam p q : ℤ) * p + t := by
    exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
  have hrt_pq : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  have hrt_q : (r : ℤ) * t ≡ 1 [ZMOD q] := hrt_pq.of_dvd (by exact_mod_cast dvd_mul_left q p)
  have hcand : ((q : ℤ) - vtaParam p q) * ((p : ℤ) * r) ≡ 1 [ZMOD q] := by
    refine (Int.modEq_iff_dvd.2 ⟨-((p : ℤ) * r - r), ?_⟩).trans hrt_q
    linear_combination -(r : ℤ) * hq_eq_z
  have hmod : yUnit p q r ≡ (q : ℤ) - vtaParam p q [ZMOD q] := by
    have hmul : yUnit p q r * (((p : ℤ) * r) * ((q : ℤ) - vtaParam p q)) ≡
        1 * ((q : ℤ) - vtaParam p q) [ZMOD q] := by
      simpa [mul_assoc] using hy.mul_right ((q : ℤ) - vtaParam p q)
    rw [mul_comm ((p : ℤ) * r) ((q : ℤ) - vtaParam p q)] at hmul
    simpa using ((hcand.symm).mul_left (yUnit p q r)).trans hmul
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
  have hy0 := yUnit_nonneg p q r
  have hyq := yUnit_lt p (q := q) (by nlinarith) r
  have hv_ge : p ≤ vtaParam p q := p_le_vtaParam hp htp hq_mod hp2q
  have hv_lt : (vtaParam p q : ℤ) < q := by
    have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hvz : (0 : ℤ) < vtaParam p q := by omega
    nlinarith [hq_eq_z, hpz, hvz]
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; linarith

/-- Equation `(6.17)`, part 1: $x_n = \langle n \rangle_p$. -/
theorem xCoord_eq_leastResidue_self {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) (n : ℤ) :
    xCoord p q r n = leastResidue n p := by
  rw [xCoord_def, xUnit_eq_one hp hq_mod hrt_mod, mul_one]

/-- Equation `(6.17)`, part 2: $y_n = \langle -\vartheta n \rangle_q$. -/
theorem yCoord_eq_leastResidue_neg_vta {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (n : ℤ) :
    yCoord p q r n = leastResidue (-(vtaParam p q : ℤ) * n) q := by
  rw [yCoord_def, yUnit_eq_sub_vta hp htp hp2q hq_mod hrt_mod]
  exact leastResidue_eq_of_modEq_of_eq (Int.modEq_iff_dvd.2 ⟨-n, by ring⟩)

/-- Equation `(6.18)`: $f(n) \equiv nt \pmod{pq}$. -/
theorem fWeight_modEq_mul_t {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (n : ℤ) :
    fWeight p q r n ≡ n * t [ZMOD (p * q : ℕ)] := by
  obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  have h := (fWeight_modEq hpq hqr hrp n).symm
  rwa [rInv_eq_t hp htp hp2q hrt_mod] at h

/-- Equation `(6.19)`: $f(n) = \langle nt \rangle_{pq}$ or $f(n) = \langle nt \rangle_{pq} + pq$. -/
theorem fWeight_eq_leastResidue_or_add {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (n : ℤ) :
    fWeight p q r n = leastResidue (n * t) (p * q) ∨
      fWeight p q r n = leastResidue (n * t) (p * q) + (p : ℤ) * q := by
  obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  have h := fWeight_eq_leastResidue_or (p := p) (by omega) (by nlinarith) hpq hqr hrp n
  rwa [rInv_eq_t hp htp hp2q hrt_mod, Nat.cast_mul] at h

/-- Equation `(6.20)` (inequality form): for all $n < pqr$, $\chi(n) = 1 \iff f(n) \le
\lfloor n / r \rfloor$. -/
theorem chi_eq_one_iff_fWeight_le_ediv {p t q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {n : ℤ} (hn : n < p * q * r) :
    chi p q r n = 1 ↔ fWeight p q r n ≤ n / r := by
  obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  exact chi_eq_one_iff_fWeight_le (p := p) (by omega) (by nlinarith)
    (r_pos_of_hyp hp hp2q hrt_mod) hpq hqr hrp hn

/-- Equation `(6.20)` (full residue form): for all $n < pqr$, $\chi(n) = 1 \iff
f(n) = \langle nt \rangle_{pq} \le \lfloor n / r \rfloor$. -/
theorem chi_eq_one_iff_leastResidue_le_ediv {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {n : ℤ} (hn : n < p * q * r) :
    chi p q r n = 1 ↔
      fWeight p q r n = leastResidue (n * t) (p * q) ∧
        leastResidue (n * t) (p * q) ≤ n / r := by
  obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
  have h := chi_eq_one_iff_fWeight (p := p) (by omega) (by nlinarith)
    (r_pos_of_hyp hp hp2q hrt_mod) hpq hqr hrp hn
  rw [rInv_eq_t hp htp hp2q hrt_mod] at h; rw [h]
  exact ⟨fun ⟨heq, hle⟩ ↦ ⟨heq, heq ▸ hle⟩, fun ⟨heq, hle⟩ ↦ ⟨heq, heq.symm ▸ hle⟩⟩

/-- Evaluates $x_q = t$ under $3 \le p$, $t \le p - 1$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xCoord_q {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r q = t := by
  rw [xCoord_eq_leastResidue_self hp hq_mod hrt_mod]
  exact leastResidue_eq_of_modEq (Int.natCast_modEq_iff.2 hq_mod).symm (by positivity) (by omega)

/-- `yCoord p q r q = 0`. -/
theorem yCoord_q (p q r : ℕ) : yCoord p q r q = 0 := by
  simpa [one_mul] using yCoord_mul_left p q r 1

/-- `yCoord p q r (-q) = 0`. -/
theorem yCoord_neg_q (p q r : ℕ) : yCoord p q r (-(q : ℤ)) = 0 := by
  simpa using yCoord_mul_left p q r (-1)

/-- For $Q \in \{q, -q\}$, `yCoord p q r Q = 0`. -/
theorem yCoord_Q {p q r : ℕ} {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    yCoord p q r Q = 0 := by
  rcases hQ with rfl | rfl <;> [exact yCoord_q p q r; exact yCoord_neg_q p q r]

/-- Evaluates $x_{-q} = p - t$ under $3 \le p$, $t \le p - 1$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xCoord_neg_q {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r (-(q : ℤ)) = (p : ℤ) - t := by
  have ht1 := one_le_t_of_hyp hp hrt_mod
  rw [xCoord_neg (p := p) (by omega) q r q, xCoord_q hp htp hq_mod hrt_mod,
    ite_eq_right (by omega : (t : ℤ) ≠ 0)]

/-- Evaluates $x'_q = p - t$ under $3 \le p$, $t \le p - 1$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xPrime_q {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xPrime p q r q = (p : ℤ) - t := by
  rw [xPrime_def, xCoord_q hp htp hq_mod hrt_mod]

/-- Evaluates $x'_{-q} = t$ under $3 \le p$, $t \le p - 1$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xPrime_neg_q {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xPrime p q r (-(q : ℤ)) = t := by
  rw [xPrime_def, xCoord_neg_q hp htp hq_mod hrt_mod]; ring

/-- Evaluates $x_r = s$ under $3 \le p$, $q \equiv t \pmod p$, and $rt \equiv 1 \pmod{pq}$. -/
theorem xCoord_r {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r r = sParam p t := by
  have ht_cop : t.Coprime p := coprime_tp_of_hyp hrt_mod
  rw [xCoord_eq_leastResidue_self hp hq_mod hrt_mod]
  refine leastResidue_eq_of_modEq ?_ (by positivity) (by exact_mod_cast sParam_lt hp t)
  have hs_mod : (sParam p t : ℤ) * t ≡ 1 [ZMOD p] :=
    Int.natCast_modEq_iff.2 (sParam_mul_modEq ht_cop)
  have hrt_pq : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  have hrt_p : (r : ℤ) * t ≡ 1 [ZMOD p] := hrt_pq.of_dvd (by exact_mod_cast dvd_mul_right p q)
  have hmul : (r : ℤ) * ((t : ℤ) * sParam p t) ≡ 1 * sParam p t [ZMOD p] := by
    simpa [mul_assoc] using hrt_p.mul_right (sParam p t : ℤ)
  rw [mul_comm (t : ℤ) (sParam p t)] at hmul
  have h2 : (r : ℤ) ≡ sParam p t [ZMOD p] := by
    simpa using ((hs_mod.symm).mul_left (r : ℤ)).trans hmul
  exact h2.symm

/-- Evaluates $x_{-r} = p - s$ under $3 \le p$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xCoord_neg_r {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r (-(r : ℤ)) = (p : ℤ) - sParam p t := by
  have hs1 := one_le_sParam hp (coprime_tp_of_hyp hrt_mod)
  rw [xCoord_neg (p := p) (by omega) q r r, xCoord_r hp hq_mod hrt_mod,
    ite_eq_right (by omega : (sParam p t : ℤ) ≠ 0)]

/-- Evaluates $x'_r = p - s$ under $3 \le p$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xPrime_r {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xPrime p q r r = (p : ℤ) - sParam p t := by
  rw [xPrime_def, xCoord_r hp hq_mod hrt_mod]

/-- Evaluates $x'_{-r} = s$ under $3 \le p$, $q \equiv t \pmod p$, and
$rt \equiv 1 \pmod{pq}$. -/
theorem xPrime_neg_r {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xPrime p q r (-(r : ℤ)) = sParam p t := by
  rw [xPrime_def, xCoord_neg_r hp hq_mod hrt_mod]; ring

/-- Bounds $1 \le x_Q \le p - 1$ for $Q \in \{q, -q\}$. -/
theorem xCoord_Q_bounds {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    1 ≤ xCoord p q r Q ∧ xCoord p q r Q ≤ (p : ℤ) - 1 := by
  have ht1 := one_le_t_of_hyp hp hrt_mod
  rcases hQ with rfl | rfl <;>
    [rw [xCoord_q hp htp hq_mod hrt_mod]; rw [xCoord_neg_q hp htp hq_mod hrt_mod]] <;> omega

/-- Bounds $1 \le x'_Q \le p - 1$ for $Q \in \{q, -q\}$. -/
theorem xPrime_Q_bounds {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    1 ≤ xPrime p q r Q ∧ xPrime p q r Q ≤ (p : ℤ) - 1 := by
  have hb := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ; rw [xPrime_def]; omega

/-- Bounds $1 \le x_R \le p - 1$ for $R \in \{r, -r\}$. -/
theorem xCoord_R_bounds {p t q r : ℕ} (hp : 3 ≤ p)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    1 ≤ xCoord p q r R ∧ xCoord p q r R ≤ (p : ℤ) - 1 := by
  have hs1 := one_le_sParam hp (coprime_tp_of_hyp hrt_mod)
  have hs_lt := sParam_lt hp t
  rcases hR with rfl | rfl <;>
    [rw [xCoord_r hp hq_mod hrt_mod]; rw [xCoord_neg_r hp hq_mod hrt_mod]] <;> omega

/-- Bounds $1 \le x'_R \le p - 1$ for $R \in \{r, -r\}$. -/
theorem xPrime_R_bounds {p t q r : ℕ} (hp : 3 ≤ p)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    1 ≤ xPrime p q r R ∧ xPrime p q r R ≤ (p : ℤ) - 1 := by
  have hb := xCoord_R_bounds hp hq_mod hrt_mod hR; rw [xPrime_def]; omega

/-- Equation `(6.23)`: $x_r q + y_r p = 1 + pq$. -/
theorem fWeight_r_eq {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r r * q + yCoord p q r r * p = 1 + (p : ℤ) * q := by
  have hpq_gt1 : (1 : ℤ) < (p : ℤ) * q := by nlinarith
  have hres : leastResidue ((r : ℤ) * t) (p * q) = 1 :=
    leastResidue_eq_of_modEq (by exact_mod_cast hrt_mod.symm) (by positivity)
      (by exact_mod_cast hpq_gt1)
  have hor := fWeight_eq_leastResidue_or_add hp htp hp2q hq_mod hrt_mod r
  rw [hres, fWeight_def] at hor
  rcases hor with h1 | h2
  · exfalso
    have hx1 := (xCoord_R_bounds hp hq_mod hrt_mod (Or.inl rfl)).1
    have hy0 := yCoord_nonneg p (q := q) (by nlinarith) r r
    have hqz : (9 : ℤ) < q := by nlinarith
    nlinarith
  · exact h2

/-- Equation `(6.22)`: $x_r \vartheta + y_r + \eta = q$. -/
theorem xCoord_r_mul_vta_add_yCoord_r {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    xCoord p q r r * vtaParam p q + yCoord p q r r + etaParam p t = q := by
  have hf := fWeight_r_eq hp htp hp2q hq_mod hrt_mod
  have hq_eq : (q : ℤ) = (vtaParam p q : ℤ) * p + t := by
    exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
  have hs_eq : (sParam p t : ℤ) * t = (etaParam p t : ℤ) * p + 1 := by
    exact_mod_cast sParam_mul_t_eq hp (one_le_t_of_hyp hp hrt_mod) (coprime_tp_of_hyp hrt_mod)
  have hxr := xCoord_r hp hq_mod hrt_mod
  have hmul_p : (p : ℤ) * (xCoord p q r r * vtaParam p q + yCoord p q r r + etaParam p t - q) =
      0 := by
    linear_combination hf - (xCoord p q r r) * hq_eq - (t : ℤ) * hxr - hs_eq
  linarith [(mul_eq_zero.1 hmul_p).resolve_left (by positivity : (p : ℤ) ≠ 0)]

/-- **Lemma 9** (`main.tex:580-602`, equation `(6.26)`): for $R \in \{r, -r\}$,
$x_R q + y_R p = \varepsilon_R + pq$. -/
theorem fWeight_R_eq {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    xCoord p q r R * q + yCoord p q r R * p = (if 0 < R then 1 else -1) + (p : ℤ) * q := by
  have hr0 : 0 < r := r_pos_of_hyp hp hp2q hrt_mod
  rcases hR with rfl | rfl
  · rw [ite_eq_left (by positivity : (0 : ℤ) < r)]
    exact fWeight_r_eq hp htp hp2q hq_mod hrt_mod
  · rw [ite_eq_right (by omega : ¬ (0 : ℤ) < -(r : ℤ))]
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by nlinarith
    have hres : leastResidue ((-(r : ℤ)) * t) (p * q) = -1 + (p : ℤ) * q := by
      refine leastResidue_eq_of_modEq ?_ (by omega)
        (by exact_mod_cast (by omega : -1 + (p : ℤ) * q < ((p * q : ℕ) : ℤ)))
      have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
      have hneg : -(r : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)] := by simpa [neg_mul] using hrt_z.neg
      exact (Int.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩).trans hneg.symm
    have hor := fWeight_eq_leastResidue_or_add hp htp hp2q hq_mod hrt_mod (-(r : ℤ))
    rw [hres, fWeight_def] at hor
    rcases hor with h1 | h2
    · exact h1
    · exfalso
      have hx_lt := xCoord_lt (p := p) (by omega) q r (-(r : ℤ))
      have hy_lt := yCoord_lt p (q := q) (by nlinarith) r (-(r : ℤ))
      have hqz : (9 : ℤ) < q := by nlinarith
      nlinarith

/-- **Lemma 9** (`main.tex:580-602`, equation `(6.27)`): for $R \in \{r, -r\}$,
$x_R \vartheta + y_R + \eta_R = q$. -/
theorem xCoord_R_mul_vta_add_yCoord_R {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    xCoord p q r R * vtaParam p q + yCoord p q r R + etaSigned p t R = q := by
  have hr0 : 0 < r := r_pos_of_hyp hp hp2q hrt_mod
  have hr_eq := xCoord_r_mul_vta_add_yCoord_r hp htp hp2q hq_mod hrt_mod
  rcases hR with rfl | rfl
  · rw [etaSigned_of_pos p t (by positivity)]; exact hr_eq
  · rw [etaSigned_of_neg p t (by omega)]
    have hq_eq : (q : ℤ) = (vtaParam p q : ℤ) * p + t := by
      exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
    have hyr_ne0 : yCoord p q r r ≠ 0 := by
      intro hy0
      have hxr_lt := (xCoord_R_bounds hp hq_mod hrt_mod (Or.inl rfl)).2
      have heta_lt : (etaParam p t : ℤ) < t :=
        Int.ofNat_lt.2 (etaParam_lt_t hp (one_le_t_of_hyp hp hrt_mod) (coprime_tp_of_hyp hrt_mod))
      have hv_nn : (0 : ℤ) ≤ vtaParam p q := by positivity
      rw [hy0] at hr_eq; nlinarith
    rw [xCoord_neg_r hp hq_mod hrt_mod, ← xCoord_r hp hq_mod hrt_mod,
      yCoord_neg p (q := q) (by nlinarith) r r, ite_eq_right hyr_ne0]
    linarith

/-- **Lemma 9** (`main.tex:580-602`, equation `(6.28)`, part 1):
$y'_R = x_R \vartheta + \eta_R$. -/
theorem yPrime_R_eq {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    yPrime p q r R = xCoord p q r R * vtaParam p q + etaSigned p t R := by
  have h := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  rw [yPrime_def]; linarith

/-- **Lemma 9** (`main.tex:580-602`, equation `(6.28)`, part 2):
$y_R = x'_R \vartheta + t - \eta_R$. -/
theorem yCoord_R_eq {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    yCoord p q r R = xPrime p q r R * vtaParam p q + t - etaSigned p t R := by
  have h := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  have hq_eq : (q : ℤ) = (vtaParam p q : ℤ) * p + t := by
    exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
  rw [xPrime_def]; linear_combination h + hq_eq

/-- Bounds $1 \le y_R \le q - 1$ for $R \in \{r, -r\}$. -/
theorem yCoord_R_bounds {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    1 ≤ yCoord p q r R ∧ yCoord p q r R ≤ (q : ℤ) - 1 := by
  have hy_eq := yCoord_R_eq hp htp hp2q hq_mod hrt_mod hR
  have hx' := xPrime_R_bounds hp hq_mod hrt_mod hR
  have hv_ge : (p : ℤ) ≤ vtaParam p q := Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)
  have heta_lt := etaParam_lt_t hp (one_le_t_of_hyp hp hrt_mod) (coprime_tp_of_hyp hrt_mod)
  have heta_le_t : etaSigned p t R ≤ t := by rw [etaSigned_def]; split_ifs <;> omega
  have hy_lt := yCoord_lt p (q := q) (by nlinarith) r R
  exact ⟨by nlinarith, by omega⟩

/-- Equation `(6.29)` on the extended range $-(p + q)r < l < pqr$: for any multiple $l$ of $r$ in
this range, $f(l) = l / r$ when $\chi(l) = 1$ and $f(l) = l / r + pq$ when $\chi(l) = 0$. -/
theorem fWeight_of_dvd_r_of_lt {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l : ℤ} (hl_dvd : (r : ℤ) ∣ l) (hl_lo : -((p : ℤ) + q) * r < l)
    (hl_hi : l < (p : ℤ) * q * r) :
    fWeight p q r l = if chi p q r l = 1 then l / r else l / r + (p : ℤ) * q := by
  have hr0 : 0 < r := r_pos_of_hyp hp hp2q hrt_mod
  have hr0z : (0 : ℤ) < r := by positivity
  let k := l / (r : ℤ)
  have hl_eq : l = k * r := (Int.ediv_mul_cancel hl_dvd).symm
  have hk_lo : -((p : ℤ) + q) < k := by nlinarith only [hl_lo, hl_eq, hr0z]
  have hk_hi : k < (p : ℤ) * q := by nlinarith only [hl_hi, hl_eq, hr0z]
  have hlt_mod : l * t ≡ k [ZMOD (p * q : ℕ)] := by
    have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
    rw [show l * t = k * ((r : ℤ) * t) by rw [hl_eq]; ring]
    simpa using hrt_z.mul_left k
  by_cases hk0 : 0 ≤ k
  · have hres : leastResidue (l * t) (p * q) = k :=
      leastResidue_eq_of_modEq hlt_mod.symm hk0 (by exact_mod_cast hk_hi)
    have hor := fWeight_eq_leastResidue_or_add hp htp hp2q hq_mod hrt_mod l
    rw [hres] at hor
    have hchi_iff := chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hl_hi
    change chi p q r l = 1 ↔ fWeight p q r l ≤ k at hchi_iff
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by nlinarith
    by_cases hchi : chi p q r l = 1
    · rw [ite_eq_left hchi]
      have hle := hchi_iff.1 hchi
      rcases hor with h1 | h2 <;> [exact h1; linarith]
    · rw [ite_eq_right hchi]
      rcases hor with h1 | h2 <;> [exact absurd h1.le (mt hchi_iff.2 hchi); exact h2]
  · have hk_neg : k < 0 := not_le.1 hk0
    have hl_neg : l < 0 := by nlinarith only [hl_eq, hk_neg, hr0z]
    obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
    have hchi0 := chi_of_neg (p := p) (by omega) (by nlinarith) hr0 hpq hqr hrp hl_neg
    rw [ite_eq_right (by omega : ¬ chi p q r l = 1)]
    have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hqz : (9 : ℤ) < q := by nlinarith
    have hres : leastResidue (l * t) (p * q) = k + (p : ℤ) * q := by
      refine leastResidue_eq_of_modEq ?_ (by nlinarith only [hk_lo, hpz, hqz])
        (by push_cast; linarith only [hk_neg])
      exact (Int.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩).trans hlt_mod.symm
    have hor := fWeight_eq_leastResidue_or_add hp htp hp2q hq_mod hrt_mod l
    rw [hres] at hor
    rcases hor with h1 | h2
    · exact h1
    · exfalso; rw [fWeight_def] at h2
      have hx_lt := xCoord_lt (p := p) (by omega) q r l
      have hy_lt := yCoord_lt p (q := q) (by nlinarith) r l
      nlinarith only [h2, hx_lt, hy_lt, hk_lo, hpz, hqz]

/-- Equation `(6.29)` (`main.tex:604-611`): for any multiple $0 \le l \le \varphi(T)$ of $r$,
$f(l) = l / r$ if $\chi(l) = 1$ and $f(l) = l / r + pq$ if $\chi(l) = 0$. -/
theorem fWeight_of_dvd_r {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l : ℤ} (hl0 : 0 ≤ l) (hl_le : l ≤ phiTriple p q r) (hl_dvd : (r : ℤ) ∣ l) :
    fWeight p q r l = if chi p q r l = 1 then l / r else l / r + (p : ℤ) * q := by
  have hr0 : 0 < r := r_pos_of_hyp hp hp2q hrt_mod
  have hl_lo : -((p : ℤ) + q) * r < l := by
    have hpq_pos : (0 : ℤ) < (p : ℤ) + q := by positivity
    have hr0z : (0 : ℤ) < r := by positivity
    nlinarith
  have hphi : (phiTriple p q r : ℤ) < (p : ℤ) * q * r := by
    exact_mod_cast phiTriple_lt_mul (by omega) (by nlinarith) hr0
  exact fWeight_of_dvd_r_of_lt hp htp hp2q hq_mod hrt_mod hl_dvd hl_lo (by linarith)

private theorem phiTriple_add_qr_lt_mul {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (phiTriple p q r : ℤ) + q + r < (p : ℤ) * q * r := by
  rw [phiTriple_def]
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]
  have hEq : (p : ℤ) * q * r - (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + q + r) =
      (p : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * ((r : ℤ) - 2) + (r : ℤ) * ((p : ℤ) - 2) + 1 := by ring
  nlinarith [hEq, Int.ofNat_le.2 hp, Int.ofNat_le.2 hq, Int.ofNat_le.2 hr]

/-- Equation `(6.29)` specialized to $l + R$ for $0 \le l \le \varphi(T)$, $r \mid l$, and
$R \in \{r, -r\}$. -/
theorem fWeight_add_R_of_dvd_r {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l R : ℤ} (hl0 : 0 ≤ l) (hl_le : l ≤ phiTriple p q r) (hl_dvd : (r : ℤ) ∣ l)
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    fWeight p q r (l + R) =
      if chi p q r (l + R) = 1 then (l + R) / r else (l + R) / r + (p : ℤ) * q := by
  have hr0 : 0 < r := r_pos_of_hyp hp hp2q hrt_mod
  have hr_dvd_R : (r : ℤ) ∣ R := by
    rcases hR with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hqz : (9 : ℤ) < q := by nlinarith
  have hr0z : (0 : ℤ) < r := by positivity
  have hlo : -((p : ℤ) + q) * r < l + R := by rcases hR with rfl | rfl <;> nlinarith
  have hhi : l + R < (p : ℤ) * q * r := by
    by_cases hr2 : 2 ≤ r
    · have hbound := phiTriple_add_qr_lt_mul (p := p) (q := q) (by omega) (by nlinarith) hr2
      rcases hR with rfl | rfl <;> omega
    · obtain rfl : r = 1 := by omega
      rw [phiTriple_def] at hl_le
      simp only [Nat.sub_self, mul_zero, Nat.cast_zero] at hl_le
      rcases hR with rfl | rfl <;> nlinarith
  exact fWeight_of_dvd_r_of_lt hp htp hp2q hq_mod hrt_mod (dvd_add hl_dvd hr_dvd_R) hlo hhi

/-- **Lemma 10** on the extended upper bound $l_0 \le (p - 1)(q - 1)r$ (covering both $l \le
\varphi(T)$ and $l + R$): for any multiple $l_0$ of $r$ with $l_0 \le (p - 1)(q - 1)r$ and
$0 < i < p$, we have $\chi(l_0 + i) = 0$. -/
theorem chi_add_pos_eq_zero_of_dvd_r_le_mul {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpr_lt : p < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l₀ i : ℤ} (hl₀_dvd : (r : ℤ) ∣ l₀)
    (hl₀_le : l₀ ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) * r)
    (hi_pos : 0 < i) (hi_lt : i < p) :
    chi p q r (l₀ + i) = 0 := by
  have hr0 : 0 < r := by omega
  have hr0z : (0 : ℤ) < r := by positivity
  let k := l₀ / (r : ℤ)
  have hl₀_eq : l₀ = k * r := (Int.ediv_mul_cancel hl₀_dvd).symm
  by_cases hk0 : k < 0
  · obtain ⟨hpq, hqr, hrp⟩ := coprime_triple_of_hyp hq_mod hrt_mod
    exact chi_of_neg (p := p) (by omega) (by nlinarith) hr0 hpq hqr hrp
      (by nlinarith only [hl₀_eq, hk0, hi_lt, hpr_lt, hr0z])
  · have hk_nn : 0 ≤ k := not_lt.1 hk0
    have hk_le : k ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
      by_contra hgt
      have hmul := mul_le_mul_of_nonneg_right (by omega : ((p : ℤ) - 1) * ((q : ℤ) - 1) + 1 ≤ k)
        hr0z.le
      nlinarith only [hl₀_le, hl₀_eq, hmul, hr0z]
    have ht1z : (1 : ℤ) ≤ t := Int.ofNat_le.2 (one_le_t_of_hyp hp hrt_mod)
    have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hqz : (9 : ℤ) < q := by nlinarith
    have hn_lt : l₀ + i < (p : ℤ) * q * r := by
      nlinarith only [hl₀_le, hi_lt, hpr_lt, hpz, hqz, hr0z]
    have hediv : (l₀ + i) / (r : ℤ) = k := by
      rw [hl₀_eq, add_comm, Int.add_mul_ediv_right i k hr0z.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hmod : (l₀ + i) * t ≡ k + i * t [ZMOD (p * q : ℕ)] := by
      have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
      rw [show (l₀ + i) * t = k * ((r : ℤ) * t) + i * t by rw [hl₀_eq]; ring]
      simpa using (hrt_z.mul_left k).add_right (i * t)
    have hkit_lt : k + i * t < ((p * q : ℕ) : ℤ) := by
      push_cast
      have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
      have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
      have hi_le : i ≤ (p : ℤ) - 1 := by omega
      have hit_le : i * t ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith
      nlinarith only [hk_le, hit_le, hp2qz, hpz]
    have hres : leastResidue ((l₀ + i) * t) (p * q) = k + i * t :=
      leastResidue_eq_of_modEq hmod.symm (by nlinarith only [hk_nn, hi_pos, ht1z]) hkit_lt
    have hor := fWeight_eq_leastResidue_or_add hp htp hp2q hq_mod hrt_mod (l₀ + i)
    rw [hres] at hor
    have hf_gt : (l₀ + i) / (r : ℤ) < fWeight p q r (l₀ + i) := by
      rw [hediv]
      have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by nlinarith
      have hkit_gt : k < k + i * t := by nlinarith only [hi_pos, ht1z]
      rcases hor with h1 | h2 <;> linarith
    refine (chi_zero_or_one p q r (l₀ + i)).resolve_right fun h1 ↦ ?_
    linarith [(chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hn_lt).1 h1]

/-- **Lemma 10** (`main.tex:614-624`): for any multiple $l \le \varphi(T)$ of $r$ and $0 < i < p$,
$\chi(l + i) = 0$. -/
theorem chi_add_pos_eq_zero_of_dvd_r {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpr_lt : p < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l i : ℤ} (hl_dvd : (r : ℤ) ∣ l) (hl_le : l ≤ phiTriple p q r)
    (hi_pos : 0 < i) (hi_lt : i < p) :
    chi p q r (l + i) = 0 := by
  have hphi_le : (phiTriple p q r : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) * r := by
    rw [phiTriple_def]
    zify [show 1 ≤ p by omega, show 1 ≤ q by nlinarith, show 1 ≤ r by omega]
    nlinarith [mul_nonneg (by omega : 0 ≤ (p : ℤ) - 1) (by nlinarith : 0 ≤ (q : ℤ) - 1)]
  exact chi_add_pos_eq_zero_of_dvd_r_le_mul hp htp hp2q hpr_lt hq_mod hrt_mod hl_dvd
    (le_trans hl_le hphi_le) hi_pos hi_lt

/-- **Lemma 10** specialized to $l + R + i$ for $l \le \varphi(T)$, $r \mid l$, $R \in \{r, -r\}$,
and $0 < i < p$. -/
theorem chi_add_R_add_pos_eq_zero_of_dvd_r {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpr_lt : p < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l R i : ℤ} (hl_dvd : (r : ℤ) ∣ l) (hl_le : l ≤ phiTriple p q r)
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (hi_pos : 0 < i) (hi_lt : i < p) :
    chi p q r (l + R + i) = 0 := by
  have hr0z : (0 : ℤ) < r := by omega
  have hr_dvd_R : (r : ℤ) ∣ R := by
    rcases hR with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
  have hlR_le : l + R ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) * r := by
    let k := l / (r : ℤ)
    have hl_eq : l = k * r := (Int.ediv_mul_cancel hl_dvd).symm
    have hphi_lt : (phiTriple p q r : ℤ) < ((p : ℤ) - 1) * ((q : ℤ) - 1) * r := by
      rw [phiTriple_def]
      zify [show 1 ≤ p by omega, show 1 ≤ q by nlinarith, show 1 ≤ r by omega]
      linarith [mul_pos (by omega : 0 < (p : ℤ) - 1) (by nlinarith : 0 < (q : ℤ) - 1)]
    have hk_lt : k < ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
      by_contra hge
      have hmul := mul_le_mul_of_nonneg_right (not_lt.1 hge) hr0z.le
      linarith only [hl_le, hl_eq, hphi_lt, hmul]
    have hmul := mul_le_mul_of_nonneg_right (by omega : k + 1 ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1))
      hr0z.le
    rcases hR with rfl | rfl <;> nlinarith only [hl_eq, hmul, hr0z]
  exact chi_add_pos_eq_zero_of_dvd_r_le_mul hp htp hp2q hpr_lt hq_mod hrt_mod
    (dvd_add hl_dvd hr_dvd_R) hlR_le hi_pos hi_lt

end CoordinateEvaluationsAndLemmas9And10

end Papers.arxiv_2602_07727
