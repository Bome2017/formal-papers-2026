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

public import Papers.arxiv_2602_07727.Reductions

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Zify

/-!
# Evaluation of $S(Q, R; M)$: Case 3 ($l' \in I_{M+Q+R}$, Section 5.4, Lemmas 13–14)

This module formalizes Section 5.4 (*Evaluation of $S(Q, R; M)$: (Case 3) $l' \in I_{M+Q+R}$*) of
Gennady Bachman's *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion
Polynomials* (`arXiv:2602.07727`, `main.tex:878-1241`).

## Main declarations

- `exists_ab_case3_iff`, `case3_decomp`, `case3_of_ab`, `case3_exists_of_memM`:
  **Lemma 13** (`main.tex:881-1015`, equations `(9.1)-(9.17)`), characterizing $(Q, R; M) \in
  \mathcal{M}$ with $l' \in I_{M+Q+R}$ via integer parameters $(a, b)$ satisfying
  $0 \le a < x'_R$ and $\max(1, x'_Q - a) \le b < x_R$ (nonempty iff $x_Q > 1$ and $x_R > 1$).
- `chi_add_eq_one_iff_case3`, `chi_add_R_add_eq_zero_case3`, `chi_add_l'_eq_one_iff_case3`,
  `chi_add_QR_add_eq_one_iff_case3`, `chi_add_Q_add_eq_one_iff_case3`,
  `chi_add_Q_add_eq_one_iff_case3_of_lt`:
  super-range evaluations `(9.20)`, `(9.22)`, `(9.24)`, `(9.29)`, `(9.30)`, and `(9.31)` on
  $\mathcal{R}_3(m)$ (`main.tex:1027-1187`).
- `shiftSum_le_opt_case3`, `shiftSum_opt_case3`, `shiftSum_le_of_case3`,
  `shiftSum_le_case3_bound`, `exists_memM_case3_eq_bound`, `case3_max`:
  **Lemma 14** (`main.tex:1016-1240`, equations `(9.18)-(9.19)` and `(9.41)-(9.48)`), proving
  $S(Q, R; M) \le \min(x_R - b, a + 1) + 1$ with equality at $M = l + p + b - x_R$, and
  evaluating the Case 3 maximum $\min(x'_R + 1, x_R, x_Q)$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 5.4 (`main.tex:878-1241`): Lemmas 13 and 14, equations `(9.1)-(9.48)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

section CoordinateAndFloorHelpers

private theorem hyp_bounds_int {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) :
    (3 : ℤ) ≤ p ∧ (2 : ℤ) ≤ t ∧ (p : ℤ) ^ 2 < q ∧ (p : ℤ) * q < r ∧
      0 < q ∧ 0 < r ∧ (p : ℤ) < q ∧ (p : ℤ) < r ∧
      (q : ℤ) = (vtaParam p q : ℤ) * p + t ∧ (p : ℤ) ≤ vtaParam p q := by
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
  have hpqrz : (p : ℤ) * q < r := by exact_mod_cast hpqr
  refine ⟨hpz, Int.ofNat_le.2 ht2, hp2qz, hpqrz, by nlinarith only [hpz, hp2qz],
    by nlinarith only [hpz, hp2qz, hpqrz], by nlinarith only [hpz, hp2qz],
    by nlinarith only [hpz, hp2qz, hpqrz], ?_, Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)⟩
  exact_mod_cast vtaParam_mul_add_t hp htp hq_mod

private theorem lt_mul_of_le_phi_add {p q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) {n : ℤ} (hn : n ≤ (phiTriple p q r : ℤ) + q + r) :
    n < (p : ℤ) * q * r := by
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
  have hpqrz : (p : ℤ) * q < r := by exact_mod_cast hpqr
  have hqz : (2 : ℤ) ≤ q := by nlinarith only [hpz, hp2qz]
  have hrz : (2 : ℤ) ≤ r := by nlinarith only [hpz, hp2qz, hpqrz]
  rw [phiTriple_def] at hn
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega] at hn
  have hEq : (p : ℤ) * q * r - (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + q + r) =
      (p : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * ((r : ℤ) - 2) + (r : ℤ) * ((p : ℤ) - 2) + 1 := by ring
  nlinarith only [hn, hEq, hpz, hqz, hrz]

private theorem leastResidue_le_self {u : ℤ} {m : ℕ} (hu : 0 ≤ u) (hm : 0 < m) :
    leastResidue u m ≤ u := by
  by_cases hlt : u < m
  · rw [leastResidue_of_nonneg_of_lt hu hlt]
  · exact le_trans (leastResidue_lt u hm).le (not_lt.1 hlt)

private theorem leastResidue_eq_of_sub_eq {a b : ℤ} {m : ℕ} (k : ℤ)
    (hk : a - b = m * k) (h0 : 0 ≤ b) (hlt : b < m) : leastResidue a m = b :=
  leastResidue_eq_of_modEq (Int.modEq_iff_dvd.2 ⟨k, hk⟩) h0 hlt

private theorem dvd_of_eq_or_neg {m M : ℤ} (hM : M = m ∨ M = -m) : m ∣ M := by
  rcases hM with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]

private theorem dvd_add_of_eq_or_neg {m l M : ℤ} (hl : m ∣ l) (hM : M = m ∨ M = -m) :
    m ∣ l + M := dvd_add hl (dvd_of_eq_or_neg hM)

private theorem q_le_xCoord_Q_mul {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    (q : ℤ) ≤ xCoord p q r Q * q ∧ (q : ℤ) ≤ xPrime p q r Q * q := by
  have hxQ := (xCoord_Q_bounds hp htp hq_mod hrt_mod hQ).1
  have hx'Q := (xPrime_Q_bounds hp htp hq_mod hrt_mod hQ).1
  have hq0 : (0 : ℤ) ≤ q := by positivity
  exact ⟨by nlinarith only [hxQ, hq0], by nlinarith only [hx'Q, hq0]⟩

private theorem abs_mul_t_le_sq {p t : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) {u : ℤ}
    (hlo : -(p : ℤ) < u) (hhi : u < p) :
    -(((p : ℤ) - 1) ^ 2) ≤ u * t ∧ u * t ≤ ((p : ℤ) - 1) ^ 2 := by
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have hu1 : -((p : ℤ) - 1) ≤ u := by omega
  have hu2 : u ≤ (p : ℤ) - 1 := by omega
  constructor <;> (by_cases h0 : 0 ≤ u <;> nlinarith only [h0, hu1, hu2, ht0, htpz, hpz])

private theorem xCoord_add_offset {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) (m i : ℤ) :
    xCoord p q r (m + i) = leastResidue (xCoord p q r m + i) p := by
  rw [xCoord_eq_leastResidue_self hp hq_mod hrt_mod (m + i),
    xCoord_eq_leastResidue_self hp hq_mod hrt_mod m]
  exact leastResidue_eq_of_modEq_of_eq ((leastResidue_modEq m p).add_right i).symm

private theorem yCoord_add_offset {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (m i : ℤ) :
    yCoord p q r (m + i) = leastResidue (yCoord p q r m - (vtaParam p q : ℤ) * i) q := by
  rw [yCoord_eq_leastResidue_neg_vta hp htp hp2q hq_mod hrt_mod (m + i),
    yCoord_eq_leastResidue_neg_vta hp htp hp2q hq_mod hrt_mod m]
  refine leastResidue_eq_of_modEq_of_eq ?_
  have h := (leastResidue_modEq (-(vtaParam p q : ℤ) * m) q).sub_right ((vtaParam p q : ℤ) * i)
  rw [show -(vtaParam p q : ℤ) * (m + i) =
    -(vtaParam p q : ℤ) * m - (vtaParam p q : ℤ) * i by ring]
  exact h.symm

private theorem yCoord_eq_zero_of_dvd_q {p q r : ℕ} {n : ℤ} (h : (q : ℤ) ∣ n) :
    yCoord p q r n = 0 := by
  obtain ⟨k, rfl⟩ := h; rw [mul_comm]; exact yCoord_mul_left p q r k

private theorem dvd_q_of_yCoord_eq_zero {p t q r : ℕ} (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {n : ℤ} (hy : yCoord p q r n = 0) : (q : ℤ) ∣ n := by
  have hm := yCoord_modEq (coprime_pq_of_hyp (coprime_tp_of_hyp hrt_mod) hq_mod)
    (coprime_qr_of_hyp hrt_mod) n
  rw [hy, zero_mul] at hm; exact Int.modEq_zero_iff_dvd.1 hm

private theorem ediv_add_R_of_dvd_r {r : ℕ} (hr0 : 0 < r) {l R : ℤ} (hdl : (r : ℤ) ∣ l)
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    (l + R) / (r : ℤ) = l / r + (if 0 < R then 1 else -1) := by
  have hr0z : (0 : ℤ) < r := by positivity
  obtain ⟨k, rfl⟩ := hdl
  rw [Int.mul_ediv_cancel_left k hr0z.ne']
  rcases hR with rfl | rfl
  · rw [ite_eq_left hr0z, show (r : ℤ) * k + r = (r : ℤ) * (k + 1) by ring,
      Int.mul_ediv_cancel_left _ hr0z.ne']
  · rw [ite_eq_right (by omega : ¬ (0 : ℤ) < -(r : ℤ)),
      show (r : ℤ) * k + -(r : ℤ) = (r : ℤ) * (k - 1) by ring,
      Int.mul_ediv_cancel_left _ hr0z.ne']
    ring

private theorem ediv_add_neg_offset_of_dvd_r {r : ℕ} (hr0 : 0 < r) {L₀ i : ℤ}
    (hd : (r : ℤ) ∣ L₀) (hlo : -(r : ℤ) < i) (hhi : i < 0) :
    (L₀ + i) / (r : ℤ) = L₀ / r - 1 := by
  have hr0z : (0 : ℤ) < r := by positivity
  obtain ⟨k, rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left k hr0z.ne', show (r : ℤ) * k + i = (i + r) + (k - 1) * r by ring,
    Int.add_mul_ediv_right _ _ hr0z.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private theorem ediv_add_nonneg_offset_of_dvd_r {r : ℕ} (hr0 : 0 < r) {L₀ i : ℤ}
    (hd : (r : ℤ) ∣ L₀) (hlo : 0 ≤ i) (hhi : i < r) :
    (L₀ + i) / (r : ℤ) = L₀ / r := by
  have hr0z : (0 : ℤ) < r := by positivity
  obtain ⟨k, rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left k hr0z.ne', show (r : ℤ) * k + i = i + k * r by ring,
    Int.add_mul_ediv_right _ _ hr0z.ne', Int.ediv_eq_zero_of_lt hlo hhi, zero_add]

private theorem ediv_add_Q_add_offset {p q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) {L₀ Q d : ℤ} (hd : (r : ℤ) ∣ L₀)
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hlo : -(p : ℤ) < d) (hhi : d < p) :
    (L₀ + Q + d) / (r : ℤ) = L₀ / r + (if 0 < Q then 0 else -1) := by
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
  have hpqrz : (p : ℤ) * q < r := by exact_mod_cast hpqr
  have hqz : (p : ℤ) < q := by nlinarith only [hpz, hp2qz]
  have hpq_lt_r : (p : ℤ) + q < r := by nlinarith only [hpz, hqz, hpqrz]
  rcases hQ with rfl | rfl
  · rw [ite_eq_left (by omega : (0 : ℤ) < q), add_zero, add_assoc]
    exact ediv_add_nonneg_offset_of_dvd_r (by omega) hd (by omega) (by omega)
  · rw [ite_eq_right (by omega : ¬ (0 : ℤ) < -(q : ℤ)), add_assoc]
    simpa [sub_eq_add_neg] using ediv_add_neg_offset_of_dvd_r (by omega) hd (by omega) (by omega)

private theorem phiTriple_ge_case3 {p q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) :
    ((p : ℤ) - 2) * q * r + p - 1 ≤ phiTriple p q r := by
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hp2qz : (p : ℤ) ^ 2 < q := by exact_mod_cast hp2q
  have hpqrz : (p : ℤ) * q < r := by exact_mod_cast hpqr
  rw [phiTriple_def]
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]
  have hEq : ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) - (((p : ℤ) - 2) * q * r + p - 1) =
      ((q : ℤ) - p + 1) * ((r : ℤ) - p + 1) - ((p : ℤ) - 1) ^ 2 := by ring
  have h1 : (p : ℤ) - 1 < (q : ℤ) - p + 1 := by nlinarith only [hpz, hp2qz]
  have h2 : (p : ℤ) - 1 < (r : ℤ) - p + 1 := by nlinarith only [hpz, hp2qz, hpqrz]
  nlinarith only [hEq, hpz, h1, h2]

end CoordinateAndFloorHelpers

section Lemma13

/-- Existence equivalence in **Lemma 13** (`main.tex:891-895`, `1007-1013`): integers $a, b$
satisfying `(9.3)` exist if and only if $x_Q > 1$ and $x_R > 1$. -/
theorem exists_ab_case3_iff {p : ℕ} (hp : 0 < p) (q r : ℕ) (Q R : ℤ) :
    (∃ a b : ℤ, 0 ≤ a ∧ a < xPrime p q r R ∧
      max 1 (xPrime p q r Q - a) ≤ b ∧ b < xCoord p q r R) ↔
    (1 < xCoord p q r Q ∧ 1 < xCoord p q r R) := by
  have hxR_lt : xCoord p q r R < p := xCoord_lt hp q r R
  simp only [xPrime_def]
  exact ⟨fun ⟨_, _, _, _, _, _⟩ ↦ by omega,
    fun ⟨_, _⟩ ↦ ⟨(p : ℤ) - xCoord p q r R - 1,
      max 1 (xCoord p q r R - xCoord p q r Q + 1), by omega⟩⟩

/-- Coordinate and bound properties of $l$ and $l + R$ for $(a, b)$ satisfying `(9.3)`. -/
private theorem case3_ab_l_props {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {R a b l : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R) (hb1 : 1 ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r) :
    (r : ℤ) ∣ l ∧ xCoord p q r l = a ∧
      yCoord p q r l = (vtaParam p q : ℤ) * b + etaSigned p t R - t ∧
      chi p q r l = 1 ∧ fWeight p q r l = l / r ∧
      l < ((p : ℤ) - 2) * q * r ∧ l + p - 1 ≤ phiTriple p q r ∧
      xCoord p q r (l + R) = a + xCoord p q r R ∧
      yCoord p q r (l + R) = (vtaParam p q : ℤ) * ((p : ℤ) + b - xCoord p q r R) ∧
      fWeight p q r (l + R) = (l + R) / r + (p : ℤ) * q ∧ chi p q r (l + R) = 0 := by
  have ht_cop : t.Coprime p := coprime_tp_of_hyp hrt_mod
  obtain ⟨hpz, htz, hp2qz, _, hq0, hr0, _, _, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hr0z : (0 : ℤ) < r := by positivity
  have heta_pos : 0 < etaSigned p t R := etaSigned_pos hp ht2 htp ht_cop R
  have heta_lt : etaSigned p t R < t := etaSigned_lt_t hp ht2 htp ht_cop R
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hyR_bd := yCoord_R_bounds hp htp hp2q hq_mod hrt_mod hR
  have hyR_sum := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  have ha_lt_p : a < p := by rw [xPrime_def] at ha_lt; omega
  let yl : ℤ := (vtaParam p q : ℤ) * b + etaSigned p t R - t
  have hyl_ge2 : 2 ≤ yl := by dsimp only [yl]; nlinarith only [hv_ge, hb1, heta_pos, htpz]
  have hyl_lt_q : yl < q := by
    have hble : b ≤ xCoord p q r R - 1 := by omega
    dsimp only [yl]; nlinarith only [hv_ge, hpz, hble, hyR_sum, hyR_bd.1, htz]
  have hl_crt : l = a * (q * r) + yl * (p * r) + 0 * (p * q) + 0 * (p * q * r) := by
    dsimp only [yl]; linarith only [hl_eq]
  obtain ⟨hxl_inv, hyl_inv, _, hdl_inv⟩ :=
    crt_unique (by omega) hq0 hr0 (coprime_pq_of_hyp ht_cop hq_mod) (coprime_qr_of_hyp hrt_mod)
      (coprime_rp_of_hyp hrt_mod) ha0 ha_lt_p (by omega) hyl_lt_q le_rfl hr0z hl_crt
  have hxl : xCoord p q r l = a := hxl_inv.symm
  have hyl : yCoord p q r l = yl := hyl_inv.symm
  have hchi_l : chi p q r l = 1 := (chi_eq_one_iff p q r l).2 hdl_inv.symm
  have hdl : (r : ℤ) ∣ l := ⟨a * q + yl * p, by dsimp only [yl]; linarith only [hl_eq]⟩
  have hdiv_l : l / (r : ℤ) = a * q + yl * p := by
    rw [show l = (r : ℤ) * (a * q + yl * p) by dsimp only [yl]; linarith only [hl_eq],
      Int.mul_ediv_cancel_left _ hr0z.ne']
  have hfl : fWeight p q r l = l / r := by rw [fWeight_def, hxl, hyl, hdiv_l]
  have hab_le : a + b ≤ (p : ℤ) - 2 := by rw [xPrime_def] at ha_lt; omega
  have hdiv_l_lt : l / (r : ℤ) < ((p : ℤ) - 2) * q := by
    have hId : a * (q : ℤ) + yl * p = (a + b) * q - b * t + (etaSigned p t R - t) * p := by
      dsimp only [yl]; linear_combination -b * hq_eq
    have hbt : 0 < b * t := by positivity
    have het : (etaSigned p t R - t) * p < 0 := by nlinarith only [heta_lt, hpz]
    have hmul := mul_le_mul_of_nonneg_right hab_le (by positivity : (0 : ℤ) ≤ q)
    rw [hdiv_l, hId]; linarith only [hbt, het, hmul]
  have hl_lt : l < ((p : ℤ) - 2) * q * r := by
    have hmul := mul_le_mul_of_nonneg_right (by omega : l / (r : ℤ) ≤ ((p : ℤ) - 2) * q - 1)
      hr0z.le
    have hle_eq : l = (l / r) * r := (Int.ediv_mul_cancel hdl).symm
    nlinarith only [hmul, hle_eq, hr0z]
  have hl_phi : l + p - 1 ≤ phiTriple p q r := by
    have := phiTriple_ge_case3 hp hp2q hpqr; omega
  let B : ℤ := (p : ℤ) + b - xCoord p q r R
  have hxL : xCoord p q r (l + R) = a + xCoord p q r R := by
    rw [xCoord_add, hxl]; rw [xPrime_def] at ha_lt
    exact leastResidue_of_nonneg_of_lt (by omega) (by omega)
  have hyL_sum : yl + yCoord p q r R = (vtaParam p q : ℤ) * B := by
    dsimp only [yl, B]; linear_combination hyR_sum + hq_eq
  have hvB_lt_q : (vtaParam p q : ℤ) * B < q := by
    have hle : B ≤ (p : ℤ) - 1 := by dsimp only [B]; omega
    nlinarith only [hle, hv_ge, hpz, htz, hq_eq]
  have hyL : yCoord p q r (l + R) = (vtaParam p q : ℤ) * B := by
    have hB_pos : 0 ≤ B := by dsimp only [B]; omega
    rw [yCoord_add, hyl, hyL_sum]; exact leastResidue_of_nonneg_of_lt (by positivity) hvB_lt_q
  have hfL : fWeight p q r (l + R) = (l + R) / r + (p : ℤ) * q := by
    rw [fWeight_def, hxL, hyL, ← hyL_sum, ediv_add_R_of_dvd_r hr0 hdl hR]
    linear_combination hdiv_l.symm + fWeight_R_eq hp htp hp2q hq_mod hrt_mod hR
  have hL_lt : l + R < (p : ℤ) * q * r :=
    lt_mul_of_le_phi_add hp hp2q hpqr (by rcases hR with rfl | rfl <;> omega)
  have hchi_LR : chi p q r (l + R) = 0 := by
    refine (chi_zero_or_one p q r (l + R)).resolve_right fun h1 ↦ ?_
    have hle := (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hL_lt).1 h1
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
    linarith only [hle, hfL, hpq_pos]
  exact ⟨hdl, hxl, hyl, hchi_l, hfl, hl_lt, hl_phi, hxL, hyL, hfL, hchi_LR⟩

/-- Coordinate and bound properties of $l' - Q$ and $l'$ for $(a, b)$ satisfying `(9.3)`. -/
private theorem case3_ab_l'_props {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l l' : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hl'_eq : l' = l + Q + R + p + b - xCoord p q r R) :
    (q : ℤ) ∣ l' ∧ chi p q r (l' - Q) = 0 ∧
      xCoord p q r l' = a + b - xPrime p q r Q ∧ yCoord p q r l' = 0 ∧
      fWeight p q r l' =
        (l + R) / r + ((p : ℤ) + b - xCoord p q r R) * t - xPrime p q r Q * q ∧
      chi p q r l' = 1 := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_x'Q : xPrime p q r Q - a ≤ b := le_trans (le_max_right _ _) hb_ge
  obtain ⟨hdl, _, _, _, _, _, hl_phi, hxL, hyL, hfL, _⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  obtain ⟨hpz, htz, hp2qz, _, hq0, hr0, hp_lt_q, hp_lt_r, hq_eq, _⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hx'Q_bd := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  obtain ⟨_, hx'Qq_ge⟩ := q_le_xCoord_Q_mul hp htp hq_mod hrt_mod hQ
  have hab_le : a + b ≤ (p : ℤ) - 2 := by rw [xPrime_def] at ha_lt; omega
  let B : ℤ := (p : ℤ) + b - xCoord p q r R
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
  have hB_lt_p : B < p := by dsimp only [B]; omega
  have hL'_eq : l' - Q = (l + R) + B := by dsimp only [B]; linarith only [hl'_eq]
  have hyL' : yCoord p q r (l' - Q) = 0 := by
    rw [hL'_eq, yCoord_add_offset hp htp hp2q hq_mod hrt_mod, hyL, sub_self,
      leastResidue_of_nonneg_of_lt le_rfl (by positivity)]
  have hdl' : (q : ℤ) ∣ l' := by
    rw [show l' = (l' - Q) + Q by ring]
    exact dvd_add_of_eq_or_neg (dvd_q_of_yCoord_eq_zero hq_mod hrt_mod hyL') hQ
  have hxL' : xCoord p q r (l' - Q) = a + b := by
    rw [hL'_eq, xCoord_add_offset hp hq_mod hrt_mod, hxL]
    exact leastResidue_eq_of_sub_eq 1 (by dsimp only [B]; ring) (by omega) (by omega)
  have hfL' : fWeight p q r (l' - Q) = (l + R) / r + B * t := by
    rw [fWeight_def, hxL', hyL', zero_mul, add_zero]
    have hLin : (a + b) * (q : ℤ) =
        ((a + xCoord p q r R) * q + (vtaParam p q : ℤ) * B * p) - (p : ℤ) * q + B * t := by
      dsimp only [B]; linear_combination B * hq_eq
    have hfL_exp : (a + xCoord p q r R) * (q : ℤ) + (vtaParam p q : ℤ) * B * p =
        (l + R) / r + (p : ℤ) * q := by rw [← hxL, ← hyL, ← fWeight_def, hfL]
    linarith only [hLin, hfL_exp]
  have hdvd_LR : (r : ℤ) ∣ l + R := dvd_add_of_eq_or_neg hdl hR
  have hdiv_L' : (l' - Q) / (r : ℤ) = (l + R) / r := by
    rw [hL'_eq]; exact ediv_add_nonneg_offset_of_dvd_r hr0 hdvd_LR (by omega) (by omega)
  have hL'_lt : l' - Q < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr
    (by rw [hL'_eq]; dsimp only [B] at hB_lt_p; rcases hR with rfl | rfl <;> omega)
  have hchi_L' : chi p q r (l' - Q) = 0 := by
    refine (chi_zero_or_one p q r (l' - Q)).resolve_right fun h1 ↦ ?_
    have hle := (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hL'_lt).1 h1
    nlinarith only [hle, hfL', hdiv_L', hB_ge2, htz]
  have hyl' : yCoord p q r l' = 0 := yCoord_eq_zero_of_dvd_q hdl'
  have hxl' : xCoord p q r l' = a + b - xPrime p q r Q := by
    rw [show l' = (l' - Q) + Q by ring, xCoord_add, hxL']
    exact leastResidue_eq_of_sub_eq 1 (by rw [xPrime_def]; ring) (by omega)
      (by rw [xPrime_def] at hx'Q_bd ⊢; omega)
  have hfl' : fWeight p q r l' = (l + R) / r + B * t - xPrime p q r Q * q := by
    rw [fWeight_def, hxl', hyl', zero_mul, add_zero]
    have habq : (a + b) * (q : ℤ) = (l + R) / r + B * t := by
      rw [← hxL', ← add_zero (xCoord p q r (l' - Q) * q), ← zero_mul (p : ℤ), ← hyL',
        ← fWeight_def, hfL']
    linarith only [habq]
  have hl'_ediv : l' / (r : ℤ) = (l + R) / r + (if 0 < Q then 0 else -1) := by
    rw [show l' = (l + R) + Q + B by dsimp only [B]; linarith only [hl'_eq]]
    exact ediv_add_Q_add_offset hp hp2q hpqr hdvd_LR hQ (by omega) hB_lt_p
  have hl'_lt : l' < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr (by
    dsimp only [B] at hB_lt_p; rcases hQ with rfl | rfl <;> rcases hR with rfl | rfl <;> omega)
  have hchi_l' : chi p q r l' = 1 := by
    refine (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hl'_lt).2 ?_
    rw [hfl', hl'_ediv]
    have hBt_le := (abs_mul_t_le_sq hp htp (u := B) (by omega) hB_lt_p).2
    split_ifs <;> nlinarith only [hBt_le, hx'Qq_ge, hp2qz, hpz]
  exact ⟨hdl', hchi_L', hxl', hyl', hfl', hchi_l'⟩

/-- **Lemma 13**, forward direction (`main.tex:881-1008`, equations `(9.1)-(9.4)`): if
$(Q, R; M) \in \mathcal{M}$ with $l \in I_M$ and $l' \in I_{M+Q+R}$ satisfying `(9.1)`, then
$x_Q > 1$, $x_R > 1$, and there exist integers $a, b$ satisfying `(9.2)`, `(9.3)`, and `(9.4)`. -/
theorem case3_decomp {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l l' : ℤ} (hM : memM p q r Q R M)
    (hl : l ∈ subRange p M) (hdl : (r : ℤ) ∣ l)
    (hchi_l : chi p q r l = 1) (hchi_lR : chi p q r (l + R) = 0)
    (hl' : l' ∈ subRange p (M + Q + R)) (hdl' : (q : ℤ) ∣ l')
    (hchi_l' : chi p q r l' = 1) (hchi_l'Q : chi p q r (l' - Q) = 0) :
    (1 < xCoord p q r Q ∧ 1 < xCoord p q r R) ∧
      ∃ a b : ℤ,
        l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r ∧
        l' = l + Q + R + p + b - xCoord p q r R ∧
        0 ≤ a ∧ a < xPrime p q r R ∧
        max 1 (xPrime p q r Q - a) ≤ b ∧ b < xCoord p q r R ∧
        l + p + b - xCoord p q r R ≤ M ∧ M < l + p := by
  obtain ⟨hQ, hR, hM_le, _, _⟩ := (memM_iff p q r Q R M).1 hM
  have ht_cop : t.Coprime p := coprime_tp_of_hyp hrt_mod
  have hpq : p.Coprime q := coprime_pq_of_hyp ht_cop hq_mod
  have hqr : q.Coprime r := coprime_qr_of_hyp hrt_mod
  have hrp : r.Coprime p := coprime_rp_of_hyp hrt_mod
  obtain ⟨hpz, htz, hp2qz, _, hq0, hr0, hp_lt_q, hp_lt_r, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  have hp0 : 0 < p := by omega
  have hr0z : (0 : ℤ) < r := by positivity
  have heta_lt : etaSigned p t R < t := etaSigned_lt_t hp ht2 htp ht_cop R
  have hl_mem := mem_subRange.1 hl
  have hl'_mem := mem_subRange.1 hl'
  have hl0 : 0 ≤ l := by
    by_contra hneg; have := chi_of_neg hp0 hq0 hr0 hpq hqr hrp (not_le.1 hneg); omega
  have hl_le : l ≤ phiTriple p q r := le_trans hl_mem.2 hM_le
  let L : ℤ := l + R; let L' : ℤ := l' - Q; let B : ℤ := L' - L
  have hB_lo : -(p : ℤ) < B := by dsimp only [B, L, L']; omega
  have hB_hi : B < p := by dsimp only [B, L, L']; omega
  have hdL : (r : ℤ) ∣ L := dvd_add_of_eq_or_neg hdl hR
  have hdL' : (q : ℤ) ∣ L' := by
    dsimp only [L']; rw [sub_eq_add_neg]
    exact dvd_add_of_eq_or_neg hdl' (by rcases hQ with rfl | rfl <;> [exact Or.inr rfl; simp])
  have hL_lt : L < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr
    (by dsimp only [L]; rcases hR with rfl | rfl <;> omega)
  have hL'_lt : L' < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr (by
    have : L' = L + B := by dsimp only [B]; ring
    dsimp only [L] at this; rcases hR with rfl | rfl <;> omega)
  have hB_ne0 : B ≠ 0 := by
    intro h0; have hLL' : L = L' := by dsimp only [B] at h0; omega
    have hqr_dvd : ((q * r : ℕ) : ℤ) ∣ L := by
      have hdqL : (q : ℤ) ∣ L := hLL' ▸ hdL'
      rw [Int.natCast_dvd] at hdqL hdL ⊢; exact hqr.mul_dvd_of_dvd_of_dvd hdqL hdL
    obtain ⟨c, hc⟩ := hqr_dvd; push_cast at hc
    have hL_ge_nr : -(r : ℤ) ≤ L := by dsimp only [L]; rcases hR with rfl | rfl <;> omega
    have hqr_gt_r : (r : ℤ) < (q : ℤ) * r := by nlinarith only [hpz, hp2qz, hr0z]
    have hc0 : 0 ≤ c := by
      by_contra hc_neg; have hc1 : c ≤ -1 := by omega
      nlinarith only [hc, hc1, hL_ge_nr, hqr_gt_r]
    have hc_lt : c < p := by
      by_contra hc_ge; have hcp : (p : ℤ) ≤ c := by omega
      nlinarith only [hc, hcp, hL_lt, hqr_gt_r, hr0z]
    obtain ⟨_, _, _, hd0⟩ := crt_unique hp0 hq0 hr0 hpq hqr hrp hc0 hc_lt le_rfl (by positivity)
      le_rfl hr0z (by linarith only [hc] : L = c * (q * r) + 0 * (p * r) + 0 * (p * q) +
        0 * (p * q * r))
    exact absurd ((chi_eq_one_iff p q r L).2 hd0.symm) (by dsimp only [L]; omega)
  have hyL' : yCoord p q r L' = 0 := yCoord_eq_zero_of_dvd_q hdL'
  have hfL'_le : fWeight p q r L' ≤ (p : ℤ) * q - q := by
    rw [fWeight_def, hyL', zero_mul, add_zero]
    have hx_lt : xCoord p q r L' ≤ (p : ℤ) - 1 := by have := xCoord_lt hp0 q r L'; omega
    nlinarith only [hx_lt, (by positivity : (0 : ℤ) ≤ q)]
  have hfL'_nn : 0 ≤ fWeight p q r L' := fWeight_nonneg hp0 hq0 r L'
  have hfL'_mod : fWeight p q r L' ≡ L / r + B * t [ZMOD (p * q : ℕ)] := by
    have hL_eq : L = (L / r) * r := (Int.ediv_mul_cancel hdL).symm
    have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
    have hEq : L' * (t : ℤ) = (L / r) * ((r : ℤ) * t) + B * t := by
      dsimp only [B]; linear_combination (t : ℤ) * hL_eq
    refine (fWeight_modEq_mul_t hp htp hp2q hq_mod hrt_mod L').trans ?_
    rw [hEq]; simpa using (hrt_z.mul_left (L / r)).add_right (B * t)
  have hdiv_LR := ediv_add_R_of_dvd_r hr0 hdl hR
  have hLr_lo : -1 ≤ L / (r : ℤ) := by
    have := Int.ediv_nonneg hl0 hr0z.le; dsimp only [L]; rw [hdiv_LR]; split_ifs <;> omega
  have hLr_hi : L / (r : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have hphi_lt : (phiTriple p q r : ℤ) < ((p : ℤ) - 1) * ((q : ℤ) - 1) * r := by
      rw [phiTriple_def]; zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]
      nlinarith only [hpz, hp2qz]
    have hl_div_lt : l / (r : ℤ) < ((p : ℤ) - 1) * ((q : ℤ) - 1) :=
      Int.ediv_lt_of_lt_mul hr0z (by linarith only [hl_le, hphi_lt])
    dsimp only [L]; rw [hdiv_LR]; split_ifs <;> omega
  have hfL'_eq : fWeight p q r L' = L / r + B * t := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hfL'_mod.symm; push_cast at hk
    obtain ⟨hBt_lo, hBt_hi⟩ := abs_mul_t_le_sq hp htp hB_lo hB_hi
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
    have hk_ge0 : 0 ≤ k := by
      by_contra hneg; have hkl : k ≤ -1 := by omega
      have hmul : ((p : ℤ) * q) * k ≤ -((p : ℤ) * q) := by nlinarith only [hkl, hpq_pos]
      nlinarith only [hk, hfL'_nn, hLr_hi, hBt_hi, hmul, hpz, hp2qz]
    have hk_le0 : k ≤ 0 := by
      by_contra hpos; have hk1 : 1 ≤ k := by omega
      have hmul : (p : ℤ) * q ≤ ((p : ℤ) * q) * k := by nlinarith only [hk1, hpq_pos]
      nlinarith only [hk, hfL'_le, hLr_lo, hBt_lo, hmul, hpz, hp2qz]
    rw [show k = 0 by omega, mul_zero] at hk; linarith only [hk]
  have hfL'_gt : L' / (r : ℤ) < fWeight p q r L' := by
    by_contra hle
    exact absurd ((chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hL'_lt).2 (not_lt.1 hle))
      (by dsimp only [L']; omega)
  have hB_pos : 0 < B := by
    by_contra hle0; have hB_neg : B ≤ -1 := by omega
    have hdiv_neg : L' / (r : ℤ) = L / r - 1 := by
      rw [show L' = L + B by dsimp only [B]; ring]
      exact ediv_add_neg_offset_of_dvd_r hr0 hdL (by omega) (by omega)
    nlinarith only [hfL'_gt, hfL'_eq, hdiv_neg, hB_neg, htz]
  have hyL : yCoord p q r L = (vtaParam p q : ℤ) * B := by
    have hy0 : leastResidue (yCoord p q r L - (vtaParam p q : ℤ) * B) q = 0 := by
      rw [← yCoord_add_offset hp htp hp2q hq_mod hrt_mod L B,
        show L + B = L' by dsimp only [B]; ring, hyL']
    have hmod := leastResidue_modEq (yCoord p q r L - (vtaParam p q : ℤ) * B) q
    rw [hy0] at hmod; obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
    have hyL_nn := yCoord_nonneg p hq0 r L; have hyL_lt := yCoord_lt p hq0 r L
    have hvB_pos : 0 < (vtaParam p q : ℤ) * B := mul_pos (by omega) hB_pos
    have hB_le : B ≤ (p : ℤ) - 1 := by omega
    have hvB_lt : (vtaParam p q : ℤ) * B < q := by nlinarith only [hB_le, hv_ge, hpz, htz, hq_eq]
    rw [show k = 0 by nlinarith only [hk, hyL_nn, hyL_lt, hvB_pos, hvB_lt], mul_zero] at hk
    linarith only [hk]
  have hfL : fWeight p q r L = L / r + (p : ℤ) * q := by
    have h := fWeight_add_R_of_dvd_r hp htp hp2q hq_mod hrt_mod hl0 hl_le hdl hR
    dsimp only [L]; rwa [ite_eq_right (by omega : ¬ chi p q r (l + R) = 1)] at h
  have hxL' : xCoord p q r L' = xCoord p q r L + B - p := by
    have hfL_def : xCoord p q r L * q + (vtaParam p q : ℤ) * B * p = L / r + (p : ℤ) * q := by
      rw [← hyL, ← fWeight_def, hfL]
    have hfL'_def : xCoord p q r L' * q = L / r + B * t := by
      rw [← add_zero (xCoord p q r L' * q), ← zero_mul (p : ℤ), ← hyL', ← fWeight_def, hfL'_eq]
    have hmul_q : (xCoord p q r L' - (xCoord p q r L + B - p)) * (q : ℤ) = 0 := by
      linear_combination hfL'_def - hfL_def - B * hq_eq
    linarith only [(mul_eq_zero.1 hmul_q).resolve_right (by positivity : (q : ℤ) ≠ 0)]
  have hfl : fWeight p q r l = l / r := by
    have h := fWeight_of_dvd_r hp htp hp2q hq_mod hrt_mod hl0 hl_le hdl
    rwa [ite_eq_left hchi_l] at h
  have hsum_fL : (xCoord p q r l + xCoord p q r R) * q +
      (yCoord p q r l + yCoord p q r R) * p = xCoord p q r L * q + yCoord p q r L * p := by
    rw [← fWeight_def p q r L, hfL]; dsimp only [L]; rw [hdiv_LR]
    linear_combination (fWeight_def p q r l).symm.trans hfl +
      fWeight_R_eq hp htp hp2q hq_mod hrt_mod hR
  have hxL_le : xCoord p q r L ≤ xCoord p q r l + xCoord p q r R := by
    dsimp only [L]; rw [xCoord_add]
    exact leastResidue_le_self (add_nonneg (xCoord_nonneg hp0 q r l) (xCoord_nonneg hp0 q r R)) hp0
  have hyL_le : yCoord p q r L ≤ yCoord p q r l + yCoord p q r R := by
    dsimp only [L]; rw [yCoord_add]
    exact leastResidue_le_self (add_nonneg (yCoord_nonneg p hq0 r l) (yCoord_nonneg p hq0 r R)) hq0
  have hxL_eq : xCoord p q r L = xCoord p q r l + xCoord p q r R := by
    nlinarith only [hsum_fL, hxL_le, hyL_le, hpz, hp2qz]
  have hyL_eq : yCoord p q r L = yCoord p q r l + yCoord p q r R := by
    nlinarith only [hsum_fL, hxL_le, hyL_le, hpz, hp2qz]
  let a : ℤ := xCoord p q r l; let b : ℤ := B + xCoord p q r R - p
  have ha0 : 0 ≤ a := xCoord_nonneg hp0 q r l
  have ha_lt : a < xPrime p q r R := by
    have hxL_lt := xCoord_lt hp0 q r L; rw [xPrime_def]; dsimp only [a]; omega
  have hb_lt : b < xCoord p q r R := by dsimp only [b]; omega
  have hyR_sum := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  have hyl_eq : yCoord p q r l = (vtaParam p q : ℤ) * b + etaSigned p t R - t := by
    dsimp only [b]; linear_combination -hyL_eq + hyL - hyR_sum - hq_eq
  have hb1 : 1 ≤ b := by
    have hyl_nn := yCoord_nonneg p hq0 r l
    rw [hyl_eq] at hyl_nn; nlinarith only [hyl_nn, hv_ge, hpz, heta_lt]
  have hl_form : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r := by
    have hl_div : l = (l / r) * r := (Int.ediv_mul_cancel hdl).symm
    rw [← hfl, fWeight_def, hyl_eq] at hl_div; dsimp only [a]; linarith only [hl_div]
  have hl'_form : l' = l + Q + R + p + b - xCoord p q r R := by dsimp only [b, B, L, L']; ring
  have hxL'_ab : xCoord p q r L' = a + b := by rw [hxL', hxL_eq]; dsimp only [a, b]; ring
  have hyl' : yCoord p q r l' = 0 := yCoord_eq_zero_of_dvd_q hdl'
  have hl'_lt : l' < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr
    (by rcases hQ with rfl | rfl <;> rcases hR with rfl | rfl <;> omega)
  have hfl'_le_div := (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hl'_lt).1 hchi_l'
  have hl'_ediv : l' / (r : ℤ) = L / r + (if 0 < Q then 0 else -1) := by
    rw [show l' = L + Q + B by dsimp only [B, L']; ring]
    exact ediv_add_Q_add_offset hp hp2q hpqr hdL hQ (by omega) hB_hi
  have hfl'_le_Lr : fWeight p q r l' ≤ L / r := by
    rw [hl'_ediv] at hfl'_le_div; split_ifs at hfl'_le_div <;> omega
  have hb_x'Q : xPrime p q r Q - a ≤ b := by
    by_contra hlt
    have habQ_lt : a + b + xCoord p q r Q < p := by rw [xPrime_def] at hlt; omega
    have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
    obtain ⟨hxQq_ge, _⟩ := q_le_xCoord_Q_mul hp htp hq_mod hrt_mod hQ
    have hxl' : xCoord p q r l' = a + b + xCoord p q r Q := by
      rw [show l' = L' + Q by dsimp only [L']; ring, xCoord_add, hxL'_ab]
      exact leastResidue_of_nonneg_of_lt (by omega) habQ_lt
    have hfl'_val : fWeight p q r l' = L / r + B * t + xCoord p q r Q * q := by
      rw [fWeight_def, hxl', hyl', zero_mul, add_zero]
      have habq : (a + b) * (q : ℤ) = L / r + B * t := by
        rw [← hxL'_ab, ← add_zero (xCoord p q r L' * q), ← zero_mul (p : ℤ), ← hyL',
          ← fWeight_def, hfL'_eq]
      linarith only [habq]
    have hBt_pos : 0 < B * (t : ℤ) := by positivity
    linarith only [hfl'_le_Lr, hfl'_val, hBt_pos, hxQq_ge, hpz, hp2qz]
  have hb_ge : max 1 (xPrime p q r Q - a) ≤ b := max_le hb1 hb_x'Q
  exact ⟨(exists_ab_case3_iff hp0 q r Q R).1 ⟨a, b, ha0, ha_lt, hb_ge, hb_lt⟩,
    ⟨a, b, hl_form, hl'_form, ha0, ha_lt, hb_ge, hb_lt, by omega, by omega⟩⟩

/-- **Lemma 13**, converse direction (`main.tex:894-897`, `1009-1014`): if integers $a, b$ satisfy
`(9.3)`, $l, l'$ are given by `(9.2)`, and $M$ satisfies `(9.4)`, then $l, l'$ satisfy `(9.1)`,
$l \in I_M$, $l' \in I_{M+Q+R}$, $M \le \varphi(T)$, $l' + Q \notin \mathcal{N}_M$, and
$(Q, R; M) \in \mathcal{M}$. -/
theorem case3_of_ab {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l l' M : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hl'_eq : l' = l + Q + R + p + b - xCoord p q r R)
    (hM_lo : l + p + b - xCoord p q r R ≤ M) (hM_hi : M < l + p) :
    (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l' ∧ chi p q r l = 1 ∧ chi p q r l' = 1 ∧
      chi p q r (l + R) = 0 ∧ chi p q r (l' - Q) = 0 ∧
      l ∈ subRange p M ∧ l' ∈ subRange p (M + Q + R) ∧
      M ≤ phiTriple p q r ∧ l' + Q ∉ argRange p Q R M ∧ memM p q r Q R M := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  obtain ⟨hdl, _, _, hchi_l, _, _, hl_phi, _, _, _, hchi_LR⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  obtain ⟨hdl', hchi_L', _, _, _, hchi_l'⟩ :=
    case3_ab_l'_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt hl_eq hl'_eq
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hl_mem : l ∈ subRange p M := mem_subRange.2 ⟨by omega, by omega⟩
  have hl'_mem : l' ∈ subRange p (M + Q + R) := mem_subRange.2 ⟨by omega, by omega⟩
  have hM_phi : M ≤ phiTriple p q r := by omega
  have hl'Q_notMem : l' + Q ∉ argRange p Q R M := by
    intro hmem
    have hfeq := filter_dvd_q_eq_of_mem_subRange_add hp ht2 htp hp2q hrt_mod hQ hR hl'_mem hdl'
    have hin : l' + Q ∈ ({l', l' - Q} : Finset ℤ) :=
      hfeq ▸ Finset.mem_filter.2 ⟨hmem, dvd_add_of_eq_or_neg hdl' hQ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hQ with rfl | rfl <;> omega
  refine ⟨hdl, hdl', hchi_l, hchi_l', hchi_LR, hchi_L', hl_mem, hl'_mem, hM_phi, hl'Q_notMem,
    (memM_iff p q r Q R M).2 ⟨hQ, hR, hM_phi, ⟨l, hl_mem, hdl, hchi_l, hchi_LR⟩,
      ⟨l', Finset.mem_union_right _ hl'_mem, hdl', hchi_l',
        fun h ↦ absurd h hl'Q_notMem, fun _ ↦ hchi_L'⟩⟩⟩

/-- Convenience extraction from $(Q, R; M) \in \mathcal{M}$ and existence of a multiple of $q$ in
$I_{M+Q+R}$ directly to the **Lemma 13** decomposition. -/
theorem case3_exists_of_memM {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M : ℤ} (hM : memM p q r Q R M)
    (hex : ∃ u ∈ subRange p (M + Q + R), (q : ℤ) ∣ u) :
    (1 < xCoord p q r Q ∧ 1 < xCoord p q r R) ∧
      ∃ l l' a b : ℤ,
        l ∈ subRange p M ∧ l' ∈ subRange p (M + Q + R) ∧
        l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r ∧
        l' = l + Q + R + p + b - xCoord p q r R ∧
        0 ≤ a ∧ a < xPrime p q r R ∧
        max 1 (xPrime p q r Q - a) ≤ b ∧ b < xCoord p q r R ∧
        l + p + b - xCoord p q r R ≤ M ∧ M < l + p := by
  obtain ⟨hQ, hR, _, ⟨l, hl, hdl, hchi_l, hchi_lR⟩,
      ⟨l', hl'_un, hdl', hchi_l', _, hl'Q_van⟩⟩ := (memM_iff p q r Q R M).1 hM
  obtain ⟨u, hu_mem, hdu⟩ := hex
  have hl'_mem : l' ∈ subRange p (M + Q + R) := by
    rcases Finset.mem_union.1 hl'_un with hl'_M | hl'_MQR
    · exfalso
      have hfeq := filter_dvd_q_eq_of_mem_subRange_add hp ht2 htp hp2q hrt_mod hQ hR hu_mem hdu
      have hin : l' ∈ ({u, u - Q} : Finset ℤ) :=
        hfeq ▸ Finset.mem_filter.2 ⟨mem_argRange.2 (Or.inl hl'_M), hdl'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rw [mem_subRange] at hl'_M hu_mem
      obtain ⟨hpz, _, hp2qz, hpqrz, _, _, _, _, _, _⟩ := hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
      have hpq_lt_r : (p : ℤ) + q < r := by nlinarith only [hpz, hp2qz, hpqrz]
      have h2p_lt_q : 2 * (p : ℤ) < q := by nlinarith only [hpz, hp2qz]
      rcases hin with rfl | rfl <;> rcases hQ with rfl | rfl <;> rcases hR with rfl | rfl <;> omega
    · exact hl'_MQR
  have hl'Q_arg : l' - Q ∈ argRange p Q R M := mem_argRange.2
    (Or.inr (Or.inr (Or.inl (mem_subRange.2 (by rw [mem_subRange] at hl'_mem; omega)))))
  obtain ⟨hx1, a, b, hl_eq, hl'_eq, ha0, ha_lt, hb_ge, hb_lt, hM_lo, hM_hi⟩ :=
    case3_decomp hp ht2 htp hp2q hpqr hq_mod hrt_mod hM hl hdl hchi_l hchi_lR
      hl'_mem hdl' hchi_l' (hl'Q_van hl'Q_arg)
  exact ⟨hx1, l, l', a, b, hl, hl'_mem, hl_eq, hl'_eq, ha0, ha_lt, hb_ge, hb_lt, hM_lo, hM_hi⟩

end Lemma13

section Lemma14

/-- Super-range evaluation `(9.20)` on $\mathcal{R}_3(l)$ (`main.tex:1031-1050`): for
$b - x_R < i < p$, $\chi(l + i) = 1 \iff \max(b - x_R + 1, -a) \le i \le 0$. -/
theorem chi_add_eq_one_iff_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {R a b l i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R) (hb1 : 1 ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hi_lo : b - xCoord p q r R < i) (hi_hi : i < p) :
    chi p q r (l + i) = 1 ↔ max (b - xCoord p q r R + 1) (-a) ≤ i ∧ i ≤ 0 := by
  obtain ⟨hdl, hxl, hyl, hchi_l, hfl, hl_lt, hl_phi, _, _, _, _⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  obtain ⟨hpz, htz, hp2qz, _, hq0, hr0, _, hp_lt_r, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  rcases lt_trichotomy i 0 with hi_neg | rfl | hi_pos
  · have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
    have hyR_bd := yCoord_R_bounds hp htp hp2q hq_mod hrt_mod hR
    have hyR_sum := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
    have hli_lt : l + i < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr (by omega)
    have hdiv_li : (l + i) / (r : ℤ) = l / r - 1 :=
      ediv_add_neg_offset_of_dvd_r hr0 hdl (by omega) hi_neg
    have hy_li : yCoord p q r (l + i) = yCoord p q r l - (vtaParam p q : ℤ) * i := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod]
      have hy0 := yCoord_nonneg p hq0 r l; have hbi_le : b - i ≤ xCoord p q r R - 1 := by omega
      refine leastResidue_of_nonneg_of_lt (by nlinarith only [hy0, hv_ge, hpz, hi_neg]) ?_
      rw [hyl]; nlinarith only [hbi_le, hv_ge, hpz, hyR_sum, hyR_bd.1, htz]
    have hLin : (a + i) * (q : ℤ) + (yCoord p q r l - (vtaParam p q : ℤ) * i) * p =
        l / r + i * t := by
      linear_combination (by rw [← hxl, ← fWeight_def, hfl] :
        a * (q : ℤ) + yCoord p q r l * p = l / r) + i * hq_eq
    rw [chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hli_lt, hdiv_li]
    have ha_lt_p : a < p := by rw [xPrime_def] at ha_lt; omega
    by_cases hai : -a ≤ i
    · have hx_li : xCoord p q r (l + i) = a + i := by
        rw [xCoord_add_offset hp hq_mod hrt_mod, hxl]
        exact leastResidue_of_nonneg_of_lt (by omega) (by omega)
      rw [fWeight_def, hx_li, hy_li, hLin]; have hi_le : i ≤ -1 := by omega
      exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by nlinarith only [hi_le, htz]⟩
    · have hx_li : xCoord p q r (l + i) = a + i + p := by
        rw [xCoord_add_offset hp hq_mod hrt_mod, hxl]
        exact leastResidue_eq_of_sub_eq (-1) (by ring) (by omega) (by omega)
      rw [fWeight_def, hx_li, hy_li,
        show (a + i + (p : ℤ)) * q + (yCoord p q r l - (vtaParam p q : ℤ) * i) * p =
          l / r + i * t + (p : ℤ) * q by linear_combination hLin]
      have hit_lo := (abs_mul_t_le_sq hp htp (u := i) (by omega) (by omega)).1
      exact ⟨fun hle ↦ by exfalso; nlinarith only [hle, hit_lo, hp2qz, hpz],
        fun ⟨hmax, _⟩ ↦ absurd (le_trans (le_max_right _ _) hmax) hai⟩
  · rw [add_zero]; exact ⟨fun _ ↦ ⟨by omega, le_rfl⟩, fun _ ↦ hchi_l⟩
  · rw [chi_add_pos_eq_zero_of_dvd_r hp htp hp2q (by exact_mod_cast hp_lt_r) hq_mod hrt_mod hdl
      (by omega) hi_pos hi_hi]; omega

/-- Super-range evaluation `(9.22)` on $\mathcal{R}_3(l + R)$ (`main.tex:1051-1074`): for
$b - x_R < i < p$, $\chi(l + R + i) = 0$. -/
theorem chi_add_R_add_eq_zero_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {R a b l i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R) (hb1 : 1 ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hi_lo : b - xCoord p q r R < i) (hi_hi : i < p) :
    chi p q r (l + R + i) = 0 := by
  obtain ⟨hdl, _, _, _, _, _, hl_phi, hxL, hyL, hfL, hchi_LR⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  obtain ⟨hpz, htz, hp2qz, _, _, hr0, _, hp_lt_r, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  rcases lt_trichotomy i 0 with hi_neg | rfl | hi_pos
  · have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
    have hdiv_LRi : (l + R + i) / (r : ℤ) = (l + R) / r - 1 :=
      ediv_add_neg_offset_of_dvd_r hr0 (dvd_add_of_eq_or_neg hdl hR) (by omega) hi_neg
    have hx_LRi : xCoord p q r (l + R + i) = xCoord p q r (l + R) + i := by
      rw [xCoord_add_offset hp hq_mod hrt_mod]; rw [xPrime_def] at ha_lt
      exact leastResidue_of_nonneg_of_lt (by omega) (by omega)
    have hy_LRi : yCoord p q r (l + R + i) = yCoord p q r (l + R) - (vtaParam p q : ℤ) * i := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod]
      have hlo_p : 0 ≤ (p : ℤ) + b - xCoord p q r R - i := by omega
      have hle_p : (p : ℤ) + b - xCoord p q r R - i ≤ (p : ℤ) - 1 := by omega
      have hv_pos : (0 : ℤ) < vtaParam p q := by omega
      refine leastResidue_of_nonneg_of_lt (by rw [hyL]; nlinarith only [hv_pos, hlo_p]) ?_
      rw [hyL]; nlinarith only [hv_ge, hpz, hle_p, htz, hq_eq]
    have hf_LRi : fWeight p q r (l + R + i) = (l + R) / r + (p : ℤ) * q + i * t := by
      rw [fWeight_def, hx_LRi, hy_LRi]; linear_combination (by rw [← fWeight_def, hfL] :
        xCoord p q r (l + R) * q + yCoord p q r (l + R) * p = (l + R) / r + (p : ℤ) * q) + i * hq_eq
    have hLRi_lt : l + R + i < (p : ℤ) * q * r :=
      lt_mul_of_le_phi_add hp hp2q hpqr (by rcases hR with rfl | rfl <;> omega)
    refine (chi_zero_or_one p q r (l + R + i)).resolve_right fun h1 ↦ ?_
    have hle := (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hLRi_lt).1 h1
    have hit_lo := (abs_mul_t_le_sq hp htp (u := i) (by omega) (by omega)).1
    nlinarith only [hle, hf_LRi, hdiv_LRi, hit_lo, hp2qz, hpz]
  · simpa using hchi_LR
  · exact chi_add_R_add_pos_eq_zero_of_dvd_r hp htp hp2q (by exact_mod_cast hp_lt_r)
      hq_mod hrt_mod hdl (by omega) hR hi_pos hi_hi

/-- Super-range evaluation `(9.24)` on $\mathcal{R}_3(l + Q + R)$ with respect to $l'$
(`main.tex:1076-1117`): for $-p < j < x_R - b$, $\chi(l' + j) = 1 \iff
x'_Q - a - b \le j \le 0$. -/
theorem chi_add_l'_eq_one_iff_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l l' j : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hl'_eq : l' = l + Q + R + p + b - xCoord p q r R)
    (hj_lo : -(p : ℤ) < j) (hj_hi : j < xCoord p q r R - b) :
    chi p q r (l' + j) = 1 ↔ xPrime p q r Q - a - b ≤ j ∧ j ≤ 0 := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_x'Q : xPrime p q r Q - a ≤ b := le_trans (le_max_right _ _) hb_ge
  obtain ⟨hdl, _, _, _, _, _, hl_phi, _, _, _, _⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  obtain ⟨_, _, hxl', hyl', hfl', _⟩ :=
    case3_ab_l'_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt hl_eq hl'_eq
  obtain ⟨hpz, htz, hp2qz, _, _, _, hp_lt_q, hp_lt_r, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hx'Q_bd := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  obtain ⟨hxQq_ge, hx'Qq_ge⟩ := q_le_xCoord_Q_mul hp htp hq_mod hrt_mod hQ
  have hdiv_l'j : (l' + j) / (r : ℤ) = (l + R) / r + (if 0 < Q then 0 else -1) := by
    rw [show l' + j = (l + R) + Q + ((p : ℤ) + b - xCoord p q r R + j) by linarith only [hl'_eq]]
    exact ediv_add_Q_add_offset hp hp2q hpqr (dvd_add_of_eq_or_neg hdl hR) hQ (by omega) (by omega)
  have hl'j_lt : l' + j < (p : ℤ) * q * r := lt_mul_of_le_phi_add hp hp2q hpqr
    (by rcases hQ with rfl | rfl <;> rcases hR with rfl | rfl <;> omega)
  have hLin : (a + b - xPrime p q r Q + j) * (q : ℤ) - (vtaParam p q : ℤ) * j * p =
      (l + R) / r + ((p : ℤ) + b - xCoord p q r R + j) * t - xPrime p q r Q * q := by
    have hfl'0 : (a + b - xPrime p q r Q) * (q : ℤ) =
        (l + R) / r + ((p : ℤ) + b - xCoord p q r R) * t - xPrime p q r Q * q := by
      rw [← hxl', ← add_zero (xCoord p q r l' * q), ← zero_mul (p : ℤ), ← hyl',
        ← fWeight_def, hfl']
    linear_combination hfl'0 + j * hq_eq
  have hx_ub : a + b - xPrime p q r Q + j < p := by rw [xPrime_def] at ha_lt; omega
  rw [chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hl'j_lt, hdiv_l'j]
  by_cases hj0 : 0 < j
  · have hx_j : xCoord p q r (l' + j) = a + b - xPrime p q r Q + j := by
      rw [xCoord_add_offset hp hq_mod hrt_mod, hxl']
      exact leastResidue_of_nonneg_of_lt (by omega) hx_ub
    have hy_j : yCoord p q r (l' + j) = (q : ℤ) - (vtaParam p q : ℤ) * j := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod, hyl', zero_sub]
      have hj_le : j ≤ (p : ℤ) - 1 := by omega
      have hvj_lt : (vtaParam p q : ℤ) * j < q := by nlinarith only [hj_le, hv_ge, hpz, htz, hq_eq]
      have hvj_pos : 0 < (vtaParam p q : ℤ) * j := mul_pos (by omega) hj0
      exact leastResidue_eq_of_sub_eq (-1) (by ring) (by omega) (by omega)
    rw [fWeight_def, hx_j, hy_j,
      show (a + b - xPrime p q r Q + j) * (q : ℤ) + ((q : ℤ) - (vtaParam p q : ℤ) * j) * p =
        (l + R) / r + ((p : ℤ) + b - xCoord p q r R + j) * t + xCoord p q r Q * q by
          linear_combination hLin - (q : ℤ) * xPrime_def p q r Q]
    have hBj_pos : 0 < (p : ℤ) + b - xCoord p q r R + j := by omega
    have hpos1 : 0 < ((p : ℤ) + b - xCoord p q r R + j) * t := by positivity
    exact ⟨fun hle ↦ by exfalso; split_ifs at hle <;> linarith only [hle, hpos1, hxQq_ge, hp2qz],
      fun ⟨_, hle0⟩ ↦ by omega⟩
  · have hj_le0 : j ≤ 0 := not_lt.1 hj0
    have hy_j : yCoord p q r (l' + j) = -((vtaParam p q : ℤ) * j) := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod, hyl', zero_sub]
      have hnj_le : -j ≤ (p : ℤ) - 1 := by omega
      have hnj_nn : 0 ≤ -j := by omega
      have hv_pos : (0 : ℤ) < vtaParam p q := by omega
      refine leastResidue_of_nonneg_of_lt (by nlinarith only [hv_pos, hnj_nn])
        (by nlinarith only [hnj_le, hv_ge, hpz, htz, hq_eq])
    obtain ⟨hBt_lo, hBt_le⟩ := abs_mul_t_le_sq hp htp
      (u := (p : ℤ) + b - xCoord p q r R + j) (by omega) (by omega)
    by_cases hj_ge : xPrime p q r Q - a - b ≤ j
    · have hx_j : xCoord p q r (l' + j) = a + b - xPrime p q r Q + j := by
        rw [xCoord_add_offset hp hq_mod hrt_mod, hxl']
        exact leastResidue_of_nonneg_of_lt (by omega) hx_ub
      rw [fWeight_def, hx_j, hy_j,
        show (a + b - xPrime p q r Q + j) * (q : ℤ) + -((vtaParam p q : ℤ) * j) * p =
          (l + R) / r + ((p : ℤ) + b - xCoord p q r R + j) * t - xPrime p q r Q * q by
            linarith only [hLin]]
      exact ⟨fun _ ↦ ⟨hj_ge, hj_le0⟩,
        fun _ ↦ by split_ifs <;> nlinarith only [hBt_le, hx'Qq_ge, hp2qz, hpz]⟩
    · have hx_j : xCoord p q r (l' + j) = a + b - xPrime p q r Q + j + p := by
        rw [xCoord_add_offset hp hq_mod hrt_mod, hxl']
        exact leastResidue_eq_of_sub_eq (-1) (by ring) (by omega) (by omega)
      rw [fWeight_def, hx_j, hy_j,
        show (a + b - xPrime p q r Q + j + (p : ℤ)) * q + -((vtaParam p q : ℤ) * j) * p =
          (l + R) / r + ((p : ℤ) + b - xCoord p q r R + j) * t + xCoord p q r Q * q by
            linear_combination hLin - (q : ℤ) * xPrime_def p q r Q]
      exact ⟨fun hle ↦ by
          exfalso; split_ifs at hle <;> nlinarith only [hle, hBt_lo, hxQq_ge, hp2qz, hpz],
        fun ⟨hge, _⟩ ↦ absurd hge hj_ge⟩

/-- Super-range evaluation `(9.29)` on $\mathcal{R}_3(l + Q + R)$ (`main.tex:1118-1124`): for
$b - x_R < i < p$, $\chi(l + Q + R + i) = 1 \iff (p + b - x_R) - (a + b - x'_Q) \le i \le
p + b - x_R$. -/
theorem chi_add_QR_add_eq_one_iff_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l i : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hi_lo : b - xCoord p q r R < i) (hi_hi : i < p) :
    chi p q r (l + Q + R + i) = 1 ↔
      ((p : ℤ) + b - xCoord p q r R) - (a + b - xPrime p q r Q) ≤ i ∧
        i ≤ (p : ℤ) + b - xCoord p q r R := by
  let l' : ℤ := l + Q + R + p + b - xCoord p q r R
  let j : ℤ := i - ((p : ℤ) + b - xCoord p q r R)
  rw [show l + Q + R + i = l' + j by dsimp only [l', j]; ring,
    chi_add_l'_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
      ha0 ha_lt hb_ge hb_lt hl_eq rfl (by dsimp only [j]; omega) (by dsimp only [j]; omega)]
  dsimp only [j]; omega

/-- Unified super-range evaluation `(9.30)`/`(9.31)` on $\mathcal{R}_3(l + Q)$
(`main.tex:1125-1187`): for all $a, b$ satisfying `(9.3)` (and in particular for $a \ge x'_Q$ in
`(9.31)`) and $b - x_R < i < p$, $\chi(l + Q + i) = 1$ iff $\max(b - x_R + 1, x'_Q - a) \le i < b$
or $p + x'_Q - a \le i < p$. -/
theorem chi_add_Q_add_eq_one_iff_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l i : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hi_lo : b - xCoord p q r R < i) (hi_hi : i < p) :
    chi p q r (l + Q + i) = 1 ↔
      (max (b - xCoord p q r R + 1) (xPrime p q r Q - a) ≤ i ∧ i < b) ∨
        ((p : ℤ) + xPrime p q r Q - a ≤ i ∧ i < p) := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_x'Q : xPrime p q r Q - a ≤ b := le_trans (le_max_right _ _) hb_ge
  obtain ⟨hdl, hxl, hyl, _, hfl, _, hl_phi, _, _, _, _⟩ :=
    case3_ab_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq
  have ht_cop : t.Coprime p := coprime_tp_of_hyp hrt_mod
  obtain ⟨hpz, htz, hp2qz, _, hq0, _, hp_lt_q, hp_lt_r, hq_eq, hv_ge⟩ :=
    hyp_bounds_int hp ht2 htp hp2q hpqr hq_mod
  have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hyR_bd := yCoord_R_bounds hp htp hp2q hq_mod hrt_mod hR
  have hyR_sum := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  have hx'Q_bd := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  obtain ⟨hxQq_ge, hx'Qq_ge⟩ := q_le_xCoord_Q_mul hp htp hq_mod hrt_mod hQ
  have heta_pos : 0 < etaSigned p t R := etaSigned_pos hp ht2 htp ht_cop R
  have heta_lt : etaSigned p t R < t := etaSigned_lt_t hp ht2 htp ht_cop R
  have hdiv_Qi : (l + Q + i) / (r : ℤ) = l / r + (if 0 < Q then 0 else -1) :=
    ediv_add_Q_add_offset hp hp2q hpqr hdl hQ (by omega) hi_hi
  have hlQi_lt : l + Q + i < (p : ℤ) * q * r :=
    lt_mul_of_le_phi_add hp hp2q hpqr (by rcases hQ with rfl | rfl <;> omega)
  have hylQ : yCoord p q r (l + Q) = yCoord p q r l := by
    rw [yCoord_add, yCoord_Q hQ, add_zero]
    exact leastResidue_of_nonneg_of_lt (yCoord_nonneg p hq0 r l) (yCoord_lt p hq0 r l)
  have hx_res : xCoord p q r (l + Q + i) = leastResidue (a - xPrime p q r Q + i) p := by
    rw [xCoord_add_offset hp hq_mod hrt_mod, xCoord_add, hxl]
    exact leastResidue_eq_of_modEq_of_eq (((leastResidue_modEq (a + xCoord p q r Q) p).add_right
      i).trans (Int.modEq_iff_dvd.2 ⟨-1, by rw [xPrime_def]; ring⟩))
  have hLin : (a - xPrime p q r Q + i) * (q : ℤ) +
      (yCoord p q r l - (vtaParam p q : ℤ) * i) * p = l / r - xPrime p q r Q * q + i * t := by
    linear_combination (by rw [← hxl, ← fWeight_def, hfl] :
      a * (q : ℤ) + yCoord p q r l * p = l / r) + i * hq_eq
  have hb_lt_pQ : b < (p : ℤ) + xPrime p q r Q - a := by rw [xPrime_def] at ha_lt; omega
  obtain ⟨hit_lo, hit_hi⟩ := abs_mul_t_le_sq hp htp (u := i) (by omega) hi_hi
  rw [chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hlQi_lt, hdiv_Qi]
  by_cases hib : i < b
  · have hy_Qi : yCoord p q r (l + Q + i) = yCoord p q r l - (vtaParam p q : ℤ) * i := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod, hylQ, hyl]
      have hbi_ge1 : 1 ≤ b - i := (by omega); have hbi_le : b - i ≤ xCoord p q r R - 1 := by omega
      refine leastResidue_of_nonneg_of_lt (by nlinarith only [hbi_ge1, hv_ge, heta_pos, htpz])
        (by nlinarith only [hbi_le, hv_ge, hpz, hyR_sum, hyR_bd.1, htz])
    by_cases hix'Q : xPrime p q r Q - a ≤ i
    · have hx_Qi : xCoord p q r (l + Q + i) = a - xPrime p q r Q + i := by
        rw [hx_res]; exact leastResidue_of_nonneg_of_lt (by omega) (by omega)
      rw [fWeight_def, hx_Qi, hy_Qi, hLin]
      exact ⟨fun _ ↦ Or.inl ⟨by omega, hib⟩,
        fun _ ↦ by split_ifs <;> nlinarith only [hit_hi, hx'Qq_ge, hp2qz, hpz]⟩
    · have hx_Qi : xCoord p q r (l + Q + i) = a - xPrime p q r Q + i + p := by
        rw [hx_res]; exact leastResidue_eq_of_sub_eq (-1) (by ring) (by omega) (by omega)
      rw [fWeight_def, hx_Qi, hy_Qi,
        show (a - xPrime p q r Q + i + (p : ℤ)) * q +
          (yCoord p q r l - (vtaParam p q : ℤ) * i) * p =
          l / r + xCoord p q r Q * q + i * t by
            linear_combination hLin - (q : ℤ) * xPrime_def p q r Q]
      exact ⟨fun hle ↦ by
          exfalso; split_ifs at hle <;> nlinarith only [hle, hit_lo, hxQq_ge, hp2qz, hpz],
        fun hor ↦ by omega⟩
  · have hbi : b ≤ i := not_lt.1 hib
    have hy_Qi : yCoord p q r (l + Q + i) = yCoord p q r l - (vtaParam p q : ℤ) * i + q := by
      rw [yCoord_add_offset hp htp hp2q hq_mod hrt_mod, hylQ, hyl]
      have hpbi : 2 ≤ (p : ℤ) + b - i := (by omega); have hbi_np : b - i ≤ 0 := by omega
      have hv_pos : (0 : ℤ) < vtaParam p q := by omega
      exact leastResidue_eq_of_sub_eq (-1) (by ring)
        (by nlinarith only [hq_eq, hv_ge, hpbi, heta_pos, hpz])
        (by nlinarith only [hbi_np, hv_pos, heta_lt])
    by_cases hipQ : (p : ℤ) + xPrime p q r Q - a ≤ i
    · have hx_Qi : xCoord p q r (l + Q + i) = a - xPrime p q r Q + i - p := by
        rw [hx_res]; rw [xPrime_def] at ha_lt
        exact leastResidue_eq_of_sub_eq 1 (by ring) (by omega) (by omega)
      rw [fWeight_def, hx_Qi, hy_Qi,
        show (a - xPrime p q r Q + i - (p : ℤ)) * q +
          (yCoord p q r l - (vtaParam p q : ℤ) * i + q) * p =
          l / r - xPrime p q r Q * q + i * t by linear_combination hLin]
      exact ⟨fun _ ↦ Or.inr ⟨hipQ, hi_hi⟩,
        fun _ ↦ by split_ifs <;> nlinarith only [hit_hi, hx'Qq_ge, hp2qz, hpz]⟩
    · have hx_Qi : xCoord p q r (l + Q + i) = a - xPrime p q r Q + i := by
        rw [hx_res]; exact leastResidue_of_nonneg_of_lt (by omega) (by omega)
      rw [fWeight_def, hx_Qi, hy_Qi,
        show (a - xPrime p q r Q + i) * (q : ℤ) +
          (yCoord p q r l - (vtaParam p q : ℤ) * i + q) * p =
          l / r + xCoord p q r Q * q + i * t by
            linear_combination hLin - (q : ℤ) * xPrime_def p q r Q]
      have hit_pos : 0 < i * (t : ℤ) := by nlinarith only [hb1, hbi, htz]
      exact ⟨fun hle ↦ by
          exfalso; split_ifs at hle <;> nlinarith only [hle, hit_pos, hxQq_ge, hp2qz],
        fun hor ↦ by omega⟩

/-- Super-range evaluation `(9.30)` on $\mathcal{R}_3(l + Q)$ when $a < x'_Q$
(`main.tex:1126-1128`, `1153-1160`): for $b - x_R < i < p$, $\chi(l + Q + i) = 1 \iff
x'_Q - a \le i < b$. -/
theorem chi_add_Q_add_eq_one_iff_case3_of_lt {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l i : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R) (ha_lt_Q : a < xPrime p q r Q)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hi_lo : b - xCoord p q r R < i) (hi_hi : i < p) :
    chi p q r (l + Q + i) = 1 ↔ xPrime p q r Q - a ≤ i ∧ i < b := by
  rw [chi_add_Q_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
    ha0 ha_lt hb_ge hb_lt hl_eq hi_lo hi_hi]; omega

private theorem shiftSum_eq_sum_offset_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l M : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R) (hb1 : 1 ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hM_lo : l + p + b - xCoord p q r R ≤ M) (hM_hi : M < l + p) :
    shiftSum p q r Q R M =
      ∑ i ∈ Finset.Ioc (M - l - p) (M - l),
        (chi p q r (l + i) - chi p q r (l + Q + i) + chi p q r (l + Q + R + i)) := by
  rw [shiftSum_def]
  refine Finset.sum_nbij' (fun n ↦ n - l) (fun i ↦ l + i)
    (fun n hn ↦ by rw [mem_subRange] at hn; rw [Finset.mem_Ioc]; omega)
    (fun i hi ↦ by rw [Finset.mem_Ioc] at hi; rw [mem_subRange]; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun n hn ↦ ?_
  rw [mem_subRange] at hn
  have hR0 := chi_add_R_add_eq_zero_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
    ha0 ha_lt hb1 hb_lt hl_eq (i := n - l) (by omega) (by omega)
  rw [show l + R + (n - l) = n + R by ring] at hR0
  rw [hR0, show l + (n - l) = n by ring, show l + Q + (n - l) = n + Q by ring,
    show l + Q + R + (n - l) = n + Q + R by ring]; ring

private theorem sum_ite_mem_Ioc {A B lo hi : ℤ} (hlo : A < lo) (hhi : hi ≤ B) :
    (∑ i ∈ Finset.Ioc A B, (if lo ≤ i ∧ i ≤ hi then (1 : ℤ) else 0)) = max 0 (hi - lo + 1) := by
  by_cases hle : lo ≤ hi
  · rw [Finset.sum_boole, show (Finset.Ioc A B).filter (fun i ↦ lo ≤ i ∧ i ≤ hi) = Finset.Icc lo hi
      by ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega,
      Int.card_Icc]; omega
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)]; omega

/-- Equation `(9.42)` (`main.tex:1192-1201`): under the assumptions of Lemma 13, $M_0 = l + p + b -
x_R$ maximizes $S(Q, R; M)$ over `(9.4)`. -/
theorem shiftSum_le_opt_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l M : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hM_lo : l + p + b - xCoord p q r R ≤ M) (hM_hi : M < l + p) :
    shiftSum p q r Q R M ≤ shiftSum p q r Q R (l + p + b - xCoord p q r R) := by
  let M₀ : ℤ := l + p + b - xCoord p q r R
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hx'Q_bd := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  rw [shiftSum_eq_sum_offset_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
      ha0 ha_lt hb1 hb_lt hl_eq hM_lo hM_hi,
    shiftSum_eq_sum_offset_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
      ha0 ha_lt hb1 hb_lt hl_eq (le_rfl : M₀ ≤ M₀) (by dsimp only [M₀]; omega)]
  let g : ℤ → ℤ := fun i ↦
    chi p q r (l + i) - chi p q r (l + Q + i) + chi p q r (l + Q + R + i)
  let K : ℤ := M - l; let K₀ : ℤ := M₀ - l
  change ∑ i ∈ Finset.Ioc (K - p) K, g i ≤ ∑ i ∈ Finset.Ioc (K₀ - p) K₀, g i
  rw [(Finset.Ioc_union_Ioc_eq_Ioc (b := K₀) (by dsimp only [K, K₀, M₀]; omega)
      (by dsimp only [K, K₀, M₀]; omega)).symm,
    (Finset.Ioc_union_Ioc_eq_Ioc (a := K₀ - p) (b := K - p) (c := K₀)
      (by dsimp only [K, K₀, M₀]; omega) (by dsimp only [K, K₀, M₀]; omega)).symm,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hleft_nn : 0 ≤ ∑ i ∈ Finset.Ioc (K₀ - p) (K - p), g i := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Ioc] at hi; dsimp only [g]
    have hQR_nn : 0 ≤ chi p q r (l + Q + R + i) := by
      rcases chi_zero_or_one p q r (l + Q + R + i) with h0 | h1 <;> omega
    have hle_Q : chi p q r (l + Q + i) ≤ chi p q r (l + i) := by
      rcases chi_zero_or_one p q r (l + Q + i) with h0 | h1
      · rcases chi_zero_or_one p q r (l + i) with h0' | h1' <;> omega
      · have hQ_iff := (chi_add_Q_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
          ha0 ha_lt hb_ge hb_lt hl_eq (by dsimp only [K₀, M₀] at hi; omega)
          (by dsimp only [K] at hi; omega)).1 h1
        have hi1 : chi p q r (l + i) = 1 := by
          rw [chi_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
            ha0 ha_lt hb1 hb_lt hl_eq (by dsimp only [K₀, M₀] at hi; omega)
            (by dsimp only [K] at hi; omega)]
          rw [xPrime_def] at ha_lt; dsimp only [K] at hi; omega
        omega
    omega
  have hright_np : ∑ i ∈ Finset.Ioc K₀ K, g i ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [Finset.mem_Ioc] at hi; dsimp only [g]
    have hi_lo : b - xCoord p q r R < i := by dsimp only [K₀, M₀] at hi; omega
    have hi_hi : i < p := by dsimp only [K] at hi; omega
    have hli0 : chi p q r (l + i) = 0 := by
      refine (chi_zero_or_one p q r (l + i)).resolve_right fun h1 ↦ ?_
      have h := (chi_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
        ha0 ha_lt hb1 hb_lt hl_eq hi_lo hi_hi).1 h1
      dsimp only [K₀, M₀] at hi; omega
    have hlQR0 : chi p q r (l + Q + R + i) = 0 := by
      refine (chi_zero_or_one p q r (l + Q + R + i)).resolve_right fun h1 ↦ ?_
      have h := (chi_add_QR_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
        ha0 ha_lt hb_ge hb_lt hl_eq hi_lo hi_hi).1 h1
      dsimp only [K₀, M₀] at hi; omega
    rcases chi_zero_or_one p q r (l + Q + i) with h0 | h1 <;> omega
  linarith only [hleft_nn, hright_np]

/-- Equation `(9.46)` (`main.tex:1202-1223`): exact evaluation of $S(Q, R; l + p + b - x_R)$. -/
theorem shiftSum_opt_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r) :
    shiftSum p q r Q R (l + p + b - xCoord p q r R) = min (xCoord p q r R - b) (a + 1) + 1 := by
  let M₀ : ℤ := l + p + b - xCoord p q r R
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hx'Q_bd := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_x'Q : xPrime p q r Q - a ≤ b := le_trans (le_max_right _ _) hb_ge
  rw [shiftSum_eq_sum_offset_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hR
    ha0 ha_lt hb1 hb_lt hl_eq (le_rfl : M₀ ≤ M₀) (by dsimp only [M₀]; omega)]
  let A : ℤ := b - xCoord p q r R; let B : ℤ := (p : ℤ) + b - xCoord p q r R
  rw [show Finset.Ioc (M₀ - l - p) (M₀ - l) = Finset.Ioc A B by
      congr 1 <;> dsimp only [M₀, A, B] <;> ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hchi_eq_ite : ∀ m : ℤ, ∀ P : Prop, [Decidable P] →
      (chi p q r m = 1 ↔ P) → chi p q r m = (if P then 1 else 0) := by
    intro m P _ hiff; rcases chi_zero_or_one p q r m with h0 | h1
    · rw [h0, ite_eq_right fun hP ↦ by have := hiff.2 hP; omega]
    · rw [h1, ite_eq_left (hiff.1 h1)]
  have hS1 : ∑ i ∈ Finset.Ioc A B, chi p q r (l + i) = min (xCoord p q r R - b) (a + 1) := by
    classical
    rw [Finset.sum_congr rfl fun i hi ↦ hchi_eq_ite (l + i) _ (chi_add_eq_one_iff_case3
        hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 ha_lt hb1 hb_lt hl_eq (Finset.mem_Ioc.1 hi).1
        (by have := (Finset.mem_Ioc.1 hi).2; dsimp only [B] at this; omega)),
      sum_ite_mem_Ioc (by omega) (by dsimp only [B]; omega)]; omega
  have hS3 : ∑ i ∈ Finset.Ioc A B, chi p q r (l + Q + R + i) = a + b - xPrime p q r Q + 1 := by
    classical
    rw [Finset.sum_congr rfl fun i hi ↦ hchi_eq_ite (l + Q + R + i) _
        (chi_add_QR_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt
          hb_ge hb_lt hl_eq (Finset.mem_Ioc.1 hi).1
          (by have := (Finset.mem_Ioc.1 hi).2; dsimp only [B] at this; omega)),
      sum_ite_mem_Ioc (by rw [xPrime_def] at ha_lt; omega) (by dsimp only [B]; omega)]; omega
  have hS2 : ∑ i ∈ Finset.Ioc A B, chi p q r (l + Q + i) = a + b - xPrime p q r Q := by
    classical
    have hb_lt_pQ : b < (p : ℤ) + xPrime p q r Q - a := by rw [xPrime_def] at ha_lt; omega
    have hcongr : ∑ i ∈ Finset.Ioc A B, chi p q r (l + Q + i) =
        ∑ i ∈ Finset.Ioc A B,
          ((if max (A + 1) (xPrime p q r Q - a) ≤ i ∧ i ≤ b - 1 then (1 : ℤ) else 0) +
            (if (p : ℤ) + xPrime p q r Q - a ≤ i ∧ i ≤ B then (1 : ℤ) else 0)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ioc] at hi
        rw [hchi_eq_ite (l + Q + i) _ (chi_add_Q_add_eq_one_iff_case3 hp ht2 htp hp2q hpqr
          hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt hl_eq hi.1 (by dsimp only [B] at hi; omega))]
        dsimp only [A, B] at hi ⊢; split_ifs <;> omega
    rw [hcongr, Finset.sum_add_distrib, sum_ite_mem_Ioc (by omega) (by dsimp only [B]; omega),
      sum_ite_mem_Ioc (by dsimp only [A]; omega) le_rfl]; dsimp only [A, B]; omega
  rw [hS1, hS2, hS3]; ring

/-- **Lemma 14**, equation `(9.18)` (`main.tex:1017-1020`, `1224`): under the assumptions of
Lemma 13, $S(Q, R; M) \le \min(x_R - b, a + 1) + 1$. -/
theorem shiftSum_le_of_case3 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b l M : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (ha_lt : a < xPrime p q r R)
    (hb_ge : max 1 (xPrime p q r Q - a) ≤ b) (hb_lt : b < xCoord p q r R)
    (hl_eq : l = a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r)
    (hM_lo : l + p + b - xCoord p q r R ≤ M) (hM_hi : M < l + p) :
    shiftSum p q r Q R M ≤ min (xCoord p q r R - b) (a + 1) + 1 :=
  (shiftSum_le_opt_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt hl_eq
    hM_lo hM_hi).trans_eq
    (shiftSum_opt_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt hl_eq)

/-- **Lemma 14**, equation `(9.19)` upper bound (`main.tex:1022-1024`, `1227-1239`): for every
$(Q, R; M) \in \mathcal{M}$ in Case 3 ($I_{M+Q+R}$ contains a multiple of $q$),
$S(Q, R; M) \le \min(x'_R + 1, x_R, x_Q)$. -/
theorem shiftSum_le_case3_bound {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M : ℤ} (hM : memM p q r Q R M)
    (hex : ∃ l' ∈ subRange p (M + Q + R), (q : ℤ) ∣ l') :
    shiftSum p q r Q R M ≤ min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q)) := by
  obtain ⟨hQ, hR, _, _, _⟩ := (memM_iff p q r Q R M).1 hM
  obtain ⟨_, l, _, a, b, _, _, hl_eq, _, ha0, ha_lt, hb_ge, hb_lt, hM_lo, hM_hi⟩ :=
    case3_exists_of_memM hp ht2 htp hp2q hpqr hq_mod hrt_mod hM hex
  refine (shiftSum_le_of_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
    ha0 ha_lt hb_ge hb_lt hl_eq hM_lo hM_hi).trans ?_
  simp only [xPrime_def] at ha_lt hb_ge ⊢; omega

/-- **Lemma 14**, equation `(9.19)` attainment (`main.tex:1227-1239`): whenever $x_Q > 1$ and
$x_R > 1$, there exists $(Q, R; M) \in \mathcal{M}$ in Case 3 attaining
$S(Q, R; M) = \min(x'_R + 1, x_R, x_Q)$. -/
theorem exists_memM_case3_eq_bound {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hxQ : 1 < xCoord p q r Q) (hxR : 1 < xCoord p q r R) :
    ∃ M l l' : ℤ, memM p q r Q R M ∧
      l ∈ subRange p M ∧ (r : ℤ) ∣ l ∧ chi p q r l = 1 ∧ chi p q r (l + R) = 0 ∧
      l' ∈ subRange p (M + Q + R) ∧ (q : ℤ) ∣ l' ∧ chi p q r l' = 1 ∧
      chi p q r (l' - Q) = 0 ∧
      shiftSum p q r Q R M = min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q)) := by
  have hx'R_bd := xPrime_R_bounds hp hq_mod hrt_mod hR
  let a : ℤ := xPrime p q r R - 1; let b : ℤ := max 1 (xCoord p q r R - xCoord p q r Q + 1)
  have ha0 : 0 ≤ a := by dsimp only [a]; omega
  have ha_lt : a < xPrime p q r R := by dsimp only [a]; omega
  have hb_ge : max 1 (xPrime p q r Q - a) ≤ b := by
    dsimp only [a, b]; simp only [xPrime_def]; omega
  have hb_lt : b < xCoord p q r R := by dsimp only [b]; omega
  let l : ℤ := a * q * r + ((vtaParam p q : ℤ) * b + etaSigned p t R - t) * p * r
  let l' : ℤ := l + Q + R + p + b - xCoord p q r R
  let M : ℤ := l + p + b - xCoord p q r R
  obtain ⟨hdl, hdl', hchi_l, hchi_l', hchi_LR, hchi_L', hl_mem, hl'_mem, _, _, hmemM⟩ :=
    case3_of_ab hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 ha_lt hb_ge hb_lt rfl rfl
      (le_rfl : M ≤ M) (by dsimp only [M]; omega)
  have hS := shiftSum_opt_case3 hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
    ha0 ha_lt hb_ge hb_lt (l := l) rfl
  exact ⟨M, l, l', hmemM, hl_mem, hdl, hchi_l, hchi_LR, hl'_mem, hdl', hchi_l', hchi_L',
    hS.trans (by dsimp only [a, b]; omega)⟩

/-- **Lemma 14**, equation `(9.19)` (`main.tex:1022-1024`): for fixed $Q \in \{q, -q\}$ and
$R \in \{r, -r\}$ with $x_Q > 1$ and $x_R > 1$, the maximum of $S(Q, R; M)$ over Case 3 equals
$\min(x'_R + 1, x_R, x_Q)$. -/
theorem case3_max {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hxQ : 1 < xCoord p q r Q) (hxR : 1 < xCoord p q r R) :
    IsGreatest
      {s : ℤ | ∃ M : ℤ, memM p q r Q R M ∧
        (∃ l' ∈ subRange p (M + Q + R), (q : ℤ) ∣ l') ∧
        shiftSum p q r Q R M = s}
      (min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q))) := by
  refine ⟨?_, fun s ⟨M, hM, hex, hEq⟩ ↦ hEq ▸ shiftSum_le_case3_bound hp ht2 htp hp2q hpqr
    hq_mod hrt_mod hM hex⟩
  obtain ⟨M, _, l', hmemM, _, _, _, _, hl'_mem, hdl', _, _, hS⟩ :=
    exists_memM_case3_eq_bound hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR hxQ hxR
  exact ⟨M, hmemM, ⟨l', hl'_mem, hdl'⟩, hS⟩

end Lemma14

end Papers.arxiv_2602_07727
