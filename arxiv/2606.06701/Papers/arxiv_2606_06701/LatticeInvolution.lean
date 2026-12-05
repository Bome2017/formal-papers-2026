module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Tim Huber, James
   McLaughlin, Dongxi Ye, "Vanishing Coefficients in Products of Quintuple Products",
   arXiv:2606.06701v1, https://arxiv.org/abs/2606.06701v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06701.LatticeQuadratic

/-!
# Cases 3–4 Lattice Involutions, Involution Cancellation, and Residue Dissection

This module completes the algebraic lattice core of Taylor Daniels, Tim Huber, James McLaughlin,
and Dongxi Ye, *Vanishing coefficients in products of quintuple products* (`arXiv:2606.06701`):

* Exact divisibility and involution verification `\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` for
  **Case 3** ($p \equiv 5 \pmod{12}$, $3 \mid (m - n)$, `\eqref{mainthmprf2case3}`) and
  **Case 4** ($p \equiv 5 \pmod{12}$, $3 \mid (m + n)$, `\eqref{mainthmprf2case4}`).
* Generic affine-involution identity (`affine_involutive_of_props`) and series-vanishing theorem
  (`restrictedLaurent_eq_zero_of_involution`, `\eqref{F2gsum}`).
* Residue-class lattice dissection (`G1_modEq_btau_iff_exists_subVec`,
  `coeff_fourfoldLaurent_ap_eq_coeff_restrictedLaurent`, `\eqref{vsubeq}`) and degenerate
  base-multiple vanishing (`quintLaurent_mul_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2606_06701

section Case3AndCase4

private lemma case34_shared_p_dvd {p b m n mBar nBar w : ℤ}
    (hp4 : p ≡ 1 [ZMOD 4]) (hp_sum : p = m ^ 2 + n ^ 2)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) :
    (p ∣ m ^ 2 * nBar - m * n * nBar + m + n) ∧
      (p ∣ m ^ 2 * nBar + m * n * nBar - m + n) ∧
      (p ∣ 2 * m * nBar * (m - n) * (m + n) + 4 * m * n + p) ∧
      (p ∣ m * nBar * (m - n) * (m + n) + 2 * m * n + 2 * p) ∧
      (p ∣ 2 * m * nBar * (m - n) * (m + n) + 4 * m * n - p) ∧
      (p ∣ m * nBar * (m - n) * (m + n) + 2 * m * n - 2 * p) ∧
      (p ∣ -m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) ∧
      (p ∣ w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m) ∧
      (p ∣ w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) + 3 * b * (m + n) + n * (n - m)) := by
  have hodd : Odd p := odd_of_mod_four_one hp4
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨km, hkm⟩ := Int.modEq_iff_dvd.mp hmBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-m * (m - n) * kn + 1, ?_⟩
    linear_combination -m * (m - n) * hkn - hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-m * (m + n) * kn + 1, ?_⟩
    linear_combination -m * (m + n) * hkn - hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-2 * m * (m - n) * (m + n) * kn + 2 * m + n, ?_⟩
    linear_combination -2 * m * (m - n) * (m + n) * hkn - 2 * m * hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-m * (m - n) * (m + n) * kn + m + 2 * n, ?_⟩
    linear_combination -m * (m - n) * (m + n) * hkn - m * hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-2 * m * (m - n) * (m + n) * kn + 2 * m - n, ?_⟩
    linear_combination -2 * m * (m - n) * (m + n) * hkn - 2 * m * hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨-m * (m - n) * (m + n) * kn + m - 2 * n, ?_⟩
    linear_combination -m * (m - n) * (m + n) * hkn - m * hp_sum
  · refine dvd_of_dvd_mul_of_modEq_one hnBar ⟨m * (m ^ 2 - n ^ 2) * kn - m, ?_⟩
    linear_combination m * (m ^ 2 - n ^ 2) * hkn + m * hp_sum
  · refine dvd_of_dvd_two_mul_of_odd hodd ?_
    refine dvd_of_dvd_mul_of_modEq_one hmBar ?_
    refine dvd_of_dvd_mul_of_modEq_one hnBar ?_
    rw [show n * (m * (2 * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m))) =
      2 * m * n * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m) by ring]
    exact ⟨-2 * w * (m + n) * (3 * b * m * mBar - m) * kn -
        (m + n) * (3 * b * m * mBar - m) * kw - 3 * b * (m + n) ^ 2 * km + (3 * b - m), by
      linear_combination -2 * w * (m + n) * (3 * b * m * mBar - m) * hkn -
        (m + n) * (3 * b * m * mBar - m) * hkw - 3 * b * (m + n) ^ 2 * hkm -
        (3 * b - m) * hp_sum⟩
  · refine dvd_of_dvd_two_mul_of_odd hodd ?_
    refine dvd_of_dvd_mul_of_modEq_one hmBar ?_
    refine dvd_of_dvd_mul_of_modEq_one hnBar ?_
    rw [show n * (m * (2 * (w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) +
        3 * b * (m + n) + n * (n - m)))) =
      2 * m * n * (w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) +
        3 * b * (m + n) + n * (n - m)) by ring]
    exact ⟨-2 * w * (m - n) ^ 2 * (3 * b * m * mBar - m) * kn -
        (m - n) ^ 2 * (3 * b * m * mBar - m) * kw -
        3 * b * (m + n) * (m - n) ^ 2 * km + 3 * b * (m + n) - m * (m - n), by
      linear_combination -2 * w * (m - n) ^ 2 * (3 * b * m * mBar - m) * hkn -
        (m - n) ^ 2 * (3 * b * m * mBar - m) * hkw -
        3 * b * (m + n) * (m - n) ^ 2 * hkm -
        (3 * b * (m + n) - m * (m - n)) * hp_sum⟩

/-- Exact divisibility of all fractional numerators in **Case 3** ($p \equiv 5 \pmod{12}$,
$3 \mid (m - n)$, $\tau = (1 - 3 b \bar{m}) w$). -/
theorem case3_integrality {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m - n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) :
    let Sminus := m ^ 2 * nBar - m * n * nBar + m + n
    let Splus := m ^ 2 * nBar + m * n * nBar - m + n
    let Wfac := w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m
    (3 * p ∣ 2 * m * nBar * (m - n) * (m + n) + 4 * m * n + p) ∧
      (3 * p ∣ -(m - n) * Splus) ∧
      (3 ∣ (m - n) * (m + n)) ∧
      (3 * p ∣ -2 * (m - n) * Sminus) ∧
      (3 * p ∣ (m - n) * Sminus) ∧
      (3 ∣ -(m - n) ^ 2) ∧
      (3 * p ∣ -2 * (m - n) * Splus) ∧
      (3 * p ∣ m * nBar * (m - n) * (m + n) + 2 * m * n + 2 * p) ∧
      (3 ∣ -(m - n) * (m + n)) ∧
      (p ^ 2 ∣ -2 * Sminus * Splus) ∧
      (p ^ 2 ∣ Sminus * Splus) ∧
      (p ∣ -m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) ∧
      (3 * p ∣ -(m - n) * Wfac) ∧
      (3 * p ∣ w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) + 3 * b * (m + n) + n * (n - m)) ∧
      (3 * p ∣ (m - n) * Wfac) ∧
      (p ^ 2 ∣ (m * nBar * (m - n) + m + n) * Wfac) := by
  intro Sminus Splus Wfac
  have hp4 : p ≡ 1 [ZMOD 4] :=
    (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])
  obtain ⟨hSm, hSp, h300, h322, _, _, h333, hW, hb31⟩ :=
    case34_shared_p_dvd (b := b) hp4 hp_sum hmBar hnBar hw
  obtain ⟨qd, hqd⟩ := hmn3
  have hm_eq : m = n + 3 * qd := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h333, ?_, ?_, ?_, ?_⟩
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ h300
    exact ⟨2 * m * nBar * qd * (m + n) + 3 * qd ^ 2 + 2 * m * n, by
      rw [hp_sum, hm_eq]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨-qd * Splus, by linear_combination -Splus * hqd⟩
      (hSp.mul_left _)
  · exact ⟨qd * (m + n), by linear_combination (m + n) * hqd⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12
      ⟨-2 * qd * Sminus, by linear_combination -2 * Sminus * hqd⟩ (hSm.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨qd * Sminus, by linear_combination Sminus * hqd⟩
      (hSm.mul_left _)
  · exact ⟨-3 * qd ^ 2, by
      rw [hqd]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12
      ⟨-2 * qd * Splus, by linear_combination -2 * Splus * hqd⟩ (hSp.mul_left _)
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ h322
    exact ⟨m * nBar * qd * (m + n) + 6 * qd ^ 2 + 2 * m * n, by
      rw [hp_sum, hm_eq]
      ring⟩
  · exact ⟨-qd * (m + n), by linear_combination -(m + n) * hqd⟩
  · rw [sq, mul_assoc]
    exact (mul_dvd_mul hSm hSp).mul_left (-2)
  · rw [sq]
    exact mul_dvd_mul hSm hSp
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨-qd * Wfac, by linear_combination -Wfac * hqd⟩
      (hW.mul_left _)
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ hb31
    exact ⟨w * nBar * 3 * qd ^ 2 * (3 * b * mBar - 1) + b * (m + n) - n * qd, by
      rw [hm_eq]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨qd * Wfac, by linear_combination Wfac * hqd⟩
      (hW.mul_left _)
  · rw [sq, show m * nBar * (m - n) + m + n = Sminus by ring]
    exact mul_dvd_mul hSm hW

/-- Exact divisibility of all fractional numerators in **Case 4** ($p \equiv 5 \pmod{12}$,
$3 \mid (m + n)$, $\tau = (1 - 3 b \bar{m}) w$). -/
theorem case4_integrality {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m + n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) :
    let Sminus := m ^ 2 * nBar - m * n * nBar + m + n
    let Splus := m ^ 2 * nBar + m * n * nBar - m + n
    let Wfac := w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m
    (3 * p ∣ 2 * m * nBar * (m - n) * (m + n) + 4 * m * n - p) ∧
      (3 * p ∣ -(m + n) * Sminus) ∧
      (3 ∣ (m - n) * (m + n)) ∧
      (3 * p ∣ 2 * (m + n) * Splus) ∧
      (3 * p ∣ -(m + n) * Splus) ∧
      (3 ∣ (m + n) ^ 2) ∧
      (3 * p ∣ -2 * (m + n) * Sminus) ∧
      (3 * p ∣ m * nBar * (m - n) * (m + n) + 2 * m * n - 2 * p) ∧
      (3 ∣ -(m - n) * (m + n)) ∧
      (p ^ 2 ∣ -2 * Sminus * Splus) ∧
      (p ^ 2 ∣ Sminus * Splus) ∧
      (p ∣ -m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) ∧
      (3 * p ∣ w * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) + n * (m + n)) ∧
      (3 * p ∣ -(m + n) * Wfac) ∧
      (3 * p ∣ w * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) -
        n * (m + n) + 3 * p) ∧
      (p ^ 2 ∣ (m * nBar * (m - n) + m + n) * Wfac) := by
  intro Sminus Splus Wfac
  have hp4 : p ≡ 1 [ZMOD 4] :=
    (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])
  obtain ⟨hSm, hSp, _, _, h400, h422, h333, hW, _⟩ :=
    case34_shared_p_dvd (b := b) hp4 hp_sum hmBar hnBar hw
  obtain ⟨qs, hqs⟩ := hmn3
  have hm_eq : m = -n + 3 * qs := by linarith
  have hb40_p : p ∣ w * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) +
      n * (m + n) := by
    rw [show w * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) + n * (m + n) =
      -(m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m) + (m ^ 2 + n ^ 2) by ring,
      ← hp_sum]
    exact dvd_add (hW.mul_left _) (dvd_refl p)
  have hb42_p : p ∣ w * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) -
      n * (m + n) + 3 * p := by
    rw [show w * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) -
        n * (m + n) + 3 * p =
      (m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m) +
        3 * p - (m ^ 2 + n ^ 2) by ring, ← hp_sum]
    exact dvd_sub (dvd_add (hW.mul_left _) (dvd_mul_left p 3)) (dvd_refl p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h333, ?_, ?_, ?_, ?_⟩
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ h400
    exact ⟨2 * m * nBar * (m - n) * qs - 3 * qs ^ 2 + 2 * m * n, by
      rw [hp_sum, hm_eq]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨-qs * Sminus, by linear_combination -Sminus * hqs⟩
      (hSm.mul_left _)
  · exact ⟨(m - n) * qs, by linear_combination (m - n) * hqs⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12
      ⟨2 * qs * Splus, by linear_combination 2 * Splus * hqs⟩ (hSp.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨-qs * Splus, by linear_combination -Splus * hqs⟩
      (hSp.mul_left _)
  · exact ⟨3 * qs ^ 2, by
      rw [hqs]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12
      ⟨-2 * qs * Sminus, by linear_combination -2 * Sminus * hqs⟩ (hSm.mul_left _)
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ h422
    exact ⟨m * nBar * (m - n) * qs - 6 * qs ^ 2 + 2 * m * n, by
      rw [hp_sum, hm_eq]
      ring⟩
  · exact ⟨-(m - n) * qs, by linear_combination -(m - n) * hqs⟩
  · rw [sq, mul_assoc]
    exact (mul_dvd_mul hSm hSp).mul_left (-2)
  · rw [sq]
    exact mul_dvd_mul hSm hSp
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ hb40_p
    exact ⟨w * nBar * (n - m) * qs * (3 * b * mBar - 1) + b * (m - n) + n * qs, by
      rw [hm_eq]
      ring⟩
  · exact dvd_three_mul_of_mod_twelve_five hp12 ⟨-qs * Wfac, by linear_combination -Wfac * hqs⟩
      (hW.mul_left _)
  · refine dvd_three_mul_of_mod_twelve_five hp12 ?_ hb42_p
    exact ⟨w * nBar * (m - n) * qs * (3 * b * mBar - 1) + b * (n - m) - n * qs + p, by
      rw [hm_eq]
      ring⟩
  · rw [sq, show m * nBar * (m - n) + m + n = Sminus by ring]
    exact mul_dvd_mul hSm hW

private noncomputable def A3_rat (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let mQ : ℚ := m
  let nQ : ℚ := n
  let nbQ : ℚ := nBar
  let pQ : ℚ := p
  let Sm := mQ ^ 2 * nbQ - mQ * nQ * nbQ + mQ + nQ
  let Sp := mQ ^ 2 * nbQ + mQ * nQ * nbQ - mQ + nQ
  Matrix.of
    ![ ![(2 * mQ * nbQ * (mQ - nQ) * (mQ + nQ) + 4 * mQ * nQ + pQ) / (3 * pQ), 0,
          (-(mQ - nQ) * Sp) / (3 * pQ), ((mQ - nQ) * (mQ + nQ)) / 3],
       ![(-2 * (mQ - nQ) * Sm) / (3 * pQ), -1,
          ((mQ - nQ) * Sm) / (3 * pQ), (-(mQ - nQ) ^ 2) / 3],
       ![(-2 * (mQ - nQ) * Sp) / (3 * pQ), 0,
          (mQ * nbQ * (mQ - nQ) * (mQ + nQ) + 2 * mQ * nQ + 2 * pQ) / (3 * pQ),
          (-(mQ - nQ) * (mQ + nQ)) / 3],
       ![(-2 * Sm * Sp) / pQ ^ 2, 0, (Sm * Sp) / pQ ^ 2,
          (-mQ * (mQ ^ 2 * nbQ - nQ ^ 2 * nbQ + 2 * nQ)) / pQ] ]

private noncomputable def A4_rat (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let mQ : ℚ := m
  let nQ : ℚ := n
  let nbQ : ℚ := nBar
  let pQ : ℚ := p
  let Sm := mQ ^ 2 * nbQ - mQ * nQ * nbQ + mQ + nQ
  let Sp := mQ ^ 2 * nbQ + mQ * nQ * nbQ - mQ + nQ
  Matrix.of
    ![ ![(2 * mQ * nbQ * (mQ - nQ) * (mQ + nQ) + 4 * mQ * nQ - pQ) / (3 * pQ), 0,
          (-(mQ + nQ) * Sm) / (3 * pQ), ((mQ - nQ) * (mQ + nQ)) / 3],
       ![(2 * (mQ + nQ) * Sp) / (3 * pQ), 1,
          (-(mQ + nQ) * Sp) / (3 * pQ), ((mQ + nQ) ^ 2) / 3],
       ![(-2 * (mQ + nQ) * Sm) / (3 * pQ), 0,
          (mQ * nbQ * (mQ - nQ) * (mQ + nQ) + 2 * mQ * nQ - 2 * pQ) / (3 * pQ),
          (-(mQ - nQ) * (mQ + nQ)) / 3],
       ![(-2 * Sm * Sp) / pQ ^ 2, 0, (Sm * Sp) / pQ ^ 2,
          (-mQ * (mQ ^ 2 * nbQ - nQ ^ 2 * nbQ + 2 * nQ)) / pQ] ]

private lemma hpQ_and_sum {p m n : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (p : ℚ) ≠ 0 ∧ (p : ℚ) = m ^ 2 + n ^ 2 := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  exact ⟨Int.cast_ne_zero.mpr hp_pos.ne', by exact_mod_cast hp_sum⟩

private lemma mulVec_transpose_eq_of_two_smul {AQ Q : Matrix (Fin 4) (Fin 4) ℚ}
    {bQ z : Fin 4 → ℚ}
    (hA2 : AQ ^ 2 - 1 = 0) (hb : (AQ + 1).mulVec bQ = 0)
    (hQ : AQ.transpose * Q * AQ = Q)
    (hsub : (AQ.transpose - 1).mulVec z = 2 • Q.mulVec bQ) :
    AQ.transpose.mulVec (2 • Q.mulVec bQ + z) = z := by
  have hAA : AQ * AQ = 1 := by
    rw [← sq]
    exact sub_eq_zero.mp hA2
  have hAb : AQ.mulVec bQ = -bQ := by
    have h1 : AQ.mulVec bQ + bQ = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hb
    exact eq_neg_of_add_eq_zero_left h1
  have hATQb : AQ.transpose.mulVec (Q.mulVec bQ) = -Q.mulVec bQ := by
    calc AQ.transpose.mulVec (Q.mulVec bQ)
        = (AQ.transpose * Q * 1).mulVec bQ := by rw [Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = (AQ.transpose * Q * (AQ * AQ)).mulVec bQ := by rw [hAA]
      _ = ((AQ.transpose * Q * AQ) * AQ).mulVec bQ := by simp only [Matrix.mul_assoc]
      _ = (Q * AQ).mulVec bQ := by rw [hQ]
      _ = Q.mulVec (AQ.mulVec bQ) := by rw [← Matrix.mulVec_mulVec]
      _ = -Q.mulVec bQ := by rw [hAb, Matrix.mulVec_neg]
  have hATz : AQ.transpose.mulVec z = 2 • Q.mulVec bQ + z := by
    have h1 : AQ.transpose.mulVec z - z = 2 • Q.mulVec bQ := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hsub
    exact sub_eq_iff_eq_add.mp h1
  rw [two_smul, Matrix.mulVec_add, Matrix.mulVec_add, hATQb, hATz, two_smul]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

private lemma A3_rat_sq_eq_one {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A3_rat p m n nBar) ^ 2 - 1 = 0 := by
  obtain ⟨hpQ, hp_sumQ⟩ := hpQ_and_sum hn_pos hp_sum
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A3_rat, sq, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hpQ]
    rw [hp_sumQ]
    ring

private lemma A3_rat_quadMat {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A3_rat p m n nBar).transpose * gQuadMat p m nBar * A3_rat p m n nBar =
      gQuadMat p m nBar := by
  obtain ⟨hpQ, hp_sumQ⟩ := hpQ_and_sum hn_pos hp_sum
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A3_rat, gQuadMat_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hpQ]
    rw [hp_sumQ]
    ring

private lemma A4_rat_sq_eq_one {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A4_rat p m n nBar) ^ 2 - 1 = 0 := by
  obtain ⟨hpQ, hp_sumQ⟩ := hpQ_and_sum hn_pos hp_sum
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A4_rat, sq, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hpQ]
    rw [hp_sumQ]
    ring

private lemma A4_rat_quadMat {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A4_rat p m n nBar).transpose * gQuadMat p m nBar * A4_rat p m n nBar =
      gQuadMat p m nBar := by
  obtain ⟨hpQ, hp_sumQ⟩ := hpQ_and_sum hn_pos hp_sum
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A4_rat, gQuadMat_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hpQ]
    rw [hp_sumQ]
    ring

private lemma case3_fExpr_mod2 {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m - n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) (x : Fin 4 → ℤ) :
    let A := A_case3 p m n nBar
    let bVec := b_case3 p b m n mBar nBar w
    let tau := (1 - 3 * b * mBar) * w
    fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2] := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12,
    hdb0, hdb1, hdb2, hdb3⟩ := case3_integrality (b := b) hp12 hp_sum hmn3 hmBar hnBar hw
  have hp4 : p ≡ 1 [ZMOD 4] :=
    (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])
  have hodd : Odd p := odd_of_mod_four_one hp4
  obtain ⟨hp2, hmn2⟩ := zmod2_add_eq_one_of_sq_add_sq_odd hp_sum hodd
  have h3p_2 : ((3 * p : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [zmod2_three, hp2, mul_one]
  have hp2_sq : ((p ^ 2 : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [hp2, one_pow]
  apply modEq_two_succ_of_zmod2_sub
  simp only [fExpr_def, F2_def, F1_def, subVec_zero, subVec_one, subVec_two, subVec_three,
    vSub_def, A_case3_def, b_case3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply]
  push_cast
  rw [zmod2_cast_ediv_of_dvd_of_odd hd1 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd2 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd3 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd4 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd5 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd6 zmod2_three,
    zmod2_cast_ediv_of_dvd_of_odd hd7 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd8 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd9 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd10 hp2_sq,
    zmod2_cast_ediv_of_dvd_of_odd hd11 hp2_sq, zmod2_cast_ediv_of_dvd_of_odd hd12 hp2,
    zmod2_cast_ediv_of_dvd_of_odd hdb0 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb1 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hdb2 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb3 hp2_sq]
  push_cast
  rw [hp2]
  generalize (m : ZMod 2) = m2 at hmn2 ⊢
  generalize (n : ZMod 2) = n2 at hmn2 ⊢
  generalize (mBar : ZMod 2) = mb2
  generalize (nBar : ZMod 2) = nb2
  generalize (w : ZMod 2) = w2
  generalize (b : ZMod 2) = b2
  generalize (x 0 : ZMod 2) = y0
  generalize (x 1 : ZMod 2) = y1
  generalize (x 2 : ZMod 2) = y2
  generalize (x 3 : ZMod 2) = y3
  have hn2 : n2 = 1 - m2 := by linear_combination hmn2
  subst hn2
  ring_nf
  rcases zmod2_cases m2 with rfl | rfl <;>
    rcases zmod2_cases mb2 with rfl | rfl <;>
    rcases zmod2_cases b2 with rfl | rfl <;>
    revert nb2 w2 y0 y1 y2 y3 <;>
    decide

private lemma case4_fExpr_mod2 {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m + n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) (x : Fin 4 → ℤ) :
    let A := A_case4 p m n nBar
    let bVec := b_case4 p b m n mBar nBar w
    let tau := (1 - 3 * b * mBar) * w
    fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2] := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12,
    hdb0, hdb1, hdb2, hdb3⟩ := case4_integrality (b := b) hp12 hp_sum hmn3 hmBar hnBar hw
  have hp4 : p ≡ 1 [ZMOD 4] :=
    (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])
  have hodd : Odd p := odd_of_mod_four_one hp4
  obtain ⟨hp2, hmn2⟩ := zmod2_add_eq_one_of_sq_add_sq_odd hp_sum hodd
  have h3p_2 : ((3 * p : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [zmod2_three, hp2, mul_one]
  have hp2_sq : ((p ^ 2 : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [hp2, one_pow]
  apply modEq_two_succ_of_zmod2_sub
  simp only [fExpr_def, F2_def, F1_def, subVec_zero, subVec_one, subVec_two, subVec_three,
    vSub_def, A_case4_def, b_case4_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply]
  push_cast
  rw [zmod2_cast_ediv_of_dvd_of_odd hd1 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd2 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd3 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd4 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd5 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd6 zmod2_three,
    zmod2_cast_ediv_of_dvd_of_odd hd7 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd8 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd9 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd10 hp2_sq,
    zmod2_cast_ediv_of_dvd_of_odd hd11 hp2_sq, zmod2_cast_ediv_of_dvd_of_odd hd12 hp2,
    zmod2_cast_ediv_of_dvd_of_odd hdb0 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb1 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hdb2 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb3 hp2_sq]
  push_cast
  rw [hp2]
  generalize (m : ZMod 2) = m2 at hmn2 ⊢
  generalize (n : ZMod 2) = n2 at hmn2 ⊢
  generalize (mBar : ZMod 2) = mb2
  generalize (nBar : ZMod 2) = nb2
  generalize (w : ZMod 2) = w2
  generalize (b : ZMod 2) = b2
  generalize (x 0 : ZMod 2) = y0
  generalize (x 1 : ZMod 2) = y1
  generalize (x 2 : ZMod 2) = y2
  generalize (x 3 : ZMod 2) = y3
  have hn2 : n2 = 1 - m2 := by linear_combination hmn2
  subst hn2
  ring_nf
  rcases zmod2_cases m2 with rfl | rfl <;>
    rcases zmod2_cases mb2 with rfl | rfl <;>
    rcases zmod2_cases b2 with rfl | rfl <;>
    revert nb2 w2 y0 y1 y2 y3 <;>
    decide

/-- **Case 3 Involution Theorem** (`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` and
`\eqref{mainthmprf2case3}`): for $p \equiv 5 \pmod{12}$ with $p = m^2 + n^2$, $3 \mid (m - n)$,
and $\tau = (1 - 3 b \bar{m}) w$, `A_case3` and `b_case3` satisfy all four involution axioms and
preserve `gQuadMat`. -/
theorem case3_involution_props {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m - n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) :
    let A := A_case3 p m n nBar
    let bVec := b_case3 p b m n mBar nBar w
    let tau := (1 - 3 * b * mBar) * w
    A ^ 2 - 1 = 0 ∧
      (A + 1).mulVec bVec = 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar * A.map (Int.cast : ℤ → ℚ) =
        gQuadMat p m nBar ∧
      (∀ x : Fin 4 → ℤ, gExpr p b m n nBar tau (A.mulVec x + bVec) = gExpr p b m n nBar tau x) ∧
      (∀ x : Fin 4 → ℤ,
        fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2]) := by
  have hp_pos : 0 < p := by nlinarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12,
    hdb0, hdb1, hdb2, hdb3⟩ := case3_integrality (b := b) hp12 hp_sum hmn3 hmBar hnBar hw
  have hAQ : (A_case3 p m n nBar).map (Int.cast : ℤ → ℚ) = A3_rat p m n nBar := by
    ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;>
      simp only [A_case3_def, A3_rat, Matrix.map_apply, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow,
        Int.cast_zero, Int.cast_one, Int.cast_ofNat,
        Int.cast_div_charZero hd1, Int.cast_div_charZero hd2, Int.cast_div_charZero hd3,
        Int.cast_div_charZero hd4, Int.cast_div_charZero hd5, Int.cast_div_charZero hd6,
        Int.cast_div_charZero hd7, Int.cast_div_charZero hd8, Int.cast_div_charZero hd9,
        Int.cast_div_charZero hd10, Int.cast_div_charZero hd11, Int.cast_div_charZero hd12]
  have hbQ : (fun i ↦ (b_case3 p b m n mBar nBar w i : ℚ)) =
      ![ (-((m : ℚ) - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         ((w : ℚ) * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) + 3 * b * (m + n) + n * (n - m)) /
           (3 * p),
         (((m : ℚ) - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         (((m : ℚ) * nBar * (m - n) + m + n) *
           (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / p ^ 2 ] := by
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · dsimp only [b_case3_def, vec4_zero]
      rw [Int.cast_div_charZero hdb0]
      push_cast
      rfl
    · dsimp only [b_case3_def, vec4_one]
      rw [Int.cast_div_charZero hdb1]
      push_cast
      rfl
    · dsimp only [b_case3_def, vec4_two]
      rw [Int.cast_div_charZero hdb2]
      push_cast
      rfl
    · dsimp only [b_case3_def, vec4_three]
      rw [Int.cast_div_charZero hdb3]
      push_cast
      rfl
  have hQuad3 :
      ((A_case3 p m n nBar).map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar *
        (A_case3 p m n nBar).map (Int.cast : ℤ → ℚ) = gQuadMat p m nBar := by
    rw [hAQ]
    exact A3_rat_quadMat hn_pos hp_sum
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨km, hkm⟩ := Int.modEq_iff_dvd.mp hmBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hnBarQ : (nBar : ℚ) = (1 - p * kn) / n := by
    have h1 : (n : ℚ) * nBar = 1 - p * kn := by
      have hint : n * nBar = 1 - p * kn := by linarith
      exact_mod_cast hint
    field_simp [hnQ]
    linarith
  have hmBarQ : (mBar : ℚ) = (1 - p * km) / m := by
    have h1 : (m : ℚ) * mBar = 1 - p * km := by
      have hint : m * mBar = 1 - p * km := by linarith
      exact_mod_cast hint
    field_simp [hmQ]
    linarith
  have hwQ : (w : ℚ) = (m + n - p * kw) / 2 := by
    have h1 : 2 * (w : ℚ) = m + n - p * kw := by
      have hint : 2 * w = m + n - p * kw := by linarith
      exact_mod_cast hint
    linarith
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hSmQ : (m : ℚ) ^ 2 * nBar - m * n * nBar + m + n = p * (nBar + (m + n) * kn) := by
    rw [hnBarQ]
    field_simp [hnQ]
    rw [hp_sumQ]
    ring
  have hSpQ : (m : ℚ) ^ 2 * nBar + m * n * nBar - m + n = p * (nBar + (n - m) * kn) := by
    rw [hnBarQ]
    field_simp [hnQ]
    rw [hp_sumQ]
    ring
  have hb3_rat :
      (A3_rat p m n nBar + 1).mulVec (fun i ↦ (b_case3 p b m n mBar nBar w i : ℚ)) = 0 := by
    rw [hbQ]
    dsimp only [A3_rat]
    rw [hSmQ, hSpQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three, Pi.zero_apply]
      rw [hnBarQ, hmBarQ, hwQ]
      field_simp [hmQ, hnQ, hpQ]
      rw [hp_sumQ]
      ring
  have hb3 : (A_case3 p m n nBar + 1).mulVec (b_case3 p b m n mBar nBar w) = 0 := by
    apply vec_cast_rat_injective
    dsimp only
    rw [vec_cast_add_one_mulVec, hAQ, hb3_rat]
    ext i
    simp
  refine ⟨?_, hb3, hQuad3, ?_, case3_fExpr_mod2 hp12 hp_sum hmn3 hmBar hnBar hw⟩
  · apply matrix_cast_rat_injective
    dsimp only
    rw [matrix_cast_sq_sub_one, hAQ, A3_rat_sq_eq_one hn_pos hp_sum]
    rfl
  · refine gExpr_eq_of_quadMat_invariance hp_ne hnBar _ _ hb3 hQuad3 ?_
    rw [hAQ]
    refine mulVec_transpose_eq_of_two_smul (A3_rat_sq_eq_one hn_pos hp_sum) hb3_rat
      (A3_rat_quadMat hn_pos hp_sum) ?_
    rw [hbQ]
    dsimp only [A3_rat]
    rw [hSmQ, hSpQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [gQuadMat_def, gLinVec_def, Matrix.mulVec, Matrix.sub_apply,
        Matrix.transpose_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        dotProduct, Fin.sum_univ_four, Pi.add_apply, two_smul, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three]
      push_cast
      rw [hnBarQ, hmBarQ, hwQ]
      field_simp [hmQ, hnQ, hpQ]
      rw [hp_sumQ]
      ring

/-- **Case 4 Involution Theorem** (`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` and
`\eqref{mainthmprf2case4}`): for $p \equiv 5 \pmod{12}$ with $p = m^2 + n^2$, $3 \mid (m + n)$,
and $\tau = (1 - 3 b \bar{m}) w$, `A_case4` and `b_case4` satisfy all four involution axioms and
preserve `gQuadMat`. -/
theorem case4_involution_props {p b m n mBar nBar w : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hmn3 : 3 ∣ m + n)
    (hmBar : m * mBar ≡ 1 [ZMOD p]) (hnBar : n * nBar ≡ 1 [ZMOD p])
    (hw : 2 * w ≡ m + n [ZMOD p]) :
    let A := A_case4 p m n nBar
    let bVec := b_case4 p b m n mBar nBar w
    let tau := (1 - 3 * b * mBar) * w
    A ^ 2 - 1 = 0 ∧
      (A + 1).mulVec bVec = 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar * A.map (Int.cast : ℤ → ℚ) =
        gQuadMat p m nBar ∧
      (∀ x : Fin 4 → ℤ, gExpr p b m n nBar tau (A.mulVec x + bVec) = gExpr p b m n nBar tau x) ∧
      (∀ x : Fin 4 → ℤ,
        fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2]) := by
  have hp_pos : 0 < p := by nlinarith
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12,
    hdb0, hdb1, hdb2, hdb3⟩ := case4_integrality (b := b) hp12 hp_sum hmn3 hmBar hnBar hw
  have hAQ : (A_case4 p m n nBar).map (Int.cast : ℤ → ℚ) = A4_rat p m n nBar := by
    ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;>
      simp only [A_case4_def, A4_rat, Matrix.map_apply, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow,
        Int.cast_zero, Int.cast_one, Int.cast_ofNat,
        Int.cast_div_charZero hd1, Int.cast_div_charZero hd2, Int.cast_div_charZero hd3,
        Int.cast_div_charZero hd4, Int.cast_div_charZero hd5, Int.cast_div_charZero hd6,
        Int.cast_div_charZero hd7, Int.cast_div_charZero hd8, Int.cast_div_charZero hd9,
        Int.cast_div_charZero hd10, Int.cast_div_charZero hd11, Int.cast_div_charZero hd12]
  have hbQ : (fun i ↦ (b_case4 p b m n mBar nBar w i : ℚ)) =
      ![ ((w : ℚ) * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) +
           n * (m + n)) / (3 * p),
         (-((m : ℚ) + n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         ((w : ℚ) * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) -
           n * (m + n) + 3 * p) / (3 * p),
         (((m : ℚ) * nBar * (m - n) + m + n) *
           (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / p ^ 2 ] := by
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · dsimp only [b_case4_def, vec4_zero]
      rw [Int.cast_div_charZero hdb0]
      push_cast
      rfl
    · dsimp only [b_case4_def, vec4_one]
      rw [Int.cast_div_charZero hdb1]
      push_cast
      rfl
    · dsimp only [b_case4_def, vec4_two]
      rw [Int.cast_div_charZero hdb2]
      push_cast
      rfl
    · dsimp only [b_case4_def, vec4_three]
      rw [Int.cast_div_charZero hdb3]
      push_cast
      rfl
  have hQuad4 :
      ((A_case4 p m n nBar).map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar *
        (A_case4 p m n nBar).map (Int.cast : ℤ → ℚ) = gQuadMat p m nBar := by
    rw [hAQ]
    exact A4_rat_quadMat hn_pos hp_sum
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨km, hkm⟩ := Int.modEq_iff_dvd.mp hmBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hnBarQ : (nBar : ℚ) = (1 - p * kn) / n := by
    have h1 : (n : ℚ) * nBar = 1 - p * kn := by
      have hint : n * nBar = 1 - p * kn := by linarith
      exact_mod_cast hint
    field_simp [hnQ]
    linarith
  have hmBarQ : (mBar : ℚ) = (1 - p * km) / m := by
    have h1 : (m : ℚ) * mBar = 1 - p * km := by
      have hint : m * mBar = 1 - p * km := by linarith
      exact_mod_cast hint
    field_simp [hmQ]
    linarith
  have hwQ : (w : ℚ) = (m + n - p * kw) / 2 := by
    have h1 : 2 * (w : ℚ) = m + n - p * kw := by
      have hint : 2 * w = m + n - p * kw := by linarith
      exact_mod_cast hint
    linarith
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hSmQ : (m : ℚ) ^ 2 * nBar - m * n * nBar + m + n = p * (nBar + (m + n) * kn) := by
    rw [hnBarQ]
    field_simp [hnQ]
    rw [hp_sumQ]
    ring
  have hSpQ : (m : ℚ) ^ 2 * nBar + m * n * nBar - m + n = p * (nBar + (n - m) * kn) := by
    rw [hnBarQ]
    field_simp [hnQ]
    rw [hp_sumQ]
    ring
  have hb4_rat :
      (A4_rat p m n nBar + 1).mulVec (fun i ↦ (b_case4 p b m n mBar nBar w i : ℚ)) = 0 := by
    rw [hbQ]
    dsimp only [A4_rat]
    rw [hSmQ, hSpQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three, Pi.zero_apply]
      rw [hnBarQ, hmBarQ, hwQ]
      field_simp [hmQ, hnQ, hpQ]
      rw [hp_sumQ]
      ring
  have hb4 : (A_case4 p m n nBar + 1).mulVec (b_case4 p b m n mBar nBar w) = 0 := by
    apply vec_cast_rat_injective
    dsimp only
    rw [vec_cast_add_one_mulVec, hAQ, hb4_rat]
    ext i
    simp
  refine ⟨?_, hb4, hQuad4, ?_, case4_fExpr_mod2 hp12 hp_sum hmn3 hmBar hnBar hw⟩
  · apply matrix_cast_rat_injective
    dsimp only
    rw [matrix_cast_sq_sub_one, hAQ, A4_rat_sq_eq_one hn_pos hp_sum]
    rfl
  · refine gExpr_eq_of_quadMat_invariance hp_ne hnBar _ _ hb4 hQuad4 ?_
    rw [hAQ]
    refine mulVec_transpose_eq_of_two_smul (A4_rat_sq_eq_one hn_pos hp_sum) hb4_rat
      (A4_rat_quadMat hn_pos hp_sum) ?_
    rw [hbQ]
    dsimp only [A4_rat]
    rw [hSmQ, hSpQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [gQuadMat_def, gLinVec_def, Matrix.mulVec, Matrix.sub_apply,
        Matrix.transpose_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        dotProduct, Fin.sum_univ_four, Pi.add_apply, two_smul, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three]
      push_cast
      rw [hnBarQ, hmBarQ, hwQ]
      field_simp [hmQ, hnQ, hpQ]
      rw [hp_sumQ]
      ring

end Case3AndCase4

section InvolutionAndDissection

/-- Affine involution identity $(\mathbf{x}')' = \mathbf{A}(\mathbf{A}\mathbf{x} + \mathbf{b}) +
\mathbf{b} = \mathbf{x}$ (`quintupleprodvanish642026matrixproof.tex:295`) from
`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops2}`. -/
theorem affine_involutive_of_props {A : Matrix (Fin 4) (Fin 4) ℤ} {bVec : Fin 4 → ℤ}
    (hA2 : A ^ 2 - 1 = 0) (hb : (A + 1).mulVec bVec = 0) :
    Function.Involutive (fun x : Fin 4 → ℤ ↦ A.mulVec x + bVec) := by
  intro x
  dsimp only
  have hA_eq : A * A = 1 := by
    rw [← sq]
    exact sub_eq_zero.mp hA2
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hA_eq, Matrix.one_mulVec, add_assoc]
  have hb' : A.mulVec bVec + bVec = 0 := by
    simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hb
  rw [hb', add_zero]

/-- Generic involution vanishing theorem for `\eqref{F2gsum}`: whenever $(\mathbf{A}, \mathbf{b})$
satisfies `\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}`, the formal Laurent series
`restrictedLaurent p b m n nBar tau` vanishes identically (`c_N = 0` for all $N \in \mathbb{Z}$). -/
theorem restrictedLaurent_eq_zero_of_involution {p b m n nBar tau : ℤ}
    (A : Matrix (Fin 4) (Fin 4) ℤ) (bVec : Fin 4 → ℤ)
    (hA2 : A ^ 2 - 1 = 0) (hb : (A + 1).mulVec bVec = 0)
    (hg : ∀ x : Fin 4 → ℤ, gExpr p b m n nBar tau (A.mulVec x + bVec) = gExpr p b m n nBar tau x)
    (hf : ∀ x : Fin 4 → ℤ,
      fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2]) :
    restrictedLaurent p b m n nBar tau = 0 := by
  have hinv := affine_involutive_of_props hA2 hb
  ext N
  rw [coeff_restrictedLaurent, HahnSeries.coeff_zero, restrictedRawCoeff_def]
  split_ifs with hp
  · set S := (gExpr_fiber_finite hp b m n nBar tau N).toFinset
    let T : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun x ↦ A.mulVec x + bVec
    have hsign : ∀ x : Fin 4 → ℤ,
        (Int.negOnePow (fExpr p m nBar tau (T x)) : ℤ) =
          -(Int.negOnePow (fExpr p m nBar tau x) : ℤ) := fun x ↦ by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hf x)
      have heq : fExpr p m nBar tau (T x) = fExpr p m nBar tau x + 1 - 2 * k := by linarith
      rw [heq, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_one,
        Int.negOnePow_even (2 * k) ⟨k, by ring⟩]
      push_cast
      ring
    have hbij :
        (∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau x) : ℤ)) =
          ∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau (T x)) : ℤ) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ T x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hx ⊢
        rw [hg x, hx]
      · intro x _ y _ hxy
        exact hinv.injective hxy
      · intro y hy
        refine ⟨T y, ?_, hinv y⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hy ⊢
        rw [hg y, hy]
      · intro x _
        rfl
    have hsum_eq :
        (∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau x) : ℤ)) =
          -(∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau x) : ℤ)) := by
      calc ∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau x) : ℤ)
          = ∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau (T x)) : ℤ) := hbij
        _ = ∑ x ∈ S, -(Int.negOnePow (fExpr p m nBar tau x) : ℤ) :=
            Finset.sum_congr rfl fun x _ ↦ hsign x
        _ = -(∑ x ∈ S, (Int.negOnePow (fExpr p m nBar tau x) : ℤ)) := Finset.sum_neg_distrib _
    omega
  · rfl

/-- Bijective residue characterization (`\eqref{vsubeq}`, lines 252–261): when
$n \bar{n} \equiv 1 \pmod p$ and $\gcd(b, p) = 1$, a lattice vector $\mathbf{z} \in \mathbb{Z}^4$
satisfies $G_1(\mathbf{z}) \equiv b \tau \pmod p$ if and only if $\mathbf{z}$ lies in the image of
`subVec p m nBar tau`. -/
theorem G1_modEq_btau_iff_exists_subVec {p b m n nBar tau : ℤ}
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hb_cop : IsCoprime b p)
    (z : Fin 4 → ℤ) :
    G1 p b m n z ≡ b * tau [ZMOD p] ↔ ∃ x : Fin 4 → ℤ, subVec p m nBar tau x = z := by
  constructor
  · intro hcong
    have hlin : p ∣ b * (m * z 2 + n * z 3 - 2 * m * z 0 - 2 * n * z 1 - tau) := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
      rw [G1_def] at hk
      refine ⟨-(z 2 * (z 2 - 1) / 2) - (z 3 * (z 3 - 1) / 2) - z 0 ^ 2 - z 1 ^ 2 - k, ?_⟩
      linear_combination -hk
    have hm_tau : p ∣ m * z 2 + n * z 3 - 2 * m * z 0 - 2 * n * z 1 - tau :=
      hb_cop.symm.dvd_of_dvd_mul_left hlin
    have hv_dvd : p ∣ z 3 - (2 * m * z 0 * nBar - m * z 2 * nBar + tau * nBar + 2 * z 1) := by
      obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
      obtain ⟨q, hq⟩ := hm_tau
      refine ⟨nBar * q + kn * (z 3 - 2 * z 1), ?_⟩
      linear_combination nBar * hq + (z 3 - 2 * z 1) * hkn
    obtain ⟨v', hv'⟩ := hv_dvd
    refine ⟨![z 0, z 1, z 2, v'], ?_⟩
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> simp [vSub_def]
    linarith
  · rintro ⟨x, rfl⟩
    rw [Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := dvd_G2_sub_btau (b := b) (m := m) (n := n) (tau := tau) hnBar x
    rw [G2_def] at hq
    exact ⟨-q, by linarith⟩

/-- Coefficient-level residue-class dissection of `fourfoldLaurent` into `restrictedLaurent`:
for $p > 0$, $n \bar{n} \equiv 1 \pmod p$, and $\gcd(b, p) = 1$,
`[q^{p N + b \tau}] fourfoldLaurent = [q^N] restrictedLaurent` for all $N \in \mathbb{Z}$. -/
theorem coeff_fourfoldLaurent_ap_eq_coeff_restrictedLaurent {p b m n nBar tau : ℤ}
    (hp : 0 < p) (hnBar : n * nBar ≡ 1 [ZMOD p]) (hb_cop : IsCoprime b p) (N : ℤ) :
    (fourfoldLaurent p b m n).coeff (p * N + b * tau) =
      (restrictedLaurent p b m n nBar tau).coeff N := by
  rw [coeff_fourfoldLaurent, coeff_restrictedLaurent]
  simp only [fourfoldRawCoeff_def, restrictedRawCoeff_def, hp, ↓reduceDIte]
  symm
  refine Finset.sum_bij (fun x _ ↦ subVec p m nBar tau x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hx ⊢
    rw [gExpr_def, G2_def] at hx
    obtain ⟨q, hq⟩ := dvd_G2_sub_btau (b := b) (m := m) (n := n) (tau := tau) hnBar x
    rw [G2_def] at hq
    have hqN : q = N := by
      rw [hq, Int.mul_ediv_cancel_left q hp.ne'] at hx
      exact hx
    rw [hqN] at hq
    linarith
  · intro x _ y _ hxy
    exact subVec_injective hp.ne' m nBar tau hxy
  · intro z hz
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hz
    have hcong : G1 p b m n z ≡ b * tau [ZMOD p] := by
      rw [hz, Int.modEq_iff_dvd]
      exact ⟨-N, by ring⟩
    obtain ⟨x, rfl⟩ := (G1_modEq_btau_iff_exists_subVec hnBar hb_cop z).mp hcong
    refine ⟨x, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred, gExpr_def, G2_def, hz]
    rw [show p * N + b * tau - b * tau = p * N by ring, Int.mul_ediv_cancel_left N hp.ne']
  · intro x _
    rfl

/-- Degenerate vanishing `quintLaurent (p * k) p = 0` when the first argument is an integer
multiple of the base exponent $p > 0$ (corresponding analytically to
$Q(q^{p k}, q^p) = 0$ since $(1; q^p)_\infty = 0$). -/
theorem quintLaurent_mul_eq_zero {p : ℤ} (hp : 0 < p) (k : ℤ) :
    quintLaurent (p * k) p = 0 := by
  ext t
  rw [coeff_quintLaurent, HahnSeries.coeff_zero]
  simp only [quintRawCoeff_def, hp, ↓reduceDIte]
  suffices hcard :
      (quintExp1_fiber_finite hp (p * k) t).toFinset.card =
        (quintExp2_fiber_finite hp (p * k) t).toFinset.card by
    omega
  refine Finset.card_bij (fun n _ ↦ -n - 2 * k) ?_ ?_ ?_
  · intro n hn
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hn ⊢
    rw [quintExp2_def, ← hn, quintExp1_def]
    have h1 := two_mul_pentagonal_int n
    have h2 := two_mul_pentagonal_int (-n - 2 * k)
    have h3 : (3 * (-n - 2 * k) - 1) * (-n - 2 * k) =
        (3 * n - 1) * n + 2 * (6 * k * n + 6 * k ^ 2 + k + n) := by ring
    have hdiv : (3 * (-n - 2 * k) - 1) * (-n - 2 * k) / 2 =
        (3 * n - 1) * n / 2 + (6 * k * n + 6 * k ^ 2 + k + n) := by omega
    rw [hdiv]
    ring
  · intro n₁ _ n₂ _ h12
    omega
  · intro m hm
    refine ⟨-m - 2 * k, ?_, by omega⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hm ⊢
    rw [quintExp1_def, ← hm, quintExp2_def]
    have h1 := two_mul_pentagonal_int m
    have h2 := two_mul_pentagonal_int (-m - 2 * k)
    have h3 : (3 * (-m - 2 * k) - 1) * (-m - 2 * k) =
        (3 * m - 1) * m + 2 * (6 * k * m + 6 * k ^ 2 + k + m) := by ring
    have hdiv : (3 * (-m - 2 * k) - 1) * (-m - 2 * k) / 2 =
        (3 * m - 1) * m / 2 + (6 * k * m + 6 * k ^ 2 + k + m) := by omega
    rw [hdiv]
    ring

end InvolutionAndDissection

end Papers.arxiv_2606_06701
