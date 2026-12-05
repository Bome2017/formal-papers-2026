module

/- Source paper attribution (adapted work):
Authors: Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti
Title: Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$
Source: arXiv:2602.23954 (2026-02-27), https://arxiv.org/abs/2602.23954
Copyright © 2026 Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Neither the original authors nor licensors endorse this work. -/
public import Papers.arxiv_2602_23954.Defs

/-!
# General Bounds for Off-Diagonal Rado Numbers (`arXiv:2602.23954v1`)

This module formalizes Case 3 of the main theorem of Rajat Adak, Yash Bakshi, L. Sunil Chandran,
and Saraswati Girish Nanoti, *Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$*:
for `c ≥ 1` and `q > 1` with `Even c ∨ Even q`, the two-color off-diagonal Rado number for
`x + y + c = z` (red, color `0`) and `x + q * y = z` (blue, color `1`) satisfies
`offDiagRado (c : ℤ) (q : ℤ) = ((q + 1) * (c + 2) + c + 1 : ℕ)`.

1. **Lower bound**: `Papers.arxiv_2602_23954.generalLowerColoring` avoids monochromatic
   solutions on `[1, (q + 1) * (c + 2) + c]` for all `q > 1`, yielding
   `Papers.arxiv_2602_23954.add_one_le_offDiagRado_of_one_lt_q`.
2. **Upper bound**: `Papers.arxiv_2602_23954.offDiagRado_le_of_one_lt_q` establishes the
   matching upper bound via modular forcing chains covering `1` blue (`Even (q * c)`), `1` red
   with `Even c`, `1` red with `c = 1` and `Even q`, and `1` red with `Odd c`, `3 ≤ c`, and
   `Even q`.
3. **Exact formula and `c = 0` separation**:
   `Papers.arxiv_2602_23954.offDiagRado_eq_of_one_lt_q` derives the exact formula, and
   `Papers.arxiv_2602_23954.offDiagRado_zero_three_ne_nine` exhibits a `2`-coloring on `[1, 10]`
   showing that the formula fails at `(c, q) = (0, 3)`.

## Main declarations

- `Papers.arxiv_2602_23954.generalLowerColoring`,
  `Papers.arxiv_2602_23954.generalLowerColoring_def`,
  `Papers.arxiv_2602_23954.generalLowerColoring_eq_one_iff`,
  `Papers.arxiv_2602_23954.generalLowerColoring_eq_zero_iff`,
  `Papers.arxiv_2602_23954.generalLowerColoring_of_mem`,
  `Papers.arxiv_2602_23954.generalLowerColoring_of_not_mem`:
  explicit `2`-coloring for the Case 3 lower bound and its evaluation API.
- `Papers.arxiv_2602_23954.avoidsRadoSystem_generalLowerColoring`,
  `Papers.arxiv_2602_23954.add_one_le_offDiagRado_of_one_lt_q`: avoidance on
  `[1, (q + 1) * (c + 2) + c]` and the general lower bound
  `(q + 1) * (c + 2) + c + 1 ≤ offDiagRado c q` for `1 < q`.
- `Papers.arxiv_2602_23954.offDiagRado_le_of_one_lt_q`,
  `Papers.arxiv_2602_23954.offDiagRado_eq_of_one_lt_q`:
  Case 3 upper bound and exact formula for `1 ≤ c`, `1 < q`, and `Even c ∨ Even q`.
- `Papers.arxiv_2602_23954.offDiagRado_zero_three_ne_nine`: separation witness at
  `(c, q) = (0, 3)` showing `10 < offDiagRado 0 3` and `offDiagRado 0 3 ≠ 9`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Case 3 Lower Bound (Claim 3.4, `main.tex:301–323`):
  `Papers.arxiv_2602_23954.generalLowerColoring`,
  `Papers.arxiv_2602_23954.avoidsRadoSystem_generalLowerColoring`,
  `Papers.arxiv_2602_23954.add_one_le_offDiagRado_of_one_lt_q`.
- Section 3, Case 3 Upper Bound (Claim 3.5, `main.tex:325–542`):
  `Papers.arxiv_2602_23954.offDiagRado_le_of_one_lt_q` and its private forcing-chain lemmas.
- Section 3, Case 3 conclusion and `c = 0` remark (`main.tex:544–547`):
  `Papers.arxiv_2602_23954.offDiagRado_eq_of_one_lt_q`,
  `Papers.arxiv_2602_23954.offDiagRado_zero_three_ne_nine`.
-/

public section

namespace Papers.arxiv_2602_23954

/-! ### 1. Case 3 Lower Bound -/

section LowerBound

/-- Two-coloring on `ℕ` assigning blue (`1`) on `[c + 2, q * (c + 2) + c + 1]` and red (`0`)
elsewhere. -/
def generalLowerColoring (c q n : ℕ) : Fin 2 :=
  if c + 2 ≤ n ∧ n ≤ q * (c + 2) + c + 1 then 1 else 0

/-- Definitional equality for `generalLowerColoring`. -/
lemma generalLowerColoring_def (c q n : ℕ) :
    generalLowerColoring c q n = if c + 2 ≤ n ∧ n ≤ q * (c + 2) + c + 1 then 1 else 0 := by
  rfl

/-- Characterization of blue (`1`) values of `generalLowerColoring`. -/
@[simp, grind =]
lemma generalLowerColoring_eq_one_iff {c q n : ℕ} :
    generalLowerColoring c q n = 1 ↔ c + 2 ≤ n ∧ n ≤ q * (c + 2) + c + 1 := by
  rw [generalLowerColoring_def]
  split_ifs <;> simp_all

/-- Characterization of red (`0`) values of `generalLowerColoring`. -/
@[simp, grind =]
lemma generalLowerColoring_eq_zero_iff {c q n : ℕ} :
    generalLowerColoring c q n = 0 ↔ n < c + 2 ∨ q * (c + 2) + c + 1 < n := by
  rw [generalLowerColoring_def]
  split_ifs <;> simp_all ; omega

/-- Evaluation of `generalLowerColoring` inside `[c + 2, q * (c + 2) + c + 1]`. -/
@[simp]
lemma generalLowerColoring_of_mem {c q n : ℕ}
    (h₁ : c + 2 ≤ n) (h₂ : n ≤ q * (c + 2) + c + 1) :
    generalLowerColoring c q n = 1 :=
  generalLowerColoring_eq_one_iff.mpr ⟨h₁, h₂⟩

/-- Evaluation of `generalLowerColoring` outside `[c + 2, q * (c + 2) + c + 1]`. -/
@[simp]
lemma generalLowerColoring_of_not_mem {c q n : ℕ}
    (h : n < c + 2 ∨ q * (c + 2) + c + 1 < n) :
    generalLowerColoring c q n = 0 :=
  generalLowerColoring_eq_zero_iff.mpr h

/-- For `1 < q`, `generalLowerColoring c q` avoids monochromatic solutions on
`[1, (q + 1) * (c + 2) + c]`. -/
theorem avoidsRadoSystem_generalLowerColoring {c q : ℕ} (hq : 1 < q) :
    AvoidsRadoSystem c q ((q + 1) * (c + 2) + c) (generalLowerColoring c q) := by
  rw [avoidsRadoSystem_iff_forall]
  refine ⟨fun x y z hx hy hz heq hcx hcy hcz ↦ ?_, fun x y z hx hy hyN hz heq hcx hcy hcz ↦ ?_⟩
  · rw [generalLowerColoring_eq_zero_iff] at hcx hcy hcz
    have h_sum_lt : 3 * c + 2 < (q + 1) * (c + 2) := by nlinarith
    rcases hcz with hz_lo | hz_hi
    · omega
    · rcases hcx with hx_lo | hx_hi <;> rcases hcy with hy_lo | hy_hi <;> nlinarith
  · rw [generalLowerColoring_eq_one_iff] at hcx hcy hcz
    nlinarith

/-- General lower bound for `1 < q`:
`(q + 1) * (c + 2) + c + 1 ≤ offDiagRado (c : ℤ) (q : ℤ)`. -/
theorem add_one_le_offDiagRado_of_one_lt_q {c q : ℕ} (hq : 1 < q) :
    (((q + 1) * (c + 2) + c + 1 : ℕ) : ℕ∞) ≤ offDiagRado (c : ℤ) (q : ℤ) :=
  coe_add_one_le_offDiagRado_of_avoids (avoidsRadoSystem_generalLowerColoring hq)

end LowerBound

/-! ### 2. Case 3 Upper Bound Forcing Chains -/

section UpperBound

private lemma general_upper_even_c_red_one {c q : ℕ} {χ : ℕ → Fin 2}
    (hc : 1 ≤ c) (hc_even : Even c) (hq : 1 < q)
    (hχ : AvoidsRadoSystem c q ((q + 1) * (c + 2) + c + 1) χ) (h1 : χ 1 = 0) : False := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hc_even
  have hk : 1 ≤ k := by omega
  have h_2k2 : χ (2 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) h1 h1
  have h_qc2 : χ ((q + 1) * (2 * k + 2)) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hq]) (by omega)
      (by ring) h_2k2 h_2k2
  have h_N : χ ((q + 1) * (2 * k + 2) + 2 * k + 1) = 1 :=
    hχ.force_blue_of_shift_z (by nlinarith only [hk, hq]) (by omega) (by omega) (by omega)
      h_qc2 h1
  have h_4k3 : χ (4 * k + 3) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) (by ring) h_2k2 h_N
  have h_qkq1 : χ (q * (k + 1) + 1) = 1 :=
    hχ.force_blue_of_shift_diag (by omega) (by omega) (by ring) h_qc2
  have h_q2k2_1 : χ (q * (2 * k + 2) + 1) = 1 :=
    hχ.force_blue_of_shift_x (by omega) (by omega) (by omega) (by ring) h1 h_qc2
  have h_k1 : χ (k + 1) = 0 :=
    hχ.force_red_of_dilate_y (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_qkq1 h_q2k2_1
  have h_4k2 : χ (4 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) h_k1 h_k1
  have h_q2k2_4k2 : χ (q * (2 * k + 2) + 4 * k + 2) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_4k2 h_2k2
  have h_q2k2_2k1 : χ (q * (2 * k + 2) + 2 * k + 1) = 1 :=
    hχ.force_blue_of_shift_x (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) h1 h_q2k2_4k2
  have h_2k1 : χ (2 * k + 1) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_2k2 h_q2k2_2k1
  have h_2 : χ 2 = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) h_2k1 h_4k3
  have h_2q2 : χ (2 * q + 2) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_2 h_2
  have h_2q4k2 : χ (2 * q + 4 * k + 2) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_4k2 h_2
  have h_2k : χ (2 * k) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hk, hq])
      (by omega) h_2q2 h_2q4k2
  have h_2qk2k : χ (2 * q * k + 2 * k) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hq])
      (by nlinarith only [hk, hq]) (by ring) h_2k h_2k
  exact hχ.no_red_triple (by omega) (by omega) (by nlinarith only [hk, hq])
    (by ring) h_2q2 h_2qk2k h_q2k2_4k2

private lemma general_upper_blue_one {c q : ℕ} {χ : ℕ → Fin 2}
    (hc : 1 ≤ c) (hq : 1 < q) (h_even : Even (q * c))
    (hχ : AvoidsRadoSystem c q ((q + 1) * (c + 2) + c + 1) χ) (h1 : χ 1 = 1) : False := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp h_even
  have hm1 : 1 ≤ m := by nlinarith only [hc, hq, hm]
  have h_q1 : χ (q + 1) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h1 h1
  have h_2qc2 : χ (2 * q + c + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_q1 h_q1
  have h_qc2 : χ (q + c + 2) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h1 h_2qc2
  have h_2q2c3 : χ (2 * q + 2 * c + 3) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_qc2 h_q1
  have h_3q2c3 : χ (3 * q + 2 * c + 3) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_2q2c3 h1
  have h_3qc2 : χ (3 * q + c + 2) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_2qc2 h1
  have h_2q1 : χ (2 * q + 1) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_q1 h_3qc2
  have h_2 : χ 2 = 0 :=
    hχ.force_red_of_dilate_y (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h1 h_2q1
  have h_c4 : χ (c + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_2 h_2
  have h_qc4 : χ (q + c + 4) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_c4 h1
  have h_3 : χ 3 = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_q1 h_qc4
  have h_3q3 : χ (3 * q + 3) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_3 h_3
  have h_c : χ c = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hc, hq])
      (by omega) h_3q3 h_3q2c3
  have h_qcc : χ (q * c + c) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_c h_c
  have h_m : χ m = 1 :=
    hχ.force_blue_of_shift_diag (by omega) (by nlinarith only [hc, hq])
      (by linarith only [hm]) h_qcc
  have h_mq : χ (m + q) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq, hm])
      (by nlinarith only [hc, hq, hm]) (by ring) h_m h1
  have h_qc2qc : χ (q * c + 2 * q + c) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by linarith only [hm]) h_mq h_mq
  have h_2qc : χ (2 * q + c) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_c h_qc2qc
  have h_q3 : χ (q + 3) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hc, hq])
      (by nlinarith only [hc, hq]) (by ring) h_3 h1
  exact hχ.no_red_triple (by omega) (by omega) (by nlinarith only [hc, hq])
    (by omega) h_q3 h_2qc h_3q2c3

private lemma general_upper_odd_c_even_q_red_one_of_c_eq_one {q : ℕ} {χ : ℕ → Fin 2}
    (hq : 1 < q) (hq_even : Even q)
    (hχ : AvoidsRadoSystem 1 q ((q + 1) * (1 + 2) + 1 + 1) χ) (h1 : χ 1 = 0) : False := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hq_even
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · have hq2 : q = 2 := by omega
    subst hq2
    have h_3 : χ 3 = 1 := hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h1 h1
    have h_9 : χ 9 = 0 :=
      hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) h_3 h_3
    have h_11 : χ 11 = 1 :=
      hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h1 h_9
    have h_4 : χ 4 = 1 := hχ.force_blue_of_shift_diag (by omega) (by omega) (by omega) h_9
    exact hχ.no_blue_triple (by omega) (by omega) (by omega) (by omega) (by omega) h_3 h_4 h_11
  · have hq4 : 4 ≤ q := by omega
    have h_3 : χ 3 = 1 :=
      hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h1 h1
    have h_3q3 : χ (3 * q + 3) = 0 :=
      hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by ring) h_3 h_3
    have h_3q5 : χ (3 * q + 5) = 1 :=
      hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h1 h_3q3
    have h_5 : χ 5 = 0 :=
      hχ.force_red_of_dilate_x (by omega) (by omega) (by omega) (by omega) (by ring) h_3 h_3q5
    have h_2 : χ 2 = 1 :=
      hχ.force_blue_of_shift_diag (by omega) (by omega) (by omega) h_5
    have h_2q3 : χ (2 * q + 3) = 0 :=
      hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by ring) h_3 h_2
    have h_3qm3 : χ (3 * q - 3) = 1 :=
      hχ.force_blue_of_shift_y (by omega) (by omega) (by omega) (by omega) h_5 h_3q3
    have h_qm3 : χ (q - 3) = 0 :=
      hχ.force_red_of_dilate_x (by omega) (by omega) (by omega) (by omega) (by omega) h_2 h_3qm3
    have h_q5 : χ (q + 5) = 0 :=
      hχ.force_red_of_dilate_x (by omega) (by omega) (by omega) (by omega) (by ring) h_2 h_3q5
    exact hχ.no_red_triple (by omega) (by omega) (by omega) (by omega) h_qm3 h_q5 h_2q3

private lemma general_upper_odd_c_even_q_red_one_of_three_le_c {c q : ℕ} {χ : ℕ → Fin 2}
    (hc : 3 ≤ c) (hc_odd : Odd c) (hq : 1 < q) (hq_even : Even q)
    (hχ : AvoidsRadoSystem c q ((q + 1) * (c + 2) + c + 1) χ) (h1 : χ 1 = 0) : False := by
  obtain ⟨k, rfl⟩ := hc_odd
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hq_even
  have hk : 1 ≤ k := by omega
  have hm : 1 ≤ m := by omega
  have h_2k3 : χ (2 * k + 3) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h1
  have h_prod : χ ((2 * m + 1) * (2 * k + 3)) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm]) (by linarith)
      (by ring) h_2k3 h_2k3
  have h_N : χ ((2 * m + 1) * (2 * k + 1 + 2) + (2 * k + 1) + 1) = 1 :=
    hχ.force_blue_of_shift_z (by nlinarith only [hk, hm]) (by omega) (by omega) (by ring)
      h_prod h1
  have h_4k5 : χ (4 * k + 5) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) (by ring) h_2k3 h_N
  have h_k2 : χ (k + 2) = 1 :=
    hχ.force_blue_of_shift_diag (by omega) (by nlinarith only [hk, hm]) (by omega) h_4k5
  have h_4mk6m1 : χ (4 * m * k + 6 * m + 1) = 1 :=
    hχ.force_blue_of_shift_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by ring) h1 h_prod
  have h_2mk2m1 : χ (2 * m * k + 2 * m + 1) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_k2 h_4mk6m1
  have h_2mk2m2k3 : χ (2 * m * k + 2 * m + 2 * k + 3) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_2mk2m1 h1
  have h_k1 : χ (k + 1) = 0 :=
    hχ.force_red_of_dilate_y (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_2k3 h_2mk2m2k3
  have h_k3 : χ (k + 3) = 1 :=
    hχ.force_blue_of_shift_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_k1 h_4k5
  have h_4k3 : χ (4 * k + 3) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_k1 h_k1
  have h_2mk6m4k3 : χ (2 * m * k + 6 * m + 4 * k + 3) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_4k3 h_k3
  have h_2mk6m2k1 : χ (2 * m * k + 6 * m + 2 * k + 1) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_2mk6m4k3
  have h_2k1 : χ (2 * k + 1) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_k3 h_2mk6m2k1
  have h_3 : χ 3 = 1 :=
    hχ.force_blue_of_shift_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_2k1 h_4k5
  have h_2mk6m3 : χ (2 * m * k + 6 * m + 3) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_3 h_k3
  have h_2mk6m2k5 : χ (2 * m * k + 6 * m + 2 * k + 5) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_2mk6m3
  have h_2k5 : χ (2 * k + 5) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_k3 h_2mk6m2k5
  have h_2 : χ 2 = 1 :=
    hχ.force_blue_of_shift_diag (by omega) (by nlinarith only [hk, hm]) (by omega) h_2k5
  have h_2mk6m2 : χ (2 * m * k + 6 * m + 2) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_2 h_k3
  have h_2mk6m2k4 : χ (2 * m * k + 6 * m + 2 * k + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_2mk6m2
  have h_2k4 : χ (2 * k + 4) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_k3 h_2mk6m2k4
  have h_4k6 : χ (4 * k + 6) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_2k4
  have h_4m4k6 : χ (4 * m + 4 * k + 6) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_4k6 h_2
  have h_4m : χ (4 * m) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_2k5 h_4m4k6
  have h_8m : χ (8 * m) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_4m h_2
  have h_8m2k2 : χ (8 * m + 2 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_8m h1
  have h_2m2k2 : χ (2 * m + 2 * k + 2) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_3 h_8m2k2
  have h_2m : χ (2 * m) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_2m2k2
  have h_6m : χ (6 * m) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_2m h_2
  have h_6m2k2 : χ (6 * m + 2 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h_6m h1
  have h_2k2 : χ (2 * k + 2) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_3 h_6m2k2
  have h_4m2k2 : χ (4 * m + 2 * k + 2) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_2 h_8m2k2
  have h_4m4k4 : χ (4 * m + 4 * k + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by nlinarith only [hk, hm])
      (by omega) h1 h_4m2k2
  have h_4k4 : χ (4 * k + 4) = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by nlinarith only [hk, hm])
      (by nlinarith only [hk, hm]) (by ring) h_2 h_4m4k4
  exact hχ.no_red_triple (by omega) (by omega) (by nlinarith only [hk, hm])
    (by omega) h1 h_2k2 h_4k4

/-- General upper bound: for `1 ≤ c`, `1 < q`, and `Even c ∨ Even q`,
`offDiagRado (c : ℤ) (q : ℤ) ≤ (q + 1) * (c + 2) + c + 1`. -/
theorem offDiagRado_le_of_one_lt_q {c q : ℕ} (hc : 1 ≤ c) (hq : 1 < q)
    (h_even : Even c ∨ Even q) :
    offDiagRado (c : ℤ) (q : ℤ) ≤ (((q + 1) * (c + 2) + c + 1 : ℕ) : ℕ∞) := by
  refine offDiagRado_le_coe_of_contradiction (Nat.succ_pos _) fun χ hχ ↦ ?_
  have h1 : χ 1 = 0 ∨ χ 1 = 1 := by
    by_cases h0 : χ 1 = 0
    · exact Or.inl h0
    · exact Or.inr (Fin.eq_one_of_ne_zero _ h0)
  rcases h1 with hred | hblue
  · rcases Nat.even_or_odd c with hc_even | hc_odd
    · exact general_upper_even_c_red_one hc hc_even hq hχ hred
    · have hq_even : Even q := h_even.resolve_left (Nat.not_even_iff_odd.mpr hc_odd)
      by_cases hc1 : c = 1
      · subst hc1
        exact general_upper_odd_c_even_q_red_one_of_c_eq_one hq hq_even hχ hred
      · have hc3 : 3 ≤ c := by
          rcases hc_odd with ⟨k, rfl⟩
          omega
        exact general_upper_odd_c_even_q_red_one_of_three_le_c hc3 hc_odd hq hq_even hχ hred
  · exact general_upper_blue_one hc hq
      (h_even.elim (fun hc_e ↦ hc_e.mul_left q) (fun hq_e ↦ hq_e.mul_right c)) hχ hblue

end UpperBound

/-! ### 3. Case 3 Exact Formula and Separation Remark -/

section ExactFormula

/-- Exact general formula: for `1 ≤ c`, `1 < q`, and `Even c ∨ Even q`,
`offDiagRado (c : ℤ) (q : ℤ) = (q + 1) * (c + 2) + c + 1`. -/
theorem offDiagRado_eq_of_one_lt_q {c q : ℕ} (hc : 1 ≤ c) (hq : 1 < q)
    (h_even : Even c ∨ Even q) :
    offDiagRado (c : ℤ) (q : ℤ) = (((q + 1) * (c + 2) + c + 1 : ℕ) : ℕ∞) :=
  le_antisymm (offDiagRado_le_of_one_lt_q hc hq h_even) (add_one_le_offDiagRado_of_one_lt_q hq)

/-- Boundary separation at `c = 0` and `q = 3`: `10 < offDiagRado 0 3` and therefore
`offDiagRado 0 3 ≠ (3 + 1) * (0 + 2) + 0 + 1`. -/
theorem offDiagRado_zero_three_ne_nine :
    ((10 : ℕ) : ℕ∞) < offDiagRado 0 3 ∧
      offDiagRado 0 3 ≠ (((3 + 1) * (0 + 2) + 0 + 1 : ℕ) : ℕ∞) := by
  let χ : ℕ → Fin 2 := fun n ↦ if n = 1 ∨ n = 3 ∨ n = 8 ∨ n = 10 then 0 else 1
  have h_avoids : AvoidsRadoSystem 0 3 10 χ := by
    rw [avoidsRadoSystem_iff_forall]
    refine ⟨fun x y z hx hy hz heq hcx hcy hcz ↦ ?_, fun x y z hx hy hyN hz heq hcx hcy hcz ↦ ?_⟩
    · have h_red {w : ℕ} (hcw : χ w = 0) : w = 1 ∨ w = 3 ∨ w = 8 ∨ w = 10 := by
        by_contra h
        simp [χ, h] at hcw
      have h0 := h_red hcx
      have h1 := h_red hcy
      have h2 := h_red hcz
      omega
    · have hy_ne1 : y ≠ 1 := fun h ↦ by simp [χ, h] at hcy
      have hy_ne3 : y ≠ 3 := fun h ↦ by simp [χ, h] at hcy
      have hx_ne1 : x ≠ 1 := fun h ↦ by simp [χ, h] at hcx
      have hx_ne3 : x ≠ 3 := fun h ↦ by simp [χ, h] at hcx
      have hz_ne8 : z ≠ 8 := fun h ↦ by simp [χ, h] at hcz
      have hz_ne10 : z ≠ 10 := fun h ↦ by simp [χ, h] at hcz
      omega
  have h_gt : ((10 : ℕ) : ℕ∞) < offDiagRado 0 3 := lt_offDiagRado_of_avoids h_avoids
  refine ⟨h_gt, ne_of_gt ?_⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (by decide)) h_gt

end ExactFormula

end Papers.arxiv_2602_23954
