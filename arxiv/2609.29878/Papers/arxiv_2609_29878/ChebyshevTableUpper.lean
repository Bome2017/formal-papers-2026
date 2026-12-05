module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2609_29878.ChebyshevTable
import Papers.arxiv_2609_29878.ChebyshevTableCore
import Papers.arxiv_2609_29878.ChebyshevTableP2
import Papers.arxiv_2609_29878.ChebyshevTableP3
import Papers.arxiv_2609_29878.ChebyshevTableP4
import Papers.arxiv_2609_29878.ChebyshevTableP5
import Papers.arxiv_2609_29878.ChebyshevTableP6
import Papers.arxiv_2609_29878.ChebyshevTableP7
import Papers.arxiv_2609_29878.ChebyshevTableP8

/-!
# Certified Upper Bound for Chebyshev $\psi(x)$ on $[2, 458752)$ (`arXiv:2609.29878`)

Combines the eight finite-range segment certificates `seg1_ok`..`seg8_ok` with the
rational-interval soundness theorem `checkSeg_sound` from `ChebyshevTableCore` to establish
$$\psi(x) < \min\{1.03883\,x,\; 1.01624\,x + 1.42620\sqrt{x}\}$$
for all real $x \in [2, 458752)$, discharging the finite-range portion of the explicit Chebyshev
upper bound (`\label{ub:lem:lcm}`) in Guoqing Wang,
*Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`).

## Main declarations

- `Papers.«arxiv-2609.29878».psi_lt_min_rosser_schoenfeld_of_lt_bound`

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 6 (`\label{ub:lem:lcm}`, lines 1362–1376): finite-range verification on $[2, e^{13})$.
-/

public section

namespace Papers.arxiv_2609_29878

/-- Finite-range Rosser--Schoenfeld Chebyshev $\psi(x)$ inequality on $[2, 458752)$
(`\label{ub:lem:lcm}`). -/
theorem psi_lt_min_rosser_schoenfeld_of_lt_bound {x : ℝ} (hx_lo : (2 : ℝ) ≤ x)
    (hx_hi : x < (458752 : ℝ)) :
    Chebyshev.psi x <
      min (1.03883 * x) (1.01624 * x + 1.42620 * Real.sqrt x) := by
  have hpre0 : Chebyshev.psi ((2 - 1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) / 1000000000 := by
    have hpsi1 : Chebyshev.psi ((2 - 1 : ℕ) : ℝ) = 0 :=
      Chebyshev.psi_eq_zero_of_lt_two (by norm_num)
    rw [hpsi1]
    norm_num
  rcases seg1_ok with ⟨tbl1, htbl1⟩
  obtain ⟨hk1, hpre1, hb1⟩ :=
    checkSeg_sound tbl1 2 0 56320 56846159863542 (by omega) hpre0 htbl1
  rcases seg2_ok with ⟨tbl2, htbl2⟩
  obtain ⟨hk2, hpre2, hb2⟩ :=
    checkSeg_sound tbl2 56320 56846159863542 113920 114892290881883 hk1 hpre1 htbl2
  rcases seg3_ok with ⟨tbl3, htbl3⟩
  obtain ⟨hk3, hpre3, hb3⟩ :=
    checkSeg_sound tbl3 113920 114892290881883 171264 172619904326327 hk2 hpre2 htbl3
  rcases seg4_ok with ⟨tbl4, htbl4⟩
  obtain ⟨hk4, hpre4, hb4⟩ :=
    checkSeg_sound tbl4 171264 172619904326327 228864 230925424324190 hk3 hpre3 htbl4
  rcases seg5_ok with ⟨tbl5, htbl5⟩
  obtain ⟨hk5, hpre5, hb5⟩ :=
    checkSeg_sound tbl5 228864 230925424324190 286208 288932256124954 hk4 hpre4 htbl5
  rcases seg6_ok with ⟨tbl6, htbl6⟩
  obtain ⟨hk6, hpre6, hb6⟩ :=
    checkSeg_sound tbl6 286208 288932256124954 343808 346711078708133 hk5 hpre5 htbl6
  rcases seg7_ok with ⟨tbl7, htbl7⟩
  obtain ⟨hk7, hpre7, hb7⟩ :=
    checkSeg_sound tbl7 343808 346711078708133 401152 404269579957990 hk6 hpre6 htbl7
  rcases seg8_ok with ⟨tbl8, htbl8⟩
  obtain ⟨_, _, hb8⟩ :=
    checkSeg_sound tbl8 401152 404269579957990 458752 462405987820188 hk7 hpre7 htbl8
  by_cases hx1 : x < (56320 : ℝ)
  · exact hb1 hx_lo hx1
  · push Not at hx1
    by_cases hx2 : x < (113920 : ℝ)
    · exact hb2 hx1 hx2
    · push Not at hx2
      by_cases hx3 : x < (171264 : ℝ)
      · exact hb3 hx2 hx3
      · push Not at hx3
        by_cases hx4 : x < (228864 : ℝ)
        · exact hb4 hx3 hx4
        · push Not at hx4
          by_cases hx5 : x < (286208 : ℝ)
          · exact hb5 hx4 hx5
          · push Not at hx5
            by_cases hx6 : x < (343808 : ℝ)
            · exact hb6 hx5 hx6
            · push Not at hx6
              by_cases hx7 : x < (401152 : ℝ)
              · exact hb7 hx6 hx7
              · push Not at hx7
                exact hb8 hx7 hx_hi

end Papers.arxiv_2609_29878

end
