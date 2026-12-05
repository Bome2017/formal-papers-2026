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

public import Papers.arxiv_2602_07727.Theorem4
public import Papers.arxiv_2602_07727.CasesOneTwo
public import Papers.arxiv_2602_07727.CaseThree

import Mathlib.Tactic.Zify

/-!
# Completion of Theorem 3 and Example 1 (Section 2 & Section 5.5)

This module formalizes Section 5.5 (*Completion*), **Theorem 3** (`main.tex:166-190`), and
**Example 1** ($\Phi_{105}$, `main.tex:192-206`) of Gennady Bachman's *On Heights and Diameters
of Ternary Cyclotomic and Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`).

## Main declarations

- `shiftSum_max_eq`, `shiftSum_max_neg_neg`: equations `(10.1)` and `(10.2)` (`main.tex:1244-1262`)
  evaluating $\max_{(Q,R;M) \in \mathcal{M}} S(Q, R; M)$ for every sign pair $(Q, R)$ when
  $t \ge 2$ and $r > pq$.
- `theorem3_neg_coeffSet`, `theorem3_part_i`, `theorem3_part_ii`, `theorem3_part_iii`,
  `theorem3_part_iv`, `theorem3`: **Theorem 3** (`main.tex:166-190`, equations `(5)-(8)` and
  Parts `(i)-(iv)`), proving $\mathcal{A}_{T'} = -\mathcal{A}_T$ and evaluating $A^-(T)$,
  $A^+(T)$, $A(T)$, and $D(T)$ under hypotheses `(6)` and `(7)`.
- `example1_phi105`, `example1_Q358`: **Example 1** (`main.tex:192-206`), verifying
  $\mathcal{A}_{\{3,5,7\}} = \{-2, -1, 0, 1\}$ for $\Phi_{105}$ directly and connecting it to
  $Q_{\{3,5,8\}}$ ($\mathcal{A}_{\{3,5,8\}} = \{-1, 0, 1, 2\}$) via Lemma 4 `(4.12)`.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 2 (`main.tex:152-206`): conditions `(6)-(7)`, Theorem 3 `(8)` and `(i)-(iv)`, Example 1.
  - Section 5.5 (`main.tex:1242-1276`): equations `(10.1)-(10.3)` completing Theorem 3.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section CompletionSection55

private theorem xPrime_eq_xCoord_neg_Q {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    xPrime p q r Q = xCoord p q r (-Q) := by
  rcases hQ with rfl | rfl
  · rw [xPrime_q hp htp hq_mod hrt_mod, xCoord_neg_q hp htp hq_mod hrt_mod]
  · rw [xPrime_neg_q hp htp hq_mod hrt_mod, neg_neg, xCoord_q hp htp hq_mod hrt_mod]

private theorem xPrime_eq_xCoord_neg_R {p t q r : ℕ} (hp : 3 ≤ p)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    xPrime p q r R = xCoord p q r (-R) := by
  rcases hR with rfl | rfl
  · rw [xPrime_r hp hq_mod hrt_mod, xCoord_neg_r hp hq_mod hrt_mod]
  · rw [xPrime_neg_r hp hq_mod hrt_mod, neg_neg, xCoord_r hp hq_mod hrt_mod]

private theorem utParam_eq_min_xCoord {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    (utParam p t : ℤ) = min (xCoord p q r Q) (xPrime p q r Q) := by
  rw [utParam_def, Nat.cast_min, Nat.cast_sub (by omega)]
  rcases hQ with rfl | rfl
  · rw [xCoord_q hp htp hq_mod hrt_mod, xPrime_q hp htp hq_mod hrt_mod]
  · rw [xCoord_neg_q hp htp hq_mod hrt_mod, xPrime_neg_q hp htp hq_mod hrt_mod]; omega

private theorem usParam_eq_min_xCoord {p t q r : ℕ} (hp : 3 ≤ p)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    (usParam p t : ℤ) = min (xCoord p q r R) (xPrime p q r R) := by
  rw [usParam_def, Nat.cast_min, Nat.cast_sub (sParam_lt hp t).le]
  rcases hR with rfl | rfl
  · rw [xCoord_r hp hq_mod hrt_mod, xPrime_r hp hq_mod hrt_mod]
  · rw [xCoord_neg_r hp hq_mod hrt_mod, xPrime_neg_r hp hq_mod hrt_mod]; omega

/-- **Section 5.5**, equation `(10.1)` (`main.tex:1244-1246`): for fixed signs
$Q \in \{q, -q\}$ and $R \in \{r, -r\}$, the maximum of $S(Q, R; M)$ over all
$(Q, R; M) \in \mathcal{M}$ equals
$\max(\min(x_R + 1, x'_R, x'_Q),\, \min(x'_R + 1, x_R, x_Q))$. -/
theorem shiftSum_max_eq {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    IsGreatest {s : ℤ | ∃ M : ℤ, memM p q r Q R M ∧ shiftSum p q r Q R M = s}
      (max (min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)))
        (min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q)))) := by
  set B₁ : ℤ := min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q))
  set B₃ : ℤ := min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q))
  have hxR := xCoord_R_bounds hp hq_mod hrt_mod hR
  have hx'R := xPrime_R_bounds hp hq_mod hrt_mod hR
  have hxQ := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
  have hx'Q := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  have hB₁_ge1 : 1 ≤ B₁ := by dsimp only [B₁]; omega
  refine ⟨?_, ?_⟩
  · rcases le_or_gt B₁ B₃ with hle | hlt
    · by_cases h1 : xCoord p q r Q = 1 ∨ xCoord p q r R = 1
      · have hB₃_le1 : B₃ ≤ 1 := by
          dsimp only [B₃]
          rcases h1 with hQ1 | hR1 <;> [rw [hQ1]; rw [hR1]] <;> omega
        have hmax : max B₁ B₃ = B₁ := max_eq_left (by omega)
        obtain ⟨M, _, hM, _, _, _, hS⟩ :=
          exists_memM_case1_max hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
        exact ⟨M, hM, hS.trans hmax.symm⟩
      · have hxQ1 : 1 < xCoord p q r Q := by omega
        have hxR1 : 1 < xCoord p q r R := by omega
        obtain ⟨M, _, _, hM, _, _, _, _, _, _, _, _, hS⟩ :=
          exists_memM_case3_eq_bound hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR hxQ1 hxR1
        exact ⟨M, hM, hS.trans (max_eq_right hle).symm⟩
    · obtain ⟨M, _, hM, _, _, _, hS⟩ :=
        exists_memM_case1_max hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
      exact ⟨M, hM, hS.trans (max_eq_left hlt.le).symm⟩
  · rintro s ⟨M, hM, rfl⟩
    rcases memM_trichotomy hM with h1 | h2 | h3
    · obtain ⟨l, hl_mem, hdl_r, hdl_q, _⟩ := h1
      exact (shiftSum_le_case1_max hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM
        ⟨l, hl_mem, hdl_r, hdl_q⟩).trans (le_max_left _ _)
    · obtain ⟨l, hl_mem, l', hl'_mem, hne, hdl_r, hdl_q, _⟩ := h2
      have h0 := shiftSum_le_zero_of_case2 hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM
        ⟨l, hl_mem, l', hl'_mem, hne, hdl_r, hdl_q⟩
      exact (h0.trans (by omega : (0 : ℤ) ≤ B₁)).trans (le_max_left _ _)
    · obtain ⟨_, _, l', hl'_mem, _, hdl_q, _⟩ := h3
      exact (shiftSum_le_case3_bound hp ht2 htp hp2q hpqr hq_mod hrt_mod hM
        ⟨l', hl'_mem, hdl_q⟩).trans (le_max_right _ _)

/-- **Section 5.5**, equation `(10.2)` (`main.tex:1255-1262`): replacing $(Q, R)$ with $(-Q, -R)$
preserves the maximum of $S(Q, R; M)$ over $M$. -/
theorem shiftSum_max_neg_neg {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    IsGreatest {s : ℤ | ∃ M : ℤ, memM p q r (-Q) (-R) M ∧ shiftSum p q r (-Q) (-R) M = s}
      (max (min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)))
        (min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q)))) := by
  have hnQ : -Q = (q : ℤ) ∨ -Q = -(q : ℤ) := by
    rcases hQ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  have hnR : -R = (r : ℤ) ∨ -R = -(r : ℤ) := by
    rcases hR with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  have h := shiftSum_max_eq hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hnQ hnR
  have hxQ : xCoord p q r (-Q) = xPrime p q r Q :=
    (xPrime_eq_xCoord_neg_Q hp htp hq_mod hrt_mod hQ).symm
  have hx'Q : xPrime p q r (-Q) = xCoord p q r Q := by
    rw [xPrime_eq_xCoord_neg_Q hp htp hq_mod hrt_mod hnQ, neg_neg]
  have hxR : xCoord p q r (-R) = xPrime p q r R :=
    (xPrime_eq_xCoord_neg_R hp hq_mod hrt_mod hR).symm
  have hx'R : xPrime p q r (-R) = xCoord p q r R := by
    rw [xPrime_eq_xCoord_neg_R hp hq_mod hrt_mod hnR, neg_neg]
  rw [hxR, hx'R, hx'Q, hxQ, max_comm] at h
  exact h

private theorem max_shiftSum_pos_sign {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hsign : (Q = (q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = -(q : ℤ) ∧ R = -(r : ℤ))) :
    (inclusionExclusionTernary p q r ℤ).coeffMax =
      max (min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)))
        (min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q))) := by
  have hL8 := isGreatest_coeffMax_shiftSum hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod
  have h10 := shiftSum_max_eq hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hR
  have hn10 := shiftSum_max_neg_neg hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hR
  apply le_antisymm
  · obtain ⟨Q₀, R₀, M₀, hM₀, hsign₀, hsum₀⟩ := hL8.1
    rw [← hsum₀]
    rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsign₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h10.2 ⟨M₀, hM₀, rfl⟩
    · exact hn10.2 ⟨M₀, by simpa only [neg_neg] using hM₀, by simp⟩
    · exact hn10.2 ⟨M₀, by simpa only [neg_neg] using hM₀, by simp⟩
    · exact h10.2 ⟨M₀, hM₀, rfl⟩
  · obtain ⟨M₀, hM₀, hsum₀⟩ := h10.1
    rw [← hsum₀]
    exact hL8.2 ⟨Q, R, M₀, hM₀, hsign, rfl⟩

private theorem max_shiftSum_neg_sign {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hsign : (Q = -(q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = (q : ℤ) ∧ R = -(r : ℤ))) :
    -(inclusionExclusionTernary p q r ℤ).coeffMin =
      max (min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)))
        (min (xPrime p q r R + 1) (min (xCoord p q r R) (xCoord p q r Q))) := by
  have hL8 := isGreatest_neg_coeffMin_shiftSum hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod
  have h10 := shiftSum_max_eq hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hR
  have hn10 := shiftSum_max_neg_neg hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hR
  apply le_antisymm
  · obtain ⟨Q₀, R₀, M₀, hM₀, hsign₀, hsum₀⟩ := hL8.1
    rw [← hsum₀]
    rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsign₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h10.2 ⟨M₀, hM₀, rfl⟩
    · exact hn10.2 ⟨M₀, by simpa only [neg_neg] using hM₀, by simp⟩
    · exact hn10.2 ⟨M₀, by simpa only [neg_neg] using hM₀, by simp⟩
    · exact h10.2 ⟨M₀, hM₀, rfl⟩
  · obtain ⟨M₀, hM₀, hsum₀⟩ := h10.1
    rw [← hsum₀]
    exact hL8.2 ⟨Q, R, M₀, hM₀, hsign, rfl⟩

private theorem arith_iii (p ut us cmax cmin : ℤ) (hus : ut ≤ us) (hp : 2 * us < p)
    (h1 : cmax = max (min (us + 1) (min (p - us) (p - ut))) (min (p - us + 1) (min us ut)))
    (h2 : -cmin = max (min (p - us + 1) (min us (p - ut))) (min (us + 1) (min (p - us) ut))) :
    cmin = -us ∧ cmax = us + 1 := by
  omega

private theorem arith_iv (p ut us cmax cmin : ℤ) (hus : ut ≤ us) (hp : 2 * us < p)
    (h1 : cmax = max (min (p - us + 1) (min us (p - ut))) (min (us + 1) (min (p - us) ut)))
    (h2 : -cmin = max (min (us + 1) (min (p - us) (p - ut))) (min (p - us + 1) (min us ut))) :
    cmin = -us - 1 ∧ cmax = us := by
  omega

private theorem two_mul_usParam_lt {p t : ℕ} (hp : 3 ≤ p) (ht_cop : t.Coprime p) :
    2 * usParam p t < p := by
  have hs_cop : (sParam p t).Coprime p := sParam_coprime ht_cop
  have hs_lt : sParam p t < p := sParam_lt hp t
  have hle : 2 * usParam p t ≤ p := by
    rw [usParam_def]; omega
  by_contra hlt
  have heq : 2 * usParam p t = p := by omega
  have hus_dvd : usParam p t ∣ p := ⟨2, by omega⟩
  have hus_cop : (usParam p t).Coprime p := by
    rw [usParam_def]
    rcases min_choice (sParam p t) (p - sParam p t) with h | h <;> rw [h]
    · exact hs_cop
    · refine Nat.coprime_of_dvd' fun d _ hd1 hd2 ↦ ?_
      have hd_s : d ∣ sParam p t :=
        (Nat.dvd_add_iff_right hd1).2 ((show p = (p - sParam p t) + sParam p t by omega) ▸ hd2)
      have hgcd : d ∣ (sParam p t).gcd p := Nat.dvd_gcd hd_s hd2
      rwa [hs_cop] at hgcd
  have hus1 : usParam p t = 1 := hus_cop.eq_one_of_dvd hus_dvd
  omega

private theorem coeffMin_coeffMax_of_gt_mul {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    (usParam p t < utParam p t →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1) ∧
    (utParam p t ≤ usParam p t →
      ((utParam p t = t ∧ usParam p t = sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = p - sParam p t) →
        (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) ∧
        (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1) ∧
      ((utParam p t = t ∧ usParam p t = p - sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = sParam p t) →
        (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
        (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ))) := by
  set utz : ℤ := (utParam p t : ℤ)
  set usz : ℤ := (usParam p t : ℤ)
  have hus_def : usz = min (sParam p t : ℤ) ((p : ℤ) - sParam p t) := by
    dsimp only [usz]; rw [usParam_def, Nat.cast_min, Nat.cast_sub (sParam_lt hp t).le]
  have hut_def : utz = min (t : ℤ) ((p : ℤ) - t) := by
    dsimp only [utz]; rw [utParam_def, Nat.cast_min, Nat.cast_sub (by omega)]
  have hus_lt_half : 2 * usz < p := by
    dsimp only [usz]; exact_mod_cast two_mul_usParam_lt hp ht_cop
  constructor
  · intro hus_lt
    have hut := utParam_eq_min_xCoord hp htp hq_mod hrt_mod (Or.inl rfl : (q : ℤ) = q ∨ _)
    have hus := usParam_eq_min_xCoord hp hq_mod hrt_mod (Or.inl rfl : (r : ℤ) = r ∨ _)
    have hmax := max_shiftSum_pos_sign hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod
      (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
    have hmin := max_shiftSum_neg_sign hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod
      (Or.inr rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
    have hxnq := xCoord_neg_q hp htp hq_mod hrt_mod
    have hx'nq := xPrime_neg_q hp htp hq_mod hrt_mod
    have hxq := xCoord_q hp htp hq_mod hrt_mod
    have hx'q := xPrime_q hp htp hq_mod hrt_mod
    have hxr := xCoord_r hp hq_mod hrt_mod
    have hx'r := xPrime_r hp hq_mod hrt_mod
    omega
  · intro hut_le
    have hchoose : ∃ Q R : ℤ, (Q = (q : ℤ) ∨ Q = -(q : ℤ)) ∧ (R = (r : ℤ) ∨ R = -(r : ℤ)) ∧
        ((Q = (q : ℤ) ∧ R = (r : ℤ)) ∨ (Q = -(q : ℤ) ∧ R = -(r : ℤ))) ∧
        xCoord p q r Q = utz ∧ xPrime p q r Q = (p : ℤ) - utz ∧
        ((utParam p t = t ∧ usParam p t = sParam p t) ∨
          (utParam p t = p - t ∧ usParam p t = p - sParam p t) →
          xCoord p q r R = usz ∧ xPrime p q r R = (p : ℤ) - usz) ∧
        ((utParam p t = t ∧ usParam p t = p - sParam p t) ∨
          (utParam p t = p - t ∧ usParam p t = sParam p t) →
          xCoord p q r R = (p : ℤ) - usz ∧ xPrime p q r R = usz) := by
      rcases le_total (t : ℤ) ((p : ℤ) - t) with htle | htge
      · refine ⟨q, r, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
        · rw [xCoord_q hp htp hq_mod hrt_mod]; omega
        · rw [xPrime_q hp htp hq_mod hrt_mod]; omega
        · intro _; rw [xCoord_r hp hq_mod hrt_mod, xPrime_r hp hq_mod hrt_mod]; omega
        · intro h
          rw [xCoord_r hp hq_mod hrt_mod, xPrime_r hp hq_mod hrt_mod]
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      · refine ⟨-q, -r, Or.inr rfl, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
        · rw [xCoord_neg_q hp htp hq_mod hrt_mod]; omega
        · rw [xPrime_neg_q hp htp hq_mod hrt_mod]; omega
        · intro h
          rw [xCoord_neg_r hp hq_mod hrt_mod, xPrime_neg_r hp hq_mod hrt_mod]
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        · intro _; rw [xCoord_neg_r hp hq_mod hrt_mod, xPrime_neg_r hp hq_mod hrt_mod]; omega
    obtain ⟨Q, R, hQ, hR, hsign, hxQ_eq, hx'Q_eq, hcase_iii, hcase_iv⟩ := hchoose
    have hnR : -R = (r : ℤ) ∨ -R = -(r : ℤ) := by
      rcases hR with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    have hsign_opp : (Q = -(q : ℤ) ∧ -R = (r : ℤ)) ∨ (Q = (q : ℤ) ∧ -R = -(r : ℤ)) := by
      rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, neg_neg _⟩
    have hmax := max_shiftSum_pos_sign hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hR hsign
    have hmin := max_shiftSum_neg_sign hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hQ hnR hsign_opp
    have hx_nR : xCoord p q r (-R) = xPrime p q r R :=
      (xPrime_eq_xCoord_neg_R hp hq_mod hrt_mod hR).symm
    have hx'_nR : xPrime p q r (-R) = xCoord p q r R := by
      rw [xPrime_eq_xCoord_neg_R hp hq_mod hrt_mod hnR, neg_neg]
    have hus_ge_ut : utz ≤ usz := Int.ofNat_le.2 hut_le
    constructor
    · intro hiii
      obtain ⟨hxR_eq, hx'R_eq⟩ := hcase_iii hiii
      rw [hxQ_eq, hx'Q_eq, hxR_eq, hx'R_eq] at hmax
      rw [hxQ_eq, hx'Q_eq, hx_nR, hx'_nR, hxR_eq, hx'R_eq] at hmin
      exact arith_iii p utz usz _ _ hus_ge_ut hus_lt_half hmax hmin
    · intro hiv
      obtain ⟨hxR_eq, hx'R_eq⟩ := hcase_iv hiv
      rw [hxQ_eq, hx'Q_eq, hxR_eq, hx'R_eq] at hmax
      rw [hxQ_eq, hx'Q_eq, hx_nR, hx'_nR, hxR_eq, hx'R_eq] at hmin
      exact arith_iv p utz usz _ _ hus_ge_ut hus_lt_half hmax hmin

end CompletionSection55

section Theorem3

private theorem coeffMin_and_coeffMax_of_hyp {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hqr_lt : q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    (usParam p t < utParam p t →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1) ∧
    (utParam p t ≤ usParam p t →
      ((utParam p t = t ∧ usParam p t = sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = p - sParam p t) →
        (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) ∧
        (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1) ∧
      ((utParam p t = t ∧ usParam p t = p - sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = sParam p t) →
        (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
        (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ))) := by
  have ht_cop := coprime_tp_of_hyp hrt_mod
  obtain ⟨r₁, hpqr₁, hr₁t, _, hmax_eq, hmin_eq, _⟩ :=
    exists_gt_mul_same_coeffSet hp ht_cop hp2q hqr_lt hq_mod hrt_mod
  rw [← hmax_eq, ← hmin_eq]
  exact coeffMin_coeffMax_of_gt_mul hp ht2 htp ht_cop hp2q hpqr₁ hq_mod hr₁t

/-- **Theorem 3**, equation `(8)` (`main.tex:166-170`): under conditions `(6)` and `(7)`,
$\mathcal{A}_{\{p, q, r'\}} = -\mathcal{A}_{\{p, q, r\}}$, along with the consequent identities for
$A^+$, $A^-$, $A$, and $D$. -/
theorem theorem3_neg_coeffSet {p t q r r' : ℕ} (hp : 3 ≤ p)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hqr' : q < r')
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet.image (-·) ∧
    (inclusionExclusionTernary p q r' ℤ).coeffMax =
      -(inclusionExclusionTernary p q r ℤ).coeffMin ∧
    (inclusionExclusionTernary p q r' ℤ).coeffMin =
      -(inclusionExclusionTernary p q r ℤ).coeffMax ∧
    (inclusionExclusionTernary p q r' ℤ).coeffHeight =
      (inclusionExclusionTernary p q r ℤ).coeffHeight ∧
    (inclusionExclusionTernary p q r' ℤ).coeffDiameter =
      (inclusionExclusionTernary p q r ℤ).coeffDiameter := by
  have ht_cop := coprime_tp_of_hyp hrt_mod
  have hpq := coprime_pq_of_hyp ht_cop hq_mod
  have hqr_c := coprime_qr_of_hyp hrt_mod
  have hrp := coprime_rp_of_hyp hrt_mod
  have hqr'_c := coprime_qr_of_neg_hyp hr't_mod
  have hr'p := coprime_rp_of_neg_hyp hr't_mod
  have hmod := modEq_neg_of_mul_modEq hrt_mod hr't_mod
  have hpq_lt : p < q := by nlinarith
  have hmax_r : max p q < r := max_lt (lt_trans hpq_lt hqr) hqr
  have hmax_r' : max p q < r' := max_lt (lt_trans hpq_lt hqr') hqr'
  have hset := coeffSet_inclusionExclusionTernary_neg_modEq (p := p) (q := q) (r := r) (r' := r')
    (by omega) (by nlinarith) (by omega) (by omega) hpq hqr_c hrp hmax_r hmax_r' hmod
  have hmax := coeffMax_inclusionExclusionTernary_neg_modEq (p := p) (q := q) (r := r) (r' := r')
    (by omega) (by nlinarith) (by omega) (by omega) hpq hqr_c hrp hmax_r hmax_r' hmod
  have hmin := coeffMin_inclusionExclusionTernary_neg_modEq (p := p) (q := q) (r := r) (r' := r')
    (by omega) (by nlinarith) (by omega) (by omega) hpq hqr_c hrp hmax_r hmax_r' hmod
  have hht := coeffHeight_inclusionExclusionTernary_neg_modEq (p := p) (q := q) (r := r) (r' := r')
    (by omega) (by nlinarith) (by omega) (by omega) hpq hqr_c hrp hmax_r hmax_r' hmod
  have hdiam : (inclusionExclusionTernary p q r' ℤ).coeffDiameter =
      (inclusionExclusionTernary p q r ℤ).coeffDiameter := by
    rw [coeffDiameter_def, coeffDiameter_def, hmax, hmin]; ring
  exact ⟨hset, hmax, hmin, hht, hdiam⟩

/-- **Theorem 3**, Part `(i)` (`main.tex:173-176`): when $t = 1$ (hence $s = 1$),
$A^-(T) = -1$, $A^+(T) = 1$, $A(T) = 1$, and $D(T) = 2$. -/
theorem theorem3_part_i {p q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q) (hqr : q < r)
    (hq_mod : q ≡ 1 [MOD p]) (hr_mod : r * 1 ≡ 1 [MOD p * q]) :
    sParam p 1 = 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMin = -1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 := by
  have hpq := coprime_pq_of_hyp (Nat.coprime_one_left p) hq_mod
  have hqr_c := coprime_qr_of_hyp hr_mod
  have hrp := coprime_rp_of_hyp hr_mod
  have hht : (inclusionExclusionTernary p q r ℤ).coeffHeight = 1 :=
    coeffHeight_eq_one_of_modEq_pm_one (by omega) (by nlinarith) (by omega) hpq
      (Or.inl (by exact_mod_cast by simpa only [mul_one] using hr_mod))
  have hmax_ge : 1 ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
    have hmem := (ieCoeff_mem_coeffSet_iff (by omega) (by nlinarith) (by omega) hpq hqr_c hrp).2
      ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r⟩
    exact le_coeffMax_of_mem hmem
  have hmin_le := coeffMin_inclusionExclusionTernary_le_neg_one (p := p) (q := q) (r := r)
    (by omega) (by nlinarith) (by omega) hpq hqr_c hrp
  have hht_z := coeffHeight_eq_max_coeffMax_neg_coeffMin (inclusionExclusionTernary p q r ℤ)
  rw [hht] at hht_z
  have hmax : (inclusionExclusionTernary p q r ℤ).coeffMax = 1 := by omega
  have hmin : (inclusionExclusionTernary p q r ℤ).coeffMin = -1 := by omega
  have hdiam : (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 := by
    rw [coeffDiameter_def, hmax, hmin]; norm_num
  exact ⟨sParam_one hp, hmin, hmax, hht, hdiam⟩

/-- **Theorem 3**, Part `(ii)` (`main.tex:177-180`): when $t > 1$ and $\underline{s} <
\underline{t}$, $A^-(T) = -\underline{s} - 1$, $A^+(T) = \underline{s} + 1$,
$A(T) = \underline{s} + 1$, and $D(T) = 2\underline{s} + 2$. -/
theorem theorem3_part_ii {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hus_lt : usParam p t < utParam p t) :
    (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 2 := by
  obtain ⟨hmin, hmax⟩ := (coeffMin_and_coeffMax_of_hyp hp ht2 htp hp2q hqr hq_mod hrt_mod).1 hus_lt
  have hht_z := coeffHeight_eq_max_coeffMax_neg_coeffMin (inclusionExclusionTernary p q r ℤ)
  have hht : (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 := by omega
  have hdiam : (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 2 := by
    rw [coeffDiameter_def, hmax, hmin]; ring
  exact ⟨hmin, hmax, hht, hdiam⟩

/-- **Theorem 3**, Part `(iii)` (`main.tex:181-184`): when $t > 1$, $\underline{s} \ge
\underline{t}$, and $(\underline{t}, \underline{s}) = (t, s)$ or $(p - t, p - s)$,
$A^-(T) = -\underline{s}$, $A^+(T) = \underline{s} + 1$, $A(T) = \underline{s} + 1$,
and $D(T) = 2\underline{s} + 1$. -/
theorem theorem3_part_iii {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hut_le : utParam p t ≤ usParam p t)
    (hmatch : (utParam p t = t ∧ usParam p t = sParam p t) ∨
      (utParam p t = p - t ∧ usParam p t = p - sParam p t)) :
    (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 1 := by
  obtain ⟨hmin, hmax⟩ :=
    (coeffMin_and_coeffMax_of_hyp hp ht2 htp hp2q hqr hq_mod hrt_mod).2 hut_le |>.1 hmatch
  have hht_z := coeffHeight_eq_max_coeffMax_neg_coeffMin (inclusionExclusionTernary p q r ℤ)
  have hht : (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 := by omega
  have hdiam : (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 1 := by
    rw [coeffDiameter_def, hmax, hmin]; ring
  exact ⟨hmin, hmax, hht, hdiam⟩

/-- **Theorem 3**, Part `(iv)` (`main.tex:185-188`): when $t > 1$, $\underline{s} \ge
\underline{t}$, and $(\underline{t}, \underline{s}) = (t, p - s)$ or $(p - t, s)$,
$A^-(T) = -\underline{s} - 1$, $A^+(T) = \underline{s}$, $A(T) = \underline{s} + 1$,
and $D(T) = 2\underline{s} + 1$. -/
theorem theorem3_part_iv {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hut_le : utParam p t ≤ usParam p t)
    (hmatch : (utParam p t = t ∧ usParam p t = p - sParam p t) ∨
      (utParam p t = p - t ∧ usParam p t = sParam p t)) :
    (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 1 := by
  obtain ⟨hmin, hmax⟩ :=
    (coeffMin_and_coeffMax_of_hyp hp ht2 htp hp2q hqr hq_mod hrt_mod).2 hut_le |>.2 hmatch
  have hht_z := coeffHeight_eq_max_coeffMax_neg_coeffMin (inclusionExclusionTernary p q r ℤ)
  have hht : (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 := by omega
  have hdiam : (inclusionExclusionTernary p q r ℤ).coeffDiameter = 2 * (usParam p t : ℤ) + 1 := by
    rw [coeffDiameter_def, hmax, hmin]; ring
  exact ⟨hmin, hmax, hht, hdiam⟩

/-- Unified evaluation of height and diameter for $t > 1$ from Theorem 3:
$A(p, q, r) = \underline{s} + 1$, and $D(p, q, r)$ equals $2\underline{s} + 2$ when
$\underline{s} < \underline{t}$ and $2\underline{s} + 1$ when $\underline{s} \ge \underline{t}$. -/
theorem theorem3_height_and_diameter_of_gt_one {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hqr : q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffDiameter =
        (if usParam p t < utParam p t then 2 * (usParam p t : ℤ) + 2
          else 2 * (usParam p t : ℤ) + 1) := by
  rcases lt_or_ge (usParam p t) (utParam p t) with hlt | hge
  · obtain ⟨_, _, hht, hdiam⟩ := theorem3_part_ii hp ht2 htp hp2q hqr hq_mod hrt_mod hlt
    rw [ite_eq_left hlt]; exact ⟨hht, hdiam⟩
  · rw [ite_eq_right (not_lt.2 hge)]
    have hut_cases : utParam p t = t ∨ utParam p t = p - t := by
      rw [utParam_def]; exact min_choice t (p - t)
    have hus_cases : usParam p t = sParam p t ∨ usParam p t = p - sParam p t := by
      rw [usParam_def]; exact min_choice (sParam p t) (p - sParam p t)
    rcases hut_cases with hut1 | hut2 <;> rcases hus_cases with hus1 | hus2
    · obtain ⟨_, _, hht, hdiam⟩ := theorem3_part_iii hp ht2 htp hp2q hqr hq_mod hrt_mod hge
        (Or.inl ⟨hut1, hus1⟩)
      exact ⟨hht, hdiam⟩
    · obtain ⟨_, _, hht, hdiam⟩ := theorem3_part_iv hp ht2 htp hp2q hqr hq_mod hrt_mod hge
        (Or.inl ⟨hut1, hus2⟩)
      exact ⟨hht, hdiam⟩
    · obtain ⟨_, _, hht, hdiam⟩ := theorem3_part_iv hp ht2 htp hp2q hqr hq_mod hrt_mod hge
        (Or.inr ⟨hut2, hus1⟩)
      exact ⟨hht, hdiam⟩
    · obtain ⟨_, _, hht, hdiam⟩ := theorem3_part_iii hp ht2 htp hp2q hqr hq_mod hrt_mod hge
        (Or.inr ⟨hut2, hus2⟩)
      exact ⟨hht, hdiam⟩

/-- **Theorem 3** (`main.tex:166-190`): complete characterization of $\mathcal{A}_{T}$,
$\mathcal{A}_{T'}$, $A^\pm(T)$, and $A(T)$ under hypotheses `(6)` and `(7)`. -/
theorem theorem3 {p t q r r' : ℕ} (hp : 3 ≤ p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hqr : q < r) (hqr' : q < r')
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    (hr't_mod : (r' : ℤ) * t ≡ -1 [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet.image (-·) ∧
    (∀ c : ℤ, c ∈ (inclusionExclusionTernary p q r ℤ).coeffSet ↔
      (inclusionExclusionTernary p q r ℤ).coeffMin ≤ c ∧
        c ≤ (inclusionExclusionTernary p q r ℤ).coeffMax) ∧
    (t = 1 ∧ sParam p t = 1 →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = 1) ∧
    (1 < t ∧ usParam p t < utParam p t →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1) ∧
    (1 < t ∧ utParam p t ≤ usParam p t ∧
      ((utParam p t = t ∧ usParam p t = sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = p - sParam p t)) →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) + 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1) ∧
    (1 < t ∧ utParam p t ≤ usParam p t ∧
      ((utParam p t = t ∧ usParam p t = p - sParam p t) ∨
        (utParam p t = p - t ∧ usParam p t = sParam p t)) →
      (inclusionExclusionTernary p q r ℤ).coeffMin = -(usParam p t : ℤ) - 1 ∧
      (inclusionExclusionTernary p q r ℤ).coeffMax = (usParam p t : ℤ) ∧
      (inclusionExclusionTernary p q r ℤ).coeffHeight = usParam p t + 1) := by
  have ht_cop := coprime_tp_of_hyp hrt_mod
  have hpq := coprime_pq_of_hyp ht_cop hq_mod
  have hqr_c := coprime_qr_of_hyp hrt_mod
  have hrp := coprime_rp_of_hyp hrt_mod
  refine ⟨(theorem3_neg_coeffSet hp hp2q hqr hqr' hq_mod hrt_mod hr't_mod).1,
    fun c ↦ mem_coeffSet_iff_coeffMin_le_le_coeffMax (by omega) (by nlinarith) (by omega)
      hpq hqr_c hrp c,
    fun ⟨ht_eq, _⟩ ↦ ?_,
    fun ⟨ht_gt, hus_lt⟩ ↦ ?_,
    fun ⟨ht_gt, hut_le, hm⟩ ↦ ?_,
    fun ⟨ht_gt, hut_le, hm⟩ ↦ ?_⟩
  · subst ht_eq
    obtain ⟨_, hmin, hmax, hht, _⟩ := theorem3_part_i hp hp2q hqr hq_mod hrt_mod
    exact ⟨hmin, hmax, hht⟩
  · obtain ⟨hmin, hmax, hht, _⟩ := theorem3_part_ii hp ht_gt htp hp2q hqr hq_mod hrt_mod hus_lt
    exact ⟨hmin, hmax, hht⟩
  · obtain ⟨hmin, hmax, hht, _⟩ :=
      theorem3_part_iii hp ht_gt htp hp2q hqr hq_mod hrt_mod hut_le hm
    exact ⟨hmin, hmax, hht⟩
  · obtain ⟨hmin, hmax, hht, _⟩ :=
      theorem3_part_iv hp ht_gt htp hp2q hqr hq_mod hrt_mod hut_le hm
    exact ⟨hmin, hmax, hht⟩

end Theorem3

section Example1

private def phi105List : List ℤ :=
  [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0,
    -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]

private noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * polyOfList as

private theorem polyOfList_coeff (l : List ℤ) (m : ℕ) :
    (polyOfList l).coeff m = l.getD m 0 := by
  induction l generalizing m with
  | nil => simp [polyOfList]
  | cons a as ih =>
    rw [polyOfList, coeff_add]
    cases m with
    | zero => simp
    | succ k =>
      have hc0 : (C a).coeff (k + 1) = 0 := coeff_C_succ
      rw [hc0, zero_add, coeff_X_mul, ih]
      simp

private theorem polyOfList_append (a b : List ℤ) :
    polyOfList (a ++ b) = polyOfList a + X ^ a.length * polyOfList b := by
  induction a with
  | nil => simp [polyOfList]
  | cons x xs ih =>
    simp only [List.cons_append, polyOfList, List.length_cons, ih]
    rw [pow_succ']
    ring

private def phi105C0 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -2, -1, -1]
private def phi105C1 : List ℤ := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]
private def phi105C2 : List ℤ := [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0]
private def phi105C3 : List ℤ := [0, 1, 1, 1, 1, 1, 1, 0, 0, -1]
private def phi105C4 : List ℤ := [-1, -2, -1, -1, 0, 0, 1, 1, 1]

private theorem poly105_mul_eq :
    polyOfList phi105List * (X ^ (3 * 5) - 1) * (X ^ (5 * 7) - 1) *
        (X ^ (7 * 3) - 1) * (X - 1) =
      (X ^ (3 * 5 * 7) - 1) * (X ^ 3 - 1) * (X ^ 5 - 1) * (X ^ 7 - 1) := by
  have hsplit : phi105List = phi105C0 ++ (phi105C1 ++ (phi105C2 ++ (phi105C3 ++ phi105C4))) := by
    decide
  rw [hsplit, polyOfList_append, polyOfList_append, polyOfList_append, polyOfList_append]
  have hl0 : phi105C0.length = 10 := by decide
  have hl1 : phi105C1.length = 10 := by decide
  have hl2 : phi105C2.length = 10 := by decide
  have hl3 : phi105C3.length = 10 := by decide
  rw [hl0, hl1, hl2, hl3]
  have h15 : (3 * 5 : ℕ) = 15 := by norm_num
  have h35 : (5 * 7 : ℕ) = 35 := by norm_num
  have h21 : (7 * 3 : ℕ) = 21 := by norm_num
  have h105 : (3 * 5 * 7 : ℕ) = 105 := by norm_num
  rw [h15, h35, h21, h105]
  dsimp only [phi105C0, phi105C1, phi105C2, phi105C3, phi105C4, polyOfList]
  have hC1 : (C (1 : ℤ) : ℤ[X]) = 1 := map_one C
  have hCm1 : (C (-1 : ℤ) : ℤ[X]) = -1 := by rw [map_neg, map_one]
  have hCm2 : (C (-2 : ℤ) : ℤ[X]) = -2 := by
    rw [show (-2 : ℤ) = -(1 + 1) by norm_num, map_neg, map_add, map_one]; ring
  have hC0 : (C (0 : ℤ) : ℤ[X]) = 0 := map_zero C
  rw [hC1, hCm1, hCm2, hC0]
  ring

private theorem cyclotomic_105_eq : cyclotomic 105 ℤ = polyOfList phi105List := by
  have hie := inclusionExclusionTernary_mul_eq (p := 3) (q := 5) (r := 7) (by omega) (by omega)
    (by omega) (by decide) (by decide) (by decide) ℤ
  rw [inclusionExclusionTernary_prime (by decide) (by decide) (by decide) ℤ] at hie
  have h105 : 3 * 5 * 7 = 105 := by norm_num
  rw [h105] at hie
  have hprod :
      ((X ^ (3 * 5) - 1 : ℤ[X]) * (X ^ (5 * 7) - 1) * (X ^ (7 * 3) - 1) * (X - 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · simpa using X_pow_sub_C_ne_zero (n := 15) (by omega) (1 : ℤ)
    · simpa using X_pow_sub_C_ne_zero (n := 35) (by omega) (1 : ℤ)
    · simpa using X_pow_sub_C_ne_zero (n := 21) (by omega) (1 : ℤ)
    · simpa using X_pow_sub_C_ne_zero (n := 1) (by omega) (1 : ℤ)
  have heq : cyclotomic 105 ℤ *
      ((X ^ (3 * 5) - 1) * (X ^ (5 * 7) - 1) * (X ^ (7 * 3) - 1) * (X - 1)) =
      polyOfList phi105List *
        ((X ^ (3 * 5) - 1) * (X ^ (5 * 7) - 1) * (X ^ (7 * 3) - 1) * (X - 1)) := by
    linear_combination hie - poly105_mul_eq
  exact mul_right_cancel₀ hprod heq

/-- **Example 1** (`main.tex:192-206`), $\Phi_{105}$:
$\mathcal{A}_{\{3, 5, 7\}} = \{-2, -1, 0, 1\}$, $A^-(105) = -2$, $A^+(105) = 1$, $A(105) = 2$,
and $D(105) = 3$. -/
theorem example1_phi105 :
    (cyclotomic 105 ℤ).coeffSet = ({-2, -1, 0, 1} : Finset ℤ) ∧
      (cyclotomic 105 ℤ).coeffMin = -2 ∧
      (cyclotomic 105 ℤ).coeffMax = 1 ∧
      cyclotomicHeight 105 = 2 ∧
      cyclotomicDiameter 105 = 3 := by
  have hdeg : (cyclotomic 105 ℤ).natDegree = 48 := by
    rw [natDegree_cyclotomic]; decide
  have hall : ∀ m ∈ Finset.range 49, phi105List.getD m 0 ∈ ({-2, -1, 0, 1} : Finset ℤ) := by
    decide
  have hset : (cyclotomic 105 ℤ).coeffSet = ({-2, -1, 0, 1} : Finset ℤ) := by
    ext c
    rw [mem_coeffSet, hdeg]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [cyclotomic_105_eq, polyOfList_coeff]
      exact hall m (Finset.mem_range.2 (by omega))
    · intro hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨7, by omega, by rw [cyclotomic_105_eq, polyOfList_coeff]; decide⟩
      · exact ⟨5, by omega, by rw [cyclotomic_105_eq, polyOfList_coeff]; decide⟩
      · exact ⟨3, by omega, by rw [cyclotomic_105_eq, polyOfList_coeff]; decide⟩
      · exact ⟨0, by omega, by rw [cyclotomic_105_eq, polyOfList_coeff]; decide⟩
  have hmax : (cyclotomic 105 ℤ).coeffMax = 1 := by
    apply le_antisymm
    · rw [coeffMax_le_iff, hset]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      omega
    · exact le_coeffMax_of_mem (hset ▸ by decide)
  have hmin : (cyclotomic 105 ℤ).coeffMin = -2 := by
    apply le_antisymm
    · exact coeffMin_le_of_mem (hset ▸ by decide)
    · rw [le_coeffMin_iff, hset]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      omega
  have hht : cyclotomicHeight 105 = 2 := by
    apply Int.ofNat.inj
    rw [cyclotomicHeight_def]
    change ((cyclotomic 105 ℤ).coeffHeight : ℤ) = (2 : ℤ)
    rw [coeffHeight_eq_max_coeffMax_neg_coeffMin, hmax, hmin]; norm_num
  have hdiam : cyclotomicDiameter 105 = 3 := by
    apply Int.ofNat.inj
    change (cyclotomicDiameter 105 : ℤ) = (3 : ℤ)
    rw [natCast_cyclotomicDiameter, coeffDiameter_def, hmax, hmin]; norm_num
  exact ⟨hset, hmin, hmax, hht, hdiam⟩

/-- **Example 1** (`main.tex:194-205`), companion inclusion-exclusion polynomial $Q_{\{3, 5, 8\}}$:
for $(p, t, s, q, r, r') = (3, 2, 2, 5, 8, 7)$ (satisfying $8 \cdot 2 \equiv 1 \pmod{15}$ and
$7 \cdot 2 \equiv -1 \pmod{15}$, with $r, r' > \max(p, q)$), Lemma 4 `(4.12)` gives
$\mathcal{A}_{\{3, 5, 7\}} = -\mathcal{A}_{\{3, 5, 8\}}$, hence
$\mathcal{A}_{\{3, 5, 8\}} = \{-1, 0, 1, 2\}$, $A^-(3, 5, 8) = -1$, and $A^+(3, 5, 8) = 2$,
matching Theorem 3(iii) with $\underline{t} = \underline{s} = 1$. -/
theorem example1_Q358 :
    sParam 3 2 = 2 ∧ utParam 3 2 = 1 ∧ usParam 3 2 = 1 ∧
      (inclusionExclusionTernary 3 5 8 ℤ).coeffSet = ({-1, 0, 1, 2} : Finset ℤ) ∧
      (inclusionExclusionTernary 3 5 8 ℤ).coeffMin = -1 ∧
      (inclusionExclusionTernary 3 5 8 ℤ).coeffMax = 2 ∧
      (cyclotomic 105 ℤ).coeffSet =
        (inclusionExclusionTernary 3 5 8 ℤ).coeffSet.image (-·) := by
  have hs : sParam 3 2 = 2 :=
    (sParam_unique (p := 3) (t := 2) (s' := 2) (by omega) (by decide) (by omega) (by omega)
      (by decide)).symm
  have hut : utParam 3 2 = 1 := by rw [utParam_def]; decide
  have hus : usParam 3 2 = 1 := by rw [usParam_def, hs]; decide
  have hneg := coeffSet_inclusionExclusionTernary_neg_modEq (p := 3) (q := 5) (r := 8) (r' := 7)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide : (7 : ℤ) ≡ -(8 : ℤ) [ZMOD (3 * 5 : ℕ)])
  rw [inclusionExclusionTernary_prime (by decide) (by decide) (by decide) ℤ,
    show 3 * 5 * 7 = 105 by norm_num, example1_phi105.1] at hneg
  have hset8 : (inclusionExclusionTernary 3 5 8 ℤ).coeffSet = ({-1, 0, 1, 2} : Finset ℤ) := by
    ext c
    have hc := congrArg (fun S : Finset ℤ ↦ -c ∈ S) hneg
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hc
    constructor
    · intro hm
      have hex : -c ∈ ({-2, -1, 0, 1} : Finset ℤ) := by
        rw [hneg, Finset.mem_image]
        exact ⟨c, hm, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hex
      rcases hex with h | h | h | h <;>
        (rw [show c = -(-c) by ring, h]; decide)
    · intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hmem : -c = -2 ∨ -c = -1 ∨ -c = 0 ∨ -c = 1 := by omega
      rw [hc] at hmem
      rcases hmem with ⟨a, ha, haeq⟩
      rwa [show c = a by omega]
  have hmax8 : (inclusionExclusionTernary 3 5 8 ℤ).coeffMax = 2 := by
    apply le_antisymm
    · rw [coeffMax_le_iff, hset8]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      omega
    · exact le_coeffMax_of_mem (hset8 ▸ by decide)
  have hmin8 : (inclusionExclusionTernary 3 5 8 ℤ).coeffMin = -1 := by
    apply le_antisymm
    · exact coeffMin_le_of_mem (hset8 ▸ by decide)
    · rw [le_coeffMin_iff, hset8]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      omega
  have hset_eq : (cyclotomic 105 ℤ).coeffSet =
      (inclusionExclusionTernary 3 5 8 ℤ).coeffSet.image (-·) := by
    rw [example1_phi105.1, hneg]
  exact ⟨hs, hut, hus, hset8, hmin8, hmax8, hset_eq⟩

end Example1

end Papers.arxiv_2602_07727
