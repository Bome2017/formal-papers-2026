module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.HypergeometricShape

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `sumF_top` WZ Recurrences and Base-Case Closed-Form Evaluations

Formalizes the Wilf--Zeilberger recurrences for `sumF_top` and the exact closed-form evaluations
of `sumI_top` and `sumF_top` at $(0, 0, 0, 0, 0)$ and $(1, 0, 0, 0, 0)$ for all $n \ge 1$, in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_2607_10449.recFa_sumF_top`, `Papers.arxiv_2607_10449.recFb_sumF_top`,
  `Papers.arxiv_2607_10449.recFc_sumF_top`, `Papers.arxiv_2607_10449.recFy_sumF_top`,
  `Papers.arxiv_2607_10449.recFx_sumF_top`, `Papers.arxiv_2607_10449.recFx2_sumF_top`,
  `Papers.arxiv_2607_10449.recFy2_sumF_top`: WZ recurrences for `sumF_top`.
- `Papers.arxiv_2607_10449.sumI_top_zero_eq`, `Papers.arxiv_2607_10449.sumI_top_one_eq`,
  `Papers.arxiv_2607_10449.sumF_top_zero_eq`, `Papers.arxiv_2607_10449.sumF_top_one_eq`:
  exact closed-form evaluations at $(0, 0, 0, 0, 0)$ and $(1, 0, 0, 0, 0)$ ($n \ge 1$).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- `sumF_top` WZ recurrences (`main.tex` lines 511--576): `recFa_sumF_top`, `recFb_sumF_top`,
  `recFc_sumF_top`, `recFy_sumF_top`, `recFx_sumF_top`, `recFx2_sumF_top`, `recFy2_sumF_top`.
- Base-case closed forms (`main.tex` lines 577--597): `sumI_top_zero_eq`, `sumI_top_one_eq`,
  `sumF_top_zero_eq`, `sumF_top_one_eq`.

## Formalization notes

In `main.tex` (`arXiv:2607.10449v2`, lines 522 and 533), the prose
expressions for the WZ certificates $R_{F,a}$ and $R_{F,b}$ print dummy variable $k$ in place of
the summation variable $s$ of $F_{a,b,c,x,y}(a+2n; n)$; the proofs of `recFa_sumF_top` and
`recFb_sumF_top` use $s$.
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### WZ Certificates and Recurrences for `sumF_top` -/

private theorem sumF_top_eq_Icc_of_le {a b c M : ℤ} {n : ℕ} (hM : a + 2 * (n : ℤ) ≤ M) (x y : ℤ) :
    sumF_top a b c x y n = ∑ s ∈ Icc (1 : ℤ) M, termF_top a b c x y n s := by
  rw [sumF_top_eq_sum_Icc]
  exact sum_subset (Icc_subset_Icc_right hM) fun s hs hnot ↦ by
    rw [mem_Icc] at hs hnot; exact termF_top_of_gt (by omega)

private theorem recFa_poly (aq bq cq nq xq yq sq F0 F1 F2 F2p : ℚ)
    (ha0 : (aq + 1 + 2 * nq - sq) * F1 = (aq + 2 * nq) * F0)
    (ha1 : (aq + 2 + 2 * nq - sq) * F2 = (aq + 1 + 2 * nq) * F1)
    (hstep : sq * (bq + cq + 4 * nq + sq) * (bq + sq - xq) * F2p =
      -(aq + 2 + 2 * nq - sq) * (bq + 2 * nq + sq) * (bq + 2 * nq + sq - xq + yq) * F2) :
    (aq + 2 * nq + 1) *
      (((aq + 2 * nq) * (-1 + aq + cq + 2 * nq - yq)) * F0 +
       (-aq - 2 * aq ^ 2 - 2 * aq * bq - cq - 2 * aq * cq - bq * cq - 2 * nq - 12 * aq * nq -
        4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 + aq * xq + cq * xq + 4 * nq * xq +
        yq + aq * yq + bq * yq + 4 * nq * yq) * F1 +
       ((1 + aq + bq + cq + 6 * nq) * (1 + aq + bq + 2 * nq - xq)) * F2) =
      (sq + 1 - 1) * (bq + cq + (sq + 1) + 4 * nq - 1) * (1 - bq - (sq + 1) + xq) * F2p -
      (sq - 1) * (bq + cq + sq + 4 * nq - 1) * (1 - bq - sq + xq) * F2 := by
  have h1 : (aq + 2 * nq) * F0 = (aq + 1 + 2 * nq - sq) * F1 := ha0.symm
  have h2 : (aq + 1 + 2 * nq) * F1 = (aq + 2 + 2 * nq - sq) * F2 := ha1.symm
  have hrem :
      ((-1 + aq + cq + 2 * nq - yq) * (aq + 1 + 2 * nq - sq) +
        (-aq - 2 * aq ^ 2 - 2 * aq * bq - cq - 2 * aq * cq - bq * cq - 2 * nq - 12 * aq * nq -
         4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 + aq * xq + cq * xq + 4 * nq * xq +
         yq + aq * yq + bq * yq + 4 * nq * yq)) * (aq + 2 + 2 * nq - sq) +
      (aq + 2 * nq + 1) * ((1 + aq + bq + cq + 6 * nq) * (1 + aq + bq + 2 * nq - xq)) =
      (aq + 2 + 2 * nq - sq) * (bq + 2 * nq + sq) * (bq + 2 * nq + sq - xq + yq) -
      (sq - 1) * (bq + cq + sq + 4 * nq - 1) * (1 - bq - sq + xq) := by ring
  calc
    _ = (aq + 2 * nq + 1) * (-1 + aq + cq + 2 * nq - yq) * ((aq + 2 * nq) * F0) +
        (aq + 2 * nq + 1) *
          (-aq - 2 * aq ^ 2 - 2 * aq * bq - cq - 2 * aq * cq - bq * cq - 2 * nq - 12 * aq * nq -
           4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 + aq * xq + cq * xq + 4 * nq * xq +
           yq + aq * yq + bq * yq + 4 * nq * yq) * F1 +
        (aq + 2 * nq + 1) * ((1 + aq + bq + cq + 6 * nq) * (1 + aq + bq + 2 * nq - xq)) * F2 :=
      by ring
    _ = ((-1 + aq + cq + 2 * nq - yq) * (aq + 1 + 2 * nq - sq) +
          (-aq - 2 * aq ^ 2 - 2 * aq * bq - cq - 2 * aq * cq - bq * cq - 2 * nq - 12 * aq * nq -
           4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 + aq * xq + cq * xq + 4 * nq * xq +
           yq + aq * yq + bq * yq + 4 * nq * yq)) * ((aq + 1 + 2 * nq) * F1) +
        (aq + 2 * nq + 1) * ((1 + aq + bq + cq + 6 * nq) * (1 + aq + bq + 2 * nq - xq)) * F2 :=
      by rw [h1]; ring
    _ = (((-1 + aq + cq + 2 * nq - yq) * (aq + 1 + 2 * nq - sq) +
          (-aq - 2 * aq ^ 2 - 2 * aq * bq - cq - 2 * aq * cq - bq * cq - 2 * nq - 12 * aq * nq -
           4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 + aq * xq + cq * xq + 4 * nq * xq +
           yq + aq * yq + bq * yq + 4 * nq * yq)) * (aq + 2 + 2 * nq - sq) +
        (aq + 2 * nq + 1) * ((1 + aq + bq + cq + 6 * nq) * (1 + aq + bq + 2 * nq - xq))) * F2 :=
      by rw [h2]; ring
    _ = -(-(aq + 2 + 2 * nq - sq) * (bq + 2 * nq + sq) * (bq + 2 * nq + sq - xq + yq) * F2) -
        (sq - 1) * (bq + cq + sq + 4 * nq - 1) * (1 - bq - sq + xq) * F2 := by
      rw [hrem]; ring
    _ = (sq + 1 - 1) * (bq + cq + (sq + 1) + 4 * nq - 1) * (1 - bq - (sq + 1) + xq) * F2p -
        (sq - 1) * (bq + cq + sq + 4 * nq - 1) * (1 - bq - sq + xq) * F2 := by
      rw [← hstep]; ring

/-- Three-term recurrence in $a$ for `sumF_top` (`main.tex` lines 515--519, $a, b, c \ge 0$). -/
theorem recFa_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((((a : ℤ) + 2 * n) * (-1 + a + c + 2 * n - y) : ℤ) : ℚ) * sumF_top a b c x y n +
      ((-(a : ℤ) - 2 * a ^ 2 - 2 * a * b - c - 2 * a * c - b * c - 2 * n - 12 * a * n -
        4 * b * n - 4 * c * n - 12 * n ^ 2 + a * x + c * x + 4 * n * x +
        y + a * y + b * y + 4 * n * y : ℤ) : ℚ) * sumF_top (a + 1) b c x y n +
      (((1 + (a : ℤ) + b + c + 6 * n) * (1 + a + b + 2 * n - x) : ℤ) : ℚ) *
        sumF_top (a + 2) b c x y n = 0 := by
  let M : ℤ := (a : ℤ) + 2 + 2 * (n : ℤ)
  have hmult : (((a : ℤ) + 2 * n + 1 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (a : ℤ) + 2 * n + 1 ≠ 0)
  apply mul_left_cancel₀ hmult
  rw [mul_zero, sumF_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a + 2) (M := M) (by omega) x y]
  let G : ℤ → ℚ := fun s ↦ (s - 1 : ℚ) * (((b : ℤ) + c + s + 4 * n - 1 : ℤ) : ℚ) *
    ((1 - (b : ℤ) - s + x : ℤ) : ℚ) * termF_top (a + 2) b c x y n s
  have hcert : ∀ s ∈ Icc (1 : ℤ) M,
      (((a : ℤ) + 2 * n + 1 : ℤ) : ℚ) *
        (((((a : ℤ) + 2 * n) * (-1 + a + c + 2 * n - y) : ℤ) : ℚ) * termF_top a b c x y n s +
          ((-(a : ℤ) - 2 * a ^ 2 - 2 * a * b - c - 2 * a * c - b * c - 2 * n - 12 * a * n -
            4 * b * n - 4 * c * n - 12 * n ^ 2 + a * x + c * x + 4 * n * x +
            y + a * y + b * y + 4 * n * y : ℤ) : ℚ) * termF_top (a + 1) b c x y n s +
          (((1 + (a : ℤ) + b + c + 6 * n) * (1 + a + b + 2 * n - x) : ℤ) : ℚ) *
            termF_top (a + 2) b c x y n s) = G (s + 1) - G s := fun s _ ↦ by
    have ha0 := termF_top_succ_a a (b := b) (c := c) x y n s
    have ha1 := termF_top_succ_a ((a : ℤ) + 1) (b := b) (c := c) x y n s
    have hstep := termF_step_s (b := b) (c := c) x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n s
    rw [show termF b c x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n (s + 1) =
        termF_top ((a : ℤ) + 2) b c x y n (s + 1) from (termF_top_def _ _ _ _ _ _ _).symm,
      show termF b c x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n s =
        termF_top ((a : ℤ) + 2) b c x y n s from (termF_top_def _ _ _ _ _ _ _).symm] at hstep
    rw [show (a : ℤ) + 1 + 1 = (a : ℤ) + 2 by ring] at ha1
    dsimp only [G]
    push_cast at ha0 ha1 hstep ⊢
    exact recFa_poly a b c n x y s (termF_top a b c x y n s)
      (termF_top ((a : ℤ) + 1) b c x y n s) (termF_top ((a : ℤ) + 2) b c x y n s)
      (termF_top ((a : ℤ) + 2) b c x y n (s + 1)) ha0 ha1 hstep
  trans (∑ s ∈ Icc (1 : ℤ) M, (G (s + 1) - G s))
  · simp_rw [mul_sum, ← sum_add_distrib]
    rw [mul_sum]
    exact sum_congr rfl hcert
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termF_top_of_gt (by omega), mul_zero])

private theorem recFb_termF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    (((b : ℤ) + 2 * n + 1 : ℤ) : ℚ) * termF_top (a + 1) (b + 1) c (x + 1) y n s =
      (((a : ℤ) + b + 4 * n + 1 : ℤ) : ℚ) * termF_top (a + 1) b (c + 1) x y n s -
        (((a : ℤ) + 2 * n : ℤ) : ℚ) * termF_top a b (c + 1) x y n s := by
  by_cases hs : 1 ≤ s ∧ s ≤ (a : ℤ) + 1 + 2 * (n : ℤ)
  · have ha := termF_top_succ_a (a : ℤ) (b := b) (c := c + 1) x y n s
    simp only [Nat.cast_add, Nat.cast_one] at ha ⊢
    have hrel : (((a : ℤ) + 1 + 2 * n - s : ℤ) : ℚ) *
          termF_top ((a : ℤ) + 1) b ((c : ℤ) + 1) x y n s =
        (((a : ℤ) + 2 * n : ℤ) : ℚ) * termF_top a b ((c : ℤ) + 1) x y n s := by
      push_cast at ha ⊢; linear_combination ha
    rw [← hrel, termF_top_def, termF_top_def,
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs.1, by omega⟩ h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs.1, by omega⟩ h)]
    have hp1 : (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) *
        pochhammerQ (((b : ℤ) + 1 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat =
        (((b : ℤ) + 2 * (n : ℤ) + s : ℤ) : ℚ) *
          pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat := by
      have h := pochhammerQ_succ_left (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat
      have he1 : (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) + 1 =
          (((b : ℤ) + 1 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      have he2 : (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) + ((s - 1).toNat : ℚ) =
          (((b : ℤ) + 2 * (n : ℤ) + s : ℤ) : ℚ) := by
        rw [show ((s - 1).toNat : ℚ) = ((s - 1 : ℤ) : ℚ) by
          exact_mod_cast Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      rwa [he1, he2] at h
    have heq_b1 : ((b : ℤ) + 1) + 2 * (n : ℤ) + s - (x + 1) + y - 1 =
        (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 := by omega
    have heq_b2 : ((b : ℤ) + 1) + s - (x + 1) - 1 = (b : ℤ) + s - x - 1 := by omega
    have heq_p2 : (((b : ℤ) + 1 + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) =
        (((b : ℤ) + ((c : ℤ) + 1) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
    rw [heq_b1, heq_b2, heq_p2]
    have hd : pochhammerQ (((b : ℤ) + ((c : ℤ) + 1) + 4 * (n : ℤ) + 1 : ℤ) : ℚ)
        (s - 1).toNat ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        termF_denom_ne_zero (b := b) (c := c + 1) (n := n) (s := s)
    field_simp [hd]
    push_cast at hp1 ⊢
    linear_combination
      intBinom ((a : ℤ) + 1 + 2 * (n : ℤ) - 1) (s - 1) *
        intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) * hp1
  · rcases lt_or_ge s 1 with hlt | hge
    · rw [termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, termF_top_of_lt_one hlt]; ring
    · rw [termF_top_of_gt (by omega), termF_top_of_gt (by omega), termF_top_of_gt (by omega)]; ring

/-- Pointwise shift relation `recFb` for `sumF_top`. -/
theorem recFb_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    (((b : ℤ) + 2 * n + 1 : ℤ) : ℚ) * sumF_top (a + 1) (b + 1) c (x + 1) y n =
      (((a : ℤ) + b + 4 * n + 1 : ℤ) : ℚ) * sumF_top (a + 1) b (c + 1) x y n -
        (((a : ℤ) + 2 * n : ℤ) : ℚ) * sumF_top a b (c + 1) x y n := by
  let M : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumF_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) (x + 1) y,
    sumF_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y]
  simp_rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ ↦ recFb_termF_top x y n s

/-- One-step $(a, c) \mapsto (c + 1)$ recurrence for `sumF_top` ($a, b, c \ge 0$). -/
theorem recFc_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((((a : ℤ) + 2 * n) * (b + c + 4 * n + 1) * (a + c + 2 * n - y - 1) : ℤ) : ℚ) *
        sumF_top a b c x y n -
      ((((b : ℤ) + c + 4 * n + 1) * (a + 2 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) *
        sumF_top (a + 1) b c x y n -
      ((((a : ℤ) + 2 * n) * (c + 2 * n) * (c + 2 * n + x - y) : ℤ) : ℚ) *
        sumF_top a b (c + 1) x y n = 0 := by
  let M : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumF_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y]
  simp_rw [mul_sum, ← sum_sub_distrib]
  let G : ℤ → ℚ := fun s ↦ (((b : ℤ) + c + 4 * n + 1 : ℤ) : ℚ) * (s - 1 : ℚ) *
    (((b : ℤ) + s - x - 1 : ℤ) : ℚ) * termF_top (a + 1) b c x y n s
  have hcert : ∀ s ∈ Icc (1 : ℤ) M,
      ((((a : ℤ) + 2 * n) * (b + c + 4 * n + 1) * (a + c + 2 * n - y - 1) : ℤ) : ℚ) *
          termF_top a b c x y n s -
        ((((b : ℤ) + c + 4 * n + 1) * (a + 2 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) *
          termF_top (a + 1) b c x y n s -
        ((((a : ℤ) + 2 * n) * (c + 2 * n) * (c + 2 * n + x - y) : ℤ) : ℚ) *
          termF_top a b (c + 1) x y n s = G (s + 1) - G s := fun s _ ↦ by
    have ha := termF_top_succ_a a (b := b) (c := c) x y n s
    have hc := termF_top_succ_c a (b := b) (c := c) x y n s
    have hstep := termF_top_step_s_c a (b := b) (c := c) x y n s
    rw [show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by omega] at hc hstep
    dsimp only [G]
    push_cast at ha hc hstep ⊢
    let Q : ℚ := (s - 1) + ((a : ℚ) + 2 * n) + ((b : ℚ) - x)
    linear_combination
      ((b : ℚ) + c + 4 * n + 1) * Q * (-ha) +
      ((a : ℚ) + 2 * n) * ((a : ℚ) + c + 2 * n - y - 1 - Q) * (-hc) + (-hstep)
  rw [sum_congr rfl hcert]
  exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
    (by dsimp only [G]; rw [termF_top_of_gt (by omega), mul_zero])

/-- One-step $(a, y) \mapsto (y + 1)$ recurrence for `sumF_top` ($a, b, c \ge 0$). -/
theorem recFy_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    let A : ℤ := a + 2 * n
    let B : ℤ := b + 2 * n
    let C : ℤ := c + 2 * n
    let M : ℤ := A + B + 1 - x + y
    let L : ℤ := A + B + 1
    let R : ℤ := A + b - x
    let S : ℤ := A + B + C
    let Ku : ℤ := -(a + c + 2 * n - y - 2)
    ((A * (-M * L + A * R + A * S + R * S + Ku * M) : ℤ) : ℚ) * sumF_top a b c x y n -
      ((A * R * S : ℤ) : ℚ) * sumF_top (a + 1) b c x y n +
      ((A * (a + c + 2 * n - y - 2) * (2 * n + y + 1) : ℤ) : ℚ) *
        sumF_top a b c x (y + 1) n = 0 := by
  dsimp only
  let N : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumF_top_eq_Icc_of_le (a := a) (M := N) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a + 1) (M := N) (by omega) x y,
    sumF_top_eq_Icc_of_le (a := a) (M := N) (by omega) x (y + 1)]
  let G : ℤ → ℚ := fun s ↦ (s - 1 : ℚ) * (((b : ℤ) + s - x - 1 : ℤ) : ℚ) *
    (((b : ℤ) + c + 4 * n + s - 1 : ℤ) : ℚ) * termF_top (a + 1) b c x y n s
  have hcert : ∀ s ∈ Icc (1 : ℤ) N,
      ((((a : ℤ) + 2 * n) * (-((a + 2 * n + (b + 2 * n) + 1 - x + y) *
          (a + 2 * n + (b + 2 * n) + 1)) +
          (a + 2 * n) * (a + 2 * n + b - x) +
          (a + 2 * n) * (a + 2 * n + (b + 2 * n) + (c + 2 * n)) +
          (a + 2 * n + b - x) * (a + 2 * n + (b + 2 * n) + (c + 2 * n)) +
          -(a + c + 2 * n - y - 2) * (a + 2 * n + (b + 2 * n) + 1 - x + y)) : ℤ) : ℚ) *
          termF_top a b c x y n s -
        ((((a : ℤ) + 2 * n) * (a + 2 * n + b - x) *
          (a + 2 * n + (b + 2 * n) + (c + 2 * n)) : ℤ) : ℚ) * termF_top (a + 1) b c x y n s +
        ((((a : ℤ) + 2 * n) * (a + c + 2 * n - y - 2) * (2 * n + y + 1) : ℤ) : ℚ) *
          termF_top a b c x (y + 1) n s = G (s + 1) - G s := fun s _ ↦ by
    have ha := termF_top_succ_a a (b := b) (c := c) x y n s
    have hy := termF_top_succ_y a (b := b) (c := c) x y n s
    have hstep := termF_step_s (b := b) (c := c) x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n s
    rw [show termF b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n (s + 1) =
        termF_top ((a : ℤ) + 1) b c x y n (s + 1) from (termF_top_def _ _ _ _ _ _ _).symm,
      show termF b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n s =
        termF_top ((a : ℤ) + 1) b c x y n s from (termF_top_def _ _ _ _ _ _ _).symm] at hstep
    dsimp only [G]
    push_cast at ha hy hstep ⊢
    linear_combination
      (-((a : ℚ) + 2 * n + (b + 2 * n) + 1 - x + y) * ((a : ℚ) + 2 * n + (b + 2 * n) + 1) +
        ((a : ℚ) + 2 * n) * ((a : ℚ) + 2 * n + b - x) +
        ((a : ℚ) + 2 * n) * ((a : ℚ) + 2 * n + (b + 2 * n) + (c + 2 * n)) +
        ((a : ℚ) + 2 * n + b - x) * ((a : ℚ) + 2 * n + (b + 2 * n) + (c + 2 * n)) +
        -((a : ℚ) + c + 2 * n - y - 2) * ((a : ℚ) + 2 * n + (b + 2 * n) + 1 - x + y) +
        ((a : ℚ) + c + 2 * n - y - 2) * ((b : ℚ) + 2 * n + s - x + y)) * (-ha) +
      ((a : ℚ) + 2 * n) * ((a : ℚ) + c + 2 * n - y - 2) * hy - hstep
  trans (∑ s ∈ Icc (1 : ℤ) N, (G (s + 1) - G s))
  · simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s hs ↦ by
      have h := hcert s hs; push_cast at h ⊢; linear_combination h
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termF_top_of_gt (by omega), mul_zero])

/-- Pointwise Pascal shift relation `recFx` for `sumF_top`. -/
theorem recFx_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    sumF_top a b c x (y + 1) n = sumF_top a b c x y n + sumF_top a b c (x + 1) (y + 1) n := by
  rw [sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc, ← sum_add_distrib]
  exact sum_congr rfl fun s _ ↦ termF_top_pascal (a : ℤ) x y n s

private theorem recFx2_sumF_top_of_zero {a b c : ℕ} {x y : ℤ} {n : ℕ} (hy0 : 2 * (n : ℤ) + y = 0) :
    ((((-1 + (a : ℤ) + b + 2 * n - x) * (1 + 2 * n + x) : ℤ) : ℚ) * sumF_top a b c x y n +
      ((2 - (a : ℤ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
        a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y -
        2 * x * y : ℤ) : ℚ) * sumF_top a b c (x + 1) y n +
      (((1 + (c : ℤ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y) : ℤ) : ℚ) *
        sumF_top a b c (x + 2) y n) = 0 := by
  let u : ℤ → ℚ := fun s ↦ if 1 ≤ s ∧ s ≤ (a : ℤ) + 2 * n then
    (-1 : ℚ) ^ s.toNat * intBinom ((a : ℤ) + 2 * n - 1) (s - 1) *
      pochhammerQ (((b : ℤ) + 2 * n + 1 : ℤ) : ℚ) (s - 1).toNat /
      pochhammerQ (((b : ℤ) + c + 4 * n + 1 : ℤ) : ℚ) (s - 1).toNat
    else 0
  have intBinom_self_eq_one {k : ℤ} (hk : 0 ≤ k) : intBinom k k = 1 := by
    have h1 : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
    rw [h1, intBinom_natCast, Nat.choose_self, Nat.cast_one]
  have hdiff (x' : ℤ) : sumF_top a b c x' y n - sumF_top a b c (x' + 1) y n =
      u ((x' : ℤ) - b + 1) := by
    rw [sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc, ← sum_sub_distrib]
    have hterm (s : ℤ) (hs : s ∈ Icc (1 : ℤ) ((a : ℤ) + 2 * n)) :
        termF_top a b c x' y n s - termF_top a b c (x' + 1) y n s =
          if s = (x' : ℤ) - b + 1 then u s else 0 := by
      rw [mem_Icc] at hs
      rw [termF_top_def, termF_top_def,
        termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        show (b : ℤ) + 2 * (n : ℤ) + s - x' + y - 1 = (b : ℤ) + s - x' - 1 by omega,
        show (b : ℤ) + 2 * (n : ℤ) + s - (x' + 1) + y - 1 = (b : ℤ) + s - (x' + 1) - 1 by omega]
      by_cases h0 : (b : ℤ) + s - x' - 1 = 0
      · have hs_eq : s = x' - (b : ℤ) + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_eq h), h0,
          show (b : ℤ) + s - (x' + 1) - 1 = -1 by omega]
        simp only [intBinom_zero_right, intBinom_of_neg (by omega : (-1 : ℤ) < 0), mul_one,
          mul_zero, zero_mul, zero_div, sub_zero]
        dsimp only [u]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : s ≠ x' - (b : ℤ) + 1))]
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · have hlt' : (b : ℤ) + s - (x' + 1) - 1 < 0 := by omega
          rw [intBinom_of_neg hlt, intBinom_of_neg hlt']
          simp only [mul_zero, zero_mul, zero_div, sub_self]
        · rw [intBinom_self_eq_one (by omega), intBinom_self_eq_one (by omega), sub_self]
    rw [sum_congr rfl hterm, sum_ite_eq']
    by_cases hmem : (x' : ℤ) - b + 1 ∈ Icc (1 : ℤ) ((a : ℤ) + 2 * n)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      symm; rw [mem_Icc] at hmem; dsimp only [u]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
  have hyq : (y : ℚ) = -2 * (n : ℚ) := by
    have : (2 * (n : ℤ) + y : ℚ) = 0 := by exact_mod_cast hy0
    push_cast at this; linarith
  have hsum_c : ((-1 + (a : ℤ) + b + 2 * n - x : ℤ) : ℚ) * (1 + 2 * n + x : ℚ) +
      ((2 - (a : ℤ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
        a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y - 2 * x * y : ℤ) : ℚ) +
      ((1 + (c : ℤ) + 2 * n + x - y : ℤ) : ℚ) * (-1 + b + 2 * n - x + y : ℚ) = 0 := by
    push_cast; rw [hyq]; ring
  have hu_step (s : ℤ) :
      ((((a : ℤ) + 2 * n - s) * (b + 2 * n + s) : ℤ) : ℚ) * u s +
        ((s * (b + c + 4 * n + s) : ℤ) : ℚ) * u (s + 1) = 0 := by
    have ht := termF_step_s (b := b) (c := c) (b : ℤ) (-2 * (n : ℤ)) ((a : ℤ) + 2 * n) n s
    have hu_eq (k : ℤ) : termF b c (b : ℤ) (-2 * (n : ℤ)) ((a : ℤ) + 2 * n) n k =
        if (b : ℤ) + k - (b : ℤ) - 1 ≥ 0 then u k else 0 := by
      by_cases hk : 1 ≤ k ∧ k ≤ (a : ℤ) + 2 * n
      · rw [termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        dsimp only [u]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (b : ℤ) + k - (b : ℤ) - 1 ≥ 0) h),
          show (b : ℤ) + 2 * (n : ℤ) + k - (b : ℤ) + -2 * (n : ℤ) - 1 = k - 1 by ring,
          show (b : ℤ) + k - (b : ℤ) - 1 = k - 1 by ring,
          intBinom_self_eq_one (by omega), mul_one]
      · rcases lt_or_ge k 1 with hlt | hge
        · rw [termF_of_lt_one hlt,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        · rw [termF_of_gt (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (b : ℤ) + k - (b : ℤ) - 1 ≥ 0) h)]
          dsimp only [u]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    by_cases hs0 : 1 ≤ s
    · rw [hu_eq s, hu_eq (s + 1),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (b : ℤ) + s - (b : ℤ) - 1 ≥ 0) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (b : ℤ) + (s + 1) - (b : ℤ) - 1 ≥ 0) h)]
        at ht
      apply mul_left_cancel₀ (show (s : ℚ) ≠ 0 by exact_mod_cast (by omega : s ≠ 0))
      push_cast at ht ⊢
      linear_combination ht
    · rcases eq_or_lt_of_le (show s ≤ 0 by omega) with rfl | hlt
      · simp [u]
      · dsimp only [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬(1 ≤ s ∧ s ≤ (a : ℤ) + 2 * n))),
          ite_eq_right_iff.mpr
            (fun h ↦ absurd h (by omega : ¬(1 ≤ s + 1 ∧ s + 1 ≤ (a : ℤ) + 2 * n)))]
        ring
  have hd1 := hdiff x
  have hd2 := hdiff (x + 1)
  rw [show x + 1 + 1 = x + 2 by ring] at hd2
  have hus := hu_step (x - b + 1)
  rw [show x - (b : ℤ) + 1 + 1 = x + 1 - (b : ℤ) + 1 by ring] at hus
  push_cast at hd1 hd2 hus ⊢
  calc
    ((-1 + (a : ℚ) + b + 2 * n - x) * (1 + 2 * n + x)) * sumF_top a b c x y n +
      (2 - (a : ℚ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
        a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y - 2 * x * y) *
        sumF_top a b c (x + 1) y n +
      ((1 + (c : ℚ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y)) *
        sumF_top a b c (x + 2) y n
      = ((-1 + (a : ℚ) + b + 2 * n - x) * (1 + 2 * n + x) +
          (2 - (a : ℚ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
            a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y - 2 * x * y) +
          (1 + (c : ℚ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y)) *
          sumF_top a b c (x + 1) y n +
        ((-1 + (a : ℚ) + b + 2 * n - x) * (1 + 2 * n + x)) *
          (sumF_top a b c x y n - sumF_top a b c (x + 1) y n) -
        ((1 + (c : ℚ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y)) *
          (sumF_top a b c (x + 1) y n - sumF_top a b c (x + 2) y n) := by ring
    _ = 0 := by
      have hsc : (-1 + (a : ℚ) + b + 2 * n - x) * (1 + 2 * n + x) +
          (2 - (a : ℚ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
            a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y - 2 * x * y) +
          (1 + (c : ℚ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y) = 0 := by
        push_cast at hsum_c; exact hsum_c
      rw [hsc, zero_mul, zero_add, hd1, hd2, hyq]
      linear_combination hus

/-- Second-order $x$-recurrence for `sumF_top` (`main.tex` lines 560--563, $a, b, c \ge 0$). -/
theorem recFx2_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) *
      ((((-1 + (a : ℤ) + b + 2 * n - x) * (1 + 2 * n + x) : ℤ) : ℚ) * sumF_top a b c x y n +
        ((2 - (a : ℤ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
          a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y -
          2 * x * y : ℤ) : ℚ) * sumF_top a b c (x + 1) y n +
        (((1 + (c : ℤ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y) : ℤ) : ℚ) *
          sumF_top a b c (x + 2) y n) = 0 := by
  by_cases hy0 : 2 * (n : ℤ) + y = 0
  · rw [recFx2_sumF_top_of_zero hy0, mul_zero]
  · have hne : ((2 * (n : ℤ) + y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy0
    apply mul_left_cancel₀ hne
    rw [mul_zero, sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc]
    let M : ℤ := (a : ℤ) + 2 * (n : ℤ)
    let G : ℤ → ℚ := fun s ↦ ((2 * (n : ℤ) + y : ℤ) : ℚ) * (s - 1 : ℚ) *
      (((b : ℤ) + c + s + 4 * n - 1 : ℤ) : ℚ) * ((1 - (b : ℤ) - s + x : ℤ) : ℚ) *
      termF_top a b c x (y - 2) n s
    have hcert : ∀ s ∈ Icc (1 : ℤ) M,
        ((2 * (n : ℤ) + y : ℤ) : ℚ) * (((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) *
          ((((-1 + (a : ℤ) + b + 2 * n - x) * (1 + 2 * n + x) : ℤ) : ℚ) *
              termF_top a b c x y n s +
            ((2 - (a : ℤ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
              a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y -
              2 * x * y : ℤ) : ℚ) * termF_top a b c (x + 1) y n s +
            (((1 + (c : ℤ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y) : ℤ) : ℚ) *
              termF_top a b c (x + 2) y n s)) = G (s + 1) - G s := fun s _ ↦ by
      have hstep := termF_step_s (b := b) (c := c) x (y - 2) ((a : ℤ) + 2 * (n : ℤ)) n s
      rw [show termF b c x (y - 2) ((a : ℤ) + 2 * (n : ℤ)) n (s + 1) =
          termF_top a b c x (y - 2) n (s + 1) from (termF_top_def _ _ _ _ _ _ _).symm,
        show termF b c x (y - 2) ((a : ℤ) + 2 * (n : ℤ)) n s =
          termF_top a b c x (y - 2) n s from (termF_top_def _ _ _ _ _ _ _).symm] at hstep
      have hy_a := termF_top_succ_y a (b := b) (c := c) x (y - 2) n s
      rw [show y - 2 + 1 = y - 1 by ring,
        show ((2 * (n : ℤ) + (y - 2) + 1 : ℤ) : ℚ) = ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) by
          push_cast; ring] at hy_a
      have hy_b := termF_top_succ_y a (b := b) (c := c) x (y - 1) n s
      rw [show y - 1 + 1 = y by ring,
        show ((2 * (n : ℤ) + (y - 1) + 1 : ℤ) : ℚ) = ((2 * (n : ℤ) + y : ℤ) : ℚ) by
          push_cast; ring] at hy_b
      have hpas0 := termF_top_pascal (a : ℤ) (b := b) (c := c) x (y - 1) n s
      have hpas1 := termF_top_pascal (a : ℤ) (b := b) (c := c) (x + 1) (y - 1) n s
      have hpas_m := termF_top_pascal (a : ℤ) (b := b) (c := c) x (y - 2) n s
      rw [show y - 1 + 1 = y by ring] at hpas0 hpas1
      rw [show x + 1 + 1 = x + 2 by ring] at hpas1
      rw [show y - 2 + 1 = y - 1 by ring] at hpas_m
      have hxy1 : ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) * termF_top a b c (x + 1) (y - 1) n s =
          (((b : ℤ) + s - x - 1 : ℤ) : ℚ) * termF_top a b c x (y - 2) n s := by
        push_cast at hy_a hpas_m ⊢
        linear_combination hy_a - (2 * (n : ℚ) + y - 1) * hpas_m
      have hx2_eq : ((2 * (n : ℤ) + y : ℤ) : ℚ) * ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) *
          termF_top a b c (x + 2) y n s =
          (((b : ℤ) + s - x - 2 : ℤ) : ℚ) * (((b : ℤ) + s - x - 1 : ℤ) : ℚ) *
          termF_top a b c x (y - 2) n s := by
        have hy_b1 := termF_top_succ_y a (b := b) (c := c) (x + 1) (y - 1) n s
        rw [show y - 1 + 1 = y by ring,
          show ((2 * (n : ℤ) + (y - 1) + 1 : ℤ) : ℚ) = ((2 * (n : ℤ) + y : ℤ) : ℚ) by
            push_cast; ring] at hy_b1
        have hstep2 : ((2 * (n : ℤ) + y : ℤ) : ℚ) * termF_top a b c (x + 2) y n s =
            (((b : ℤ) + s - x - 2 : ℤ) : ℚ) * termF_top a b c (x + 1) (y - 1) n s := by
          push_cast at hy_b1 hpas1 ⊢
          linear_combination hy_b1 - (2 * (n : ℚ) + y) * hpas1
        push_cast at hstep2 hxy1 ⊢
        linear_combination (2 * (n : ℚ) + y - 1) * hstep2 + ((b : ℚ) + s - x - 2) * hxy1
      have hx1_eq : ((2 * (n : ℤ) + y : ℤ) : ℚ) * ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) *
          termF_top a b c (x + 1) y n s =
          (((b : ℤ) + 2 * n + s - x + y - 2 : ℤ) : ℚ) * (((b : ℤ) + s - x - 1 : ℤ) : ℚ) *
          termF_top a b c x (y - 2) n s := by
        have hstep1 : ((2 * (n : ℤ) + y : ℤ) : ℚ) * termF_top a b c (x + 1) y n s =
            (((b : ℤ) + s - x - 1 : ℤ) : ℚ) * termF_top a b c x (y - 1) n s := by
          push_cast at hy_b hpas0 ⊢
          linear_combination hy_b - (2 * (n : ℚ) + y) * hpas0
        push_cast at hstep1 hy_a ⊢
        linear_combination (2 * (n : ℚ) + y - 1) * hstep1 + ((b : ℚ) + s - x - 1) * hy_a
      have hx0_eq : ((2 * (n : ℤ) + y : ℤ) : ℚ) * ((2 * (n : ℤ) + y - 1 : ℤ) : ℚ) *
          termF_top a b c x y n s =
          (((b : ℤ) + 2 * n + s - x + y - 1 : ℤ) : ℚ) *
            (((b : ℤ) + 2 * n + s - x + y - 2 : ℤ) : ℚ) * termF_top a b c x (y - 2) n s := by
        push_cast at hy_b hy_a ⊢
        linear_combination (2 * (n : ℚ) + y - 1) * hy_b + ((b : ℚ) + 2 * n + s - x + y - 1) * hy_a
      dsimp only [G]
      push_cast at hx0_eq hx1_eq hx2_eq hstep ⊢
      linear_combination
        ((-1 + (a : ℚ) + b + 2 * n - x) * (1 + 2 * n + x)) * hx0_eq +
        (2 - (a : ℚ) - 2 * b + c - b * c - 2 * n - 4 * b * n - 4 * n ^ 2 + 4 * x -
          a * x - 2 * b * x + c * x + 2 * x ^ 2 - 3 * y + a * y + b * y - 2 * x * y) * hx1_eq +
        ((1 + (c : ℚ) + 2 * n + x - y) * (-1 + b + 2 * n - x + y)) * hx2_eq +
        (2 * (n : ℚ) + y) * hstep
    trans (∑ s ∈ Icc (1 : ℤ) M, (G (s + 1) - G s))
    · simp_rw [mul_sum, ← sum_add_distrib]
      rw [mul_sum, mul_sum]
      exact sum_congr rfl hcert
    · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
        (by dsimp only [G]; rw [termF_top_of_gt (by omega), mul_zero])

/-- Second-order $y$-recurrence for `sumF_top` (`main.tex` lines 569--572, $a, b, c \ge 0$). -/
theorem recFy2_sumF_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((1 + 2 * (n : ℤ) + y : ℤ) : ℚ) *
      ((((-1 + (c : ℤ) + 2 * n + x - y) * (1 + b + 2 * n - x + y) : ℤ) : ℚ) *
          sumF_top a b c x y n +
        ((6 - (a : ℤ) + 2 * b - 3 * c - b * c + 2 * n - 4 * c * n - 4 * n ^ 2 - 4 * x +
          a * x + c * x + 7 * y - a * y + b * y - 2 * c * y - 2 * x * y +
          2 * y ^ 2 : ℤ) : ℚ) * sumF_top a b c x (y + 1) n +
        (((-3 + (a : ℤ) + c + 2 * n - y) * (2 + 2 * n + y) : ℤ) : ℚ) *
          sumF_top a b c x (y + 2) n) = 0 := by
  let M : ℤ := (a : ℤ) + 2 * (n : ℤ)
  rw [sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc, sumF_top_eq_sum_Icc]
  let G : ℤ → ℚ := fun s ↦ (s - 1 : ℚ) * (((b : ℤ) + c + s + 4 * n - 1 : ℤ) : ℚ) *
    ((1 - (b : ℤ) - s + x : ℤ) : ℚ) * termF_top a b c x y n s
  have hcert : ∀ s ∈ Icc (1 : ℤ) M,
      ((1 + 2 * (n : ℤ) + y : ℤ) : ℚ) *
        ((((-1 + (c : ℤ) + 2 * n + x - y) * (1 + b + 2 * n - x + y) : ℤ) : ℚ) *
            termF_top a b c x y n s +
          ((6 - (a : ℤ) + 2 * b - 3 * c - b * c + 2 * n - 4 * c * n - 4 * n ^ 2 - 4 * x +
            a * x + c * x + 7 * y - a * y + b * y - 2 * c * y - 2 * x * y +
            2 * y ^ 2 : ℤ) : ℚ) * termF_top a b c x (y + 1) n s +
          (((-3 + (a : ℤ) + c + 2 * n - y) * (2 + 2 * n + y) : ℤ) : ℚ) *
            termF_top a b c x (y + 2) n s) = G (s + 1) - G s := fun s _ ↦ by
    have hy0 := termF_top_succ_y a (b := b) (c := c) x y n s
    have hy1 := termF_top_succ_y a (b := b) (c := c) x (y + 1) n s
    have hstep := termF_step_s (b := b) (c := c) x y ((a : ℤ) + 2 * (n : ℤ)) n s
    rw [show termF b c x y ((a : ℤ) + 2 * (n : ℤ)) n (s + 1) =
        termF_top a b c x y n (s + 1) from (termF_top_def _ _ _ _ _ _ _).symm,
      show termF b c x y ((a : ℤ) + 2 * (n : ℤ)) n s =
        termF_top a b c x y n s from (termF_top_def _ _ _ _ _ _ _).symm] at hstep
    rw [show y + 1 + 1 = y + 2 by ring] at hy1
    dsimp only [G]
    push_cast at hy0 hy1 hstep ⊢
    linear_combination
      (6 - (a : ℚ) + 2 * b - 3 * c - b * c + 2 * n - 4 * c * n - 4 * n ^ 2 - 4 * x +
        a * x + c * x + 7 * y - a * y + b * y - 2 * c * y - 2 * x * y + 2 * y ^ 2 +
        (-3 + (a : ℚ) + c + 2 * n - y) * ((b : ℚ) + 2 * n + s - x + y + 1)) * hy0 +
      (-3 + (a : ℚ) + c + 2 * n - y) * (1 + 2 * (n : ℚ) + y) * hy1 + hstep
  trans (∑ s ∈ Icc (1 : ℤ) M, (G (s + 1) - G s))
  · simp_rw [mul_sum, ← sum_add_distrib]
    rw [mul_sum]
    exact sum_congr rfl hcert
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termF_top_of_gt (by omega), mul_zero])


/-! ### Exact Closed-Form Evaluations at $(0, 0, 0, 0, 0)$ and $(1, 0, 0, 0, 0)$ -/

private theorem step_rel3 {S0 S1 S2 sc C0 C1 C2 D0 N0 D1 N1 D2 N2 : ℚ}
    (hrec : C0 * S0 + C1 * S1 + C2 * S2 = 0)
    (h0 : D0 * S0 = N0 * sc) (h1 : D1 * S1 = N1 * sc)
    (hne : D0 * D1 * C2 ≠ 0)
    (hpoly : D1 * D2 * C0 * N0 + D0 * D2 * C1 * N1 + D0 * D1 * C2 * N2 = 0) :
    D2 * S2 = N2 * sc := by
  apply mul_left_cancel₀ hne
  linear_combination D0 * D1 * D2 * hrec - D1 * D2 * C0 * h0 - D0 * D2 * C1 * h1 - sc * hpoly

private theorem relI_a (a : ℕ) (a0 a1 a2 : ℤ) (h0 : a0 = a) (h1 : a1 = (a : ℤ) + 1)
    (h2 : a2 = (a : ℤ) + 2) (m : ℕ) :
    (((a : ℚ) + 6 + 6 * (m : ℚ)) * ((a : ℚ) + 2 + 2 * (m : ℚ))) * sumI_top a0 0 0 0 0 (m + 1) +
      (-1 - 2 * (a : ℚ) - 2 * (a : ℚ) ^ 2 - (6 + 12 * (a : ℚ)) * ((m : ℚ) + 1) -
        12 * ((m : ℚ) + 1) ^ 2) * sumI_top a1 0 0 0 0 (m + 1) +
      ((3 + (a : ℚ) + 2 * (m : ℚ)) ^ 2) * sumI_top a2 0 0 0 0 (m + 1) = 0 := by
  subst h0; subst h1; subst h2
  have h := repaired_arec_sumI_top (a := a) (b := 0) (c := 0) 0 0 (m + 1)
  push_cast at h ⊢; linear_combination h

private theorem relI_b (a b : ℕ) (a0 a1 b0 b1 : ℤ) (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1)
    (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1) (m : ℕ) :
    (-(((a : ℚ) + (b : ℚ) + 6 + 6 * (m : ℚ)) * ((a : ℚ) + (b : ℚ) + 2 + 2 * (m : ℚ)))) *
        sumI_top a0 b0 0 0 0 (m + 1) +
      (((a : ℚ) + 2 + 2 * (m : ℚ)) ^ 2) * sumI_top a1 b0 0 0 0 (m + 1) +
      (((b : ℚ) + 2 + 2 * (m : ℚ)) * ((b : ℚ) + 3 + 2 * (m : ℚ))) *
        sumI_top a0 b1 0 0 0 (m + 1) = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1
  have h := recIb_sumI_top (a := a) (b := b) (c := 0) 0 0 (m + 1)
  push_cast at h ⊢; linear_combination -h

private theorem relI_x (a : ℕ) (a0 a1 : ℤ) (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (m : ℕ) :
    let A := (a : ℚ) + 2 + 2 * (m : ℚ)
    let S := (a : ℚ) + 10 + 6 * (m : ℚ)
    let M := (a : ℚ) + 4 + 4 * (m : ℚ)
    let L := (a : ℚ) + 5 + 4 * (m : ℚ)
    let Ku := -((a : ℚ) + 5 + 2 * (m : ℚ))
    (S * (-M * L + A * S + A * A + S * A + Ku * M)) * sumI_top a0 4 0 0 0 (m + 1) +
      (-(A * S * A)) * sumI_top a1 4 0 0 0 (m + 1) +
      (S * ((a : ℚ) + 5 + 2 * (m : ℚ)) * (2 + 2 * (m : ℚ))) *
        sumI_top a0 4 0 1 0 (m + 1) = 0 := by
  subst ha0; subst ha1; dsimp only
  have h := recIx_sumI_top (a := a) (b := 4) (c := 0) 0 0 (m + 1)
  dsimp only at h; simp only [zero_add] at h
  push_cast at h ⊢; linear_combination h

private theorem relI_x2 (a : ℕ) (a0 : ℤ) (ha0 : a0 = a) (m : ℕ) :
    ((2 + 2 * (m : ℚ)) * (2 + 2 * (m : ℚ)) * (6 + 2 * (m : ℚ))) *
        sumI_top a0 4 0 0 0 (m + 1) +
      ((2 + 2 * (m : ℚ)) * (-3 - 14 * ((m : ℚ) + 1) - 4 * ((m : ℚ) + 1) ^ 2)) *
        sumI_top a0 4 0 1 0 (m + 1) +
      ((2 + 2 * (m : ℚ)) * ((a : ℚ) + 4 + 2 * (m : ℚ)) * (3 + 2 * (m : ℚ))) *
        sumI_top a0 4 0 2 0 (m + 1) = 0 := by
  subst ha0
  have h := recIx2_sumI_top (a := a) (b := 4) (c := 0) 0 0 (m + 1)
  simp only [zero_add] at h
  push_cast at h ⊢; linear_combination h

private theorem relI_c (a b c : ℕ) (a0 a1 b0 b1 c0 c1 y0 y1 : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (hy : y1 = y0 + 1) (m : ℕ) :
    ((a : ℚ) + (b : ℚ) + (c : ℚ) + 7 + 6 * (m : ℚ)) * sumI_top a0 b1 c0 2 y0 (m + 1) +
      (-((a : ℚ) + (c : ℚ) + 5 + 4 * (m : ℚ))) * sumI_top a1 b1 c0 2 y0 (m + 1) +
      ((c : ℚ) + 3 + 2 * (m : ℚ)) * sumI_top a1 b0 c1 2 y1 (m + 1) = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hc0; subst hc1; subst hy
  have h := recIc_sumI_top (a := a) (b := b) (c := c) 2 y0 (m + 1)
  push_cast at h ⊢; linear_combination h

private theorem scaleI_succ_rel (m : ℕ) :
    (((m : ℚ) + 2) ^ 3) * scaleI (m + 2) =
      -((3 * (m : ℚ) + 5) * (3 * (m : ℚ) + 6) * (3 * (m : ℚ) + 7)) * scaleI (m + 1) := by
  rw [scaleI_def (m + 2), scaleI_def (m + 1),
    show 3 * (m + 2) + 1 = (3 * (m + 1) + 1) + 1 + 1 + 1 by omega,
    show m + 2 = (m + 1) + 1 by omega, pow_succ (-1 : ℚ) (m + 1)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (Nat.factorial (m + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf]; ring

private theorem sumI_top_step_b3 (m : ℕ)
    (h_0_0_0_0_0 : (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1))
    (h_1_0_0_0_0 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1)) :
    (12 + 20 * (m : ℚ) + 11 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 0 3 0 0 0 (m + 1) =
      (1 + 2 * (m : ℚ) + (m : ℚ) ^ 2) * scaleI (m + 1) ∧
    (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 1 3 0 0 0 (m + 1) =
      (m : ℚ) * scaleI (m + 1) ∧
    (12 + 20 * (m : ℚ) + 11 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 2 3 0 0 0 (m + 1) =
      (-5 - 3 * (m : ℚ)) * scaleI (m + 1) ∧
    (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 3 3 0 0 0 (m + 1) =
      (-35 - 31 * (m : ℚ) - 6 * (m : ℚ) ^ 2) * scaleI (m + 1) ∧
    (30 + 47 * (m : ℚ) + 24 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 4 3 0 0 0 (m + 1) =
      (-105 - 93 * (m : ℚ) - 18 * (m : ℚ) ^ 2) * scaleI (m + 1) ∧
    (135 + 234 * (m : ℚ) + 147 * (m : ℚ) ^ 2 + 40 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^ 4) *
      sumI_top 5 3 0 0 0 (m + 1) =
      (-945 - 1047 * (m : ℚ) - 348 * (m : ℚ) ^ 2 - 36 * (m : ℚ) ^ 3) * scaleI (m + 1) := by
  have h_2_0_0_0_0 : (24 + 34 * (m : ℚ) + 12 * (m : ℚ) ^ 2) * sumI_top 2 0 0 0 0 (m + 1) = (-5 -
      4 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_a 0 0 1 2 rfl rfl rfl m) h_0_0_0_0_0 h_1_0_0_0_0 (by positivity) (by ring)
  have h_3_0_0_0_0 : (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 3 0 0 0
      0 (m + 1) = (-7 - 8 * (m : ℚ) - 2 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_a 1 1 2 3 rfl rfl rfl m) h_1_0_0_0_0 h_2_0_0_0_0 (by positivity) (by ring)
  have h_4_0_0_0_0 : (40 + 56 * (m : ℚ) + 26 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 4 0 0 0
      0 (m + 1) = (-15 - 14 * (m : ℚ) - 2 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_a 2 2 3 4 rfl rfl rfl m) h_2_0_0_0_0 h_3_0_0_0_0 (by positivity) (by ring)
  have h_5_0_0_0_0 : (360 + 744 * (m : ℚ) + 610 * (m : ℚ) ^ 2 + 248 * (m : ℚ) ^ 3 + 50 * (m : ℚ)
      ^ 4 + 4 * (m : ℚ) ^ 5) * sumI_top 5 0 0 0 0 (m + 1) = (-165 - 269 * (m : ℚ) - 137 * (m :
      ℚ) ^ 2 - 21 * (m : ℚ) ^ 3) * scaleI (m + 1) :=
    step_rel3 (relI_a 3 3 4 5 rfl rfl rfl m) h_3_0_0_0_0 h_4_0_0_0_0 (by positivity) (by ring)
  have h_6_0_0_0_0 : (2520 + 5928 * (m : ℚ) + 5758 * (m : ℚ) ^ 2 + 2956 * (m : ℚ) ^ 3 + 846 * (m
      : ℚ) ^ 4 + 128 * (m : ℚ) ^ 5 + 8 * (m : ℚ) ^ 6) * sumI_top 6 0 0 0 0 (m + 1) = (-1365 -
      2629 * (m : ℚ) - 1661 * (m : ℚ) ^ 2 - 305 * (m : ℚ) ^ 3 + 44 * (m : ℚ) ^ 4 + 12 * (m : ℚ)
      ^ 5) * scaleI (m + 1) :=
    step_rel3 (relI_a 4 4 5 6 rfl rfl rfl m) h_4_0_0_0_0 h_5_0_0_0_0 (by positivity) (by ring)
  have h_7_0_0_0_0 : (20160 + 47424 * (m : ℚ) + 47324 * (m : ℚ) ^ 2 + 25982 * (m : ℚ) ^ 3 + 8480
      * (m : ℚ) ^ 4 + 1646 * (m : ℚ) ^ 5 + 176 * (m : ℚ) ^ 6 + 8 * (m : ℚ) ^ 7) * sumI_top 7 0 0
      0 0 (m + 1) = (-12600 - 24195 * (m : ℚ) - 14541 * (m : ℚ) ^ 2 - 1311 * (m : ℚ) ^ 3 + 1515
      * (m : ℚ) ^ 4 + 456 * (m : ℚ) ^ 5 + 36 * (m : ℚ) ^ 6) * scaleI (m + 1) :=
    step_rel3 (relI_a 5 5 6 7 rfl rfl rfl m) h_5_0_0_0_0 h_6_0_0_0_0 (by positivity) (by ring)
  have h_8_0_0_0_0 : (181440 + 467136 * (m : ℚ) + 520764 * (m : ℚ) ^ 2 + 328486 * (m : ℚ) ^ 3 +
      128284 * (m : ℚ) ^ 4 + 31774 * (m : ℚ) ^ 5 + 4876 * (m : ℚ) ^ 6 + 424 * (m : ℚ) ^ 7 + 16 *
      (m : ℚ) ^ 8) * sumI_top 8 0 0 0 0 (m + 1) = (-128520 - 272997 * (m : ℚ) - 181251 * (m : ℚ)
      ^ 2 - 6057 * (m : ℚ) ^ 3 + 42405 * (m : ℚ) ^ 4 + 18120 * (m : ℚ) ^ 5 + 2796 * (m : ℚ) ^ 6
      + 144 * (m : ℚ) ^ 7) * scaleI (m + 1) :=
    step_rel3 (relI_a 6 6 7 8 rfl rfl rfl m) h_6_0_0_0_0 h_7_0_0_0_0 (by positivity) (by ring)
  have h_0_1_0_0_0 : ((1 : ℚ)) * sumI_top 0 1 0 0 0 (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_b 0 0 0 1 0 1 rfl rfl rfl rfl m) h_0_0_0_0_0 h_1_0_0_0_0 (by positivity) (by
      ring)
  have h_1_1_0_0_0 : (8 + 6 * (m : ℚ)) * sumI_top 1 1 0 0 0 (m + 1) = ((-1 : ℚ)) * scaleI (m +
      1) :=
    step_rel3 (relI_b 1 0 1 2 0 1 rfl rfl rfl rfl m) h_1_0_0_0_0 h_2_0_0_0_0 (by positivity) (by
      ring)
  have h_2_1_0_0_0 : (3 + 2 * (m : ℚ)) * sumI_top 2 1 0 0 0 (m + 1) = ((-1 : ℚ)) * scaleI (m +
      1) :=
    step_rel3 (relI_b 2 0 2 3 0 1 rfl rfl rfl rfl m) h_2_0_0_0_0 h_3_0_0_0_0 (by positivity) (by
      ring)
  have h_3_1_0_0_0 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 3 1 0 0 0 (m + 1) = (-5 - 2
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_b 3 0 3 4 0 1 rfl rfl rfl rfl m) h_3_0_0_0_0 h_4_0_0_0_0 (by positivity) (by
      ring)
  have h_4_1_0_0_0 : (20 + 28 * (m : ℚ) + 13 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 4 1 0 0
      0 (m + 1) = (-20 - 17 * (m : ℚ) - 3 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 4 0 4 5 0 1 rfl rfl rfl rfl m) h_4_0_0_0_0 h_5_0_0_0_0 (by positivity) (by
      ring)
  have h_5_1_0_0_0 : (360 + 744 * (m : ℚ) + 610 * (m : ℚ) ^ 2 + 248 * (m : ℚ) ^ 3 + 50 * (m : ℚ)
      ^ 4 + 4 * (m : ℚ) ^ 5) * sumI_top 5 1 0 0 0 (m + 1) = (-525 - 815 * (m : ℚ) - 435 * (m :
      ℚ) ^ 2 - 91 * (m : ℚ) ^ 3 - 6 * (m : ℚ) ^ 4) * scaleI (m + 1) :=
    step_rel3 (relI_b 5 0 5 6 0 1 rfl rfl rfl rfl m) h_5_0_0_0_0 h_6_0_0_0_0 (by positivity) (by
      ring)
  have h_6_1_0_0_0 : (630 + 1167 * (m : ℚ) + 856 * (m : ℚ) ^ 2 + 311 * (m : ℚ) ^ 3 + 56 * (m :
      ℚ) ^ 4 + 4 * (m : ℚ) ^ 5) * sumI_top 6 1 0 0 0 (m + 1) = (-1260 - 1716 * (m : ℚ) - 726 *
      (m : ℚ) ^ 2 - 90 * (m : ℚ) ^ 3) * scaleI (m + 1) :=
    step_rel3 (relI_b 6 0 6 7 0 1 rfl rfl rfl rfl m) h_6_0_0_0_0 h_7_0_0_0_0 (by positivity) (by
      ring)
  have h_7_1_0_0_0 : (20160 + 47424 * (m : ℚ) + 47324 * (m : ℚ) ^ 2 + 25982 * (m : ℚ) ^ 3 + 8480
      * (m : ℚ) ^ 4 + 1646 * (m : ℚ) ^ 5 + 176 * (m : ℚ) ^ 6 + 8 * (m : ℚ) ^ 7) * sumI_top 7 1 0
      0 0 (m + 1) = (-52920 - 99267 * (m : ℚ) - 67749 * (m : ℚ) ^ 2 - 19239 * (m : ℚ) ^ 3 - 1377
      * (m : ℚ) ^ 4 + 276 * (m : ℚ) ^ 5 + 36 * (m : ℚ) ^ 6) * scaleI (m + 1) :=
    step_rel3 (relI_b 7 0 7 8 0 1 rfl rfl rfl rfl m) h_7_0_0_0_0 h_8_0_0_0_0 (by positivity) (by
      ring)
  clear h_0_0_0_0_0 h_1_0_0_0_0 h_2_0_0_0_0 h_3_0_0_0_0 h_4_0_0_0_0 h_5_0_0_0_0 h_6_0_0_0_0
    h_7_0_0_0_0 h_8_0_0_0_0
  have h_0_2_0_0_0 : (24 + 46 * (m : ℚ) + 29 * (m : ℚ) ^ 2 + 6 * (m : ℚ) ^ 3) * sumI_top 0 2 0 0
      0 (m + 1) = (1 + 2 * (m : ℚ) + (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 0 1 0 1 1 2 rfl rfl rfl rfl m) h_0_1_0_0_0 h_1_1_0_0_0 (by positivity) (by
      ring)
  have h_1_2_0_0_0 : (12 + 14 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * sumI_top 1 2 0 0 0 (m + 1) = ((-1 :
      ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_b 1 1 1 2 1 2 rfl rfl rfl rfl m) h_1_1_0_0_0 h_2_1_0_0_0 (by positivity) (by
      ring)
  have h_2_2_0_0_0 : (12 + 14 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * sumI_top 2 2 0 0 0 (m + 1) = (-5 -
      2 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_b 2 1 2 3 1 2 rfl rfl rfl rfl m) h_2_1_0_0_0 h_3_1_0_0_0 (by positivity) (by
      ring)
  have h_3_2_0_0_0 : (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 3 2 0 0
      0 (m + 1) = (-25 - 25 * (m : ℚ) - 6 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 3 1 3 4 1 2 rfl rfl rfl rfl m) h_3_1_0_0_0 h_4_1_0_0_0 (by positivity) (by
      ring)
  have h_4_2_0_0_0 : (120 + 248 * (m : ℚ) + 190 * (m : ℚ) ^ 2 + 64 * (m : ℚ) ^ 3 + 8 * (m : ℚ) ^
      4) * sumI_top 4 2 0 0 0 (m + 1) = (-245 - 357 * (m : ℚ) - 166 * (m : ℚ) ^ 2 - 24 * (m : ℚ)
      ^ 3) * scaleI (m + 1) :=
    step_rel3 (relI_b 4 1 4 5 1 2 rfl rfl rfl rfl m) h_4_1_0_0_0 h_5_1_0_0_0 (by positivity) (by
      ring)
  have h_5_2_0_0_0 : (270 + 603 * (m : ℚ) + 528 * (m : ℚ) ^ 2 + 227 * (m : ℚ) ^ 3 + 48 * (m : ℚ)
      ^ 4 + 4 * (m : ℚ) ^ 5) * sumI_top 5 2 0 0 0 (m + 1) = (-945 - 1572 * (m : ℚ) - 918 * (m :
      ℚ) ^ 2 - 219 * (m : ℚ) ^ 3 - 18 * (m : ℚ) ^ 4) * scaleI (m + 1) :=
    step_rel3 (relI_b 5 1 5 6 1 2 rfl rfl rfl rfl m) h_5_1_0_0_0 h_6_1_0_0_0 (by positivity) (by
      ring)
  have h_6_2_0_0_0 : (1890 + 4761 * (m : ℚ) + 4902 * (m : ℚ) ^ 2 + 2645 * (m : ℚ) ^ 3 + 790 * (m
      : ℚ) ^ 4 + 124 * (m : ℚ) ^ 5 + 8 * (m : ℚ) ^ 6) * sumI_top 6 2 0 0 0 (m + 1) = (-10395 -
      20562 * (m : ℚ) - 15180 * (m : ℚ) ^ 2 - 5091 * (m : ℚ) ^ 3 - 744 * (m : ℚ) ^ 4 - 36 * (m :
      ℚ) ^ 5) * scaleI (m + 1) :=
    step_rel3 (relI_b 6 1 6 7 1 2 rfl rfl rfl rfl m) h_6_1_0_0_0 h_7_1_0_0_0 (by positivity) (by
      ring)
  clear h_0_1_0_0_0 h_1_1_0_0_0 h_2_1_0_0_0 h_3_1_0_0_0 h_4_1_0_0_0 h_5_1_0_0_0 h_6_1_0_0_0
    h_7_1_0_0_0
  have h_0_3_0_0_0 : (12 + 20 * (m : ℚ) + 11 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 0 3 0 0
      0 (m + 1) = (1 + 2 * (m : ℚ) + (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 0 2 0 1 2 3 rfl rfl rfl rfl m) h_0_2_0_0_0 h_1_2_0_0_0 (by positivity) (by
      ring)
  have h_1_3_0_0_0 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 1 3 0 0 0 (m + 1) = ((m :
      ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_b 1 2 1 2 2 3 rfl rfl rfl rfl m) h_1_2_0_0_0 h_2_2_0_0_0 (by positivity) (by
      ring)
  have h_2_3_0_0_0 : (12 + 20 * (m : ℚ) + 11 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 2 3 0 0
      0 (m + 1) = (-5 - 3 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_b 2 2 2 3 2 3 rfl rfl rfl rfl m) h_2_2_0_0_0 h_3_2_0_0_0 (by positivity) (by
      ring)
  have h_3_3_0_0_0 : (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 3 3 0 0
      0 (m + 1) = (-35 - 31 * (m : ℚ) - 6 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 3 2 3 4 2 3 rfl rfl rfl rfl m) h_3_2_0_0_0 h_4_2_0_0_0 (by positivity) (by
      ring)
  have h_4_3_0_0_0 : (30 + 47 * (m : ℚ) + 24 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 4 3 0 0
      0 (m + 1) = (-105 - 93 * (m : ℚ) - 18 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_b 4 2 4 5 2 3 rfl rfl rfl rfl m) h_4_2_0_0_0 h_5_2_0_0_0 (by positivity) (by
      ring)
  have h_5_3_0_0_0 : (135 + 234 * (m : ℚ) + 147 * (m : ℚ) ^ 2 + 40 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^
      4) * sumI_top 5 3 0 0 0 (m + 1) = (-945 - 1047 * (m : ℚ) - 348 * (m : ℚ) ^ 2 - 36 * (m :
      ℚ) ^ 3) * scaleI (m + 1) :=
    step_rel3 (relI_b 5 2 5 6 2 3 rfl rfl rfl rfl m) h_5_2_0_0_0 h_6_2_0_0_0 (by positivity) (by
      ring)
  exact ⟨h_0_3_0_0_0, h_1_3_0_0_0, h_2_3_0_0_0, h_3_3_0_0_0, h_4_3_0_0_0, h_5_3_0_0_0⟩

private theorem sumI_top_zero_one_step (m : ℕ)
    (h_0_0_0_0_0 : (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1))
    (h_1_0_0_0_0 : (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1)) :
    (24 + 18 * ((m + 1 : ℕ) : ℚ)) * sumI_top 0 0 0 0 0 (m + 2) = (-1 : ℚ) * scaleI (m + 2) ∧
      (8 + 6 * ((m + 1 : ℕ) : ℚ)) * sumI_top 1 0 0 0 0 (m + 2) = (-1 : ℚ) * scaleI (m + 2) := by
  obtain ⟨h_0_3_0_0_0, h_1_3_0_0_0, h_2_3_0_0_0, h_3_3_0_0_0, h_4_3_0_0_0, h_5_3_0_0_0⟩ :=
    sumI_top_step_b3 m h_0_0_0_0_0 h_1_0_0_0_0
  have h_0_4_0_0_0 : (120 + 208 * (m : ℚ) + 134 * (m : ℚ) ^ 2 + 38 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^
      4) * sumI_top 0 4 0 0 0 (m + 1) = (15 + 34 * (m : ℚ) + 23 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3)
      * scaleI (m + 1) :=
    step_rel3 (relI_b 0 3 0 1 3 4 rfl rfl rfl rfl m) h_0_3_0_0_0 h_1_3_0_0_0 (by positivity) (by
      ring)
  have h_1_4_0_0_0 : (120 + 208 * (m : ℚ) + 134 * (m : ℚ) ^ 2 + 38 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^
      4) * sumI_top 1 4 0 0 0 (m + 1) = (15 + 49 * (m : ℚ) + 34 * (m : ℚ) ^ 2 + 6 * (m : ℚ) ^ 3)
      * scaleI (m + 1) :=
    step_rel3 (relI_b 1 3 1 2 3 4 rfl rfl rfl rfl m) h_1_3_0_0_0 h_2_3_0_0_0 (by positivity) (by
      ring)
  have h_2_4_0_0_0 : (360 + 864 * (m : ℚ) + 818 * (m : ℚ) ^ 2 + 382 * (m : ℚ) ^ 3 + 88 * (m : ℚ)
      ^ 4 + 8 * (m : ℚ) ^ 5) * sumI_top 2 4 0 0 0 (m + 1) = (-105 - 23 * (m : ℚ) + 114 * (m : ℚ)
      ^ 2 + 74 * (m : ℚ) ^ 3 + 12 * (m : ℚ) ^ 4) * scaleI (m + 1) :=
    step_rel3 (relI_b 2 3 2 3 3 4 rfl rfl rfl rfl m) h_2_3_0_0_0 h_3_3_0_0_0 (by positivity) (by
      ring)
  have h_3_4_0_0_0 : (180 + 342 * (m : ℚ) + 238 * (m : ℚ) ^ 2 + 72 * (m : ℚ) ^ 3 + 8 * (m : ℚ) ^
      4) * sumI_top 3 4 0 0 0 (m + 1) = (-315 - 279 * (m : ℚ) - 54 * (m : ℚ) ^ 2) * scaleI (m +
      1) :=
    step_rel3 (relI_b 3 3 3 4 3 4 rfl rfl rfl rfl m) h_3_3_0_0_0 h_4_3_0_0_0 (by positivity) (by
      ring)
  have h_4_4_0_0_0 : (180 + 342 * (m : ℚ) + 238 * (m : ℚ) ^ 2 + 72 * (m : ℚ) ^ 3 + 8 * (m : ℚ) ^
      4) * sumI_top 4 4 0 0 0 (m + 1) = (-945 - 1047 * (m : ℚ) - 348 * (m : ℚ) ^ 2 - 36 * (m :
      ℚ) ^ 3) * scaleI (m + 1) :=
    step_rel3 (relI_b 4 3 4 5 3 4 rfl rfl rfl rfl m) h_4_3_0_0_0 h_5_3_0_0_0 (by positivity) (by
      ring)
  clear h_0_3_0_0_0 h_1_3_0_0_0 h_2_3_0_0_0 h_3_3_0_0_0 h_4_3_0_0_0 h_5_3_0_0_0
  have h_0_4_0_1_0 : (20 + 28 * (m : ℚ) + 13 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * sumI_top 0 4 0 1
      0 (m + 1) = ((m : ℚ) + (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_x 0 0 1 rfl rfl m) h_0_4_0_0_0 h_1_4_0_0_0 (by positivity) (by ring)
  have h_1_4_0_1_0 : (40 + 56 * (m : ℚ) + 26 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 1 4 0 1
      0 (m + 1) = (-15 - 9 * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_x 1 1 2 rfl rfl m) h_1_4_0_0_0 h_2_4_0_0_0 (by positivity) (by ring)
  have h_2_4_0_1_0 : (60 + 124 * (m : ℚ) + 95 * (m : ℚ) ^ 2 + 32 * (m : ℚ) ^ 3 + 4 * (m : ℚ) ^
      4) * sumI_top 2 4 0 1 0 (m + 1) = (-85 - 116 * (m : ℚ) - 49 * (m : ℚ) ^ 2 - 6 * (m : ℚ) ^
      3) * scaleI (m + 1) :=
    step_rel3 (relI_x 2 2 3 rfl rfl m) h_2_4_0_0_0 h_3_4_0_0_0 (by positivity) (by ring)
  have h_3_4_0_1_0 : (30 + 47 * (m : ℚ) + 24 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 3 4 0 1
      0 (m + 1) = (-105 - 93 * (m : ℚ) - 18 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_x 3 3 4 rfl rfl m) h_3_4_0_0_0 h_4_4_0_0_0 (by positivity) (by ring)
  have h_0_4_0_2_0 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 0 4 0 2 0 (m + 1) = (-1 - (m
      : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_x2 0 0 rfl m) h_0_4_0_0_0 h_0_4_0_1_0 (by positivity) (by ring)
  have h_1_4_0_2_0 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 1 4 0 2 0 (m + 1) = (-5 - 3
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_x2 1 1 rfl m) h_1_4_0_0_0 h_1_4_0_1_0 (by positivity) (by ring)
  have h_2_4_0_2_0 : (24 + 40 * (m : ℚ) + 22 * (m : ℚ) ^ 2 + 4 * (m : ℚ) ^ 3) * sumI_top 2 4 0 2
      0 (m + 1) = (-35 - 41 * (m : ℚ) - 12 * (m : ℚ) ^ 2) * scaleI (m + 1) :=
    step_rel3 (relI_x2 2 2 rfl m) h_2_4_0_0_0 h_2_4_0_1_0 (by positivity) (by ring)
  have h_3_4_0_2_0 : (6 + 7 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 3 4 0 2 0 (m + 1) = (-15 - 9
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_x2 3 3 rfl m) h_3_4_0_0_0 h_3_4_0_1_0 (by positivity) (by ring)
  have h_1_3_1_2_1 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 1 3 1 2 1 (m + 1) = (-5 - 3
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_c 0 3 0 0 1 3 4 0 1 0 1 rfl rfl rfl rfl rfl rfl rfl m) h_0_4_0_2_0
      h_1_4_0_2_0 (by positivity) (by ring)
  have h_2_3_1_2_1 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 2 3 1 2 1 (m + 1) = (-5 - 3
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_c 1 3 0 1 2 3 4 0 1 0 1 rfl rfl rfl rfl rfl rfl rfl m) h_1_4_0_2_0
      h_2_4_0_2_0 (by positivity) (by ring)
  have h_3_3_1_2_1 : ((1 : ℚ)) * sumI_top 3 3 1 2 1 (m + 1) = (0 : ℚ) * scaleI (m + 1) :=
    step_rel3 (relI_c 2 3 0 2 3 3 4 0 1 0 1 rfl rfl rfl rfl rfl rfl rfl m) h_2_4_0_2_0
      h_3_4_0_2_0 (by positivity) (by ring)
  have h_2_2_2_2_2 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 2 2 2 2 2 (m + 1) = (5 + 3 *
      (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_c 1 2 1 1 2 2 3 1 2 1 2 rfl rfl rfl rfl rfl rfl rfl m) h_1_3_1_2_1
      h_2_3_1_2_1 (by positivity) (by ring)
  have h_3_2_2_2_2 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumI_top 3 2 2 2 2 (m + 1) = (15 + 9
      * (m : ℚ)) * scaleI (m + 1) :=
    step_rel3 (relI_c 2 2 1 2 3 2 3 1 2 1 2 rfl rfl rfl rfl rfl rfl rfl m) h_2_3_1_2_1
      h_3_3_1_2_1 (by positivity) (by ring)
  have hz : sumI_top 0 0 0 0 0 (m + 2) = sumI_top 2 2 2 2 2 (m + 1) := by
    rw [sumI_top_def, zero_add, sumI_zero_succ_n, ← sumI_top_def]
  have ho : sumI_top 1 0 0 0 0 (m + 2) = sumI_top 3 2 2 2 2 (m + 1) := by
    rw [sumI_top_def, sumI_one_succ_n, ← sumI_top_def]
  have hsc := scaleI_succ_rel m
  have hden1 : ((m : ℚ) + 2) ^ 3 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hden1
    rw [hz]; push_cast
    linear_combination (3 * (m : ℚ) + 6) * (3 * (m : ℚ) + 7) * h_2_2_2_2_2 + hsc
  · apply mul_left_cancel₀ hden1
    rw [ho]; push_cast
    linear_combination ((m : ℚ) + 2) * (3 * (m : ℚ) + 7) * h_3_2_2_2_2 + hsc

private theorem sumI_top_zero_one_closed (m : ℕ) :
    (24 + 18 * (m : ℚ)) * sumI_top 0 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) ∧
      (8 + 6 * (m : ℚ)) * sumI_top 1 0 0 0 0 (m + 1) = (-1 : ℚ) * scaleI (m + 1) := by
  induction m with
  | zero =>
    have hs0 : sumI_top 0 0 0 0 0 1 = 1 := by
      rw [sumI_top_eq_sum_Icc, show Icc (1 : ℤ) (0 + 2 * ((1 : ℕ) : ℤ)) = {1, 2} by
        ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega, sum_pair (by decide)]
      simp only [termI_top_def, termI_def]
      norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
    have hs1 : sumI_top 1 0 0 0 0 1 = 3 := by
      rw [sumI_top_eq_sum_Icc, show Icc (1 : ℤ) (1 + 2 * ((1 : ℕ) : ℤ)) = {1, 2, 3} by
        ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega,
        sum_insert (by decide), sum_pair (by decide)]
      simp only [termI_top_def, termI_def]
      norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
    have hsc1 : scaleI 1 = -24 := by rw [scaleI_def]; norm_num
    rw [hs0, hs1, hsc1]; norm_num
  | succ m ih => exact sumI_top_zero_one_step m ih.1 ih.2

/-- Closed-form evaluation $I_{0,0,0,0,0}(2n; n) = -\frac{1}{6(3n+1)} \mathrm{scaleI}(n)$ for
$n \ge 1$ (`main.tex` lines 577--597, base case $z = (0,0,0,0,0)$). -/
theorem sumI_top_zero_eq {n : ℕ} (hn : 1 ≤ n) :
    sumI_top 0 0 0 0 0 n = -(1 / (6 * (3 * (n : ℚ) + 1))) * scaleI n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (sumI_top_zero_one_closed m).1
  have hne : (6 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  field_simp [hne]; push_cast at h ⊢; linear_combination h

/-- Closed-form evaluation $I_{1,0,0,0,0}(2n+1; n) = -\frac{1}{2(3n+1)} \mathrm{scaleI}(n)$ for
$n \ge 1$ (`main.tex` lines 577--597, base case $z = (1,0,0,0,0)$). -/
theorem sumI_top_one_eq {n : ℕ} (hn : 1 ≤ n) :
    sumI_top 1 0 0 0 0 n = -(1 / (2 * (3 * (n : ℚ) + 1))) * scaleI n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (sumI_top_zero_one_closed m).2
  have hne : (2 * (3 * ((m + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  field_simp [hne]; push_cast at h ⊢; linear_combination h

private theorem relF_a (a : ℕ) (a0 a1 a2 : ℤ) (h0 : a0 = a) (h1 : a1 = (a : ℤ) + 1)
    (h2 : a2 = (a : ℤ) + 2) (m : ℕ) :
    (((a : ℚ) + 2 + 2 * (m : ℚ)) * ((a : ℚ) + 1 + 2 * (m : ℚ))) * sumF_top a0 0 0 0 0 (m + 1) +
      (-(a : ℚ) - 2 * (a : ℚ) ^ 2 - (2 + 12 * (a : ℚ)) * ((m : ℚ) + 1) -
        12 * ((m : ℚ) + 1) ^ 2) * sumF_top a1 0 0 0 0 (m + 1) +
      ((7 + (a : ℚ) + 6 * (m : ℚ)) * (3 + (a : ℚ) + 2 * (m : ℚ))) *
        sumF_top a2 0 0 0 0 (m + 1) = 0 := by
  subst h0; subst h1; subst h2
  have h := recFa_sumF_top (a := a) (b := 0) (c := 0) 0 0 (m + 1)
  push_cast at h ⊢; linear_combination h

private theorem relF_c (a c : ℕ) (a0 a1 c0 c1 : ℤ) (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (m : ℕ) :
    (-(((a : ℚ) + 2 + 2 * (m : ℚ)) * ((c : ℚ) + 5 + 4 * (m : ℚ)) *
        ((a : ℚ) + (c : ℚ) + 1 + 2 * (m : ℚ)))) * sumF_top a0 0 c0 0 0 (m + 1) +
      (((c : ℚ) + 5 + 4 * (m : ℚ)) * ((a : ℚ) + 2 + 2 * (m : ℚ)) ^ 2) *
        sumF_top a1 0 c0 0 0 (m + 1) +
      (((a : ℚ) + 2 + 2 * (m : ℚ)) * ((c : ℚ) + 2 + 2 * (m : ℚ)) ^ 2) *
        sumF_top a0 0 c1 0 0 (m + 1) = 0 := by
  subst ha0; subst ha1; subst hc0; subst hc1
  have h := recFc_sumF_top (a := a) (b := 0) (c := c) 0 0 (m + 1)
  push_cast at h ⊢; linear_combination -h

private theorem relF_y (a : ℕ) (a0 a1 : ℤ) (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (m : ℕ) :
    let A := (a : ℚ) + 2 + 2 * (m : ℚ)
    let M := (a : ℚ) + 5 + 4 * (m : ℚ)
    let S := (a : ℚ) + 10 + 6 * (m : ℚ)
    let Ku := -((a : ℚ) + 4 + 2 * (m : ℚ))
    (A * (-M * M + A * A + A * S + A * S + Ku * M)) * sumF_top a0 0 4 0 0 (m + 1) +
      (-(A * A * S)) * sumF_top a1 0 4 0 0 (m + 1) +
      (A * ((a : ℚ) + 4 + 2 * (m : ℚ)) * (3 + 2 * (m : ℚ))) *
        sumF_top a0 0 4 0 1 (m + 1) = 0 := by
  subst ha0; subst ha1; dsimp only
  have h := recFy_sumF_top (a := a) (b := 0) (c := 4) 0 0 (m + 1)
  dsimp only at h; simp only [add_zero] at h
  push_cast at h ⊢; linear_combination h

private theorem relF_y2 (a : ℕ) (a0 : ℤ) (ha0 : a0 = a) (m : ℕ) :
    ((3 + 2 * (m : ℚ)) * (5 + 2 * (m : ℚ)) * (3 + 2 * (m : ℚ))) *
        sumF_top a0 0 4 0 0 (m + 1) +
      ((3 + 2 * (m : ℚ)) * (-6 - (a : ℚ) - 14 * ((m : ℚ) + 1) - 4 * ((m : ℚ) + 1) ^ 2)) *
        sumF_top a0 0 4 0 1 (m + 1) +
      ((3 + 2 * (m : ℚ)) * ((a : ℚ) + 3 + 2 * (m : ℚ)) * (4 + 2 * (m : ℚ))) *
        sumF_top a0 0 4 0 2 (m + 1) = 0 := by
  subst ha0
  have h := recFy2_sumF_top (a := a) (b := 0) (c := 4) 0 0 (m + 1)
  simp only [add_zero] at h
  push_cast at h ⊢; linear_combination h

private theorem relF_b (a b c : ℕ) (a0 a1 b0 b1 c0 c1 x0 x1 : ℤ)
    (ha0 : a0 = a) (ha1 : a1 = (a : ℤ) + 1) (hb0 : b0 = b) (hb1 : b1 = (b : ℤ) + 1)
    (hc0 : c0 = c) (hc1 : c1 = (c : ℤ) + 1) (hx : x1 = x0 + 1) (m : ℕ) :
    ((a : ℚ) + 2 + 2 * (m : ℚ)) * sumF_top a0 b0 c1 x0 2 (m + 1) +
      (-((a : ℚ) + (b : ℚ) + 5 + 4 * (m : ℚ))) * sumF_top a1 b0 c1 x0 2 (m + 1) +
      ((b : ℚ) + 3 + 2 * (m : ℚ)) * sumF_top a1 b1 c0 x1 2 (m + 1) = 0 := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hc0; subst hc1; subst hx
  have h := recFb_sumF_top (a := a) (b := b) (c := c) x0 2 (m + 1)
  push_cast at h ⊢; linear_combination h

private theorem scaleF_succ_rel (m : ℕ) :
    (3 * ((m : ℚ) + 2) * (6 * (m : ℚ) + 11) * (6 * (m : ℚ) + 13)) * scaleF (m + 2) =
      -(2 * (2 * (m : ℚ) + 3) * (4 * (m : ℚ) + 5) * (4 * (m : ℚ) + 7)) * scaleF (m + 1) := by
  rw [scaleF_def (m + 2), scaleF_def (m + 1),
    show 2 * (m + 2) = 2 * (m + 1) + 1 + 1 by omega,
    show 3 * (m + 2) + 1 = (3 * (m + 1) + 1) + 1 + 1 + 1 by omega,
    show 4 * (m + 2) = 4 * (m + 1) + 1 + 1 + 1 + 1 by omega,
    show 6 * (m + 2) + 2 = (6 * (m + 1) + 2) + 1 + 1 + 1 + 1 + 1 + 1 by omega,
    show m + 2 = (m + 1) + 1 by omega, pow_succ (-1 : ℚ) (m + 1)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfn : (Nat.factorial (m + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : (Nat.factorial (6 * (m + 1) + 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfn, hf6]; ring

private theorem sumF_top_zero_one_step (m : ℕ)
    (g_0_0_0_0_0 : (1 + 2 * (m : ℚ)) * sumF_top 0 0 0 0 0 (m + 1) =
      (-28 - 52 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1))
    (g_1_0_0_0_0 : (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) =
      (-7 - 6 * (m : ℚ)) * scaleF (m + 1)) :
    (1 + 2 * ((m + 1 : ℕ) : ℚ)) * sumF_top 0 0 0 0 0 (m + 2) =
      (-28 - 52 * ((m + 1 : ℕ) : ℚ) - 24 * ((m + 1 : ℕ) : ℚ) ^ 2) * scaleF (m + 2) ∧
    (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 2) =
      (-7 - 6 * ((m + 1 : ℕ) : ℚ)) * scaleF (m + 2) := by
  have g_2_0_0_0_0 : ((1 : ℚ)) * sumF_top 2 0 0 0 0 (m + 1) = (-2 - 2 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_a 0 0 1 2 rfl rfl rfl m) g_0_0_0_0_0 g_1_0_0_0_0 (by positivity) (by ring)
  have g_3_0_0_0_0 : (2 + (m : ℚ)) * sumF_top 3 0 0 0 0 (m + 1) = (-1 - (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_a 1 1 2 3 rfl rfl rfl m) g_1_0_0_0_0 g_2_0_0_0_0 (by positivity) (by ring)
  have g_4_0_0_0_0 : (6 + 3 * (m : ℚ)) * sumF_top 4 0 0 0 0 (m + 1) = (2 * (m : ℚ) + 2 * (m : ℚ)
      ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_a 2 2 3 4 rfl rfl rfl m) g_2_0_0_0_0 g_3_0_0_0_0 (by positivity) (by ring)
  have g_5_0_0_0_0 : (18 + 15 * (m : ℚ) + 3 * (m : ℚ) ^ 2) * sumF_top 5 0 0 0 0 (m + 1) = (3 +
      11 * (m : ℚ) + 10 * (m : ℚ) ^ 2 + 2 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_a 3 3 4 5 rfl rfl rfl m) g_3_0_0_0_0 g_4_0_0_0_0 (by positivity) (by ring)
  have g_6_0_0_0_0 : (198 + 273 * (m : ℚ) + 123 * (m : ℚ) ^ 2 + 18 * (m : ℚ) ^ 3) * sumF_top 6 0
      0 0 0 (m + 1) = (42 + 148 * (m : ℚ) + 166 * (m : ℚ) ^ 2 + 68 * (m : ℚ) ^ 3 + 8 * (m : ℚ) ^
      4) * scaleF (m + 1) :=
    step_rel3 (relF_a 4 4 5 6 rfl rfl rfl m) g_4_0_0_0_0 g_5_0_0_0_0 (by positivity) (by ring)
  have g_7_0_0_0_0 : (792 + 1290 * (m : ℚ) + 765 * (m : ℚ) ^ 2 + 195 * (m : ℚ) ^ 3 + 18 * (m :
      ℚ) ^ 4) * sumF_top 7 0 0 0 0 (m + 1) = (168 + 583 * (m : ℚ) + 688 * (m : ℚ) ^ 2 + 333 * (m
      : ℚ) ^ 3 + 64 * (m : ℚ) ^ 4 + 4 * (m : ℚ) ^ 5) * scaleF (m + 1) :=
    step_rel3 (relF_a 5 5 6 7 rfl rfl rfl m) g_5_0_0_0_0 g_6_0_0_0_0 (by positivity) (by ring)
  have g_8_0_0_0_0 : (10296 + 21522 * (m : ℚ) + 17685 * (m : ℚ) ^ 2 + 7125 * (m : ℚ) ^ 3 + 1404
      * (m : ℚ) ^ 4 + 108 * (m : ℚ) ^ 5) * sumF_top 8 0 0 0 0 (m + 1) = (2016 + 7500 * (m : ℚ) +
      10202 * (m : ℚ) ^ 2 + 6356 * (m : ℚ) ^ 3 + 1854 * (m : ℚ) ^ 4 + 224 * (m : ℚ) ^ 5 + 8 * (m
      : ℚ) ^ 6) * scaleF (m + 1) :=
    step_rel3 (relF_a 6 6 7 8 rfl rfl rfl m) g_6_0_0_0_0 g_7_0_0_0_0 (by positivity) (by ring)
  have g_0_0_1_0_0 : (2 + 2 * (m : ℚ)) * sumF_top 0 0 1 0 0 (m + 1) = (-35 - 58 * (m : ℚ) - 24 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c 0 0 0 1 0 1 rfl rfl rfl rfl m) g_0_0_0_0_0 g_1_0_0_0_0 (by positivity) (by
      ring)
  have g_1_0_1_0_0 : ((1 : ℚ)) * sumF_top 1 0 1 0 0 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_c 1 0 1 2 0 1 rfl rfl rfl rfl m) g_1_0_0_0_0 g_2_0_0_0_0 (by positivity) (by
      ring)
  have g_2_0_1_0_0 : ((1 : ℚ)) * sumF_top 2 0 1 0 0 (m + 1) = (-5 - 4 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_c 2 0 2 3 0 1 rfl rfl rfl rfl m) g_2_0_0_0_0 g_3_0_0_0_0 (by positivity) (by
      ring)
  have g_3_0_1_0_0 : (6 + 3 * (m : ℚ)) * sumF_top 3 0 1 0 0 (m + 1) = (-15 - 17 * (m : ℚ) - 4 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c 3 0 3 4 0 1 rfl rfl rfl rfl m) g_3_0_0_0_0 g_4_0_0_0_0 (by positivity) (by
      ring)
  have g_4_0_1_0_0 : (4 + 2 * (m : ℚ)) * sumF_top 4 0 1 0 0 (m + 1) = (-5 - 4 * (m : ℚ)) *
      scaleF (m + 1) :=
    step_rel3 (relF_c 4 0 4 5 0 1 rfl rfl rfl rfl m) g_4_0_0_0_0 g_5_0_0_0_0 (by positivity) (by
      ring)
  have g_5_0_1_0_0 : (198 + 273 * (m : ℚ) + 123 * (m : ℚ) ^ 2 + 18 * (m : ℚ) ^ 3) * sumF_top 5 0
      1 0 0 (m + 1) = (-120 - 131 * (m : ℚ) + 7 * (m : ℚ) ^ 2 + 38 * (m : ℚ) ^ 3 + 8 * (m : ℚ) ^
      4) * scaleF (m + 1) :=
    step_rel3 (relF_c 5 0 5 6 0 1 rfl rfl rfl rfl m) g_5_0_0_0_0 g_6_0_0_0_0 (by positivity) (by
      ring)
  have g_6_0_1_0_0 : (396 + 546 * (m : ℚ) + 246 * (m : ℚ) ^ 2 + 36 * (m : ℚ) ^ 3) * sumF_top 6 0
      1 0 0 (m + 1) = (-105 + 11 * (m : ℚ) + 196 * (m : ℚ) ^ 2 + 116 * (m : ℚ) ^ 3 + 16 * (m :
      ℚ) ^ 4) * scaleF (m + 1) :=
    step_rel3 (relF_c 6 0 6 7 0 1 rfl rfl rfl rfl m) g_6_0_0_0_0 g_7_0_0_0_0 (by positivity) (by
      ring)
  have g_7_0_1_0_0 : (10296 + 21522 * (m : ℚ) + 17685 * (m : ℚ) ^ 2 + 7125 * (m : ℚ) ^ 3 + 1404
      * (m : ℚ) ^ 4 + 108 * (m : ℚ) ^ 5) * sumF_top 7 0 1 0 0 (m + 1) = (-840 + 2923 * (m : ℚ) +
      8891 * (m : ℚ) ^ 2 + 7852 * (m : ℚ) ^ 3 + 3032 * (m : ℚ) ^ 4 + 520 * (m : ℚ) ^ 5 + 32 * (m
      : ℚ) ^ 6) * scaleF (m + 1) :=
    step_rel3 (relF_c 7 0 7 8 0 1 rfl rfl rfl rfl m) g_7_0_0_0_0 g_8_0_0_0_0 (by positivity) (by
      ring)
  clear g_0_0_0_0_0 g_1_0_0_0_0 g_2_0_0_0_0 g_3_0_0_0_0 g_4_0_0_0_0 g_5_0_0_0_0 g_6_0_0_0_0
    g_7_0_0_0_0 g_8_0_0_0_0
  have g_0_0_2_0_0 : ((1 : ℚ)) * sumF_top 0 0 2 0 0 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_c 0 1 0 1 1 2 rfl rfl rfl rfl m) g_0_0_1_0_0 g_1_0_1_0_0 (by positivity) (by
      ring)
  have g_1_0_2_0_0 : ((1 : ℚ)) * sumF_top 1 0 2 0 0 (m + 1) = (-10 - 8 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_c 1 1 1 2 1 2 rfl rfl rfl rfl m) g_1_0_1_0_0 g_2_0_1_0_0 (by positivity) (by
      ring)
  have g_2_0_2_0_0 : ((3 : ℚ)) * sumF_top 2 0 2 0 0 (m + 1) = (-20 - 16 * (m : ℚ)) * scaleF (m +
      1) :=
    step_rel3 (relF_c 2 1 2 3 1 2 rfl rfl rfl rfl m) g_2_0_1_0_0 g_3_0_1_0_0 (by positivity) (by
      ring)
  have g_3_0_2_0_0 : (6 + 3 * (m : ℚ)) * sumF_top 3 0 2 0 0 (m + 1) = (-25 - 30 * (m : ℚ) - 8 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c 3 1 3 4 1 2 rfl rfl rfl rfl m) g_3_0_1_0_0 g_4_0_1_0_0 (by positivity) (by
      ring)
  have g_4_0_2_0_0 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 4 0 2 0 0 (m + 1) = (-170
      - 266 * (m : ℚ) - 124 * (m : ℚ) ^ 2 - 16 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 4 1 4 5 1 2 rfl rfl rfl rfl m) g_4_0_1_0_0 g_5_0_1_0_0 (by positivity) (by
      ring)
  have g_5_0_2_0_0 : (198 + 273 * (m : ℚ) + 123 * (m : ℚ) ^ 2 + 18 * (m : ℚ) ^ 3) * sumF_top 5 0
      2 0 0 (m + 1) = (-315 - 517 * (m : ℚ) - 262 * (m : ℚ) ^ 2 - 40 * (m : ℚ) ^ 3) * scaleF (m
      + 1) :=
    step_rel3 (relF_c 5 1 5 6 1 2 rfl rfl rfl rfl m) g_5_0_1_0_0 g_6_0_1_0_0 (by positivity) (by
      ring)
  have g_6_0_2_0_0 : (2574 + 4737 * (m : ℚ) + 3237 * (m : ℚ) ^ 2 + 972 * (m : ℚ) ^ 3 + 108 * (m
      : ℚ) ^ 4) * sumF_top 6 0 2 0 0 (m + 1) = (-2520 - 4426 * (m : ℚ) - 2258 * (m : ℚ) ^ 2 - 64
      * (m : ℚ) ^ 3 + 200 * (m : ℚ) ^ 4 + 32 * (m : ℚ) ^ 5) * scaleF (m + 1) :=
    step_rel3 (relF_c 6 1 6 7 1 2 rfl rfl rfl rfl m) g_6_0_1_0_0 g_7_0_1_0_0 (by positivity) (by
      ring)
  clear g_0_0_1_0_0 g_1_0_1_0_0 g_2_0_1_0_0 g_3_0_1_0_0 g_4_0_1_0_0 g_5_0_1_0_0 g_6_0_1_0_0
    g_7_0_1_0_0
  have g_0_0_3_0_0 : (8 + 8 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumF_top 0 0 3 0 0 (m + 1) = (-35 -
      48 * (m : ℚ) - 16 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c 0 2 0 1 2 3 rfl rfl rfl rfl m) g_0_0_2_0_0 g_1_0_2_0_0 (by positivity) (by
      ring)
  have g_1_0_3_0_0 : (12 + 12 * (m : ℚ) + 3 * (m : ℚ) ^ 2) * sumF_top 1 0 3 0 0 (m + 1) = (-105
      - 179 * (m : ℚ) - 96 * (m : ℚ) ^ 2 - 16 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 1 2 1 2 2 3 rfl rfl rfl rfl m) g_1_0_2_0_0 g_2_0_2_0_0 (by positivity) (by
      ring)
  have g_2_0_3_0_0 : (24 + 24 * (m : ℚ) + 6 * (m : ℚ) ^ 2) * sumF_top 2 0 3 0 0 (m + 1) = (-175
      - 310 * (m : ℚ) - 176 * (m : ℚ) ^ 2 - 32 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 2 2 2 3 2 3 rfl rfl rfl rfl m) g_2_0_2_0_0 g_3_0_2_0_0 (by positivity) (by
      ring)
  have g_3_0_3_0_0 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 3 0 3 0 0 (m + 1) = (-350
      - 620 * (m : ℚ) - 352 * (m : ℚ) ^ 2 - 64 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 3 2 3 4 2 3 rfl rfl rfl rfl m) g_3_0_2_0_0 g_4_0_2_0_0 (by positivity) (by
      ring)
  have g_4_0_3_0_0 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 4 0 3 0 0 (m + 1) = (-245
      - 406 * (m : ℚ) - 208 * (m : ℚ) ^ 2 - 32 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 4 2 4 5 2 3 rfl rfl rfl rfl m) g_4_0_2_0_0 g_5_0_2_0_0 (by positivity) (by
      ring)
  have g_5_0_3_0_0 : (2574 + 4737 * (m : ℚ) + 3237 * (m : ℚ) ^ 2 + 972 * (m : ℚ) ^ 3 + 108 * (m
      : ℚ) ^ 4) * sumF_top 5 0 3 0 0 (m + 1) = (-6615 - 15127 * (m : ℚ) - 13008 * (m : ℚ) ^ 2 -
      5212 * (m : ℚ) ^ 3 - 960 * (m : ℚ) ^ 4 - 64 * (m : ℚ) ^ 5) * scaleF (m + 1) :=
    step_rel3 (relF_c 5 2 5 6 2 3 rfl rfl rfl rfl m) g_5_0_2_0_0 g_6_0_2_0_0 (by positivity) (by
      ring)
  clear g_0_0_2_0_0 g_1_0_2_0_0 g_2_0_2_0_0 g_3_0_2_0_0 g_4_0_2_0_0 g_5_0_2_0_0 g_6_0_2_0_0
  have g_0_0_4_0_0 : (30 + 27 * (m : ℚ) + 6 * (m : ℚ) ^ 2) * sumF_top 0 0 4 0 0 (m + 1) = (140 *
      (m : ℚ) + 192 * (m : ℚ) ^ 2 + 64 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 0 3 0 1 3 4 rfl rfl rfl rfl m) g_0_0_3_0_0 g_1_0_3_0_0 (by positivity) (by
      ring)
  have g_1_0_4_0_0 : (10 + 9 * (m : ℚ) + 2 * (m : ℚ) ^ 2) * sumF_top 1 0 4 0 0 (m + 1) = (-70 -
      96 * (m : ℚ) - 32 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_c 1 3 1 2 3 4 rfl rfl rfl rfl m) g_1_0_3_0_0 g_2_0_3_0_0 (by positivity) (by
      ring)
  have g_2_0_4_0_0 : (330 + 477 * (m : ℚ) + 228 * (m : ℚ) ^ 2 + 36 * (m : ℚ) ^ 3) * sumF_top 2 0
      4 0 0 (m + 1) = (-2380 - 5084 * (m : ℚ) - 3864 * (m : ℚ) ^ 2 - 1216 * (m : ℚ) ^ 3 - 128 *
      (m : ℚ) ^ 4) * scaleF (m + 1) :=
    step_rel3 (relF_c 2 3 2 3 3 4 rfl rfl rfl rfl m) g_2_0_3_0_0 g_3_0_3_0_0 (by positivity) (by
      ring)
  have g_3_0_4_0_0 : (165 + 156 * (m : ℚ) + 36 * (m : ℚ) ^ 2) * sumF_top 3 0 4 0 0 (m + 1) =
      (-980 - 1624 * (m : ℚ) - 832 * (m : ℚ) ^ 2 - 128 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 3 3 3 4 3 4 rfl rfl rfl rfl m) g_3_0_3_0_0 g_4_0_3_0_0 (by positivity) (by
      ring)
  have g_4_0_4_0_0 : (429 + 432 * (m : ℚ) + 108 * (m : ℚ) ^ 2) * sumF_top 4 0 4 0 0 (m + 1) =
      (-1960 - 3248 * (m : ℚ) - 1664 * (m : ℚ) ^ 2 - 256 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_c 4 3 4 5 3 4 rfl rfl rfl rfl m) g_4_0_3_0_0 g_5_0_3_0_0 (by positivity) (by
      ring)
  clear g_0_0_3_0_0 g_1_0_3_0_0 g_2_0_3_0_0 g_3_0_3_0_0 g_4_0_3_0_0 g_5_0_3_0_0
  have g_0_0_4_0_1 : (6 + 3 * (m : ℚ)) * sumF_top 0 0 4 0 1 (m + 1) = (-70 - 96 * (m : ℚ) - 32 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y 0 0 1 rfl rfl m) g_0_0_4_0_0 g_1_0_4_0_0 (by positivity) (by ring)
  have g_1_0_4_0_1 : (6 + 3 * (m : ℚ)) * sumF_top 1 0 4 0 1 (m + 1) = (-70 - 96 * (m : ℚ) - 32 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y 1 1 2 rfl rfl m) g_1_0_4_0_0 g_2_0_4_0_0 (by positivity) (by ring)
  have g_2_0_4_0_1 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 2 0 4 0 1 (m + 1) = (-490
      - 952 * (m : ℚ) - 608 * (m : ℚ) ^ 2 - 128 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_y 2 2 3 rfl rfl m) g_2_0_4_0_0 g_3_0_4_0_0 (by positivity) (by ring)
  have g_3_0_4_0_1 : (33 + 18 * (m : ℚ)) * sumF_top 3 0 4 0 1 (m + 1) = (-140 - 192 * (m : ℚ) -
      64 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y 3 3 4 rfl rfl m) g_3_0_4_0_0 g_4_0_4_0_0 (by positivity) (by ring)
  have g_0_0_4_0_2 : (6 + 3 * (m : ℚ)) * sumF_top 0 0 4 0 2 (m + 1) = (-140 - 192 * (m : ℚ) - 64
      * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2 0 0 rfl m) g_0_0_4_0_0 g_0_0_4_0_1 (by positivity) (by ring)
  have g_1_0_4_0_2 : (6 + 3 * (m : ℚ)) * sumF_top 1 0 4 0 2 (m + 1) = (-70 - 96 * (m : ℚ) - 32 *
      (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2 1 1 rfl m) g_1_0_4_0_0 g_1_0_4_0_1 (by positivity) (by ring)
  have g_2_0_4_0_2 : (33 + 18 * (m : ℚ)) * sumF_top 2 0 4 0 2 (m + 1) = (-140 - 192 * (m : ℚ) -
      64 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2 2 2 rfl m) g_2_0_4_0_0 g_2_0_4_0_1 (by positivity) (by ring)
  have g_3_0_4_0_2 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 3 0 4 0 2 (m + 1) = (-70
      - 96 * (m : ℚ) - 32 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_y2 3 3 rfl m) g_3_0_4_0_0 g_3_0_4_0_1 (by positivity) (by ring)
  have g_1_1_3_1_2 : (18 + 21 * (m : ℚ) + 6 * (m : ℚ) ^ 2) * sumF_top 1 1 3 1 2 (m + 1) = (-70 -
      96 * (m : ℚ) - 32 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_b 0 0 3 0 1 0 1 3 4 0 1 rfl rfl rfl rfl rfl rfl rfl m) g_0_0_4_0_2
      g_1_0_4_0_2 (by positivity) (by ring)
  have g_2_1_3_1_2 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 2 1 3 1 2 (m + 1) = (210
      + 428 * (m : ℚ) + 288 * (m : ℚ) ^ 2 + 64 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_b 1 0 3 1 2 0 1 3 4 0 1 rfl rfl rfl rfl rfl rfl rfl m) g_1_0_4_0_2
      g_2_0_4_0_2 (by positivity) (by ring)
  have g_3_1_3_1_2 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 3 1 3 1 2 (m + 1) = (210
      + 428 * (m : ℚ) + 288 * (m : ℚ) ^ 2 + 64 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_b 2 0 3 2 3 0 1 3 4 0 1 rfl rfl rfl rfl rfl rfl rfl m) g_2_0_4_0_2
      g_3_0_4_0_2 (by positivity) (by ring)
  have g_2_2_2_2_2 : (33 + 18 * (m : ℚ)) * sumF_top 2 2 2 2 2 (m + 1) = (280 + 384 * (m : ℚ) +
      128 * (m : ℚ) ^ 2) * scaleF (m + 1) :=
    step_rel3 (relF_b 1 1 2 1 2 1 2 2 3 1 2 rfl rfl rfl rfl rfl rfl rfl m) g_1_1_3_1_2
      g_2_1_3_1_2 (by positivity) (by ring)
  have g_3_2_2_2_2 : (66 + 69 * (m : ℚ) + 18 * (m : ℚ) ^ 2) * sumF_top 3 2 2 2 2 (m + 1) = (210
      + 428 * (m : ℚ) + 288 * (m : ℚ) ^ 2 + 64 * (m : ℚ) ^ 3) * scaleF (m + 1) :=
    step_rel3 (relF_b 2 1 2 2 3 1 2 2 3 1 2 rfl rfl rfl rfl rfl rfl rfl m) g_2_1_3_1_2
      g_3_1_3_1_2 (by positivity) (by ring)
  have gz : sumF_top 0 0 0 0 0 (m + 2) = sumF_top 2 2 2 2 2 (m + 1) := by
    rw [sumF_top_def, zero_add, sumF_zero_succ_n, ← sumF_top_def]
  have go : sumF_top 1 0 0 0 0 (m + 2) = sumF_top 3 2 2 2 2 (m + 1) := by
    rw [sumF_top_def, sumF_one_succ_n, ← sumF_top_def]
  have hsc := scaleF_succ_rel m
  refine ⟨?_, ?_⟩
  · have hden1 : 3 * (6 * (m : ℚ) + 11) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden1
    rw [gz]; push_cast
    linear_combination (2 * (m : ℚ) + 3) * g_2_2_2_2_2 + 4 * hsc
  · have hden2 : 3 * ((m : ℚ) + 2) * (6 * (m : ℚ) + 11) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden2
    rw [go]; push_cast
    linear_combination g_3_2_2_2_2 + hsc

private theorem sumF_top_zero_one_closed (m : ℕ) :
    (1 + 2 * (m : ℚ)) * sumF_top 0 0 0 0 0 (m + 1) =
      (-28 - 52 * (m : ℚ) - 24 * (m : ℚ) ^ 2) * scaleF (m + 1) ∧
    (1 : ℚ) * sumF_top 1 0 0 0 0 (m + 1) = (-7 - 6 * (m : ℚ)) * scaleF (m + 1) := by
  induction m with
  | zero =>
    have hf0 : sumF_top 0 0 0 0 0 1 = 4 / 5 := by
      rw [sumF_top_eq_sum_Icc, show Icc (1 : ℤ) (0 + 2 * ((1 : ℕ) : ℤ)) = {1, 2} by
        ext s; simp only [mem_Icc, mem_insert, mem_singleton]; omega, sum_pair (by decide)]
      simp only [termF_top_def, termF_def]
      norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
    have hf1 : sumF_top 1 0 0 0 0 1 = 1 / 5 := by
      rw [sumF_top_eq_sum_Icc, show Icc (1 : ℤ) (1 + 2 * ((1 : ℕ) : ℤ)) = {1, 2, 3} by
        ext s; simp only [mem_Icc, mem_insert, mem_singleton]; omega,
        sum_insert (by decide), sum_pair (by decide)]
      have hc2 : Ring.choose (2 : ℚ) 2 = 1 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Ring.choose_natCast,
          show Nat.choose 2 2 = 1 by decide]; norm_num
      have hc4 : Ring.choose (4 : ℚ) 2 = 6 := by
        rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, Ring.choose_natCast,
          show Nat.choose 4 2 = 6 by decide]; norm_num
      simp only [termF_top_def, termF_def, intBinom_def]
      norm_num [hc2, hc4, pochhammerQ_def, prod_range_succ]
    have hscf1 : scaleF 1 = -1 / 35 := by rw [scaleF_def]; norm_num
    rw [hf0, hf1, hscf1]; norm_num
  | succ m ih => exact sumF_top_zero_one_step m ih.1 ih.2

/-- Closed-form evaluation $F_{0,0,0,0,0}(2n; n) = -\frac{4n(6n+1)}{2n-1} \mathrm{scaleF}(n)$
for $n \ge 1$ (`main.tex` lines 577--597, base case $z = (0,0,0,0,0)$). -/
theorem sumF_top_zero_eq {n : ℕ} (hn : 1 ≤ n) :
    sumF_top 0 0 0 0 0 n = -(4 * (n : ℚ) * (6 * (n : ℚ) + 1) / (2 * (n : ℚ) - 1)) * scaleF n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (sumF_top_zero_one_closed m).1
  have hne : (2 * ((m + 1 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
  apply mul_left_cancel₀ hne
  field_simp [hne]; push_cast at h ⊢; linear_combination h

/-- Closed-form evaluation $F_{1,0,0,0,0}(2n+1; n) = -(6n+1) \mathrm{scaleF}(n)$ for $n \ge 1$
(`main.tex` lines 577--597, base case $z = (1,0,0,0,0)$). -/
theorem sumF_top_one_eq {n : ℕ} (hn : 1 ≤ n) :
    sumF_top 1 0 0 0 0 n = -(6 * (n : ℚ) + 1) * scaleF n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (sumF_top_zero_one_closed m).2
  push_cast at h ⊢; linear_combination h

end Papers.arxiv_2607_10449
