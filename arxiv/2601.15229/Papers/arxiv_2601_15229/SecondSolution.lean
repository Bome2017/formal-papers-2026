module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(v1, 2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c)
2026 Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Even

import Papers.arxiv_2601_15229.PellConic
import Mathlib.Tactic

/-!
# Second Solution of IMO 1988 via Davenport's Lemma

Formalization under standard Lean axioms of the concluding subsection of Section 3 of Franz
Lemmermeyer, *Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 677–721).

We prove Davenport's small-norm lower bound (`lemma_Lem7_pos` and `lemma_Lem7_pm`) for
$x^2 - (t^2 - 1) y^2 = \pm m$, deduce Proposition `\label{Pr6}` (`prop_Pr6_pos` and
`prop_Pr6_pm`) for $x^2 - 2 k x y + y^2 = \pm m$ via `\eqref{Enorm}`, record the counterexample
(`prop_Pr6_neg_sign_counterexample`) showing that the negative-sign branch gives $m \ge 2t - 2$
rather than $m \ge 2t + 2$, and prove the second solution of the 1988 International Mathematical
Olympiad problem over $\mathbb{Z}$ and $\mathbb{N}$ (`imo1988_second_solution_int` and
`imo1988_second_solution_nat`).

## Main declarations

- `Papers.arxiv_2601_15229.lemma_Lem7_pos`, `Papers.arxiv_2601_15229.lemma_Lem7_pm`:
  Davenport's lemma (Lemma `\label{Lem7}`) for $x^2 - (t^2 - 1) y^2 = m$ (giving $m$ is a square
  or $m \ge 2t + 2$) and $x^2 - (t^2 - 1) y^2 = \pm m$ (giving $m$ is a square or $m \ge 2t - 2$)
  for all $t \in \mathbb{Z}$ and positive integers $x, y, m$.
- `Papers.arxiv_2601_15229.prop_Pr6_pos`, `Papers.arxiv_2601_15229.prop_Pr6_pm`:
  Proposition `\label{Pr6}` for $x^2 - 2 k x y + y^2 = m$ (giving $m$ is a square or
  $m \ge 2k + 2$) and $x^2 - 2 k x y + y^2 = \pm m$ (giving $m$ is a square or $m \ge 2k - 2$)
  for all $k, x, y \in \mathbb{Z}$ and $m \in \mathbb{N}$.
- `Papers.arxiv_2601_15229.prop_Pr6_neg_sign_counterexample`: explicit negative-branch
  counterexamples $(t, x, y, m) = (4, 3, 1, 6)$ and $(k, x, y, m) = (4, 7, 1, 6)$ refuting
  $m \ge 2t + 2$ on the $-m$ branch.
- `Papers.arxiv_2601_15229.imo1988_second_solution_int`,
  `Papers.arxiv_2601_15229.imo1988_second_solution_nat`: second solution of IMO 1988 over
  $\mathbb{Z}$ and $\mathbb{N}$ via `prop_Pr6_pos` (for even $k$) and minimal $y > 0$ under the
  `Pell.PosPellFourGroup (k ^ 2 - 4)` action (for general $k$).

## Source correspondence

- Proposition `\label{Pr6}` (`vieta-buq.tex`, lines 686–689): `prop_Pr6_pos`, `prop_Pr6_pm`,
  `prop_Pr6_neg_sign_counterexample`.
- Completed-square identity `\eqref{Enorm}` (`vieta-buq.tex`, lines 691–694): used in
  `prop_Pr6_pos` and `prop_Pr6_pm`.
- Davenport's Lemma `\label{Lem7}` (`vieta-buq.tex`, lines 698–721): `lemma_Lem7_pos`,
  `lemma_Lem7_pm`.
- Second Solution of the IMO problem (`vieta-buq.tex`, lines 677–684, 725–727):
  `imo1988_second_solution_int`, `imo1988_second_solution_nat`.

## Formalization Notes

- Lower bound on the negative-sign branch of Proposition `\label{Pr6}` and Lemma `\label{Lem7}`
  (`vieta-buq.tex`, lines 686–721, `arXiv:2601.15229v1`): in the proof of Lemma `\label{Lem7}`
  (line 718), $(t - 1)^2 y^2 - (t^2 - 1) y^2 = -(2t - 2) y^2$ is misprinted as
  $-(2t + 2) y^2 \le -(2t + 2)$, leading to the claimed bound $m \ge 2t + 2$ (and $m \ge 2k + 2$
  in Proposition `\label{Pr6}`) on both branches. On the $-m$ branch, the sharp lower bound is
  $m \ge 2t - 2$ (`lemma_Lem7_pm`) and $m \ge 2k - 2$ (`prop_Pr6_pm`), and
  `prop_Pr6_neg_sign_counterexample` witnesses $m = 6 < 10 = 2t + 2$ at
  $(t, x, y, m) = (4, 3, 1, 6)$ and $(k, x, y, m) = (4, 7, 1, 6)$.
- Proof display typo on line 710 (`vieta-buq.tex`, line 710, `arXiv:2601.15229v1`): prints
  $(xt - y(t^2 - 1))^2 - (x - ty)^2 (t^2 - 1) = n$ with `= n` instead of `= \pm m`.
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

private lemma davenport_norm_step (t a b : ℤ) :
    (a * t - b * (t ^ 2 - 1)) ^ 2 - (t ^ 2 - 1) * (a - t * b) ^ 2 =
      a ^ 2 - (t ^ 2 - 1) * b ^ 2 := by ring

private lemma isSquare_nat_of_int_sq {m : ℕ} {a : ℤ} (h : a ^ 2 = (m : ℤ)) : IsSquare m := by
  refine ⟨a.natAbs, ?_⟩; zify; rw [← sq, sq_abs, h]

private lemma davenport_minimal_cases {t x y : ℤ} {m : ℕ} (allowNeg : Prop)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (hsol : x ^ 2 - (t ^ 2 - 1) * y ^ 2 = m ∨
      (allowNeg ∧ x ^ 2 - (t ^ 2 - 1) * y ^ 2 = -m)) :
    IsSquare m ∨
      ∃ b0 : ℕ, 0 < b0 ∧ ∃ a : ℤ, 0 ≤ a ∧
        (a ^ 2 - (t ^ 2 - 1) * (b0 : ℤ) ^ 2 = m ∨
          (allowNeg ∧ a ^ 2 - (t ^ 2 - 1) * (b0 : ℤ) ^ 2 = -m)) ∧
        ((t + 1) * (b0 : ℤ) ≤ a ∨ a ≤ (t - 1) * (b0 : ℤ)) := by
  classical
  let P (b : ℕ) : Prop :=
    0 < b ∧ ∃ a : ℤ, 0 ≤ a ∧
      (a ^ 2 - (t ^ 2 - 1) * (b : ℤ) ^ 2 = m ∨
        (allowNeg ∧ a ^ 2 - (t ^ 2 - 1) * (b : ℤ) ^ 2 = -m))
  have hP : ∃ b : ℕ, P b :=
    ⟨y.natAbs, Int.natAbs_pos.mpr hy.ne', x, hx.le, by simpa [sq_abs] using hsol⟩
  set b0 : ℕ := Nat.find hP
  obtain ⟨hb0_pos, a, ha0, ha_sol⟩ := Nat.find_spec hP
  set a' : ℤ := a * t - (b0 : ℤ) * (t ^ 2 - 1)
  set b' : ℤ := a - t * (b0 : ℤ)
  have hstep : a' ^ 2 - (t ^ 2 - 1) * b' ^ 2 = m ∨
      (allowNeg ∧ a' ^ 2 - (t ^ 2 - 1) * b' ^ 2 = -m) := by
    rw [davenport_norm_step]; exact ha_sol
  by_cases hb'0 : b' = 0
  · rw [hb'0, zero_pow two_ne_zero, mul_zero, sub_zero] at hstep
    rcases hstep with hp | ⟨_, hn⟩
    · exact Or.inl (isSquare_nat_of_int_sq hp)
    · exfalso; have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm; linarith [sq_nonneg a']
  · right
    have hle : b0 ≤ b'.natAbs :=
      Nat.find_min' hP ⟨Int.natAbs_pos.mpr hb'0, |a'|, abs_nonneg a', by
        simpa [sq_abs] using hstep⟩
    have hleZ : (b0 : ℤ) ≤ |b'| := by
      have h1 := Int.ofNat_le.mpr hle
      rwa [Int.natCast_natAbs] at h1
    refine ⟨b0, hb0_pos, a, ha0, ha_sol, ?_⟩
    rcases le_or_gt 0 b' with hb'pos | hb'neg
    · left; have h1 : (b0 : ℤ) ≤ b' := by rwa [abs_of_nonneg hb'pos] at hleZ
      linarith
    · right; have h1 : (b0 : ℤ) ≤ -b' := by rwa [abs_of_neg hb'neg] at hleZ
      linarith

private lemma davenport_hi_lo_bounds {t a : ℤ} {b0 : ℕ} (ht2 : 2 ≤ t) (hb0 : 0 < b0) (ha0 : 0 ≤ a) :
    ((t + 1) * (b0 : ℤ) ≤ a → 2 * t + 2 ≤ a ^ 2 - (t ^ 2 - 1) * (b0 : ℤ) ^ 2) ∧
      (a ≤ (t - 1) * (b0 : ℤ) → a ^ 2 - (t ^ 2 - 1) * (b0 : ℤ) ^ 2 ≤ -(2 * t - 2)) := by
  have hb0Z : (0 : ℤ) < b0 := Int.natCast_pos.mpr hb0
  have hb1 : (1 : ℤ) ≤ (b0 : ℤ) ^ 2 := by have := sq_pos_of_pos hb0Z; omega
  refine ⟨fun hhi ↦ ?_, fun hlo ↦ ?_⟩
  · have hp := mul_nonneg (by linarith : 0 ≤ a - (t + 1) * (b0 : ℤ))
      (by nlinarith only [ha0, hb0Z, ht2] : 0 ≤ a + (t + 1) * (b0 : ℤ))
    have hge := mul_le_mul_of_nonneg_left hb1 (by omega : (0 : ℤ) ≤ 2 * t + 2)
    linarith
  · have hp := mul_nonneg (by linarith : 0 ≤ (t - 1) * (b0 : ℤ) - a)
      (by nlinarith only [ha0, hb0Z, ht2] : 0 ≤ (t - 1) * (b0 : ℤ) + a)
    have hneg := mul_le_mul_of_nonneg_left hb1 (by omega : (0 : ℤ) ≤ 2 * t - 2)
    linarith

/-- Positive-branch Davenport lemma (Lemma `\label{Lem7}`): if $t \in \mathbb{Z}$ and positive
integers $x, y, m$ satisfy $x^2 - (t^2 - 1) y^2 = m$, then $m$ is a square or $m \ge 2t + 2$. -/
theorem lemma_Lem7_pos {t x y : ℤ} {m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hsol : x ^ 2 - (t ^ 2 - 1) * y ^ 2 = m) :
    IsSquare m ∨ (2 * t + 2 : ℤ) ≤ m := by
  rcases lt_or_ge t 0 with ht | ht
  · exact Or.inr (by omega)
  · rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
    · right
      have hx1 : 1 ≤ x ^ 2 := by have := sq_pos_of_pos hx; omega
      have hy1 : 1 ≤ y ^ 2 := by have := sq_pos_of_pos hy; omega
      linarith
    · left; exact isSquare_nat_of_int_sq (by linarith : x ^ 2 = m)
    · rcases davenport_minimal_cases False hx hy hm (Or.inl hsol) with hsq |
        ⟨b0, hb0_pos, a, ha0, hsol0 | ⟨hf, _⟩, hhi | hlo⟩
      · exact Or.inl hsq
      · exact Or.inr (by linarith [(davenport_hi_lo_bounds ht2 hb0_pos ha0).1 hhi])
      · exfalso
        have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
        linarith [(davenport_hi_lo_bounds ht2 hb0_pos ha0).2 hlo]
      · exact False.elim hf
      · exact False.elim hf

/-- Sharp $\pm m$ Davenport lemma (Lemma `\label{Lem7}`): if $t \in \mathbb{Z}$ and positive
integers $x, y, m$ satisfy $x^2 - (t^2 - 1) y^2 = \pm m$, then $m$ is a square or
$m \ge 2t - 2$. -/
theorem lemma_Lem7_pm {t x y : ℤ} {m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m)
    (hsol : x ^ 2 - (t ^ 2 - 1) * y ^ 2 = m ∨ x ^ 2 - (t ^ 2 - 1) * y ^ 2 = -m) :
    IsSquare m ∨ (2 * t - 2 : ℤ) ≤ m := by
  rcases le_or_gt t 0 with ht | ht1
  · exact Or.inr (by omega)
  · rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
    · right; have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm; omega
    · have hsol' : x ^ 2 - (t ^ 2 - 1) * y ^ 2 = m ∨
          (True ∧ x ^ 2 - (t ^ 2 - 1) * y ^ 2 = -m) := hsol.imp id (fun h ↦ ⟨trivial, h⟩)
      rcases davenport_minimal_cases True hx hy hm hsol' with hsq |
        ⟨b0, hb0_pos, a, ha0, ha_sol, hhi | hlo⟩
      · exact Or.inl hsq
      · right
        have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
        have hb := (davenport_hi_lo_bounds ht2 hb0_pos ha0).1 hhi
        rcases ha_sol with hp' | ⟨_, hn⟩ <;> linarith
      · right
        have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
        have hb := (davenport_hi_lo_bounds ht2 hb0_pos ha0).2 hlo
        rcases ha_sol with hp' | ⟨_, hn⟩ <;> linarith

/-- Positive-branch Proposition `\label{Pr6}`: if $x^2 - 2kxy + y^2 = m$ for $m \in \mathbb{N}$
and $x, y, k \in \mathbb{Z}$, then $m$ is a square or $m \ge 2k + 2$. -/
theorem prop_Pr6_pos {k x y : ℤ} {m : ℕ} (hsol : x ^ 2 - 2 * k * x * y + y ^ 2 = m) :
    IsSquare m ∨ (2 * k + 2 : ℤ) ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl ⟨0, rfl⟩
  · rcases lt_or_ge k 0 with hk | hk
    · exact Or.inr (by omega)
    · by_cases hy0 : y = 0
      · rw [hy0] at hsol; exact Or.inl (isSquare_nat_of_int_sq (by linarith : x ^ 2 = m))
      · have hcomp : (x - k * y) ^ 2 - (k ^ 2 - 1) * y ^ 2 = m := by linarith
        by_cases hxky : x - k * y = 0
        · rw [hxky, zero_pow two_ne_zero, zero_sub] at hcomp
          rcases eq_or_lt_of_le hk with rfl | hk1
          · exact Or.inl (isSquare_nat_of_int_sq (by linarith : y ^ 2 = m))
          · exfalso
            have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
            have hk_pos : (0 : ℤ) ≤ k ^ 2 - 1 := by nlinarith only [hk1]
            linarith [neg_nonpos.mpr (mul_nonneg hk_pos (sq_nonneg y))]
        · exact lemma_Lem7_pos (abs_pos.mpr hxky) (abs_pos.mpr hy0) hm
            (by simpa [sq_abs] using hcomp)

/-- Sharp $\pm m$ Proposition `\label{Pr6}`: if $x^2 - 2kxy + y^2 = \pm m$ for $m \in \mathbb{N}$
and $x, y, k \in \mathbb{Z}$, then $m$ is a square or $m \ge 2k - 2$. -/
theorem prop_Pr6_pm {k x y : ℤ} {m : ℕ}
    (hsol : x ^ 2 - 2 * k * x * y + y ^ 2 = m ∨ x ^ 2 - 2 * k * x * y + y ^ 2 = -m) :
    IsSquare m ∨ (2 * k - 2 : ℤ) ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl ⟨0, rfl⟩
  · rcases le_or_gt k 0 with hk | hk1
    · exact Or.inr (by omega)
    · by_cases hy0 : y = 0
      · rw [hy0] at hsol
        rcases hsol with hp | hn
        · exact Or.inl (isSquare_nat_of_int_sq (by linarith : x ^ 2 = m))
        · exfalso; have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm; linarith [sq_nonneg x]
      · have hcomp : (x - k * y) ^ 2 - (k ^ 2 - 1) * y ^ 2 = m ∨
            (x - k * y) ^ 2 - (k ^ 2 - 1) * y ^ 2 = -m :=
          hsol.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
        by_cases hxky : x - k * y = 0
        · rw [hxky, zero_pow two_ne_zero, zero_sub] at hcomp
          rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
          · exact Or.inr (by omega)
          · have hk_pos : (0 : ℤ) ≤ k ^ 2 - 1 := by nlinarith only [hk2]
            rcases hcomp with hp | hn
            · exfalso; have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
              linarith [neg_nonpos.mpr (mul_nonneg hk_pos (sq_nonneg y))]
            · right
              have hy1 : (1 : ℤ) ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
              have hge := mul_le_mul_of_nonneg_left hy1 hk_pos
              have hk_lin : 2 * k - 2 ≤ k ^ 2 - 1 := by nlinarith only [hk2]
              linarith
        · exact lemma_Lem7_pm (abs_pos.mpr hxky) (abs_pos.mpr hy0) hm
            (by simpa [sq_abs] using hcomp)

/-- Counterexample showing the literal negative-sign bound $m \ge 2t + 2$ of Lemma `\label{Lem7}`
and Proposition `\label{Pr6}` fails at $(t, x, y, m) = (4, 3, 1, 6)$ and
$(k, x, y, m) = (4, 7, 1, 6)$. -/
theorem prop_Pr6_neg_sign_counterexample :
    ((3 : ℤ) ^ 2 - ((4 : ℤ) ^ 2 - 1) * 1 ^ 2 = -(6 : ℕ) ∧
      (7 : ℤ) ^ 2 - 2 * 4 * 7 * 1 + 1 ^ 2 = -(6 : ℕ)) ∧
      ¬ IsSquare (6 : ℕ) ∧ ¬ (2 * (4 : ℤ) + 2 ≤ (6 : ℕ)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, by decide⟩
  rintro ⟨r, hr⟩
  have hr3 : r ≤ 2 := by nlinarith only [hr]
  interval_cases r <;> norm_num at hr

/-- Second solution of the IMO 1988 problem over $\mathbb{Z}$ via `prop_Pr6_pos` (for even $k$)
and minimal $y > 0$ under the `Pell.PosPellFourGroup (k ^ 2 - 4)` action (for all $k$). -/
theorem imo1988_second_solution_int {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  set k : ℤ := (a ^ 2 + b ^ 2) / (a * b + 1)
  have hmul : (a * b + 1) * k = a ^ 2 + b ^ 2 := Int.mul_ediv_cancel' hdvd
  have hconic : imoConic k a b := by rw [imoConic_iff]; linarith
  have hk_pos : 0 < k := by
    have hab : 2 ≤ a * b + 1 := by linarith [mul_pos ha hb]
    have ha1 : 1 ≤ a ^ 2 := by have := sq_pos_of_pos ha; omega
    have hb1 : 1 ≤ b ^ 2 := by have := sq_pos_of_pos hb; omega
    by_contra hk0
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a * b + 1) (by omega : k ≤ 0)
    linarith
  rcases Int.even_or_odd k with ⟨t, hkt⟩ | _
  · set m : ℕ := k.natAbs
    have hm_eq : (m : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
    have hk2 : k = 2 * t := by omega
    have hsol : a ^ 2 - 2 * t * a * b + b ^ 2 = m := by
      rw [imoConic_iff] at hconic
      linear_combination hconic + a * b * hk2 - hm_eq
    rcases prop_Pr6_pos hsol with ⟨r, hr⟩ | hbound
    · refine ⟨(r : ℤ), ?_⟩
      rw [← hm_eq, hr, Int.natCast_mul]
    · exfalso; linarith [hkt]
  · classical
    let P (y : ℕ) : Prop := 0 < y ∧ ∃ x : ℤ, imoConic k x y
    have hP : ∃ y : ℕ, P y := ⟨b.natAbs, Int.natAbs_pos.mpr hb.ne', a, by
      rwa [Int.natAbs_of_nonneg hb.le]⟩
    set y0 : ℕ := Nat.find hP
    obtain ⟨hy0_pos, x0, hxy0⟩ := Nat.find_spec hP
    have hy0_min : ∀ y' : ℕ, P y' → y0 ≤ y' := fun _ h ↦ Nat.find_min' hP h
    have hy0Z : (0 : ℤ) < y0 := Int.natCast_pos.mpr hy0_pos
    set z : {w : ℤ × ℤ // imoConic k w.1 w.2} := ⟨(x0, y0), hxy0⟩
    have hx0_nonneg : 0 ≤ x0 := by
      by_contra hxneg
      have hc := imoConic_iff.mp hxy0
      have hy1 : (1 : ℤ) ≤ y0 := by omega
      have hky : k ≤ k * (y0 : ℤ) := by nlinarith only [hk_pos, hy1]
      have hterm : k ≤ (-x0) * (k * (y0 : ℤ)) := by nlinarith only [hky, hk_pos, hxneg]
      have hx1 : 1 ≤ x0 ^ 2 := by have := sq_pos_of_ne_zero (by omega : x0 ≠ 0); omega
      have hy1sq : 1 ≤ (y0 : ℤ) ^ 2 := by have := sq_pos_of_pos hy0Z; omega
      linarith [show (-x0) * (k * (y0 : ℤ)) = -(k * x0 * y0) by ring]
    rcases eq_or_lt_of_le hx0_nonneg with rfl | hx0_pos
    · have hc := imoConic_iff.mp hxy0; exact ⟨y0, by linarith⟩
    · have hzx := pellFourUnitGen_smul k z
      have hy_le_x : (y0 : ℤ) ≤ x0 := by
        have hle := hy0_min x0.natAbs ⟨Int.natAbs_pos.mpr hx0_pos.ne',
          (pellFourUnitGen k • z).1.1, by
            have hs := (pellFourUnitGen k • z).2
            rw [hzx] at hs; simpa [Int.natAbs_of_nonneg hx0_pos.le] using hs⟩
        omega
      set y' : ℤ := k * y0 - x0
      rcases lt_trichotomy y' 0 with hy'_neg | hy'_zero | hy'_pos
      · let hneg1 : Pell.PosPellFourGroup (k ^ 2 - 4) :=
          ⟨(-2, 0), by rw [Pell.isPosSignedPellFourSol_iff]; ring⟩
        have hneg_smul : (hneg1 • (pellFourUnitGen k)⁻¹ • z).1 = (-(y0 : ℤ), -y') := by
          rw [posPellFour_smul_coords, pellFourUnitGen_inv_smul]
          have h1 : (hneg1.1.1 + k * hneg1.1.2) / 2 = -1 := by
            change (-2 + k * 0) / 2 = -1; omega
          have h2 : (hneg1.1.1 - k * hneg1.1.2) / 2 = -1 := by
            change (-2 - k * 0) / 2 = -1; omega
          have h3 : hneg1.1.2 = 0 := rfl
          rw [h1, h2, h3]
          ext <;> dsimp only [z, y'] <;> ring
        have hy_le_neg : (y0 : ℤ) ≤ -y' := by
          have hle := hy0_min (-y').natAbs ⟨Int.natAbs_pos.mpr (by omega), -(y0 : ℤ), by
            have hs := (hneg1 • (pellFourUnitGen k)⁻¹ • z).2
            rw [hneg_smul, imoConic_iff] at hs
            rw [imoConic_iff, Int.natAbs_of_nonneg (by omega : 0 ≤ -y')]
            linarith⟩
          omega
        have hc := imoConic_iff.mp hxy0
        have hprod := mul_le_mul_of_nonneg_left (by linarith : (y0 : ℤ) ≤ x0 - k * y0) hx0_pos.le
        have hmul1 := mul_le_mul_of_nonneg_right (by linarith : (k + 1) * (y0 : ℤ) ≤ x0) hy0Z.le
        have hy1 : (1 : ℤ) ≤ (y0 : ℤ) ^ 2 := by have := sq_pos_of_pos hy0Z; omega
        have hky : k + 1 ≤ (k + 1) * (y0 : ℤ) ^ 2 := by nlinarith only [hk_pos, hy1]
        linarith [show x0 * (x0 - k * y0) = x0 ^ 2 - k * x0 * y0 by ring,
          show (k + 1) * (y0 : ℤ) ^ 2 = (k + 1) * y0 * y0 by ring]
      · have hc := imoConic_iff.mp hxy0
        have hxky : x0 = k * y0 := by linarith
        rw [hxky] at hc; ring_nf at hc; exact ⟨y0, by linarith⟩
      · have hy_le_pos : (y0 : ℤ) ≤ y' := by
          have hle := hy0_min y'.natAbs ⟨Int.natAbs_pos.mpr hy'_pos.ne', y0, by
            have hs := ((pellFourUnitGen k)⁻¹ • z).2
            rw [pellFourUnitGen_inv_smul] at hs
            simpa [Int.natAbs_of_nonneg hy'_pos.le] using hs⟩
          omega
        have hc := imoConic_iff.mp hxy0
        have hprod := mul_nonneg (by linarith : (0 : ℤ) ≤ x0 - y0)
          (by linarith : (0 : ℤ) ≤ (k - 1) * y0 - x0)
        rcases eq_or_lt_of_le (by omega : 1 ≤ k) with hk1 | hk2
        · exact ⟨1, by rw [← hk1]; norm_num⟩
        · exfalso
          have hnonpos := neg_nonpos.mpr (mul_nonneg (by omega : (0 : ℤ) ≤ k - 2)
            (sq_nonneg (y0 : ℤ)))
          linarith [show (x0 - y0) * ((k - 1) * y0 - x0) =
            -(x0 ^ 2 - k * x0 * y0 + y0 ^ 2) - (k - 2) * y0 ^ 2 by ring]

/-- Second solution of the IMO 1988 problem over $\mathbb{N}$. -/
theorem imo1988_second_solution_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  obtain ⟨r, hr⟩ := imo1988_second_solution_int (Int.natCast_pos.mpr ha)
    (Int.natCast_pos.mpr hb) (by exact_mod_cast hdvd)
  have hmul := Int.mul_ediv_cancel' (by exact_mod_cast hdvd : ((a : ℤ) * b + 1) ∣ a ^ 2 + b ^ 2)
  rw [hr] at hmul
  have hnat : a ^ 2 + b ^ 2 = (r.natAbs * r.natAbs) * (a * b + 1) := by
    zify; rw [abs_mul_abs_self]; linear_combination -hmul
  exact ⟨r.natAbs, Nat.div_eq_of_eq_mul_left (by omega : 0 < a * b + 1) hnat⟩

end Papers.arxiv_2601_15229
