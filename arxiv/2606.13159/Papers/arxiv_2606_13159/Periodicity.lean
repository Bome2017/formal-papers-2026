module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Formenti and Supreeti Kamilya,
   "The Curious Case of Reversible Elementary Second Order Cellular Automaton 115",
   arXiv:2606.13159 (v1), https://arxiv.org/abs/2606.13159v1, EPTCS 445 (2026), pp. 95-103,
   doi:10.4204/EPTCS.445.12. Original paper copyright (c) 2026 Enrico Formenti and
   Supreeti Kamilya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13159.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Periodicity of Finite Configurations for RESOCA 115

This module formalizes Section 4 (and Lemma 1 and Theorem 1 of Section 3) of Enrico Formenti and
Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*
(`arXiv:2606.13159v1`, EPTCS 445, 2026):

- **Left-boundary and right-boundary lemmas (Lemmas 2–5 of the paper)**:
  - `lemma_periodicity_1` (`\label{lem:periodicity-1}`): case $b_0 = 0, c_0 = 1$,
    establishing pure background for all $i \le -2$ and the modulo-3 recurrence for $d^t_{-1}$.
  - `lemma_periodicity_2` (`\label{lem:periodicity-2}`): pure background on column $1$
    (and by shift invariance, all columns $i \ge 1$) when $b_j = c_j = 0$ for all $j > 0$.
  - `lemma_periodicity_3` (`\label{lem:periodicity-3}`): case $b_0 = c_0 = 1$,
    establishing pure background for all $i \le -1$ and the modulo-3 recurrence for $d^t_0$.
  - `lemma_periodicity_4_repaired` (`\label{lem:periodicity-4}`, repaired statement):
    case $b_0 = 1, c_0 = 0$, establishing pure background for all $i \le -2$ and the modulo-3
    recurrence for $d^t_{-1}$ (together with `lemma_periodicity_4_source_counterexample`
    disproving the literal compiled statement's typo; see `README.md#formalization-notes`).
- **Periodicity of all finite configurations (Theorem 1,
  `\label{th:all-finite-cfg-are-periodic}`)**:
  `finite_pair_periodic`, proved by shifting the support to start at $0$, applying the
  boundary lemmas to confine non-background cells to $[\min \vec{c} - 1, \max \vec{c}]$, using
  pigeonhole on the finite state space of multiples of $3$, and cancelling via reversibility.
- **Period divisibility by 3 (Lemma 1, `\label{lem:nec-cond-period}`)**:
  `period_ge_three_and_three_dvd`, showing every finite configuration has minimal period
  $p \ge 3$ with $3 \mid p$, and `periodSet_eq_image_three_mul` ($\Pi = 3 H$).

(Corollary 1's support bounds and finite-iterate characterizations are formalized in
`Papers.arxiv_2606_13159.SupportBounds`.)

## Main declarations

* `Papers.arxiv_2606_13159.lemma_periodicity_1`, `Papers.arxiv_2606_13159.lemma_periodicity_2`,
  `lemma_periodicity_2_all_pos`, `lemma_periodicity_3`,
  `lemma_periodicity_4_repaired`, `lemma_periodicity_4_source_counterexample`.
* `Papers.arxiv_2606_13159.finite_pair_confined`, `Papers.arxiv_2606_13159.finite_pair_periodic`,
  `period_ge_three_and_three_dvd`, `isPeriod_iff_exists_isFinitePair`,
  `Papers.arxiv_2606_13159.periodSet_eq_image_three_mul`.

## Source correspondence

Corresponds to Sections 3 and 4 of `RESOCA115-revised.tex`
(`arXiv:2606.13159v1`):

- Theorem 1 (`\label{th:all-finite-cfg-are-periodic}`): `finite_pair_periodic`.
- Lemma 1 (`\label{lem:nec-cond-period}`): `Papers.arxiv_2606_13159.period_ge_three_and_three_dvd`,
  `Papers.arxiv_2606_13159.periodSet_eq_image_three_mul`.
- Lemma 2 (`\label{lem:periodicity-1}`): `Papers.arxiv_2606_13159.lemma_periodicity_1`.
- Lemma 3 (`\label{lem:periodicity-2}`): `Papers.arxiv_2606_13159.lemma_periodicity_2`,
  `Papers.arxiv_2606_13159.lemma_periodicity_2_all_pos`.
- Lemma 4 (`\label{lem:periodicity-3}`): `Papers.arxiv_2606_13159.lemma_periodicity_3`.
- Lemma 5 (`\label{lem:periodicity-4}`): `lemma_periodicity_4_repaired` (repaired),
  `Papers.arxiv_2606_13159.lemma_periodicity_4_source_counterexample`.

## Formalization notes

Documents and repairs the statement discrepancy in Lemma 5 (`\label{lem:periodicity-4}`), which
repeats $b_0 = c_0 = 1$ (instead of the disjoint Case 2 condition $b_0 = 1, c_0 = 0$ used in the
proof of Theorem 1) and shifts cell indices on the right-hand side of its recurrence for $d^t_{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_13159

/-! ### Helper arithmetic for ZMod 2 -/

private lemma zmod2_one_sub_add (a b : ZMod 2) : 1 - (a + b) = a + rule115 1 1 b :=
  (add_rule115_11y a b).symm

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_eq_zero_of_ne_one' {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  revert x h; decide

private def sndIter (b c : BinConfig) (t : ℕ) : BinConfig :=
  (resoca115^[t] (b, c)).2

private lemma sndIter_zero (b c : BinConfig) : sndIter b c 0 = c := rfl

private lemma sndIter_one (b c : BinConfig) (j : ℤ) :
    sndIter b c 1 j = b j + rule115 (c (j - 1)) (c j) (c (j + 1)) := rfl

private lemma sndIter_add_two (b c : BinConfig) (t : ℕ) (j : ℤ) :
    sndIter b c (t + 2) j =
      sndIter b c t j +
        rule115 (sndIter b c (t + 1) (j - 1)) (sndIter b c (t + 1) j)
          (sndIter b c (t + 1) (j + 1)) :=
  resoca115_iterate_add_two_snd t (b, c) j

/-! ### Left-boundary case $b_0 = 0, c_0 = 1$ -/

/-- Left-boundary confinement and recurrence in the case $b_0 = 0, c_0 = 1$: if $b_i = 0$ for all
$i \le 0$, $c_i = 0$ for all $i < 0$, and $c_0 = 1$, then writing $d^t = (f^t(b, c))_2$, every
column $i \le -2$ follows the background sequence `bgBit t` for all $t \in \mathbb{N}$, and for
all $t \ge 2$ column $d^t_{-1}$ satisfies
$d^t_{-1} = d^{t-1}_{-1}$ if $t \equiv 0 \pmod 3$, $d^t_{-1} = 1$ if $t \equiv 1 \pmod 3$, and
$d^t_{-1} = 1 - (d^{t-1}_0 + d^{t-2}_{-1})$ if $t \equiv 2 \pmod 3$ (in $\mathbb{Z}/2\mathbb{Z}$).
This holds without requiring finiteness of $b$ and $c$. -/
theorem lemma_periodicity_1 {b c : BinConfig}
    (hb : ∀ i : ℤ, i ≤ 0 → b i = 0)
    (hc_neg : ∀ i : ℤ, i < 0 → c i = 0)
    (hc0 : c 0 = 1) :
    (∀ t : ℕ, ∀ i : ℕ, 2 ≤ i → (resoca115^[t] (b, c)).2 (-(i : ℤ)) = bgBit t) ∧
    (∀ t : ℕ, 2 ≤ t →
      (resoca115^[t] (b, c)).2 (-1) =
        if t % 3 = 0 then (resoca115^[t - 1] (b, c)).2 (-1)
        else if t % 3 = 1 then 1
        else 1 - ((resoca115^[t - 1] (b, c)).2 0 + (resoca115^[t - 2] (b, c)).2 (-1))) := by
  have hmain : ∀ t : ℕ,
      (∀ i : ℕ, 2 ≤ i → sndIter b c t (-(i : ℤ)) = bgBit t) ∧
      (t % 3 = 1 → sndIter b c t (-1) = 1) ∧
      (2 ≤ t → sndIter b c t (-1) =
        if t % 3 = 0 then sndIter b c (t - 1) (-1)
        else if t % 3 = 1 then 1
        else 1 - (sndIter b c (t - 1) 0 + sndIter b c (t - 2) (-1))) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        refine ⟨?_, by omega, by omega⟩
        intro i hi
        rw [sndIter_zero, hc_neg _ (by omega), bgBit_of_mod_three_eq_zero (by omega)]
      | 1 =>
        refine ⟨?_, ?_, by omega⟩
        · intro i hi
          rw [sndIter_one, hb _ (by omega), hc_neg (-(i : ℤ) - 1) (by omega),
            hc_neg (-(i : ℤ)) (by omega), rule115_00x, zero_add,
            bgBit_of_mod_three_eq_one (by omega)]
        · intro _
          rw [sndIter_one, hb (-1) (by omega), hc_neg (-1 - 1) (by omega), hc_neg (-1) (by omega)]
          have h10 : (-1 : ℤ) + 1 = 0 := by omega
          rw [h10, hc0, rule115_00x, zero_add]
      | m + 2 =>
        have ih_m := ih m (by omega)
        have ih_m1 := ih (m + 1) (by omega)
        have hbg : ∀ i : ℕ, 2 ≤ i → sndIter b c (m + 2) (-(i : ℤ)) = bgBit (m + 2) := by
          intro i hi
          rw [sndIter_add_two b c m (-(i : ℤ))]
          have hprev2 := ih_m.1 i hi
          have hprev1_mid := ih_m1.1 i hi
          have hprev1_left : sndIter b c (m + 1) (-(i : ℤ) - 1) = bgBit (m + 1) := by
            have heq : -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) := by omega
            rw [heq]
            exact ih_m1.1 (i + 1) (by omega)
          have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
          rcases hmod with hm0 | hm1 | hm2
          · have hm_1 : m % 3 = 1 := by omega
            have hm1_0 : (m + 1) % 3 = 2 := by omega
            rw [hprev2, bgBit_of_mod_three_eq_one hm_1,
              hprev1_left, bgBit_of_mod_three_eq_two hm1_0,
              hprev1_mid, bgBit_of_mod_three_eq_two hm1_0,
              rule115_00x, bgBit_of_mod_three_eq_zero hm0]
            decide
          · have hm_2 : m % 3 = 2 := by omega
            have hm1_0 : (m + 1) % 3 = 0 := by omega
            rw [hprev2, bgBit_of_mod_three_eq_two hm_2,
              hprev1_left, bgBit_of_mod_three_eq_zero hm1_0,
              hprev1_mid, bgBit_of_mod_three_eq_zero hm1_0,
              rule115_00x, zero_add, bgBit_of_mod_three_eq_one hm1]
          · have hm_0 : m % 3 = 0 := by omega
            have hm1_1 : (m + 1) % 3 = 1 := by omega
            have hprev1_right : sndIter b c (m + 1) (-(i : ℤ) + 1) = 1 := by
              by_cases hi2 : i = 2
              · subst hi2
                have heq : -((2 : ℕ) : ℤ) + 1 = -1 := by omega
                rw [heq]
                exact ih_m1.2.1 hm1_1
              · have heq : -(i : ℤ) + 1 = -((i - 1 : ℕ) : ℤ) := by omega
                rw [heq, ih_m1.1 (i - 1) (by omega), bgBit_of_mod_three_eq_one hm1_1]
            rw [hprev2, bgBit_of_mod_three_eq_zero hm_0,
              hprev1_left, bgBit_of_mod_three_eq_one hm1_1,
              hprev1_mid, bgBit_of_mod_three_eq_one hm1_1,
              hprev1_right, rule115_x11, zero_add, bgBit_of_mod_three_eq_two hm2]
        have hrec : sndIter b c (m + 2) (-1) =
            if (m + 2) % 3 = 0 then sndIter b c (m + 1) (-1)
            else if (m + 2) % 3 = 1 then 1
            else 1 - (sndIter b c (m + 1) 0 + sndIter b c m (-1)) := by
          rw [sndIter_add_two b c m (-1)]
          have hleft_eq : (-1 : ℤ) - 1 = -((2 : ℕ) : ℤ) := by omega
          have hright_eq : (-1 : ℤ) + 1 = 0 := by omega
          rw [hleft_eq, hright_eq]
          have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
          rcases hmod with hm0 | hm1 | hm2
          · have hm_1 : m % 3 = 1 := by omega
            have hm1_2 : (m + 1) % 3 = 2 := by omega
            simp only [hm0, ↓reduceIte]
            rw [ih_m.2.1 hm_1, ih_m1.1 2 (by omega),
              bgBit_of_mod_three_eq_two hm1_2, one_add_rule115_0xy]
          · have hm1_0 : (m + 1) % 3 = 0 := by omega
            have hge2 : 2 ≤ m + 1 := by omega
            have hprev_eq : sndIter b c (m + 1) (-1) = sndIter b c m (-1) := by
              have h := ih_m1.2.2 hge2
              simp only [hm1_0, ↓reduceIte] at h
              simpa using h
            simp only [hm1, one_ne_zero, ↓reduceIte]
            rw [ih_m1.1 2 (by omega),
              bgBit_of_mod_three_eq_zero hm1_0, hprev_eq, add_rule115_0xy]
          · have hm1_1 : (m + 1) % 3 = 1 := by omega
            have hne0 : (m + 2) % 3 ≠ 0 := by omega
            have hne1 : (m + 2) % 3 ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceIte]
            rw [ih_m1.1 2 (by omega),
              bgBit_of_mod_three_eq_one hm1_1, ih_m1.2.1 hm1_1, add_rule115_11y, add_comm]
        refine ⟨hbg, ?_, fun _ ↦ by simpa using hrec⟩
        intro hm1
        rw [hrec]
        simp [hm1]
  exact ⟨fun t i hi ↦ (hmain t).1 i hi, fun t ht ↦ (hmain t).2.2 ht⟩

/-! ### Right-boundary background propagation -/

/-- Right-boundary background propagation across all strictly positive columns: if $b_j = c_j = 0$
for all $j > 0$, then $(f^t(b, c))_2(i) = \mathrm{bgBit}(t)$ for all $t \in \mathbb{N}$ and all
$i > 0$. This holds without requiring finiteness of $b$ and $c$. -/
theorem lemma_periodicity_2_all_pos {b c : BinConfig}
    (hb : ∀ j : ℤ, 0 < j → b j = 0)
    (hc : ∀ j : ℤ, 0 < j → c j = 0) :
    ∀ t : ℕ, ∀ i : ℤ, 0 < i → (resoca115^[t] (b, c)).2 i = bgBit t := by
  change ∀ t : ℕ, ∀ i : ℤ, 0 < i → sndIter b c t i = bgBit t
  intro t
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi
    match n with
    | 0 =>
      rw [sndIter_zero, hc i hi, bgBit_of_mod_three_eq_zero (by omega)]
    | 1 =>
      rw [sndIter_one, hb i hi, hc i hi, hc (i + 1) (by omega), rule115_x00, zero_add,
        bgBit_of_mod_three_eq_one (by omega)]
    | m + 2 =>
      rw [sndIter_add_two b c m i, ih m (by omega) i hi, ih (m + 1) (by omega) i hi,
        ih (m + 1) (by omega) (i + 1) (by omega)]
      have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · have hm_1 : m % 3 = 1 := by omega
        have hm1_2 : (m + 1) % 3 = 2 := by omega
        rw [bgBit_of_mod_three_eq_one hm_1, bgBit_of_mod_three_eq_two hm1_2,
          rule115_x00, bgBit_of_mod_three_eq_zero hm0]
        decide
      · have hm_2 : m % 3 = 2 := by omega
        have hm1_0 : (m + 1) % 3 = 0 := by omega
        rw [bgBit_of_mod_three_eq_two hm_2, bgBit_of_mod_three_eq_zero hm1_0,
          rule115_x00, zero_add, bgBit_of_mod_three_eq_one hm1]
      · have hm_0 : m % 3 = 0 := by omega
        have hm1_1 : (m + 1) % 3 = 1 := by omega
        rw [bgBit_of_mod_three_eq_zero hm_0, bgBit_of_mod_three_eq_one hm1_1,
          rule115_x11, zero_add, bgBit_of_mod_three_eq_two hm2]

/-- Right-boundary background propagation at column $1$: if $b_j = c_j = 0$ for all $j > 0$, then
column $1$ follows the background sequence `bgBit t` for all $t \in \mathbb{N}$. -/
theorem lemma_periodicity_2 {b c : BinConfig}
    (hb : ∀ j : ℤ, 0 < j → b j = 0)
    (hc : ∀ j : ℤ, 0 < j → c j = 0) :
    ∀ t : ℕ, (resoca115^[t] (b, c)).2 1 = bgBit t :=
  fun t ↦ lemma_periodicity_2_all_pos hb hc t 1 (by omega)

/-! ### Left-boundary case $b_0 = 1, c_0 = 1$ -/

/-- Left-boundary confinement and recurrence in the case $b_0 = 1, c_0 = 1$: if $b_i = c_i = 0$
for all $i < 0$ and $b_0 = c_0 = 1$, then writing $d^t = (f^t(b, c))_2$, every column $i \le -1$
follows the background sequence `bgBit t` for all $t \in \mathbb{N}$, and for all $t \ge 2$ column
$d^t_0$ satisfies $d^t_0 = d^{t-1}_0$ if $t \equiv 0 \pmod 3$, $d^t_0 = 1$ if $t \equiv 1 \pmod 3$,
and $d^t_0 = 1 - (d^{t-1}_1 + d^{t-2}_0)$ if $t \equiv 2 \pmod 3$ (in $\mathbb{Z}/2\mathbb{Z}$).
This holds without requiring finiteness of $b$ and $c$. -/
theorem lemma_periodicity_3 {b c : BinConfig}
    (hb_neg : ∀ i : ℤ, i < 0 → b i = 0)
    (hc_neg : ∀ i : ℤ, i < 0 → c i = 0)
    (hb0 : b 0 = 1) (hc0 : c 0 = 1) :
    (∀ t : ℕ, ∀ i : ℕ, 1 ≤ i → (resoca115^[t] (b, c)).2 (-(i : ℤ)) = bgBit t) ∧
    (∀ t : ℕ, 2 ≤ t →
      (resoca115^[t] (b, c)).2 0 =
        if t % 3 = 0 then (resoca115^[t - 1] (b, c)).2 0
        else if t % 3 = 1 then 1
        else 1 - ((resoca115^[t - 1] (b, c)).2 1 + (resoca115^[t - 2] (b, c)).2 0)) := by
  have hmain : ∀ t : ℕ,
      (∀ i : ℕ, 1 ≤ i → sndIter b c t (-(i : ℤ)) = bgBit t) ∧
      (t % 3 = 1 → sndIter b c t 0 = 1) ∧
      (2 ≤ t → sndIter b c t 0 =
        if t % 3 = 0 then sndIter b c (t - 1) 0
        else if t % 3 = 1 then 1
        else 1 - (sndIter b c (t - 1) 1 + sndIter b c (t - 2) 0)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        refine ⟨?_, by omega, by omega⟩
        intro i hi
        rw [sndIter_zero, hc_neg _ (by omega), bgBit_of_mod_three_eq_zero (by omega)]
      | 1 =>
        refine ⟨?_, ?_, by omega⟩
        · intro i hi
          rw [sndIter_one, hb_neg _ (by omega), hc_neg (-(i : ℤ) - 1) (by omega),
            hc_neg (-(i : ℤ)) (by omega), rule115_00x, zero_add,
            bgBit_of_mod_three_eq_one (by omega)]
        · intro _
          rw [sndIter_one, hb0, hc_neg (0 - 1) (by omega), hc0, rule115_01x, add_zero]
      | m + 2 =>
        have ih_m := ih m (by omega)
        have ih_m1 := ih (m + 1) (by omega)
        have hbg : ∀ i : ℕ, 1 ≤ i → sndIter b c (m + 2) (-(i : ℤ)) = bgBit (m + 2) := by
          intro i hi
          rw [sndIter_add_two b c m (-(i : ℤ))]
          have hprev2 := ih_m.1 i hi
          have hprev1_mid := ih_m1.1 i hi
          have hprev1_left : sndIter b c (m + 1) (-(i : ℤ) - 1) = bgBit (m + 1) := by
            have heq : -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) := by omega
            rw [heq]
            exact ih_m1.1 (i + 1) (by omega)
          have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
          rcases hmod with hm0 | hm1 | hm2
          · have hm_1 : m % 3 = 1 := by omega
            have hm1_2 : (m + 1) % 3 = 2 := by omega
            rw [hprev2, bgBit_of_mod_three_eq_one hm_1,
              hprev1_left, bgBit_of_mod_three_eq_two hm1_2,
              hprev1_mid, bgBit_of_mod_three_eq_two hm1_2,
              rule115_00x, bgBit_of_mod_three_eq_zero hm0]
            decide
          · have hm_2 : m % 3 = 2 := by omega
            have hm1_0 : (m + 1) % 3 = 0 := by omega
            rw [hprev2, bgBit_of_mod_three_eq_two hm_2,
              hprev1_left, bgBit_of_mod_three_eq_zero hm1_0,
              hprev1_mid, bgBit_of_mod_three_eq_zero hm1_0,
              rule115_00x, zero_add, bgBit_of_mod_three_eq_one hm1]
          · have hm_0 : m % 3 = 0 := by omega
            have hm1_1 : (m + 1) % 3 = 1 := by omega
            have hprev1_right : sndIter b c (m + 1) (-(i : ℤ) + 1) = 1 := by
              by_cases hi1 : i = 1
              · subst hi1
                have heq : -((1 : ℕ) : ℤ) + 1 = 0 := by omega
                rw [heq]
                exact ih_m1.2.1 hm1_1
              · have heq : -(i : ℤ) + 1 = -((i - 1 : ℕ) : ℤ) := by omega
                rw [heq, ih_m1.1 (i - 1) (by omega), bgBit_of_mod_three_eq_one hm1_1]
            rw [hprev2, bgBit_of_mod_three_eq_zero hm_0,
              hprev1_left, bgBit_of_mod_three_eq_one hm1_1,
              hprev1_mid, bgBit_of_mod_three_eq_one hm1_1,
              hprev1_right, rule115_x11, zero_add, bgBit_of_mod_three_eq_two hm2]
        have hrec : sndIter b c (m + 2) 0 =
            if (m + 2) % 3 = 0 then sndIter b c (m + 1) 0
            else if (m + 2) % 3 = 1 then 1
            else 1 - (sndIter b c (m + 1) 1 + sndIter b c m 0) := by
          rw [sndIter_add_two b c m 0]
          have hleft_eq : (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) := by omega
          have hright_eq : (0 : ℤ) + 1 = 1 := by omega
          rw [hleft_eq, hright_eq]
          have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
          rcases hmod with hm0 | hm1 | hm2
          · have hm_1 : m % 3 = 1 := by omega
            have hm1_2 : (m + 1) % 3 = 2 := by omega
            simp only [hm0, ↓reduceIte]
            rw [ih_m.2.1 hm_1, ih_m1.1 1 (by omega),
              bgBit_of_mod_three_eq_two hm1_2, one_add_rule115_0xy]
          · have hm1_0 : (m + 1) % 3 = 0 := by omega
            have hge2 : 2 ≤ m + 1 := by omega
            have hprev_eq : sndIter b c (m + 1) 0 = sndIter b c m 0 := by
              have h := ih_m1.2.2 hge2
              simp only [hm1_0, ↓reduceIte] at h
              simpa using h
            simp only [hm1, one_ne_zero, ↓reduceIte]
            rw [ih_m1.1 1 (by omega),
              bgBit_of_mod_three_eq_zero hm1_0, hprev_eq, add_rule115_0xy]
          · have hm1_1 : (m + 1) % 3 = 1 := by omega
            have hne0 : (m + 2) % 3 ≠ 0 := by omega
            have hne1 : (m + 2) % 3 ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceIte]
            rw [ih_m1.1 1 (by omega),
              bgBit_of_mod_three_eq_one hm1_1, ih_m1.2.1 hm1_1, add_rule115_11y, add_comm]
        refine ⟨hbg, ?_, fun _ ↦ by simpa using hrec⟩
        intro hm1
        rw [hrec]
        simp [hm1]
  exact ⟨fun t i hi ↦ (hmain t).1 i hi, fun t ht ↦ (hmain t).2.2 ht⟩

/-! ### Left-boundary case $b_0 = 1, c_0 = 0$ -/

/-- Left-boundary confinement and recurrence in the case $b_0 = 1, c_0 = 0$: if $b_i = c_i = 0$
for all $i < 0$, $b_0 = 1$, and $c_0 = 0$, then writing $d^t = (f^t(b, c))_2$, every column
$i \le -2$ follows the background sequence `bgBit t` for all $t \in \mathbb{N}$, and for all
$t \ge 2$ column $d^t_{-1}$ satisfies $d^t_{-1} = d^{t-1}_{-1}$ if $t \equiv 0 \pmod 3$,
$d^t_{-1} = 1$ if $t \equiv 1 \pmod 3$, and $d^t_{-1} = 1 - (d^{t-1}_0 + d^{t-2}_{-1})$ if
$t \equiv 2 \pmod 3$ (in $\mathbb{Z}/2\mathbb{Z}$). This holds without requiring finiteness of
$b$ and $c$. -/
theorem lemma_periodicity_4_repaired {b c : BinConfig}
    (hb_neg : ∀ i : ℤ, i < 0 → b i = 0)
    (hc_neg : ∀ i : ℤ, i < 0 → c i = 0)
    (hb0 : b 0 = 1) (hc0 : c 0 = 0) :
    (∀ t : ℕ, ∀ i : ℕ, 2 ≤ i → (resoca115^[t] (b, c)).2 (-(i : ℤ)) = bgBit t) ∧
    (∀ t : ℕ, 2 ≤ t →
      (resoca115^[t] (b, c)).2 (-1) =
        if t % 3 = 0 then (resoca115^[t - 1] (b, c)).2 (-1)
        else if t % 3 = 1 then 1
        else 1 - ((resoca115^[t - 1] (b, c)).2 0 + (resoca115^[t - 2] (b, c)).2 (-1))) := by
  have hd1_neg : ∀ j : ℤ, j < 0 → sndIter b c 1 j = 1 := by
    intro j hj
    rw [sndIter_one, hb_neg j hj, hc_neg (j - 1) (by omega), hc_neg j hj, rule115_00x, zero_add]
  have hd1_zero : sndIter b c 1 0 = 0 := by
    rw [sndIter_one, hb0, hc_neg (0 - 1) (by omega), hc0, rule115_00x]
    decide
  have hd2_le_neg2 : ∀ j : ℤ, j ≤ -2 → sndIter b c 2 j = 0 := by
    intro j hj
    rw [sndIter_add_two b c 0 j, sndIter_zero, hc_neg j (by omega), hd1_neg (j - 1) (by omega),
      hd1_neg j (by omega), hd1_neg (j + 1) (by omega), rule115_x11, zero_add]
  have hd2_neg1 : sndIter b c 2 (-1) = 1 := by
    rw [sndIter_add_two b c 0 (-1), sndIter_zero, hc_neg (-1) (by omega),
      hd1_neg (-1 - 1) (by omega), hd1_neg (-1) (by omega)]
    have h0 : (-1 : ℤ) + 1 = 0 := by omega
    rw [h0, hd1_zero, zero_add]
    decide
  have hd2_zero : sndIter b c 2 0 = 1 := by
    rw [sndIter_add_two b c 0 0, sndIter_zero, hc0, hd1_neg (0 - 1) (by omega),
      hd1_zero, rule115_10x, zero_add]
  have hd3_le_neg2 : ∀ j : ℤ, j ≤ -2 → sndIter b c 3 j = 0 := by
    intro j hj
    rw [sndIter_add_two b c 1 j, hd1_neg j (by omega), hd2_le_neg2 (j - 1) (by omega),
      hd2_le_neg2 j hj, rule115_00x]
    decide
  have hd3_neg1 : sndIter b c 3 (-1) = 1 := by
    rw [sndIter_add_two b c 1 (-1), hd1_neg (-1) (by omega),
      hd2_le_neg2 (-1 - 1) (by omega), hd2_neg1]
    have h0 : (-1 : ℤ) + 1 = 0 := by omega
    rw [h0, hd2_zero, rule115_01x, add_zero]
  have hpair3 : resoca115^[3] (b, c) = (sndIter b c 2, sndIter b c 3) := by
    ext j
    · exact congrFun (resoca115_iterate_succ_fst 2 (b, c)) j
    · rfl
  let q : BinConfigPair := shiftPair (-1) (sndIter b c 2, sndIter b c 3)
  have hL3 := lemma_periodicity_3 (b := q.1) (c := q.2)
    (fun i hi ↦ by simp only [q, shiftPair_fst, shiftConfig_apply]; exact hd2_le_neg2 _ (by omega))
    (fun i hi ↦ by simp only [q, shiftPair_snd, shiftConfig_apply]; exact hd3_le_neg2 _ (by omega))
    (by simp only [q, shiftPair_fst, shiftConfig_apply, zero_add]; exact hd2_neg1)
    (by simp only [q, shiftPair_snd, shiftConfig_apply, zero_add]; exact hd3_neg1)
  have hshift_iter : ∀ s : ℕ, ∀ j : ℤ,
      sndIter b c (s + 3) (j - 1) = (resoca115^[s] q).2 j := by
    intro s j
    have h1 : resoca115^[s] q = shiftPair (-1) (resoca115^[s + 3] (b, c)) := by
      rw [Function.iterate_add_apply, hpair3, ← resoca115_iterate_shiftPair]
    rw [h1, shiftPair_snd, shiftConfig_apply]
    exact congrArg (sndIter b c (s + 3)) (by omega)
  constructor
  · intro t i hi
    match t with
    | 0 =>
      change sndIter b c 0 (-(i : ℤ)) = bgBit 0
      rw [sndIter_zero, hc_neg _ (by omega), bgBit_of_mod_three_eq_zero (by omega)]
    | 1 =>
      change sndIter b c 1 (-(i : ℤ)) = bgBit 1
      rw [hd1_neg _ (by omega), bgBit_of_mod_three_eq_one (by omega)]
    | 2 =>
      change sndIter b c 2 (-(i : ℤ)) = bgBit 2
      rw [hd2_le_neg2 _ (by omega), bgBit_of_mod_three_eq_two (by omega)]
    | s + 3 =>
      have heq : -(i : ℤ) = -((i - 1 : ℕ) : ℤ) - 1 := by omega
      change sndIter b c (s + 3) (-(i : ℤ)) = bgBit (s + 3)
      rw [heq, hshift_iter s (-((i - 1 : ℕ) : ℤ)), hL3.1 s (i - 1) (by omega), bgBit_add_three]
  · intro t ht
    match t with
    | 2 =>
      have hne0 : (2 : ℕ) % 3 ≠ 0 := by omega
      have hne1 : (2 : ℕ) % 3 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      change sndIter b c 2 (-1) = 1 - (sndIter b c 1 0 + sndIter b c 0 (-1))
      rw [hd2_neg1, hd1_zero, sndIter_zero, hc_neg (-1) (by omega)]
      decide
    | 3 =>
      have heq0 : (3 : ℕ) % 3 = 0 := by omega
      simp only [heq0, ↓reduceIte]
      change sndIter b c 3 (-1) = sndIter b c 2 (-1)
      rw [hd3_neg1, hd2_neg1]
    | 4 =>
      have hne0 : (4 : ℕ) % 3 ≠ 0 := by omega
      have heq1 : (4 : ℕ) % 3 = 1 := by omega
      simp only [hne0, heq1, ↓reduceIte]
      change sndIter b c 4 (-1) = 1
      rw [sndIter_add_two b c 2 (-1), hd2_neg1, hd3_le_neg2 (-1 - 1) (by omega),
        hd3_neg1, rule115_01x, add_zero]
    | s + 5 =>
      have hs2 : 2 ≤ s + 2 := by omega
      have hrec := hL3.2 (s + 2) hs2
      have hq_eta : (q.1, q.2) = q := rfl
      rw [hq_eta] at hrec
      have h0 : sndIter b c (s + 5) (-1) = (resoca115^[s + 2] q).2 0 := by
        simpa using hshift_iter (s + 2) 0
      have h1 : sndIter b c (s + 4) (-1) = (resoca115^[s + 1] q).2 0 := by
        simpa using hshift_iter (s + 1) 0
      have h2 : sndIter b c (s + 3) (-1) = (resoca115^[s] q).2 0 := by
        simpa using hshift_iter s 0
      have h3 : sndIter b c (s + 4) 0 = (resoca115^[s + 1] q).2 1 := by
        simpa using hshift_iter (s + 1) 1
      have hmod0 : (s + 5) % 3 = (s + 2) % 3 := by omega
      have hs51 : s + 5 - 1 = s + 4 := by omega
      have hs52 : s + 5 - 2 = s + 3 := by omega
      have hs21 : s + 2 - 1 = s + 1 := by omega
      have hs22 : s + 2 - 2 = s := by omega
      change sndIter b c (s + 5) (-1) =
        if (s + 5) % 3 = 0 then sndIter b c (s + 5 - 1) (-1)
        else if (s + 5) % 3 = 1 then 1
        else 1 - (sndIter b c (s + 5 - 1) 0 + sndIter b c (s + 5 - 2) (-1))
      rw [h0, hrec, hmod0, hs51, hs52, hs21, hs22, h1, h2, h3]

/-- Counterexample showing that the unshifted recurrence for $d^t_{-1}$ fails under both
$b_0 = c_0 = 1$ and $b_0 = 1, c_0 = 0$: for the finite pair $(\underline{u}, \underline{u})$ at
$t = 3$, $d^3_{-1} = 0 \ne 1 = d^2_0$; and for the finite pair $(\underline{u}, \underline{0})$
at $t = 5$, $d^5_{-1} = 0 \ne 1 = 1 - (d^4_1 + d^3_0)$. -/
theorem lemma_periodicity_4_source_counterexample :
    (IsFinitePair (unitConfig, unitConfig) ∧
      (∀ i : ℤ, i < 0 → unitConfig i = 0) ∧ unitConfig 0 = 1 ∧
      (resoca115^[3] (unitConfig, unitConfig)).2 (-1) ≠
        (resoca115^[2] (unitConfig, unitConfig)).2 0) ∧
    (IsFinitePair (unitConfig, zeroConfig) ∧
      (∀ i : ℤ, i < 0 → unitConfig i = 0) ∧ (∀ i : ℤ, i < 0 → zeroConfig i = 0) ∧
      unitConfig 0 = 1 ∧ zeroConfig 0 = 0 ∧
      (resoca115^[5] (unitConfig, zeroConfig)).2 (-1) ≠
        1 - ((resoca115^[4] (unitConfig, zeroConfig)).2 1 +
          (resoca115^[3] (unitConfig, zeroConfig)).2 0)) := by
  refine ⟨⟨⟨isFiniteConfig_unit, isFiniteConfig_unit⟩,
    fun i hi ↦ unitConfig_of_ne_zero (by omega), unitConfig_zero, ?_⟩,
    ⟨⟨isFiniteConfig_unit, isFiniteConfig_zero⟩,
    fun i hi ↦ unitConfig_of_ne_zero (by omega), fun _ _ ↦ zeroConfig_apply _,
    unitConfig_zero, zeroConfig_apply 0, ?_⟩⟩
  · have hL3 := lemma_periodicity_3 (b := unitConfig) (c := unitConfig)
      (fun i hi ↦ unitConfig_of_ne_zero (by omega))
      (fun i hi ↦ unitConfig_of_ne_zero (by omega))
      unitConfig_zero unitConfig_zero
    have hneg1 : (resoca115^[3] (unitConfig, unitConfig)).2 (-1) = 0 := by
      have h := hL3.1 3 1 (by omega)
      simpa [bgBit_def] using h
    have hpos1 : (resoca115^[1] (unitConfig, unitConfig)).2 1 = 1 := by
      have h := lemma_periodicity_2 (b := unitConfig) (c := unitConfig)
        (fun j hj ↦ unitConfig_of_ne_zero (by omega))
        (fun j hj ↦ unitConfig_of_ne_zero (by omega)) 1
      rw [h]; rfl
    have h0_2 : (resoca115^[2] (unitConfig, unitConfig)).2 0 = 1 := by
      have h := hL3.2 2 (by omega)
      simp only [show (2 : ℕ) % 3 = 2 by omega, show (2 : ℕ) - 1 = 1 by omega,
        show (2 : ℕ) - 2 = 0 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
      rw [h, hpos1]
      change 1 - (1 + unitConfig 0) = 1
      rw [unitConfig_zero]
      decide
    rw [hneg1, h0_2]
    decide
  · have hL4 := lemma_periodicity_4_repaired (b := unitConfig) (c := zeroConfig)
      (fun i hi ↦ unitConfig_of_ne_zero (by omega))
      (fun _ _ ↦ zeroConfig_apply _) unitConfig_zero (zeroConfig_apply 0)
    have hL2 := lemma_periodicity_2_all_pos (b := unitConfig) (c := zeroConfig)
      (fun j hj ↦ unitConfig_of_ne_zero (by omega))
      (fun _ _ ↦ zeroConfig_apply _)
    have hd0 : ∀ j : ℤ, (resoca115^[0] (unitConfig, zeroConfig)).2 j = 0 := fun _ ↦ rfl
    have hd1_neg1 : (resoca115^[1] (unitConfig, zeroConfig)).2 (-1) = 1 := by
      simp [resoca115_snd_apply]
    have hd1_0 : (resoca115^[1] (unitConfig, zeroConfig)).2 0 = 0 := by
      simp only [Function.iterate_one, resoca115_snd_apply, unitConfig_zero, zeroConfig_apply,
        rule115_zero_mid]
      decide
    have hd2_neg1 : (resoca115^[2] (unitConfig, zeroConfig)).2 (-1) = 1 := by
      have h := hL4.2 2 (by omega)
      simp only [show (2 : ℕ) % 3 = 2 by omega, show (2 : ℕ) - 1 = 1 by omega,
        show (2 : ℕ) - 2 = 0 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
      rw [h, hd1_0, hd0]
      decide
    have hd2_0 : (resoca115^[2] (unitConfig, zeroConfig)).2 0 = 1 := by
      rw [resoca115_iterate_add_two_snd 0, hd0, zero_add,
        show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega, hd1_neg1, hd1_0,
        rule115_10x]
    have hd2_1 : (resoca115^[2] (unitConfig, zeroConfig)).2 1 = 0 := by
      rw [hL2 2 1 (by omega)]; rfl
    have hd3_neg1 : (resoca115^[3] (unitConfig, zeroConfig)).2 (-1) = 1 := by
      have h := hL4.2 3 (by omega)
      simp only [show (3 : ℕ) % 3 = 0 by omega, show (3 : ℕ) - 1 = 2 by omega, ↓reduceIte] at h
      rw [h, hd2_neg1]
    have hd3_0 : (resoca115^[3] (unitConfig, zeroConfig)).2 0 = 1 := by
      rw [resoca115_iterate_add_two_snd 1, hd1_0, zero_add,
        show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega,
        hd2_neg1, hd2_0, hd2_1]
      decide
    have hd3_1 : (resoca115^[3] (unitConfig, zeroConfig)).2 1 = 0 := by
      rw [hL2 3 1 (by omega)]; rfl
    have hd4_0 : (resoca115^[4] (unitConfig, zeroConfig)).2 0 = 0 := by
      rw [resoca115_iterate_add_two_snd 2, hd2_0,
        show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega,
        hd3_neg1, hd3_0, hd3_1]
      decide
    have hd4_1 : (resoca115^[4] (unitConfig, zeroConfig)).2 1 = 1 := by
      rw [hL2 4 1 (by omega)]; rfl
    have hd5_neg1 : (resoca115^[5] (unitConfig, zeroConfig)).2 (-1) = 0 := by
      have h := hL4.2 5 (by omega)
      simp only [show (5 : ℕ) % 3 = 2 by omega, show (5 : ℕ) - 1 = 4 by omega,
        show (5 : ℕ) - 2 = 3 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
      rw [h, hd4_0, hd3_neg1]
      decide
    rw [hd5_neg1, hd4_1, hd3_0]
    decide

/-! ### Confinement and Theorem 1 (`\label{th:all-finite-cfg-are-periodic}`) -/

/-- Unified confinement lemma: if a configuration pair $(b, c)$ has $b_i = c_i = 0$ for all
$i < m$ and all $i > M$, then for every $t \in \mathbb{N}$ and every site $i$ outside
$[m - 1, M]$, $(f^t(b, c))_1(i) = \mathrm{bgFstBit}(t)$ and
$(f^t(b, c))_2(i) = \mathrm{bgBit}(t)$. -/
theorem finite_pair_confined {p : BinConfigPair} {m M : ℤ}
    (hleft : ∀ i : ℤ, i < m → p.1 i = 0 ∧ p.2 i = 0)
    (hright : ∀ i : ℤ, M < i → p.1 i = 0 ∧ p.2 i = 0) :
    ∀ t : ℕ, ∀ i : ℤ, (i < m - 1 ∨ M < i) →
      (resoca115^[t] p).1 i = bgFstBit t ∧ (resoca115^[t] p).2 i = bgBit t := by
  -- First prove the second-component statement for all t ∈ ℕ, then deduce the first component.
  have hsnd : ∀ t : ℕ, ∀ i : ℤ, (i < m - 1 ∨ M < i) →
      (resoca115^[t] p).2 i = bgBit t := by
    intro t i hi
    rcases hi with hil | hir
    · -- Shift by m so that everything < 0 is (0, 0).
      let q : BinConfigPair := shiftPair m p
      have hq_neg : ∀ j : ℤ, j < 0 → q.1 j = 0 ∧ q.2 j = 0 :=
        fun j hj ↦ hleft (j + m) (by omega)
      have hlink : (resoca115^[t] p).2 i = (resoca115^[t] q).2 (i - m) := by
        rw [resoca115_iterate_shiftPair, shiftPair_snd, shiftConfig_apply]
        exact congrArg ((resoca115^[t] p).2) (by omega)
      rw [hlink]
      -- Case split on (q.1 0, q.2 0)
      have hq10 : q.1 0 = 0 ∨ q.1 0 = 1 := zmod2_zero_or_one (q.1 0)
      have hq20 : q.2 0 = 0 ∨ q.2 0 = 1 := zmod2_zero_or_one (q.2 0)
      have hik : 2 ≤ (m - i).toNat := by omega
      have hieq : i - m = -(((m - i).toNat : ℕ) : ℤ) := by omega
      rw [hieq]
      rcases hq10 with h10 | h10 <;> rcases hq20 with h20 | h20
      · by_cases hex : ∃ j : ℤ, 0 ≤ j ∧ (q.1 j = 1 ∨ q.2 j = 1)
        · have hexN : ∃ k : ℕ, q.1 (k : ℤ) = 1 ∨ q.2 (k : ℤ) = 1 := by
            rcases hex with ⟨j, hj0, hj⟩
            exact ⟨j.toNat, by rwa [Int.toNat_of_nonneg hj0]⟩
          classical
          let k0 : ℕ := Nat.find hexN
          have hk0_spec : q.1 (k0 : ℤ) = 1 ∨ q.2 (k0 : ℤ) = 1 := Nat.find_spec hexN
          have hk0_min : ∀ j : ℤ, j < (k0 : ℤ) → q.1 j = 0 ∧ q.2 j = 0 := by
            intro j hj
            by_cases hj0 : j < 0
            · exact hq_neg j hj0
            · have hlt : j.toNat < k0 := by omega
              have hnot := Nat.find_min hexN hlt
              rw [Int.toNat_of_nonneg (by omega)] at hnot
              push Not at hnot
              exact ⟨zmod2_eq_zero_of_ne_one' hnot.1, zmod2_eq_zero_of_ne_one' hnot.2⟩
          let q' : BinConfigPair := shiftPair (k0 : ℤ) q
          have hlink' : (resoca115^[t] q).2 (-(((m - i).toNat : ℕ) : ℤ)) =
              (resoca115^[t] q').2 (-(((m - i).toNat + k0 : ℕ) : ℤ)) := by
            have hsh := resoca115_iterate_shiftPair t (k0 : ℤ) q
            have h2 := congrArg (fun r : BinConfigPair ↦ r.2 (-(((m - i).toNat + k0 : ℕ) : ℤ))) hsh
            dsimp only [q']
            rw [h2, shiftPair_snd, shiftConfig_apply]
            exact congrArg ((resoca115^[t] q).2) (by omega)
          rw [hlink']
          have hq'1 : q'.1 0 = 0 ∨ q'.1 0 = 1 := zmod2_zero_or_one (q'.1 0)
          have hq'2 : q'.2 0 = 0 ∨ q'.2 0 = 1 := zmod2_zero_or_one (q'.2 0)
          have hq'neg1 : ∀ j : ℤ, j < 0 → q'.1 j = 0 :=
            fun j hj ↦ (hk0_min (j + k0) (by omega)).1
          have hq'neg2 : ∀ j : ℤ, j < 0 → q'.2 j = 0 :=
            fun j hj ↦ (hk0_min (j + k0) (by omega)).2
          rcases hq'1 with h1' | h1' <;> rcases hq'2 with h2' | h2'
          · exfalso
            have hq'1_eq : q'.1 0 = q.1 (k0 : ℤ) := by
              simp [q', shiftConfig_apply]
            have hq'2_eq : q'.2 0 = q.2 (k0 : ℤ) := by
              simp [q', shiftConfig_apply]
            rw [hq'1_eq] at h1'
            rw [hq'2_eq] at h2'
            rcases hk0_spec with h | h
            · rw [h] at h1'; exact absurd h1' (by decide)
            · rw [h] at h2'; exact absurd h2' (by decide)
          · exact (lemma_periodicity_1
              (fun j hj ↦ if hj0 : j = 0 then hj0 ▸ h1' else hq'neg1 j (by omega))
              hq'neg2 h2').1 t ((m - i).toNat + k0) (by omega)
          · exact (lemma_periodicity_4_repaired hq'neg1 hq'neg2 h1' h2').1 t
              ((m - i).toNat + k0) (by omega)
          · exact (lemma_periodicity_3 hq'neg1 hq'neg2 h1' h2').1 t
              ((m - i).toNat + k0) (by omega)
        · have hq0 : q = (zeroConfig, zeroConfig) := by
            ext j
            · by_cases hj : j < 0
              · exact (hq_neg j hj).1
              · have hnot : ¬ (q.1 j = 1 ∨ q.2 j = 1) := fun h ↦ hex ⟨j, by omega, h⟩
                exact zmod2_eq_zero_of_ne_one' (fun h ↦ hnot (Or.inl h))
            · by_cases hj : j < 0
              · exact (hq_neg j hj).2
              · have hnot : ¬ (q.1 j = 1 ∨ q.2 j = 1) := fun h ↦ hex ⟨j, by omega, h⟩
                exact zmod2_eq_zero_of_ne_one' (fun h ↦ hnot (Or.inr h))
          rw [hq0, resoca115_iterate_zero]
          rfl
      · exact (lemma_periodicity_1
          (fun j hj ↦ if hj0 : j = 0 then hj0 ▸ h10 else (hq_neg j (by omega)).1)
          (fun j hj ↦ (hq_neg j hj).2) h20).1 t (m - i).toNat hik
      · exact (lemma_periodicity_4_repaired
          (fun j hj ↦ (hq_neg j hj).1) (fun j hj ↦ (hq_neg j hj).2) h10 h20).1 t
          (m - i).toNat hik
      · exact (lemma_periodicity_3
          (fun j hj ↦ (hq_neg j hj).1) (fun j hj ↦ (hq_neg j hj).2) h10 h20).1 t
          (m - i).toNat (by omega)
    · -- Right side: shift by M and apply lemma_periodicity_2_all_pos.
      let q : BinConfigPair := shiftPair M p
      have hlink : (resoca115^[t] p).2 i = (resoca115^[t] q).2 (i - M) := by
        rw [resoca115_iterate_shiftPair, shiftPair_snd, shiftConfig_apply]
        exact congrArg ((resoca115^[t] p).2) (by omega)
      rw [hlink]
      exact lemma_periodicity_2_all_pos
        (fun j hj ↦ (hright (j + M) (by omega)).1)
        (fun j hj ↦ (hright (j + M) (by omega)).2) t (i - M) (by omega)
  intro t i hi
  refine ⟨?_, hsnd t i hi⟩
  match t with
  | 0 =>
    simp only [Function.iterate_zero, id_eq, bgFstBit_def]
    rcases hi with hil | hir
    · exact (hleft i (by omega)).1
    · exact (hright i hir).1
  | s + 1 =>
    rw [resoca115_iterate_succ_fst, bgFstBit_succ]
    exact hsnd s i hi

/-- Every finite configuration pair is periodic for RESOCA 115. -/
theorem finite_pair_periodic {p : BinConfigPair} (hfin : IsFinitePair p) :
    p ∈ Function.periodicPts resoca115 := by
  by_cases hp0 : p = (zeroConfig, zeroConfig)
  · subst hp0
    refine ⟨3, by omega, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, resoca115_iterate_zero]
    ext i <;> simp [bgPair_def]
  · let m := pairMin p hfin hp0
    let M := pairMax p hfin hp0
    have hconf := finite_pair_confined (p := p) (m := m) (M := M)
      (fun i hi ↦ eq_zero_of_lt_pairMin hfin hp0 hi)
      (fun i hi ↦ eq_zero_of_pairMax_lt hfin hp0 hi)
    -- Map each k ≤ Fintype.card + 1 to the restriction of f^(3k)(p) to Finset.Icc (m - 1) M.
    let box : Finset ℤ := Finset.Icc (m - 1) M
    let restrict : BinConfigPair → (box → ZMod 2 × ZMod 2) :=
      fun q x ↦ (q.1 x.1, q.2 x.1)
    let N : ℕ := Fintype.card (box → ZMod 2 × ZMod 2)
    let seq : Fin (N + 1) → (box → ZMod 2 × ZMod 2) :=
      fun k ↦ restrict (resoca115^[3 * k.1] p)
    have hcard : Fintype.card (box → ZMod 2 × ZMod 2) < Fintype.card (Fin (N + 1)) := by
      simp [N]
    rcases Fintype.exists_ne_map_eq_of_card_lt seq hcard with ⟨a, b, hab, hseq⟩
    have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    -- Without loss of generality assume a.1 < b.1
    have hex_pair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧
        restrict (resoca115^[3 * k₁] p) = restrict (resoca115^[3 * k₂] p) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a.1, b.1, hlt, hseq⟩
      · exact ⟨b.1, a.1, hgt, hseq.symm⟩
    rcases hex_pair with ⟨k₁, k₂, hlt, hseq'⟩
    -- Prove f^(3*k₁)(p) = f^(3*k₂)(p)
    have heq : resoca115^[3 * k₁] p = resoca115^[3 * k₂] p := by
      ext i
      · by_cases hi : i ∈ box
        · exact congrArg (fun f ↦ (f ⟨i, hi⟩).1) hseq'
        · have hout : i < m - 1 ∨ M < i := by
            simp only [box, Finset.mem_Icc, not_and_or, not_le] at hi
            exact hi
          rw [(hconf (3 * k₁) i hout).1, (hconf (3 * k₂) i hout).1]
          simp [bgFstBit_def]
      · by_cases hi : i ∈ box
        · exact congrArg (fun f ↦ (f ⟨i, hi⟩).2) hseq'
        · have hout : i < m - 1 ∨ M < i := by
            simp only [box, Finset.mem_Icc, not_and_or, not_le] at hi
            exact hi
          rw [(hconf (3 * k₁) i hout).2, (hconf (3 * k₂) i hout).2]
          simp
    -- Cancel f^(3*k₁) using injectivity of resoca115
    have hdiff : 3 * k₂ = 3 * k₁ + 3 * (k₂ - k₁) := by omega
    rw [hdiff, Function.iterate_add_apply] at heq
    have hfixed : resoca115^[3 * (k₂ - k₁)] p = p :=
      (resoca115_injective.iterate (3 * k₁) heq).symm
    exact ⟨3 * (k₂ - k₁), by omega, hfixed⟩

/-! ### Period divisibility by 3 -/

/-- Every finite configuration pair has minimal period $p \ge 3$ divisible by $3$ under
RESOCA 115. -/
theorem period_ge_three_and_three_dvd {x : BinConfigPair} (hfin : IsFinitePair x) :
    3 ≤ Function.minimalPeriod resoca115 x ∧ 3 ∣ Function.minimalPeriod resoca115 x := by
  have hper : x ∈ Function.periodicPts resoca115 := finite_pair_periodic hfin
  set p := Function.minimalPeriod resoca115 x
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hp_fix : resoca115^[p] x = x := Function.isPeriodicPt_minimalPeriod resoca115 x
  -- Pick a site j strictly above the support of x (or 0 if x = (0, 0)).
  have hex_j : ∃ j : ℤ, ∀ t : ℕ, (resoca115^[t] x).2 j = bgBit t := by
    by_cases hx0 : x = (zeroConfig, zeroConfig)
    · refine ⟨0, fun t ↦ ?_⟩
      rw [hx0, resoca115_iterate_zero]
      rfl
    · let M := pairMax x hfin hx0
      have hconf := finite_pair_confined (p := x) (m := pairMin x hfin hx0) (M := M)
        (fun i hi ↦ eq_zero_of_lt_pairMin hfin hx0 hi)
        (fun i hi ↦ eq_zero_of_pairMax_lt hfin hx0 hi)
      exact ⟨M + 1, fun t ↦ (hconf t (M + 1) (Or.inr (by omega))).2⟩
  rcases hex_j with ⟨j, hj⟩
  -- Since f^p(x) = x, for all t, bgBit (t + p) = bgBit t.
  have hbg_per : ∀ t : ℕ, bgBit (t + p) = bgBit t := by
    intro t
    rw [← hj (t + p), ← hj t, Function.iterate_add_apply, hp_fix]
  have hdvd : 3 ∣ p := by
    have h1 := hbg_per 1
    have h2 := hbg_per 2
    simp only [bgBit_def] at h1 h2
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1' | h2'
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have h1a : (1 + p) % 3 = 2 := by omega
      simp [h1a] at h1
    · exfalso
      have h2a : (2 + p) % 3 = 1 := by omega
      simp [h2a] at h2
  exact ⟨Nat.le_of_dvd hp_pos hdvd, hdvd⟩

/-- The set of periods $\Pi$ equals the image of the reduced period set $H$ under multiplication by
$3$, i.e. $\Pi = 3 H$. -/
theorem periodSet_eq_image_three_mul :
    periodSet = (fun k ↦ 3 * k) '' reducedPeriodSet := by
  ext p
  simp only [mem_periodSet, Set.mem_image, mem_reducedPeriodSet]
  constructor
  · rintro ⟨x, hfin, _, hp⟩
    have ⟨_, hdvd⟩ := period_ge_three_and_three_dvd hfin
    rw [hp] at hdvd
    rcases hdvd with ⟨k, rfl⟩
    exact ⟨k, ⟨x, hfin, by omega, hp⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk

/-- Since every finite configuration pair has minimal period $\ge 3 > 0$, `IsPeriod p` holds iff
`p` is the minimal period of some finite configuration pair. -/
theorem isPeriod_iff_exists_isFinitePair (p : ℕ) :
    IsPeriod p ↔ ∃ x : BinConfigPair, IsFinitePair x ∧ Function.minimalPeriod resoca115 x = p := by
  rw [isPeriod_def]
  refine ⟨fun ⟨x, hfin, _, hp⟩ ↦ ⟨x, hfin, hp⟩, fun ⟨x, hfin, hp⟩ ↦ ⟨x, hfin, ?_, hp⟩⟩
  have hge3 := (period_ge_three_and_three_dvd hfin).1
  omega

end Papers.arxiv_2606_13159
