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

public import Papers.arxiv_2607_10449.HolonomicRecurrence
public import Papers.arxiv_2607_10449.PlacementSymmetry

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_10449.PlanarLGV

/-!
# Fischer's Triple-Sum Placement-Probability Formula and Parameter-$a$ Difference Identity

Proves Ilse Fischer's triple-sum formula for horizontal lozenge placement probabilities in the
semiregular hexagon (`main.tex` Theorem 3.2), its scaled specialization
(Corollary 3.3), the sum-of-products decomposition `\eqref{IFform}`, and the
first-parameter difference identity (Lemma 3.4) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_10449.fischerFormula`: Fischer's triple-sum expression for the horizontal
  lozenge placement probability at $(x, y)$ in $H_{a,b,c}$.
- `Papers.arxiv_2607_10449.fischerFormula_eq_sum_sumI_mul_sumF`: factorization of Fischer's
  triple sum into $\frac{c!}{(b+1)_c} \sum_{j=1}^a I_{a,b,c,x,y}(j; 0) F_{b,c,x,y}(j; 0)$.
- `Papers.arxiv_2607_10449.hexHorizProb_eq_fischerFormula`: Theorem 3.2.
- `Papers.arxiv_2607_10449.placementProb_eq_fischerFormula`: Corollary 3.3.
- `Papers.arxiv_2607_10449.placementProb_eq_sum_sumI_mul_sumF`: Equation `\eqref{IFform}`.
- `Papers.arxiv_2607_10449.placementProb_sub_sub_one_a_of_bounds`,
  `Papers.arxiv_2607_10449.placementProb_sub_sub_one_a`: Lemma 3.4.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Theorem 3.2 (`\label{fischer}`, lines 323--330): `fischerFormula`,
  `hexHorizProb_eq_fischerFormula`.
- Corollary 3.3 (`\label{corform}`, lines 333--340): `placementProb_eq_fischerFormula`.
- Factored formula `\eqref{IFform}` (lines 343--357): `fischerFormula_eq_sum_sumI_mul_sumF`,
  `placementProb_eq_sum_sumI_mul_sumF`.
- Lemma 3.4 (`\label{redA}`, lines 366--391): `placementProb_sub_sub_one_a_of_bounds`,
  `placementProb_sub_sub_one_a`.

## Formalization notes

None in this section; note that in Theorem 3.2 (`main.tex` line 327), terms with $j < i$ contain
$(j - i)!$ in the denominator, which the author treats via $1 / m! = 0$ for $m < 0$ (explicitly
stated on line 382 as $(j - a - 2n)! = \infty$). `fischerFormula` encodes this support condition
via `if i ≤ j`.
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Matrix

/-! ### Pascal--Chu--Vandermonde Biorthogonal Matrix Factorization -/

private theorem sum_choose_mul_intBinom_sub (d : ℕ) (N K : ℤ) :
    ∑ r ∈ range (d + 1), (Nat.choose d r : ℚ) * intBinom N (K - r) =
      intBinom (N + d) K := by
  induction d generalizing K with
  | zero => simp
  | succ d ih =>
    rw [show N + ((d + 1 : ℕ) : ℤ) = (N + d) + 1 by push_cast; ring,
      intBinom_add_one_left, ← ih K, ← ih (K - 1)]
    rw [sum_range_succ' (fun r ↦ (Nat.choose (d + 1) r : ℚ) * intBinom N (K - r)) (d + 1),
      sum_range_succ (fun k ↦ (Nat.choose (d + 1) (k + 1) : ℚ) * intBinom N (K - ↑(k + 1))) d,
      sum_range_succ' (fun r ↦ (Nat.choose d r : ℚ) * intBinom N (K - r)) d,
      sum_range_succ (fun r ↦ (Nat.choose d r : ℚ) * intBinom N (K - 1 - r)) d]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Int.ofNat_zero,
      sub_zero]
    have hmid : ∑ k ∈ range d,
        (Nat.choose (d + 1) (k + 1) : ℚ) * intBinom N (K - ((k + 1 : ℕ) : ℤ)) =
      ∑ k ∈ range d, ((Nat.choose d (k + 1) : ℚ) * intBinom N (K - ((k + 1 : ℕ) : ℤ)) +
        (Nat.choose d k : ℚ) * intBinom N (K - 1 - k)) :=
      sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_eq_add_one,
          show K - ((k + 1 : ℕ) : ℤ) = K - 1 - k by push_cast; ring]; ring
    rw [hmid, sum_add_distrib, show K - ((d + 1 : ℕ) : ℤ) = K - 1 - d by push_cast; ring]; ring

private theorem sum_choose_mul_intBinom_add (d : ℕ) (N K : ℤ) :
    ∑ r ∈ range (d + 1), (Nat.choose d r : ℚ) * intBinom N (K + r) =
      intBinom (N + d) (K + d) := by
  induction d generalizing K with
  | zero => simp
  | succ d ih =>
    rw [show N + ((d + 1 : ℕ) : ℤ) = (N + d) + 1 by push_cast; ring,
      show K + ((d + 1 : ℕ) : ℤ) = (K + 1) + d by push_cast; ring,
      intBinom_add_one_left, show (K + 1) + (d : ℤ) - 1 = K + d by ring,
      ← ih (K + 1), ← ih K]
    rw [sum_range_succ' (fun r ↦ (Nat.choose (d + 1) r : ℚ) * intBinom N (K + r)) (d + 1),
      sum_range_succ (fun k ↦ (Nat.choose (d + 1) (k + 1) : ℚ) * intBinom N (K + ↑(k + 1))) d,
      sum_range_succ (fun r ↦ (Nat.choose d r : ℚ) * intBinom N (K + 1 + r)) d,
      sum_range_succ' (fun r ↦ (Nat.choose d r : ℚ) * intBinom N (K + r)) d]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Int.ofNat_zero,
      add_zero]
    have hmid : ∑ k ∈ range d,
        (Nat.choose (d + 1) (k + 1) : ℚ) * intBinom N (K + ((k + 1 : ℕ) : ℤ)) =
      ∑ k ∈ range d, ((Nat.choose d k : ℚ) * intBinom N (K + 1 + k) +
        (Nat.choose d (k + 1) : ℚ) * intBinom N (K + ((k + 1 : ℕ) : ℤ))) :=
      sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_eq_add_one,
          show K + ((k + 1 : ℕ) : ℤ) = K + 1 + k by push_cast; ring]; ring
    rw [hmid, sum_add_distrib, show K + ((d + 1 : ℕ) : ℤ) = K + 1 + d by push_cast; ring]; ring

private theorem alt_sum_choose (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (Nat.choose n r : ℚ) = 0 := by
  have h := add_pow (-1 : ℚ) (1 : ℚ) n
  rw [neg_add_cancel, zero_pow hn.ne'] at h
  rw [h]; exact sum_congr rfl fun r _ ↦ by simp

private theorem alt_vandermonde_nat (s : ℕ) :
    ∀ m N : ℕ, ∑ r ∈ range (m + 1),
      (-1 : ℚ) ^ r * (Nat.choose (N + s + r) r : ℚ) * (Nat.choose (N + m) (m - r) : ℚ) =
      (-1 : ℚ) ^ m * (Nat.choose s m : ℚ) := by
  induction s with
  | zero =>
    intro m N
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_zero, Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
      have hterm : ∀ r ∈ range (m + 2),
          (-1 : ℚ) ^ r * (Nat.choose (N + r) r : ℚ) * (Nat.choose (N + (m + 1)) (m + 1 - r) : ℚ) =
          (Nat.choose (N + m + 1) (m + 1) : ℚ) * ((-1 : ℚ) ^ r * (Nat.choose (m + 1) r : ℚ)) := by
        intro r hr; rw [mem_range] at hr
        have hmul : Nat.choose (N + (m + 1)) (m + 1 - r) * Nat.choose (N + r) r =
            Nat.choose (N + m + 1) (m + 1) * Nat.choose (m + 1) r := by
          have h1 : Nat.choose (N + r) r = Nat.choose (N + r) N := by
            simpa using (Nat.choose_symm_add (a := N) (b := r)).symm
          have h2 : Nat.choose (N + m + 1) (m + 1) = Nat.choose (N + m + 1) N := by
            simpa [Nat.add_assoc] using (Nat.choose_symm_add (a := N) (b := m + 1)).symm
          have h3 : Nat.choose (m + 1) r = Nat.choose (N + m + 1 - N) (N + r - N) := by
            congr 1 <;> omega
          have h4 : Nat.choose (N + (m + 1)) (m + 1 - r) =
              Nat.choose (N + m + 1) (N + r) := by
            rw [show N + (m + 1) = (N + r) + (m + 1 - r) by omega,
              show N + m + 1 = (N + r) + (m + 1 - r) by omega]
            exact Nat.choose_symm_add.symm
          rw [h1, h2, h3, h4]
          exact Nat.choose_mul (n := N + m + 1) (by omega : N ≤ N + r)
        have hmulQ : (Nat.choose (N + (m + 1)) (m + 1 - r) : ℚ) * (Nat.choose (N + r) r : ℚ) =
            (Nat.choose (N + m + 1) (m + 1) : ℚ) * (Nat.choose (m + 1) r : ℚ) := by
          exact_mod_cast hmul
        linear_combination (-1 : ℚ) ^ r * hmulQ
      rw [sum_congr rfl hterm, ← mul_sum, alt_sum_choose (m + 1) (by omega), mul_zero]
  | succ s ih =>
    intro m N
    cases m with
    | zero => simp
    | succ m =>
      rw [sum_range_succ' _ (m + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hsplit : ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (k + 1) *
          (Nat.choose (N + (s + 1) + (k + 1)) (k + 1) : ℚ) *
          (Nat.choose (N + (m + 1)) (m + 1 - (k + 1)) : ℚ) =
        (∑ k ∈ range (m + 1), (-1 : ℚ) ^ (k + 1) *
          (Nat.choose (N + s + (k + 1)) (k + 1) : ℚ) *
          (Nat.choose (N + (m + 1)) (m + 1 - (k + 1)) : ℚ)) -
        (∑ k ∈ range (m + 1), (-1 : ℚ) ^ k *
          (Nat.choose ((N + 1) + s + k) k : ℚ) *
          (Nat.choose ((N + 1) + m) (m - k) : ℚ)) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        rw [show N + (s + 1) + (k + 1) = (N + s + (k + 1)) + 1 by omega,
          Nat.choose_succ_succ (N + s + (k + 1)) k, Nat.cast_add,
          show N + s + (k + 1) = (N + 1) + s + k by omega,
          show N + (m + 1) = (N + 1) + m by omega,
          show m + 1 - (k + 1) = m - k by omega, pow_succ (-1 : ℚ) k]
        ring
      have hs0 := sum_range_succ' (fun r ↦ (-1 : ℚ) ^ r *
        (Nat.choose (N + s + r) r : ℚ) * (Nat.choose (N + (m + 1)) (m + 1 - r) : ℚ)) (m + 1)
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hs0
      rw [hsplit, sub_add_eq_add_sub, ← hs0, ih (m + 1) N, ih m (N + 1),
        Nat.choose_succ_succ s m, Nat.cast_add, pow_succ (-1 : ℚ) m]
      ring

private theorem choose_mul_pochhammer_div (b c r : ℕ) :
    (Nat.choose (b + c + r) c : ℚ) * pochhammerQ ((b : ℚ) + 1) r /
      pochhammerQ ((b : ℚ) + c + 1) r =
      pochhammerQ ((b : ℚ) + 1) c / (Nat.factorial c : ℚ) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, pochhammerQ_zero, mul_one, div_one]
    have hpoch := pochhammerQ_natCast_eq_div_factorial (m := b + 1) (by omega) c
    have hch := Nat.choose_mul_factorial_mul_factorial (show c ≤ b + c by omega)
    rw [Nat.add_sub_cancel_right] at hch
    have hchQ : (Nat.choose (b + c) c : ℚ) * (Nat.factorial c : ℚ) * (Nat.factorial b : ℚ) =
        (Nat.factorial (b + c) : ℚ) := by exact_mod_cast hch
    have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hfc : (Nat.factorial c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    rw [show ((b : ℚ) + 1) = ((b + 1 : ℕ) : ℚ) by push_cast; rfl, hpoch,
      show b + 1 + c - 1 = b + c by omega, show b + 1 - 1 = b by omega]
    field_simp [hfb, hfc]; linear_combination hchQ
  | succ r ih =>
    have hp1 : pochhammerQ ((b : ℚ) + c + 1) r ≠ 0 := pochhammerQ_ne_zero_of_pos (by positivity) r
    have hp2 : ((b : ℚ) + c + 1 + r) ≠ 0 := by positivity
    have habs : ((b + 1 + r : ℕ) : ℚ) * (Nat.choose (b + c + r + 1) c : ℚ) =
        ((b + c + r + 1 : ℕ) : ℚ) * (Nat.choose (b + c + r) c : ℚ) := by
      have h := mul_intBinom_add_one_left ((b + c + r : ℕ) : ℤ) (k := c)
      rw [show ((b + c + r : ℕ) : ℤ) + 1 = ((b + c + r + 1 : ℕ) : ℤ) by omega,
        intBinom_natCast, intBinom_natCast,
        show ((b + c + r + 1 : ℕ) : ℤ) - (c : ℤ) = ((b + 1 + r : ℕ) : ℤ) by omega] at h
      exact h
    rw [pochhammerQ_succ_right, pochhammerQ_succ_right, ← ih]
    field_simp [hp1, hp2]
    push_cast at habs ⊢; linear_combination pochhammerQ ((b : ℚ) + 1) r * habs

private theorem alt_triangular_orthog {a : ℕ} (j₁ j₂ : Fin a) :
    ∑ s : Fin a, (-1 : ℚ) ^ (j₁.val + 1 + (s.val + 1)) *
      (Nat.choose s.val j₁.val : ℚ) * (Nat.choose j₂.val s.val : ℚ) =
      if j₁ = j₂ then 1 else 0 := by
  by_cases hle : j₁.val ≤ j₂.val
  · rcases eq_or_lt_of_le hle with heq | hlt
    · have hj : j₁ = j₂ := Fin.ext heq
      subst hj; simp only [↓reduceIte]
      rw [sum_eq_single j₁]
      · rw [Nat.choose_self, Nat.cast_one, mul_one, mul_one,
          show j₁.val + 1 + (j₁.val + 1) = 2 * (j₁.val + 1) by omega, pow_mul]
        norm_num
      · intro s _ hs
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with h1 | h2
        · simp [Nat.choose_eq_zero_of_lt h1]
        · simp [Nat.choose_eq_zero_of_lt h2]
      · intro h; exact absurd (mem_univ j₁) h
    · rw [ite_eq_right (Fin.ne_of_lt hlt)]
      let d := j₂.val - j₁.val
      have hd_pos : 0 < d := by omega
      have hsub : ∑ s : Fin a, (-1 : ℚ) ^ (j₁.val + 1 + (s.val + 1)) *
          (Nat.choose s.val j₁.val : ℚ) * (Nat.choose j₂.val s.val : ℚ) =
        ∑ r ∈ range (d + 1), (Nat.choose j₂.val j₁.val : ℚ) *
          ((-1 : ℚ) ^ r * (Nat.choose d r : ℚ)) := by
        symm
        refine sum_bij_ne_zero (fun r hr _ ↦ ⟨j₁.val + r, by rw [mem_range] at hr; omega⟩)
          (fun _ _ _ ↦ mem_univ _) ?_ ?_ ?_
        · intro r₁ _ _ r₂ _ _ heq
          have := congrArg Fin.val heq; dsimp only at this; omega
        · intro s _ hne
          have hs1 : j₁.val ≤ s.val := by
            by_contra h; push Not at h; simp [Nat.choose_eq_zero_of_lt h] at hne
          have hs2 : s.val ≤ j₂.val := by
            by_contra h; push Not at h; simp [Nat.choose_eq_zero_of_lt h] at hne
          refine ⟨s.val - j₁.val, mem_range.mpr (by omega), ?_, ?_⟩
          · intro h0
            apply hne
            have hmul := Nat.choose_mul (n := j₂.val) hs1
            have hmulQ : (Nat.choose j₂.val s.val : ℚ) * (Nat.choose s.val j₁.val : ℚ) =
                (Nat.choose j₂.val j₁.val : ℚ) * (Nat.choose d (s.val - j₁.val) : ℚ) := by
              exact_mod_cast hmul
            have hpow : (-1 : ℚ) ^ (j₁.val + 1 + (s.val + 1)) =
                (-1 : ℚ) ^ (s.val - j₁.val) := by
              rw [show j₁.val + 1 + (s.val + 1) = 2 * (j₁.val + 1) + (s.val - j₁.val) by omega,
                pow_add, pow_mul]; norm_num
            rw [hpow]; linear_combination h0 + (-1 : ℚ) ^ (s.val - j₁.val) * hmulQ
          · apply Fin.ext; dsimp only; omega
        · intro r hr _
          rw [mem_range] at hr; dsimp only
          have hmul := Nat.choose_mul (n := j₂.val) (by omega : j₁.val ≤ j₁.val + r)
          rw [Nat.add_sub_cancel_left] at hmul
          have hmulQ : (Nat.choose j₂.val (j₁.val + r) : ℚ) *
              (Nat.choose (j₁.val + r) j₁.val : ℚ) =
              (Nat.choose j₂.val j₁.val : ℚ) * (Nat.choose d r : ℚ) := by exact_mod_cast hmul
          have hpow : (-1 : ℚ) ^ (j₁.val + 1 + (j₁.val + r + 1)) = (-1 : ℚ) ^ r := by
            rw [show j₁.val + 1 + (j₁.val + r + 1) = 2 * (j₁.val + 1) + r by omega,
              pow_add, pow_mul]; norm_num
          rw [hpow]; linear_combination -((-1 : ℚ) ^ r) * hmulQ
      rw [hsub, ← mul_sum, alt_sum_choose d hd_pos, mul_zero]
  · rw [ite_eq_right (fun heq : j₁ = j₂ ↦ hle (heq ▸ le_rfl))]
    refine sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s.val < j₁.val
    · simp [Nat.choose_eq_zero_of_lt hs]
    · simp [Nat.choose_eq_zero_of_lt (show j₂.val < s.val by omega)]

/-! ### Fischer's Triple-Sum Formula, Corollary 3.3, Equation `\eqref{IFform}`, and Lemma 3.4 -/

/-- Fischer's triple-sum placement-probability formula for $H_{a,b,c}$ at $(x, y)$
(`main.tex` Theorem 3.2, lines 323--330). -/
noncomputable def fischerFormula (a b c : ℕ) (x y : ℤ) : ℚ :=
  ((Nat.factorial c : ℚ) / pochhammerQ ((b : ℚ) + 1) c) *
    ∑ i ∈ Icc (1 : ℤ) a, ∑ j ∈ Icc (1 : ℤ) a, ∑ s ∈ Icc (1 : ℤ) j,
      if i ≤ j then
        (-1 : ℚ) ^ (i.toNat + s.toNat) * intBinom (j - 1) (s - 1) *
          intBinom ((c : ℤ) + i + x - y - 2) (x - 1) *
          intBinom ((b : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) *
          (pochhammerQ ((b : ℚ) + 1) (s - 1).toNat *
            pochhammerQ ((c : ℚ) + 1) (i - 1).toNat *
            pochhammerQ ((b : ℚ) + c + i) (j - i).toNat /
            ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ) *
              pochhammerQ ((b : ℚ) + c + 1) (s - 1).toNat))
      else 0

/-- Definitional unfolding of `fischerFormula`. -/
theorem fischerFormula_def (a b c : ℕ) (x y : ℤ) :
    fischerFormula a b c x y =
      ((Nat.factorial c : ℚ) / pochhammerQ ((b : ℚ) + 1) c) *
        ∑ i ∈ Icc (1 : ℤ) a, ∑ j ∈ Icc (1 : ℤ) a, ∑ s ∈ Icc (1 : ℤ) j,
          if i ≤ j then
            (-1 : ℚ) ^ (i.toNat + s.toNat) * intBinom (j - 1) (s - 1) *
              intBinom ((c : ℤ) + i + x - y - 2) (x - 1) *
              intBinom ((b : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) *
              (pochhammerQ ((b : ℚ) + 1) (s - 1).toNat *
                pochhammerQ ((c : ℚ) + 1) (i - 1).toNat *
                pochhammerQ ((b : ℚ) + c + i) (j - i).toNat /
                ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ) *
                  pochhammerQ ((b : ℚ) + c + 1) (s - 1).toNat))
          else 0 := by rfl

/-- Sum-of-products factorization of `fischerFormula` (`main.tex` lines 343--348). -/
theorem fischerFormula_eq_sum_sumI_mul_sumF (a b c : ℕ) (x y : ℤ) :
    fischerFormula a b c x y =
      ((Nat.factorial c : ℚ) / pochhammerQ ((b : ℚ) + 1) c) *
        ∑ j ∈ Icc (1 : ℤ) a, sumI a b c x y j 0 * sumF b c x y j 0 := by
  rw [fischerFormula_def]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sumI_eq_sum_Icc, sumF_eq_sum_Icc]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mem_Icc] at hj hi hs
  rw [termI_def, termF_def]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij, ite_eq_left ⟨hi.1, hij⟩, ite_eq_left ⟨hs.1, hs.2⟩, pow_add]
    push_cast; ring
  · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij h.2), zero_mul]

private theorem sum_fin_eq_sum_Icc_one (a : ℕ) (g : ℤ → ℚ) :
    ∑ j : Fin a, g ((j.val : ℤ) + 1) = ∑ j ∈ Icc (1 : ℤ) a, g j := by
  refine sum_bij (fun j _ ↦ (j.val : ℤ) + 1)
    (fun j _ ↦ mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨(j - 1).toNat, by rw [mem_Icc] at hj; omega⟩, mem_univ _,
      by rw [mem_Icc] at hj; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- Algebraic core relating `(det M⁰)⁻¹ * ∑_{r,l} M⁰.adj_{l,r} v_b(r) w_b(l)` to
`fischerFormula a b c x y`. -/
private theorem adjugate_bilinear_eq_fischerFormula (a b c : ℕ) (x y : ℤ) :
    let M0 : Matrix (Fin a) (Fin a) ℚ := hexLGVMatrix a b c
    let vb : Fin a → ℚ := fun k ↦ intBinom ((c : ℤ) + x - y - 1) (x - 1 - k.val)
    let wb : Fin a → ℚ := fun l ↦ intBinom ((b : ℤ) - x + y) ((b : ℤ) + l.val - x)
    M0.det ≠ 0 →
      (∑ r : Fin a, ∑ l : Fin a, M0.adjugate l r * (vb r * wb l)) / M0.det =
        fischerFormula a b c x y := by
  intro M0 vb wb hdet
  let L : Matrix (Fin a) (Fin a) ℚ := Matrix.of fun i k ↦ (Nat.choose i.val k.val : ℚ)
  let Mt : Matrix (Fin a) (Fin a) ℚ :=
    Matrix.of fun i s ↦ intBinom ((b : ℤ) + c + i.val + s.val) ((b : ℤ) + s.val)
  let Amat : Matrix (Fin a) (Fin a) ℚ := Matrix.of fun j i ↦
    if i.val ≤ j.val then
      (-1 : ℚ) ^ (i.val + 1) * pochhammerQ ((c : ℚ) + 1) i.val *
        pochhammerQ ((b : ℚ) + c + (i.val + 1)) (j.val - i.val) /
        ((Nat.factorial (j.val - i.val) : ℚ) * (Nat.factorial i.val : ℚ))
    else 0
  let Bmat : Matrix (Fin a) (Fin a) ℚ := Matrix.of fun j s ↦
    if s.val ≤ j.val then
      (-1 : ℚ) ^ (s.val + 1) * (Nat.choose j.val s.val : ℚ) *
        pochhammerQ ((b : ℚ) + 1) s.val / pochhammerQ ((b : ℚ) + c + 1) s.val
    else 0
  let Umat : Matrix (Fin a) (Fin a) ℚ := Matrix.of fun j s ↦
    (-1 : ℚ) ^ (j.val + 1) * (Nat.choose s.val j.val : ℚ) *
      (Nat.choose (b + c + s.val) c : ℚ)
  have hLM0 : L * M0 * Lᵀ = Mt := by
    ext i s; simp only [Matrix.mul_apply, transpose_apply, of_apply, L, M0, Mt, hexLGVMatrix_apply]
    have step1 : ∀ l : Fin a, ∑ k : Fin a, (Nat.choose i.val k.val : ℚ) *
        intBinom ((b : ℤ) + c) ((b : ℤ) + l.val - k.val) =
        intBinom ((b : ℤ) + c + i.val) ((b : ℤ) + l.val) := fun l ↦ by
      rw [← sum_choose_mul_intBinom_sub i.val ((b : ℤ) + c) ((b : ℤ) + l.val)]
      symm
      refine sum_bij_ne_zero (fun r hr _ ↦ ⟨r, by rw [mem_range] at hr; have := i.isLt; omega⟩)
        (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h)
        (fun k _ hne ↦ ⟨k.val, mem_range.mpr (by
          by_contra h; push Not at h
          exact hne (by simp [Nat.choose_eq_zero_of_lt (show i.val < k.val by omega)])), hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
    have step2 : ∑ l : Fin a, (Nat.choose s.val l.val : ℚ) *
        intBinom ((b : ℤ) + c + i.val) ((b : ℤ) + l.val) =
        intBinom ((b : ℤ) + c + i.val + s.val) ((b : ℤ) + s.val) := by
      rw [← sum_choose_mul_intBinom_add s.val ((b : ℤ) + c + i.val) (b : ℤ)]
      symm
      refine sum_bij_ne_zero (fun r hr _ ↦ ⟨r, by rw [mem_range] at hr; have := s.isLt; omega⟩)
        (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h)
        (fun l _ hne ↦ ⟨l.val, mem_range.mpr (by
          by_contra h; push Not at h
          exact hne (by simp [Nat.choose_eq_zero_of_lt (show s.val < l.val by omega)])), hne, rfl⟩)
        (fun _ _ _ ↦ rfl)
    calc ∑ l : Fin a, (∑ k : Fin a, (Nat.choose i.val k.val : ℚ) *
          intBinom ((b : ℤ) + c) ((b : ℤ) + l.val - k.val)) * (Nat.choose s.val l.val : ℚ)
        = ∑ l : Fin a, (Nat.choose s.val l.val : ℚ) *
            intBinom ((b : ℤ) + c + i.val) ((b : ℤ) + l.val) :=
          sum_congr rfl fun l _ ↦ by rw [step1 l, mul_comm]
      _ = intBinom ((b : ℤ) + c + i.val + s.val) ((b : ℤ) + s.val) := step2
  have hAMt : Amat * Mt = Umat := by
    ext j s; simp only [Matrix.mul_apply, of_apply, Amat, Mt, Umat]
    have hterm_eq : ∀ r : ℕ, r ≤ j.val →
        (-1 : ℚ) ^ (r + 1) * pochhammerQ ((c : ℚ) + 1) r *
          pochhammerQ ((b : ℚ) + c + (r + 1)) (j.val - r) /
          ((Nat.factorial (j.val - r) : ℚ) * (Nat.factorial r : ℚ)) *
          intBinom ((b : ℤ) + c + r + s.val) ((b : ℤ) + s.val) =
        -(Nat.choose (b + c + s.val) c : ℚ) *
          ((-1 : ℚ) ^ r * (Nat.choose (b + c + s.val + r) r : ℚ) *
            (Nat.choose (b + c + j.val) (j.val - r) : ℚ)) := fun r hrj ↦ by
      rw [show ((b : ℤ) + c + r + s.val) = ((b + c + s.val + r : ℕ) : ℤ) by push_cast; ring,
        show ((b : ℤ) + s.val) = ((b + s.val : ℕ) : ℤ) by push_cast; ring, intBinom_natCast]
      have hp_c := pochhammerQ_natCast_eq_div_factorial (m := c + 1) (by omega) r
      have hp_bc := pochhammerQ_natCast_eq_div_factorial (m := b + c + r + 1) (by omega)
        (j.val - r)
      rw [show ((c : ℚ) + 1) = ((c + 1 : ℕ) : ℚ) by push_cast; rfl, hp_c,
        show ((b : ℚ) + c + (r + 1)) = ((b + c + r + 1 : ℕ) : ℚ) by push_cast; ring,
        hp_bc, show c + 1 + r - 1 = c + r by omega, show c + 1 - 1 = c by omega,
        show b + c + r + 1 + (j.val - r) - 1 = b + c + j.val by omega,
        show b + c + r + 1 - 1 = b + c + r by omega]
      have ch1 : (Nat.choose (b + c + s.val + r) (b + s.val) : ℚ) *
          (Nat.factorial (b + s.val) : ℚ) * (Nat.factorial (c + r) : ℚ) =
          (Nat.factorial (b + c + s.val + r) : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial
          (show b + s.val ≤ b + c + s.val + r by omega)
        rw [show b + c + s.val + r - (b + s.val) = c + r by omega] at this
        exact_mod_cast this
      have ch2 : (Nat.choose (b + c + s.val) c : ℚ) * (Nat.factorial c : ℚ) *
          (Nat.factorial (b + s.val) : ℚ) = (Nat.factorial (b + c + s.val) : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial (show c ≤ b + c + s.val by omega)
        rw [show b + c + s.val - c = b + s.val by omega] at this
        exact_mod_cast this
      have ch3 : (Nat.choose (b + c + s.val + r) r : ℚ) * (Nat.factorial r : ℚ) *
          (Nat.factorial (b + c + s.val) : ℚ) =
          (Nat.factorial (b + c + s.val + r) : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial
          (show r ≤ b + c + s.val + r by omega)
        rw [show b + c + s.val + r - r = b + c + s.val by omega] at this
        exact_mod_cast this
      have ch4 : (Nat.choose (b + c + j.val) (j.val - r) : ℚ) *
          (Nat.factorial (j.val - r) : ℚ) * (Nat.factorial (b + c + r) : ℚ) =
          (Nat.factorial (b + c + j.val) : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial
          (show j.val - r ≤ b + c + j.val by omega)
        rw [show b + c + j.val - (j.val - r) = b + c + r by omega] at this
        exact_mod_cast this
      have f1 : (Nat.factorial c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f2 : (Nat.factorial (b + c + r) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f3 : (Nat.factorial (j.val - r) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f4 : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f5 : (Nat.factorial (b + s.val) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have fprod : (Nat.factorial c : ℚ) * (Nat.factorial (b + c + r) : ℚ) *
          (Nat.factorial (j.val - r) : ℚ) * (Nat.factorial r : ℚ) *
          (Nat.factorial (b + s.val) : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f1 f2) f3) f4) f5
      apply mul_left_cancel₀ fprod
      have hlhs : ((Nat.factorial c : ℚ) * (Nat.factorial (b + c + r) : ℚ) *
            (Nat.factorial (j.val - r) : ℚ) * (Nat.factorial r : ℚ) *
            (Nat.factorial (b + s.val) : ℚ)) *
          ((-1 : ℚ) ^ (r + 1) *
            ((Nat.factorial (c + r) : ℚ) / (Nat.factorial c : ℚ)) *
            ((Nat.factorial (b + c + j.val) : ℚ) / (Nat.factorial (b + c + r) : ℚ)) /
            ((Nat.factorial (j.val - r) : ℚ) * (Nat.factorial r : ℚ)) *
            (Nat.choose (b + c + s.val + r) (b + s.val) : ℚ)) =
          (-1 : ℚ) ^ (r + 1) * (Nat.factorial (b + c + j.val) : ℚ) *
            ((Nat.choose (b + c + s.val + r) (b + s.val) : ℚ) *
              (Nat.factorial (b + s.val) : ℚ) * (Nat.factorial (c + r) : ℚ)) := by
        field_simp [f1, f2, f3, f4]
      have hrhs : ((Nat.factorial c : ℚ) * (Nat.factorial (b + c + r) : ℚ) *
            (Nat.factorial (j.val - r) : ℚ) * (Nat.factorial r : ℚ) *
            (Nat.factorial (b + s.val) : ℚ)) *
          (-(Nat.choose (b + c + s.val) c : ℚ) *
            ((-1 : ℚ) ^ r * (Nat.choose (b + c + s.val + r) r : ℚ) *
              (Nat.choose (b + c + j.val) (j.val - r) : ℚ))) =
          -((-1 : ℚ) ^ r) *
            ((Nat.choose (b + c + s.val) c : ℚ) * (Nat.factorial c : ℚ) *
              (Nat.factorial (b + s.val) : ℚ)) *
            (Nat.choose (b + c + s.val + r) r : ℚ) * (Nat.factorial r : ℚ) *
            ((Nat.choose (b + c + j.val) (j.val - r) : ℚ) *
              (Nat.factorial (j.val - r) : ℚ) * (Nat.factorial (b + c + r) : ℚ)) := by ring
      rw [hlhs, hrhs, ch1, ch2, ch4,
        show -((-1 : ℚ) ^ r) * (Nat.factorial (b + c + s.val) : ℚ) *
            (Nat.choose (b + c + s.val + r) r : ℚ) * (Nat.factorial r : ℚ) *
            (Nat.factorial (b + c + j.val) : ℚ) =
          -((-1 : ℚ) ^ r) * (Nat.factorial (b + c + j.val) : ℚ) *
            ((Nat.choose (b + c + s.val + r) r : ℚ) * (Nat.factorial r : ℚ) *
              (Nat.factorial (b + c + s.val) : ℚ)) by ring,
        ch3, pow_succ (-1 : ℚ) r]
      ring
    have hsub : ∑ i : Fin a, (if i.val ≤ j.val then
        (-1 : ℚ) ^ (i.val + 1) * pochhammerQ ((c : ℚ) + 1) i.val *
          pochhammerQ ((b : ℚ) + c + (i.val + 1)) (j.val - i.val) /
          ((Nat.factorial (j.val - i.val) : ℚ) * (Nat.factorial i.val : ℚ))
      else 0) * intBinom ((b : ℤ) + c + i.val + s.val) ((b : ℤ) + s.val) =
      ∑ r ∈ range (j.val + 1), -(Nat.choose (b + c + s.val) c : ℚ) *
        ((-1 : ℚ) ^ r * (Nat.choose (b + c + s.val + r) r : ℚ) *
          (Nat.choose (b + c + j.val) (j.val - r) : ℚ)) := by
      symm
      refine sum_bij_ne_zero (fun r hr _ ↦ ⟨r, by rw [mem_range] at hr; have := j.isLt; omega⟩)
        (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h) ?_ ?_
      · intro i _ hne
        have hij : i.val ≤ j.val := by
          by_contra h; rw [ite_eq_right h, zero_mul] at hne; exact hne rfl
        refine ⟨i.val, mem_range.mpr (by omega), ?_, rfl⟩
        intro h0; apply hne; rw [ite_eq_left hij, hterm_eq i.val hij]; exact h0
      · intro r hr _
        rw [mem_range] at hr; dsimp only
        rw [ite_eq_left (by omega), hterm_eq r (by omega)]
    rw [hsub, ← mul_sum, alt_vandermonde_nat s.val j.val (b + c), pow_succ (-1 : ℚ) j.val]; ring
  have hUBt : Umat * Bmatᵀ =
      (pochhammerQ ((b : ℚ) + 1) c / (Nat.factorial c : ℚ)) • (1 : Matrix (Fin a) (Fin a) ℚ) := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Umat, Bmat]
    have hterm : ∀ s : Fin a,
        (-1 : ℚ) ^ (j₁.val + 1) * (Nat.choose s.val j₁.val : ℚ) *
          (Nat.choose (b + c + s.val) c : ℚ) *
          (if s.val ≤ j₂.val then
            (-1 : ℚ) ^ (s.val + 1) * (Nat.choose j₂.val s.val : ℚ) *
              pochhammerQ ((b : ℚ) + 1) s.val / pochhammerQ ((b : ℚ) + c + 1) s.val
          else 0) =
        (pochhammerQ ((b : ℚ) + 1) c / (Nat.factorial c : ℚ)) *
          ((-1 : ℚ) ^ (j₁.val + 1 + (s.val + 1)) * (Nat.choose s.val j₁.val : ℚ) *
            (Nat.choose j₂.val s.val : ℚ)) := fun s ↦ by
      by_cases hs : s.val ≤ j₂.val
      · rw [ite_eq_left hs, ← choose_mul_pochhammer_div b c s.val, pow_add]; ring
      · rw [ite_eq_right hs, Nat.choose_eq_zero_of_lt (by omega : j₂.val < s.val)]; simp
    rw [sum_congr rfl fun s _ ↦ hterm s, ← mul_sum, alt_triangular_orthog j₁ j₂]
    simp [Matrix.one_apply]
  let sc := pochhammerQ ((b : ℚ) + 1) c / (Nat.factorial c : ℚ)
  have hsc_ne : sc ≠ 0 := div_ne_zero (pochhammerQ_ne_zero_of_pos (by positivity) c)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c))
  let Ahat : Matrix (Fin a) (Fin a) ℚ := Amat * L
  let Bhat : Matrix (Fin a) (Fin a) ℚ := Bmat * L
  have hprod : Ahat * M0 * Bhatᵀ = sc • (1 : Matrix (Fin a) (Fin a) ℚ) := by
    calc Ahat * M0 * Bhatᵀ = Amat * (L * M0 * Lᵀ) * Bmatᵀ := by
          simp only [Ahat, Bhat, transpose_mul, Matrix.mul_assoc]
      _ = (Amat * Mt) * Bmatᵀ := by rw [hLM0, Matrix.mul_assoc]
      _ = sc • 1 := by rw [hAMt, hUBt]
  have hadj_id : M0.adjugate = (M0.det / sc) • (Bhatᵀ * Ahat) := by
    have h1 : (sc⁻¹ • Ahat) * (M0 * Bhatᵀ) = 1 := by
      rw [smul_mul_assoc, ← Matrix.mul_assoc, hprod, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul]
    have h2 : M0 * (sc⁻¹ • (Bhatᵀ * Ahat)) = 1 := by
      simpa only [mul_smul_comm, Matrix.mul_assoc] using mul_eq_one_comm.mp h1
    have h3 := congrArg (M0.adjugate * ·) h2
    rw [Matrix.mul_one, ← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc,
      Matrix.one_mul, smul_smul, ← div_eq_mul_inv] at h3
    exact h3.symm
  have hLvb : L *ᵥ vb = fun i ↦ intBinom ((c : ℤ) + (i.val + 1) + x - y - 2) (x - 1) := by
    ext i; simp only [mulVec, dotProduct, of_apply, L, vb]
    rw [show (c : ℤ) + (i.val + 1) + x - y - 2 = ((c : ℤ) + x - y - 1) + i.val by ring,
      ← sum_choose_mul_intBinom_sub i.val ((c : ℤ) + x - y - 1) (x - 1)]
    symm
    refine sum_bij_ne_zero (fun r hr _ ↦ ⟨r, by rw [mem_range] at hr; have := i.isLt; omega⟩)
      (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h)
      (fun k _ hne ↦ ⟨k.val, mem_range.mpr (by
        by_contra h; push Not at h
        exact hne (by simp [Nat.choose_eq_zero_of_lt (show i.val < k.val by omega)])), hne, rfl⟩)
      (fun _ _ _ ↦ rfl)
  have hLwb : L *ᵥ wb = fun s ↦
      intBinom ((b : ℤ) + (s.val + 1) - x + y - 1) ((b : ℤ) + (s.val + 1) - x - 1) := by
    ext s; simp only [mulVec, dotProduct, of_apply, L, wb]
    rw [show (b : ℤ) + (s.val + 1) - x + y - 1 = ((b : ℤ) - x + y) + s.val by ring,
      show (b : ℤ) + (s.val + 1) - x - 1 = ((b : ℤ) - x) + s.val by ring,
      ← sum_choose_mul_intBinom_add s.val ((b : ℤ) - x + y) ((b : ℤ) - x)]
    symm
    refine sum_bij_ne_zero (fun r hr _ ↦ ⟨r, by rw [mem_range] at hr; have := s.isLt; omega⟩)
      (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ congrArg Fin.val h)
      (fun l _ hne ↦ ⟨l.val, mem_range.mpr (by
        by_contra h; push Not at h
        exact hne (by simp [Nat.choose_eq_zero_of_lt (show s.val < l.val by omega)])),
        by rwa [show (b : ℤ) - x + l.val = (b : ℤ) + l.val - x by ring], rfl⟩)
      (fun r _ _ ↦ by rw [show (b : ℤ) - x + r = (b : ℤ) + r - x by ring])
  have hAv : ∀ j : Fin a, (Ahat *ᵥ vb) j = sumI a b c x y ((j.val : ℤ) + 1) 0 := fun j ↦ by
    have hm : (Ahat *ᵥ vb) j = (Amat *ᵥ (L *ᵥ vb)) j := by
      simp only [Ahat, mulVec_mulVec]
    rw [hm, hLvb, sumI_eq_sum_Icc]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [← sum_fin_eq_sum_Icc_one a]
    simp only [mulVec, dotProduct, of_apply, Amat]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i.val ≤ j.val
    · rw [ite_eq_left hij, termI_def]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [ite_eq_left ⟨by omega, by omega⟩]
      have h1 : ((i.val : ℤ) + 1).toNat = i.val + 1 := by omega
      have h2 : ((i.val : ℤ) + 1 - 1).toNat = i.val := by omega
      have h3 : ((j.val : ℤ) + 1 - ((i.val : ℤ) + 1)).toNat = j.val - i.val := by omega
      rw [h1, h2, h3]; push_cast; ring
    · rw [ite_eq_right hij, zero_mul, termI_of_gt (by omega)]
  have hBw : ∀ j : Fin a, (Bhat *ᵥ wb) j = sumF b c x y ((j.val : ℤ) + 1) 0 := fun j ↦ by
    have hm : (Bhat *ᵥ wb) j = (Bmat *ᵥ (L *ᵥ wb)) j := by
      simp only [Bhat, mulVec_mulVec]
    have hsubF : sumF b c x y ((j.val : ℤ) + 1) 0 =
        ∑ s ∈ Icc (1 : ℤ) a, termF b c x y ((j.val : ℤ) + 1) 0 s := by
      rw [sumF_eq_sum_Icc]
      exact sum_subset (Icc_subset_Icc_right (by have := j.isLt; omega)) fun s hs hnot ↦
        termF_of_gt (by rw [mem_Icc] at hs hnot; omega)
    rw [hm, hLwb, hsubF, ← sum_fin_eq_sum_Icc_one a]
    simp only [mulVec, dotProduct, of_apply, Bmat]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases hsj : s.val ≤ j.val
    · rw [ite_eq_left hsj, termF_def]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [ite_eq_left ⟨by omega, by omega⟩]
      have h1 : ((s.val : ℤ) + 1).toNat = s.val + 1 := by omega
      have h2 : ((s.val : ℤ) + 1 - 1).toNat = s.val := by omega
      have h3 : intBinom ((j.val : ℤ) + 1 - 1) ((s.val : ℤ) + 1 - 1) =
          (Nat.choose j.val s.val : ℚ) := by
        simpa [add_sub_cancel_right] using intBinom_natCast j.val s.val
      rw [h1, h2, h3]; push_cast; ring
    · rw [ite_eq_right hsj, zero_mul, termF_of_gt (by omega)]
  have hadj_entry : ∀ l r : Fin a,
      M0.adjugate l r = (M0.det / sc) * ∑ j : Fin a, Bhat j l * Ahat j r := fun l r ↦ by
    rw [hadj_id]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  rw [fischerFormula_eq_sum_sumI_mul_sumF, ← sum_fin_eq_sum_Icc_one a]
  simp_rw [← hAv, ← hBw, hadj_entry]
  have hfactor : ∑ r : Fin a, ∑ l : Fin a,
      ((M0.det / sc) * ∑ j : Fin a, Bhat j l * Ahat j r) * (vb r * wb l) =
      (M0.det / sc) * ∑ j : Fin a, (Ahat *ᵥ vb) j * (Bhat *ᵥ wb) j := by
    have hpull : ∑ r : Fin a, ∑ l : Fin a,
        ((M0.det / sc) * ∑ j : Fin a, Bhat j l * Ahat j r) * (vb r * wb l) =
        (M0.det / sc) * ∑ r : Fin a, ∑ l : Fin a,
          (∑ j : Fin a, Bhat j l * Ahat j r) * (vb r * wb l) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring
    rw [hpull]
    congr 1
    simp_rw [sum_mul]
    have hswap : ∑ r : Fin a, ∑ l : Fin a, ∑ j : Fin a,
        Bhat j l * Ahat j r * (vb r * wb l) =
      ∑ j : Fin a, ∑ r : Fin a, ∑ l : Fin a,
        (Ahat j r * vb r) * (Bhat j l * wb l) := by
      trans (∑ r : Fin a, ∑ j : Fin a, ∑ l : Fin a, Bhat j l * Ahat j r * (vb r * wb l))
      · exact sum_congr rfl fun r _ ↦ sum_comm
      · rw [sum_comm]; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun r _ ↦
          sum_congr rfl fun l _ ↦ by ring
    rw [hswap]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec, dotProduct, sum_mul, mul_sum]; exact sum_comm
  rw [hfactor]
  dsimp only [sc]
  have hp : pochhammerQ ((b : ℚ) + 1) c ≠ 0 := pochhammerQ_ne_zero_of_pos (by positivity) c
  have hf : (Nat.factorial c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  field_simp [hdet, hp, hf]


/-- **Fischer's Placement-Probability Formula** (`main.tex` Theorem 3.2,
citing Fischer): for all non-negative integers $a, b, c$ and integers $x, y$ satisfying
$0 \le x \le a + b - 1$ and $0 \le y \le a + c - 1$, the horizontal lozenge placement probability
`hexHorizProb a b c x y` equals `fischerFormula a b c x y`. -/
theorem hexHorizProb_eq_fischerFormula {a b c : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (a : ℤ) + b - 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ (a : ℤ) + c - 1) :
    hexHorizProb a b c x y = fischerFormula a b c x y := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [hexHorizProb_eq_zero_of_bounds (Or.inl (by omega)), fischerFormula_def]
    suffices h0 : ∑ i ∈ Icc (1 : ℤ) a, ∑ j ∈ Icc (1 : ℤ) a, ∑ s ∈ Icc (1 : ℤ) j,
        (if i ≤ j then (-1 : ℚ) ^ (i.toNat + s.toNat) * intBinom (j - 1) (s - 1) *
          intBinom ((c : ℤ) + i + 0 - y - 2) (0 - 1) *
          intBinom ((b : ℤ) + s - 0 + y - 1) ((b : ℤ) + s - 0 - 1) *
          (pochhammerQ ((b : ℚ) + 1) (s - 1).toNat *
            pochhammerQ ((c : ℚ) + 1) (i - 1).toNat *
            pochhammerQ ((b : ℚ) + c + i) (j - i).toNat /
            ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ) *
              pochhammerQ ((b : ℚ) + c + 1) (s - 1).toNat)) else 0) = 0 by
      rw [h0, mul_zero]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun s _ ↦ ?_
    rw [intBinom_of_neg (show (0 : ℤ) - 1 < 0 by omega)]; simp
  · set M0 := hexLGVMatrix a b c
    let vb : Fin a → ℚ := fun k ↦ intBinom ((c : ℤ) + x - y - 1) (x - 1 - k.val)
    let wb : Fin a → ℚ := fun l ↦ intBinom ((b : ℤ) - x + y) ((b : ℤ) + l.val - x)
    have hdet_ne : M0.det ≠ 0 := det_hexLGVMatrix_ne_zero a b c
    have hadj_f : (∑ r : Fin a, ∑ l : Fin a, M0.adjugate l r * (vb r * wb l)) / M0.det =
        fischerFormula a b c x y :=
      adjugate_bilinear_eq_fischerFormula a b c x y hdet_ne
    rw [← hadj_f]
    by_cases hcy : 1 - (c : ℤ) ≤ x - y
    · by_cases hbx : x - y ≤ (b : ℤ)
      · exact hexHorizProb_eq_adjugate_bilinear hcy hbx
      · push Not at hbx
        rw [hexHorizProb_eq_zero_of_bounds (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbx)))))]
        symm; rw [div_eq_zero_iff]; left
        let d := (x - y - 1 - (b : ℤ)).toNat
        let col (m : Fin (d + 1)) : Fin a :=
          ⟨(x - (b : ℤ) - 1 - m.val).toNat, by have := m.isLt; dsimp [d] at this; omega⟩
        have hvb_decomp : ∀ r : Fin a, vb r =
            ∑ m : Fin (d + 1), (Nat.choose d m.val : ℚ) * M0 r (col m) := fun r ↦ by
          dsimp only [vb, M0]
          have hN : (c : ℤ) + x - y - 1 = ((b : ℤ) + c) + d := by dsimp [d]; omega
          rw [hN, ← sum_choose_mul_intBinom_sub d ((b : ℤ) + c) (x - 1 - r.val),
            ← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [hexLGVMatrix_apply]; congr 2
          have hm := m.isLt; dsimp [d] at hm; dsimp [col]; omega
        simp_rw [hvb_decomp, sum_mul, mul_sum]
        rw [sum_comm]
        have hswap : ∑ l : Fin a, ∑ r : Fin a, ∑ m : Fin (d + 1),
            M0.adjugate l r * ((Nat.choose d m.val : ℚ) * M0 r (col m) * wb l) =
          ∑ m : Fin (d + 1), (Nat.choose d m.val : ℚ) *
            ∑ l : Fin a, wb l * (∑ r : Fin a, M0.adjugate l r * M0 r (col m)) := by
          trans (∑ r : Fin a, ∑ m : Fin (d + 1), ∑ l : Fin a,
              M0.adjugate l r * ((Nat.choose d m.val : ℚ) * M0 r (col m) * wb l))
          · rw [sum_comm]; exact sum_congr rfl fun r _ ↦ sum_comm
          · rw [sum_comm]; refine sum_congr rfl fun m _ ↦ ?_
            rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun l _ ↦ ?_
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun r _ ↦ by ring
        rw [hswap]
        refine sum_eq_zero fun m _ ↦ ?_
        have hprod_col : ∀ l : Fin a, ∑ r : Fin a, M0.adjugate l r * M0 r (col m) =
            if l = col m then M0.det else 0 := fun l ↦ by
          have h := congrFun (congrFun (adjugate_mul M0) l) (col m)
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        simp_rw [hprod_col, mul_ite, mul_zero, sum_ite_eq', ite_eq_left (mem_univ (col m))]
        have hwb0 : wb (col m) = 0 := by
          dsimp only [wb, col]
          have hm := m.isLt; dsimp [d] at hm
          exact intBinom_of_neg (by omega)
        rw [hwb0, zero_mul, mul_zero]
    · push Not at hcy
      rw [hexHorizProb_eq_zero_of_bounds (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcy)))))]
      symm; rw [div_eq_zero_iff]; left
      let d := (y - x - (c : ℤ)).toNat
      let row (m : Fin (d + 1)) : Fin a :=
        ⟨(x + m.val).toNat, by have := m.isLt; dsimp [d] at this; omega⟩
      have hwb_decomp : ∀ l : Fin a, wb l =
          ∑ m : Fin (d + 1), (Nat.choose d m.val : ℚ) * M0 (row m) l := fun l ↦ by
        dsimp only [wb, M0]
        have hN : (b : ℤ) - x + y = ((b : ℤ) + c) + d := by dsimp [d]; omega
        rw [hN, ← sum_choose_mul_intBinom_sub d ((b : ℤ) + c) ((b : ℤ) + l.val - x),
          ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [hexLGVMatrix_apply]; congr 2
        have hm := m.isLt; dsimp [d] at hm; dsimp [row]; omega
      simp_rw [hwb_decomp, mul_sum]
      have hswap : ∑ r : Fin a, ∑ l : Fin a, ∑ m : Fin (d + 1),
          M0.adjugate l r * (vb r * ((Nat.choose d m.val : ℚ) * M0 (row m) l)) =
        ∑ m : Fin (d + 1), (Nat.choose d m.val : ℚ) *
          ∑ r : Fin a, vb r * (∑ l : Fin a, M0 (row m) l * M0.adjugate l r) := by
        trans (∑ r : Fin a, ∑ m : Fin (d + 1), ∑ l : Fin a,
            M0.adjugate l r * (vb r * ((Nat.choose d m.val : ℚ) * M0 (row m) l)))
        · exact sum_congr rfl fun r _ ↦ sum_comm
        · rw [sum_comm]; refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ by ring
      rw [hswap]
      refine sum_eq_zero fun m _ ↦ ?_
      have hprod_row : ∀ r : Fin a, ∑ l : Fin a, M0 (row m) l * M0.adjugate l r =
          if row m = r then M0.det else 0 := fun r ↦ by
        have h := congrFun (congrFun (mul_adjugate M0) (row m)) r
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [hprod_row, mul_ite, mul_zero, sum_ite_eq, ite_eq_left (mem_univ (row m))]
      have hvb0 : vb (row m) = 0 := by
        dsimp only [vb, row]
        have hm := m.isLt; dsimp [d] at hm
        exact intBinom_of_neg (by omega)
      rw [hvb0, zero_mul, mul_zero]

/-- **Corollary 3.3** (`main.tex`, lines 333--340): scaled specialization of
Fischer's formula to $\mathbb{P}(a, b, c, x, y; n)$ whenever the shifted hexagon parameters and
coordinates lie in the non-negative box. -/
theorem placementProb_eq_fischerFormula {a b c x y : ℤ} {n : ℕ}
    (ha : 0 ≤ a + 2 * (n : ℤ)) (hb : 0 ≤ b + 2 * (n : ℤ)) (hc : 0 ≤ c + 2 * (n : ℤ))
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ a + b + 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ a + c + 4 * (n : ℤ) - 1) :
    placementProb a b c x y n =
      fischerFormula (a + 2 * (n : ℤ)).toNat (b + 2 * (n : ℤ)).toNat
        (c + 2 * (n : ℤ)).toNat (x + 2 * (n : ℤ)) (y + 2 * (n : ℤ)) := by
  rw [placementProb_def, ite_eq_left ⟨ha, hb, hc⟩]
  exact hexHorizProb_eq_fischerFormula hx0 (by omega) hy0 (by omega)

/-- **Equation `\eqref{IFform}`** (`main.tex` lines 350--357): factored sum-of-products formula
$$\mathbb{P}(a,b,c,x,y; n) = \frac{(c+2n)!}{(b+2n+1)_{c+2n}}
  \sum_{j=1}^{a+2n} I_{a,b,c,x,y}(j; n) \cdot F_{b,c,x,y}(j; n).$$ -/
theorem placementProb_eq_sum_sumI_mul_sumF {a b c x y : ℤ} {n : ℕ}
    (ha : 0 ≤ a + 2 * (n : ℤ)) (hb : 0 ≤ b + 2 * (n : ℤ)) (hc : 0 ≤ c + 2 * (n : ℤ))
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ a + b + 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ a + c + 4 * (n : ℤ) - 1) :
    placementProb a b c x y n =
      ((Nat.factorial (c + 2 * (n : ℤ)).toNat : ℚ) /
        pochhammerQ (((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ)) (c + 2 * (n : ℤ)).toNat) *
      ∑ j ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), sumI a b c x y j n * sumF b c x y j n := by
  rw [placementProb_eq_fischerFormula ha hb hc hx0 hx1 hy0 hy1,
    fischerFormula_eq_sum_sumI_mul_sumF]
  have ha_eq : ((a + 2 * (n : ℤ)).toNat : ℤ) = a + 2 * (n : ℤ) := Int.toNat_of_nonneg ha
  have hb_eq : ((b + 2 * (n : ℤ)).toNat : ℤ) = b + 2 * (n : ℤ) := Int.toNat_of_nonneg hb
  have hc_eq : ((c + 2 * (n : ℤ)).toNat : ℤ) = c + 2 * (n : ℤ) := Int.toNat_of_nonneg hc
  have hb_q : (((b + 2 * (n : ℤ)).toNat : ℚ) + 1) = ((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ) := by
    exact_mod_cast congrArg (· + 1) hb_eq
  rw [ha_eq, hb_q]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  · rw [sumI_eq_sum_Icc, sumI_eq_sum_Icc]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [termI_def, hb_eq, hc_eq, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    rw [show c + 2 * (n : ℤ) + i + (x + 2 * (n : ℤ)) - (y + 2 * (n : ℤ)) - 2 =
        c + 2 * (n : ℤ) + i + x - y - 2 by ring,
      show b + 2 * (n : ℤ) + (c + 2 * (n : ℤ)) + i = b + c + 4 * (n : ℤ) + i by ring]
  · rw [sumF_eq_sum_Icc, sumF_eq_sum_Icc]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [termF_def, hb_eq, hc_eq, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    rw [show b + 2 * (n : ℤ) + s - (x + 2 * (n : ℤ)) + (y + 2 * (n : ℤ)) - 1 =
        b + 2 * (n : ℤ) + s - x + y - 1 by ring,
      show b + 2 * (n : ℤ) + s - (x + 2 * (n : ℤ)) - 1 = b + s - x - 1 by ring,
      show ((b + 2 * (n : ℤ) + (c + 2 * (n : ℤ)) + 1 : ℤ) : ℚ) =
        ((b + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) by push_cast; ring]

/-- Explicit-bounds form of **Lemma 3.4** (`main.tex`, lines 366--391):
$$\mathbb{P}(a,b,c,x,y; n) - \mathbb{P}(a-1,b,c,x,y; n) =
  \frac{(c+2n)!}{(b+2n+1)_{c+2n}} I_{a,b,c,x,y}(a+2n; n) \cdot F_{b,c,x,y}(a+2n; n).$$ -/
theorem placementProb_sub_sub_one_a_of_bounds {a b c x y : ℤ} {n : ℕ}
    (ha : 1 ≤ a + 2 * (n : ℤ)) (hb : 0 ≤ b + 2 * (n : ℤ)) (hc : 0 ≤ c + 2 * (n : ℤ))
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ a - 1 + b + 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ a - 1 + c + 4 * (n : ℤ) - 1) :
    placementProb a b c x y n - placementProb (a - 1) b c x y n =
      ((Nat.factorial (c + 2 * (n : ℤ)).toNat : ℚ) /
        pochhammerQ (((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ)) (c + 2 * (n : ℤ)).toNat) *
      sumI a b c x y (a + 2 * (n : ℤ)) n * sumF b c x y (a + 2 * (n : ℤ)) n := by
  rw [placementProb_eq_sum_sumI_mul_sumF (by omega) hb hc hx0 (by omega) hy0 (by omega),
    placementProb_eq_sum_sumI_mul_sumF (by omega) hb hc hx0 hx1 hy0 hy1, ← mul_sub, mul_assoc]
  congr 1
  have hins : Icc (1 : ℤ) (a + 2 * (n : ℤ)) =
      insert (a + 2 * (n : ℤ)) (Icc (1 : ℤ) (a - 1 + 2 * (n : ℤ))) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hins, sum_insert (by rw [mem_Icc]; omega)]
  have heq : ∑ j ∈ Icc (1 : ℤ) (a - 1 + 2 * (n : ℤ)), sumI a b c x y j n * sumF b c x y j n =
      ∑ j ∈ Icc (1 : ℤ) (a - 1 + 2 * (n : ℤ)),
        sumI (a - 1) b c x y j n * sumF b c x y j n :=
    sum_congr rfl fun j hj ↦ by rw [sumI_eq_sub_one_of_le (mem_Icc.mp hj).2]
  rw [heq, add_sub_cancel_right]

/-- **Lemma 3.4** (`main.tex`, lines 366--391): for all integer parameters
$a, b, c, x, y \in \mathbb{Z}$ and all sufficiently large $n \in \mathbb{N}$, the first-parameter
step $\mathbb{P}(a,b,c,x,y; n) - \mathbb{P}(a-1,b,c,x,y; n)$ equals the top-index product
$\frac{(c+2n)!}{(b+2n+1)_{c+2n}} I_{a,b,c,x,y}(a+2n; n) F_{b,c,x,y}(a+2n; n)$. -/
theorem placementProb_sub_sub_one_a (a b c x y : ℤ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      placementProb a b c x y n - placementProb (a - 1) b c x y n =
        ((Nat.factorial (c + 2 * (n : ℤ)).toNat : ℚ) /
          pochhammerQ (((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ)) (c + 2 * (n : ℤ)).toNat) *
        sumI a b c x y (a + 2 * (n : ℤ)) n * sumF b c x y (a + 2 * (n : ℤ)) n := by
  refine ⟨(max 1 (max (1 - a) (max (-b) (max (-c)
    (max (-x) (max (-y) (max (x - a - b + 2) (y - a - c + 2)))))))).toNat, fun n hn ↦ ?_⟩
  apply placementProb_sub_sub_one_a_of_bounds <;> omega

end Papers.arxiv_2607_10449
