module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2609_24412.LimInfLimSup

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2609_24412.LengthLowerBounds

/-!
# Nonconvergence and Quantitative Bounds for Pierce Iterated Remainder Densities

This module establishes the tail-stripping identity, the pairwise Chinese remainder
incompatibility criterion on the second active band $t = j + 2$, exact formulas for
$\alpha_P(j, j + 2)$ and $\beta_P(j, j + 2)$, the quantitative gap
$\beta_P(j, j + 2) - \alpha_P(j, j + 2) \ge (j - 1) / (j + 2)!$, the improved lower bound on
$\liminf_{n \to \infty} s_j(n) / n$, the exponential upper bound on
$\limsup_{n \to \infty} s_j(n) / n$, and the resulting nonconvergence and two-sided bounds for
$s_j(n) / n$ for all $j \ge 2$, proved under standard Lean axioms.

## Main declarations

- **Tail stripping and CRT incompatibility**: `pierce_tail_stripping`, `pierceBand2Tuple`,
  `pierceBand2Tuple_def`, `pierce_crt_incompatibility`.
- **Second active band densities and separation**: `pierceData_add_two_eq_image`,
  `pierceModulus_add_two`, `pierceAlpha_add_two`, `pierceBeta_add_two`,
  `pierceBeta_sub_pierceAlpha_add_two_ge`, `prop_limit_nonexistence_pierce`.
- **Improved liminf lower bound**: `pierceAlpha_add_one`, `liminf_pierceCard_div_ge_totient`,
  `inv_factorial_lt_totient_bound`, `lemma_improved_lower_bound_pierce_liminf`.
- **Exponential limsup upper bound**: `pierceBeta_le_sum_inv_tupleMod`,
  `sum_inv_tupleMod_le_harmonic_pow`, `harmonic_sum_le_one_add_log`,
  `limsup_pierceCard_div_le_exp`.
- **Oscillation lower bound, nonconvergence, and main theorem**: `pierceDelta_ge`,
  `not_exists_tendsto_pierceCard_div`, `prop_bounds_pierce_liminf_limsup`,
  `thm_nonconvergence_pierce`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 1: `thm_nonconvergence_pierce`, `pierceDelta_ge`,
  `not_exists_tendsto_pierceCard_div`.
- Section 5 (`\label{propn: limit non-existence pierce}`, and the
  exponential upper bound lemma on $\limsup s_j(n)/n$): `pierce_tail_stripping`,
  `pierceBand2Tuple`, `pierce_crt_incompatibility`, `pierceAlpha_add_two`, `pierceBeta_add_two`,
  `pierceBeta_sub_pierceAlpha_add_two_ge`, `prop_limit_nonexistence_pierce`,
  `pierceAlpha_add_one`, `liminf_pierceCard_div_ge_totient`, `inv_factorial_lt_totient_bound`,
  `lemma_improved_lower_bound_pierce_liminf`, `limsup_pierceCard_div_le_exp`,
  `prop_bounds_pierce_liminf_limsup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Finset Filter

/-! ### 1. Tail stripping and CRT incompatibility on the band $t = j + 2$ -/

/-- Tail-stripping identity for the Pierce shift coefficient `coeffAInt · 1`. -/
theorem pierce_tail_stripping (us vs ts : List ℤ) :
    coeffAInt (us ++ ts) 1 - coeffAInt (vs ++ ts) 1 =
      (-1) ^ ts.length * ts.prod * (coeffAInt us 1 - coeffAInt vs 1) :=
  coeffAInt_append_sub_coeffAInt_append us vs ts 1

/-- The reduced quotient tuple $\mathbf{q}_a^{(J)}$ on the second active band:
`(4, 5, ..., J)` for `a ≤ 3` and `(3, ..., a - 1, a + 1, ..., J)` for `4 ≤ a`. -/
def pierceBand2Tuple (J a : ℕ) : List ℕ :=
  if a ≤ 3 then List.range' 4 (J - 3)
  else List.range' 3 (a - 3) ++ List.range' (a + 1) (J - a)

/-- Definitional unfolding of `pierceBand2Tuple`. -/
theorem pierceBand2Tuple_def (J a : ℕ) :
    pierceBand2Tuple J a =
      if a ≤ 3 then List.range' 4 (J - 3)
      else List.range' 3 (a - 3) ++ List.range' (a + 1) (J - a) := by
  rw [pierceBand2Tuple]

private lemma pierceBand2Tuple_eq_append {J b a : ℕ} (hb4 : 4 ≤ b) (hab : a ≤ b) (hbJ : b ≤ J) :
    pierceBand2Tuple J a = pierceBand2Tuple b a ++ List.range' (b + 1) (J - b) := by
  rw [pierceBand2Tuple_def, pierceBand2Tuple_def]
  split_ifs with ha3
  · rw [show J - 3 = (b - 3) + (J - b) by omega, ← List.range'_append]
    simp [show 4 + (b - 3) = b + 1 by omega]
  · rw [List.append_assoc, show b + 1 = a + 1 + 1 * (b - a) by omega, List.range'_append,
      show b - a + (J - b) = J - a by omega]

private lemma prod_range'_factorial {b J : ℕ} (hbJ : b ≤ J) :
    b.factorial * (List.range' (b + 1) (J - b)).prod = J.factorial := by
  induction J, hbJ using Nat.le_induction with
  | base => simp
  | succ J hbJ ih =>
    rw [show J + 1 - b = (J - b) + 1 by omega, List.range'_concat, List.prod_append,
      List.prod_singleton, ← mul_assoc, ih, one_mul,
      show b + 1 + (J - b) = J + 1 by omega, Nat.factorial_succ, mul_comm]

private lemma gcd_div_div_eq_div_lcm {M a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haM : a ∣ M) (hbM : b ∣ M) :
    Nat.gcd (M / a) (M / b) = M / Nat.lcm a b := by
  set L := Nat.lcm a b
  have hLM : L ∣ M := Nat.lcm_dvd haM hbM
  have hLpos : 0 < L := Nat.lcm_pos ha hb
  have hqM : L * (M / L) = M := Nat.mul_div_cancel' hLM
  have haL : a ∣ L := Nat.dvd_lcm_left a b
  have hbL : b ∣ L := Nat.dvd_lcm_right a b
  have hMa : M / a = (L / a) * (M / L) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc a * (M / a) = M := Nat.mul_div_cancel' haM
      _ = L * (M / L) := hqM.symm
      _ = (a * (L / a)) * (M / L) := by rw [Nat.mul_div_cancel' haL]
      _ = a * ((L / a) * (M / L)) := mul_assoc _ _ _
  have hMb : M / b = (L / b) * (M / L) := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc b * (M / b) = M := Nat.mul_div_cancel' hbM
      _ = L * (M / L) := hqM.symm
      _ = (b * (L / b)) * (M / L) := by rw [Nat.mul_div_cancel' hbL]
      _ = b * ((L / b) * (M / L)) := mul_assoc _ _ _
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hLa : L / a = b / Nat.gcd a b := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    apply Nat.eq_of_mul_eq_mul_left ha
    calc a * (Nat.gcd a b * (L / a))
        = Nat.gcd a b * (a * (L / a)) := by ring
      _ = Nat.gcd a b * L := by rw [Nat.mul_div_cancel' haL]
      _ = a * b := Nat.gcd_mul_lcm a b
      _ = a * (Nat.gcd a b * (b / Nat.gcd a b)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have hLb : L / b = a / Nat.gcd a b := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    apply Nat.eq_of_mul_eq_mul_left hb
    calc b * (Nat.gcd a b * (L / b))
        = Nat.gcd a b * (b * (L / b)) := by ring
      _ = Nat.gcd a b * L := by rw [Nat.mul_div_cancel' hbL]
      _ = a * b := Nat.gcd_mul_lcm a b
      _ = b * (Nat.gcd a b * (a / Nat.gcd a b)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), mul_comm]
  rw [hMa, hMb, Nat.gcd_mul_right, hLa, hLb,
    Nat.gcd_comm, (Nat.coprime_div_gcd_div_gcd hgpos).gcd_eq_one, one_mul]

private lemma two_mul_dvd_factorial {b x : ℕ} (hb : 4 ≤ b) (hx1 : 2 ≤ x) (hx2 : x ≤ b) :
    2 * x ∣ b.factorial := by
  by_cases hx4 : 4 ≤ x
  · have h2 : 2 ∣ (x - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have hmul : 2 * x ∣ (x - 1).factorial * x := Nat.mul_dvd_mul_right h2 x
    have hfac : (x - 1).factorial * x = x.factorial := by
      have hx : x = (x - 1) + 1 := by omega
      conv_rhs => rw [hx, Nat.factorial_succ, ← hx]
      exact mul_comm _ _
    rw [hfac] at hmul
    exact hmul.trans (Nat.factorial_dvd_factorial hx2)
  · rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl
    · exact Nat.dvd_factorial (by omega) (by omega)
    · have h3 : 2 * 3 = Nat.factorial 3 := by decide
      rw [h3]
      exact Nat.factorial_dvd_factorial (by omega)

private lemma two_dvd_factorial_div_lcm {a b : ℕ} (hb : 4 ≤ b) (ha : 2 ≤ a) (hab : a ≤ b) :
    2 ∣ b.factorial / Nat.lcm a b := by
  have hdvd : 2 * Nat.lcm a b ∣ b.factorial := by
    rw [← Nat.lcm_mul_left]
    exact Nat.lcm_dvd (two_mul_dvd_factorial hb ha hab) (two_mul_dvd_factorial hb (by omega) le_rfl)
  exact (Nat.dvd_div_iff_mul_dvd (Nat.lcm_dvd (Nat.dvd_factorial (by omega) hab)
    (Nat.dvd_factorial (by omega) le_rfl))).mpr (by simpa [mul_comm] using hdvd)

private lemma coeffA_append_even_mod_two (qs : List ℕ) {q : ℕ} (hq : q % 2 = 0) :
    coeffA (qs ++ [q]) 1 % 2 = 1 := by
  rw [coeffA_concat, one_mul]
  have hqZ : (q : ℤ) % 2 = 0 := by exact_mod_cast hq
  have hmul : ((q : ℤ) * coeffA qs 1) % 2 = 0 := by rw [Int.mul_emod, hqZ]; simp
  omega

private lemma coeffA_append_even_odd_mod_two (qs : List ℕ) {q₁ q₂ : ℕ}
    (hq₁ : q₁ % 2 = 0) (hq₂ : q₂ % 2 = 1) :
    coeffA (qs ++ [q₁, q₂]) 1 % 2 = 0 := by
  have hsplit : qs ++ [q₁, q₂] = (qs ++ [q₁]) ++ [q₂] := by simp
  rw [hsplit, coeffA_concat]
  have h1 : coeffA (qs ++ [q₁]) 1 % 2 = 1 := coeffA_append_even_mod_two qs hq₁
  have hq₂Z : (q₂ : ℤ) % 2 = 1 := by exact_mod_cast hq₂
  have hmul : ((q₂ : ℤ) * coeffA (qs ++ [q₁]) 1) % 2 = 1 := by
    rw [Int.mul_emod, hq₂Z, h1]; norm_num
  omega

/-- Pairwise Chinese remainder incompatibility on the second active band: for $2 \le a < b \le J$,
$\gcd(J!/a, J!/b) \mid A_P(\mathbf{q}_a^{(J)}) - A_P(\mathbf{q}_b^{(J)})$
if and only if $(a, b) = (2, 3)$. -/
theorem pierce_crt_incompatibility {J a b : ℕ} (ha : 2 ≤ a)
    (hab : a < b) (hb : b ≤ J) :
    (Nat.gcd (J.factorial / a) (J.factorial / b) : ℤ) ∣
      coeffA (pierceBand2Tuple J a) 1 - coeffA (pierceBand2Tuple J b) 1 ↔
      a = 2 ∧ b = 3 := by
  constructor
  · intro hdvd
    by_cases hb3 : b ≤ 3
    · omega
    · exfalso
      have hb4 : 4 ≤ b := by omega
      set ts := List.range' (b + 1) (J - b)
      have hta : pierceBand2Tuple J a = pierceBand2Tuple b a ++ ts :=
        pierceBand2Tuple_eq_append hb4 hab.le hb
      have htb : pierceBand2Tuple J b = pierceBand2Tuple b b ++ ts :=
        pierceBand2Tuple_eq_append hb4 le_rfl hb
      rw [hta, htb, coeffA_append_sub_coeffA_append] at hdvd
      have hgcd : Nat.gcd (J.factorial / a) (J.factorial / b) =
          ts.prod * (b.factorial / Nat.lcm a b) := by
        rw [gcd_div_div_eq_div_lcm (by omega) (by omega)
          (Nat.dvd_factorial (by omega) (hab.le.trans hb))
          (Nat.dvd_factorial (by omega) hb),
          ← prod_range'_factorial hb, mul_comm b.factorial ts.prod,
          Nat.mul_div_assoc _ (Nat.lcm_dvd (Nat.dvd_factorial (by omega) hab.le)
            (Nat.dvd_factorial (by omega) le_rfl))]
      rw [hgcd, Nat.cast_mul] at hdvd
      have hts_pos : (0 : ℤ) < (ts.prod : ℤ) := by
        exact_mod_cast List.prod_pos (fun x hx ↦ by
          rw [List.mem_range'] at hx; omega)
      have hdvd_red : ((b.factorial / Nat.lcm a b : ℕ) : ℤ) ∣
          coeffA (pierceBand2Tuple b a) 1 - coeffA (pierceBand2Tuple b b) 1 := by
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨(-1 : ℤ) ^ ts.length * k, ?_⟩
        have hsign : ((-1 : ℤ) ^ ts.length) * ((-1 : ℤ) ^ ts.length) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hmul : (ts.prod : ℤ) * (coeffA (pierceBand2Tuple b a) 1 -
            coeffA (pierceBand2Tuple b b) 1) =
            (ts.prod : ℤ) * (((b.factorial / Nat.lcm a b : ℕ) : ℤ) *
              ((-1 : ℤ) ^ ts.length * k)) := by
          calc (ts.prod : ℤ) * (coeffA (pierceBand2Tuple b a) 1 -
                coeffA (pierceBand2Tuple b b) 1)
              = ((-1 : ℤ) ^ ts.length * (-1 : ℤ) ^ ts.length) *
                  ((ts.prod : ℤ) * (coeffA (pierceBand2Tuple b a) 1 -
                    coeffA (pierceBand2Tuple b b) 1)) := by rw [hsign, one_mul]
            _ = ((-1 : ℤ) ^ ts.length) * (((-1 : ℤ) ^ ts.length) * (ts.prod : ℤ) *
                  (coeffA (pierceBand2Tuple b a) 1 - coeffA (pierceBand2Tuple b b) 1)) := by ring
            _ = ((-1 : ℤ) ^ ts.length) * (((ts.prod : ℤ) *
                  ((b.factorial / Nat.lcm a b : ℕ) : ℤ)) * k) := by rw [hk]
            _ = _ := by ring
        exact mul_left_cancel₀ hts_pos.ne' hmul
      have h2dvd : (2 : ℤ) ∣ coeffA (pierceBand2Tuple b a) 1 - coeffA (pierceBand2Tuple b b) 1 :=
        (Int.natCast_dvd_natCast.mpr (two_dvd_factorial_div_lcm hb4 ha hab.le)).trans hdvd_red
      by_cases hb4eq : b = 4
      · subst hb4eq
        have ha3 : a ≤ 3 := by omega
        have hba : pierceBand2Tuple 4 a = [4] := by simp [pierceBand2Tuple_def, ha3]
        have hbb : pierceBand2Tuple 4 4 = [3] := by simp [pierceBand2Tuple_def]
        rw [hba, hbb] at h2dvd
        norm_num [coeffA_def] at h2dvd
      · have hb5 : 5 ≤ b := by omega
        have hub_eq : pierceBand2Tuple b b = List.range' 3 (b - 5) ++ [b - 2, b - 1] := by
          rw [pierceBand2Tuple_def, ite_eq_right_iff.mpr (by omega), Nat.sub_self,
            List.range'_zero, List.append_nil, show b - 3 = (b - 5) + 2 by omega,
            ← List.range'_append]
          simp [List.range'_succ, show 3 + (b - 5) = b - 2 by omega,
            show b - 2 + 1 = b - 1 by omega]
        rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
        · have hub_mod : coeffA (pierceBand2Tuple (2 * k) (2 * k)) 1 % 2 = 0 := by
            rw [hub_eq]
            exact coeffA_append_even_odd_mod_two _ (by omega) (by omega)
          have hua_end : ∃ w : List ℕ, pierceBand2Tuple (2 * k) a = w ++ [2 * k] := by
            rw [pierceBand2Tuple_def]
            split_ifs with ha3
            · refine ⟨List.range' 4 (2 * k - 4), ?_⟩
              rw [show 2 * k - 3 = (2 * k - 4) + 1 by omega, List.range'_concat, one_mul,
                show 4 + (2 * k - 4) = 2 * k by omega]
            · refine ⟨List.range' 3 (a - 3) ++ List.range' (a + 1) (2 * k - a - 1), ?_⟩
              rw [List.append_assoc]; congr 1
              conv_lhs =>
                rw [show 2 * k - a = (2 * k - a - 1) + 1 by omega, List.range'_concat, one_mul,
                  show a + 1 + (2 * k - a - 1) = 2 * k by omega]
          obtain ⟨w, hw⟩ := hua_end
          have hua_mod : coeffA (pierceBand2Tuple (2 * k) a) 1 % 2 = 1 := by
            rw [hw]; exact coeffA_append_even_mod_two w (by omega)
          omega
        · have hub_mod : coeffA (pierceBand2Tuple (2 * k + 1) (2 * k + 1)) 1 % 2 = 1 := by
            rw [hub_eq, show List.range' 3 (2 * k + 1 - 5) ++ [2 * k + 1 - 2, 2 * k + 1 - 1] =
              (List.range' 3 (2 * k + 1 - 5) ++ [2 * k + 1 - 2]) ++ [2 * k + 1 - 1] by simp]
            exact coeffA_append_even_mod_two _ (by omega)
          by_cases hab1 : a = 2 * k
          · subst hab1
            set w := List.range' 3 (2 * k - 3)
            have hwa : pierceBand2Tuple (2 * k + 1) (2 * k) = w ++ [2 * k + 1] := by
              rw [pierceBand2Tuple_def, ite_eq_right_iff.mpr (by omega),
                show 2 * k + 1 - 2 * k = 1 by omega, List.range'_one]
            have hwb : pierceBand2Tuple (2 * k + 1) (2 * k + 1) = w ++ [2 * k] := by
              rw [pierceBand2Tuple_def, ite_eq_right_iff.mpr (by omega),
                Nat.sub_self, List.range'_zero, List.append_nil,
                show 2 * k + 1 - 3 = (2 * k - 3) + 1 by omega, List.range'_concat, one_mul,
                show 3 + (2 * k - 3) = 2 * k by omega]
            rw [hwa, hwb, coeffA_concat, coeffA_concat] at hdvd_red
            have hdiff : 1 * (1 - ((2 * k + 1 : ℕ) : ℤ) * coeffA w 1) -
                1 * (1 - ((2 * k : ℕ) : ℤ) * coeffA w 1) = -coeffA w 1 := by push_cast; ring
            rw [hdiff] at hdvd_red
            have hlcm : Nat.lcm (2 * k) (2 * k + 1) = (2 * k) * (2 * k + 1) := by
              have hcop : Nat.Coprime (2 * k) (2 * k + 1) := by simp
              exact hcop.lcm_eq_mul
            have hfac_div : (2 * k + 1).factorial / Nat.lcm (2 * k) (2 * k + 1) =
                (2 * k - 1).factorial := by
              rw [hlcm]
              have hfac_eq : (2 * k + 1).factorial =
                  (2 * k) * (2 * k + 1) * (2 * k - 1).factorial := by
                have h1 : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
                  conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
                  rw [show (2 * k - 1) + 1 = 2 * k by omega]
                rw [Nat.factorial_succ (2 * k), h1]
                ring
              rw [hfac_eq, Nat.mul_div_cancel_left _ (by positivity)]
            rw [hfac_div] at hdvd_red
            have h2k1_dvd : (2 * k - 1 : ℕ) ∣ (2 * k - 1).factorial :=
              Nat.dvd_factorial (by omega) le_rfl
            have hdvd_w : ((2 * k - 1 : ℕ) : ℤ) ∣ coeffA w 1 := by
              have h1 := (Int.natCast_dvd_natCast.mpr h2k1_dvd).trans hdvd_red
              exact dvd_neg.mp h1
            have hw_split : w = List.range' 3 (2 * k - 4) ++ [2 * k - 1] := by
              rw [show w = List.range' 3 ((2 * k - 4) + 1) by dsimp [w]; congr 1; omega,
                List.range'_concat, one_mul, show 3 + (2 * k - 4) = 2 * k - 1 by omega]
            rw [hw_split, coeffA_concat, one_mul] at hdvd_w
            have hdvd_one : ((2 * k - 1 : ℕ) : ℤ) ∣ 1 := by
              have hsub := dvd_add hdvd_w (dvd_mul_right ((2 * k - 1 : ℕ) : ℤ)
                (coeffA (List.range' 3 (2 * k - 4)) 1))
              simpa using hsub
            have hle1 : 2 * k - 1 ≤ 1 :=
              Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd_one)
            omega
          · have hua_end :
                ∃ w : List ℕ, pierceBand2Tuple (2 * k + 1) a = w ++ [2 * k, 2 * k + 1] := by
              rw [pierceBand2Tuple_def]
              split_ifs with ha3
              · refine ⟨List.range' 4 (2 * k - 4), ?_⟩
                rw [show 2 * k + 1 - 3 = (2 * k - 4) + 2 by omega, ← List.range'_append]
                simp [List.range'_succ, show 4 + (2 * k - 4) = 2 * k by omega]
              · refine ⟨List.range' 3 (a - 3) ++ List.range' (a + 1) (2 * k - a - 1), ?_⟩
                rw [List.append_assoc]; congr 1
                rw [show 2 * k + 1 - a = (2 * k - a - 1) + 2 by omega, ← List.range'_append]
                simp [List.range'_succ, show a + 1 + (2 * k - a - 1) = 2 * k by omega]
            obtain ⟨w, hw⟩ := hua_end
            have hua_mod : coeffA (pierceBand2Tuple (2 * k + 1) a) 1 % 2 = 0 := by
              rw [hw]; exact coeffA_append_even_odd_mod_two w (by omega) (by omega)
            omega
  · rintro ⟨rfl, rfl⟩
    simp [pierceBand2Tuple_def]

/-! ### 2. Exact evaluation of $\alpha_P(j, j + 2)$ and $\beta_P(j, j + 2)$ -/

private lemma list_eq_of_isChain_lt_of_mem_iff : ∀ {l₁ l₂ : List ℕ},
    List.IsChain (· < ·) l₁ → List.IsChain (· < ·) l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, hmem => by
    have hp₁ := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp h₁)
    have hp₂ := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp h₂)
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp (by simp)) with rfl | ha₂
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with rfl | hb₁
        · rfl
        · exact absurd ((hp₁.1 b hb₁).trans (hp₂.1 a ha₂)) (lt_irrefl a)
    subst hab
    congr 1
    refine list_eq_of_isChain_lt_of_mem_iff (List.isChain_iff_pairwise.mpr hp₁.2)
      (List.isChain_iff_pairwise.mpr hp₂.2) fun x ↦ ?_
    constructor
    · intro hx
      have hne : x ≠ a := (hp₁.1 x hx).ne'
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx₂
      · exact absurd rfl hne
      · exact hx₂
    · intro hx
      have hne : x ≠ a := (hp₂.1 x hx).ne'
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx₁
      · exact absurd rfl hne
      · exact hx₁

/-- Helper constructing the $a$-th element of $\mathcal{D}_P(j, j + 2)$ for $2 \le a \le j + 2$. -/
def pierceBand2DataElem (j a : ℕ) : ℕ × List ℕ :=
  (if a = 2 then 3 else 2, pierceBand2Tuple (j + 2) a)

/-- Definitional unfolding of `pierceBand2DataElem`. -/
theorem pierceBand2DataElem_def (j a : ℕ) :
    pierceBand2DataElem j a = (if a = 2 then 3 else 2, pierceBand2Tuple (j + 2) a) := by
  rw [pierceBand2DataElem]

private lemma pierceBand2DataElem_mem_iff {j a : ℕ} (hj : 2 ≤ j) (ha : a ∈ Finset.Icc 2 (j + 2))
    (x : ℕ) :
    x ∈ (pierceBand2DataElem j a).1 :: (pierceBand2DataElem j a).2 ↔
      x ∈ (Finset.Icc 2 (j + 2)).erase a := by
  rw [Finset.mem_Icc] at ha
  rw [pierceBand2DataElem_def, pierceBand2Tuple_def, Finset.mem_erase, Finset.mem_Icc]
  by_cases ha2 : a = 2
  · subst ha2; simp only [↓reduceIte, Nat.reduceLeDiff, List.mem_cons, List.mem_range'_1]; omega
  · by_cases ha3 : a = 3
    · subst ha3; simp only [ha2, ↓reduceIte, le_refl, List.mem_cons, List.mem_range'_1]; omega
    · simp only [ha2, ↓reduceIte, show ¬ a ≤ 3 by omega, List.mem_cons, List.mem_append,
        List.mem_range'_1]
      omega

private lemma pierceBand2DataElem_isChain (j a : ℕ) :
    List.IsChain (· < ·) ((pierceBand2DataElem j a).1 :: (pierceBand2DataElem j a).2) := by
  rw [pierceBand2DataElem_def, pierceBand2Tuple_def, List.isChain_iff_getElem]
  intro i hi
  by_cases ha3 : a ≤ 3
  · simp only [ha3, ↓reduceIte] at hi ⊢
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_range']
      split_ifs <;> omega
    · simp only [List.getElem_cons_succ, List.getElem_range']; omega
  · simp only [show a ≠ 2 by omega, ha3, ↓reduceIte] at hi ⊢
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega), List.getElem_range']; omega
    · simp only [List.getElem_cons_succ]
      by_cases hi1 : i + 1 < a - 3
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_range', List.getElem_range']; omega
      · by_cases hi0 : i < a - 3
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_range', List.getElem_range']
          simp only [List.length_range']; omega
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega),
            List.getElem_range', List.getElem_range']
          simp only [List.length_range']; omega

/-- Enumeration of $\mathcal{D}_P(j, j + 2)$ for $j \ge 2$ as the image of $\{2, \dots, j + 2\}$
under `pierceBand2DataElem j`. -/
theorem pierceData_add_two_eq_image {j : ℕ} (hj : 2 ≤ j) :
    pierceData j (j + 2) = (Finset.Icc 2 (j + 2)).image (pierceBand2DataElem j) := by
  ext ⟨p, qs⟩
  rw [mem_pierceData_iff (by omega), Finset.mem_image]
  constructor
  · rintro ⟨hp, hlen, hchain, hle⟩
    have hnodup : (p :: qs).Nodup := (List.isChain_iff_pairwise.mp hchain).imp ne_of_lt
    have hsub : (p :: qs).toFinset ⊆ Finset.Icc 2 (j + 2) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_Icc]
      refine ⟨?_, hle x hx⟩
      rcases List.mem_cons.mp hx with rfl | hxq
      · exact hp.two_le
      · exact hp.two_le.trans
          ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).1 x hxq).le
    have hcard_L : (p :: qs).toFinset.card = j := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_cons, hlen]; omega
    have hcard_diff : (Finset.Icc 2 (j + 2) \ (p :: qs).toFinset).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, hcard_L]; omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have ha_mem : a ∈ Finset.Icc 2 (j + 2) := by
      have : a ∈ Finset.Icc 2 (j + 2) \ (p :: qs).toFinset := ha_eq ▸ Finset.mem_singleton_self a
      exact (Finset.mem_sdiff.mp this).1
    refine ⟨a, ha_mem, ?_⟩
    have hmem_iff : ∀ x, x ∈ (pierceBand2DataElem j a).1 :: (pierceBand2DataElem j a).2 ↔
        x ∈ p :: qs := fun x ↦ by
      rw [pierceBand2DataElem_mem_iff hj ha_mem x, Finset.mem_erase, ← List.mem_toFinset]
      constructor
      · rintro ⟨hne, hxIcc⟩
        by_contra hnot
        have : x ∈ Finset.Icc 2 (j + 2) \ (p :: qs).toFinset := Finset.mem_sdiff.mpr ⟨hxIcc, hnot⟩
        rw [ha_eq, Finset.mem_singleton] at this
        exact hne this
      · intro hx
        refine ⟨?_, hsub hx⟩
        intro hxa
        rw [hxa] at hx
        have : a ∈ Finset.Icc 2 (j + 2) \ (p :: qs).toFinset := ha_eq ▸ Finset.mem_singleton_self a
        exact (Finset.mem_sdiff.mp this).2 hx
    have hlist := list_eq_of_isChain_lt_of_mem_iff (pierceBand2DataElem_isChain j a)
      hchain hmem_iff
    exact Prod.ext (List.cons.inj hlist).1 (List.cons.inj hlist).2
  · rintro ⟨a, ha, heq⟩
    have hp_eq : p = (pierceBand2DataElem j a).1 := congrArg Prod.fst heq.symm
    have hqs_eq : qs = (pierceBand2DataElem j a).2 := congrArg Prod.snd heq.symm
    rw [hp_eq, hqs_eq]
    have ha_icc := Finset.mem_Icc.mp ha
    refine ⟨?_, ?_, pierceBand2DataElem_isChain j a, fun q hq ↦ ?_⟩
    · rw [pierceBand2DataElem_def]; split_ifs <;> (dsimp; decide)
    · rw [pierceBand2DataElem_def, pierceBand2Tuple_def]
      split_ifs <;> simp <;> omega
    · rw [pierceBand2DataElem_mem_iff hj ha] at hq
      exact (Finset.mem_Icc.mp (Finset.mem_erase.mp hq).2).2

/-- The tuple modulus of `pierceBand2DataElem j a` equals `(j + 2)! / a` for `2 ≤ a ≤ j + 2`. -/
theorem tupleMod_pierceBand2DataElem {j a : ℕ} (hj : 2 ≤ j) (ha : a ∈ Finset.Icc 2 (j + 2)) :
    tupleMod (pierceBand2DataElem j a) = (j + 2).factorial / a := by
  have hchain := pierceBand2DataElem_isChain j a
  have hnodup : ((pierceBand2DataElem j a).1 :: (pierceBand2DataElem j a).2).Nodup :=
    (List.isChain_iff_pairwise.mp hchain).imp ne_of_lt
  have htoFinset : ((pierceBand2DataElem j a).1 :: (pierceBand2DataElem j a).2).toFinset =
      (Finset.Icc 2 (j + 2)).erase a := by
    ext x; rw [List.mem_toFinset, pierceBand2DataElem_mem_iff hj ha]
  have hprod : tupleMod (pierceBand2DataElem j a) = ∏ x ∈ (Finset.Icc 2 (j + 2)).erase a, x := by
    have htf := List.prod_toFinset (f := id) hnodup
    simp only [List.map_id, id_eq] at htf
    rw [tupleMod_def, ← List.prod_cons, ← htf, htoFinset]
  have hfac_prod : ∏ x ∈ Finset.Icc 2 (j + 2), x = (j + 2).factorial := by
    have h1 : ∀ n : ℕ, 1 ≤ n → ∏ x ∈ Finset.Icc 2 n, x = n.factorial := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [show Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    exact h1 (j + 2) (by omega)
  have hmul : a * tupleMod (pierceBand2DataElem j a) = (j + 2).factorial := by
    rw [hprod, Finset.mul_prod_erase (Finset.Icc 2 (j + 2)) (fun x ↦ x) ha, hfac_prod]
  have ha_pos : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
  exact Nat.eq_div_of_mul_eq_right ha_pos.ne' hmul

/-- For $j \ge 2$, the global Pierce modulus $M_P(j, j + 2)$ equals $(j + 2)!$. -/
theorem pierceModulus_add_two {j : ℕ} (hj : 2 ≤ j) :
    pierceModulus j (j + 2) = (j + 2).factorial := by
  apply Nat.dvd_antisymm
  · rw [pierceModulus_def]
    refine Finset.lcm_dvd fun d hd ↦ ?_
    rw [pierceData_add_two_eq_image hj, Finset.mem_image] at hd
    obtain ⟨a, ha, rfl⟩ := hd
    rw [tupleMod_pierceBand2DataElem hj ha]
    exact Nat.div_dvd_of_dvd (Nat.dvd_factorial (by have := (Finset.mem_Icc.mp ha).1; omega)
      (Finset.mem_Icc.mp ha).2)
  · have h2 : pierceBand2DataElem j 2 ∈ pierceData j (j + 2) := by
      rw [pierceData_add_two_eq_image hj]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h3 : pierceBand2DataElem j 3 ∈ pierceData j (j + 2) := by
      rw [pierceData_add_two_eq_image hj]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hd2 : (j + 2).factorial / 2 ∣ pierceModulus j (j + 2) := by
      rw [← tupleMod_pierceBand2DataElem hj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      exact tupleMod_dvd_pierceModulus h2
    have hd3 : (j + 2).factorial / 3 ∣ pierceModulus j (j + 2) := by
      rw [← tupleMod_pierceBand2DataElem hj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact tupleMod_dvd_pierceModulus h3
    have h6 : 6 ∣ (j + 2).factorial :=
      (show 6 = Nat.factorial 3 by decide) ▸ Nat.factorial_dvd_factorial (by omega)
    obtain ⟨k, hk⟩ := h6
    have hlcm : Nat.lcm ((j + 2).factorial / 2) ((j + 2).factorial / 3) = (j + 2).factorial := by
      rw [hk, show 6 * k / 2 = 3 * k by omega, show 6 * k / 3 = 2 * k by omega,
        Nat.lcm_mul_right, show Nat.lcm 3 2 = 6 by decide]
    rw [← hlcm]
    exact Nat.lcm_dvd hd2 hd3

private lemma card_filter_addOrderOf_zmod {N r : ℕ} [NeZero N] (hN : 0 < N) (hr : 0 < r)
    (hrN : r ∣ N) :
    (Finset.univ.filter (fun x : ZMod N ↦ addOrderOf x = r)).card = Nat.totient r := by
  have hdiv_dvd : N / r ∣ N := Nat.div_dvd_of_dvd hrN
  have hdiv_div : N / (N / r) = r := Nat.div_div_self hrN hN.ne'
  conv_rhs => rw [← hdiv_div, Nat.totient_div_of_dvd hdiv_dvd]
  refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_range.mpr x.val_lt, ?_⟩
    have hord : addOrderOf x = N / N.gcd x.val := by
      have := ZMod.addOrderOf_coe x.val hN.ne'
      rwa [ZMod.natCast_zmod_val] at this
    rw [hord] at hx
    have hgcd_dvd : N.gcd x.val ∣ N := Nat.gcd_dvd_left N x.val
    have hmul : N.gcd x.val * r = N := by
      rw [← hx.2]; exact Nat.mul_div_cancel' hgcd_dvd
    exact Nat.eq_div_of_mul_eq_left hr.ne' hmul
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective N h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k : ZMod N), ?_, ZMod.val_natCast_of_lt hk.1⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.addOrderOf_coe k hN.ne', hk.2, hdiv_div]

/-- Exact totient-sum formula for $\alpha_P(j, j + 2)$ when $j \ge 2$. -/
theorem pierceAlpha_add_two {j : ℕ} (hj : 2 ≤ j) :
    pierceAlpha j (j + 2) =
      (∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) / ((j + 2).factorial : ℝ) := by
  rw [pierceAlpha_def, pierceLocalDensity_def, pierceResidueUnion_eq_dilationUnion]
  have hM := pierceModulus_add_two hj
  have hcard :
      (dilationUnion (pierceModulus j (j + 2)) (pierceData j (j + 2)) tupleMod pierceCoeff 0).card =
        (dilationUnion (j + 2).factorial (pierceData j (j + 2)) tupleMod pierceCoeff 0).card :=
    congrArg (fun M ↦ (dilationUnion M (pierceData j (j + 2)) tupleMod pierceCoeff 0).card) hM
  rw [hcard, hM]
  set N := (j + 2).factorial
  have hN : 0 < N := Nat.factorial_pos (j + 2)
  have : NeZero N := ⟨hN.ne'⟩
  have hU_eq : dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 0 =
      Finset.univ.filter (fun x : ZMod N ↦ addOrderOf x ≤ j + 2) := by
    ext x
    rw [mem_dilationUnion_zero hN, Finset.mem_filter, pierceData_add_two_eq_image hj]
    simp only [Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hmod⟩
      rw [tupleMod_pierceBand2DataElem hj ha, Int.modEq_zero_iff_dvd,
        Int.natCast_dvd_natCast] at hmod
      have ha_icc := Finset.mem_Icc.mp ha
      have haN : a ∣ N := Nat.dvd_factorial (by omega) ha_icc.2
      have hnsmul : a • x = 0 := by
        rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have : a * (N / a) ∣ a * x.val := Nat.mul_dvd_mul_left a hmod
        rwa [Nat.mul_div_cancel' haN] at this
      exact (Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero hnsmul)).trans ha_icc.2
    · intro hord
      have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
      let a := max 2 (addOrderOf x)
      have ha : a ∈ Finset.Icc 2 (j + 2) :=
        Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) hord⟩
      refine ⟨pierceBand2DataElem j a, ⟨a, ha, rfl⟩, ?_⟩
      rw [tupleMod_pierceBand2DataElem hj ha, Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
      have ha_icc := Finset.mem_Icc.mp ha
      have haN : a ∣ N := Nat.dvd_factorial (by omega) ha_icc.2
      have ha_dvd : addOrderOf x ∣ a := by
        dsimp [a]
        by_cases h1 : addOrderOf x ≤ 1
        · rw [show addOrderOf x = 1 by omega]; exact one_dvd _
        · rw [max_eq_right (by omega)]
      have hnsmul : a • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp ha_dvd
      rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff] at hnsmul
      have : a * (N / a) ∣ a * x.val := by rwa [Nat.mul_div_cancel' haN]
      exact (Nat.mul_dvd_mul_iff_left (by omega)).mp this
  have hcount : (dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 0).card =
      ∑ r ∈ Finset.Icc 1 (j + 2), Nat.totient r := by
    rw [hU_eq, Finset.card_eq_sum_card_fiberwise (f := addOrderOf) (t := Finset.Icc 1 (j + 2))
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x),
        (Finset.mem_filter.mp hx).2⟩)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_icc := Finset.mem_Icc.mp hr
    have hfilt : (Finset.univ.filter (fun x : ZMod N ↦ addOrderOf x ≤ j + 2)).filter
        (fun x ↦ addOrderOf x = r) = Finset.univ.filter (fun x : ZMod N ↦ addOrderOf x = r) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr_icc.2, h⟩⟩
    rw [hfilt, card_filter_addOrderOf_zmod hN (by omega) (Nat.dvd_factorial (by omega) hr_icc.2)]
  rw [hcount, Nat.cast_sum]

/-- Exact formula for $\beta_P(j, j + 2)$ when $j \ge 2$. -/
theorem pierceBeta_add_two {j : ℕ} (hj : 2 ≤ j) :
    pierceBeta j (j + 2) =
      (((j + 2 : ℝ) * ((j + 2 : ℝ) + 1) / 2) - 2) / ((j + 2).factorial : ℝ) := by
  rw [pierceBeta_def, pierceLocalDensity_def, pierceResidueUnion_eq_dilationUnion]
  have hM := pierceModulus_add_two hj
  have hcard :
      (dilationUnion (pierceModulus j (j + 2)) (pierceData j (j + 2)) tupleMod pierceCoeff 1).card =
        (dilationUnion (j + 2).factorial (pierceData j (j + 2)) tupleMod pierceCoeff 1).card :=
    congrArg (fun M ↦ (dilationUnion M (pierceData j (j + 2)) tupleMod pierceCoeff 1).card) hM
  rw [hcard, hM]
  set N := (j + 2).factorial
  have hN : 0 < N := Nat.factorial_pos (j + 2)
  have : NeZero N := ⟨hN.ne'⟩
  let C : ℕ → Finset (ZMod N) := fun a ↦
    Finset.univ.filter (fun x : ZMod N ↦
      (x.val : ℤ) ≡ coeffA (pierceBand2Tuple (j + 2) a) 1 [ZMOD ((N / a : ℕ) : ℤ)])
  have hU_eq : dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 1 =
      (Finset.Icc 2 (j + 2)).biUnion C := by
    ext x
    rw [mem_dilationUnion_one hN (fun d hd ↦ hM ▸ tupleMod_dvd_pierceModulus hd),
      pierceData_add_two_eq_image hj, Finset.mem_biUnion]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, C]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hmod⟩
      refine ⟨a, ha, ?_⟩
      rwa [tupleMod_pierceBand2DataElem hj ha, pierceCoeff_def, pierceBand2DataElem_def] at hmod
    · rintro ⟨a, ha, hmod⟩
      refine ⟨pierceBand2DataElem j a, ⟨a, ha, rfl⟩, ?_⟩
      rwa [tupleMod_pierceBand2DataElem hj ha, pierceCoeff_def, pierceBand2DataElem_def]
  have hCa : ∀ a ∈ Finset.Icc 2 (j + 2), (C a).card = a := fun a ha ↦ by
    have ha_icc := Finset.mem_Icc.mp ha
    have haN : a ∣ N := Nat.dvd_factorial (by omega) ha_icc.2
    have hfilt : C a = Finset.univ.filter (fun x : ZMod N ↦
        ∀ d ∈ ({a} : Finset ℕ),
          (x.val : ℤ) ≡ coeffA (pierceBand2Tuple (j + 2) d) 1 [ZMOD ((N / d : ℕ) : ℤ)]) := by
      ext x; simp [C]
    rw [hfilt, card_inter_residueClass_eq_of_pairwise (fun d ↦ N / d)
      (fun d hd ↦ by
        rw [Finset.mem_singleton.mp hd]; exact Nat.div_dvd_of_dvd haN)
      (fun d ↦ coeffA (pierceBand2Tuple (j + 2) d) 1)
      (fun d₁ hd₁ d₂ hd₂ ↦ by rw [Finset.mem_singleton.mp hd₁, Finset.mem_singleton.mp hd₂])]
    simp only [Finset.lcm_singleton, normalize_eq, Nat.div_div_self haN hN.ne']
  have hC23 : (C 2 ∩ C 3).card = 1 := by
    have hfilt : C 2 ∩ C 3 = Finset.univ.filter (fun x : ZMod N ↦
        ∀ d ∈ ({2, 3} : Finset ℕ),
          (x.val : ℤ) ≡ coeffA (pierceBand2Tuple (j + 2) d) 1 [ZMOD ((N / d : ℕ) : ℤ)]) := by
      ext x; simp [C]
    rw [hfilt, card_inter_residueClass_eq_of_pairwise (fun d ↦ N / d)
      (fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Nat.div_dvd_of_dvd (show 2 ∣ (j + 2).factorial from
            Nat.dvd_factorial (by omega) (by omega))
        · rw [Finset.mem_singleton.mp hd]
          exact Nat.div_dvd_of_dvd (show 3 ∣ (j + 2).factorial from
            Nat.dvd_factorial (by omega) (by omega)))
      (fun d ↦ coeffA (pierceBand2Tuple (j + 2) d) 1)
      (fun d₁ hd₁ d₂ hd₂ ↦ by
        have h23 : pierceBand2Tuple (j + 2) 2 = pierceBand2Tuple (j + 2) 3 := by
          simp [pierceBand2Tuple_def]
        rcases Finset.mem_insert.mp hd₁ with rfl | hd₁ <;>
          rcases Finset.mem_insert.mp hd₂ with rfl | hd₂ <;>
          simp_all)]
    have h6 : 6 ∣ N :=
      (show 6 = Nat.factorial 3 by decide) ▸ Nat.factorial_dvd_factorial (by omega)
    obtain ⟨k, hk⟩ := h6
    have hlcm : ({2, 3} : Finset ℕ).lcm (fun d ↦ N / d) = N := by
      rw [Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, _root_.lcm_eq_nat_lcm, hk,
        show 6 * k / 2 = 3 * k by omega, show 6 * k / 3 = 2 * k by omega,
        Nat.lcm_mul_right, show Nat.lcm 3 2 = 6 by decide]
    rw [hlcm, Nat.div_self hN]
  have hdisj : ∀ a ∈ Finset.Icc 2 (j + 2), ∀ b ∈ Finset.Icc 2 (j + 2),
      a < b → ¬ (a = 2 ∧ b = 3) → Disjoint (C a) (C b) := fun a ha b hb hab hnot ↦ by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    have hcompat := (exists_forall_mem_modEq_iff_pairwise_gcd ({a, b} : Finset ℕ) (fun d ↦ N / d)
      (fun d ↦ coeffA (pierceBand2Tuple (j + 2) d) 1)).mp ⟨(x.val : ℤ), fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hxa
        · rw [Finset.mem_singleton.mp hd]; exact hxb⟩
    have hmod := hcompat a (by simp) b (by simp)
    rw [Int.modEq_iff_dvd] at hmod
    have hdvd : (Nat.gcd (N / a) (N / b) : ℤ) ∣
        coeffA (pierceBand2Tuple (j + 2) a) 1 - coeffA (pierceBand2Tuple (j + 2) b) 1 := by
      simpa using dvd_neg.mpr hmod
    exact hnot ((pierce_crt_incompatibility (Finset.mem_Icc.mp ha).1 hab
      (Finset.mem_Icc.mp hb).2).mp hdvd)
  have hsplit : Finset.Icc 2 (j + 2) = {2, 3} ∪ Finset.Icc 4 (j + 2) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj_tail : Disjoint (C 2 ∪ C 3) ((Finset.Icc 4 (j + 2)).biUnion C) := by
    rw [Finset.disjoint_biUnion_right]
    intro b hb
    rw [Finset.disjoint_union_left]
    have hb_icc := Finset.mem_Icc.mp hb
    exact ⟨hdisj 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) b
        (Finset.mem_Icc.mpr ⟨by omega, hb_icc.2⟩) (by omega) (by omega),
      hdisj 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) b
        (Finset.mem_Icc.mpr ⟨by omega, hb_icc.2⟩) (by omega) (by omega)⟩
  have hpw_tail : (Finset.Icc 4 (j + 2) : Set ℕ).PairwiseDisjoint C := by
    intro a ha b hb hne
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hdisj a (Finset.mem_Icc.mpr ⟨by omega, ha'.2⟩) b
        (Finset.mem_Icc.mpr ⟨by omega, hb'.2⟩) hab (by omega)
    · exact (hdisj b (Finset.mem_Icc.mpr ⟨by omega, hb'.2⟩) a
        (Finset.mem_Icc.mpr ⟨by omega, ha'.2⟩) hba (by omega)).symm
  have hcard_union : (dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 1).card + 1 =
      ∑ a ∈ Finset.Icc 2 (j + 2), a := by
    rw [hU_eq, hsplit, Finset.union_biUnion,
      show ({2, 3} : Finset ℕ).biUnion C = C 2 ∪ C 3 by simp,
      Finset.card_union_of_disjoint hdisj_tail, Finset.card_biUnion hpw_tail,
      add_assoc, add_comm ((Finset.Icc 4 (j + 2)).sum _), ← add_assoc, ← hC23,
      Finset.card_union_add_card_inter,
      hCa 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      hCa 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Finset.sum_union (by
        rw [Finset.disjoint_left]; intro a ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        have := (Finset.mem_Icc.mp hb).1; omega),
      Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)]
    congr 1
    exact Finset.sum_congr rfl fun a ha ↦
      hCa a (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ha).1; omega,
        (Finset.mem_Icc.mp ha).2⟩)
  have hsum_Icc : ∀ n : ℕ, 1 ≤ n →
      (∑ a ∈ Finset.Icc 1 n, (a : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      push_cast; ring
  have hsum_2 : (∑ a ∈ Finset.Icc 2 (j + 2), (a : ℝ)) =
      ((j + 2 : ℝ) * ((j + 2 : ℝ) + 1) / 2) - 1 := by
    have h1 := hsum_Icc (j + 2) (by omega)
    rw [show Finset.Icc 1 (j + 2) = insert 1 (Finset.Icc 2 (j + 2)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)] at h1
    push_cast at h1 ⊢
    linarith
  have hcard_R : ((dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 1).card : ℝ) =
      ((j + 2 : ℝ) * ((j + 2 : ℝ) + 1) / 2) - 2 := by
    have hcast : ((dilationUnion N (pierceData j (j + 2)) tupleMod pierceCoeff 1).card : ℝ) + 1 =
        ∑ a ∈ Finset.Icc 2 (j + 2), (a : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hcard_union
    linarith
  rw [hcard_R]

/-- Quantitative separation $\beta_P(j, j + 2) - \alpha_P(j, j + 2) \ge (j - 1) / (j + 2)!$
for every $j \ge 2$. -/
theorem pierceBeta_sub_pierceAlpha_add_two_ge {j : ℕ} (hj : 2 ≤ j) :
    ((j : ℝ) - 1) / ((j + 2).factorial : ℝ) ≤ pierceBeta j (j + 2) - pierceAlpha j (j + 2) := by
  rw [pierceBeta_add_two hj, pierceAlpha_add_two hj, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hphi_le : (∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) ≤
      1 + ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
    rw [show Finset.Icc 1 (j + 2) = insert 1 (Finset.Icc 2 (j + 2)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.totient_one, Nat.cast_one]
    gcongr
    have hle : ∑ r ∈ Finset.Icc 2 (j + 2), (Nat.totient r : ℝ) ≤
        ∑ r ∈ Finset.Icc 2 (j + 2), ((r : ℝ) - 1) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr2 : 1 < r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hlt : Nat.totient r ≤ r - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt r hr2)
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hlt
    have hsum : ∀ n : ℕ, 1 ≤ n →
        (∑ r ∈ Finset.Icc 2 (n + 1), ((r : ℝ) - 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ih =>
        rw [show Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
        push_cast; ring
    refine hle.trans_eq ?_
    have h1 := hsum (j + 1) (by omega)
    rw [show j + 1 + 1 = j + 2 by omega] at h1
    rw [h1]
    push_cast; ring
  linarith

/-- Nonexistence separation for Pierce local densities: for every $j \ge 2$,
$\beta_P(j, j + 2) - \alpha_P(j, j + 2) \ge (j - 1) / (j + 2)!$ and
$\beta_P(j, t) \ge \alpha_P(j, t)$ for all $t \ge j + 1$. -/
theorem prop_limit_nonexistence_pierce {j : ℕ} (hj : 2 ≤ j) :
    ((j : ℝ) - 1) / ((j + 2).factorial : ℝ) ≤ pierceBeta j (j + 2) - pierceAlpha j (j + 2) ∧
      ∀ t : ℕ, j + 1 ≤ t → pierceAlpha j t ≤ pierceBeta j t :=
  ⟨pierceBeta_sub_pierceAlpha_add_two_ge hj, fun t _ ↦ pierceAlpha_le_pierceBeta j t⟩

/-! ### 3. Improved lower bound for $\liminf_{n \to \infty} s_j(n)/n$ -/

/-- For $j \ge 1$, the first active Pierce local density satisfies
$\alpha_P(j, j + 1) = 1 / (j + 1)!$. -/
theorem pierceAlpha_add_one {j : ℕ} (hj : 1 ≤ j) :
    pierceAlpha j (j + 1) = 1 / ((j + 1).factorial : ℝ) := by
  rw [pierceAlpha_eq_inclusion_exclusion, pierceData_succ_eq_singleton hj]
  set d : ℕ × List ℕ := (2, List.range' 3 (j - 1))
  have hfilt : ({d} : Finset (ℕ × List ℕ)).powerset.filter Finset.Nonempty = {{d}} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact absurd hne Finset.not_nonempty_empty
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.singleton_nonempty d⟩
  rw [hfilt, Finset.sum_singleton, Finset.card_singleton, Finset.lcm_singleton,
    tupleMod_range'_two hj]
  norm_num

/-- Improved totient lower bound for $\liminf_{n \to \infty} s_j(n)/n$ when $j \ge 2$. -/
theorem liminf_pierceCard_div_ge_totient {j : ℕ} (hj : 2 ≤ j) :
    (1 + ∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) / ((j + 3).factorial : ℝ) ≤
      Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop := by
  rw [liminf_pierceCard_div_eq (by omega), pierceLiminfSeries_eq_summation_by_parts j]
  have hnonneg : ∀ t : ℕ, 0 ≤
      if j + 2 ≤ t then (pierceAlpha j t - pierceAlpha j (t - 1)) / ((t : ℝ) + 1) else 0 :=
    fun t ↦ by
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr (pierceAlpha_mono (Nat.sub_le t 1))) (by positivity)
      · exact le_rfl
  have hterm := (summable_pierceAlpha_diff_term j).le_tsum (j + 2) (fun t _ ↦ hnonneg t)
  simp only [le_refl, ↓reduceIte, show j + 2 - 1 = j + 1 by omega] at hterm
  have hge : pierceAlpha j (j + 1) / ((j : ℝ) + 2) +
      (pierceAlpha j (j + 2) - pierceAlpha j (j + 1)) / (((j + 2 : ℕ) : ℝ) + 1) ≤
      pierceAlpha j (j + 1) / ((j : ℝ) + 2) +
        ∑' t : ℕ, if j + 2 ≤ t then (pierceAlpha j t - pierceAlpha j (t - 1)) / ((t : ℝ) + 1)
          else 0 := add_le_add le_rfl hterm
  refine le_trans ?_ hge
  rw [pierceAlpha_add_one (by omega), pierceAlpha_add_two hj]
  have hfac2 : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (j + 1)]; push_cast; ring
  have hfac3 : ((j + 3).factorial : ℝ) = ((j : ℝ) + 3) * ((j + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (j + 2)]; push_cast; ring
  have h1 : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
  rw [hfac3, hfac2]
  push_cast
  field_simp
  ring_nf
  exact le_rfl

/-- Strict comparison $1 / (j + 2)! < (1 + \sum_{r = 1}^{j + 2} \varphi(r)) / (j + 3)!$
for every $j \ge 2$. -/
theorem inv_factorial_lt_totient_bound {j : ℕ} (hj : 2 ≤ j) :
    1 / ((j + 2).factorial : ℝ) <
      (1 + ∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) / ((j + 3).factorial : ℝ) := by
  have hfac3 : ((j + 3).factorial : ℝ) = ((j : ℝ) + 3) * ((j + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (j + 2)]; push_cast; ring
  have hpos2 : (0 : ℝ) < ((j + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos3 : (0 : ℝ) < ((j + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_lt_div_iff₀ hpos2 hpos3, one_mul, hfac3]
  have h3mem : 3 ∈ Finset.Icc 1 (j + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_ge : (j + 3 : ℕ) ≤ ∑ r ∈ Finset.Icc 1 (j + 2), Nat.totient r := by
    rw [← Finset.add_sum_erase _ _ h3mem]
    have hphi3 : Nat.totient 3 = 2 := by decide
    have herase : ((Finset.Icc 1 (j + 2)).erase 3).card ≤
        ∑ r ∈ (Finset.Icc 1 (j + 2)).erase 3, Nat.totient r := by
      simpa using Finset.card_nsmul_le_sum ((Finset.Icc 1 (j + 2)).erase 3) Nat.totient 1
        (fun r hr ↦ Nat.totient_pos.mpr (by
          have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1; omega))
    rw [Finset.card_erase_of_mem h3mem, Nat.card_Icc] at herase
    omega
  have hsum_R : (j : ℝ) + 3 ≤ ∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ) := by
    exact_mod_cast hsum_ge
  nlinarith

/-- Improved lower bound for $\liminf_{n \to \infty} s_j(n)/n$ when $j \ge 2$. -/
theorem lemma_improved_lower_bound_pierce_liminf {j : ℕ} (hj : 2 ≤ j) :
    1 / ((j + 2).factorial : ℝ) <
      (1 + ∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) / ((j + 3).factorial : ℝ) ∧
    (1 + ∑ r ∈ Finset.Icc 1 (j + 2), (Nat.totient r : ℝ)) / ((j + 3).factorial : ℝ) ≤
      Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop :=
  ⟨inv_factorial_lt_totient_bound hj, liminf_pierceCard_div_ge_totient hj⟩

/-! ### 4. Exponential upper bound for $\limsup_{n \to \infty} s_j(n)/n$ -/

/-- Union bound $\beta_P(j, t) \le \sum_{d \in \mathcal{D}_P(j, t)} 1 / m(d)$. -/
theorem pierceBeta_le_sum_inv_tupleMod (j t : ℕ) :
    pierceBeta j t ≤ ∑ d ∈ pierceData j t, (1 : ℝ) / (tupleMod d : ℝ) := by
  rw [pierceBeta_def, pierceLocalDensity_def, pierceResidueUnion_eq_dilationUnion]
  set M := pierceModulus j t
  have hM : 0 < M := pierceModulus_pos j t
  have : NeZero M := ⟨hM.ne'⟩
  let S : ℕ × List ℕ → Finset (ZMod M) := fun d ↦
    Finset.univ.filter (fun x : ZMod M ↦ (x.val : ℤ) ≡ pierceCoeff d [ZMOD tupleMod d])
  have hU : dilationUnion M (pierceData j t) tupleMod pierceCoeff 1 =
      (pierceData j t).biUnion S := by
    ext x
    rw [mem_dilationUnion_one hM (fun _ hd ↦ tupleMod_dvd_pierceModulus hd), Finset.mem_biUnion]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
  have hcard_le : (dilationUnion M (pierceData j t) tupleMod pierceCoeff 1).card ≤
      ∑ d ∈ pierceData j t, (S d).card := hU ▸ Finset.card_biUnion_le
  have hSd : ∀ d ∈ pierceData j t, (S d).card = M / tupleMod d := fun d hd ↦ by
    have hfilt : S d = Finset.univ.filter (fun x : ZMod M ↦
        ∀ e ∈ ({d} : Finset (ℕ × List ℕ)), (x.val : ℤ) ≡ pierceCoeff e [ZMOD tupleMod e]) := by
      ext x; simp [S]
    rw [hfilt, card_inter_residueClass_eq_of_pairwise tupleMod
      (fun e he ↦ Finset.mem_singleton.mp he ▸ tupleMod_dvd_pierceModulus hd) pierceCoeff
      (fun e₁ he₁ e₂ he₂ ↦ by rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂])]
    simp
  calc ((dilationUnion M (pierceData j t) tupleMod pierceCoeff 1).card : ℝ) / (M : ℝ)
      ≤ ((∑ d ∈ pierceData j t, (S d).card : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg M)
    _ = ∑ d ∈ pierceData j t, ((S d).card : ℝ) / (M : ℝ) := by rw [Nat.cast_sum, Finset.sum_div]
    _ = ∑ d ∈ pierceData j t, (1 : ℝ) / (tupleMod d : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hSd d hd]
        have hdM : tupleMod d ∣ M := tupleMod_dvd_pierceModulus hd
        have hdpos : (0 : ℝ) < (tupleMod d : ℝ) :=
          Nat.cast_pos.mpr (tupleMod_pos_of_mem_pierceData hd)
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        rw [div_eq_div_iff hMpos.ne' hdpos.ne', one_mul, ← Nat.cast_mul, mul_comm,
          Nat.mul_div_cancel' hdM]

private lemma strictMono_eq_of_comp_perm {m : ℕ} {f₁ f₂ : Fin m → ℕ}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    {σ₁ σ₂ : Equiv.Perm (Fin m)} (heq : f₁ ∘ σ₁ = f₂ ∘ σ₂) :
    f₁ = f₂ ∧ σ₁ = σ₂ := by
  have hmem : ∀ x, x ∈ List.ofFn f₁ ↔ x ∈ List.ofFn f₂ := fun x ↦ by
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨σ₂ (σ₁.symm i), ?_⟩
      have h := congrFun heq (σ₁.symm i)
      simpa using h.symm
    · rintro ⟨i, rfl⟩
      refine ⟨σ₁ (σ₂.symm i), ?_⟩
      have h := congrFun heq (σ₂.symm i)
      simpa using h
  have hchain₁ : List.IsChain (· < ·) (List.ofFn f₁) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hf₁ (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  have hchain₂ : List.IsChain (· < ·) (List.ofFn f₂) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hf₂ (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  have hlist : List.ofFn f₁ = List.ofFn f₂ := list_eq_of_isChain_lt_of_mem_iff hchain₁ hchain₂ hmem
  have hf : f₁ = f₂ := List.ofFn_injective hlist
  subst hf
  refine ⟨rfl, Equiv.ext fun i ↦ hf₁.injective (congrFun heq i)⟩

/-- Ordered-to-unordered sum bound for $\sum_{d \in \mathcal{D}_P(j, t)} 1 / m(d)$. -/
theorem sum_inv_tupleMod_le_harmonic_pow {j : ℕ} (hj : 1 ≤ j) (t : ℕ) :
    ∑ d ∈ pierceData j t, (1 : ℝ) / (tupleMod d : ℝ) ≤
      (1 / ((j - 1).factorial : ℝ)) * (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ j := by
  classical
  let m := j - 1
  let B := Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 t)
  let S := B.filter (fun f : Fin m → ℕ ↦ StrictMono f)
  let P := (Finset.Icc 1 t).filter Nat.Prime
  have hS_bound : ((m.factorial : ℕ) : ℝ) *
      ∑ f ∈ S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ m := by
    let φ : (Fin m → ℕ) × Equiv.Perm (Fin m) → (Fin m → ℕ) := fun p ↦ p.1 ∘ p.2
    have hinj :
        Set.InjOn φ ↑(S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨hf, hσ⟩ := strictMono_eq_of_comp_perm hp₁.1.2 hp₂.1.2 heq
      exact Prod.ext hf hσ
    have hsub : (S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).image φ ⊆ B := by
      intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨⟨f, σ⟩, hmem, rfl⟩ := hg
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hmem
      exact Fintype.mem_piFinset.mpr fun i ↦ hmem.1.1 (σ i)
    have hsum_img :
        ∑ g ∈ (S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).image φ,
            ∏ i : Fin m, (1 : ℝ) / (g i : ℝ) =
          ((m.factorial : ℕ) : ℝ) * ∑ f ∈ S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) := by
      rw [Finset.sum_image hinj, Finset.sum_product]
      have hinner : ∀ f ∈ S,
          ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (1 : ℝ) / ((φ (f, σ)) i : ℝ) =
            ((m.factorial : ℕ) : ℝ) * ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) := fun f _ ↦ by
        have hconst : ∀ σ : Equiv.Perm (Fin m),
            ∏ i : Fin m, (1 : ℝ) / ((f (σ i) : ℕ) : ℝ) =
              ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) := fun σ ↦
          Equiv.prod_comp σ (fun i : Fin m ↦ (1 : ℝ) / (f i : ℝ))
        simp_rw [φ, Function.comp_apply, hconst, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hB_pow : ∑ g ∈ B, ∏ i : Fin m, (1 : ℝ) / (g i : ℝ) =
        (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ m := by
      have := (Finset.prod_univ_sum (t := fun _ : Fin m ↦ Finset.Icc 1 t)
        (f := fun _ k ↦ (1 : ℝ) / (k : ℝ))).symm
      simpa [B, Finset.prod_const, Fintype.card_fin] using this
    rw [← hsum_img, ← hB_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦
      Finset.prod_nonneg fun i _ ↦ by positivity
  let ψ : ℕ × List ℕ → ℕ × (Fin m → ℕ) :=
    fun d ↦ (d.1, fun i : Fin m ↦ d.2.getD i.1 0)
  have hψ_inj : Set.InjOn ψ (pierceData j t : Set _) := by
    intro ⟨p₁, qs₁⟩ h₁ ⟨p₂, qs₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_pierceData_iff hj] at h₁ h₂
    have hlen₁ : qs₁.length = j - 1 := h₁.2.1
    have hlen₂ : qs₂.length = j - 1 := h₂.2.1
    have hp : p₁ = p₂ := congrArg Prod.fst heq
    have hfun : (fun i : Fin m ↦ qs₁.getD i.1 0) = (fun i : Fin m ↦ qs₂.getD i.1 0) :=
      congrArg Prod.snd heq
    have hqs : qs₁ = qs₂ := List.ext_getElem (hlen₁.trans hlen₂.symm) fun k hk₁ hk₂ ↦ by
      have h := congrFun hfun ⟨k, by omega⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
        List.getElem?_eq_getElem hk₂, Option.getD_some] at h
      exact h
    exact Prod.ext hp hqs
  have hψ_sub : (pierceData j t).image ψ ⊆ P ×ˢ S := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨⟨p, qs⟩, hd, rfl⟩ := hy
    rw [mem_pierceData_iff hj] at hd
    obtain ⟨hp, hlen, hchain, hle⟩ := hd
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Fintype.mem_piFinset]
    dsimp only [ψ]
    refine ⟨⟨⟨hp.pos, hle p (by simp)⟩, hp⟩, fun i ↦ ?_, ?_⟩
    · have hi : i.1 < qs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Finset.mem_Icc]
      have hmem : qs[i.1]'hi ∈ p :: qs := List.mem_cons_of_mem p (List.getElem_mem hi)
      have hlt := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).1 _
        (List.getElem_mem hi)
      exact ⟨by omega, hle _ hmem⟩
    · intro i₁ i₂ hlt
      have hi₁ : i₁.1 < qs.length := by omega
      have hi₂ : i₂.1 < qs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
      have hpw := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).2
      exact List.pairwise_iff_getElem.mp hpw i₁.1 i₂.1 hi₁ hi₂ hlt
  have hterm_eq : ∀ d ∈ pierceData j t,
      (1 : ℝ) / (tupleMod d : ℝ) =
        ((1 : ℝ) / ((ψ d).1 : ℝ)) * ∏ i : Fin m, (1 : ℝ) / (((ψ d).2 i : ℕ) : ℝ) := by
    rintro ⟨p, qs⟩ hd
    rw [mem_pierceData_iff hj] at hd
    have hprod_qs : (qs.prod : ℝ) = ∏ i : Fin m, ((qs.getD i.1 0 : ℕ) : ℝ) := by
      have hlist : qs = List.ofFn (fun i : Fin m ↦ qs.getD i.1 0) := by
        apply List.ext_getElem (by simp [hd.2.1, m])
        intro k hk₁ hk₂
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
          Option.getD_some]
      conv_lhs => rw [hlist]
      rw [List.prod_ofFn, Nat.cast_prod]
    rw [tupleMod_def, Nat.cast_mul, hprod_qs, ← one_div_mul_one_div]
    simp [ψ, one_div, Finset.prod_inv_distrib]
  have hstep1 : ∑ d ∈ pierceData j t, (1 : ℝ) / (tupleMod d : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ f ∈ S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image (f := fun y : ℕ × (Fin m → ℕ) ↦
        ((1 : ℝ) / (y.1 : ℝ)) * ∏ i : Fin m, (1 : ℝ) / ((y.2 i : ℕ) : ℝ)) hψ_inj,
      Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hψ_sub fun y _ _ ↦
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ by positivity)
  have hP_le : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ ∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hS_div : ∑ f ∈ S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ) ≤
      (1 / (m.factorial : ℝ)) * (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ m := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hfac_pos]
    exact hS_bound
  calc ∑ d ∈ pierceData j t, (1 : ℝ) / (tupleMod d : ℝ)
      ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ f ∈ S, ∏ i : Fin m, (1 : ℝ) / (f i : ℝ)) := hstep1
    _ ≤ (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) *
          ((1 / (m.factorial : ℝ)) * (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ m) :=
        mul_le_mul hP_le hS_div
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = (1 / (m.factorial : ℝ)) * (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ j := by
        rw [show j = m + 1 by omega, pow_succ']; ring

/-- Elementary harmonic sum upper bound $\sum_{k = 1}^t 1 / k \le 1 + \log t$ for $t \ge 1$. -/
theorem harmonic_sum_le_one_add_log {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (t : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((t : ℝ) + 1) ≤ Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((t : ℝ) + 1)))
      have hrat : -(1 / ((t : ℝ) + 1)) + 1 = (t : ℝ) / ((t : ℝ) + 1) := by field_simp; ring
      rw [hrat] at hexp
      have hlog := Real.log_le_log (div_pos ht_pos ht1_pos) hexp
      rw [Real.log_div ht_pos.ne' ht1_pos.ne', Real.log_exp] at hlog
      linarith
    push_cast
    linarith

private lemma one_add_log_pow_div_le {j : ℕ} (hj : 2 ≤ j) {t : ℝ}
    (ht1 : 1 ≤ t) (htT : t ≤ Real.exp (((j : ℝ) - 1) / Real.exp 1)) :
    (1 + Real.log t) ^ j / t ≤
      (1 + ((j : ℝ) - 1) / Real.exp 1) ^ j / Real.exp (((j : ℝ) - 1) / Real.exp 1) := by
  set T := Real.exp (((j : ℝ) - 1) / Real.exp 1)
  set X := 1 + ((j : ℝ) - 1) / Real.exp 1
  set x := 1 + Real.log t
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hX_le_j : X ≤ (j : ℝ) := by
    have : ((j : ℝ) - 1) / Real.exp 1 ≤ (j : ℝ) - 1 := div_le_self (by linarith) he1
    dsimp [X]; linarith
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Real.log_nonneg ht1]
  have hxX : x ≤ X := by
    have hlt : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) htT
    rw [Real.log_exp] at hlt
    dsimp [x, X]; linarith
  have hx_pos : 0 < x := by linarith
  have hX_pos : 0 < X := by linarith
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hlog_ge : (X - x) / X ≤ Real.log (X / x) := by
    have hexp := Real.add_one_le_exp (x / X - 1)
    have hsimpl : x / X - 1 + 1 = x / X := by ring
    rw [hsimpl] at hexp
    have hlog := Real.log_le_log (div_pos hx_pos hX_pos) hexp
    rw [Real.log_div hx_pos.ne' hX_pos.ne', Real.log_exp] at hlog
    rw [Real.log_div hX_pos.ne' hx_pos.ne']
    have hrat : (X - x) / X = 1 - x / X := by field_simp
    linarith
  have hmul_log : X - x ≤ (j : ℝ) * Real.log (X / x) := by
    calc X - x = X * ((X - x) / X) := by field_simp
      _ ≤ (j : ℝ) * ((X - x) / X) :=
        mul_le_mul_of_nonneg_right hX_le_j (div_nonneg (by linarith) hX_pos.le)
      _ ≤ (j : ℝ) * Real.log (X / x) := mul_le_mul_of_nonneg_left hlog_ge (by linarith)
  have hexp_le : T / t ≤ (X / x) ^ j := by
    have hTt : T / t = Real.exp (X - x) := by
      have ht_eq : t = Real.exp (x - 1) := by
        dsimp [x]; rw [show 1 + Real.log t - 1 = Real.log t by ring, Real.exp_log ht_pos]
      have hT_eq : T = Real.exp (X - 1) := by
        dsimp [T, X]; congr 1; ring
      rw [ht_eq, hT_eq, ← Real.exp_sub]; congr 1; ring
    rw [hTt]
    calc Real.exp (X - x) ≤ Real.exp ((j : ℝ) * Real.log (X / x)) := Real.exp_le_exp.mpr hmul_log
      _ = (Real.exp (Real.log (X / x))) ^ j := Real.exp_nat_mul _ j
      _ = (X / x) ^ j := by rw [Real.exp_log (div_pos hX_pos hx_pos)]
  rw [div_pow, div_le_div_iff₀ ht_pos (pow_pos hx_pos j)] at hexp_le
  rw [div_le_div_iff₀ ht_pos hT_pos]
  linarith

private lemma hasSum_tail_pierce_weight (M : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((((k + M : ℕ) : ℝ) + 1) * (((k + M : ℕ) : ℝ) + 2)))
      (1 / ((M : ℝ) + 1)) := by
  have htele : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
  have hsum_one : HasSum (fun t : ℕ ↦ (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ by positivity)]
    simp_rw [htele]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hshift := (hasSum_nat_add_iff' M).mpr hsum_one
  rw [htele M] at hshift
  simpa using hshift

private lemma factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    calc (m : ℝ) ^ m / (m.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      _ ≤ Real.exp (m : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hterm
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
  linarith

/-- Exponential upper bound for $\limsup_{n \to \infty} s_j(n)/n$ with an absolute constant $C$
independent of $j \ge 2$. -/
theorem limsup_pierceCard_div_le_exp :
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
        Real.exp (-(j : ℝ) / Real.exp 1 + C * Real.log (j : ℝ)) := by
  let A : ℝ := Real.exp (1 / Real.exp 1) * (Real.exp (Real.exp 1) + 1)
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.exp (1 / Real.exp 1) :=
      Real.one_le_exp (div_nonneg zero_le_one (Real.exp_pos 1).le)
    have h2 : 1 ≤ Real.exp (Real.exp 1) + 1 := by linarith [Real.exp_pos (Real.exp 1)]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hApos : 0 < A := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log A / Real.log 2 + 2, fun j hj ↦ ?_⟩
  rw [limsup_pierceCard_div_eq (by omega)]
  set T : ℝ := Real.exp (((j : ℝ) - 1) / Real.exp 1)
  set X : ℝ := 1 + ((j : ℝ) - 1) / Real.exp 1
  set N : ℕ := Nat.floor T
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    linarith [div_nonneg (show (0 : ℝ) ≤ (j : ℝ) - 1 by linarith) (Real.exp_pos 1).le]
  have hT_ge1 : 1 ≤ T := Real.one_le_exp (div_nonneg (by linarith) (Real.exp_pos 1).le)
  have hT_pos : 0 < T := by linarith
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by simpa using hT_ge1)
  have hN_le_T : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt_N1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  let f : ℕ → ℝ := fun t ↦
    if j + 1 ≤ t then pierceBeta j t / (((t : ℝ) + 1) * ((t : ℝ) + 2)) else 0
  have hsplit : (∑' t : ℕ, f t) =
      (∑ t ∈ Finset.range (N + 1), f t) + ∑' k : ℕ, f (k + (N + 1)) :=
    ((summable_pierceBeta_term j).sum_add_tsum_nat_add (N + 1)).symm
  have htail : ∑' k : ℕ, f (k + (N + 1)) ≤ 1 / T := by
    have hhs := hasSum_tail_pierce_weight (N + 1)
    have hle_tail : ∑' k : ℕ, f (k + (N + 1)) ≤
        ∑' k : ℕ, (1 : ℝ) / ((((k + (N + 1) : ℕ) : ℝ) + 1) * (((k + (N + 1) : ℕ) : ℝ) + 2)) := by
      refine ((summable_nat_add_iff (N + 1)).mpr (summable_pierceBeta_term j)).tsum_le_tsum
        (fun k ↦ ?_) hhs.summable
      dsimp only [f]
      split_ifs
      · exact div_le_div_of_nonneg_right (pierceBeta_le_one j _) (by positivity)
      · positivity
    rw [hhs.tsum_eq] at hle_tail
    refine hle_tail.trans ?_
    refine one_div_le_one_div_of_le hT_pos ?_
    push_cast; linarith
  have hinit : ∑ t ∈ Finset.range (N + 1), f t ≤
      X ^ (j + 1) / (T * ((j - 1).factorial : ℝ)) := by
    have hrange_eq : ∑ t ∈ Finset.range (N + 1), f t = ∑ t ∈ Finset.Icc 1 N, f t := by
      rw [Finset.sum_range_succ']
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro t ht; rw [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hrange_eq]
    have hterm_le : ∀ t ∈ Finset.Icc 1 N,
        f t ≤ (X ^ j / (T * ((j - 1).factorial : ℝ))) * ((1 : ℝ) / (t : ℝ)) := fun t ht ↦ by
      have ht_icc := Finset.mem_Icc.mp ht
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_icc.1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
      have htT : (t : ℝ) ≤ T := (Nat.cast_le.mpr ht_icc.2).trans hN_le_T
      have hf_le : f t ≤ pierceBeta j t / ((t : ℝ) * (t : ℝ)) := by
        dsimp only [f]
        split_ifs
        · refine div_le_div_of_nonneg_left (pierceBeta_nonneg j t) (by positivity) ?_
          nlinarith
        · exact div_nonneg (pierceBeta_nonneg j t) (by positivity)
      have hbeta : pierceBeta j t ≤ (1 + Real.log (t : ℝ)) ^ j / ((j - 1).factorial : ℝ) := by
        have h1 := (pierceBeta_le_sum_inv_tupleMod j t).trans
          (sum_inv_tupleMod_le_harmonic_pow (by omega) t)
        have h2 := harmonic_sum_le_one_add_log ht_icc.1
        have h3 : (∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / (k : ℝ)) ^ j ≤ (1 + Real.log (t : ℝ)) ^ j :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h2 j
        calc pierceBeta j t
            ≤ (1 / ((j - 1).factorial : ℝ)) * (1 + Real.log (t : ℝ)) ^ j :=
              h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = (1 + Real.log (t : ℝ)) ^ j / ((j - 1).factorial : ℝ) := by ring
      have hmono := one_add_log_pow_div_le hj ht1 htT
      calc f t ≤ pierceBeta j t / ((t : ℝ) * (t : ℝ)) := hf_le
        _ ≤ ((1 + Real.log (t : ℝ)) ^ j / ((j - 1).factorial : ℝ)) / ((t : ℝ) * (t : ℝ)) :=
            div_le_div_of_nonneg_right hbeta (by positivity)
        _ = ((1 + Real.log (t : ℝ)) ^ j / (t : ℝ)) *
              ((1 : ℝ) / (((j - 1).factorial : ℝ) * (t : ℝ))) := by ring
        _ ≤ (X ^ j / T) * ((1 : ℝ) / (((j - 1).factorial : ℝ) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hmono (by positivity)
        _ = (X ^ j / (T * ((j - 1).factorial : ℝ))) * ((1 : ℝ) / (t : ℝ)) := by ring
    calc ∑ t ∈ Finset.Icc 1 N, f t
        ≤ ∑ t ∈ Finset.Icc 1 N, (X ^ j / (T * ((j - 1).factorial : ℝ))) * ((1 : ℝ) / (t : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (X ^ j / (T * ((j - 1).factorial : ℝ))) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (X ^ j / (T * ((j - 1).factorial : ℝ))) * X := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ)
              ≤ 1 + Real.log (N : ℝ) := harmonic_sum_le_one_add_log hN_ge1
            _ ≤ 1 + Real.log T := by gcongr
            _ = X := by dsimp [T, X]; rw [Real.log_exp]
      _ = X ^ (j + 1) / (T * ((j - 1).factorial : ℝ)) := by rw [pow_succ]; ring
  have hX_le_j : X ≤ (j : ℝ) := by
    have : ((j : ℝ) - 1) / Real.exp 1 ≤ (j : ℝ) - 1 := div_le_self (by linarith) he1
    dsimp [X]; linarith
  have hX_pow : X ^ (j - 1) / ((j - 1).factorial : ℝ) ≤ Real.exp (Real.exp 1) := by
    set m := j - 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac := factorial_ge_div_exp_pow m
    have hX_eq : X = ((m : ℝ) / Real.exp 1) * (1 + Real.exp 1 / (m : ℝ)) := by
      have hm_cast : (m : ℝ) = (j : ℝ) - 1 := by
        dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp [X]; rw [← hm_cast]; field_simp; ring
    have hden_pos : 0 < ((m : ℝ) / Real.exp 1) ^ m := pow_pos (div_pos hm_pos (Real.exp_pos 1)) m
    calc X ^ m / (m.factorial : ℝ)
        ≤ X ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
          div_le_div_of_nonneg_left (pow_nonneg hX_nonneg m) hden_pos hfac
      _ = (1 + Real.exp 1 / (m : ℝ)) ^ m := by
          rw [hX_eq, mul_pow, mul_div_cancel_left₀ _ hden_pos.ne']
      _ ≤ (Real.exp (Real.exp 1 / (m : ℝ))) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          linarith [Real.add_one_le_exp (Real.exp 1 / (m : ℝ))]
      _ = Real.exp (Real.exp 1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hinit2 : ∑ t ∈ Finset.range (N + 1), f t ≤
      Real.exp (Real.exp 1) * (j : ℝ) ^ 2 / T := by
    refine hinit.trans ?_
    have hpow_split : X ^ (j + 1) = X ^ (j - 1) * X ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, show X ^ (j - 1) * X ^ 2 / (T * ((j - 1).factorial : ℝ)) =
      (X ^ (j - 1) / ((j - 1).factorial : ℝ)) * X ^ 2 / T by ring]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    exact mul_le_mul hX_pow (pow_le_pow_left₀ hX_nonneg hX_le_j 2) (by positivity)
      (Real.exp_pos _).le
  have htotal : (∑' t : ℕ, f t) ≤ (Real.exp (Real.exp 1) + 1) * (j : ℝ) ^ 2 / T := by
    rw [hsplit]
    have h1j2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hadd := add_le_add hinit2 htail
    refine hadd.trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    nlinarith
  have hinvT : (1 : ℝ) / T = Real.exp (1 / Real.exp 1) * Real.exp (-(j : ℝ) / Real.exp 1) := by
    dsimp [T]
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  have hrewrite : (Real.exp (Real.exp 1) + 1) * (j : ℝ) ^ 2 / T =
      Real.exp (-(j : ℝ) / Real.exp 1) * (A * (j : ℝ) ^ 2) := by
    rw [div_eq_mul_one_div, hinvT]; dsimp [A]; ring
  rw [hrewrite] at htotal
  refine htotal.trans ?_
  have hlogj : Real.log 2 ≤ Real.log (j : ℝ) := Real.log_le_log (by norm_num) hj2
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hAj2 : A * (j : ℝ) ^ 2 ≤ Real.exp ((Real.log A / Real.log 2 + 2) * Real.log (j : ℝ)) := by
    have heq : A * (j : ℝ) ^ 2 = Real.exp (Real.log A + 2 * Real.log (j : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hApos, show (2 : ℝ) * Real.log (j : ℝ) =
        ((2 : ℕ) : ℝ) * Real.log (j : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < (j : ℝ))]
    rw [heq]
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.log A ≤ (Real.log A / Real.log 2) * Real.log (j : ℝ) := by
      calc Real.log A = (Real.log A / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (Real.log A / Real.log 2) * Real.log (j : ℝ) :=
          mul_le_mul_of_nonneg_left hlogj (div_nonneg hlogA_nonneg hlog2_pos.le)
    linarith
  calc Real.exp (-(j : ℝ) / Real.exp 1) * (A * (j : ℝ) ^ 2)
      ≤ Real.exp (-(j : ℝ) / Real.exp 1) *
          Real.exp ((Real.log A / Real.log 2 + 2) * Real.log (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hAj2 (Real.exp_pos _).le
    _ = Real.exp (-(j : ℝ) / Real.exp 1 + (Real.log A / Real.log 2 + 2) * Real.log (j : ℝ)) :=
        (Real.exp_add _ _).symm

/-! ### 5. Quantitative bounds and nonconvergence for $s_j(n)/n$ -/

/-- Lower bound $\Delta_j^P \ge (j - 1) / (j + 4)!$ for every $j \ge 2$. -/
theorem pierceDelta_ge {j : ℕ} (hj : 2 ≤ j) :
    ((j : ℝ) - 1) / ((j + 4).factorial : ℝ) ≤ pierceDelta j := by
  rw [pierceDelta_eq_tsum (by omega)]
  have hnonneg : ∀ t : ℕ, 0 ≤
      if j + 1 ≤ t then (pierceBeta j t - pierceAlpha j t) / (((t : ℝ) + 1) * ((t : ℝ) + 2))
      else 0 := fun t ↦ by
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (pierceAlpha_le_pierceBeta j t)) (by positivity)
    · exact le_rfl
  have hterm := (summable_pierceDelta_term j).le_tsum (j + 2) (fun t _ ↦ hnonneg t)
  simp only [show j + 1 ≤ j + 2 by omega, ↓reduceIte] at hterm
  refine le_trans ?_ hterm
  have hsep := pierceBeta_sub_pierceAlpha_add_two_ge hj
  have hfac : ((j + 4).factorial : ℝ) =
      ((j + 2).factorial : ℝ) * ((((j + 2 : ℕ) : ℝ) + 1) * (((j + 2 : ℕ) : ℝ) + 2)) := by
    rw [Nat.factorial_succ (j + 3), Nat.factorial_succ (j + 2)]; push_cast; ring
  calc ((j : ℝ) - 1) / ((j + 4).factorial : ℝ)
      = (((j : ℝ) - 1) / ((j + 2).factorial : ℝ)) /
          ((((j + 2 : ℕ) : ℝ) + 1) * (((j + 2 : ℕ) : ℝ) + 2)) := by
        rw [hfac, div_div]
    _ ≤ (pierceBeta j (j + 2) - pierceAlpha j (j + 2)) /
          ((((j + 2 : ℕ) : ℝ) + 1) * (((j + 2 : ℕ) : ℝ) + 2)) :=
        div_le_div_of_nonneg_right hsep (by positivity)

/-- For every fixed $j \ge 2$, the limit $\lim_{n \to \infty} s_j(n)/n$ does not exist. -/
theorem not_exists_tendsto_pierceCard_div {j : ℕ} (hj : 2 ≤ j) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop (nhds L) := by
  refine not_exists_tendsto_pierceCard_div_of_pos_delta ?_
  have hpos : (0 : ℝ) < ((j : ℝ) - 1) / ((j + 4).factorial : ℝ) := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact div_pos (by linarith) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact lt_of_lt_of_le hpos (pierceDelta_ge hj)

/-- Two-sided quantitative bounds on $\liminf_{n \to \infty} s_j(n)/n$ and
$\limsup_{n \to \infty} s_j(n)/n$ with an absolute constant $C$ independent of $j \ge 2$. -/
theorem prop_bounds_pierce_liminf_limsup :
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      1 / ((j + 2).factorial : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
        Real.exp (-(j : ℝ) / Real.exp 1 + C * Real.log (j : ℝ)) := by
  obtain ⟨C, hC⟩ := limsup_pierceCard_div_le_exp
  refine ⟨C, fun j hj ↦ ⟨?_, liminf_pierceCard_div_le_limsup j, hC j hj⟩⟩
  exact (inv_factorial_lt_totient_bound hj).le.trans (liminf_pierceCard_div_ge_totient hj)

/-- Main nonconvergence and quantitative bounds theorem for the Pierce iterated remainder
densities $s_j(n) / n$ ($j \ge 2$). -/
theorem thm_nonconvergence_pierce :
    (∀ j : ℕ, 2 ≤ j → ((j : ℝ) - 1) / ((j + 4).factorial : ℝ) ≤ pierceDelta j) ∧
    (∀ j : ℕ, 2 ≤ j →
      ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop (nhds L)) ∧
    ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      1 / ((j + 2).factorial : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (pierceCard n j : ℝ) / n) Filter.atTop ≤
        Real.exp (-(j : ℝ) / Real.exp 1 + C * Real.log (j : ℝ)) :=
  ⟨fun _ hj ↦ pierceDelta_ge hj, fun _ hj ↦ not_exists_tendsto_pierceCard_div hj,
    prop_bounds_pierce_liminf_limsup⟩

end Papers.arxiv_2609_24412
