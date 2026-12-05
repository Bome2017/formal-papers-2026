module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuda Ye, "Classification of the Orbits of
   Three Quadratic Collatz-type Maps", arXiv:2610.10660, https://arxiv.org/abs/2610.10660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_10660.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_10660.KeyEquation
import Papers.arxiv_2610_10660.OddOrbit

/-!
# Orbit Classifications, Bounded-Initial-Value Counts, and Sharpness Corollaries

This module formalizes under standard Lean axioms Sections 1 and 4 of Xuda Ye, *Classification of
the Orbits of Three Quadratic Collatz-type Maps* (`arXiv:2610.10660`), completing the full orbit
classifications for $Q_-$, $Q_+$, and $S$ together with Table 1, the logarithmic bounds on initial
values with bounded orbits, and the Mersenne/Fermat divergence corollaries and sharpness examples:

1. **Orbit classifications (`thm: minus`, `thm: plus`, `thm: S`)**: full trichotomy/dichotomy
   results `qMinus_classification`, `qPlus_classification`, `symMap_classification`, together with
   exact `IsBoundedOrbit` characterizations and unboundedness of $x_0 = 13$ under $S$.
2. **Exceptional odd parts (`tab: maps`)**: exact characterizations
   `not_isExceptionalOddPart_qMinus`, `isExceptionalOddPart_qPlus_iff`, and
   `isExceptionalOddPart_symMap_iff` matching Table 1 (`none`, `{5}`, and `{11, 23, 181}`).
3. **Logarithmic counting and divergence corollaries (`cor: bounded`)**:
   $(\log_2 X + 1)^2$ bounds for $Q_-$ and $Q_+$ (`qMinus_bounded_ncard_le`,
   `qPlus_bounded_ncard_le`), $(\log_2 X + 3)^2$ bound for $S$ (`symMap_bounded_ncard_le`), and
   divergence of orbits containing $2^m - 1$ ($m \ge 3$) under $Q_-$ or $2^m + 1$ ($m \ge 3$) under
   $Q_+$, with sharpness at $m \in \{1, 2\}$.

## Main declarations

* `Papers.arxiv_2610_10660.qMinus_classification`,
  `Papers.arxiv_2610_10660.isBoundedOrbit_qMinus_iff`: full orbit classification for $Q_-$.
* `Papers.arxiv_2610_10660.qPlus_classification`,
  `Papers.arxiv_2610_10660.isBoundedOrbit_qPlus_iff`: full orbit classification for $Q_+$.
* `Papers.arxiv_2610_10660.symMap_classification`,
  `Papers.arxiv_2610_10660.isBoundedOrbit_symMap_iff`,
  `Papers.arxiv_2610_10660.symMap_thirteen_tendsto_atTop`: full orbit classification for $S$ and
  divergence of $x_0 = 13$.
* `Papers.arxiv_2610_10660.not_isExceptionalOddPart_qMinus`,
  `Papers.arxiv_2610_10660.isExceptionalOddPart_qPlus_iff`,
  `Papers.arxiv_2610_10660.isExceptionalOddPart_symMap_iff`: Table 1 classification of
  exceptional odd parts.
* `Papers.arxiv_2610_10660.qMinus_bounded_ncard_le`,
  `Papers.arxiv_2610_10660.qPlus_bounded_ncard_le`,
  `Papers.arxiv_2610_10660.symMap_bounded_ncard_le`: Corollary 1 (i)–(ii) logarithmic upper
  bounds on bounded initial values in `{0, ..., X}`.
* `Papers.arxiv_2610_10660.qMinus_tendsto_atTop_of_contains_two_pow_sub_one`,
  `Papers.arxiv_2610_10660.qPlus_tendsto_atTop_of_contains_two_pow_add_one`:
  Corollary 1 (iii)–(iv) and sharpness witnesses at $m = 1, 2$.

## Source correspondence

* `main.tex`, Section 1 (`\label{sec: intro}`, lines 76–161):
  Theorem 1, Theorem 2, Theorem 3,
  Table 1, and $x_0 = 13$ under $S$ (line 161).
* `main.tex`, Section 4 (`\label{sec: proofs}`, lines 326–392):
  Proofs of Theorems 1–3, Corollary 1, and sharpness at $m \in \{1, 2\}$
  (line 391).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

/-! ### Orbit Classification Theorems (`thm: minus`, `thm: plus`, `thm: S`) -/

private theorem qMinus_tendsto_other {x₀ : ℕ} (hx₀_ne : x₀ ≠ 0) (hpow : ∀ l : ℕ, x₀ ≠ 2 ^ l)
    (hterm_fam : ∀ l m : ℕ, 1 ≤ m → x₀ ≠ 2 ^ l * (2 ^ m + 1)) :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop := by
  have hx₀ : 1 ≤ x₀ := Nat.pos_of_ne_zero hx₀_ne
  have hq : 1 < oddPart x₀ := by
    by_contra hle
    have hq1 : oddPart x₀ = 1 := by rcases odd_oddPart hx₀ with ⟨k, hk⟩; omega
    rcases (oddPart_eq_one_iff hx₀).mp hq1 with ⟨l, hl⟩
    exact hpow l hl
  have hnot0 : ¬ IsTerminalMinus (oddPart x₀) := by
    rw [isTerminalMinus_def]; rintro ⟨m, hm, hm_eq⟩
    have hdec := two_pow_padicValNat_mul_oddPart (n := x₀)
    rw [hm_eq] at hdec
    exact hterm_fam (padicValNat 2 x₀) m hm hdec.symm
  rcases qMinus_orbit_dichotomy hx₀ hq with ⟨r, m, hm, _, hidx, _, _⟩ | ⟨_, htend⟩
  · exfalso
    have ht_m : IsTerminalMinus (2 ^ m + 1) := (isTerminalMinus_def _).mpr ⟨m, hm, rfl⟩
    have ht_r : IsTerminalMinus (qMinus^[oddTermIdxMinus x₀ r] x₀) := hidx ▸ ht_m
    have hodd_r : Odd (qMinus^[oddTermIdxMinus x₀ r] x₀) :=
      hidx ▸ (IsTerminalMinus.odd_and_three_le ht_m).1
    rcases qMinus_reduction hx₀ hq hnot0 ⟨oddTermIdxMinus x₀ r, hodd_r, ht_r⟩ with
      ⟨_, m', _, hm', _, _, hj, _, hk3, heq⟩
    exact not_exists_key_equation_plus hj hm' hk3 heq
  · exact htend

/-- Complete orbit classification for `qMinus`:
(i) `0` and powers `2 ^ l` reach the fixed point `0`;
(ii) `2 ^ l * (2 ^ m + 1)` (`m ≥ 1`) enters the `m`-cycle of `2 ^ m + 1`;
(iii) every other `x₀` tends to infinity. -/
theorem qMinus_classification (x₀ : ℕ) :
    ((x₀ = 0 ∨ ∃ l : ℕ, x₀ = 2 ^ l) →
      ∃ i : ℕ, qMinus^[i] x₀ = 0 ∧ Function.IsFixedPt qMinus 0) ∧
    (∀ l m : ℕ, 1 ≤ m → x₀ = 2 ^ l * (2 ^ m + 1) →
      qMinus^[l] x₀ = 2 ^ m + 1 ∧
      Function.IsPeriodicPt qMinus m (2 ^ m + 1) ∧
      Function.minimalPeriod qMinus (2 ^ m + 1) = m) ∧
    ((x₀ ≠ 0 ∧ (∀ l : ℕ, x₀ ≠ 2 ^ l) ∧
        (∀ l m : ℕ, 1 ≤ m → x₀ ≠ 2 ^ l * (2 ^ m + 1))) →
      Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨0, rfl, qMinus_zero⟩
    · exact ⟨l + 1, qMinus_pow_two_reaches_zero l, qMinus_zero⟩
  · intro l m hm hxl
    rw [hxl]
    exact ⟨iterate_two_pow_mul_self (fun _ ↦ qMinus_of_even) l (2 ^ m + 1),
      qMinus_isPeriodicPt_terminal hm, qMinus_minimalPeriod_terminal hm⟩
  · rintro ⟨hx₀_ne, hpow, hterm_fam⟩
    exact qMinus_tendsto_other hx₀_ne hpow hterm_fam

/-- Exact characterization of bounded orbits under `qMinus`. -/
theorem isBoundedOrbit_qMinus_iff (x₀ : ℕ) :
    IsBoundedOrbit qMinus x₀ ↔
      x₀ = 0 ∨ (∃ l : ℕ, x₀ = 2 ^ l) ∨ (∃ l m : ℕ, 1 ≤ m ∧ x₀ = 2 ^ l * (2 ^ m + 1)) := by
  have hcl := qMinus_classification x₀
  constructor
  · intro hbdd
    by_contra hnone
    push Not at hnone
    have htend := hcl.2.2 ⟨hnone.1, hnone.2.1, fun l m hm ↦ hnone.2.2 l m hm⟩
    exact not_isBoundedOrbit_of_tendsto_atTop htend hbdd
  · rintro (h0 | ⟨l, hl⟩ | ⟨l, m, hm, hlm⟩)
    · rcases hcl.1 (Or.inl h0) with ⟨i, hi, hfix⟩
      exact isBoundedOrbit_of_iterate_eq_fixedPt hfix hi
    · rcases hcl.1 (Or.inr ⟨l, hl⟩) with ⟨i, hi, hfix⟩
      exact isBoundedOrbit_of_iterate_eq_fixedPt hfix hi
    · rcases hcl.2.1 l m hm hlm with ⟨hl_eq, hper, _⟩
      exact isBoundedOrbit_of_isPeriodicPt_iterate (k := l) (m := m) hm (hl_eq ▸ hper)

private theorem qPlus_tendsto_other {x₀ : ℕ} (hx₀_ne : x₀ ≠ 0)
    (hterm_fam : ∀ l m : ℕ, 1 ≤ m → x₀ ≠ 2 ^ l * (2 ^ m - 1))
    (hfive_fam : ∀ l : ℕ, x₀ ≠ 5 * 2 ^ l) :
    Filter.Tendsto (fun i : ℕ ↦ qPlus^[i] x₀) Filter.atTop Filter.atTop := by
  have hx₀ : 1 ≤ x₀ := Nat.pos_of_ne_zero hx₀_ne
  have hq : 1 < oddPart x₀ := by
    by_contra hle
    have hq1 : oddPart x₀ = 1 := by rcases odd_oddPart hx₀ with ⟨k, hk⟩; omega
    rcases (oddPart_eq_one_iff hx₀).mp hq1 with ⟨l, hl⟩
    exact hterm_fam l 1 le_rfl (by simpa using hl)
  have hnot0 : ¬ IsTerminalPlus (oddPart x₀) := by
    rw [isTerminalPlus_def]; rintro ⟨m, hm, hm_eq⟩
    have hdec := two_pow_padicValNat_mul_oddPart (n := x₀)
    rw [hm_eq] at hdec
    exact hterm_fam (padicValNat 2 x₀) m hm hdec.symm
  have hq_ne5 : oddPart x₀ ≠ 5 := fun h5 ↦ by
    have hdec := two_pow_padicValNat_mul_oddPart (n := x₀)
    rw [h5, mul_comm] at hdec
    exact hfive_fam (padicValNat 2 x₀) hdec.symm
  rcases qPlus_orbit_dichotomy hx₀ hq with ⟨r, m, hm2, _, hidx, _, _⟩ | ⟨_, htend⟩
  · exfalso
    have ht_m : IsTerminalPlus (2 ^ m - 1) := (isTerminalPlus_def _).mpr ⟨m, by omega, rfl⟩
    have ht_r : IsTerminalPlus (qPlus^[oddTermIdxPlus x₀ r] x₀) := hidx ▸ ht_m
    have hodd_r : Odd (qPlus^[oddTermIdxPlus x₀ r] x₀) :=
      hidx ▸ (IsTerminalPlus.odd_and_one_le ht_m).1
    rcases qPlus_reduction hx₀ hq hnot0 ⟨oddTermIdxPlus x₀ r, hodd_r, ht_r⟩ with
      ⟨r', m', hr', hm', _, _, hj, _, hk3, heq⟩
    rcases (key_equation_minus_iff hj hm' hk3).mp heq with ⟨hj1, hk3', _⟩
    have hprev := oddTermSeqPlus_odd_and_three_le hx₀ hq (r' - 1)
    have hy_prev : oddTermSeqPlus x₀ (r' - 1) = 5 := by
      have hspec := (decompPlus_spec hprev.1).2.2.1
      rw [hj1, hk3'] at hspec; simpa using hspec
    have hdvd : oddPart x₀ ∣ 5 := by
      rw [← hy_prev, ← qPlus_iterate_oddTermIdxPlus x₀ (r' - 1)]
      exact oddPart_dvd_qPlus_iterate hx₀ _
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd (oddPart x₀) hdvd with h1 | h5
    · omega
    · exact hq_ne5 h5
  · exact htend

/-- Complete orbit classification for `qPlus`:
(i) `0` stays at the fixed point `0`;
(ii) `2 ^ l * (2 ^ m - 1)` (`m ≥ 1`) enters the `m`-cycle of `2 ^ m - 1` (fixed point `1` for
`m = 1`);
(iii) `5 * 2 ^ l` enters the `4`-cycle `15 → 120 → 60 → 30 → 15` through `15 = 2 ^ 4 - 1`;
(iv) every other `x₀` tends to infinity. -/
theorem qPlus_classification (x₀ : ℕ) :
    (x₀ = 0 → ∀ i : ℕ, qPlus^[i] x₀ = 0 ∧ Function.IsFixedPt qPlus 0) ∧
    (∀ l m : ℕ, 1 ≤ m → x₀ = 2 ^ l * (2 ^ m - 1) →
      qPlus^[l] x₀ = 2 ^ m - 1 ∧
      Function.IsPeriodicPt qPlus m (2 ^ m - 1) ∧
      Function.minimalPeriod qPlus (2 ^ m - 1) = m ∧
      (m = 1 → Function.IsFixedPt qPlus (2 ^ m - 1))) ∧
    (∀ l : ℕ, x₀ = 5 * 2 ^ l →
      qPlus^[l] x₀ = 5 ∧ qPlus^[l + 1] x₀ = 15 ∧ (15 : ℕ) = 2 ^ 4 - 1 ∧
      qPlus 15 = 120 ∧ qPlus 120 = 60 ∧ qPlus 60 = 30 ∧ qPlus 30 = 15 ∧
      Function.IsPeriodicPt qPlus 4 15 ∧ Function.minimalPeriod qPlus 15 = 4) ∧
    ((x₀ ≠ 0 ∧ (∀ l m : ℕ, 1 ≤ m → x₀ ≠ 2 ^ l * (2 ^ m - 1)) ∧
        (∀ l : ℕ, x₀ ≠ 5 * 2 ^ l)) →
      Filter.Tendsto (fun i : ℕ ↦ qPlus^[i] x₀) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl i
    exact ⟨(show Function.IsFixedPt qPlus 0 from qPlus_zero).iterate i, qPlus_zero⟩
  · intro l m hm hxl
    rw [hxl]
    refine ⟨iterate_two_pow_mul_self (fun _ ↦ qPlus_of_even) l (2 ^ m - 1),
      qPlus_isPeriodicPt_terminal hm, qPlus_minimalPeriod_terminal hm, fun hm1 ↦ ?_⟩
    subst hm1; exact qPlus_one
  · intro l hxl
    have hl : qPlus^[l] x₀ = 5 := by
      rw [hxl, mul_comm]; exact iterate_two_pow_mul_self (fun _ ↦ qPlus_of_even) l 5
    have hl1 : qPlus^[l + 1] x₀ = 15 := by
      rw [Function.iterate_succ_apply', hl, qPlus_def]; decide
    refine ⟨hl, hl1, by decide, by rw [qPlus_def]; decide, by rw [qPlus_def]; decide,
      by rw [qPlus_def]; decide, by rw [qPlus_def]; decide,
      qPlus_isPeriodicPt_terminal (m := 4) (by decide),
      qPlus_minimalPeriod_terminal (m := 4) (by decide)⟩
  · rintro ⟨hx₀_ne, hterm_fam, hfive_fam⟩
    exact qPlus_tendsto_other hx₀_ne hterm_fam hfive_fam

/-- Exact characterization of bounded orbits under `qPlus`. -/
theorem isBoundedOrbit_qPlus_iff (x₀ : ℕ) :
    IsBoundedOrbit qPlus x₀ ↔
      x₀ = 0 ∨ (∃ l m : ℕ, 1 ≤ m ∧ x₀ = 2 ^ l * (2 ^ m - 1)) ∨ (∃ l : ℕ, x₀ = 5 * 2 ^ l) := by
  have hcl := qPlus_classification x₀
  constructor
  · intro hbdd
    by_contra hnone
    push Not at hnone
    have htend := hcl.2.2.2 ⟨hnone.1, fun l m hm ↦ hnone.2.1 l m hm, hnone.2.2⟩
    exact not_isBoundedOrbit_of_tendsto_atTop htend hbdd
  · rintro (h0 | ⟨l, m, hm, hlm⟩ | ⟨l, hl⟩)
    · exact isBoundedOrbit_of_iterate_eq_fixedPt (k := 0) qPlus_zero (by rw [h0]; rfl)
    · rcases hcl.2.1 l m hm hlm with ⟨hl_eq, hper, _, _⟩
      exact isBoundedOrbit_of_isPeriodicPt_iterate (k := l) (m := m) hm (hl_eq ▸ hper)
    · rcases hcl.2.2.1 l hl with ⟨_, hl1, _, _, _, _, _, hper, _⟩
      exact isBoundedOrbit_of_isPeriodicPt_iterate (k := l + 1) (m := 4) (by decide)
        (hl1 ▸ hper)

private theorem prime_of_not_dvd_Icc {n B : ℕ} (hn : 2 ≤ n) (hB : n < (B + 1) ^ 2)
    (hdvd : ∀ d ∈ Finset.Icc 2 B, ¬ d ∣ n) : n.Prime := by
  by_contra hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmle : n.minFac ≤ B := by nlinarith
  exact hdvd n.minFac (Finset.mem_Icc.mpr ⟨hm2, hmle⟩) (Nat.minFac_dvd n)

private theorem not_prime_mul_of_three_le {a b n : ℕ} (ha : 3 ≤ a) (hb : 5 ≤ b)
    (hab : n = a * b) (hp : n.Prime) : False := by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab⟩ with h1 | hself
  · omega
  · have hlt : a < a * b := lt_mul_of_one_lt_right (by omega) (by omega)
    omega

private theorem symMap_tendsto_other {x₀ : ℕ} (hx₀_ne : x₀ ≠ 0)
    (hnot0 : ¬ IsTerminalSym (oddPart x₀)) (h11 : oddPart x₀ ≠ 11)
    (h23 : oddPart x₀ ≠ 23) (h181 : oddPart x₀ ≠ 181) :
    Filter.Tendsto (fun i : ℕ ↦ symMap^[i] x₀) Filter.atTop Filter.atTop := by
  have hx₀ : 1 ≤ x₀ := Nat.pos_of_ne_zero hx₀_ne
  have hq : 1 < oddPart x₀ := by
    by_contra hle
    have hq1 : oddPart x₀ = 1 := by rcases odd_oddPart hx₀ with ⟨k, hk⟩; omega
    exact hnot0 (hq1 ▸ isTerminalSym_one)
  rcases symMap_orbit_dichotomy hx₀ hq with ⟨r, _, _, ht_r, _⟩ | ⟨_, htend⟩
  · exfalso
    have hex_i : ∃ i : ℕ, Odd (symMap^[i] x₀) ∧ IsTerminalSym (symMap^[i] x₀) :=
      ⟨oddTermIdxSym x₀ r, by rw [symMap_iterate_oddTermIdxSym]; exact ht_r.odd_and_one_le.1,
        by rw [symMap_iterate_oddTermIdxSym]; exact ht_r⟩
    rcases symMap_reduction hx₀ hq hnot0 hex_i with
      ⟨r', m', δ, hr', hm', hδ, hprev, _, hj, _, hk3, heps, heq⟩
    have hkey := (key_equation_iff hj hm' hk3 heps hδ).mp heq
    have hprev_r := hprev (r' - 1) (by omega)
    have hspec := (decompSym_spec hprev_r.2.2.1 hprev_r.2.1).2.2.2.2
    set yprev := oddTermSeqSym x₀ (r' - 1)
    have hy_mem : yprev = 11 ∨ yprev = 23 ∨ yprev = 181 := by
      rcases hkey with ⟨hj1, hk3', heps', _, _⟩ | ⟨hj2, hk3', heps', _, _⟩ |
          ⟨hj1, hk45, heps', _, _⟩
      · left; rw [hj1, hk3', heps'] at hspec; omega
      · right; left; rw [hj2, hk3', heps'] at hspec; omega
      · right; right; rw [hj1, hk45, heps'] at hspec; omega
    have hy_prime : yprev.Prime := by
      rcases hy_mem with h | h | h
      · exact h.symm ▸ prime_of_not_dvd_Icc (n := 11) (B := 3) (by decide) (by decide) (by decide)
      · exact h.symm ▸ prime_of_not_dvd_Icc (n := 23) (B := 4) (by decide) (by decide) (by decide)
      · exact h.symm ▸ prime_of_not_dvd_Icc (n := 181) (B := 13) (by decide) (by decide) (by decide)
    by_cases hr1 : r' = 1
    · have h0 : yprev = oddPart x₀ := by simp [yprev, hr1]
      rw [h0] at hy_mem
      rcases hy_mem with h | h | h
      · exact h11 h
      · exact h23 h
      · exact h181 h
    · have hpp := hprev (r' - 2) (by omega)
      have hform := (oddTermSeqSym_eq_formula hpp.2.2.1 hpp.2.1).1
      rw [show r' - 2 + 1 = r' - 1 by omega] at hform
      have hspec2 := decompSym_spec hpp.2.2.1 hpp.2.1
      have hq5 : 5 ≤ Int.natAbs ((2 : ℤ) ^ decompJSym (oddTermSeqSym x₀ (r' - 2)) *
          (decompKSym (oddTermSeqSym x₀ (r' - 2)) : ℤ) +
          decompEpsSym (oddTermSeqSym x₀ (r' - 2))) := by
        have hpow2 : (2 : ℤ) ≤ (2 : ℤ) ^ decompJSym (oddTermSeqSym x₀ (r' - 2)) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hspec2.1
        have hk3_z : (3 : ℤ) ≤ (decompKSym (oddTermSeqSym x₀ (r' - 2)) : ℤ) := by
          exact_mod_cast hpp.2.2.2
        have hge5 : (5 : ℤ) ≤ (2 : ℤ) ^ decompJSym (oddTermSeqSym x₀ (r' - 2)) *
            (decompKSym (oddTermSeqSym x₀ (r' - 2)) : ℤ) +
            decompEpsSym (oddTermSeqSym x₀ (r' - 2)) := by
          rcases hspec2.2.2.1 with h | h <;> rw [h] <;> nlinarith
        omega
      exact not_prime_mul_of_three_le hpp.2.2.2 hq5 hform hy_prime
  · exact htend

/-- Complete orbit classification for `symMap`:
(i) if `x₀ = 0`, or `oddPart x₀` is `2 ^ m ± 1` (`m ≥ 1`) or lies in `{11, 23, 181}`, then the
orbit reaches the fixed point `0`;
(ii) for every other `x₀`, the orbit tends to infinity. -/
theorem symMap_classification (x₀ : ℕ) :
    ((x₀ = 0 ∨ (∃ m : ℕ, 1 ≤ m ∧ (oddPart x₀ = 2 ^ m + 1 ∨ oddPart x₀ = 2 ^ m - 1)) ∨
        oddPart x₀ = 11 ∨ oddPart x₀ = 23 ∨ oddPart x₀ = 181) →
      ∃ i : ℕ, symMap^[i] x₀ = 0 ∧ Function.IsFixedPt symMap 0) ∧
    ((x₀ ≠ 0 ∧ (∀ m : ℕ, 1 ≤ m → oddPart x₀ ≠ 2 ^ m + 1 ∧ oddPart x₀ ≠ 2 ^ m - 1) ∧
        oddPart x₀ ≠ 11 ∧ oddPart x₀ ≠ 23 ∧ oddPart x₀ ≠ 181) →
      Filter.Tendsto (fun i : ℕ ↦ symMap^[i] x₀) Filter.atTop Filter.atTop) := by
  constructor
  · intro hcase
    rcases hcase with rfl | hterm | hex
    · exact ⟨0, rfl, symMap_zero⟩
    · have hx₀ : 1 ≤ x₀ := by
        by_contra h0
        have hz : x₀ = 0 := by omega
        subst hz; rw [oddPart_zero] at hterm
        rcases hterm with ⟨m, hm, h1 | h2⟩
        · have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
        · have := Nat.le_self_pow (Nat.ne_of_gt hm) 2; omega
      have hreach_q : symMap^[padicValNat 2 x₀] x₀ = oddPart x₀ := by
        have h := iterate_two_pow_mul_self (fun _ ↦ symMap_of_even) (padicValNat 2 x₀) (oddPart x₀)
        rwa [two_pow_padicValNat_mul_oddPart] at h
      rcases symMap_reaches_zero_of_isTerminalSym ((isTerminalSym_def _).mpr hterm) with ⟨d, hd⟩
      exact ⟨d + padicValNat 2 x₀, by rw [Function.iterate_add_apply, hreach_q, hd], symMap_zero⟩
    · have hx₀ : 1 ≤ x₀ := by
        by_contra h0
        have hz : x₀ = 0 := by omega
        subst hz; rw [oddPart_zero] at hex; omega
      have hreach_q : symMap^[padicValNat 2 x₀] x₀ = oddPart x₀ := by
        have h := iterate_two_pow_mul_self (fun _ ↦ symMap_of_even) (padicValNat 2 x₀) (oddPart x₀)
        rwa [two_pow_padicValNat_mul_oddPart] at h
      have hzero_q : ∃ d : ℕ, symMap^[d] (oddPart x₀) = 0 := by
        rcases hex with h11 | h23 | h181
        · have h15 : symMap^[2] 11 = 15 := by
            simpa using (symMap_step_of_decomp (y := 11) (j := 1) (k := 3) (ε := -1) le_rfl
              (by decide) (Or.inr rfl) (by norm_num)).2.2.1
          rcases symMap_reaches_zero_of_isTerminalSym
            ((isTerminalSym_def _).mpr ⟨4, by decide, Or.inr (by decide)⟩ :
              IsTerminalSym 15) with ⟨d, hd⟩
          exact ⟨d + 2, by rw [h11, Function.iterate_add_apply, h15, hd]⟩
        · have h33 : symMap^[3] 23 = 33 := by
            simpa using (symMap_step_of_decomp (y := 23) (j := 2) (k := 3) (ε := -1) (by decide)
              (by decide) (Or.inr rfl) (by norm_num)).2.2.1
          rcases symMap_reaches_zero_of_isTerminalSym
            ((isTerminalSym_def _).mpr ⟨5, by decide, Or.inl (by decide)⟩ :
              IsTerminalSym 33) with ⟨d, hd⟩
          exact ⟨d + 3, by rw [h23, Function.iterate_add_apply, h33, hd]⟩
        · have h4095 : symMap^[2] 181 = 4095 := by
            simpa using (symMap_step_of_decomp (y := 181) (j := 1) (k := 45) (ε := 1) le_rfl
              (by decide) (Or.inl rfl) (by norm_num)).2.2.1
          rcases symMap_reaches_zero_of_isTerminalSym
            ((isTerminalSym_def _).mpr ⟨12, by decide, Or.inr (by decide)⟩ :
              IsTerminalSym 4095) with ⟨d, hd⟩
          exact ⟨d + 2, by rw [h181, Function.iterate_add_apply, h4095, hd]⟩
      rcases hzero_q with ⟨d, hd⟩
      exact ⟨d + padicValNat 2 x₀, by rw [Function.iterate_add_apply, hreach_q, hd], symMap_zero⟩
  · rintro ⟨hx₀_ne, hnot0, h11, h23, h181⟩
    have hnot_sym : ¬ IsTerminalSym (oddPart x₀) := by
      rw [isTerminalSym_def]; rintro ⟨m, hm, h⟩
      rcases h with h1 | h2
      · exact (hnot0 m hm).1 h1
      · exact (hnot0 m hm).2 h2
    exact symMap_tendsto_other hx₀_ne hnot_sym h11 h23 h181

/-- Exact characterization of bounded orbits under `symMap`. -/
theorem isBoundedOrbit_symMap_iff (x₀ : ℕ) :
    IsBoundedOrbit symMap x₀ ↔
      x₀ = 0 ∨ (∃ m : ℕ, 1 ≤ m ∧ (oddPart x₀ = 2 ^ m + 1 ∨ oddPart x₀ = 2 ^ m - 1)) ∨
        oddPart x₀ = 11 ∨ oddPart x₀ = 23 ∨ oddPart x₀ = 181 := by
  have hcl := symMap_classification x₀
  constructor
  · intro hbdd
    by_contra hnone
    push Not at hnone
    have htend := hcl.2 ⟨hnone.1, fun m hm ↦ ⟨(hnone.2.1 m hm).1, (hnone.2.1 m hm).2⟩,
      hnone.2.2.1, hnone.2.2.2.1, hnone.2.2.2.2⟩
    exact not_isBoundedOrbit_of_tendsto_atTop htend hbdd
  · intro hcase
    rcases hcl.1 hcase with ⟨i, hi, hfix⟩
    exact isBoundedOrbit_of_iterate_eq_fixedPt hfix hi

/-! ### Unboundedness of `13` under `symMap` and Table 1 of Exceptional Odd Parts -/

/-- The orbit of `x₀ = 13` under `symMap` tends to infinity (answering Sedaghat's question). -/
theorem symMap_thirteen_tendsto_atTop :
    Filter.Tendsto (fun i : ℕ ↦ symMap^[i] 13) Filter.atTop Filter.atTop := by
  refine (symMap_classification 13).2 ⟨by decide, fun m hm ↦ ?_, ?_, ?_, ?_⟩
  · have ho : oddPart 13 = 13 := oddPart_of_odd (by decide)
    rw [ho]
    by_cases hm5 : m < 5
    · exact (by decide : ∀ n ∈ Finset.range 5, 1 ≤ n → 13 ≠ 2 ^ n + 1 ∧ 13 ≠ 2 ^ n - 1) m
        (Finset.mem_range.mpr hm5) hm
    · have h2m : 32 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ m by omega)
      omega
  · rw [oddPart_of_odd (by decide)]; decide
  · rw [oddPart_of_odd (by decide)]; decide
  · rw [oddPart_of_odd (by decide)]; decide

/-- The orbit of `x₀ = 13` under `symMap` is unbounded. -/
theorem not_isBoundedOrbit_symMap_thirteen : ¬ IsBoundedOrbit symMap 13 :=
  not_isBoundedOrbit_of_tendsto_atTop symMap_thirteen_tendsto_atTop

/-- There exists an initial value with an unbounded orbit under `symMap`. -/
theorem exists_unbounded_orbit_symMap : ∃ x₀ : ℕ, ¬ IsBoundedOrbit symMap x₀ :=
  ⟨13, not_isBoundedOrbit_symMap_thirteen⟩

/-- `qMinus` has no exceptional odd parts. -/
theorem not_isExceptionalOddPart_qMinus (q : ℕ) :
    ¬ IsExceptionalOddPart qMinus IsTerminalMinus q := by
  rw [isExceptionalOddPart_def, isBoundedOrbit_qMinus_iff, isTerminalMinus_def]
  rintro ⟨hq_odd, _, hnot, rfl | ⟨l, hl⟩ | ⟨l, m, hm, hlm⟩⟩
  · omega
  · have hl0 : l = 0 := by
      by_contra hl_ne
      have hev : Even q := by
        rw [hl, show l = (l - 1) + 1 by omega, Nat.pow_succ']; exact even_two_mul _
      exact Nat.not_even_iff_odd.mpr hq_odd hev
    rw [hl0, pow_zero] at hl; omega
  · have hl0 : l = 0 := by
      by_contra hl_ne
      have hev : Even q := by
        rw [hlm, show l = (l - 1) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
        exact even_two_mul _
      exact Nat.not_even_iff_odd.mpr hq_odd hev
    rw [hl0, pow_zero, one_mul] at hlm
    exact hnot ⟨m, hm, hlm⟩

/-- The unique exceptional odd part of `qPlus` is `5`. -/
theorem isExceptionalOddPart_qPlus_iff (q : ℕ) :
    IsExceptionalOddPart qPlus IsTerminalPlus q ↔ q = 5 := by
  refine ⟨?_, fun h ↦ h ▸ isExceptionalOddPart_qPlus_five⟩
  rw [isExceptionalOddPart_def, isBoundedOrbit_qPlus_iff, isTerminalPlus_def]
  rintro ⟨hq_odd, _, hnot, rfl | ⟨l, m, hm, hlm⟩ | ⟨l, hl⟩⟩
  · omega
  · have hl0 : l = 0 := by
      by_contra hl_ne
      have hev : Even q := by
        rw [hlm, show l = (l - 1) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
        exact even_two_mul _
      exact Nat.not_even_iff_odd.mpr hq_odd hev
    rw [hl0, pow_zero, one_mul] at hlm
    exact absurd ⟨m, hm, hlm⟩ hnot
  · have hl0 : l = 0 := by
      by_contra hl_ne
      have hev : Even q := by
        rw [hl, show l = (l - 1) + 1 by omega, Nat.pow_succ',
          show 5 * (2 * 2 ^ (l - 1)) = 2 * (5 * 2 ^ (l - 1)) by ring]
        exact even_two_mul _
      exact Nat.not_even_iff_odd.mpr hq_odd hev
    simpa [hl0] using hl

/-- The exceptional odd parts of `symMap` are precisely `11`, `23`, and `181`. -/
theorem isExceptionalOddPart_symMap_iff (q : ℕ) :
    IsExceptionalOddPart symMap IsTerminalSym q ↔ q = 11 ∨ q = 23 ∨ q = 181 := by
  constructor
  · rw [isExceptionalOddPart_def, isBoundedOrbit_symMap_iff, isTerminalSym_def]
    rintro ⟨hq_odd, _, hnot, rfl | hterm | hex⟩
    · omega
    · rw [oddPart_of_odd hq_odd] at hterm; exact absurd hterm hnot
    · rwa [oddPart_of_odd hq_odd] at hex
  · rintro (rfl | rfl | rfl)
    · exact isExceptionalOddPart_symMap_eleven
    · exact isExceptionalOddPart_symMap_twentyThree
    · exact isExceptionalOddPart_symMap_181

/-! ### Logarithmic Counting Bounds and Mersenne/Fermat Divergence (`cor: bounded`) -/

private theorem two_mul_sum_Icc_sub (N : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 N, (N + 1 - m) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      show N + 1 + 1 - (N + 1) = 1 by omega]
    have hcongr : ∑ m ∈ Finset.Icc 1 N, (N + 1 + 1 - m) =
        ∑ m ∈ Finset.Icc 1 N, ((N + 1 - m) + 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, smul_eq_mul, mul_one]
    linarith

private theorem two_mul_card_sigma_Icc (N : ℕ) :
    2 * ((Finset.Icc 1 N).sigma (fun m ↦ Finset.range (N + 1 - m))).card = N * (N + 1) := by
  rw [Finset.card_sigma]
  simpa [Finset.card_range] using two_mul_sum_Icc_sub N

private theorem logb_two_ge_one {X : ℕ} (hX : 2 ≤ X) : 1 ≤ Real.logb 2 (X : ℝ) := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 (X : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hX)
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

private theorem le_log_two_of_pow_le {k X : ℕ} (hk : 2 ^ k ≤ X) : k ≤ Nat.log 2 X := by
  by_contra hlt
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show Nat.log 2 X + 1 ≤ k by omega)
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  omega

private theorem lt_two_pow_self_nat (l : ℕ) : l < 2 ^ l := by
  induction l with
  | zero => decide
  | succ l ih =>
    have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rw [Nat.pow_succ']; omega

private def powTwoFinset (X : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 X + 1)).image (fun l ↦ 2 ^ l)

private def famPlusFinset (X : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (Nat.log 2 X)).sigma (fun m ↦ Finset.range (Nat.log 2 X + 1 - m))).image
    (fun p ↦ 2 ^ p.2 * (2 ^ p.1 + 1))

private def famMinusFinset (X : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (Nat.log 2 X + 1)).sigma (fun m ↦ Finset.range (Nat.log 2 X + 2 - m))).image
    (fun p ↦ 2 ^ p.2 * (2 ^ p.1 - 1))

private def multTwoPowFinset (c X : ℕ) : Finset ℕ :=
  ((Finset.range (X + 1)).filter (fun l ↦ c * 2 ^ l ≤ X)).image (fun l ↦ c * 2 ^ l)

private theorem pow_mem_powTwoFinset {X l : ℕ} (hle : 2 ^ l ≤ X) :
    2 ^ l ∈ powTwoFinset X := by
  have hl := le_log_two_of_pow_le hle
  exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (by omega), rfl⟩

private theorem card_powTwoFinset_le (X : ℕ) :
    ((powTwoFinset X).card : ℝ) ≤ Real.logb 2 (X : ℝ) + 1 := by
  have hcard : (powTwoFinset X).card ≤ Nat.log 2 X + 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  have hcast : ((powTwoFinset X).card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast hcard
  have hlog : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) := Real.natLog_le_logb X 2
  linarith

private theorem famPlus_mem_famPlusFinset {X l m : ℕ} (hm : 1 ≤ m)
    (hle : 2 ^ l * (2 ^ m + 1) ≤ X) : 2 ^ l * (2 ^ m + 1) ∈ famPlusFinset X := by
  have hpow : 2 ^ (l + m) ≤ X := by
    rw [pow_add]
    have hp : 0 < 2 ^ l := Nat.two_pow_pos l
    have hlt : 2 ^ l * 2 ^ m < 2 ^ l * (2 ^ m + 1) := by nlinarith
    omega
  have hlm : l + m ≤ Nat.log 2 X := le_log_two_of_pow_le hpow
  have hm_le : m ≤ Nat.log 2 X := by omega
  have hl_lt : l < Nat.log 2 X + 1 - m := by omega
  exact Finset.mem_image.mpr ⟨⟨m, l⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩, Finset.mem_range.mpr hl_lt⟩, rfl⟩

private theorem card_famPlusFinset_le (X : ℕ) (hX : 2 ≤ X) :
    ((famPlusFinset X).card : ℝ) ≤ Real.logb 2 (X : ℝ) * (Real.logb 2 (X : ℝ) + 1) / 2 := by
  have hcard : 2 * (famPlusFinset X).card ≤ Nat.log 2 X * (Nat.log 2 X + 1) := by
    calc 2 * (famPlusFinset X).card
        ≤ 2 * ((Finset.Icc 1 (Nat.log 2 X)).sigma
            (fun m ↦ Finset.range (Nat.log 2 X + 1 - m))).card :=
          Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = Nat.log 2 X * (Nat.log 2 X + 1) := two_mul_card_sigma_Icc _
  have hcast : (2 : ℝ) * ((famPlusFinset X).card : ℝ) ≤
      (Nat.log 2 X : ℝ) * ((Nat.log 2 X : ℝ) + 1) := by
    exact_mod_cast hcard
  have hlog : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) := Real.natLog_le_logb X 2
  have hlog1 : 1 ≤ Real.logb 2 (X : ℝ) := logb_two_ge_one hX
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem famMinus_mem_famMinusFinset {X l m : ℕ} (hm : 1 ≤ m)
    (hle : 2 ^ l * (2 ^ m - 1) ≤ X) : 2 ^ l * (2 ^ m - 1) ∈ famMinusFinset X := by
  have hpow : 2 ^ (l + m - 1) ≤ X := by
    have hm1 : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
      have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
      omega
    have hsplit : 2 ^ (l + m - 1) = 2 ^ l * 2 ^ (m - 1) := by
      rw [show l + m - 1 = l + (m - 1) by omega, pow_add]
    have hmul : 2 ^ l * 2 ^ (m - 1) ≤ 2 ^ l * (2 ^ m - 1) := Nat.mul_le_mul_left (2 ^ l) hm1
    omega
  have hlm : l + m - 1 ≤ Nat.log 2 X := le_log_two_of_pow_le hpow
  have hm_le : m ≤ Nat.log 2 X + 1 := by omega
  have hl_lt : l < Nat.log 2 X + 2 - m := by omega
  exact Finset.mem_image.mpr ⟨⟨m, l⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩, Finset.mem_range.mpr hl_lt⟩, rfl⟩

private theorem card_famMinusFinset_le (X : ℕ) (hX : 2 ≤ X) :
    ((famMinusFinset X).card : ℝ) ≤
      (Real.logb 2 (X : ℝ) + 1) * (Real.logb 2 (X : ℝ) + 2) / 2 := by
  have hcard : 2 * (famMinusFinset X).card ≤ (Nat.log 2 X + 1) * (Nat.log 2 X + 2) := by
    calc 2 * (famMinusFinset X).card
        ≤ 2 * ((Finset.Icc 1 (Nat.log 2 X + 1)).sigma
            (fun m ↦ Finset.range (Nat.log 2 X + 1 + 1 - m))).card :=
          Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = (Nat.log 2 X + 1) * (Nat.log 2 X + 2) := two_mul_card_sigma_Icc _
  have hcast : (2 : ℝ) * ((famMinusFinset X).card : ℝ) ≤
      ((Nat.log 2 X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 2) := by
    exact_mod_cast hcard
  have hlog : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) := Real.natLog_le_logb X 2
  have hlog1 : 1 ≤ Real.logb 2 (X : ℝ) := logb_two_ge_one hX
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem mult_mem_multTwoPowFinset {c X l : ℕ} (hc : 1 ≤ c) (hle : c * 2 ^ l ≤ X) :
    c * 2 ^ l ∈ multTwoPowFinset c X := by
  refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩, rfl⟩
  have hl2 := lt_two_pow_self_nat l
  have h1 : 2 ^ l ≤ c * 2 ^ l := Nat.le_mul_of_pos_left (2 ^ l) hc
  omega

private theorem card_multTwoPowFinset_five_le {X : ℕ} (hX : 2 ≤ X) :
    ((multTwoPowFinset 5 X).card : ℝ) ≤ Real.logb 2 (X : ℝ) - 1 := by
  set S := (Finset.range (X + 1)).filter (fun l ↦ 5 * 2 ^ l ≤ X)
  have hle_S : (multTwoPowFinset 5 X).card ≤ S.card := Finset.card_image_le
  by_cases hne : S.Nonempty
  · let lmax := S.max' hne
    have h5le : 5 * 2 ^ lmax ≤ X := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hsub : S ⊆ Finset.range (lmax + 1) := fun l hl ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S l hl))
    have hcard_S : S.card ≤ lmax + 1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hlt_pow : 2 ^ (lmax + 2) < X := by
      have hp : 1 ≤ 2 ^ lmax := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    have hlt_real : (2 : ℝ) ^ ((lmax + 2 : ℕ) : ℝ) < (X : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt_pow
    have hlt_log := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
      hlt_real
    have hcast : ((multTwoPowFinset 5 X).card : ℝ) ≤ ((lmax + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_S.trans hcard_S
    push_cast at hcast hlt_log
    linarith
  · have hS0 : S.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hc0 : (multTwoPowFinset 5 X).card = 0 := by omega
    have h1 := logb_two_ge_one hX
    rw [hc0]; simp only [Nat.cast_zero]; linarith

private theorem card_multTwoPowFinset_nine_le {c X : ℕ} (hc : 9 ≤ c) (hX : 2 ≤ X) :
    ((multTwoPowFinset c X).card : ℝ) ≤ Real.logb 2 (X : ℝ) := by
  set S := (Finset.range (X + 1)).filter (fun l ↦ c * 2 ^ l ≤ X)
  have hle_S : (multTwoPowFinset c X).card ≤ S.card := Finset.card_image_le
  by_cases hne : S.Nonempty
  · let lmax := S.max' hne
    have hcle : c * 2 ^ lmax ≤ X := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hsub : S ⊆ Finset.range (lmax + 1) := fun l hl ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S l hl))
    have hcard_S : S.card ≤ lmax + 1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hlt_pow : 2 ^ (lmax + 3) < X := by
      have hp : 1 ≤ 2 ^ lmax := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    have hlt_real : (2 : ℝ) ^ ((lmax + 3 : ℕ) : ℝ) < (X : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt_pow
    have hlt_log := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
      hlt_real
    have hcast : ((multTwoPowFinset c X).card : ℝ) ≤ ((lmax + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_S.trans hcard_S
    push_cast at hcast hlt_log
    linarith
  · have hS0 : S.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hc0 : (multTwoPowFinset c X).card = 0 := by omega
    have h1 := logb_two_ge_one hX
    rw [hc0]; simp only [Nat.cast_zero]; linarith

/-- For every `X ≥ 2`, at most `(Real.logb 2 X + 1) ^ 2` initial values in `{0, 1, ..., X}` have a
bounded orbit under `qMinus`. -/
theorem qMinus_bounded_ncard_le {X : ℕ} (hX : 2 ≤ X) :
    ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) ≤
      (Real.logb 2 (X : ℝ) + 1) ^ 2 := by
  classical
  have hncard : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}).ncard =
      ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
  have hsub : (Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀) ⊆
      insert 0 (powTwoFinset X ∪ famPlusFinset X) := by
    intro x₀ hx₀
    rcases Finset.mem_filter.mp hx₀ with ⟨hxX, hbdd⟩
    have hxle : x₀ ≤ X := Finset.mem_Iic.mp hxX
    rcases (isBoundedOrbit_qMinus_iff x₀).mp hbdd with rfl | ⟨l, rfl⟩ | ⟨l, m, hm, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (pow_mem_powTwoFinset hxle))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (famPlus_mem_famPlusFinset hm hxle))
  have hcard_le : ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card ≤
      1 + (powTwoFinset X).card + (famPlusFinset X).card := by
    calc ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qMinus x₀)).card
        ≤ (insert 0 (powTwoFinset X ∪ famPlusFinset X)).card := Finset.card_le_card hsub
      _ ≤ (powTwoFinset X ∪ famPlusFinset X).card + 1 := Finset.card_insert_le _ _
      _ ≤ (powTwoFinset X).card + (famPlusFinset X).card + 1 := by
          have := Finset.card_union_le (powTwoFinset X) (famPlusFinset X); omega
      _ = 1 + (powTwoFinset X).card + (famPlusFinset X).card := by omega
  have hcast : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qMinus x₀}.ncard : ℝ) ≤
      1 + ((powTwoFinset X).card : ℝ) + ((famPlusFinset X).card : ℝ) := by
    rw [hncard]; exact_mod_cast hcard_le
  have h1 := card_powTwoFinset_le X
  have h2 := card_famPlusFinset_le X hX
  have hlog1 := logb_two_ge_one hX
  nlinarith

/-- For every `X ≥ 2`, at most `(Real.logb 2 X + 1) ^ 2` initial values in `{0, 1, ..., X}` have a
bounded orbit under `qPlus`. -/
theorem qPlus_bounded_ncard_le {X : ℕ} (hX : 2 ≤ X) :
    ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qPlus x₀}.ncard : ℝ) ≤
      (Real.logb 2 (X : ℝ) + 1) ^ 2 := by
  classical
  have hncard : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qPlus x₀}).ncard =
      ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qPlus x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
  have hsub : (Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qPlus x₀) ⊆
      insert 0 (famMinusFinset X ∪ multTwoPowFinset 5 X) := by
    intro x₀ hx₀
    rcases Finset.mem_filter.mp hx₀ with ⟨hxX, hbdd⟩
    have hxle : x₀ ≤ X := Finset.mem_Iic.mp hxX
    rcases (isBoundedOrbit_qPlus_iff x₀).mp hbdd with rfl | ⟨l, m, hm, rfl⟩ | ⟨l, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (famMinus_mem_famMinusFinset hm hxle))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (mult_mem_multTwoPowFinset (by decide) hxle))
  have hcard_le : ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qPlus x₀)).card ≤
      1 + (famMinusFinset X).card + (multTwoPowFinset 5 X).card := by
    calc ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit qPlus x₀)).card
        ≤ (insert 0 (famMinusFinset X ∪ multTwoPowFinset 5 X)).card := Finset.card_le_card hsub
      _ ≤ (famMinusFinset X ∪ multTwoPowFinset 5 X).card + 1 := Finset.card_insert_le _ _
      _ ≤ (famMinusFinset X).card + (multTwoPowFinset 5 X).card + 1 := by
          have := Finset.card_union_le (famMinusFinset X) (multTwoPowFinset 5 X); omega
      _ = 1 + (famMinusFinset X).card + (multTwoPowFinset 5 X).card := by omega
  have hcast : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit qPlus x₀}.ncard : ℝ) ≤
      1 + ((famMinusFinset X).card : ℝ) + ((multTwoPowFinset 5 X).card : ℝ) := by
    rw [hncard]; exact_mod_cast hcard_le
  have h1 := card_famMinusFinset_le X hX
  have h2 := card_multTwoPowFinset_five_le hX
  have hlog1 := logb_two_ge_one hX
  nlinarith

/-- For every `X ≥ 2`, at most `(Real.logb 2 X + 3) ^ 2` initial values in `{0, 1, ..., X}` have a
bounded orbit under `symMap`. -/
theorem symMap_bounded_ncard_le {X : ℕ} (hX : 2 ≤ X) :
    ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit symMap x₀}.ncard : ℝ) ≤
      (Real.logb 2 (X : ℝ) + 3) ^ 2 := by
  classical
  have hncard : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit symMap x₀}).ncard =
      ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit symMap x₀)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x₀; simp
  have hsub : (Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit symMap x₀) ⊆
      insert 0 (famMinusFinset X ∪ famPlusFinset X ∪
        (multTwoPowFinset 11 X ∪ multTwoPowFinset 23 X ∪ multTwoPowFinset 181 X)) := by
    intro x₀ hx₀
    rcases Finset.mem_filter.mp hx₀ with ⟨hxX, hbdd⟩
    have hxle : x₀ ≤ X := Finset.mem_Iic.mp hxX
    rcases (isBoundedOrbit_symMap_iff x₀).mp hbdd with
      rfl | ⟨m, hm, h1 | h2⟩ | h11 | h23 | h181
    · exact Finset.mem_insert_self _ _
    · have hx_eq : x₀ = 2 ^ padicValNat 2 x₀ * (2 ^ m + 1) := by
        rw [← h1]; exact two_pow_padicValNat_mul_oddPart.symm
      rw [hx_eq] at hxle ⊢
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (famPlus_mem_famPlusFinset hm hxle)))
    · have hx_eq : x₀ = 2 ^ padicValNat 2 x₀ * (2 ^ m - 1) := by
        rw [← h2]; exact two_pow_padicValNat_mul_oddPart.symm
      rw [hx_eq] at hxle ⊢
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (famMinus_mem_famMinusFinset hm hxle)))
    · have hx_eq : x₀ = 11 * 2 ^ padicValNat 2 x₀ := by
        have h := two_pow_padicValNat_mul_oddPart (n := x₀); rw [h11] at h; omega
      rw [hx_eq] at hxle ⊢
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (mult_mem_multTwoPowFinset (by decide) hxle))))
    · have hx_eq : x₀ = 23 * 2 ^ padicValNat 2 x₀ := by
        have h := two_pow_padicValNat_mul_oddPart (n := x₀); rw [h23] at h; omega
      rw [hx_eq] at hxle ⊢
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (mult_mem_multTwoPowFinset (by decide) hxle))))
    · have hx_eq : x₀ = 181 * 2 ^ padicValNat 2 x₀ := by
        have h := two_pow_padicValNat_mul_oddPart (n := x₀); rw [h181] at h; omega
      rw [hx_eq] at hxle ⊢
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_right _ (mult_mem_multTwoPowFinset (by decide) hxle)))
  have hcard_le : ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit symMap x₀)).card ≤
      1 + (famMinusFinset X).card + (famPlusFinset X).card +
        (multTwoPowFinset 11 X).card + (multTwoPowFinset 23 X).card +
        (multTwoPowFinset 181 X).card := by
    have hu1 := Finset.card_union_le (famMinusFinset X) (famPlusFinset X)
    have hu2 := Finset.card_union_le (multTwoPowFinset 11 X) (multTwoPowFinset 23 X)
    have hu3 := Finset.card_union_le (multTwoPowFinset 11 X ∪ multTwoPowFinset 23 X)
      (multTwoPowFinset 181 X)
    have hu4 := Finset.card_union_le (famMinusFinset X ∪ famPlusFinset X)
      (multTwoPowFinset 11 X ∪ multTwoPowFinset 23 X ∪ multTwoPowFinset 181 X)
    calc ((Finset.Iic X).filter (fun x₀ ↦ IsBoundedOrbit symMap x₀)).card
        ≤ (insert 0 (famMinusFinset X ∪ famPlusFinset X ∪
            (multTwoPowFinset 11 X ∪ multTwoPowFinset 23 X ∪ multTwoPowFinset 181 X))).card :=
          Finset.card_le_card hsub
      _ ≤ (famMinusFinset X ∪ famPlusFinset X ∪
            (multTwoPowFinset 11 X ∪ multTwoPowFinset 23 X ∪ multTwoPowFinset 181 X)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 1 + (famMinusFinset X).card + (famPlusFinset X).card +
            (multTwoPowFinset 11 X).card + (multTwoPowFinset 23 X).card +
            (multTwoPowFinset 181 X).card := by omega
  have hcast : ({x₀ : ℕ | x₀ ≤ X ∧ IsBoundedOrbit symMap x₀}.ncard : ℝ) ≤
      1 + ((famMinusFinset X).card : ℝ) + ((famPlusFinset X).card : ℝ) +
        ((multTwoPowFinset 11 X).card : ℝ) + ((multTwoPowFinset 23 X).card : ℝ) +
        ((multTwoPowFinset 181 X).card : ℝ) := by
    rw [hncard]; exact_mod_cast hcard_le
  have hm := card_famMinusFinset_le X hX
  have hp := card_famPlusFinset_le X hX
  have h11 := card_multTwoPowFinset_nine_le (c := 11) (by decide) hX
  have h23 := card_multTwoPowFinset_nine_le (c := 23) (by decide) hX
  have h181 := card_multTwoPowFinset_nine_le (c := 181) (by decide) hX
  have hlog1 := logb_two_ge_one hX
  nlinarith

/-- An orbit under `qMinus` containing `2 ^ m - 1` (`m ≥ 3`) tends to infinity, deduced from
`qMinus_classification` via congruence modulo `4`. -/
theorem qMinus_tendsto_atTop_of_contains_two_pow_sub_one {x₀ m : ℕ} (hm : 3 ≤ m)
    (hreach : ∃ i₀ : ℕ, qMinus^[i₀] x₀ = 2 ^ m - 1) :
    Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop := by
  rcases hreach with ⟨i₀, hi₀⟩
  rw [← tendsto_iterate_atTop_iff qMinus x₀ i₀, hi₀]
  have h2m : 8 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hm
  have hmod4 : (2 ^ m - 1) % 4 = 3 := by
    have h4dvd : 4 ∣ 2 ^ m := by
      rw [show m = 2 + (m - 2) by omega, pow_add]; exact ⟨2 ^ (m - 2), by norm_num⟩
    omega
  refine (qMinus_classification (2 ^ m - 1)).2.2 ⟨by omega, fun l heq ↦ ?_, fun l m' hm' heq ↦ ?_⟩
  · rcases eq_or_ne l 0 with rfl | hl
    · omega
    · have h2dvd : 2 ∣ 2 ^ m - 1 := by
        rw [heq, show l = (l - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (l - 1), by ring⟩
      omega
  · rcases eq_or_ne l 0 with rfl | hl
    · rw [pow_zero, one_mul] at heq
      by_cases hm2 : m' < 2
      · have : m' = 1 := by omega
        subst this; omega
      · have h4dvd : 4 ∣ 2 ^ m' := by
          rw [show m' = 2 + (m' - 2) by omega, pow_add]; exact ⟨2 ^ (m' - 2), by norm_num⟩
        omega
    · have h2dvd : 2 ∣ 2 ^ m - 1 := by
        rw [heq, show l = (l - 1) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
        exact dvd_mul_right 2 _
      omega

/-- An orbit under `qPlus` containing `2 ^ m + 1` (`m ≥ 3`) tends to infinity, deduced from
`qPlus_classification` via congruence modulo `4`. -/
theorem qPlus_tendsto_atTop_of_contains_two_pow_add_one {x₀ m : ℕ} (hm : 3 ≤ m)
    (hreach : ∃ i₀ : ℕ, qPlus^[i₀] x₀ = 2 ^ m + 1) :
    Filter.Tendsto (fun i : ℕ ↦ qPlus^[i] x₀) Filter.atTop Filter.atTop := by
  rcases hreach with ⟨i₀, hi₀⟩
  rw [← tendsto_iterate_atTop_iff qPlus x₀ i₀, hi₀]
  have h2m : 8 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hm
  have hmod4 : (2 ^ m + 1) % 4 = 1 := by
    have h4dvd : 4 ∣ 2 ^ m := by
      rw [show m = 2 + (m - 2) by omega, pow_add]; exact ⟨2 ^ (m - 2), by norm_num⟩
    omega
  refine (qPlus_classification (2 ^ m + 1)).2.2.2
    ⟨by omega, fun l m' hm' heq ↦ ?_, fun l heq ↦ ?_⟩
  · rcases eq_or_ne l 0 with rfl | hl
    · rw [pow_zero, one_mul] at heq
      by_cases hm3 : m' < 3
      · have hp : 2 ^ m' ≤ 4 := by
          have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show m' ≤ 2 by omega)
          norm_num at hpow; exact hpow
        omega
      · have h4dvd : 4 ∣ 2 ^ m' := by
          rw [show m' = 2 + (m' - 2) by omega, pow_add]; exact ⟨2 ^ (m' - 2), by norm_num⟩
        have hp1 : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
        omega
    · have h2dvd : 2 ∣ 2 ^ m + 1 := by
        rw [heq, show l = (l - 1) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
        exact dvd_mul_right 2 _
      omega
  · rcases eq_or_ne l 0 with rfl | hl
    · omega
    · have h2dvd : 2 ∣ 2 ^ m + 1 := by
        rw [heq, show l = (l - 1) + 1 by omega, Nat.pow_succ',
          show 5 * (2 * 2 ^ (l - 1)) = 2 * (5 * 2 ^ (l - 1)) by ring]
        exact dvd_mul_right 2 _
      omega

/-- Sharpness of the `m ≥ 3` bound for `qMinus`: `2 ^ 1 - 1 = 1` reaches `0` and
`2 ^ 2 - 1 = 3` is a fixed point, so both have bounded orbits. -/
theorem qMinus_two_pow_sub_one_small_bounded :
    (qMinus^[1] (2 ^ 1 - 1) = 0 ∧ IsBoundedOrbit qMinus (2 ^ 1 - 1)) ∧
    (Function.IsFixedPt qMinus (2 ^ 2 - 1) ∧ IsBoundedOrbit qMinus (2 ^ 2 - 1)) := by
  have h1 : qMinus^[1] (2 ^ 1 - 1) = 0 := by rw [Function.iterate_one, qMinus_def]; decide
  have h3 : Function.IsFixedPt qMinus (2 ^ 2 - 1) := by
    change qMinus (2 ^ 2 - 1) = 2 ^ 2 - 1
    rw [qMinus_def]; decide
  exact ⟨⟨h1, isBoundedOrbit_of_iterate_eq_fixedPt qMinus_zero h1⟩,
    ⟨h3, isBoundedOrbit_of_iterate_eq_fixedPt (k := 0) h3 rfl⟩⟩

/-- Sharpness of the `m ≥ 3` bound for `qPlus`: `2 ^ 1 + 1 = 3` enters the `2`-cycle
`3 → 6 → 3` and `2 ^ 2 + 1 = 5` enters the `4`-cycle through `15`, so both have bounded orbits. -/
theorem qPlus_two_pow_add_one_small_bounded :
    (qPlus 3 = 6 ∧ qPlus 6 = 3 ∧
      Function.IsPeriodicPt qPlus 2 (2 ^ 1 + 1) ∧
      Function.minimalPeriod qPlus (2 ^ 1 + 1) = 2 ∧
      IsBoundedOrbit qPlus (2 ^ 1 + 1)) ∧
    (qPlus (2 ^ 2 + 1) = 15 ∧ Function.IsPeriodicPt qPlus 4 15 ∧
      IsBoundedOrbit qPlus (2 ^ 2 + 1)) := by
  have h3 := (qPlus_classification 3).2.1 0 2 (by decide) (by decide)
  have h5 := (qPlus_classification 5).2.2.1 0 (by decide)
  refine ⟨⟨by rw [qPlus_def]; decide, by rw [qPlus_def]; decide, h3.2.1, h3.2.2.1, ?_⟩,
    ⟨by rw [qPlus_def]; decide, h5.2.2.2.2.2.2.2.1, ?_⟩⟩
  · exact (isBoundedOrbit_qPlus_iff 3).mpr (Or.inr (Or.inl ⟨0, 2, by decide, by decide⟩))
  · exact (isBoundedOrbit_qPlus_iff 5).mpr (Or.inr (Or.inr ⟨0, by decide⟩))

/-- Counterpart note for `symMap`: every `2 ^ m ± 1` (`m ≥ 1`) is a terminal number whose orbit
reaches `0`. -/
theorem symMap_two_pow_pm_one_reaches_zero {m : ℕ} (hm : 1 ≤ m) :
    (∃ i : ℕ, symMap^[i] (2 ^ m + 1) = 0) ∧ (∃ i : ℕ, symMap^[i] (2 ^ m - 1) = 0) :=
  ⟨symMap_reaches_zero_of_isTerminalSym ((isTerminalSym_def _).mpr ⟨m, hm, Or.inl rfl⟩),
    symMap_reaches_zero_of_isTerminalSym ((isTerminalSym_def _).mpr ⟨m, hm, Or.inr rfl⟩)⟩

end Papers.arxiv_2610_10660
