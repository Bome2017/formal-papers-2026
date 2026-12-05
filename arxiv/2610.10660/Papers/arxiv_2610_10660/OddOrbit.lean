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

public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2610_10660.Defs

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Term Orbit Sequences, Orbit Dichotomy, and Diophantine Reduction

This module formalizes under standard Lean axioms the sequence of odd terms along forward orbits of
$Q_-$, $Q_+$, and $S$, invariance of divisibility by the initial odd part, the bounded-vs-divergent
orbit dichotomy, concrete exceptional odd parts, and the first-terminal-step reduction to the
exponential Diophantine equation $k(2^j k + \varepsilon) = 2^m + \delta$ from `arXiv:2610.10660`.

## Main declarations

* `Papers.arxiv_2610_10660.oddTermSeqMinus`, `Papers.arxiv_2610_10660.oddTermSeqPlus`,
  `Papers.arxiv_2610_10660.oddTermSeqSym`: sequences $(y_r)_{r \ge 0}$ of odd terms in order of
  occurrence along orbits of `qMinus`, `qPlus`, and `symMap`.
* `Papers.arxiv_2610_10660.oddPart_dvd_qMinus_iterate`,
  `Papers.arxiv_2610_10660.oddPart_dvd_qPlus_iterate`: divisibility of every orbit term by
  `oddPart x₀` under `qMinus` and `qPlus`.
* `Papers.arxiv_2610_10660.qMinus_orbit_dichotomy`,
  `Papers.arxiv_2610_10660.qPlus_orbit_dichotomy`,
  `Papers.arxiv_2610_10660.symMap_orbit_dichotomy`: orbit dichotomy when `1 < oddPart x₀`.
* `Papers.arxiv_2610_10660.isBoundedOrbit_qMinus_iff_exists_terminal`,
  `Papers.arxiv_2610_10660.isBoundedOrbit_qPlus_iff_exists_terminal`,
  `Papers.arxiv_2610_10660.isBoundedOrbit_symMap_iff_exists_terminal`: equivalence between
  orbit boundedness and hitting a terminal number when `1 < oddPart x₀`.
* `Papers.arxiv_2610_10660.isExceptionalOddPart_qPlus_five`,
  `Papers.arxiv_2610_10660.isExceptionalOddPart_symMap_eleven`,
  `Papers.arxiv_2610_10660.isExceptionalOddPart_symMap_twentyThree`,
  `Papers.arxiv_2610_10660.isExceptionalOddPart_symMap_181`: exceptional odd parts of `qPlus`
  and `symMap`.
* `Papers.arxiv_2610_10660.qMinus_reduction`,
  `Papers.arxiv_2610_10660.qPlus_reduction`,
  `Papers.arxiv_2610_10660.symMap_reduction`: reduction of non-terminal bounded odd parts to a
  solution of $k(2^j k + \varepsilon) = 2^m + \delta$ with $j, m \ge 1$ and odd $k \ge 3$.

## Source correspondence

* `main.tex`, Section 1 (`sec: intro`, line 144, Table 1
  `tab: maps`): exceptional odd parts $5$ (for $Q_+$) and $11, 23, 181$ (for $S$).
* `main.tex`, Section 2 (`sec: odd terms`, lines 210–254):
  Lemma 2 (`lem: orbit`, Equation `(8)` `eq: odd terms`) and Lemma 3 (`lem: reduction`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10660

private theorem iterate_padicValNat_eq_oddPart {f : ℕ → ℕ} (hf : ∀ n, Even n → f n = n / 2)
    (x₀ : ℕ) : f^[padicValNat 2 x₀] x₀ = oddPart x₀ := by
  have h := iterate_two_pow_mul_self hf (padicValNat 2 x₀) (oddPart x₀)
  rwa [two_pow_padicValNat_mul_oddPart] at h

private theorem not_isTerminalSym_of_lt {y B : ℕ} (hpow : y + 1 < 2 ^ B)
    (hchk : ∀ m ∈ Finset.range B, 1 ≤ m → y ≠ 2 ^ m + 1 ∧ y ≠ 2 ^ m - 1) :
    ¬ IsTerminalSym y := by
  rw [isTerminalSym_def]
  rintro ⟨m, hm, heq | heq⟩ <;> by_cases hlt : m < B
  · exact (hchk m (Finset.mem_range.mpr hlt) hm).1 heq
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show B ≤ m by omega); omega
  · exact (hchk m (Finset.mem_range.mpr hlt) hm).2 heq
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show B ≤ m by omega); omega

/-- `5` is an exceptional odd part of `qPlus`, entering the `4`-cycle through `15 = 2 ^ 4 - 1`. -/
theorem isExceptionalOddPart_qPlus_five : IsExceptionalOddPart qPlus IsTerminalPlus 5 := by
  rw [isExceptionalOddPart_def, isTerminalPlus_def]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨m, hm, heq⟩; by_cases hlt : m < 3
    · exact (by decide : ∀ n ∈ Finset.range 3, 1 ≤ n → 5 ≠ 2 ^ n - 1) m
        (Finset.mem_range.mpr hlt) hm heq
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ m by omega); omega
  · have h5 : qPlus^[1] 5 = 2 ^ 4 - 1 := by
      rw [Function.iterate_one, qPlus_of_odd (by decide)]; decide
    refine isBoundedOrbit_of_isPeriodicPt_iterate (k := 1) (m := 4) (by decide) ?_
    rw [h5]; exact qPlus_isPeriodicPt_terminal (by decide)

/-! ### Sequences of odd terms, orbit dichotomy, and reduction to the Diophantine equation -/

/-- Operator advancing an odd number `y ≥ 3` to the next odd iterate under `qMinus`. -/
def nextOddMinus (y : ℕ) : ℕ := qMinus^[decompJMinus y] y
/-- Sequence `(y_r)_{r ≥ 0}` of odd terms of the orbit of `x₀` under `qMinus`. -/
def oddTermSeqMinus (x₀ r : ℕ) : ℕ := nextOddMinus^[r] (oddPart x₀)
/-- Strictly increasing orbit indices `i_r` where `qMinus^[i_r] x₀ = oddTermSeqMinus x₀ r`. -/
def oddTermIdxMinus (x₀ : ℕ) : ℕ → ℕ
  | 0 => padicValNat 2 x₀
  | r + 1 => oddTermIdxMinus x₀ r + decompJMinus (oddTermSeqMinus x₀ r)
/-- Operator advancing an odd number `y` to the next odd iterate under `qPlus`. -/
def nextOddPlus (y : ℕ) : ℕ := qPlus^[decompJPlus y] y
/-- Sequence `(y_r)_{r ≥ 0}` of odd terms of the orbit of `x₀` under `qPlus`. -/
def oddTermSeqPlus (x₀ r : ℕ) : ℕ := nextOddPlus^[r] (oddPart x₀)
/-- Strictly increasing orbit indices `i_r` where `qPlus^[i_r] x₀ = oddTermSeqPlus x₀ r`. -/
def oddTermIdxPlus (x₀ : ℕ) : ℕ → ℕ
  | 0 => padicValNat 2 x₀
  | r + 1 => oddTermIdxPlus x₀ r + decompJPlus (oddTermSeqPlus x₀ r)
/-- Operator advancing an odd number `y ≥ 3` to the next odd iterate under `symMap`. -/
def nextOddSym (y : ℕ) : ℕ := symMap^[decompJSym y + 1] y
/-- Sequence `(y_r)_{r ≥ 0}` of odd terms of the orbit of `x₀` under `symMap`. -/
def oddTermSeqSym (x₀ r : ℕ) : ℕ := nextOddSym^[r] (oddPart x₀)
/-- Orbit indices `i_r` satisfying `symMap^[i_r] x₀ = oddTermSeqSym x₀ r`. -/
def oddTermIdxSym (x₀ : ℕ) : ℕ → ℕ
  | 0 => padicValNat 2 x₀
  | r + 1 => oddTermIdxSym x₀ r + (decompJSym (oddTermSeqSym x₀ r) + 1)

/-- Initial term of `oddTermSeqMinus`. -/
@[simp] theorem oddTermSeqMinus_zero (x₀ : ℕ) : oddTermSeqMinus x₀ 0 = oddPart x₀ := by rfl
/-- Step recurrence of `oddTermSeqMinus`. -/
theorem oddTermSeqMinus_succ (x₀ r : ℕ) :
    oddTermSeqMinus x₀ (r + 1) = nextOddMinus (oddTermSeqMinus x₀ r) :=
  Function.iterate_succ_apply' nextOddMinus r (oddPart x₀)
/-- Initial term of `oddTermSeqPlus`. -/
@[simp] theorem oddTermSeqPlus_zero (x₀ : ℕ) : oddTermSeqPlus x₀ 0 = oddPart x₀ := by rfl
/-- Step recurrence of `oddTermSeqPlus`. -/
theorem oddTermSeqPlus_succ (x₀ r : ℕ) :
    oddTermSeqPlus x₀ (r + 1) = nextOddPlus (oddTermSeqPlus x₀ r) :=
  Function.iterate_succ_apply' nextOddPlus r (oddPart x₀)
/-- Initial term of `oddTermSeqSym`. -/
@[simp] theorem oddTermSeqSym_zero (x₀ : ℕ) : oddTermSeqSym x₀ 0 = oddPart x₀ := by rfl
/-- Step recurrence of `oddTermSeqSym`. -/
theorem oddTermSeqSym_succ (x₀ r : ℕ) :
    oddTermSeqSym x₀ (r + 1) = nextOddSym (oddTermSeqSym x₀ r) :=
  Function.iterate_succ_apply' nextOddSym r (oddPart x₀)

/-- `qMinus^[oddTermIdxMinus x₀ r] x₀` equals `oddTermSeqMinus x₀ r` for every `r`. -/
theorem qMinus_iterate_oddTermIdxMinus (x₀ r : ℕ) :
    qMinus^[oddTermIdxMinus x₀ r] x₀ = oddTermSeqMinus x₀ r := by
  induction r with
  | zero => exact iterate_padicValNat_eq_oddPart (fun _ ↦ qMinus_of_even) x₀
  | succ r ih => rw [oddTermIdxMinus, add_comm, Function.iterate_add_apply, ih,
      oddTermSeqMinus_succ, nextOddMinus]
/-- `qPlus^[oddTermIdxPlus x₀ r] x₀` equals `oddTermSeqPlus x₀ r` for every `r`. -/
theorem qPlus_iterate_oddTermIdxPlus (x₀ r : ℕ) :
    qPlus^[oddTermIdxPlus x₀ r] x₀ = oddTermSeqPlus x₀ r := by
  induction r with
  | zero => exact iterate_padicValNat_eq_oddPart (fun _ ↦ qPlus_of_even) x₀
  | succ r ih => rw [oddTermIdxPlus, add_comm, Function.iterate_add_apply, ih,
      oddTermSeqPlus_succ, nextOddPlus]
/-- `symMap^[oddTermIdxSym x₀ r] x₀` equals `oddTermSeqSym x₀ r` for every `r`. -/
theorem symMap_iterate_oddTermIdxSym (x₀ r : ℕ) :
    symMap^[oddTermIdxSym x₀ r] x₀ = oddTermSeqSym x₀ r := by
  induction r with
  | zero => exact iterate_padicValNat_eq_oddPart (fun _ ↦ symMap_of_even) x₀
  | succ r ih => rw [oddTermIdxSym, add_comm, Function.iterate_add_apply, ih,
      oddTermSeqSym_succ, nextOddSym]

private theorem dvd_iterate_of_halving_and_mul {f : ℕ → ℕ}
    (hev : ∀ n, Even n → f n = n / 2) (hodd : ∀ n, Odd n → n ∣ f n)
    {d x₀ : ℕ} (hd : Odd d) (hdx : d ∣ x₀) (i : ℕ) : d ∣ f^[i] x₀ := by
  induction i with
  | zero => exact hdx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases hn : Even (f^[i] x₀)
    · rw [hev _ hn]; rcases even_iff_two_dvd.mp hn with ⟨m, hm⟩
      rw [hm, Nat.mul_div_right _ (by positivity)]
      exact (Nat.Coprime.symm hd.coprime_two_left).dvd_of_dvd_mul_left (hm ▸ ih)
    · exact dvd_trans ih (hodd _ (Nat.not_even_iff_odd.mp hn))

/-- Any odd divisor `d` of `x₀` divides every iterate `qMinus^[i] x₀`. -/
theorem dvd_qMinus_iterate_of_odd_dvd {d x₀ : ℕ} (hd : Odd d) (hdx : d ∣ x₀) (i : ℕ) :
    d ∣ qMinus^[i] x₀ :=
  dvd_iterate_of_halving_and_mul (fun _ ↦ qMinus_of_even) (fun n hn ↦ by
    rcases hn with ⟨m, hm⟩; refine ⟨m, ?_⟩
    rw [qMinus_of_odd ⟨m, hm⟩, show n - 1 = 2 * m by omega,
      show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_right _ (by positivity)]) hd hdx i
/-- Any odd divisor `d` of `x₀` divides every iterate `qPlus^[i] x₀`. -/
theorem dvd_qPlus_iterate_of_odd_dvd {d x₀ : ℕ} (hd : Odd d) (hdx : d ∣ x₀) (i : ℕ) :
    d ∣ qPlus^[i] x₀ :=
  dvd_iterate_of_halving_and_mul (fun _ ↦ qPlus_of_even) (fun n hn ↦ by
    rcases hn with ⟨m, hm⟩; refine ⟨m + 1, ?_⟩
    rw [qPlus_of_odd ⟨m, hm⟩, show n + 1 = 2 * (m + 1) by omega,
      show n * (2 * (m + 1)) = 2 * (n * (m + 1)) by ring,
      Nat.mul_div_right _ (by positivity)]) hd hdx i
/-- For `x₀ ≥ 1`, `oddPart x₀` divides every iterate `qMinus^[i] x₀`. -/
theorem oddPart_dvd_qMinus_iterate {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    oddPart x₀ ∣ qMinus^[i] x₀ :=
  dvd_qMinus_iterate_of_odd_dvd (odd_oddPart hx₀) (oddPart_dvd x₀) i
/-- For `x₀ ≥ 1`, `oddPart x₀` divides every iterate `qPlus^[i] x₀`. -/
theorem oddPart_dvd_qPlus_iterate {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    oddPart x₀ ∣ qPlus^[i] x₀ :=
  dvd_qPlus_iterate_of_odd_dvd (odd_oddPart hx₀) (oddPart_dvd x₀) i

private theorem even_iterate_lt_padicValNat {f : ℕ → ℕ} (hf : ∀ n, Even n → f n = n / 2)
    {x₀ i : ℕ} (hi : i < padicValNat 2 x₀) : Even (f^[i] x₀) := by
  have h := iterate_two_pow_mul hf (padicValNat 2 x₀) (oddPart x₀) i hi.le
  rw [two_pow_padicValNat_mul_oddPart] at h
  rw [h, show padicValNat 2 x₀ - i = (padicValNat 2 x₀ - i - 1) + 1 by omega,
    Nat.pow_succ', Nat.mul_assoc]
  exact even_two_mul _

private theorem exists_interval_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) {i : ℕ}
    (hi : g 0 ≤ i) : ∃ r : ℕ, g r ≤ i ∧ i < g (r + 1) := by
  induction i with
  | zero => have hg01 : g 0 < g (0 + 1) := hg (by decide); exact ⟨0, by omega, by omega⟩
  | succ i ih =>
    by_cases hle : g 0 ≤ i
    · rcases ih hle with ⟨r, hr1, hr2⟩
      by_cases heq : i + 1 = g (r + 1)
      · have hlt_next : g (r + 1) < g ((r + 1) + 1) := hg (Nat.lt_succ_self (r + 1))
        exact ⟨r + 1, by omega, by omega⟩
      · exact ⟨r, by omega, by omega⟩
    · have hg01 : g 0 < g (0 + 1) := hg (by decide); exact ⟨0, by omega, by omega⟩

private theorem tendsto_atTop_of_idx_bound {f : ℕ → ℕ} {x₀ : ℕ} {seq idx : ℕ → ℕ}
    (hidx : StrictMono idx) (hval : ∀ r, f^[idx r] x₀ = seq r)
    (hgrow : ∀ r, seq r < seq (r + 1))
    (hmid : ∀ s i, idx s < i → i < idx (s + 1) → seq (s + 1) ≤ f^[i] x₀) :
    Filter.Tendsto (fun i : ℕ ↦ f^[i] x₀) Filter.atTop Filter.atTop := by
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ hgrow
  have hge : ∀ r : ℕ, r ≤ seq r := fun r ↦ by
    induction r with | zero => exact Nat.zero_le _ | succ r ih => have := hgrow r; omega
  rw [Filter.tendsto_atTop]; intro B; rw [Filter.eventually_atTop]
  refine ⟨idx B, fun i hi ↦ ?_⟩
  rcases exists_interval_of_strictMono hidx
    (le_trans (hidx.monotone (Nat.zero_le B)) hi) with ⟨s, hs1, hs2⟩
  have hBs : B ≤ s := by
    by_contra hlt; have hle := hidx.monotone (show s + 1 ≤ B by omega); omega
  have hys : B ≤ seq s := le_trans (hge B) (hmono.monotone hBs)
  by_cases heq : i = idx s
  · subst heq; rw [hval]; exact hys
  · exact le_trans (le_trans hys (hgrow s).le) (hmid s i (by omega) hs2)

private theorem odd_iterate_iff_of_idx {f : ℕ → ℕ} {x₀ : ℕ} {seq idx : ℕ → ℕ}
    (hf_ev : ∀ n, Even n → f n = n / 2) (hidx0 : idx 0 = padicValNat 2 x₀)
    (hmono : StrictMono idx) (hval : ∀ r, f^[idx r] x₀ = seq r) (hseq_odd : ∀ r, Odd (seq r))
    (hmid_ev : ∀ r d, 0 < d → idx r + d < idx (r + 1) → Even (f^[d] (seq r))) (i : ℕ) :
    Odd (f^[i] x₀) ↔ ∃ r : ℕ, idx r = i := by
  refine ⟨fun hodd ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [← hr, hval]; exact hseq_odd r⟩
  have hge0 : idx 0 ≤ i := by
    by_contra hlt; exact Nat.not_even_iff_odd.mpr hodd
      (even_iterate_lt_padicValNat hf_ev (by omega))
  rcases exists_interval_of_strictMono hmono hge0 with ⟨r, hr1, hr2⟩
  rcases eq_or_ne (idx r) i with heq | hne
  · exact ⟨r, heq⟩
  · exfalso
    rw [show i = (i - idx r) + idx r by omega, Function.iterate_add_apply, hval] at hodd
    exact Nat.not_even_iff_odd.mpr hodd (hmid_ev r (i - idx r) (by omega) (by omega))

private theorem exists_least_pos_of_not_zero {P : ℕ → Prop} (h0 : ¬ P 0) (hex : ∃ r, P r) :
    ∃ r : ℕ, 1 ≤ r ∧ P r ∧ ∀ t < r, ¬ P t := by
  classical
  have hr : P (Nat.find hex) := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := fun hr0 ↦ h0 (hr0 ▸ hr)
  exact ⟨Nat.find hex, by omega, hr, fun t ht ↦ Nat.find_min hex ht⟩

/-- Invariants of `oddTermSeqMinus x₀` when `1 < oddPart x₀`. -/
theorem oddTermSeqMinus_odd_and_three_le {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (r : ℕ) :
    Odd (oddTermSeqMinus x₀ r) ∧ 3 ≤ oddTermSeqMinus x₀ r := by
  induction r with
  | zero => exact ⟨odd_oddPart hx₀, (one_lt_oddPart_iff_three_le hx₀).mp hq⟩
  | succ r ih => rw [oddTermSeqMinus_succ, nextOddMinus]; exact
      ⟨(qMinus_odd_step ih.2 ih.1).2.2.2.1, (qMinus_odd_step ih.2 ih.1).2.2.2.2.1⟩

/-- Recurrence equation `y_{r+1} = k_r * (2 ^ j_r * k_r + 1)` for `oddTermSeqMinus`. -/
theorem oddTermSeqMinus_eq_formula {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (r : ℕ) :
    let y := oddTermSeqMinus x₀ r
    oddTermSeqMinus x₀ (r + 1) =
      decompKMinus y * (2 ^ decompJMinus y * decompKMinus y + 1) := by
  rcases oddTermSeqMinus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
  rw [oddTermSeqMinus_succ, nextOddMinus]; exact (qMinus_odd_step h3 ho).2.1

/-- Strict monotonicity of `oddTermIdxMinus x₀` when `1 < oddPart x₀`. -/
theorem strictMono_oddTermIdxMinus {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    StrictMono (oddTermIdxMinus x₀) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rcases oddTermSeqMinus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
    have hj := (decompMinus_spec h3 ho).1; rw [oddTermIdxMinus]; omega

/-- Under `qMinus` with `1 < oddPart x₀`, `oddTermIdxMinus x₀` enumerates all odd-term indices of
the orbit in exact order of occurrence. -/
theorem odd_qMinus_iterate_iff {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (i : ℕ) :
    Odd (qMinus^[i] x₀) ↔ ∃ r : ℕ, oddTermIdxMinus x₀ r = i :=
  odd_iterate_iff_of_idx (seq := oddTermSeqMinus x₀) (idx := oddTermIdxMinus x₀)
    (fun _ ↦ qMinus_of_even) rfl (strictMono_oddTermIdxMinus hx₀ hq)
    (qMinus_iterate_oddTermIdxMinus x₀) (fun r ↦ (oddTermSeqMinus_odd_and_three_le hx₀ hq r).1)
    (fun r d hd hlt ↦ by
      rw [oddTermIdxMinus] at hlt
      rcases oddTermSeqMinus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
      exact ((qMinus_odd_step h3 ho).2.2.1 d hd (by omega)).2) i

/-- Invariants of `oddTermSeqPlus x₀` when `1 < oddPart x₀`. -/
theorem oddTermSeqPlus_odd_and_three_le {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (r : ℕ) :
    Odd (oddTermSeqPlus x₀ r) ∧ 3 ≤ oddTermSeqPlus x₀ r := by
  induction r with
  | zero => exact ⟨odd_oddPart hx₀, (one_lt_oddPart_iff_three_le hx₀).mp hq⟩
  | succ r ih => rw [oddTermSeqPlus_succ, nextOddPlus]; exact
      ⟨(qPlus_odd_step ih.2 ih.1).2.2.2.1, (qPlus_odd_step ih.2 ih.1).2.2.2.2.1⟩

/-- Recurrence equation `y_{r+1} = k_r * (2 ^ j_r * k_r - 1)` for `oddTermSeqPlus`. -/
theorem oddTermSeqPlus_eq_formula {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (r : ℕ) :
    let y := oddTermSeqPlus x₀ r
    oddTermSeqPlus x₀ (r + 1) =
      decompKPlus y * (2 ^ decompJPlus y * decompKPlus y - 1) := by
  rcases oddTermSeqPlus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
  rw [oddTermSeqPlus_succ, nextOddPlus]; exact (qPlus_odd_step h3 ho).2.1

/-- Strict monotonicity of `oddTermIdxPlus x₀` when `1 < oddPart x₀`. -/
theorem strictMono_oddTermIdxPlus {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    StrictMono (oddTermIdxPlus x₀) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rcases oddTermSeqPlus_odd_and_three_le hx₀ hq r with ⟨ho, _⟩
    have hj := (decompPlus_spec ho).1; rw [oddTermIdxPlus]; omega

/-- Under `qPlus` with `1 < oddPart x₀`, `oddTermIdxPlus x₀` enumerates all odd-term indices of
the orbit in exact order of occurrence. -/
theorem odd_qPlus_iterate_iff {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) (i : ℕ) :
    Odd (qPlus^[i] x₀) ↔ ∃ r : ℕ, oddTermIdxPlus x₀ r = i :=
  odd_iterate_iff_of_idx (seq := oddTermSeqPlus x₀) (idx := oddTermIdxPlus x₀)
    (fun _ ↦ qPlus_of_even) rfl (strictMono_oddTermIdxPlus hx₀ hq)
    (qPlus_iterate_oddTermIdxPlus x₀) (fun r ↦ (oddTermSeqPlus_odd_and_three_le hx₀ hq r).1)
    (fun r d hd hlt ↦ by
      rw [oddTermIdxPlus] at hlt
      rcases oddTermSeqPlus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
      exact ((qPlus_odd_step h3 ho).2.2.1 d hd (by omega)).2) i

/-- Strict monotonicity of `oddTermIdxSym x₀` for any `x₀`. -/
theorem strictMono_oddTermIdxSym (x₀ : ℕ) : StrictMono (oddTermIdxSym x₀) :=
  strictMono_nat_of_lt_succ fun r ↦ by rw [oddTermIdxSym]; omega

/-- Recurrence equation `y_{r+1} = k_r * |2 ^ j_r * k_r + ε_r|` for `oddTermSeqSym` whenever
`oddTermSeqSym x₀ r ≥ 3` is odd. -/
theorem oddTermSeqSym_eq_formula {x₀ r : ℕ} (h3 : 3 ≤ oddTermSeqSym x₀ r)
    (ho : Odd (oddTermSeqSym x₀ r)) :
    let y := oddTermSeqSym x₀ r
    oddTermSeqSym x₀ (r + 1) =
      decompKSym y * Int.natAbs ((2 : ℤ) ^ decompJSym y * (decompKSym y : ℤ) + decompEpsSym y) ∧
      (oddTermSeqSym x₀ (r + 1) : ℤ) =
        (decompKSym y : ℤ) * ((2 : ℤ) ^ decompJSym y * (decompKSym y : ℤ) + decompEpsSym y) ∧
      Odd (oddTermSeqSym x₀ (r + 1)) := by
  rw [oddTermSeqSym_succ, nextOddSym]
  have hstep := symMap_odd_step h3 ho
  exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.2.1⟩

private theorem symMap_iterate_zero (n : ℕ) : symMap^[n] 0 = 0 := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, symMap_zero]

private theorem oddTermSeqSym_zero_after_one {x₀ r : ℕ} (h1 : oddTermSeqSym x₀ r = 1) (d : ℕ) :
    symMap^[d + 1] (oddTermSeqSym x₀ r) = 0 := by
  rw [h1, Function.iterate_succ_apply, symMap_one, symMap_iterate_zero]

private theorem oddTermSeqSym_state {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (r : ℕ) :
    (Odd (oddTermSeqSym x₀ r) ∧ 3 ≤ oddTermSeqSym x₀ r) ∨
      oddTermSeqSym x₀ r = 1 ∨ oddTermSeqSym x₀ r = 0 := by
  induction r with
  | zero =>
    rcases odd_oddPart hx₀ with ⟨m, hm⟩; by_cases hm0 : m = 0
    · exact Or.inr (Or.inl (by simp [oddTermSeqSym_zero, hm, hm0]))
    · exact Or.inl ⟨⟨m, by simp [oddTermSeqSym_zero, hm]⟩, by simp [oddTermSeqSym_zero]; omega⟩
  | succ r ih =>
    rcases ih with ⟨ho, h3⟩ | h1 | h0
    · rcases (oddTermSeqSym_eq_formula h3 ho).2.2 with ⟨m, hm⟩; by_cases hm0 : m = 0
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl ⟨⟨m, hm⟩, by omega⟩
    · exact Or.inr (Or.inr (by
        rw [oddTermSeqSym_succ, nextOddSym]; exact oddTermSeqSym_zero_after_one h1 _))
    · exact Or.inr (Or.inr (by rw [oddTermSeqSym_succ, nextOddSym, h0, symMap_iterate_zero]))

/-- Every odd iterate in the `symMap` orbit of `x₀ ≥ 1` occurs at some `oddTermIdxSym x₀ r`. -/
theorem odd_symMap_iterate_iff {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    Odd (symMap^[i] x₀) ↔ ∃ r : ℕ, oddTermIdxSym x₀ r = i ∧ Odd (oddTermSeqSym x₀ r) := by
  refine ⟨fun hodd ↦ ?_, fun ⟨r, hr, ho⟩ ↦ by rwa [← hr, symMap_iterate_oddTermIdxSym]⟩
  have hge0 : oddTermIdxSym x₀ 0 ≤ i := by
    by_contra hlt; exact Nat.not_even_iff_odd.mpr hodd
      (even_iterate_lt_padicValNat (fun _ ↦ symMap_of_even) (by simpa [oddTermIdxSym] using hlt))
  rcases exists_interval_of_strictMono (strictMono_oddTermIdxSym x₀) hge0 with ⟨r, hr1, hr2⟩
  rcases eq_or_ne (oddTermIdxSym x₀ r) i with heq | hne
  · exact ⟨r, heq, by rwa [← symMap_iterate_oddTermIdxSym, heq]⟩
  · exfalso
    have hd_le : i - oddTermIdxSym x₀ r ≤ decompJSym (oddTermSeqSym x₀ r) := by
      simp only [oddTermIdxSym] at hr2; omega
    rw [show i = (i - oddTermIdxSym x₀ r) + oddTermIdxSym x₀ r by omega,
      Function.iterate_add_apply, symMap_iterate_oddTermIdxSym] at hodd
    rcases oddTermSeqSym_state hx₀ r with ⟨ho, h3⟩ | h1 | h0
    · exact Nat.not_even_iff_odd.mpr hodd ((symMap_odd_step h3 ho).2.2.2.2.1 _ (by omega) hd_le).2
    · rw [show i - oddTermIdxSym x₀ r = (i - oddTermIdxSym x₀ r - 1) + 1 by omega,
        oddTermSeqSym_zero_after_one h1] at hodd
      exact Nat.not_even_iff_odd.mpr hodd Even.zero
    · rw [h0, symMap_iterate_zero] at hodd; exact Nat.not_even_iff_odd.mpr hodd Even.zero

/-- Equivalence between an odd orbit iterate being terminal and some `oddTermSeqSym x₀ r` being
terminal. -/
theorem exists_odd_isTerminalSym_iff {x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    (∃ i : ℕ, Odd (symMap^[i] x₀) ∧ IsTerminalSym (symMap^[i] x₀)) ↔
      ∃ r : ℕ, IsTerminalSym (oddTermSeqSym x₀ r) := by
  refine ⟨fun ⟨i, ho, ht⟩ ↦ ?_, fun ⟨r, ht⟩ ↦ ?_⟩
  · rcases (odd_symMap_iterate_iff hx₀ i).mp ho with ⟨r, rfl, _⟩
    rw [symMap_iterate_oddTermIdxSym] at ht; exact ⟨r, ht⟩
  · exact ⟨oddTermIdxSym x₀ r, by rw [symMap_iterate_oddTermIdxSym]; exact ht.odd_and_one_le.1,
      by rwa [symMap_iterate_oddTermIdxSym]⟩

/-- Whenever `oddTermSeqSym x₀ t` has not yet reached a terminal number up to `r`, every preceding
term is odd, at least `3`, and has `3 ≤ decompKSym`. -/
theorem oddTermSeqSym_before_terminal {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) {r : ℕ}
    (hnot : ∀ t ≤ r, ¬ IsTerminalSym (oddTermSeqSym x₀ t)) :
    Odd (oddTermSeqSym x₀ r) ∧ 3 ≤ oddTermSeqSym x₀ r ∧
      3 ≤ decompKSym (oddTermSeqSym x₀ r) ∧
      oddTermSeqSym x₀ r < oddTermSeqSym x₀ (r + 1) := by
  induction r with
  | zero =>
    have ho : Odd (oddTermSeqSym x₀ 0) := odd_oddPart hx₀
    have h3 : 3 ≤ oddTermSeqSym x₀ 0 := (one_lt_oddPart_iff_three_le hx₀).mp hq
    have hk3 := three_le_decompKSym_of_not_isTerminalSym h3 ho (hnot 0 le_rfl)
    exact ⟨ho, h3, hk3,
      by simpa [oddTermSeqSym_succ, nextOddSym] using ((symMap_odd_step h3 ho).2.2.2.2.2.2 hk3).1⟩
  | succ r ih =>
    rcases ih (fun t ht ↦ hnot t (Nat.le_succ_of_le ht)) with ⟨ho_r, h3_r, _, hlt_r⟩
    have ho_s : Odd (oddTermSeqSym x₀ (r + 1)) := (oddTermSeqSym_eq_formula h3_r ho_r).2.2
    have h3_s : 3 ≤ oddTermSeqSym x₀ (r + 1) := by omega
    have hk3_s := three_le_decompKSym_of_not_isTerminalSym h3_s ho_s (hnot (r + 1) le_rfl)
    exact ⟨ho_s, h3_s, hk3_s, by simpa [oddTermSeqSym_succ, nextOddSym] using
      ((symMap_odd_step h3_s ho_s).2.2.2.2.2.2 hk3_s).1⟩

/-- Orbit dichotomy for `qMinus` when `1 < oddPart x₀`: either some odd term `y_r` is a terminal
number `2 ^ m + 1` and the orbit enters its `m`-cycle, or `decompKMinus y_r ≥ 3` for all `r` and
the orbit tends to infinity. -/
theorem qMinus_orbit_dichotomy {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    (∃ r m : ℕ, 1 ≤ m ∧ oddTermSeqMinus x₀ r = 2 ^ m + 1 ∧
      qMinus^[oddTermIdxMinus x₀ r] x₀ = 2 ^ m + 1 ∧
      Function.IsPeriodicPt qMinus m (qMinus^[oddTermIdxMinus x₀ r] x₀) ∧
      Function.minimalPeriod qMinus (qMinus^[oddTermIdxMinus x₀ r] x₀) = m) ∨
    ((∀ r : ℕ, ¬ IsTerminalMinus (oddTermSeqMinus x₀ r) ∧
        3 ≤ decompKMinus (oddTermSeqMinus x₀ r) ∧
        oddTermSeqMinus x₀ r < oddTermSeqMinus x₀ (r + 1)) ∧
      Filter.Tendsto (fun i : ℕ ↦ qMinus^[i] x₀) Filter.atTop Filter.atTop) := by
  by_cases hterm : ∃ r : ℕ, IsTerminalMinus (oddTermSeqMinus x₀ r)
  · left; rcases hterm with ⟨r, hterm_r⟩; rw [isTerminalMinus_def] at hterm_r
    rcases hterm_r with ⟨m, hm, heq⟩; have hidx := qMinus_iterate_oddTermIdxMinus x₀ r
    exact ⟨r, m, hm, heq, hidx.trans heq, by rw [hidx, heq]; exact qMinus_isPeriodicPt_terminal hm,
      by rw [hidx, heq]; exact qMinus_minimalPeriod_terminal hm⟩
  · right
    have hgrow : ∀ r : ℕ, ¬ IsTerminalMinus (oddTermSeqMinus x₀ r) ∧
        3 ≤ decompKMinus (oddTermSeqMinus x₀ r) ∧
        oddTermSeqMinus x₀ r < oddTermSeqMinus x₀ (r + 1) := fun r ↦ by
      rcases oddTermSeqMinus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
      have hnt : ¬ IsTerminalMinus (oddTermSeqMinus x₀ r) := fun hr ↦ hterm ⟨r, hr⟩
      have hk3 := three_le_decompKMinus_of_not_isTerminalMinus h3 ho hnt
      exact ⟨hnt, hk3,
        by simpa [oddTermSeqMinus_succ, nextOddMinus] using (qMinus_odd_step h3 ho).2.2.2.2.2 hk3⟩
    refine ⟨hgrow, tendsto_atTop_of_idx_bound (strictMono_oddTermIdxMinus hx₀ hq)
      (qMinus_iterate_oddTermIdxMinus x₀) (fun r ↦ (hgrow r).2.2) fun s i hs1 hs2 ↦ ?_⟩
    simp only [oddTermIdxMinus] at hs2
    rw [show i = (i - oddTermIdxMinus x₀ s) + oddTermIdxMinus x₀ s by omega,
      Function.iterate_add_apply, qMinus_iterate_oddTermIdxMinus]
    rcases oddTermSeqMinus_odd_and_three_le hx₀ hq s with ⟨ho, h3⟩
    rw [((qMinus_odd_step h3 ho).2.2.1 _ (by omega) (by omega)).1,
      ← oddTermSeqMinus_eq_formula hx₀ hq s]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

/-- Orbit dichotomy for `qPlus` when `1 < oddPart x₀`: either some odd term `y_r` is a terminal
number `2 ^ m - 1` (`m ≥ 2`) and the orbit enters its `m`-cycle, or `decompKPlus y_r ≥ 3` for all
`r` and the orbit tends to infinity. -/
theorem qPlus_orbit_dichotomy {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    (∃ r m : ℕ, 2 ≤ m ∧ oddTermSeqPlus x₀ r = 2 ^ m - 1 ∧
      qPlus^[oddTermIdxPlus x₀ r] x₀ = 2 ^ m - 1 ∧
      Function.IsPeriodicPt qPlus m (qPlus^[oddTermIdxPlus x₀ r] x₀) ∧
      Function.minimalPeriod qPlus (qPlus^[oddTermIdxPlus x₀ r] x₀) = m) ∨
    ((∀ r : ℕ, ¬ IsTerminalPlus (oddTermSeqPlus x₀ r) ∧
        3 ≤ decompKPlus (oddTermSeqPlus x₀ r) ∧
        oddTermSeqPlus x₀ r < oddTermSeqPlus x₀ (r + 1)) ∧
      Filter.Tendsto (fun i : ℕ ↦ qPlus^[i] x₀) Filter.atTop Filter.atTop) := by
  by_cases hterm : ∃ r : ℕ, IsTerminalPlus (oddTermSeqPlus x₀ r)
  · left; rcases hterm with ⟨r, hterm_r⟩; rw [isTerminalPlus_def] at hterm_r
    rcases hterm_r with ⟨m, hm, heq⟩
    have h3 := (oddTermSeqPlus_odd_and_three_le hx₀ hq r).2
    have hm2 : 2 ≤ m := by rcases eq_or_ne m 1 with rfl | hne <;> omega
    have hidx := qPlus_iterate_oddTermIdxPlus x₀ r
    exact ⟨r, m, hm2, heq, hidx.trans heq, by rw [hidx, heq]; exact qPlus_isPeriodicPt_terminal hm,
      by rw [hidx, heq]; exact qPlus_minimalPeriod_terminal hm⟩
  · right
    have hgrow : ∀ r : ℕ, ¬ IsTerminalPlus (oddTermSeqPlus x₀ r) ∧
        3 ≤ decompKPlus (oddTermSeqPlus x₀ r) ∧
        oddTermSeqPlus x₀ r < oddTermSeqPlus x₀ (r + 1) := fun r ↦ by
      rcases oddTermSeqPlus_odd_and_three_le hx₀ hq r with ⟨ho, h3⟩
      have hnt : ¬ IsTerminalPlus (oddTermSeqPlus x₀ r) := fun hr ↦ hterm ⟨r, hr⟩
      have hk3 := three_le_decompKPlus_of_not_isTerminalPlus ho hnt
      exact ⟨hnt, hk3,
        by simpa [oddTermSeqPlus_succ, nextOddPlus] using (qPlus_odd_step h3 ho).2.2.2.2.2 hk3⟩
    refine ⟨hgrow, tendsto_atTop_of_idx_bound (strictMono_oddTermIdxPlus hx₀ hq)
      (qPlus_iterate_oddTermIdxPlus x₀) (fun r ↦ (hgrow r).2.2) fun s i hs1 hs2 ↦ ?_⟩
    simp only [oddTermIdxPlus] at hs2
    rw [show i = (i - oddTermIdxPlus x₀ s) + oddTermIdxPlus x₀ s by omega,
      Function.iterate_add_apply, qPlus_iterate_oddTermIdxPlus]
    rcases oddTermSeqPlus_odd_and_three_le hx₀ hq s with ⟨ho, h3⟩
    rw [((qPlus_odd_step h3 ho).2.2.1 _ (by omega) (by omega)).1,
      ← oddTermSeqPlus_eq_formula hx₀ hq s]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

/-- Orbit dichotomy for `symMap` when `1 < oddPart x₀`: either some odd term `y_r ≥ 3` is a
terminal number and the orbit reaches the fixed point `0`, or `y_r ≥ 3` and `decompKSym y_r ≥ 3`
for all `r` and the orbit tends to infinity. -/
theorem symMap_orbit_dichotomy {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    (∃ r i : ℕ, 3 ≤ oddTermSeqSym x₀ r ∧ IsTerminalSym (oddTermSeqSym x₀ r) ∧
      symMap^[i] x₀ = 0) ∨
    ((∀ r : ℕ, Odd (oddTermSeqSym x₀ r) ∧ 3 ≤ oddTermSeqSym x₀ r ∧
        ¬ IsTerminalSym (oddTermSeqSym x₀ r) ∧
        3 ≤ decompKSym (oddTermSeqSym x₀ r) ∧
        oddTermSeqSym x₀ r < oddTermSeqSym x₀ (r + 1)) ∧
      Filter.Tendsto (fun i : ℕ ↦ symMap^[i] x₀) Filter.atTop Filter.atTop) := by
  classical
  by_cases hterm : ∃ r : ℕ, IsTerminalSym (oddTermSeqSym x₀ r)
  · left
    let r := Nat.find hterm
    have hr : IsTerminalSym (oddTermSeqSym x₀ r) := Nat.find_spec hterm
    have h3 : 3 ≤ oddTermSeqSym x₀ r := by
      rcases r.eq_zero_or_pos with hr0 | hr_pos
      · rw [hr0, oddTermSeqSym_zero]; exact (one_lt_oddPart_iff_three_le hx₀).mp hq
      · have hprev := oddTermSeqSym_before_terminal hx₀ hq (r := r - 1) fun t ht ↦
          Nat.find_min hterm (Nat.lt_of_le_of_lt ht (by omega))
        have hlt := hprev.2.2.2; rw [show r - 1 + 1 = r by omega] at hlt
        have := hprev.2.1; omega
    rcases symMap_reaches_zero_of_isTerminalSym hr with ⟨d, hd⟩
    exact ⟨r, d + oddTermIdxSym x₀ r, h3, hr,
      by rw [Function.iterate_add_apply, symMap_iterate_oddTermIdxSym, hd]⟩
  · right
    have hnot : ∀ r : ℕ, ¬ IsTerminalSym (oddTermSeqSym x₀ r) := fun r hr ↦ hterm ⟨r, hr⟩
    have hgrow : ∀ r : ℕ, Odd (oddTermSeqSym x₀ r) ∧ 3 ≤ oddTermSeqSym x₀ r ∧
        ¬ IsTerminalSym (oddTermSeqSym x₀ r) ∧
        3 ≤ decompKSym (oddTermSeqSym x₀ r) ∧
        oddTermSeqSym x₀ r < oddTermSeqSym x₀ (r + 1) := fun r ↦ by
      rcases oddTermSeqSym_before_terminal hx₀ hq (fun t _ ↦ hnot t) with ⟨ho, h3, hk3, hlt⟩
      exact ⟨ho, h3, hnot r, hk3, hlt⟩
    refine ⟨hgrow, tendsto_atTop_of_idx_bound (strictMono_oddTermIdxSym x₀)
      (symMap_iterate_oddTermIdxSym x₀) (fun r ↦ (hgrow r).2.2.2.2) fun s i hs1 hs2 ↦ ?_⟩
    simp only [oddTermIdxSym] at hs2
    rw [show i = (i - oddTermIdxSym x₀ s) + oddTermIdxSym x₀ s by omega,
      Function.iterate_add_apply, symMap_iterate_oddTermIdxSym]
    rcases hgrow s with ⟨ho, h3, _, _, _⟩
    rw [((symMap_odd_step h3 ho).2.2.2.2.1 _ (by omega) (by omega)).1,
      ← (oddTermSeqSym_eq_formula h3 ho).1]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

/-- For `x₀ ≥ 1` with `1 < oddPart x₀`, the `qMinus` orbit is bounded iff it hits a terminal
number `2 ^ m + 1`. -/
theorem isBoundedOrbit_qMinus_iff_exists_terminal {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    IsBoundedOrbit qMinus x₀ ↔ ∃ i : ℕ, Odd (qMinus^[i] x₀) ∧ IsTerminalMinus (qMinus^[i] x₀) := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨i, _, hterm⟩ ↦ ?_⟩
  · rcases qMinus_orbit_dichotomy hx₀ hq with ⟨r, m, hm, _, hidx, _, _⟩ | ⟨_, htend⟩
    · have ht_m : IsTerminalMinus (2 ^ m + 1) := by rw [isTerminalMinus_def]; exact ⟨m, hm, rfl⟩
      exact ⟨oddTermIdxMinus x₀ r, hidx ▸ (IsTerminalMinus.odd_and_three_le ht_m).1, hidx ▸ ht_m⟩
    · exact absurd hbdd (not_isBoundedOrbit_of_tendsto_atTop htend)
  · rw [isTerminalMinus_def] at hterm; rcases hterm with ⟨m, hm, heq⟩
    exact isBoundedOrbit_of_isPeriodicPt_iterate (k := i) (m := m) (by omega)
      (heq ▸ qMinus_isPeriodicPt_terminal hm)

/-- For `x₀ ≥ 1` with `1 < oddPart x₀`, the `qPlus` orbit is bounded iff it hits a terminal
number `2 ^ m - 1`. -/
theorem isBoundedOrbit_qPlus_iff_exists_terminal {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    IsBoundedOrbit qPlus x₀ ↔ ∃ i : ℕ, Odd (qPlus^[i] x₀) ∧ IsTerminalPlus (qPlus^[i] x₀) := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨i, _, hterm⟩ ↦ ?_⟩
  · rcases qPlus_orbit_dichotomy hx₀ hq with ⟨r, m, hm2, _, hidx, _, _⟩ | ⟨_, htend⟩
    · have hm1 : 1 ≤ m := by omega
      have ht_p : IsTerminalPlus (2 ^ m - 1) := by rw [isTerminalPlus_def]; exact ⟨m, hm1, rfl⟩
      exact ⟨oddTermIdxPlus x₀ r, hidx ▸ (IsTerminalPlus.odd_and_one_le ht_p).1, hidx ▸ ht_p⟩
    · exact absurd hbdd (not_isBoundedOrbit_of_tendsto_atTop htend)
  · rw [isTerminalPlus_def] at hterm; rcases hterm with ⟨m, hm, heq⟩
    exact isBoundedOrbit_of_isPeriodicPt_iterate (k := i) (m := m) (by omega)
      (heq ▸ qPlus_isPeriodicPt_terminal hm)

/-- For `x₀ ≥ 1` with `1 < oddPart x₀`, the `symMap` orbit is bounded iff it hits a terminal
number `2 ^ m ± 1`. -/
theorem isBoundedOrbit_symMap_iff_exists_terminal {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀) :
    IsBoundedOrbit symMap x₀ ↔ ∃ i : ℕ, Odd (symMap^[i] x₀) ∧ IsTerminalSym (symMap^[i] x₀) := by
  rw [exists_odd_isTerminalSym_iff hx₀]; refine ⟨fun hbdd ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rcases symMap_orbit_dichotomy hx₀ hq with ⟨r, _, _, hr, _⟩ | ⟨_, htend⟩
    · exact ⟨r, hr⟩
    · exact absurd hbdd (not_isBoundedOrbit_of_tendsto_atTop htend)
  · rcases symMap_reaches_zero_of_isTerminalSym hr with ⟨d, hd⟩
    refine isBoundedOrbit_of_iterate_eq_fixedPt (k := d + oddTermIdxSym x₀ r) symMap_zero ?_
    rw [Function.iterate_add_apply, symMap_iterate_oddTermIdxSym, hd]

/-- `11` is an exceptional odd part of `symMap`, stepping to `15 = 2 ^ 4 - 1` and reaching `0`. -/
theorem isExceptionalOddPart_symMap_eleven : IsExceptionalOddPart symMap IsTerminalSym 11 := by
  rw [isExceptionalOddPart_def]
  refine ⟨by decide, by decide, not_isTerminalSym_of_lt (B := 4) (by decide) (by decide), ?_⟩
  rw [isBoundedOrbit_symMap_iff_exists_terminal (by decide)
    (by rw [oddPart_of_odd (by decide)]; decide)]
  have hstep : symMap^[2] 11 = 15 := by
    simpa using (symMap_step_of_decomp (y := 11) (j := 1) (k := 3) (ε := -1) le_rfl
      (by decide) (Or.inr rfl) (by norm_num)).2.2.1
  exact ⟨2, by rw [hstep]; decide,
    by rw [hstep, isTerminalSym_def]; exact ⟨4, by decide, Or.inr (by decide)⟩⟩

/-- `23` is an exceptional odd part of `symMap`, stepping to `33 = 2 ^ 5 + 1` and reaching `0`. -/
theorem isExceptionalOddPart_symMap_twentyThree : IsExceptionalOddPart symMap IsTerminalSym 23 := by
  rw [isExceptionalOddPart_def]
  refine ⟨by decide, by decide, not_isTerminalSym_of_lt (B := 5) (by decide) (by decide), ?_⟩
  rw [isBoundedOrbit_symMap_iff_exists_terminal (by decide)
    (by rw [oddPart_of_odd (by decide)]; decide)]
  have hstep : symMap^[3] 23 = 33 := by
    simpa using (symMap_step_of_decomp (y := 23) (j := 2) (k := 3) (ε := -1) (by decide)
      (by decide) (Or.inr rfl) (by norm_num)).2.2.1
  exact ⟨3, by rw [hstep]; decide,
    by rw [hstep, isTerminalSym_def]; exact ⟨5, by decide, Or.inl (by decide)⟩⟩

/-- `181` is an exceptional odd part of `symMap`, stepping to `4095 = 2 ^ 12 - 1` and reaching
`0`. -/
theorem isExceptionalOddPart_symMap_181 : IsExceptionalOddPart symMap IsTerminalSym 181 := by
  rw [isExceptionalOddPart_def]
  refine ⟨by decide, by decide, not_isTerminalSym_of_lt (B := 8) (by decide) (by decide), ?_⟩
  rw [isBoundedOrbit_symMap_iff_exists_terminal (by decide)
    (by rw [oddPart_of_odd (by decide)]; decide)]
  have hstep : symMap^[2] 181 = 4095 := by
    simpa using (symMap_step_of_decomp (y := 181) (j := 1) (k := 45) (ε := 1) le_rfl
      (by decide) (Or.inl rfl) (by norm_num)).2.2.1
  exact ⟨2, by rw [hstep]; decide,
    by rw [hstep, isTerminalSym_def]; exact ⟨12, by decide, Or.inr (by decide)⟩⟩

/-- Reduction lemma for `qMinus`: when `oddPart x₀ > 1` is non-terminal and some odd iterate is
terminal, the first terminal odd term yields `k * (2 ^ j * k + 1) = 2 ^ m + 1` with `k ≥ 3`. -/
theorem qMinus_reduction {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀)
    (hnot0 : ¬ IsTerminalMinus (oddPart x₀))
    (hex : ∃ i : ℕ, Odd (qMinus^[i] x₀) ∧ IsTerminalMinus (qMinus^[i] x₀)) :
    ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ (∀ t < r, ¬ IsTerminalMinus (oddTermSeqMinus x₀ t)) ∧
      oddTermSeqMinus x₀ r = 2 ^ m + 1 ∧ 1 ≤ decompJMinus (oddTermSeqMinus x₀ (r - 1)) ∧
      Odd (decompKMinus (oddTermSeqMinus x₀ (r - 1))) ∧
      3 ≤ decompKMinus (oddTermSeqMinus x₀ (r - 1)) ∧
      decompKMinus (oddTermSeqMinus x₀ (r - 1)) * (2 ^ decompJMinus (oddTermSeqMinus x₀ (r - 1)) *
        decompKMinus (oddTermSeqMinus x₀ (r - 1)) + 1) = 2 ^ m + 1 := by
  have hex_seq : ∃ s : ℕ, IsTerminalMinus (oddTermSeqMinus x₀ s) := by
    rcases hex with ⟨i, hodd, hterm⟩; rcases (odd_qMinus_iterate_iff hx₀ hq i).mp hodd with ⟨s, hs⟩
    rw [← hs, qMinus_iterate_oddTermIdxMinus] at hterm; exact ⟨s, hterm⟩
  rcases exists_least_pos_of_not_zero hnot0 hex_seq with ⟨r, hr1, hr_spec, hr_min⟩
  rw [isTerminalMinus_def] at hr_spec; rcases hr_spec with ⟨m, hm, heq_m⟩
  rcases oddTermSeqMinus_odd_and_three_le hx₀ hq (r - 1) with ⟨ho_p, h3_p⟩
  rcases decompMinus_spec h3_p ho_p with ⟨hj_p, hk_odd, _⟩
  have hk3 := three_le_decompKMinus_of_not_isTerminalMinus h3_p ho_p (hr_min (r - 1) (by omega))
  have hstep := oddTermSeqMinus_eq_formula hx₀ hq (r - 1)
  rw [show r - 1 + 1 = r by omega, heq_m] at hstep
  exact ⟨r, m, hr1, hm, hr_min, heq_m, hj_p, hk_odd, hk3, hstep.symm⟩

/-- Reduction lemma for `qPlus`: when `oddPart x₀ > 1` is non-terminal and some odd iterate is
terminal, the first terminal odd term yields `k * (2 ^ j * k - 1) = 2 ^ m - 1` with `k ≥ 3`. -/
theorem qPlus_reduction {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀)
    (hnot0 : ¬ IsTerminalPlus (oddPart x₀))
    (hex : ∃ i : ℕ, Odd (qPlus^[i] x₀) ∧ IsTerminalPlus (qPlus^[i] x₀)) :
    ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ (∀ t < r, ¬ IsTerminalPlus (oddTermSeqPlus x₀ t)) ∧
      oddTermSeqPlus x₀ r = 2 ^ m - 1 ∧ 1 ≤ decompJPlus (oddTermSeqPlus x₀ (r - 1)) ∧
      Odd (decompKPlus (oddTermSeqPlus x₀ (r - 1))) ∧
      3 ≤ decompKPlus (oddTermSeqPlus x₀ (r - 1)) ∧
      decompKPlus (oddTermSeqPlus x₀ (r - 1)) * (2 ^ decompJPlus (oddTermSeqPlus x₀ (r - 1)) *
        decompKPlus (oddTermSeqPlus x₀ (r - 1)) - 1) = 2 ^ m - 1 := by
  have hex_seq : ∃ s : ℕ, IsTerminalPlus (oddTermSeqPlus x₀ s) := by
    rcases hex with ⟨i, hodd, hterm⟩; rcases (odd_qPlus_iterate_iff hx₀ hq i).mp hodd with ⟨s, hs⟩
    rw [← hs, qPlus_iterate_oddTermIdxPlus] at hterm; exact ⟨s, hterm⟩
  rcases exists_least_pos_of_not_zero hnot0 hex_seq with ⟨r, hr1, hr_spec, hr_min⟩
  rw [isTerminalPlus_def] at hr_spec; rcases hr_spec with ⟨m, hm, heq_m⟩
  rcases oddTermSeqPlus_odd_and_three_le hx₀ hq (r - 1) with ⟨ho_p, _⟩
  rcases decompPlus_spec ho_p with ⟨hj_p, hk_odd, _, _⟩
  have hk3 := three_le_decompKPlus_of_not_isTerminalPlus ho_p (hr_min (r - 1) (by omega))
  have hstep := oddTermSeqPlus_eq_formula hx₀ hq (r - 1)
  rw [show r - 1 + 1 = r by omega, heq_m] at hstep
  exact ⟨r, m, hr1, hm, hr_min, heq_m, hj_p, hk_odd, hk3, hstep.symm⟩

/-- Reduction lemma for `symMap`: when `oddPart x₀ > 1` is non-terminal and some odd iterate is
terminal, the first terminal odd term yields `k * (2 ^ j * k + ε) = 2 ^ m + δ` with `k ≥ 3`. -/
theorem symMap_reduction {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hq : 1 < oddPart x₀)
    (hnot0 : ¬ IsTerminalSym (oddPart x₀))
    (hex : ∃ i : ℕ, Odd (symMap^[i] x₀) ∧ IsTerminalSym (symMap^[i] x₀)) :
    ∃ (r m : ℕ) (δ : ℤ), 1 ≤ r ∧ 1 ≤ m ∧ (δ = 1 ∨ δ = -1) ∧
      (∀ t < r, ¬ IsTerminalSym (oddTermSeqSym x₀ t) ∧ Odd (oddTermSeqSym x₀ t) ∧
        3 ≤ oddTermSeqSym x₀ t ∧ 3 ≤ decompKSym (oddTermSeqSym x₀ t)) ∧
      (oddTermSeqSym x₀ r : ℤ) = (2 : ℤ) ^ m + δ ∧ 1 ≤ decompJSym (oddTermSeqSym x₀ (r - 1)) ∧
      Odd (decompKSym (oddTermSeqSym x₀ (r - 1))) ∧ 3 ≤ decompKSym (oddTermSeqSym x₀ (r - 1)) ∧
      (decompEpsSym (oddTermSeqSym x₀ (r - 1)) = 1 ∨
        decompEpsSym (oddTermSeqSym x₀ (r - 1)) = -1) ∧
      (decompKSym (oddTermSeqSym x₀ (r - 1)) : ℤ) *
        ((2 : ℤ) ^ decompJSym (oddTermSeqSym x₀ (r - 1)) *
          (decompKSym (oddTermSeqSym x₀ (r - 1)) : ℤ) +
          decompEpsSym (oddTermSeqSym x₀ (r - 1))) = (2 : ℤ) ^ m + δ := by
  rcases exists_least_pos_of_not_zero hnot0 ((exists_odd_isTerminalSym_iff hx₀).mp hex) with
    ⟨r, hr1, hr_spec, hr_min⟩
  have hprev_all : ∀ t < r, ¬ IsTerminalSym (oddTermSeqSym x₀ t) ∧ Odd (oddTermSeqSym x₀ t) ∧
      3 ≤ oddTermSeqSym x₀ t ∧ 3 ≤ decompKSym (oddTermSeqSym x₀ t) := fun t ht ↦ by
    rcases oddTermSeqSym_before_terminal hx₀ hq
      (fun s hs ↦ hr_min s (Nat.lt_of_le_of_lt hs ht)) with ⟨ho, h3, hk3, _⟩
    exact ⟨hr_min t ht, ho, h3, hk3⟩
  rcases hprev_all (r - 1) (by omega) with ⟨_, ho_p, h3_p, hk3⟩
  rcases decompSym_spec h3_p ho_p with ⟨hj_p, hk_odd, heps_p, _, _⟩
  have hstep := (oddTermSeqSym_eq_formula h3_p ho_p).2.1
  rw [show r - 1 + 1 = r by omega] at hstep
  rw [isTerminalSym_def] at hr_spec
  rcases hr_spec with ⟨m, hm, heq_p | heq_m⟩
  · have hc : (oddTermSeqSym x₀ r : ℤ) = (2 : ℤ) ^ m + 1 := by rw [heq_p]; push_cast; ring
    exact ⟨r, m, 1, hr1, hm, Or.inl rfl, hprev_all, hc, hj_p, hk_odd, hk3, heps_p,
      hstep.symm.trans hc⟩
  · have hc : (oddTermSeqSym x₀ r : ℤ) = (2 : ℤ) ^ m + (-1) := by
      rw [heq_m, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; ring
    exact ⟨r, m, -1, hr1, hm, Or.inr rfl, hprev_all, hc, hj_p, hk_odd, hk3, heps_p,
      hstep.symm.trans hc⟩

end Papers.arxiv_2610_10660
