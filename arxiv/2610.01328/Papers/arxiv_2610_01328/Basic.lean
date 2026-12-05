module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Sharp $p$-adic Extrema
   and Least Extremal Rows for Restricted Binomial GCDs", arXiv:2610.01328,
   https://arxiv.org/abs/2610.01328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.RadixCarry
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Restricted Binomial GCDs: Setup, Valuation Minimum, and Kummer's Residue Form

This module formalizes Section 2 of John Fairfax-Ball, *Sharp $p$-adic
Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`), establishing
admissible rows, the restricted binomial GCD $G(N; m)$, the threshold exponent $r_p(m)$, the
minimal-valuation formula for $v_p(G(N; m))$ (`\eqref{eq:gcdmin}`), and Kummer's residue/borrow and
base-$p$ carry shift identities.

## Main declarations

* `RestrictedBinomialGcd.IsAdmissibleRow`, `RestrictedBinomialGcd.isAdmissibleRow_def`,
  `RestrictedBinomialGcd.isAdmissibleRow_iff`,
  `RestrictedBinomialGcd.isAdmissibleRow_iff_exists_mul`,
  `RestrictedBinomialGcd.IsAdmissibleRow.mul`, `RestrictedBinomialGcd.IsAdmissibleRow.pos`:
  admissibility predicate $m < N \land m \mid N$ and multiplicative characterizations.
* `RestrictedBinomialGcd.restrictedBinomGcd`, `RestrictedBinomialGcd.restrictedBinomGcd_def`,
  `RestrictedBinomialGcd.selectedIndices_nonempty`,
  `RestrictedBinomialGcd.restrictedBinomGcd_pos`: restricted binomial GCD
  $G(N; m) = \gcd\{\binom{N}{k} : 0 < k < N,\, m \mid k\}$ and positivity for admissible rows.
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_eq_inf'`,
  `RestrictedBinomialGcd.le_padicValNat_restrictedBinomGcd_iff`,
  `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_of_dvd`,
  `RestrictedBinomialGcd.exists_padicValNat_choose_eq_restrictedBinomGcd`:
  minimal-valuation formula (`\eqref{eq:gcdmin}`), lower-bound equivalence, divisor bound, and
  attaining-index extraction.
* `RestrictedBinomialGcd.minPowGt`, `RestrictedBinomialGcd.minPowGt_def`,
  `RestrictedBinomialGcd.minPowGt_of_le_one`, `RestrictedBinomialGcd.minPowGt_pos`,
  `RestrictedBinomialGcd.lt_pow_minPowGt`, `RestrictedBinomialGcd.minPowGt_le_iff`,
  `RestrictedBinomialGcd.minPowGt_eq_sInf`, `RestrictedBinomialGcd.minPowGt_eq_clog`,
  `RestrictedBinomialGcd.minPowGt_eq_iff`, `RestrictedBinomialGcd.minPowGt_eq_one_iff`,
  `RestrictedBinomialGcd.pow_pred_minPowGt_le`,
  `RestrictedBinomialGcd.pow_pred_minPowGt_lt_of_not_dvd`: least positive exponent
  $r_p(m) = \min\{r \ge 1 : m < p^r\}$ and its sharp power-window characterization.
* `RestrictedBinomialGcd.padicValNat_eq_factorization`,
  `RestrictedBinomialGcd.padicValNat_choose_add_eq_radixCarry`,
  `RestrictedBinomialGcd.padicValNat_choose_eq_radixCarry`,
  `RestrictedBinomialGcd.radixCarry_eq_card_mod_lt`,
  `RestrictedBinomialGcd.padicValNat_choose_eq_card_mod_lt`,
  `RestrictedBinomialGcd.finite_mod_lt_set`,
  `RestrictedBinomialGcd.padicValNat_choose_eq_ncard_mod_lt`,
  `RestrictedBinomialGcd.radixCarry_eq_card_Ico_of_add_lt_pow`,
  `RestrictedBinomialGcd.radixCarry_le_of_add_lt_pow`,
  `RestrictedBinomialGcd.radixCarry_add_mul_pow`,
  `RestrictedBinomialGcd.radixCarry_mul_pow`: Kummer's residue/borrow form and base-$b$
  carry-count window and shift identities.

## Source correspondence

* `main.tex`:
  * Definition: `IsAdmissibleRow`, `restrictedBinomGcd`, `minPowGt`,
    `selectedIndices_nonempty`, `restrictedBinomGcd_pos`.
  * Equation `(1)`: `padicValNat_restrictedBinomGcd_eq_inf'`,
    `le_padicValNat_restrictedBinomGcd_iff`, `padicValNat_restrictedBinomGcd_le_of_dvd`,
    `exists_padicValNat_choose_eq_restrictedBinomGcd`.
  * Lemma: `padicValNat_eq_factorization`,
    `padicValNat_choose_add_eq_radixCarry`, `padicValNat_choose_eq_radixCarry`,
    `radixCarry_eq_card_mod_lt`, `padicValNat_choose_eq_card_mod_lt`, `finite_mod_lt_set`,
    `padicValNat_choose_eq_ncard_mod_lt`, `radixCarry_eq_card_Ico_of_add_lt_pow`,
    `radixCarry_le_of_add_lt_pow`, `radixCarry_add_mul_pow`, `radixCarry_mul_pow`.

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

open scoped Finset

/-! ### Admissible Rows and Restricted Binomial GCDs -/

/-- A row $N$ is admissible for $m$ if $m < N$ and $m \mid N$. -/
def IsAdmissibleRow (m N : ℕ) : Prop :=
  m < N ∧ m ∣ N

/-- Definitional expansion of `IsAdmissibleRow`. -/
theorem isAdmissibleRow_def (m N : ℕ) : IsAdmissibleRow m N = (m < N ∧ m ∣ N) := by
  rfl

/-- Logical equivalence characterizing `IsAdmissibleRow`. -/
@[simp, grind =]
theorem isAdmissibleRow_iff {m N : ℕ} : IsAdmissibleRow m N ↔ m < N ∧ m ∣ N := by
  rfl

/-- For $m \ge 1$, a row $N$ is admissible for $m$ if and only if $N = m q$ for some $q \ge 2$. -/
theorem isAdmissibleRow_iff_exists_mul {m N : ℕ} (hm : 1 ≤ m) :
    IsAdmissibleRow m N ↔ ∃ q, 2 ≤ q ∧ N = m * q := by
  rw [isAdmissibleRow_iff]
  constructor
  · rintro ⟨hlt, q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    by_contra! hq
    have hle : m * q ≤ m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (by omega : q ≤ 1)
    exact absurd hlt (Nat.not_lt.mpr hle)
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, dvd_mul_right m q⟩
    calc
      m = m * 1 := (Nat.mul_one m).symm
      _ < m * q := Nat.mul_lt_mul_of_pos_left (by omega) hm

/-- If $m > 0$ and $q \ge 2$, then $m q$ is an admissible row for $m$. -/
theorem IsAdmissibleRow.mul {m q : ℕ} (hm : 0 < m) (hq : 2 ≤ q) :
    IsAdmissibleRow m (m * q) :=
  (isAdmissibleRow_iff_exists_mul hm).mpr ⟨q, hq, rfl⟩

/-- Any admissible row $N$ for $m \ge 1$ is strictly positive. -/
theorem IsAdmissibleRow.pos {m N : ℕ} (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) : 0 < N :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_one.trans_le hm) hN.1.le

/-- The restricted binomial GCD $G(N; m) = \gcd\{\binom{N}{k} : 0 < k < N,\, m \mid k\}$. -/
def restrictedBinomGcd (N m : ℕ) : ℕ :=
  ((Finset.Ioo 0 N).filter (m ∣ ·)).gcd (N.choose ·)

/-- Definitional expansion of `restrictedBinomGcd`. -/
theorem restrictedBinomGcd_def (N m : ℕ) :
    restrictedBinomGcd N m = ((Finset.Ioo 0 N).filter (m ∣ ·)).gcd (N.choose ·) := by
  rfl

/-- For $m \ge 1$ and an admissible row $N$, the selected index set
$\{k \in (0, N) : m \mid k\}$ is nonempty (it contains $k = m$). -/
theorem selectedIndices_nonempty {m N : ℕ} (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) :
    ((Finset.Ioo 0 N).filter (m ∣ ·)).Nonempty :=
  ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hm, hN.1⟩, dvd_rfl⟩⟩

/-- For $m \ge 1$ and an admissible row $N$, the restricted binomial GCD $G(N; m)$ is positive. -/
theorem restrictedBinomGcd_pos {m N : ℕ} (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) :
    0 < restrictedBinomGcd N m := by
  obtain ⟨k, hk⟩ := selectedIndices_nonempty hm hN
  have hkN : k ≤ N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).2.le
  rw [restrictedBinomGcd_def]
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨k, hk, (Nat.choose_pos hkN).ne'⟩)

/-- For a prime $p$, $m \ge 1$, and an admissible row $N$, the $p$-adic valuation of $G(N; m)$
equals the minimum of $v_p\binom{N}{k}$ over all $0 < k < N$ with $m \mid k$. -/
theorem padicValNat_restrictedBinomGcd_eq_inf' {p m N : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) :
    padicValNat p (restrictedBinomGcd N m) =
      ((Finset.Ioo 0 N).filter (m ∣ ·)).inf' (selectedIndices_nonempty hm hN)
        (fun k ↦ padicValNat p (N.choose k)) := by
  have hgcd_ne : restrictedBinomGcd N m ≠ 0 := (restrictedBinomGcd_pos hm hN).ne'
  refine eq_of_forall_le_iff fun e ↦ ?_
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hgcd_ne,
    restrictedBinomGcd_def, Finset.dvd_gcd_iff, Finset.le_inf'_iff]
  refine forall₂_congr fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).2.le
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.choose_pos hkN).ne']

/-- Lower-bound characterization for $v_p(G(N; m))$: $r \le v_p(G(N; m))$ if and only if
$r \le v_p\binom{N}{k}$ for every selected $0 < k < N$ with $m \mid k$. -/
theorem le_padicValNat_restrictedBinomGcd_iff {p m N r : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) :
    r ≤ padicValNat p (restrictedBinomGcd N m) ↔
      ∀ k, 0 < k → k < N → m ∣ k → r ≤ padicValNat p (N.choose k) := by
  rw [padicValNat_restrictedBinomGcd_eq_inf' hp hm hN, Finset.le_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_Ioo, and_imp]

/-- For every selected index $0 < k < N$ with $m \mid k$, one has
$v_p(G(N; m)) \le v_p\binom{N}{k}$. -/
theorem padicValNat_restrictedBinomGcd_le_of_dvd {p N m k : ℕ} (hp : p.Prime)
    (hk0 : 0 < k) (hkN : k < N) (hmk : m ∣ k) :
    padicValNat p (restrictedBinomGcd N m) ≤ padicValNat p (N.choose k) := by
  have hmem : k ∈ (Finset.Ioo 0 N).filter (m ∣ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, hkN⟩, hmk⟩
  have hdvd : restrictedBinomGcd N m ∣ N.choose k := by
    rw [restrictedBinomGcd_def]
    exact Finset.gcd_dvd hmem
  have hne : N.choose k ≠ 0 := (Nat.choose_pos hkN.le).ne'
  have hgcd_ne : restrictedBinomGcd N m ≠ 0 := fun h0 ↦ hne (zero_dvd_iff.mp (h0 ▸ hdvd))
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp]
  exact Nat.factorization_le_factorization_of_dvd_right hdvd hgcd_ne hne

/-- For a prime $p$, $m \ge 1$, and an admissible row $N$, there exists a selected index
$0 < k < N$ with $m \mid k$ attaining $v_p\binom{N}{k} = v_p(G(N; m))$. -/
theorem exists_padicValNat_choose_eq_restrictedBinomGcd {p m N : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hN : IsAdmissibleRow m N) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧
      padicValNat p (N.choose k) = padicValNat p (restrictedBinomGcd N m) := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf'
    (selectedIndices_nonempty hm hN) (fun k ↦ padicValNat p (N.choose k))
  have hk_filt := Finset.mem_filter.mp hk
  have hk_ioo := Finset.mem_Ioo.mp hk_filt.1
  refine ⟨k, hk_ioo.1, hk_ioo.2, hk_filt.2, ?_⟩
  rw [padicValNat_restrictedBinomGcd_eq_inf' hp hm hN, heq]

/-! ### The Threshold Exponent $r_p(m)$ -/

/-- Least positive exponent $r \ge 1$ such that $m < p^r$ (defaulting to $0$ when $p \le 1$). -/
def minPowGt (p m : ℕ) : ℕ :=
  if 1 < p then max 1 (Nat.clog p (m + 1)) else 0

/-- Definitional expansion of `minPowGt`. -/
theorem minPowGt_def (p m : ℕ) :
    minPowGt p m = if 1 < p then max 1 (Nat.clog p (m + 1)) else 0 := by
  rfl

/-- For degenerate bases $p \le 1$, `minPowGt p m` defaults to `0`. -/
@[simp]
theorem minPowGt_of_le_one {p : ℕ} (hp : p ≤ 1) (m : ℕ) : minPowGt p m = 0 := by
  rw [minPowGt_def, ite_eq_right (Nat.not_lt.mpr hp)]

/-- For $p > 1$, `minPowGt p m` is strictly positive. -/
theorem minPowGt_pos {p : ℕ} (hp : 1 < p) (m : ℕ) : 0 < minPowGt p m := by
  rw [minPowGt_def, ite_eq_left hp]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- For $p > 1$, $m < p^{\mathrm{minPowGt}\,p\,m}$. -/
theorem lt_pow_minPowGt {p : ℕ} (hp : 1 < p) (m : ℕ) : m < p ^ minPowGt p m := by
  rw [minPowGt_def, ite_eq_left hp, ← Nat.add_one_le_iff, ← Nat.clog_le_iff_le_pow hp]
  exact le_max_right _ _

/-- For $p > 1$, $\mathrm{minPowGt}\,p\,m \le r$ if and only if $1 \le r$ and $m < p^r$. -/
theorem minPowGt_le_iff {p : ℕ} (hp : 1 < p) {m r : ℕ} :
    minPowGt p m ≤ r ↔ 1 ≤ r ∧ m < p ^ r := by
  rw [minPowGt_def, ite_eq_left hp, max_le_iff, ← Nat.add_one_le_iff, Nat.clog_le_iff_le_pow hp]

/-- For $p > 1$, `minPowGt p m` equals $\min\{r \ge 1 : m < p^r\}$. -/
theorem minPowGt_eq_sInf {p : ℕ} (hp : 1 < p) (m : ℕ) :
    minPowGt p m = sInf {r : ℕ | 1 ≤ r ∧ m < p ^ r} := by
  have hmem : minPowGt p m ∈ {r : ℕ | 1 ≤ r ∧ m < p ^ r} :=
    ⟨minPowGt_pos hp m, lt_pow_minPowGt hp m⟩
  exact le_antisymm ((minPowGt_le_iff hp).mpr (Nat.sInf_mem ⟨_, hmem⟩)) (Nat.sInf_le hmem)

/-- For $m \ge 1$, `minPowGt p m` coincides with `Nat.clog p (m + 1)`. -/
theorem minPowGt_eq_clog {p m : ℕ} (hm : 1 ≤ m) :
    minPowGt p m = Nat.clog p (m + 1) := by
  by_cases hp : 1 < p
  · have hpos : 1 ≤ Nat.clog p (m + 1) := Nat.clog_pos hp (Nat.lt_add_of_pos_left hm)
    rw [minPowGt_def, ite_eq_left hp, max_eq_right hpos]
  · have hp1 : p ≤ 1 := Nat.not_lt.mp hp
    rw [minPowGt_of_le_one hp1, Nat.clog_of_left_le_one hp1]

/-- For $p > 1$ and $2 \le \mathrm{minPowGt}\,p\,m$, one has
$p^{\mathrm{minPowGt}\,p\,m - 1} \le m$. -/
theorem pow_pred_minPowGt_le {p m : ℕ} (hp : 1 < p) (hr : 2 ≤ minPowGt p m) :
    p ^ (minPowGt p m - 1) ≤ m := by
  by_contra! hlt
  have hle : minPowGt p m ≤ minPowGt p m - 1 := (minPowGt_le_iff hp).mpr ⟨by omega, hlt⟩
  omega

/-- For $p > 1$, $2 \le \mathrm{minPowGt}\,p\,m$, and $p \nmid m$, the lower power inequality is
strict: $p^{\mathrm{minPowGt}\,p\,m - 1} < m$. -/
theorem pow_pred_minPowGt_lt_of_not_dvd {p m : ℕ} (hp : 1 < p)
    (hr : 2 ≤ minPowGt p m) (hndvd : ¬ p ∣ m) :
    p ^ (minPowGt p m - 1) < m := by
  refine lt_of_le_of_ne (pow_pred_minPowGt_le hp hr) fun heq ↦ hndvd ?_
  rw [← heq]
  exact dvd_pow_self p (by omega)

/-- Window characterization of `minPowGt p m = r` when $p > 1$:
$1 \le r$, $m < p^r$, and $p^{r-1} \le m$ whenever $r \ge 2$. -/
theorem minPowGt_eq_iff {p : ℕ} (hp : 1 < p) {m r : ℕ} :
    minPowGt p m = r ↔ 1 ≤ r ∧ m < p ^ r ∧ (2 ≤ r → p ^ (r - 1) ≤ m) := by
  constructor
  · rintro rfl
    exact ⟨minPowGt_pos hp m, lt_pow_minPowGt hp m, fun hr ↦ pow_pred_minPowGt_le hp hr⟩
  · rintro ⟨hr1, hlt, hpred⟩
    refine le_antisymm ((minPowGt_le_iff hp).mpr ⟨hr1, hlt⟩) ?_
    by_cases hr2 : 2 ≤ r
    · by_contra! hlt_r
      have h1 : p ^ minPowGt p m ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.le (by omega)
      have h2 : m < p ^ (r - 1) := (lt_pow_minPowGt hp m).trans_le h1
      exact (hpred hr2).not_gt h2
    · have hr_eq : r = 1 := by omega
      rw [hr_eq]
      exact minPowGt_pos hp m

/-- For $p > 1$, `minPowGt p m = 1` if and only if $m < p$. -/
theorem minPowGt_eq_one_iff {p : ℕ} (hp : 1 < p) (m : ℕ) : minPowGt p m = 1 ↔ m < p := by
  rw [minPowGt_eq_iff hp]
  constructor
  · intro h
    simpa only [pow_one] using h.2.1
  · intro h
    refine ⟨le_rfl, by simpa only [pow_one] using h, fun h2 ↦ absurd h2 (by decide)⟩

/-! ### Kummer's Residue/Borrow Form and Radix Carry Identities -/

/-- For a prime $p$ and any $n : \mathbb{N}$, `padicValNat p n` coincides with
`n.factorization p`. -/
theorem padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

/-- Kummer's carry theorem (additive form): for a prime $p$, $v_p\binom{x + y}{x}$ equals the
base-$p$ addition carry count `Nat.radixCarry p x y`. -/
theorem padicValNat_choose_add_eq_radixCarry {p x y : ℕ} (hp : p.Prime) :
    padicValNat p ((x + y).choose x) = Nat.radixCarry p x y := by
  rw [padicValNat_eq_factorization hp, Nat.factorization_choose_add_eq_radixCarry hp x y]

/-- Kummer's carry theorem: for a prime $p$ and $k \le N$, $v_p\binom{N}{k}$ equals
`Nat.radixCarry p k (N - k)`. -/
theorem padicValNat_choose_eq_radixCarry {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N) :
    padicValNat p (N.choose k) = Nat.radixCarry p k (N - k) := by
  rw [padicValNat_eq_factorization hp, Nat.factorization_choose_eq_radixCarry hp hk]

/-- For $b \ge 2$, $k \le N$, and $B > \lfloor \log_b N \rfloor$, `Nat.radixCarry b k (N - k)`
equals the number of borrow levels $i \in [1, B)$ with $N \bmod b^i < k \bmod b^i$. -/
theorem radixCarry_eq_card_mod_lt {b N k B : ℕ} (hb : 2 ≤ b) (hk : k ≤ N)
    (hB : Nat.log b N < B) :
    Nat.radixCarry b k (N - k) = #{i ∈ Finset.Ico 1 B | N % b ^ i < k % b ^ i} := by
  have hadd : k + (N - k) = N := Nat.add_sub_of_le hk
  rw [Nat.radixCarry_eq_card_Ico hb (hadd.symm ▸ hB)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right fun _ ↦ ?_
  have hpow : 0 < b ^ i := pow_pos (by omega) i
  have hk_lt : k % b ^ i < b ^ i := Nat.mod_lt k hpow
  have hnk_lt : (N - k) % b ^ i < b ^ i := Nat.mod_lt (N - k) hpow
  have hmod : N % b ^ i = (k % b ^ i + (N - k) % b ^ i) % b ^ i := by
    conv_lhs => rw [← hadd, Nat.add_mod]
  rw [hmod]
  by_cases hsum : b ^ i ≤ k % b ^ i + (N - k) % b ^ i
  · have hsub : (k % b ^ i + (N - k) % b ^ i) % b ^ i =
        k % b ^ i + (N - k) % b ^ i - b ^ i := by
      rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have hlt_add : k % b ^ i + (N - k) % b ^ i < b ^ i + k % b ^ i :=
      (Nat.add_lt_add_left hnk_lt (k % b ^ i)).trans_eq (Nat.add_comm _ _)
    exact iff_of_true hsum (Nat.sub_lt_left_of_lt_add hsum hlt_add)
  · have hlt : (k % b ^ i + (N - k) % b ^ i) % b ^ i =
        k % b ^ i + (N - k) % b ^ i :=
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge hsum)
    rw [hlt]
    exact iff_of_false hsum (Nat.not_lt.mpr (Nat.le_add_right _ _))

/-- Kummer's residue/borrow form on a bounded interval: for prime $p$, $k \le N$, and
$B > \lfloor \log_p N \rfloor$, $v_p\binom{N}{k}$ equals the number of $i \in [1, B)$ such that
$N \bmod p^i < k \bmod p^i$. -/
theorem padicValNat_choose_eq_card_mod_lt {p N k B : ℕ} (hp : p.Prime) (hk : k ≤ N)
    (hB : Nat.log p N < B) :
    padicValNat p (N.choose k) = #{i ∈ Finset.Ico 1 B | N % p ^ i < k % p ^ i} := by
  rw [padicValNat_choose_eq_radixCarry hp hk, radixCarry_eq_card_mod_lt hp.two_le hk hB]

private lemma mod_lt_set_eq_coe_filter {b N k : ℕ} (hb : 2 ≤ b) (hk : k ≤ N) :
    {i : ℕ | 1 ≤ i ∧ N % b ^ i < k % b ^ i} =
      ({i ∈ Finset.Ico 1 (Nat.log b N + 1) | N % b ^ i < k % b ^ i} : Finset ℕ) := by
  ext i
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hi1, hlt⟩
    refine ⟨⟨hi1, ?_⟩, hlt⟩
    by_contra! hge
    have hN : N < b ^ i := Nat.lt_pow_of_log_lt (by omega) (by omega)
    have hk' : k < b ^ i := hk.trans_lt hN
    rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hk'] at hlt
    exact (hlt.trans_le hk).false
  · rintro ⟨⟨hi1, _⟩, hlt⟩
    exact ⟨hi1, hlt⟩

/-- For $b \ge 2$ and $k \le N$, the set of borrow levels $\{i \ge 1 : N \bmod b^i < k \bmod b^i\}$
is finite. -/
theorem finite_mod_lt_set {b N k : ℕ} (hb : 2 ≤ b) (hk : k ≤ N) :
    {i : ℕ | 1 ≤ i ∧ N % b ^ i < k % b ^ i}.Finite := by
  refine (Finset.Ico 1 (Nat.log b N + 1)).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Ico]
  refine ⟨hi.1, ?_⟩
  by_contra! hge
  have hN : N < b ^ i := Nat.lt_pow_of_log_lt (by omega) (by omega)
  have hk' : k < b ^ i := hk.trans_lt hN
  have hlt : N % b ^ i < k % b ^ i := hi.2
  rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hk'] at hlt
  exact (hlt.trans_le hk).false

/-- Kummer's residue/borrow form: for a prime $p$ and $0 \le k \le N$, $v_p\binom{N}{k}$ equals
$\#\{i \ge 1 : (N \bmod p^i) < (k \bmod p^i)\}$. -/
theorem padicValNat_choose_eq_ncard_mod_lt {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N) :
    padicValNat p (N.choose k) = ({i : ℕ | 1 ≤ i ∧ N % p ^ i < k % p ^ i}).ncard := by
  rw [mod_lt_set_eq_coe_filter hp.two_le hk, Set.ncard_coe_finset,
    padicValNat_choose_eq_card_mod_lt hp hk (Nat.lt_add_one _)]

/-- For $b \ge 2$ and any bound $B$ with $x + y < b^B$, `Nat.radixCarry b x y` equals the carry
count over $i \in [1, B)$. -/
theorem radixCarry_eq_card_Ico_of_add_lt_pow {b x y B : ℕ} (hb : 2 ≤ b) (h : x + y < b ^ B) :
    Nat.radixCarry b x y = #{i ∈ Finset.Ico 1 B | b ^ i ≤ x % b ^ i + y % b ^ i} := by
  rcases B.eq_zero_or_pos with rfl | hB
  · have hxy0 : x + y = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hxy0
    simp only [Nat.radixCarry_zero_left, Finset.Ico_eq_empty_of_le (Nat.zero_le 1),
      Finset.filter_empty, Finset.card_empty]
  · exact Nat.radixCarry_eq_card_Ico hb (Nat.log_lt_of_lt_pow' hB.ne' h)

/-- If $b \ge 2$ and $x + y < b^{r+1}$, then adding $x$ and $y$ in base $b$ produces at most $r$
carries. -/
theorem radixCarry_le_of_add_lt_pow {b x y r : ℕ} (hb : 2 ≤ b) (h : x + y < b ^ (r + 1)) :
    Nat.radixCarry b x y ≤ r := by
  rw [radixCarry_eq_card_Ico_of_add_lt_pow hb h]
  calc
    #{i ∈ Finset.Ico 1 (r + 1) | b ^ i ≤ x % b ^ i + y % b ^ i}
        ≤ #(Finset.Ico 1 (r + 1)) := Finset.card_filter_le _ _
    _ = r := by rw [Nat.card_Ico, Nat.add_sub_cancel]

private lemma carry_shift_iff {b u t X Y j : ℕ} (hb : 0 < b) (hu : u < b ^ t) :
    b ^ (t + j) ≤ (u + b ^ t * X) % b ^ (t + j) + (b ^ t * Y) % b ^ (t + j) ↔
      b ^ j ≤ X % b ^ j + Y % b ^ j := by
  set P := b ^ t
  set Q := b ^ j
  have hP : 0 < P := pow_pos hb t
  have hQ : 0 < Q := pow_pos hb j
  have hPQ : b ^ (t + j) = P * Q := pow_add b t j
  have hmodY : (P * Y) % (P * Q) = P * (Y % Q) := Nat.mul_mod_mul_left P Y Q
  have hmodX : (u + P * X) % (P * Q) = u + P * (X % Q) := by
    have hlt : u + P * (X % Q) < P * Q := by
      calc
        u + P * (X % Q) < P + P * (X % Q) := Nat.add_lt_add_right hu _
        _ = P * (X % Q + 1) := by ring
        _ ≤ P * Q := Nat.mul_le_mul_left P (Nat.mod_lt X hQ)
    have hsplit : u + P * X = (u + P * (X % Q)) + (P * Q) * (X / Q) := by
      calc
        u + P * X = u + P * (Q * (X / Q) + X % Q) := by rw [Nat.div_add_mod]
        _ = (u + P * (X % Q)) + (P * Q) * (X / Q) := by ring
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hPQ, hmodX, hmodY, Nat.add_assoc]
  constructor
  · intro hle
    by_contra! hlt
    have hbad : u + (P * (X % Q) + P * (Y % Q)) < P * Q := by
      calc
        u + (P * (X % Q) + P * (Y % Q)) < P + P * (X % Q + Y % Q) := by
          rw [← Nat.mul_add]
          exact Nat.add_lt_add_right hu _
        _ = P * (X % Q + Y % Q + 1) := by ring
        _ ≤ P * Q := Nat.mul_le_mul_left P hlt
    exact (hle.trans_lt hbad).false
  · intro hle
    calc
      P * Q ≤ P * (X % Q + Y % Q) := Nat.mul_le_mul_left P hle
      _ = P * (X % Q) + P * (Y % Q) := by ring
      _ ≤ u + (P * (X % Q) + P * (Y % Q)) := Nat.le_add_left _ _

/-- Base-$b$ carry shift with low-order term $u < b^t$: adding $u + b^t X$ and $b^t Y$ in base $b$
produces the same number of carries as adding $X$ and $Y$. -/
theorem radixCarry_add_mul_pow {b u t X Y : ℕ} (hb : 2 ≤ b) (hu : u < b ^ t) :
    Nat.radixCarry b (u + b ^ t * X) (b ^ t * Y) = Nat.radixCarry b X Y := by
  set B := Nat.log b (X + Y) + 1
  have hXY : X + Y < b ^ B := Nat.lt_pow_succ_log_self (by omega) (X + Y)
  have hsum_lt : (u + b ^ t * X) + (b ^ t * Y) < b ^ (t + B) := by
    calc
      (u + b ^ t * X) + (b ^ t * Y) = u + b ^ t * (X + Y) := by ring
      _ < b ^ t + b ^ t * (X + Y) := Nat.add_lt_add_right hu _
      _ = b ^ t * (X + Y + 1) := by ring
      _ ≤ b ^ t * b ^ B := Nat.mul_le_mul_left _ hXY
      _ = b ^ (t + B) := (pow_add b t B).symm
  rw [radixCarry_eq_card_Ico_of_add_lt_pow hb hsum_lt, radixCarry_eq_card_Ico_of_add_lt_pow hb hXY]
  symm
  refine Finset.card_bij (fun j _ ↦ t + j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, (carry_shift_iff (by omega) hu).mpr hj.2⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    have hti : t < i := by
      by_contra! hit
      have hpow : 0 < b ^ i := pow_pos (by omega) i
      have hdvd : b ^ i ∣ b ^ t * Y := dvd_mul_of_dvd_left (Nat.pow_dvd_pow b hit) Y
      have hmod0 : (b ^ t * Y) % b ^ i = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hmod_lt : (u + b ^ t * X) % b ^ i < b ^ i := Nat.mod_lt _ hpow
      omega
    have hcarry : b ^ (t + (i - t)) ≤
        (u + b ^ t * X) % b ^ (t + (i - t)) + (b ^ t * Y) % b ^ (t + (i - t)) := by
      rw [Nat.add_sub_of_le hti.le]
      exact hi.2
    exact ⟨i - t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      (carry_shift_iff (by omega) hu).mp hcarry⟩, by omega⟩

/-- Base-$b$ carry shift invariance: for $b \ge 2$, multiplying both summands by $b^t$ leaves the
base-$b$ carry count unchanged. -/
theorem radixCarry_mul_pow {b t X Y : ℕ} (hb : 2 ≤ b) :
    Nat.radixCarry b (b ^ t * X) (b ^ t * Y) = Nat.radixCarry b X Y := by
  simpa only [Nat.zero_add] using radixCarry_add_mul_pow hb (pow_pos (by omega) t)

end RestrictedBinomialGcd
