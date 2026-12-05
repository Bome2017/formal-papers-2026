module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2609_25742.ModTwo
public import Papers.arxiv_2609_25742.Prelim
public import Papers.arxiv_2609_25742.ZeroRunEnumerator
public import Papers.arxiv_2609_25742.ZeroRuns

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Case `p = 2`: Zero-Run Records, Spectrum `Z_{2,m}(y)`, and Generating Function

This module formalizes the zero-run length, record, and generating-function theorems from the
second half of Section 3 (`\label{sec:p2}`) of Sen-Peng Eu, Zai-Ting Huang, and Louis Kao,
*Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`.

## Main declarations

* `Papers.arxiv_2609_25742.isLeftToRightMaxAt_zmod_two_iff`,
  `Papers.arxiv_2609_25742.nthZeroRunLength_zmod_two_fib`: exact Fibonacci–Jacobsthal
  characterization of left-to-right zero-run maxima (`Combinatorics.IsLeftToRightMaxAt` on
  `Combinatorics.nthZeroRunLength`) for `tt n mod 2`.
* `Papers.arxiv_2609_25742.z2`, `Papers.arxiv_2609_25742.z2_recurrence`,
  `Papers.arxiv_2609_25742.z2_eq`: complete zero-run spectrum `Z_{2,m}(y)` on `0 ≤ n < 2 ^ m`.
* `Papers.arxiv_2609_25742.modTwoSpectrumGF`, `Papers.arxiv_2609_25742.jacobsthalPowerGF`,
  `Papers.arxiv_2609_25742.one_sub_X_sub_X_sq_mul_modTwoSpectrumGF`,
  `Papers.arxiv_2609_25742.modTwoSpectrumGF_eq`: bivariate formal power series identity in
  `(Polynomial ℤ)⟦X⟧`.

## Source correspondence

* Section 3 (`\label{sec:p2}`), `\label{thm:Jacobsthal}` (zero-run lengths and records):
  `nthZeroRunLength_zmod_two_fib`, `nthZeroRunLength_mod_two_fib`,
  `isLeftToRightMaxAt_zmod_two_iff`, `isLeftToRightMaxAt_mod_two_iff`.
* `\label{thm:spec2}`: `z2`, `z2_zero`, `z2_one`, `z2_two`, `z2_three`, `z2_recurrence`, `z2_eq`.
* `\label{cor:p2gf}`: `modTwoSpectrumGF`, `jacobsthalPowerGF`,
  `one_sub_X_sub_X_sq_mul_modTwoSpectrumGF`, `modTwoSpectrumGF_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat PaperLib

private lemma zmod_two_cast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ 2 ∣ k :=
  CharP.cast_eq_zero_iff (ZMod 2) 2 k

private lemma even_two_pow {k : ℕ} (hk : 1 ≤ k) : Even (2 ^ k) := by
  rw [← Nat.sub_add_cancel hk, pow_succ']
  exact even_two_mul _

private lemma two_pow_eq_add_two_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', two_mul]

private lemma zmod_two_tt_eq_zero_of_dvd {n : ℕ} (h : 2 ∣ tt n) : (tt n : ZMod 2) = 0 :=
  (zmod_two_cast_eq_zero_iff (tt n)).mpr h

private lemma zmod_two_tt_ne_zero_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ tt n) : (tt n : ZMod 2) ≠ 0 := by
  rwa [ne_eq, zmod_two_cast_eq_zero_iff]

/-! ### Zero-Run Structure Modulo `2` and Record Characterization -/

/-- Agreement between `Combinatorics.nthZeroRunLength` on `fun n ↦ tt n % 2` and
`fun n ↦ (tt n : ZMod 2)`. -/
theorem nthZeroRunLength_mod_two_eq (i : ℕ) :
    Combinatorics.nthZeroRunLength (fun n ↦ tt n % 2) i =
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) i :=
  nthZeroRunLength_congr_zero
    (fun n ↦ by rw [← Nat.dvd_iff_mod_eq_zero, ← zmod_two_cast_eq_zero_iff]) i

/-- Zero-run starts of `n ↦ (tt n : ZMod 2)` in `[0, 2 ^ m)` are precisely `x + 1` for
`x ∈ admissibleModTwoFinset m` (when `1 ≤ m`). -/
theorem isZeroRunStart_zmod_two_tt_iff {m a : ℕ} (hm : 1 ≤ m) :
    a < 2 ^ m ∧ Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2)) a ↔
      ∃ x ∈ admissibleModTwoFinset m, a = x + 1 := by
  have hm_even := even_two_pow hm
  constructor
  · rintro ⟨ha_lt, ha_start⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · have hz := isZeroRunStart_eq_zero ha_start
      rw [tt_zero, Nat.cast_one] at hz
      exact False.elim (one_ne_zero hz)
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      rw [isZeroRunStart_succ] at ha_start
      have hx_ndvd : ¬ 2 ∣ tt x := by
        rw [← zmod_two_cast_eq_zero_iff]
        exact ha_start.2
      exact ⟨x, mem_admissibleModTwoFinset.mpr ⟨by omega, hx_ndvd⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_admissibleModTwoFinset_iff] at hx
    have hx_ne : x ≠ 2 ^ m - 1 := by
      intro heq
      have hodd : Odd (2 ^ m - 1) := by
        obtain ⟨k, hk⟩ := hm_even
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        exact ⟨k - 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (heq ▸ hx.2.1)
    refine ⟨by omega, (isZeroRunStart_succ _ _).mpr ⟨zmod_two_tt_odd (Even.add_one hx.2.1), ?_⟩⟩
    rw [zmod_two_tt_ne_zero_iff]
    exact hx.2

/-- There are infinitely many zero runs of `tt n mod 2`. -/
theorem infinite_isZeroRunStart_zmod_two_tt :
    (Set.ofPred (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2)))).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ⟨2 ^ (N + 1) + 1, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, isZeroRunStart_succ (fun n ↦ (tt n : ZMod 2)) (2 ^ (N + 1))]
    exact ⟨zmod_two_tt_odd (Even.add_one (even_two_pow (k := N + 1) (Nat.succ_pos N))),
      zmod_two_tt_two_pow_ne_zero (m := N + 1) (Nat.succ_pos N)⟩
  · have hlt : N < 2 ^ (N + 1) := lt_of_lt_of_le (Nat.lt_pow_self one_lt_two)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_lt_of_le hlt (Nat.le_succ _)

/-- Every `1 ≤ i` indexes an existing zero run of `tt n mod 2`. -/
theorem hasZeroRun_zmod_two_tt {i : ℕ} (hi : 1 ≤ i) :
    HasZeroRun (fun n ↦ (tt n : ZMod 2)) i :=
  hasZeroRun_of_infinite infinite_isZeroRunStart_zmod_two_tt hi

/-- Number of zero runs starting strictly before `2 ^ m` is `Nat.fib (m + 1)` for `1 ≤ m`. -/
theorem numZeroRunsBefore_zmod_two_tt_two_pow {m : ℕ} (hm : 1 ≤ m) :
    numZeroRunsBefore (fun n ↦ (tt n : ZMod 2)) (2 ^ m) = Nat.fib (m + 1) := by
  classical
  rw [numZeroRunsBefore_eq_card_filter]
  have himage :
      (Finset.range (2 ^ m)).filter (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2))) =
        (admissibleModTwoFinset m).image (· + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    rw [isZeroRunStart_zmod_two_tt_iff hm]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ eq_comm
  rw [himage, Finset.card_image_of_injective _ Nat.succ_injective, card_admissibleModTwoFinset]

/-- Number of zero runs of `tt n % 2` starting strictly before `2 ^ m` is `Nat.fib (m + 1)` for
`1 ≤ m`. -/
theorem numZeroRunsBefore_mod_two_tt_two_pow {m : ℕ} (hm : 1 ≤ m) :
    numZeroRunsBefore (fun n ↦ tt n % 2) (2 ^ m) = Nat.fib (m + 1) := by
  have hcongr := numZeroRunsBefore_congr_zero (N := 2 ^ m)
    (f := fun n ↦ tt n % 2) (g := fun n ↦ (tt n : ZMod 2))
    fun n _ ↦ by rw [← Nat.dvd_iff_mod_eq_zero, ← zmod_two_cast_eq_zero_iff]
  rw [hcongr, numZeroRunsBefore_zmod_two_tt_two_pow hm]

/-- For `1 ≤ m`, `[maxAdmissibleModTwo m + 1, 2 ^ m - 1]` is a maximal zero run of
`n ↦ (tt n : ZMod 2)`. -/
theorem isMaxZeroRun_terminal_two_pow {m : ℕ} (hm : 1 ≤ m) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 2))
      (maxAdmissibleModTwo m + 1) (2 ^ m - 1) := by
  have hmem := maxAdmissibleModTwo_mem m
  have hstart :
      Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2)) (maxAdmissibleModTwo m + 1) :=
    ((isZeroRunStart_zmod_two_tt_iff hm).mpr ⟨maxAdmissibleModTwo m, hmem, rfl⟩).2
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlt : maxAdmissibleModTwo m + 1 < 2 ^ m :=
    ((isZeroRunStart_zmod_two_tt_iff hm).mpr ⟨maxAdmissibleModTwo m, hmem, rfl⟩).1
  refine Combinatorics.isMaxZeroRun_iff.mpr ⟨by omega, hstart.2, fun k hk1 hk2 ↦ ?_, ?_⟩
  · by_contra hnz
    have hndvd : ¬ 2 ∣ tt k := by rwa [← zmod_two_cast_eq_zero_iff]
    have hk_le := le_maxAdmissibleModTwo ((mem_admissibleModTwoFinset (m := m)).mpr
      ⟨by omega, hndvd⟩)
    omega
  · rw [Nat.sub_add_cancel hpos]
    exact zmod_two_tt_two_pow_ne_zero hm

/-- For `1 ≤ m`, `[maxAdmissibleModTwo m + 1, 2 ^ m - 1]` is a maximal zero run inside
`[0, 2 ^ m)`. -/
theorem isPrefixMaxZeroRun_terminal_two_pow {m : ℕ} (hm : 1 ≤ m) :
    IsPrefixMaxZeroRun (fun n ↦ (tt n : ZMod 2)) (2 ^ m)
      (maxAdmissibleModTwo m + 1) (2 ^ m - 1) := by
  have hmax := isMaxZeroRun_terminal_two_pow hm
  have h1 := ((isZeroRunStart_zmod_two_tt_iff hm).mpr
    ⟨maxAdmissibleModTwo m, maxAdmissibleModTwo_mem m, rfl⟩).1
  exact (isPrefixMaxZeroRun_iff_isMaxZeroRun_of_ne_zero (f := fun n ↦ (tt n : ZMod 2))
    (N := 2 ^ m) (zmod_two_tt_two_pow_ne_zero hm)).mpr ⟨h1, hmax⟩

private lemma numZeroRunsBefore_maxAdmissibleModTwo_add_one {m : ℕ} (hm : 1 ≤ m) :
    numZeroRunsBefore (fun n ↦ (tt n : ZMod 2)) (maxAdmissibleModTwo m + 1) =
      Nat.fib (m + 1) - 1 := by
  classical
  have hcount :
      (Finset.range (2 ^ m)).filter (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2))) =
        insert (maxAdmissibleModTwo m + 1)
          ((Finset.range (maxAdmissibleModTwo m + 1)).filter
            (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2)))) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ha
      rcases (isZeroRunStart_zmod_two_tt_iff hm).mp ha with ⟨x, hx, rfl⟩
      rcases (le_maxAdmissibleModTwo hx).eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, ha.2⟩
    · rintro (rfl | ⟨ha_lt, ha_start⟩)
      · exact (isZeroRunStart_zmod_two_tt_iff hm).mpr
          ⟨maxAdmissibleModTwo m, maxAdmissibleModTwo_mem m, rfl⟩
      · have hlt := maxAdmissibleModTwo_lt m
        exact ⟨by omega, ha_start⟩
  have hnotin : maxAdmissibleModTwo m + 1 ∉
      (Finset.range (maxAdmissibleModTwo m + 1)).filter
        (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 2))) := by simp
  have hcard := congrArg Finset.card hcount
  rw [Finset.card_insert_of_notMem hnotin, ← numZeroRunsBefore_eq_card_filter,
    ← numZeroRunsBefore_eq_card_filter, numZeroRunsBefore_zmod_two_tt_two_pow hm] at hcard
  omega

/-- At index `Nat.fib (m + 1)` (`1 ≤ m`), the `p = 2` zero-run length equals
`Nat.jacobsthal m`. -/
theorem nthZeroRunLength_zmod_two_fib_succ {m : ℕ} (hm : 1 ≤ m) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) (Nat.fib (m + 1)) =
      Nat.jacobsthal m := by
  have hmax := isMaxZeroRun_terminal_two_pow hm
  have hlen := nthZeroRunLength_of_isMaxZeroRun hmax
  rw [numZeroRunsBefore_maxAdmissibleModTwo_add_one hm] at hlen
  have hfib_pos : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  rw [show Nat.fib (m + 1) - 1 + 1 = Nat.fib (m + 1) by omega] at hlen
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hle : maxAdmissibleModTwo m + 1 ≤ 2 ^ m - 1 := hmax.1
  rw [hlen,
    show 2 ^ m - 1 + 1 - (maxAdmissibleModTwo m + 1) =
      2 ^ m - 1 - maxAdmissibleModTwo m by omega,
    two_pow_sub_one_sub_maxAdmissibleModTwo]

/-- For every `k ≥ 2`, the `Nat.fib k`-th zero run of `tt n mod 2` has length
`Nat.jacobsthal (k - 1)`. -/
theorem nthZeroRunLength_zmod_two_fib {k : ℕ} (hk : 2 ≤ k) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) (Nat.fib k) =
      Nat.jacobsthal (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_comm, show 2 + m = (m + 1) + 1 by omega, Nat.add_sub_cancel]
  exact nthZeroRunLength_zmod_two_fib_succ (by omega)

/-- For every `k ≥ 2`, `Combinatorics.nthZeroRunLength (fun n ↦ tt n % 2) (Nat.fib k)` equals
`Nat.jacobsthal (k - 1)`. -/
theorem nthZeroRunLength_mod_two_fib {k : ℕ} (hk : 2 ≤ k) :
    Combinatorics.nthZeroRunLength (fun n ↦ tt n % 2) (Nat.fib k) = Nat.jacobsthal (k - 1) := by
  rw [nthZeroRunLength_mod_two_eq]
  exact nthZeroRunLength_zmod_two_fib hk

private lemma numZeroRunsBefore_add_of_sep {R : Type*} [Zero R] {f : ℕ → R} {M K : ℕ}
    (hsep : M = 0 ∨ f (M - 1) ≠ 0 ∨ f M ≠ 0) :
    numZeroRunsBefore f (M + K) =
      numZeroRunsBefore f M + numZeroRunsBefore (fun k ↦ f (M + k)) K := by
  have h := congrArg (Polynomial.eval 1) (zeroRunEnumerator_add_of_sep (K := K) hsep)
  rw [Polynomial.eval_add, numZeroRunsBefore_eq_eval_one, numZeroRunsBefore_eq_eval_one,
    numZeroRunsBefore_eq_eval_one] at h
  omega

private lemma zmod_two_tt_two_pow_add_iff {m k : ℕ} (hm : 3 ≤ m) (hk : k < 2 ^ (m - 1)) :
    (tt (2 ^ (m - 1) + k) : ZMod 2) = 0 ↔ k ≥ 2 ^ (m - 2) ∨ (tt k : ZMod 2) = 0 := by
  rw [← not_iff_not, not_or, not_le, ← ne_eq, ← ne_eq, zmod_two_tt_ne_zero_iff,
    zmod_two_tt_ne_zero_iff]
  have heven_iff : Even (2 ^ (m - 1) + k) ↔ Even k := by
    rw [Nat.even_add]
    simp [even_two_pow (by omega : 1 ≤ m - 1)]
  have hfib_iff := isFibbinary_two_pow_add_iff (by omega : 1 ≤ m - 1) hk
  rw [show m - 1 - 1 = m - 2 by omega] at hfib_iff
  rw [heven_iff, hfib_iff]
  tauto

private lemma isMaxZeroRun_shift_of_ne_zero {R : Type*} [Zero R] {f : ℕ → R} {M a b : ℕ}
    (hM : f M ≠ 0) (hmax : Combinatorics.IsMaxZeroRun (fun k ↦ f (M + k)) a b) :
    Combinatorics.IsMaxZeroRun f (M + a) (M + b) := by
  have hle := hmax.1
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hM (by simpa using hmax.2.2.1 0 le_rfl hle)
  refine Combinatorics.isMaxZeroRun_iff.mpr ⟨by omega, Or.inr ?_, fun k hk1 hk2 ↦ ?_, ?_⟩
  · rw [show M + a - 1 = M + (a - 1) by omega]
    exact isZeroRunStart_pred_ne_zero hmax.isZeroRunStart (Nat.pos_of_ne_zero ha0)
  · rw [show k = M + (k - M) by omega]
    exact hmax.2.2.1 (k - M) (by omega) (by omega)
  · rw [show M + b + 1 = M + (b + 1) by omega]
    exact hmax.2.2.2

/-- Self-similarity of non-terminal runs in the second dyadic block: for `m ≥ 3` and
`1 ≤ j < Nat.fib (m - 1)`, the `(Nat.fib m + j)`-th zero run modulo `2` has the same length as
the `j`-th zero run. -/
theorem nthZeroRunLength_zmod_two_fib_add {m j : ℕ} (hm : 3 ≤ m) (hj1 : 1 ≤ j)
    (hj2 : j < Nat.fib (m - 1)) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) (Nat.fib m + j) =
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) j := by
  let f : ℕ → ZMod 2 := fun n ↦ (tt n : ZMod 2)
  set M := 2 ^ (m - 1)
  set K := 2 ^ (m - 2)
  let g : ℕ → ZMod 2 := fun k ↦ f (M + k)
  set N := maxAdmissibleModTwo (m - 2)
  have hM_nz : f M ≠ 0 := zmod_two_tt_two_pow_ne_zero (by omega)
  have hN_lt : N < K := maxAdmissibleModTwo_lt (m - 2)
  have hK_le : K ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hfg_le : ∀ n ≤ N, f n = 0 ↔ g n = 0 := by
    intro n hn
    have h2 := zmod_two_tt_two_pow_add_iff hm ((lt_of_le_of_lt hn hN_lt).trans_le hK_le)
    change f (M + n) = 0 ↔ n ≥ K ∨ f n = 0 at h2
    have hnot : ¬ n ≥ K := by omega
    simp [g, h2, hnot]
  have hN_nz : f N ≠ 0 := zmod_two_tt_ne_zero_of_not_dvd (not_two_dvd_tt_maxAdmissibleModTwo _)
  have hgN_nz : g N ≠ 0 := fun hgz ↦ hN_nz ((hfg_le N le_rfl).mpr hgz)
  have hcount_fN_add : numZeroRunsBefore f (N + 1) = Nat.fib (m - 1) - 1 := by
    simpa [show m - 2 + 1 = m - 1 by omega] using
      numZeroRunsBefore_maxAdmissibleModTwo_add_one (by omega : 1 ≤ m - 2)
  have hcount_fN : numZeroRunsBefore f N = Nat.fib (m - 1) - 1 := by
    classical
    have hsucc := numZeroRunsBefore_succ f N
    have hnot : ¬ Combinatorics.IsZeroRunStart f N := fun hs ↦ hN_nz (isZeroRunStart_eq_zero hs)
    simp only [hnot, ↓reduceIte, Nat.add_zero] at hsucc
    omega
  have hcount_gN : numZeroRunsBefore g N = Nat.fib (m - 1) - 1 := by
    rw [← hcount_fN]
    exact (numZeroRunsBefore_congr_zero fun n hn ↦ hfg_le n hn.le).symm
  have hcongr_j :
      Combinatorics.nthZeroRunLength f j = Combinatorics.nthZeroRunLength g j :=
    nthZeroRunLength_congr_zero_le hfg_le hN_nz (by omega)
  have hinfo := hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hgN_nz hj1 (by omega)
  set a := Combinatorics.nthZeroRunStart g j
  set b := zeroRunEnd g j
  have hlen_g : Combinatorics.nthZeroRunLength g j = b + 1 - a := by
    rw [hinfo.2.2.2.2, prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hinfo.2.2.2.1]
  have hlen_f := nthZeroRunLength_of_isMaxZeroRun (isMaxZeroRun_shift_of_ne_zero hM_nz hinfo.2.2.1)
  have hnum_fM : numZeroRunsBefore f M = Nat.fib m := by
    simpa [show m - 1 + 1 = m by omega] using
      numZeroRunsBefore_zmod_two_tt_two_pow (by omega : 1 ≤ m - 1)
  have hnum_shift : numZeroRunsBefore f (M + a) = Nat.fib m + numZeroRunsBefore g a := by
    rw [numZeroRunsBefore_add_of_sep (Or.inr (Or.inr hM_nz)), hnum_fM]
  rw [hnum_shift, Nat.add_assoc, numZeroRunsBefore_nthZeroRunStart hinfo.1] at hlen_f
  rw [hcongr_j, hlen_g, hlen_f]
  omega

/-- Upper bound for all earlier zero runs: for `1 ≤ m` and `1 ≤ i < Nat.fib (m + 1)`,
`Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) i ≤ Nat.jacobsthal (m - 1)`. -/
theorem nthZeroRunLength_zmod_two_le_jacobsthal_of_lt_fib_succ {m i : ℕ} (hm : 1 ≤ m)
    (hi1 : 1 ≤ i) (hi2 : i < Nat.fib (m + 1)) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) i ≤ Nat.jacobsthal (m - 1) := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · rw [Nat.fib_two] at hi2
      omega
    · have hf3 : Nat.fib 3 = 2 := by decide
      rw [hf3] at hi2
      have hi_eq : i = 1 := by omega
      subst hi_eq
      have h1 := nthZeroRunLength_zmod_two_fib_succ (m := 1) (by decide)
      rw [Nat.fib_two, Nat.jacobsthal_one] at h1
      rw [h1]
      decide
    · rcases le_or_gt i (Nat.fib m) with hle | hgt
      · rcases hle.eq_or_lt with rfl | hlt
        · rw [show m = (m - 1) + 1 by omega, nthZeroRunLength_zmod_two_fib_succ (by omega),
            show m - 1 + 1 - 1 = m - 1 by omega]
        · exact (ih (m - 1) (by omega) (by omega) hi1
            (by simpa [show m - 1 + 1 = m by omega] using hlt)).trans
            (jacobsthal_mono (by omega))
      · set j := i - Nat.fib m
        have hfib_rec : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
          rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two, show m - 1 + 1 = m by omega]
        have hshift :=
          nthZeroRunLength_zmod_two_fib_add hm3 (by omega : 1 ≤ j) (by omega : j < Nat.fib (m - 1))
        rw [show Nat.fib m + j = i by omega] at hshift
        rw [hshift]
        exact (ih (m - 2) (by omega) (by omega) (by omega)
          (by simpa [show m - 2 + 1 = m - 1 by omega] using (by omega : j < Nat.fib (m - 1)))).trans
          (jacobsthal_mono (by omega))

/-- Strict upper bound for intermediate runs strictly between `Nat.fib m` and `Nat.fib (m + 1)`:
for `3 ≤ m` and `Nat.fib m < i < Nat.fib (m + 1)`, the `i`-th zero-run length modulo `2` is
strictly below `Nat.jacobsthal (m - 1)`. -/
theorem nthZeroRunLength_zmod_two_lt_jacobsthal_of_fib_lt_lt {m i : ℕ} (hm : 3 ≤ m)
    (hi1 : Nat.fib m < i) (hi2 : i < Nat.fib (m + 1)) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) i < Nat.jacobsthal (m - 1) := by
  have hm4 : 4 ≤ m := by
    by_contra hm_lt
    have hm3 : m = 3 := by omega
    subst hm3
    have hf3 : Nat.fib 3 = 2 := by decide
    have hf4 : Nat.fib 4 = 3 := by decide
    rw [hf3] at hi1
    rw [show (3 : ℕ) + 1 = 4 by rfl, hf4] at hi2
    omega
  have hfib_rec : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two, show m - 1 + 1 = m by omega]
  set j := i - Nat.fib m
  have hshift :=
    nthZeroRunLength_zmod_two_fib_add hm (by omega : 1 ≤ j) (by omega : j < Nat.fib (m - 1))
  rw [show Nat.fib m + j = i by omega] at hshift
  rw [hshift]
  have hle := nthZeroRunLength_zmod_two_le_jacobsthal_of_lt_fib_succ (m := m - 2) (by omega)
    (by omega : 1 ≤ j)
    (by simpa [show m - 2 + 1 = m - 1 by omega] using (by omega : j < Nat.fib (m - 1)))
  have hlt_j : Nat.jacobsthal (m - 2) < Nat.jacobsthal (m - 1) := by
    have hlt := jacobsthal_lt_jacobsthal_succ (m := m - 2) (by omega)
    simpa [show m - 2 + 1 = m - 1 by omega] using hlt
  exact lt_of_le_of_lt (hle.trans (jacobsthal_mono (by omega))) hlt_j

private lemma exists_fib_lt_le {i : ℕ} (hi : 3 ≤ i) :
    ∃ m ≥ 3, Nat.fib m < i ∧ i ≤ Nat.fib (m + 1) := by
  have hex : ∃ k, i ≤ Nat.fib k := ⟨i + 5, le_trans (by omega) (Nat.le_fib_self (by omega))⟩
  let k₀ := Nat.find hex
  have hk₀_le : i ≤ Nat.fib k₀ := Nat.find_spec hex
  have hk₀_ge : 4 ≤ k₀ := by
    by_contra hlt
    have hfib_le : Nat.fib k₀ ≤ Nat.fib 3 := Nat.fib_mono (by omega)
    have : Nat.fib 3 = 2 := by decide
    omega
  refine ⟨k₀ - 1, by omega, ?_, ?_⟩
  · by_contra hle
    exact Nat.find_min hex (by omega : k₀ - 1 < k₀) (not_lt.mp hle)
  · rwa [show k₀ - 1 + 1 = k₀ by omega]

/-- Left-to-right maximum characterization for `Combinatorics.nthZeroRunLength` of
`fun n ↦ (tt n : ZMod 2)`: `IsLeftToRightMaxAt (...) i ↔ ∃ k ≥ 2, i = Nat.fib k`. -/
theorem isLeftToRightMaxAt_zmod_two_iff (i : ℕ) :
    Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength fun n ↦ (tt n : ZMod 2)) i ↔
      ∃ k ≥ 2, i = Nat.fib k := by
  constructor
  · intro hrec
    have hi1 : 1 ≤ i := isLeftToRightMaxAt_pos hrec
    rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | hi3
    · exact ⟨2, le_rfl, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · obtain ⟨m, hm3, hlt, hle⟩ := exists_fib_lt_le hi3
      rcases hle.eq_or_lt with rfl | hlt_succ
      · exact ⟨m + 1, by omega, rfl⟩
      · have hfail :
            Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) i <
              Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) (Nat.fib m) := by
          rw [nthZeroRunLength_zmod_two_fib (by omega : 2 ≤ m)]
          exact nthZeroRunLength_zmod_two_lt_jacobsthal_of_fib_lt_lt hm3 hlt hlt_succ
        exact False.elim
          (not_isLeftToRightMaxAt_of_lt (Nat.fib_pos.mpr (by omega)) hlt hfail hrec)
  · rintro ⟨k, hk, rfl⟩
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · simpa using Combinatorics.isLeftToRightMaxAt_one _
    · have h1 : Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) 1 = 1 := by
        have h := nthZeroRunLength_zmod_two_fib (k := 2) (by decide)
        simpa using h
      have h2 : Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) 2 = 1 := by
        simpa [show Nat.fib 3 = 2 by decide] using
          nthZeroRunLength_zmod_two_fib (k := 3) (by decide)
      rw [show Nat.fib 3 = 2 by decide]
      refine ⟨by decide, fun j hj1 hj2 ↦ ?_⟩
      have : j = 1 := by omega
      subst this
      rw [h1, h2]
    · refine isLeftToRightMaxAt_of_strict (Nat.fib_pos.mpr (by omega)) fun j hj1 hj2 ↦ ?_
      have hle := nthZeroRunLength_zmod_two_le_jacobsthal_of_lt_fib_succ (m := k - 1) (by omega) hj1
        (by simpa [show k - 1 + 1 = k by omega] using hj2)
      have hjac := jacobsthal_lt_jacobsthal_succ (m := k - 2) (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at hjac
      rw [nthZeroRunLength_zmod_two_fib (by omega)]
      exact lt_of_le_of_lt (hle.trans (jacobsthal_mono (by omega))) hjac

/-- Left-to-right maximum characterization for `Combinatorics.nthZeroRunLength` of
`fun n ↦ tt n % 2`. -/
theorem isLeftToRightMaxAt_mod_two_iff (i : ℕ) :
    Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength fun n ↦ tt n % 2) i ↔
      ∃ k ≥ 2, i = Nat.fib k := by
  rw [show Combinatorics.nthZeroRunLength (fun n ↦ tt n % 2) =
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) from
    funext nthZeroRunLength_mod_two_eq]
  exact isLeftToRightMaxAt_zmod_two_iff i

/-! ### Complete Zero-Run Spectrum `Z_{2,m}(y)` and Bivariate Generating Function -/

/-- The zero-run enumerator `Z_{2,m}(y)` of `tt n mod 2` on `0 ≤ n < 2 ^ m`. -/
noncomputable def z2 (m : ℕ) : Polynomial ℤ :=
  zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) (2 ^ m)

/-- Definitional expansion of `z2`. -/
theorem z2_def (m : ℕ) : z2 m = zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) (2 ^ m) :=
  rfl

/-- `zeroRunEnumerator` agrees on `fun n ↦ tt n % 2` and `fun n ↦ (tt n : ZMod 2)`. -/
theorem zeroRunEnumerator_mod_two_eq (N : ℕ) :
    zeroRunEnumerator (fun n ↦ tt n % 2) N = zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) N :=
  zeroRunEnumerator_congr_zero fun n _ ↦ by
    rw [← Nat.dvd_iff_mod_eq_zero, ← zmod_two_cast_eq_zero_iff]

/-- `z2 m` also equals `zeroRunEnumerator (fun n ↦ tt n % 2) (2 ^ m)`. -/
theorem z2_eq_mod_two (m : ℕ) : z2 m = zeroRunEnumerator (fun n ↦ tt n % 2) (2 ^ m) := by
  rw [z2_def, zeroRunEnumerator_mod_two_eq]

private lemma zmod_two_tt_ne_zero_val {n : ℕ} (h : ¬ 2 ∣ tt n) : (tt n : ZMod 2) ≠ 0 :=
  zmod_two_tt_ne_zero_of_not_dvd h

/-- Base value `z2 0 = 0`. -/
theorem z2_zero : z2 0 = 0 := by
  have hf0 : (tt 0 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_zero]; decide)
  rw [z2_def, pow_zero, show (1 : ℕ) = 0 + 1 from rfl,
    zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 0) hf0,
    zeroRunEnumerator_zero]

/-- Base value `z2 1 = Polynomial.X`. -/
theorem z2_one : z2 1 = Polynomial.X := by
  have hf0 : (tt 0 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_zero]; decide)
  have hf2 : (tt 2 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_two]; decide)
  have h1 : zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl,
      zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 0) hf0,
      zeroRunEnumerator_zero]
  have h3 := zeroRunEnumerator_step_of_ne_zero (f := fun n ↦ (tt n : ZMod 2))
    (x := 0) (y := 2) (by decide) hf0 hf2 fun k hk1 hk2 ↦ by
      have : k = 1 := by omega
      subst this
      exact zmod_two_tt_eq_zero_of_dvd (by rw [tt_one])
  have hx : Polynomial.monomial 1 (1 : ℤ) = Polynomial.X := by
    simpa using (Polynomial.X_pow_eq_monomial (R := ℤ) 1).symm
  rw [h1, zero_add, show 2 - 0 - 1 = 1 by decide,
    ite_eq_right_iff.mpr (by decide), hx] at h3
  rw [z2_def, pow_one,
    ← zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 2) hf2, h3]

/-- Base value `z2 2 = (2 : ℤ) • Polynomial.X`. -/
theorem z2_two : z2 2 = (2 : ℤ) • Polynomial.X := by
  have hf2 : (tt 2 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_two]; decide)
  have hf4 : (tt 4 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_four]; decide)
  have h3 : zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) 3 = Polynomial.X := by
    have hz1 := z2_one
    rw [z2_def, pow_one] at hz1
    rwa [zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 2) hf2]
  have h5 := zeroRunEnumerator_step_of_ne_zero (f := fun n ↦ (tt n : ZMod 2))
    (x := 2) (y := 4) (by decide) hf2 hf4 fun k hk1 hk2 ↦ by
      have : k = 3 := by omega
      subst this
      exact zmod_two_tt_eq_zero_of_dvd (by rw [tt_three]; decide)
  have hx : Polynomial.monomial 1 (1 : ℤ) = Polynomial.X := by
    simpa using (Polynomial.X_pow_eq_monomial (R := ℤ) 1).symm
  rw [h3, show 4 - 2 - 1 = 1 by decide, ite_eq_right_iff.mpr (by decide), hx, ← two_smul ℤ] at h5
  rw [z2_def, show (2 : ℕ) ^ 2 = 4 from rfl,
    ← zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 4) hf4, h5]

/-- Base value `z2 3 = (2 : ℤ) • Polynomial.X + Polynomial.X ^ 3`. -/
theorem z2_three : z2 3 = (2 : ℤ) • Polynomial.X + Polynomial.X ^ 3 := by
  have hf4 : (tt 4 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_four]; decide)
  have hf8 : (tt 8 : ZMod 2) ≠ 0 := zmod_two_tt_ne_zero_val (by rw [tt_eight]; decide)
  have h5 : zeroRunEnumerator (fun n ↦ (tt n : ZMod 2)) 5 = (2 : ℤ) • Polynomial.X := by
    have hz2 := z2_two
    rw [z2_def, show (2 : ℕ) ^ 2 = 4 from rfl] at hz2
    rwa [zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 4) hf4]
  have h9 := zeroRunEnumerator_step_of_ne_zero (f := fun n ↦ (tt n : ZMod 2))
    (x := 4) (y := 8) (by decide) hf4 hf8 fun k hk1 hk2 ↦ by
      rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl
      · exact zmod_two_tt_eq_zero_of_dvd (by rw [tt_five]; decide)
      · exact zmod_two_tt_eq_zero_of_dvd (by rw [tt_six]; decide)
      · exact zmod_two_tt_eq_zero_of_dvd (by rw [tt_seven]; decide)
  rw [h5, show 8 - 4 - 1 = 3 by decide, ite_eq_right_iff.mpr (by decide),
    ← Polynomial.X_pow_eq_monomial] at h9
  rw [z2_def, show (2 : ℕ) ^ 3 = 8 from rfl,
    ← zeroRunEnumerator_succ_of_ne_zero (f := fun n ↦ (tt n : ZMod 2)) (N := 8) hf8, h9]

/-- Fundamental recurrence for the `p = 2` zero-run spectrum (`3 ≤ m`):
`z2 m = z2 (m - 1) + z2 (m - 2) - X ^ J_{m - 2} + X ^ J_m`. -/
theorem z2_recurrence {m : ℕ} (hm : 3 ≤ m) :
    z2 m =
      z2 (m - 1) + z2 (m - 2) - Polynomial.X ^ Nat.jacobsthal (m - 2) +
        Polynomial.X ^ Nat.jacobsthal m := by
  let f : ℕ → ZMod 2 := fun n ↦ (tt n : ZMod 2)
  set M := 2 ^ (m - 1)
  set K := 2 ^ (m - 2)
  let g : ℕ → ZMod 2 := fun k ↦ f (M + k)
  have hm_pow := two_pow_eq_add_two_pow (by omega : 1 ≤ m)
  have hM_pow : M = K + K := by
    have h := two_pow_eq_add_two_pow (by omega : 1 ≤ m - 1)
    rwa [show m - 1 - 1 = m - 2 by omega] at h
  have hM_nz : f M ≠ 0 := zmod_two_tt_two_pow_ne_zero (by omega)
  have hsplit := zeroRunEnumerator_add_of_sep (f := f) (M := M) (K := M) (Or.inr (Or.inr hM_nz))
  rw [← hm_pow] at hsplit
  have hg_congr : ∀ k < K, f k = 0 ↔ g k = 0 := by
    intro k hk
    have h2 := zmod_two_tt_two_pow_add_iff hm (hk.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega)))
    have hnot : ¬ k ≥ K := by omega
    change f (M + k) = 0 ↔ k ≥ K ∨ f k = 0 at h2
    simp [g, h2, hnot]
  have hpref_g : IsPrefixMaxZeroRun g K (maxAdmissibleModTwo (m - 2) + 1) (K - 1) :=
    (isPrefixMaxZeroRun_congr_zero hg_congr _ _).mp
      (isPrefixMaxZeroRun_terminal_two_pow (by omega : 1 ≤ m - 2))
  have hzeros_g : ∀ k < K, g (K + k) = 0 := fun k hk ↦
    (zmod_two_tt_two_pow_add_iff hm (by omega : K + k < M)).mpr (Or.inl (by omega))
  have hext := zeroRunEnumerator_add_zeros_right_of_isPrefixMaxZeroRun (Nat.two_pow_pos _)
    hpref_g hzeros_g
  rw [← hM_pow, ← zeroRunEnumerator_congr_zero hg_congr] at hext
  have hlen1 : K - (maxAdmissibleModTwo (m - 2) + 1) = Nat.jacobsthal (m - 2) := by
    have hlt := maxAdmissibleModTwo_lt (m - 2)
    rw [show K - (maxAdmissibleModTwo (m - 2) + 1) = K - 1 - maxAdmissibleModTwo (m - 2) by omega,
      two_pow_sub_one_sub_maxAdmissibleModTwo]
  have hlen2 : K - (maxAdmissibleModTwo (m - 2) + 1) + K = Nat.jacobsthal m := by
    rw [hlen1, Nat.add_comm, show m = (m - 2) + 2 by omega]
    exact (jacobsthal_add_two_eq_two_pow_add (m - 2)).symm
  rw [hlen2, hlen1, ← Polynomial.X_pow_eq_monomial, ← Polynomial.X_pow_eq_monomial] at hext
  rw [z2_def, z2_def, z2_def, hsplit, hext]
  ring

/-- Complete zero-run spectrum `Z_{2,m}(y)` for `2 ≤ m`:
`z2 m = (Nat.fib m : ℤ) • X + (∑ j ∈ Finset.Ico 3 m, (Nat.fib (m - j) : ℤ) • X ^ J_j) + X ^ J_m`. -/
theorem z2_eq {m : ℕ} (hm : 2 ≤ m) :
    z2 m =
      (Nat.fib m : ℤ) • Polynomial.X +
        (∑ j ∈ Finset.Ico 3 m, (Nat.fib (m - j) : ℤ) • Polynomial.X ^ Nat.jacobsthal j) +
        Polynomial.X ^ Nat.jacobsthal m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | rfl | hm5
    · simp [z2_two, two_smul]
    · simp only [z2_three, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.jacobsthal_three]
      rw [show (Nat.fib 3 : ℤ) = 2 by decide]
    · have h4 := z2_recurrence (m := 4) (by decide)
      rw [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl, z2_three, z2_two] at h4
      rw [show Finset.Ico 3 4 = {3} by decide, Finset.sum_singleton, h4]
      simp only [show Nat.fib 4 = 3 by decide, show Nat.fib 1 = 1 by decide,
        show Nat.jacobsthal 2 = 1 by decide, show Nat.jacobsthal 3 = 3 by decide,
        show Nat.jacobsthal 4 = 5 by decide, pow_one, two_smul]
      abel
    · have hrec := z2_recurrence (by omega : 3 ≤ m)
      rw [ih (m - 1) (by omega) (by omega), ih (m - 2) (by omega) (by omega)] at hrec
      have hsplit_ico : Finset.Ico 3 (m - 1) = Finset.Ico 3 (m - 2) ∪ {m - 2} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico 3 (m - 2)) {m - 2} := by simp
      have hdisj2 : Disjoint (Finset.Ico 3 (m - 2) ∪ {m - 2}) {m - 1} := by
        simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hsum1 :
          ∑ j ∈ Finset.Ico 3 (m - 1),
            (Nat.fib (m - 1 - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j =
          (∑ j ∈ Finset.Ico 3 (m - 2),
            (Nat.fib (m - 1 - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j) +
            (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal (m - 2) := by
        rw [hsplit_ico, Finset.sum_union hdisj, Finset.sum_singleton,
          show m - 1 - (m - 2) = 1 by omega, Nat.fib_one, Nat.cast_one, one_smul]
      have hsum2 :
          (∑ j ∈ Finset.Ico 3 (m - 2),
            (Nat.fib (m - 1 - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j) +
          (∑ j ∈ Finset.Ico 3 (m - 2),
            (Nat.fib (m - 2 - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j) =
          ∑ j ∈ Finset.Ico 3 (m - 2),
            (Nat.fib (m - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [← add_smul, ← Nat.cast_add]
        congr 2
        rw [show m - j = (m - 2 - j) + 2 by omega, Nat.fib_add_two,
          show m - 2 - j + 1 = m - 1 - j by omega, Nat.add_comm]
      have hico_m : Finset.Ico 3 m = (Finset.Ico 3 (m - 2) ∪ {m - 2}) ∪ {m - 1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hsum_target :
          ∑ j ∈ Finset.Ico 3 m,
            (Nat.fib (m - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j =
          (∑ j ∈ Finset.Ico 3 (m - 2),
            (Nat.fib (m - j) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal j) +
            (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal (m - 2) +
            (Polynomial.X : Polynomial ℤ) ^ Nat.jacobsthal (m - 1) := by
        rw [hico_m, Finset.sum_union hdisj2, Finset.sum_union hdisj, Finset.sum_singleton,
          Finset.sum_singleton, show m - (m - 2) = 2 by omega, show m - (m - 1) = 1 by omega]
        simp [Nat.fib_two, Nat.fib_one]
      have hfib_m :
          (Nat.fib (m - 1) : ℤ) • (Polynomial.X : Polynomial ℤ) +
            (Nat.fib (m - 2) : ℤ) • (Polynomial.X : Polynomial ℤ) =
            (Nat.fib m : ℤ) • (Polynomial.X : Polynomial ℤ) := by
        rw [← add_smul, ← Nat.cast_add]
        conv_rhs =>
          rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
            show m - 2 + 1 = m - 1 by omega, Nat.add_comm]
      rw [hsum1] at hrec
      rw [hrec, hsum_target, ← hfib_m, ← hsum2]
      abel

/-- The formal bivariate generating function `∑_{m ≥ 1} Z_{2,m}(y) t^m` in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def modTwoSpectrumGF : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun m ↦ if 1 ≤ m then z2 m else 0

/-- The formal generating series `∑_{j ≥ 1} y^{J_j} t^j` in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def jacobsthalPowerGF : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun j ↦ if 1 ≤ j then Polynomial.X ^ Nat.jacobsthal j else 0

/-- Definitional expansion of `modTwoSpectrumGF`. -/
theorem modTwoSpectrumGF_def :
    modTwoSpectrumGF = PowerSeries.mk fun m ↦ if 1 ≤ m then z2 m else 0 :=
  rfl

/-- Definitional expansion of `jacobsthalPowerGF`. -/
theorem jacobsthalPowerGF_def :
    jacobsthalPowerGF =
      PowerSeries.mk fun j ↦ if 1 ≤ j then Polynomial.X ^ Nat.jacobsthal j else 0 :=
  rfl

/-- Since `z2 0 = 0`, `modTwoSpectrumGF` equals `PowerSeries.mk z2`. -/
theorem modTwoSpectrumGF_eq_mk : modTwoSpectrumGF = PowerSeries.mk z2 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [modTwoSpectrumGF_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases m with _ | m
  · simp [z2_zero]
  · simp

/-- Multiplicative bivariate generating-function identity for `p = 2`:
`(1 - t - t ^ 2) * ∑_{m ≥ 1} Z_{2,m}(y) t^m = (1 - t ^ 2) * ∑_{j ≥ 1} y^{J_j} t^j`. -/
theorem one_sub_X_sub_X_sq_mul_modTwoSpectrumGF :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) * modTwoSpectrumGF =
      (1 - PowerSeries.X ^ 2) * jacobsthalPowerGF := by
  rw [sub_mul, sub_mul, one_mul, sub_mul, one_mul, modTwoSpectrumGF_eq_mk]
  refine PowerSeries.ext fun m ↦ ?_
  simp only [map_sub, PowerSeries.coeff_mk]
  rcases m with _ | _ | _ | k
  · simp [z2_zero, jacobsthalPowerGF_def]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, z2_zero, z2_one, sub_zero,
      PowerSeries.coeff_X_pow_mul', jacobsthalPowerGF_def, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul']
    simp
  · have h2l : PowerSeries.coeff 2
        ((PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 2 * PowerSeries.mk z2) = 0 := by
      have h := PowerSeries.coeff_X_pow_mul (PowerSeries.mk z2) 2 0
      simpa [z2_zero] using h
    have h2r : PowerSeries.coeff 2
        ((PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 2 * jacobsthalPowerGF) = 0 := by
      have h := PowerSeries.coeff_X_pow_mul jacobsthalPowerGF 2 0
      simpa [jacobsthalPowerGF_def] using h
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, z2_two, z2_one, h2l, h2r,
      jacobsthalPowerGF_def, PowerSeries.coeff_mk]
    simp [two_smul]
  · rw [show k + 1 + 1 + 1 = k + 3 by omega, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, show k + 3 = (k + 1) + 2 by omega,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, jacobsthalPowerGF_def,
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    simp only [show 1 ≤ k + 1 + 2 by omega, ↓reduceIte, show 1 ≤ k + 1 by omega]
    have hrec := z2_recurrence (m := k + 1 + 2) (by omega)
    rw [show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 + 2 - 2 = k + 1 by omega] at hrec
    rw [hrec]
    ring

/-- Explicit rational generating-function identity in `(Polynomial ℤ)⟦X⟧`:
`modTwoSpectrumGF = (1 - t ^ 2) * (1 - t - t ^ 2)⁻¹ * ∑_{j ≥ 1} y^{J_j} t^j`. -/
theorem modTwoSpectrumGF_eq :
    modTwoSpectrumGF =
      (1 - PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) 1 *
        jacobsthalPowerGF := by
  have hinv := PowerSeries.invOfUnit_mul
    (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) 1 (by simp [pow_two])
  have hmul := congrArg
    (PowerSeries.invOfUnit
      (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) 1 * ·)
    one_sub_X_sub_X_sq_mul_modTwoSpectrumGF
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [hmul]
  ring

/-! ### Benchmark Evaluations -/

example :
    z2 4 = (3 : ℤ) • Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 5 ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 2)) (Nat.fib 5) = Nat.jacobsthal 4 := by
  refine ⟨?_, nthZeroRunLength_zmod_two_fib (k := 5) (by decide)⟩
  rw [z2_eq (m := 4) (by decide), show Finset.Ico 3 4 = {3} by decide, Finset.sum_singleton]
  simp [show Nat.fib 4 = 3 by decide, show Nat.fib 1 = 1 by decide]

end Papers.arxiv_2609_25742
