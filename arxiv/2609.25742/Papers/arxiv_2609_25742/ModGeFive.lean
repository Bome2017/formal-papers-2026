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

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2609_25742.Prelim

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The Case `p ≥ 5`: Forbidden Residue Intervals, `p`-adic Valuation, and Boundary Stability

This module formalizes the first half of Section 5 (`p ≥ 5`) of Sen-Peng Eu, Zai-Ting Huang, and
Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`,
covering the multiscale forbidden intervals `I_q`, boundary points `u_q, v_q, w_q`, odd-scale
quotient identity (`\label{lem:Interval}`), multiscale `p`-adic valuation formula
(`\label{prop:padic}`), and `p`-adic boundary stability (`\label{lem:boundary}`). Zero-run
classification, record values, and spectra `Z_{p,m}(y)` are developed in
`Papers.arxiv_2609_25742.ModGeFiveSpectrum`.

## Main declarations

* `Papers.arxiv_2609_25742.uBound`, `Papers.arxiv_2609_25742.vBound`,
  `Papers.arxiv_2609_25742.wBound`, `Papers.arxiv_2609_25742.runLenA`,
  `Papers.arxiv_2609_25742.runLenB`, `Papers.arxiv_2609_25742.forbiddenInterval`: boundary
  points `u_q, v_q, w_q`, scale run lengths `A(q), B(q)`, and multiscale forbidden interval `I_q`.
* `Papers.arxiv_2609_25742.nat_div_sub_eq_ite_mem_forbiddenInterval`,
  `Papers.arxiv_2609_25742.floor_sub_eq_ite_mem_forbiddenInterval`: odd-scale quotient and
  rational-floor identity.
* `Papers.arxiv_2609_25742.padicValNat_tt_eq_sum_Ico`,
  `Papers.arxiv_2609_25742.padicValNat_tt_eq_tsum`,
  `Papers.arxiv_2609_25742.dvd_tt_iff_exists_mem_forbiddenInterval`,
  `Papers.arxiv_2609_25742.dvd_tt_iff_exists_mem_Icc_of_lt_pow`: multiscale `p`-adic valuation
  and divisibility criteria for `tt n`.
* `Papers.arxiv_2609_25742.boundary_mod_pow_notMem_forbiddenInterval`,
  `Papers.arxiv_2609_25742.not_dvd_tt_pow_sub_one`,
  `Papers.arxiv_2609_25742.zmod_tt_pow_sub_one_ne_zero`: boundary stability across `p`-adic
  scales and non-vanishing modulo `p` at block endpoints.

## Source correspondence

* Section 5 (`\label{sec:pge5}`): `forbiddenInterval`, `uBound`, `vBound`, `wBound`, `runLenA`,
  `runLenB`.
* `\label{lem:Interval}`: `nat_div_sub_eq_ite_mem_forbiddenInterval`, `nat_div_three_mul_sub_two`,
  `floor_sub_eq_ite_mem_forbiddenInterval`, `int_ediv_sub_eq_ite_mem_forbiddenInterval`.
* `\label{prop:padic}`: `padicValNat_tt_eq_sum_Ico`, `padicValNat_tt_eq_tsum`,
  `dvd_tt_iff_exists_mem_forbiddenInterval`, `dvd_tt_iff_exists_mem_Icc_of_lt_pow`.
* `\label{lem:boundary}`: `boundary_mod_pow_notMem_forbiddenInterval`, `not_dvd_tt_pow_sub_one`,
  `zmod_tt_ne_zero_of_mem_boundary`, and boundary scaling identities `vBound_mul_odd`,
  `uBound_mul_mod_three_eq_one`, `uBound_mul_mod_three_eq_two`, `wBound_mul_mod_three_eq_one`,
  `wBound_mul_mod_three_eq_two`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat

private lemma odd_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Odd p :=
  hp.odd_of_ne_two (by omega)

private lemma prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h0
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-! ### Forbidden Intervals and Scale Boundary Points -/

/-- Lower boundary point `u_q = \lfloor (q + 1) / 3 \rfloor` at scale `q`. -/
def uBound (q : ℕ) : ℕ := (q + 1) / 3

/-- Definitional unfolding of `uBound`. -/
theorem uBound_def (q : ℕ) : uBound q = (q + 1) / 3 := rfl

/-- Middle boundary point `v_q = \lfloor (q + 1) / 2 \rfloor` at scale `q`. -/
def vBound (q : ℕ) : ℕ := (q + 1) / 2

/-- Definitional unfolding of `vBound`. -/
theorem vBound_def (q : ℕ) : vBound q = (q + 1) / 2 := rfl

/-- Upper boundary point `w_q = \lfloor (2q + 1) / 3 \rfloor` at scale `q`. -/
def wBound (q : ℕ) : ℕ := (2 * q + 1) / 3

/-- Definitional unfolding of `wBound`. -/
theorem wBound_def (q : ℕ) : wBound q = (2 * q + 1) / 3 := rfl

/-- Length `A(q) = v_q - u_q - 1` of the first new zero run at scale `q`. -/
def runLenA (q : ℕ) : ℕ := vBound q - uBound q - 1

/-- Definitional unfolding of `runLenA`. -/
theorem runLenA_def (q : ℕ) : runLenA q = vBound q - uBound q - 1 := rfl

/-- Length `B(q) = q - w_q - 1` of the second new zero run at scale `q`. -/
def runLenB (q : ℕ) : ℕ := q - wBound q - 1

/-- Definitional unfolding of `runLenB`. -/
theorem runLenB_def (q : ℕ) : runLenB q = q - wBound q - 1 := rfl

/-- Multiscale forbidden residue interval
`I_q = [\lceil (q + 2) / 3 \rceil, (q - 1) / 2] \cup [\lceil (2q + 2) / 3 \rceil, q - 1]`. -/
def forbiddenInterval (q : ℕ) : Finset ℕ :=
  Finset.Icc ((q + 4) / 3) ((q - 1) / 2) ∪ Finset.Icc ((2 * q + 4) / 3) (q - 1)

/-- Definitional unfolding of `forbiddenInterval`. -/
theorem forbiddenInterval_def (q : ℕ) :
    forbiddenInterval q =
      Finset.Icc ((q + 4) / 3) ((q - 1) / 2) ∪ Finset.Icc ((2 * q + 4) / 3) (q - 1) := rfl

/-- Membership criterion for `forbiddenInterval q` in arithmetic floor coordinates. -/
theorem mem_forbiddenInterval (q r : ℕ) :
    r ∈ forbiddenInterval q ↔
      ((q + 4) / 3 ≤ r ∧ r ≤ (q - 1) / 2) ∨ ((2 * q + 4) / 3 ≤ r ∧ r ≤ q - 1) := by
  simp [forbiddenInterval_def, Finset.mem_union, Finset.mem_Icc]

private lemma natCeil_rat_div_three (m : ℕ) : ⌈(m : ℚ) / 3⌉₊ = (m + 2) / 3 := by
  apply le_antisymm
  · have h : (m : ℚ) ≤ 3 * (((m + 2) / 3 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : m ≤ 3 * ((m + 2) / 3))
    rw [Nat.ceil_le]; linarith
  · by_contra hlt
    have h1 : (⌈(m : ℚ) / 3⌉₊ : ℚ) ≤ (((m + 2) / 3 - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : ⌈(m : ℚ) / 3⌉₊ ≤ (m + 2) / 3 - 1)
    have h3 : m ≤ 3 * ((m + 2) / 3 - 1) := by
      exact_mod_cast (by linarith [le_trans (Nat.le_ceil _) h1] :
        (m : ℚ) ≤ 3 * (((m + 2) / 3 - 1 : ℕ) : ℚ))
    omega

/-- Ceiling-endpoint equivalence for `forbiddenInterval q`. -/
theorem forbiddenInterval_eq_ceil (q : ℕ) :
    forbiddenInterval q = Finset.Icc ⌈((q : ℚ) + 2) / 3⌉₊ ((q - 1) / 2) ∪
      Finset.Icc ⌈(2 * (q : ℚ) + 2) / 3⌉₊ (q - 1) := by
  rw [forbiddenInterval_def, show ⌈((q : ℚ) + 2) / 3⌉₊ = (q + 4) / 3 from by
      simpa [Nat.cast_add] using natCeil_rat_div_three (q + 2),
    show ⌈(2 * (q : ℚ) + 2) / 3⌉₊ = (2 * q + 4) / 3 from by
      simpa [Nat.cast_add, Nat.cast_mul, show 2 * q + 2 + 2 = 2 * q + 4 by omega] using
        natCeil_rat_div_three (2 * q + 2)]

/-- Boundary-point form `I_q = [u_q + 1, v_q - 1] \cup [w_q + 1, q - 1]`. -/
theorem forbiddenInterval_eq_bounds (q : ℕ) :
    forbiddenInterval q =
      Finset.Icc (uBound q + 1) (vBound q - 1) ∪ Finset.Icc (wBound q + 1) (q - 1) := by
  rw [forbiddenInterval_def, uBound_def, vBound_def, wBound_def,
    show (q + 1) / 3 + 1 = (q + 4) / 3 by omega, show (q + 1) / 2 - 1 = (q - 1) / 2 by omega,
    show (2 * q + 1) / 3 + 1 = (2 * q + 4) / 3 by omega]

/-- Membership criterion for `forbiddenInterval q` in terms of `uBound`, `vBound`, and `wBound`. -/
theorem mem_forbiddenInterval_iff_bounds (q r : ℕ) :
    r ∈ forbiddenInterval q ↔
      (uBound q + 1 ≤ r ∧ r ≤ vBound q - 1) ∨ (wBound q + 1 ≤ r ∧ r ≤ q - 1) := by
  rw [forbiddenInterval_eq_bounds]; simp [Finset.mem_union, Finset.mem_Icc]

/-- Strict separation `uBound q < vBound q` for `q ≥ 3`. -/
theorem uBound_lt_vBound {q : ℕ} (hq : 3 ≤ q) : uBound q < vBound q := by
  rw [uBound_def, vBound_def]; omega

/-- Ordering `vBound q ≤ wBound q` for `q ≥ 3`. -/
theorem vBound_le_wBound {q : ℕ} (hq : 3 ≤ q) : vBound q ≤ wBound q := by
  rw [vBound_def, wBound_def]; omega

/-- Upper bound `wBound q < q` for `q ≥ 3`. -/
theorem wBound_lt {q : ℕ} (hq : 3 ≤ q) : wBound q < q := by rw [wBound_def]; omega

/-- Upper bound `wBound q ≤ q - 2` for `q ≥ 5`. -/
theorem wBound_le_sub_two {q : ℕ} (hq : 5 ≤ q) : wBound q ≤ q - 2 := by rw [wBound_def]; omega

/-- Lower bound `2 ≤ uBound q` for `q ≥ 5`. -/
theorem two_le_uBound {q : ℕ} (hq : 5 ≤ q) : 2 ≤ uBound q := by rw [uBound_def]; omega

/-- Lower bound `3 ≤ vBound q` for `q ≥ 5`. -/
theorem three_le_vBound {q : ℕ} (hq : 5 ≤ q) : 3 ≤ vBound q := by rw [vBound_def]; omega

/-- Lower bound `3 ≤ wBound q` for `q ≥ 5`. -/
theorem three_le_wBound {q : ℕ} (hq : 5 ≤ q) : 3 ≤ wBound q := by rw [wBound_def]; omega

/-- Positivity `0 < runLenB q` for `q ≥ 5`. -/
theorem runLenB_pos {q : ℕ} (hq : 5 ≤ q) : 0 < runLenB q := by
  rw [runLenB_def]; have := wBound_le_sub_two hq; omega

/-- Every element of `forbiddenInterval q` lies in `[1, q - 1]`. -/
theorem forbiddenInterval_subset_Icc (q : ℕ) : forbiddenInterval q ⊆ Finset.Icc 1 (q - 1) := by
  intro r hr; rw [mem_forbiddenInterval] at hr; rw [Finset.mem_Icc]; omega

/-- `0` never belongs to `forbiddenInterval q`. -/
theorem zero_notMem_forbiddenInterval (q : ℕ) : 0 ∉ forbiddenInterval q := fun h0 ↦ by
  have hmem := Finset.mem_Icc.mp (forbiddenInterval_subset_Icc q h0); omega

/-- `uBound q` never belongs to `forbiddenInterval q`. -/
theorem uBound_notMem_forbiddenInterval (q : ℕ) : uBound q ∉ forbiddenInterval q := by
  rw [mem_forbiddenInterval_iff_bounds, uBound_def, wBound_def]; omega

/-- `vBound q` never belongs to `forbiddenInterval q` for `q ≥ 3`. -/
theorem vBound_notMem_forbiddenInterval {q : ℕ} (hq : 3 ≤ q) : vBound q ∉ forbiddenInterval q := by
  rw [mem_forbiddenInterval_iff_bounds]
  have h1 : 1 ≤ vBound q := by rw [vBound_def]; omega
  have h2 := vBound_le_wBound hq; omega

/-- `wBound q` never belongs to `forbiddenInterval q`. -/
theorem wBound_notMem_forbiddenInterval (q : ℕ) : wBound q ∉ forbiddenInterval q := by
  rw [mem_forbiddenInterval_iff_bounds, uBound_def, vBound_def, wBound_def]; omega

/-- `q` never belongs to `forbiddenInterval q`. -/
theorem self_notMem_forbiddenInterval (q : ℕ) : q ∉ forbiddenInterval q := fun hq ↦ by
  have hmem := Finset.mem_Icc.mp (forbiddenInterval_subset_Icc q hq); omega

/-- The low safe region `[0, uBound q]` avoids `forbiddenInterval q`. -/
theorem safe_low_notMem_forbiddenInterval {q x : ℕ} (hx : x ≤ uBound q) :
    x ∉ forbiddenInterval q := by
  rw [mem_forbiddenInterval_iff_bounds]; rw [uBound_def] at hx; rw [uBound_def, wBound_def]; omega

/-- The middle safe region `[vBound q, wBound q]` avoids `forbiddenInterval q` for `q ≥ 3`. -/
theorem safe_middle_notMem_forbiddenInterval {q x : ℕ} (hq : 3 ≤ q)
    (hx1 : vBound q ≤ x) (hx2 : x ≤ wBound q) : x ∉ forbiddenInterval q := by
  rw [mem_forbiddenInterval_iff_bounds]; have hv1 : 1 ≤ vBound q := by rw [vBound_def]; omega
  omega

/-! ### Key Technical Quotient Lemma -/

private lemma nat_div_sub_eq_ite_of_lt {q r : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hr1 : 1 ≤ r) (hrq : r < q) :
    (3 * r - 2) / q = (2 * r - 1) / q + if r ∈ forbiddenInterval q then 1 else 0 := by
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  obtain ⟨d3, hd3_eq⟩ : ∃ d3, d3 = (3 * r - 2) / q := ⟨_, rfl⟩
  obtain ⟨d2, hd2_eq⟩ : ∃ d2, d2 = (2 * r - 1) / q := ⟨_, rfl⟩
  rw [← hd3_eq, ← hd2_eq]
  have h3_lt : d3 < 3 := hd3_eq ▸ Nat.div_lt_of_lt_mul (by omega)
  have h2_lt : d2 < 2 := hd2_eq ▸ Nat.div_lt_of_lt_mul (by omega)
  have hd3_zero : d3 = 0 ↔ r ≤ uBound q := by
    rw [hd3_eq, uBound_def, Nat.div_eq_zero_iff]; omega
  have hd3_two : d3 = 2 ↔ wBound q + 1 ≤ r := by
    rw [wBound_def]; constructor
    · intro h; have hmul := Nat.div_mul_le_self (3 * r - 2) q; rw [← hd3_eq, h] at hmul; omega
    · intro hr; rw [hd3_eq]
      exact le_antisymm (by omega) ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hd2_zero : d2 = 0 ↔ r ≤ vBound q - 1 := by
    rw [hd2_eq, vBound_def, Nat.div_eq_zero_iff]; omega
  have hv1 : 1 ≤ vBound q := by rw [vBound_def]; omega
  have huv := uBound_lt_vBound hq; have hvw := vBound_le_wBound hq
  split_ifs with hmem
  · rw [mem_forbiddenInterval_iff_bounds] at hmem
    rcases hmem with ⟨hu, hv⟩ | ⟨hw, _⟩
    · have := mt hd3_zero.mp (by omega); have := mt hd3_two.mp (by omega)
      rw [hd2_zero.mpr hv]; omega
    · have := mt hd2_zero.mp (by omega); rw [hd3_two.mpr hw]; omega
  · rw [mem_forbiddenInterval_iff_bounds] at hmem
    rcases le_or_gt r (uBound q) with hu | hu
    · rw [hd3_zero.mpr hu, hd2_zero.mpr (by omega)]
    · have hvw_r : r ≤ wBound q := by by_contra hgt; exact hmem (Or.inr ⟨by omega, by omega⟩)
      have hv_r : vBound q ≤ r := by by_contra hlt; exact hmem (Or.inl ⟨by omega, by omega⟩)
      have := mt hd3_zero.mp (by omega); have := mt hd3_two.mp (by omega)
      have := mt hd2_zero.mp (by omega); omega

/-- Additive form of the odd-scale quotient lemma. -/
theorem nat_div_three_mul_sub_two {q x : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) (hx : 1 ≤ x) :
    (3 * x - 2) / q =
      (2 * x - 1) / q + x / q + if x % q ∈ forbiddenInterval q then 1 else 0 := by
  have hq0 : 0 < q := by omega
  set a := x / q; set r := x % q
  have hx_eq : x = q * a + r := (Nat.div_add_mod x q).symm
  have hrq : r < q := Nat.mod_lt x hq0
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with ha0 | ha1
      · simp [ha0, hr0] at hx_eq; omega
      · exact ha1
    have h3a : 1 ≤ 3 * a := by omega
    have h2a : 1 ≤ 2 * a := by omega
    have h3m : 3 * (q * a) = q * (3 * a - 1) + q := by zify [h3a]; ring
    have h2m : 2 * (q * a) = q * (2 * a - 1) + q := by zify [h2a]; ring
    have h3 : 3 * x - 2 = q * (3 * a - 1) + (q - 2) := by rw [hx_eq, hr0, Nat.add_zero, h3m]; omega
    have h2 : 2 * x - 1 = q * (2 * a - 1) + (q - 1) := by rw [hx_eq, hr0, Nat.add_zero, h2m]; omega
    have hd3 : (3 * x - 2) / q = 3 * a - 1 := by
      rw [h3, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - 2 < q), Nat.add_zero]
    have hd2 : (2 * x - 1) / q = 2 * a - 1 := by
      rw [h2, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.add_zero]
    have hnot : x % q ∉ forbiddenInterval q := by
      simpa [r, hr0] using zero_notMem_forbiddenInterval q
    rw [hd3, hd2, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]; omega
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
    have h3 : 3 * x - 2 = q * (3 * a) + (3 * r - 2) := by
      rw [hx_eq, show 3 * (q * a + r) = q * (3 * a) + 3 * r by ring]; omega
    have h2 : 2 * x - 1 = q * (2 * a) + (2 * r - 1) := by
      rw [hx_eq, show 2 * (q * a + r) = q * (2 * a) + 2 * r by ring]; omega
    rw [h3, Nat.mul_add_div hq0, h2, Nat.mul_add_div hq0,
      nat_div_sub_eq_ite_of_lt hq hq_odd hr1 hrq]
    change 3 * a + ((2 * r - 1) / q + if x % q ∈ forbiddenInterval q then 1 else 0) =
      2 * a + (2 * r - 1) / q + a + if x % q ∈ forbiddenInterval q then 1 else 0
    omega

/-- Subtractive natural-number form of the odd-scale quotient lemma. -/
theorem nat_div_sub_eq_ite_mem_forbiddenInterval {q x : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hx : 1 ≤ x) :
    (3 * x - 2) / q - (2 * x - 1) / q - x / q =
      if x % q ∈ forbiddenInterval q then 1 else 0 := by
  have h := nat_div_three_mul_sub_two hq hq_odd hx; omega

/-- Rational floor form of the odd-scale quotient lemma. -/
theorem floor_sub_eq_ite_mem_forbiddenInterval {q x : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hx : 1 ≤ x) :
    ⌊((3 * (x : ℤ) - 2 : ℤ) : ℚ) / q⌋ - ⌊((2 * (x : ℤ) - 1 : ℤ) : ℚ) / q⌋ -
        ⌊((x : ℤ) : ℚ) / q⌋ = if x % q ∈ forbiddenInterval q then (1 : ℤ) else 0 := by
  have h3 : ((3 * (x : ℤ) - 2 : ℤ) : ℚ) = (((3 * x - 2 : ℕ) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (3 * (x : ℤ) - 2 : ℤ) = ((3 * x - 2 : ℕ) : ℤ))
  have h2 : ((2 * (x : ℤ) - 1 : ℤ) : ℚ) = (((2 * x - 1 : ℕ) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (2 * (x : ℤ) - 1 : ℤ) = ((2 * x - 1 : ℕ) : ℤ))
  rw [h3, h2, show ((x : ℤ) : ℚ) = ((x : ℕ) : ℚ) by norm_cast, Rat.floor_natCast_div_natCast,
    Rat.floor_natCast_div_natCast, Rat.floor_natCast_div_natCast]
  have hnat := nat_div_three_mul_sub_two hq hq_odd hx; simp only [Int.ofNat_ediv_ofNat]
  split_ifs with hmem <;> simp only [hmem, ↓reduceIte] at hnat <;> omega

/-- Integer `ediv` form of the odd-scale quotient lemma. -/
theorem int_ediv_sub_eq_ite_mem_forbiddenInterval {q x : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hx : 1 ≤ x) :
    (3 * (x : ℤ) - 2) / q - (2 * (x : ℤ) - 1) / q - (x : ℤ) / q =
      if x % q ∈ forbiddenInterval q then (1 : ℤ) else 0 := by
  have hfl := floor_sub_eq_ite_mem_forbiddenInterval hq hq_odd hx
  rwa [Rat.floor_intCast_div_natCast, Rat.floor_intCast_div_natCast,
    Rat.floor_intCast_div_natCast] at hfl

/-! ### Multiscale `p`-adic Valuation Formula for `tt n` -/

private lemma notMem_forbiddenInterval_mod_pow_of_lt {p n j : ℕ} (hp : 5 ≤ p)
    (hjn : 3 * n + 1 < p ^ j) : (n + 1) % p ^ j ∉ forbiddenInterval (p ^ j) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp at hjn
  have hpj : 5 ≤ p ^ j := le_trans hp (Nat.le_self_pow hj0 p)
  rw [Nat.mod_eq_of_lt (by omega : n + 1 < p ^ j), mem_forbiddenInterval]; omega

private lemma notMem_forbiddenInterval_mod_pow_of_lt_pow {p n m j : ℕ} (hp : 5 ≤ p)
    (hn : n < p ^ m) (hmj : m < j) : (n + 1) % p ^ j ∉ forbiddenInterval (p ^ j) := by
  refine notMem_forbiddenInterval_mod_pow_of_lt hp (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right
    (by omega) hmj))
  rw [_root_.pow_succ']; nlinarith [Nat.one_le_pow m p (by omega)]

/-- Finite-sum multiscale formula for `padicValNat p (tt n)`. -/
theorem padicValNat_tt_eq_sum_Ico {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) {B : ℕ}
    (hB : Nat.log p (3 * n + 1) < B) :
    padicValNat p (tt n) =
      ∑ j ∈ Finset.Ico 1 B, if (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) then 1 else 0 := by
  have h3 := padicValNat_factorial_eq_sum_div_Ico hp hB
  have h2 := padicValNat_factorial_eq_sum_div_Ico hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : 2 * n + 1 ≤ 3 * n + 1)) hB)
  have h1 := padicValNat_factorial_eq_sum_div_Ico hp
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : n + 1 ≤ 3 * n + 1)) hB)
  have hadd := padicValNat_tt_add hp n
  have hsum : ∑ j ∈ Finset.Ico 1 B, (3 * n + 1) / p ^ j =
      ∑ j ∈ Finset.Ico 1 B, (2 * n + 1) / p ^ j + ∑ j ∈ Finset.Ico 1 B, (n + 1) / p ^ j +
        ∑ j ∈ Finset.Ico 1 B, if (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) then 1 else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
    have hlem := nat_div_three_mul_sub_two (le_trans (by omega : 3 ≤ p)
      (Nat.le_self_pow (by omega : j ≠ 0) p)) (odd_prime_ge_five hp hp5).pow (Nat.succ_pos n)
    rwa [show 3 * (n + 1) - 2 = 3 * n + 1 by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hlem
  rw [h3, h2, h1] at hadd; omega

/-- Truncated multiscale formula for `padicValNat p (tt n)` when `n < p ^ m`. -/
theorem padicValNat_tt_eq_sum_Icc_of_lt_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {n m : ℕ} (hn : n < p ^ m) :
    padicValNat p (tt n) =
      ∑ j ∈ Finset.Icc 1 m, if (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) then 1 else 0 := by
  let B := max (Nat.log p (3 * n + 1) + 1) (m + 1)
  have hB : Nat.log p (3 * n + 1) < B := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  rw [padicValNat_tt_eq_sum_Ico hp hp5 n hB]
  have hsub : Finset.Icc 1 m ⊆ Finset.Ico 1 B := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]
    exact ⟨hj.1, lt_of_le_of_lt hj.2 (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _))⟩
  refine (Finset.sum_subset hsub fun j hj hjnot ↦ ?_).symm
  rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc] at hjnot
  have hmj : m < j := by omega
  simp [notMem_forbiddenInterval_mod_pow_of_lt_pow hp5 hn hmj]

/-- Infinite-sum (`tsum`) multiscale formula for `padicValNat p (tt n)`. -/
theorem padicValNat_tt_eq_tsum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    padicValNat p (tt n) =
      ∑' j : ℕ, if 1 ≤ j ∧ (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) then 1 else 0 := by
  let B := Nat.log p (3 * n + 1) + 1; have hB : Nat.log p (3 * n + 1) < B := Nat.lt_succ_self _
  rw [padicValNat_tt_eq_sum_Ico hp hp5 n hB]; symm; rw [tsum_eq_sum (s := Finset.Ico 1 B)]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Ico] at hj; simp [hj.1]
  · intro j hj; rw [Finset.mem_Ico] at hj; by_cases hj1 : 1 ≤ j
    · have hBj : B ≤ j := by omega
      simp [hj1, notMem_forbiddenInterval_mod_pow_of_lt hp5 (lt_of_lt_of_le
        (Nat.lt_pow_of_log_lt hp.one_lt hB) (Nat.pow_le_pow_right hp.pos hBj))]
    · simp [hj1]

/-- Shifted (`j + 1`) infinite-sum multiscale formula for `padicValNat p (tt n)`. -/
theorem padicValNat_tt_eq_tsum_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    padicValNat p (tt n) =
      ∑' j : ℕ, if (n + 1) % p ^ (j + 1) ∈ forbiddenInterval (p ^ (j + 1)) then 1 else 0 := by
  let B := Nat.log p (3 * n + 1) + 1; have hB : Nat.log p (3 * n + 1) < B := Nat.lt_succ_self _
  rw [padicValNat_tt_eq_sum_Ico hp hp5 n hB]; symm; rw [tsum_eq_sum (s := Finset.range (B - 1))]
  · rw [← Ico_zero_eq_range, Finset.sum_Ico_add'
      (fun j ↦ if (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) then 1 else 0) 0 (B - 1) 1,
      Nat.zero_add, Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))]
  · intro j hj; rw [Finset.mem_range] at hj; have hBj1 : B ≤ j + 1 := by omega
    simp [notMem_forbiddenInterval_mod_pow_of_lt hp5 (lt_of_lt_of_le
      (Nat.lt_pow_of_log_lt hp.one_lt hB) (Nat.pow_le_pow_right hp.pos hBj1))]

/-- Divisibility criterion: `p ∣ tt n` iff `(n + 1) % p ^ j ∈ I_{p^j}` for some `j ≥ 1`. -/
theorem dvd_tt_iff_exists_mem_forbiddenInterval {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    p ∣ tt n ↔ ∃ j ≥ 1, (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) := by
  let B := Nat.log p (3 * n + 1) + 1; have hB : Nat.log p (3 * n + 1) < B := Nat.lt_succ_self _
  rw [dvd_tt_iff_pos_padicValNat hp, padicValNat_tt_eq_sum_Ico hp hp5 n hB, Finset.sum_pos_iff]
  constructor
  · rintro ⟨j, hj, hjpos⟩; rw [Finset.mem_Ico] at hj
    by_cases hmem : (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j)
    · exact ⟨j, hj.1, hmem⟩
    · simp [hmem] at hjpos
  · rintro ⟨j, hj1, hmem⟩
    have hjB : j < B := by
      by_contra hge
      exact notMem_forbiddenInterval_mod_pow_of_lt hp5 (lt_of_lt_of_le
        (Nat.lt_pow_of_log_lt hp.one_lt hB) (Nat.pow_le_pow_right hp.pos (by omega))) hmem
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjB⟩, by simp [hmem]⟩

/-- Truncated-scale divisibility criterion for `n < p ^ m`. -/
theorem dvd_tt_iff_exists_mem_Icc_of_lt_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {n m : ℕ} (hn : n < p ^ m) :
    p ∣ tt n ↔ ∃ j ∈ Finset.Icc 1 m, (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) := by
  rw [dvd_tt_iff_pos_padicValNat hp, padicValNat_tt_eq_sum_Icc_of_lt_pow hp hp5 hn,
    Finset.sum_pos_iff]
  constructor
  · rintro ⟨j, hj, hjpos⟩
    by_cases hmem : (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j)
    · exact ⟨j, hj, hmem⟩
    · simp [hmem] at hjpos
  · rintro ⟨j, hj, hmem⟩; exact ⟨j, hj, by simp [hmem]⟩

/-- `ZMod p` vanishing criterion for `tt n` in terms of `forbiddenInterval (p ^ j)`. -/
theorem zmod_tt_eq_zero_iff_exists_mem_forbiddenInterval {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) : (tt n : ZMod p) = 0 ↔ ∃ j ≥ 1, (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) := by
  rw [ZMod.natCast_eq_zero_iff]; exact dvd_tt_iff_exists_mem_forbiddenInterval hp hp5 n

/-- Truncated-scale `ZMod p` vanishing criterion for `tt n` when `n < p ^ m`. -/
theorem zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {n m : ℕ} (hn : n < p ^ m) :
    (tt n : ZMod p) = 0 ↔ ∃ j ∈ Finset.Icc 1 m, (n + 1) % p ^ j ∈ forbiddenInterval (p ^ j) := by
  rw [ZMod.natCast_eq_zero_iff]; exact dvd_tt_iff_exists_mem_Icc_of_lt_pow hp hp5 hn

/-- Scale-reduction criterion inside `[0, p ^ (m + 1))`. -/
theorem zmod_tt_eq_zero_iff_of_lt_pow_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m n : ℕ} (hn : n < p ^ (m + 1)) :
    (tt n : ZMod p) = 0 ↔
      (tt (n % p ^ m) : ZMod p) = 0 ∨ n + 1 ∈ forbiddenInterval (p ^ (m + 1)) := by
  rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 hn,
    zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (Nat.mod_lt n (pow_pos hp.pos m))]
  have htop : (n + 1) % p ^ (m + 1) ∈ forbiddenInterval (p ^ (m + 1)) ↔
      n + 1 ∈ forbiddenInterval (p ^ (m + 1)) := by
    rcases (by omega : n + 1 ≤ p ^ (m + 1)).eq_or_lt with heq | hlt
    · rw [heq, Nat.mod_self]; simp [zero_notMem_forbiddenInterval, self_notMem_forbiddenInterval]
    · rw [Nat.mod_eq_of_lt hlt]
  constructor
  · rintro ⟨j, hj, hmem⟩; rw [Finset.mem_Icc] at hj
    rcases hj.2.eq_or_lt with rfl | hjm
    · exact Or.inr (htop.mp hmem)
    · have h1 : n % p ^ m ≡ n [MOD p ^ j] :=
        (Nat.mod_modEq n (p ^ m)).of_dvd (Nat.pow_dvd_pow p (by omega))
      exact Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, by
        simpa [Nat.ModEq] using (h1.add_right 1).symm ▸ hmem⟩
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · rw [Finset.mem_Icc] at hj
      have h1 : n % p ^ m ≡ n [MOD p ^ j] :=
        (Nat.mod_modEq n (p ^ m)).of_dvd (Nat.pow_dvd_pow p hj.2)
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, Nat.le_succ_of_le hj.2⟩, by
        simpa [Nat.ModEq] using (h1.add_right 1) ▸ hmem⟩
    · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, htop.mpr hmem⟩

/-! ### Boundary Scaling Identities and Stability Across `p`-adic Scales -/

/-- Multiplicative scaling identity for `vBound` under odd factors `P`. -/
theorem vBound_mul_odd {P s : ℕ} (hP : Odd P) : vBound (P * s) = (P / 2) * s + vBound s := by
  rw [vBound_def, vBound_def]; obtain ⟨a, ha⟩ := hP; rw [show P / 2 = a by omega, ha,
    show (2 * a + 1) * s + 1 = (s + 1) + 2 * (a * s) by ring, Nat.add_mul_div_left _ _ (by omega)]
  ring

/-- Multiplicative scaling identity for `uBound` when `P ≡ 1 (mod 3)`. -/
theorem uBound_mul_mod_three_eq_one {P s : ℕ} (hP : P % 3 = 1) :
    uBound (P * s) = (P / 3) * s + uBound s := by
  have hP' : P = 3 * (P / 3) + 1 := by omega
  rw [uBound_def, uBound_def]; nth_rw 1 [hP']
  rw [show (3 * (P / 3) + 1) * s + 1 = (s + 1) + 3 * ((P / 3) * s) by ring,
    Nat.add_mul_div_left _ _ (by omega)]; ring

/-- Multiplicative scaling identity for `wBound` when `P ≡ 1 (mod 3)`. -/
theorem wBound_mul_mod_three_eq_one {P s : ℕ} (hP : P % 3 = 1) :
    wBound (P * s) = 2 * (P / 3) * s + wBound s := by
  have hP' : P = 3 * (P / 3) + 1 := by omega
  rw [wBound_def, wBound_def]; nth_rw 1 [hP']
  rw [show 2 * ((3 * (P / 3) + 1) * s) + 1 = (2 * s + 1) + 3 * (2 * (P / 3) * s) by ring,
    Nat.add_mul_div_left _ _ (by omega)]; ring

/-- Multiplicative scaling identity for `uBound` when `P ≡ 2 (mod 3)`. -/
theorem uBound_mul_mod_three_eq_two {P s : ℕ} (hP : P % 3 = 2) :
    uBound (P * s) = (P / 3) * s + wBound s := by
  have hP' : P = 3 * (P / 3) + 2 := by omega
  rw [uBound_def, wBound_def]; nth_rw 1 [hP']
  rw [show (3 * (P / 3) + 2) * s + 1 = (2 * s + 1) + 3 * ((P / 3) * s) by ring,
    Nat.add_mul_div_left _ _ (by omega)]; ring

/-- Multiplicative scaling identity for `wBound` when `P ≡ 2 (mod 3)`. -/
theorem wBound_mul_mod_three_eq_two {P s : ℕ} (hP : P % 3 = 2) :
    wBound (P * s) = (2 * (P / 3) + 1) * s + uBound s := by
  have hP' : P = 3 * (P / 3) + 2 := by omega
  rw [wBound_def, uBound_def]; nth_rw 1 [hP']
  rw [show 2 * ((3 * (P / 3) + 2) * s) + 1 = (s + 1) + 3 * ((2 * (P / 3) + 1) * s) by ring,
    Nat.add_mul_div_left _ _ (by omega)]; ring

/-- Every boundary point `{u_q, v_q, w_q, q}` at scale `q = p ^ m` avoids `I_{p^j}`. -/
theorem boundary_mod_pow_notMem_forbiddenInterval {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ)
    {x : ℕ} (hx : x ∈ ({uBound (p ^ m), vBound (p ^ m), wBound (p ^ m), p ^ m} : Set ℕ)) :
    ∀ j ≥ 1, x % p ^ j ∉ forbiddenInterval (p ^ j) := by
  intro j hj; have hpj5 : 5 ≤ p ^ j := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hle_q : x ≤ p ^ m := by
    rcases hx with rfl | rfl | rfl | rfl <;> [rw [uBound_def]; rw [vBound_def]; rw [wBound_def];
      exact le_rfl] <;> omega
  rcases le_or_gt j m with hjm | hmj
  · set P := p ^ (m - j)
    have hq_eq : p ^ m = P * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
    have hP_odd : Odd P := (odd_prime_ge_five hp hp5).pow
    have hP3 : P % 3 ≠ 0 := fun h0 ↦ prime_mod_three_ne_zero hp hp5
      (Nat.mod_eq_zero_of_dvd (Nat.Prime.dvd_of_dvd_pow (by decide) (Nat.dvd_of_mod_eq_zero h0)))
    have hu_lt : uBound (p ^ j) < p ^ j := by rw [uBound_def]; omega
    have hv_lt : vBound (p ^ j) < p ^ j := by rw [vBound_def]; omega
    have hw_lt : wBound (p ^ j) < p ^ j := wBound_lt (by omega)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hq_eq]; rcases (by omega : P % 3 = 1 ∨ P % 3 = 2) with hP1 | hP2
      · rw [uBound_mul_mod_three_eq_one hP1, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hu_lt]; exact uBound_notMem_forbiddenInterval (p ^ j)
      · rw [uBound_mul_mod_three_eq_two hP2, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hw_lt]; exact wBound_notMem_forbiddenInterval (p ^ j)
    · rw [hq_eq, vBound_mul_odd hP_odd, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hv_lt]; exact vBound_notMem_forbiddenInterval (by omega)
    · rw [hq_eq]; rcases (by omega : P % 3 = 1 ∨ P % 3 = 2) with hP1 | hP2
      · rw [wBound_mul_mod_three_eq_one hP1, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hw_lt]; exact wBound_notMem_forbiddenInterval (p ^ j)
      · rw [wBound_mul_mod_three_eq_two hP2, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hu_lt]; exact uBound_notMem_forbiddenInterval (p ^ j)
    · rw [hq_eq, Nat.mul_mod_left]; exact zero_notMem_forbiddenInterval (p ^ j)
  · have h5 : 5 * p ^ m ≤ p ^ j := by
      calc 5 * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hp5
        _ = p ^ (m + 1) := (_root_.pow_succ' p m).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hmj
    rw [Nat.mod_eq_of_lt (by omega : x < p ^ j), mem_forbiddenInterval]; omega

/-- Non-divisibility of `tt (x - 1)` by `p` when `x` is a scale boundary point of `p ^ m`. -/
theorem not_dvd_tt_of_mem_boundary {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) {x : ℕ}
    (hx_pos : 1 ≤ x)
    (hx : x ∈ ({uBound (p ^ m), vBound (p ^ m), wBound (p ^ m), p ^ m} : Set ℕ)) :
    ¬ p ∣ tt (x - 1) := by
  rw [dvd_tt_iff_exists_mem_forbiddenInterval hp hp5 (x - 1)]
  rintro ⟨j, hj, hmem⟩; rw [Nat.sub_add_cancel hx_pos] at hmem
  exact boundary_mod_pow_notMem_forbiddenInterval hp hp5 m hx j hj hmem

/-- Non-vanishing of `(tt (x - 1) : ZMod p)` at scale boundary points `x` of `p ^ m`. -/
theorem zmod_tt_ne_zero_of_mem_boundary {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) {x : ℕ}
    (hx_pos : 1 ≤ x)
    (hx : x ∈ ({uBound (p ^ m), vBound (p ^ m), wBound (p ^ m), p ^ m} : Set ℕ)) :
    (tt (x - 1) : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact not_dvd_tt_of_mem_boundary hp hp5 m hx_pos hx

/-- At every scale `m ≥ 0`, `p ∤ tt (p ^ m - 1)`. -/
theorem not_dvd_tt_pow_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    ¬ p ∣ tt (p ^ m - 1) :=
  not_dvd_tt_of_mem_boundary hp hp5 m (Nat.one_le_pow m p hp.pos) (by simp)

/-- At every scale `m ≥ 0`, `(tt (p ^ m - 1) : ZMod p) ≠ 0`. -/
theorem zmod_tt_pow_sub_one_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    (tt (p ^ m - 1) : ZMod p) ≠ 0 :=
  zmod_tt_ne_zero_of_mem_boundary hp hp5 m (Nat.one_le_pow m p hp.pos) (by simp)

/-- Multiples `c * p ^ m` avoid `forbiddenInterval (p ^ j)` for all `1 ≤ j ≤ m`. -/
theorem mul_pow_mod_notMem_forbiddenInterval (p m c : ℕ) :
    ∀ j ∈ Finset.Icc 1 m, (c * p ^ m) % p ^ j ∉ forbiddenInterval (p ^ j) := fun j hj ↦ by
  rw [Finset.mem_Icc] at hj
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hj.2) c)]
  exact zero_notMem_forbiddenInterval (p ^ j)

/-! ### Benchmark Examples -/

example : forbiddenInterval 5 = {4} ∧
    forbiddenInterval 25 = Finset.Icc 9 12 ∪ Finset.Icc 18 24 ∧
    forbiddenInterval 125 = Finset.Icc 43 62 ∪ Finset.Icc 84 124 ∧
    forbiddenInterval 7 = {3, 6} ∧
    forbiddenInterval 49 = Finset.Icc 17 24 ∪ Finset.Icc 34 48 ∧
    forbiddenInterval 343 = Finset.Icc 115 171 ∪ Finset.Icc 230 342 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩ <;> rw [forbiddenInterval_def]

end Papers.arxiv_2609_25742
