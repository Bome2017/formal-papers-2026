module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power Subadditivity, $\ell^p$ Norm Monotonicity, and Rolle Root-Counting Lemmas

This module formalizes the power-subadditivity and finite-dimensional $\ell^p$ norm monotonicity
facts together with the repeated Rolle's theorem root-counting and monotone derivative-crossing
principles from Appendix A.2 of `arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid*
by Alvan Arulandu), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.rpow_add_le_add_rpow`,
  `Papers.arxiv_2606_14698.rpow_add_lt_add_rpow`,
  `Papers.arxiv_2606_14698.rpow_sum_le_sum_rpow`: subadditivity of $x \mapsto x^p$ for
  $p \in (0, 1]$.
- `Papers.arxiv_2606_14698.piLp_norm_antitone`,
  `Papers.arxiv_2606_14698.piLp_norm_le_card_mul`,
  `Papers.arxiv_2606_14698.lp_norm_antitone`,
  `Papers.arxiv_2606_14698.lp_norm_le_card_mul`,
  `Papers.arxiv_2606_14698.lp_norm_eq_iff`: $\ell^p$ norm monotonicity and equality
  characterization on `PiLp` and `Fin n → ℝ` for $0 < p < q$.
- `Papers.arxiv_2606_14698.exists_strictMono_deriv_eq_zero`,
  `Papers.arxiv_2606_14698.atMostTwo_roots_of_atMostOne_deriv_root`,
  `Papers.arxiv_2606_14698.atMostOne_root_of_atMostOne_secondDeriv`: repeated Rolle's theorem
  root-counting bounds.
- `Papers.arxiv_2606_14698.min_le_of_deriv_nonpos_persistent`,
  `Papers.arxiv_2606_14698.le_max_of_deriv_nonneg_persistent`,
  `Papers.arxiv_2606_14698.min_limit_lt_of_forall_Ioo`,
  `Papers.arxiv_2606_14698.lt_max_limit_of_forall_Ioo`: monotone derivative-crossing and
  asymptotic boundary-extremum principles.

## Source correspondence

- `flat-x.tex`:
  - `\label{fact:xp-subadd}` (lines 1–10): `rpow_add_le_add_rpow`, `rpow_sum_le_sum_rpow`
  - `\label{fact:lp-monotonicity}` (lines 11–24): `piLp_norm_antitone`, `piLp_norm_le_card_mul`,
    `lp_norm_antitone`, `lp_norm_le_card_mul`, `lp_norm_eq_iff`
  - `\label{lemma:rolle}` (lines 95–100): `exists_strictMono_deriv_eq_zero`,
    `atMostTwo_roots_of_atMostOne_deriv_root`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Power Subadditivity and $\ell^p$ Monotonicity -/

section LpFacts

/-- Subadditivity `(x + y) ^ p ≤ x ^ p + y ^ p` for `p ∈ (0, 1]` and `x, y ≥ 0`. -/
theorem rpow_add_le_add_rpow {p x y : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.zero_rpow hp0.ne']
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  have hx_le : x / (x + y) ≤ (x / (x + y)) ^ p :=
    Real.self_le_rpow_of_le_one (div_nonneg hx hxy.le)
      (div_le_one_of_le₀ (by linarith) hxy.le) hp1
  have hy_le : y / (x + y) ≤ (y / (x + y)) ^ p :=
    Real.self_le_rpow_of_le_one (div_nonneg hy hxy.le)
      (div_le_one_of_le₀ (by linarith) hxy.le) hp1
  rw [Real.div_rpow hx hxy.le] at hx_le
  rw [Real.div_rpow hy hxy.le] at hy_le
  have hsum : (1 : ℝ) ≤ (x ^ p + y ^ p) / (x + y) ^ p := by
    rw [add_div]
    have h1 : x / (x + y) + y / (x + y) = 1 := by field_simp
    linarith
  exact (one_le_div (Real.rpow_pos_of_pos hxy p)).1 hsum

/-- Strict subadditivity `(x + y) ^ p < x ^ p + y ^ p` for `p < 1` and `x, y > 0`. -/
theorem rpow_add_lt_add_rpow {p x y : ℝ} (hp1 : p < 1) (hx : 0 < x)
    (hy : 0 < y) : (x + y) ^ p < x ^ p + y ^ p := by
  have hxy : 0 < x + y := add_pos hx hy
  have hx_lt1 : x / (x + y) < 1 := (div_lt_one hxy).2 (by linarith)
  have hy_lt1 : y / (x + y) < 1 := (div_lt_one hxy).2 (by linarith)
  have hx_lt : x / (x + y) < (x / (x + y)) ^ p :=
    Real.self_lt_rpow_of_lt_one (div_pos hx hxy) hx_lt1 hp1
  have hy_lt : y / (x + y) < (y / (x + y)) ^ p :=
    Real.self_lt_rpow_of_lt_one (div_pos hy hxy) hy_lt1 hp1
  rw [Real.div_rpow hx.le hxy.le] at hx_lt
  rw [Real.div_rpow hy.le hxy.le] at hy_lt
  have hsum : (1 : ℝ) < (x ^ p + y ^ p) / (x + y) ^ p := by
    rw [add_div]
    have h1 : x / (x + y) + y / (x + y) = 1 := by field_simp
    linarith
  exact (one_lt_div (Real.rpow_pos_of_pos hxy p)).1 hsum

/-- Finite-sum subadditivity `(∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p` for `p ∈ (0, 1]` and
nonnegative `f`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsub := rpow_add_le_add_rpow hp0 hp1 ha0 hs0
    have hrest := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    linarith

/-- Strict finite-sum subadditivity `(∑ i ∈ s, f i) ^ p < ∑ i ∈ s, f i ^ p` for `p ∈ (0, 1)`
when `f ≥ 0` has at least two strictly positive entries in `s`. -/
theorem rpow_sum_lt_sum_rpow_of_two_pos {ι : Type*} (s : Finset ι) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hne : i₁ ≠ i₂)
    (hpos₁ : 0 < f i₁) (hpos₂ : 0 < f i₂) :
    (∑ i ∈ s, f i) ^ p < ∑ i ∈ s, f i ^ p := by
  classical
  let s' := (s.erase i₁).erase i₂
  have hi₂' : i₂ ∈ s.erase i₁ := Finset.mem_erase.2 ⟨hne.symm, hi₂⟩
  have hsum_f : ∑ i ∈ s, f i = f i₁ + (f i₂ + ∑ i ∈ s', f i) := by
    rw [← Finset.add_sum_erase s f hi₁, ← Finset.add_sum_erase (s.erase i₁) f hi₂']
  have hsum_fp : ∑ i ∈ s, f i ^ p = f i₁ ^ p + (f i₂ ^ p + ∑ i ∈ s', f i ^ p) := by
    rw [← Finset.add_sum_erase s (fun i ↦ f i ^ p) hi₁,
      ← Finset.add_sum_erase (s.erase i₁) (fun i ↦ f i ^ p) hi₂']
  have hs'_nn : 0 ≤ ∑ i ∈ s', f i := Finset.sum_nonneg fun i hi ↦
    hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hs'_rpow : (∑ i ∈ s', f i) ^ p ≤ ∑ i ∈ s', f i ^ p :=
    rpow_sum_le_sum_rpow s' hp0 hp1.le fun i hi ↦
      hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hstep1 : (f i₂ + ∑ i ∈ s', f i) ^ p ≤ f i₂ ^ p + (∑ i ∈ s', f i) ^ p :=
    rpow_add_le_add_rpow hp0 hp1.le hpos₂.le hs'_nn
  have hstep2 : (f i₁ + (f i₂ + ∑ i ∈ s', f i)) ^ p <
      f i₁ ^ p + (f i₂ + ∑ i ∈ s', f i) ^ p :=
    rpow_add_lt_add_rpow hp1 hpos₁ (by linarith)
  rw [hsum_f, hsum_fp]
  linarith

/-- Lower $\ell^p$ monotonicity for `0 < p < q` and `x : Fin n → ℝ`:
`(∑ i, |x i| ^ q) ^ (1 / q) ≤ (∑ i, |x i| ^ p) ^ (1 / p)`. -/
theorem lp_norm_antitone {n : ℕ} (x : Fin n → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∑ i : Fin n, |x i| ^ q) ^ (1 / q) ≤ (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans hpq
  let S : ℝ := ∑ i : Fin n, |x i| ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hxi : ∀ i : Fin n, x i = 0 := fun i ↦ by
      have hle : |x i| ^ p ≤ S :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
      have h0 : |x i| ^ p = 0 := le_antisymm (hle.trans_eq hS0.symm)
        (Real.rpow_nonneg (abs_nonneg _) p)
      exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').1 h0)
    simp only [hxi, abs_zero, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne', Finset.sum_const_zero]
    rw [Real.zero_rpow (one_div_ne_zero hq.ne'), Real.zero_rpow (one_div_ne_zero hp.ne')]
  · have hterm : ∀ i : Fin n, |x i| ^ q ≤ S ^ (q / p - 1) * |x i| ^ p := fun i ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (x i)) with hxi0 | hxi_pos
      · simp [← hxi0, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
      · have hle_S : |x i| ^ p ≤ S :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
        have hle_pow : (|x i| ^ p) ^ (q / p - 1) ≤ S ^ (q / p - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hle_S
            (sub_nonneg.2 ((one_le_div hp).2 hpq.le))
        have hmul : (|x i| ^ p) ^ (q / p - 1) * |x i| ^ p = |x i| ^ q := by
          rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add hxi_pos]
          congr 1; field_simp; ring
        calc
          |x i| ^ q = (|x i| ^ p) ^ (q / p - 1) * |x i| ^ p := hmul.symm
          _ ≤ S ^ (q / p - 1) * |x i| ^ p :=
            mul_le_mul_of_nonneg_right hle_pow (Real.rpow_nonneg (abs_nonneg _) p)
    have hsum_le : ∑ i : Fin n, |x i| ^ q ≤ S ^ (q / p) := by
      calc
        ∑ i : Fin n, |x i| ^ q ≤ ∑ i : Fin n, S ^ (q / p - 1) * |x i| ^ p :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = S ^ (q / p - 1) * S := by rw [← Finset.mul_sum]
        _ = S ^ (q / p) := by
          nth_rw 2 [← Real.rpow_one S]
          rw [← Real.rpow_add hS_pos, sub_add_cancel]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      hsum_le (one_div_nonneg.2 hq.le)
    have hexp : q / p * (1 / q) = 1 / p := by field_simp
    rwa [← Real.rpow_mul hS_nn, hexp] at hpow

/-- Equality characterization for `lp_norm_antitone`: for `0 < p < q`,
`(∑ i, |x i| ^ q) ^ (1 / q) = (∑ i, |x i| ^ p) ^ (1 / p)` iff at most one coordinate `x i` is
nonzero. -/
theorem lp_norm_eq_iff {n : ℕ} (x : Fin n → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∑ i : Fin n, |x i| ^ q) ^ (1 / q) = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ↔
      ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j := by
  have hq : 0 < q := hp.trans hpq
  constructor
  · intro heq i₁ i₂ hi₁ hi₂
    by_contra hne
    let S : ℝ := ∑ i : Fin n, |x i| ^ p
    have hpos₁ : 0 < |x i₁| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hi₁) p
    have hpos₂ : 0 < |x i₂| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hi₂) p
    have hlt_S : ∀ i : Fin n, |x i| ^ p < S := fun i ↦ by
      rcases eq_or_ne i i₁ with rfl | hii₁
      · have hle : |x i| ^ p + |x i₂| ^ p ≤ S :=
          Finset.add_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (Finset.mem_univ i) (Finset.mem_univ i₂) hne
        linarith
      · have hle : |x i₁| ^ p + |x i| ^ p ≤ S :=
          Finset.add_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (Finset.mem_univ i₁) (Finset.mem_univ i) hii₁.symm
        linarith
    have hS_pos : 0 < S := hpos₁.trans (hlt_S i₁)
    have hterm_lt : ∀ i : Fin n, |x i| ^ q ≤ S ^ (q / p - 1) * |x i| ^ p := fun i ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (x i)) with hxi0 | hxi_pos
      · simp [← hxi0, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
      · have hle_pow : (|x i| ^ p) ^ (q / p - 1) ≤ S ^ (q / p - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) (hlt_S i).le
            (sub_nonneg.2 ((one_le_div hp).2 hpq.le))
        have hmul : (|x i| ^ p) ^ (q / p - 1) * |x i| ^ p = |x i| ^ q := by
          rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add hxi_pos]
          congr 1; field_simp; ring
        calc
          |x i| ^ q = (|x i| ^ p) ^ (q / p - 1) * |x i| ^ p := hmul.symm
          _ ≤ S ^ (q / p - 1) * |x i| ^ p :=
            mul_le_mul_of_nonneg_right hle_pow (Real.rpow_nonneg (abs_nonneg _) p)
    have hlt_i₁ : |x i₁| ^ q < S ^ (q / p - 1) * |x i₁| ^ p := by
      have hlt_pow : (|x i₁| ^ p) ^ (q / p - 1) < S ^ (q / p - 1) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) p) (hlt_S i₁)
          (sub_pos.2 ((one_lt_div hp).2 hpq))
      have hmul : (|x i₁| ^ p) ^ (q / p - 1) * |x i₁| ^ p = |x i₁| ^ q := by
        rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add (abs_pos.2 hi₁)]
        congr 1; field_simp; ring
      calc
        |x i₁| ^ q = (|x i₁| ^ p) ^ (q / p - 1) * |x i₁| ^ p := hmul.symm
        _ < S ^ (q / p - 1) * |x i₁| ^ p := mul_lt_mul_of_pos_right hlt_pow hpos₁
    have hsum_lt : ∑ i : Fin n, |x i| ^ q < S ^ (q / p) := by
      calc
        ∑ i : Fin n, |x i| ^ q < ∑ i : Fin n, S ^ (q / p - 1) * |x i| ^ p :=
          Finset.sum_lt_sum (fun i _ ↦ hterm_lt i) ⟨i₁, Finset.mem_univ i₁, hlt_i₁⟩
        _ = S ^ (q / p - 1) * S := by rw [← Finset.mul_sum]
        _ = S ^ (q / p) := by
          nth_rw 2 [← Real.rpow_one S]
          rw [← Real.rpow_add hS_pos, sub_add_cancel]
    have hpow := Real.rpow_lt_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      hsum_lt (one_div_pos.2 hq)
    have hexp : q / p * (1 / q) = 1 / p := by field_simp
    rw [← Real.rpow_mul hS_pos.le, hexp] at hpow
    exact hpow.ne heq
  · intro hatmost
    by_cases hex : ∃ i₀ : Fin n, x i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∀ i : Fin n, i ≠ i₀ → x i = 0 := fun i hi ↦ by
        by_contra hxi
        exact hi (hatmost i i₀ hxi hi₀)
      have hsum_q : ∑ i : Fin n, |x i| ^ q = |x i₀| ^ q :=
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hzero i hi, Real.zero_rpow hq.ne'])
          (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
      have hsum_p : ∑ i : Fin n, |x i| ^ p = |x i₀| ^ p :=
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hzero i hi, Real.zero_rpow hp.ne'])
          (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
      rw [hsum_q, hsum_p, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hq.ne', mul_one_div_cancel hp.ne']
    · push Not at hex
      simp only [hex, abs_zero, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne',
        Finset.sum_const_zero]
      rw [Real.zero_rpow (one_div_ne_zero hq.ne'), Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Upper $\ell^p$ monotonicity for `0 < p < q` and `x : Fin n → ℝ`:
`(∑ i, |x i| ^ p) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p - 1 / q) * (∑ i, |x i| ^ q) ^ (1 / q)`. -/
theorem lp_norm_le_card_mul {n : ℕ} (x : Fin n → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ≤
      (n : ℝ) ^ (1 / p - 1 / q) * (∑ i : Fin n, |x i| ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans hpq
  have hp_conj : (q / p).HolderConjugate (q / (q - p)) := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div hp).2 hpq, ?_⟩
    have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.ne'
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun i : Fin n ↦ |x i| ^ p)
    (fun _ : Fin n ↦ (1 : ℝ)) hp_conj
  simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), abs_one, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hholder
  have hpow_q : ∀ i : Fin n, (|x i| ^ p) ^ (q / p) = |x i| ^ q := fun i ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
  simp_rw [hpow_q] at hholder
  have h1 : (1 : ℝ) / (q / p) = p / q := by field_simp
  have h2 : (1 : ℝ) / (q / (q - p)) = 1 - p / q := by
    have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.ne'
    field_simp
  rw [h1, h2] at hholder
  have hsum_q_nn : 0 ≤ ∑ i : Fin n, |x i| ^ q :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  simp only [Fintype.card_fin] at hholder
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hholder (one_div_nonneg.2 hp.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hsum_q_nn _) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.rpow_mul hsum_q_nn, ← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
  have h1' : p / q * (1 / p) = 1 / q := by field_simp
  have h2' : (1 - p / q) * (1 / p) = 1 / p - 1 / q := by field_simp
  rw [h1', h2', mul_comm] at hpow
  exact hpow

/-- Canonical `PiLp` lower $\ell^p$ monotonicity for `0 < p < q ≤ ∞`:
`‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖`. -/
theorem piLp_norm_antitone {n : ℕ} (x : Fin n → ℝ) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpq : p < q) :
    ‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖ := by
  have hp_top : p ≠ ∞ := ne_top_of_lt hpq
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_sum hp_real]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (inv_ne_zero hp_real.ne')]
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      refine ciSup_le fun i ↦ ?_
      have hle : |x i| ^ p.toReal ≤ ∑ j : Fin n, |x j| ^ p.toReal :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle
        (one_div_nonneg.2 hp_real.le)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_real.ne', Real.rpow_one] at hpow
      simpa [Real.norm_eq_abs] using hpow
  · have hq0 : q ≠ 0 := (pos_of_gt hpq).ne'
    have hq_real : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
    rw [PiLp.norm_eq_sum hq_real, PiLp.norm_eq_sum hp_real]
    simpa [Real.norm_eq_abs] using lp_norm_antitone x hp_real hpq_real

/-- Canonical `PiLp` upper $\ell^p$ monotonicity for `0 < p < q ≤ ∞`:
`‖WithLp.toLp p x‖ ≤ (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * ‖WithLp.toLp q x‖`. -/
theorem piLp_norm_le_card_mul {n : ℕ} (x : Fin n → ℝ) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpq : p < q) :
    ‖WithLp.toLp p x‖ ≤
      (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * ‖WithLp.toLp q x‖ := by
  have hp_top : p ≠ ∞ := ne_top_of_lt hpq
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [ENNReal.toReal_top, div_zero, sub_zero, PiLp.norm_eq_ciSup, PiLp.norm_eq_sum hp_real]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (inv_ne_zero hp_real.ne')]
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let M : ℝ := ⨆ i : Fin n, ‖x i‖
      have hM_nn : 0 ≤ M := Real.iSup_nonneg fun i ↦ norm_nonneg (x i)
      have hbdd : BddAbove (Set.range fun i : Fin n ↦ ‖x i‖) := (Set.finite_range _).bddAbove
      have hsum : ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ (n : ℝ) * M ^ p.toReal := by
        calc
          ∑ i : Fin n, ‖x i‖ ^ p.toReal ≤ ∑ _i : Fin n, M ^ p.toReal :=
            Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (le_ciSup hbdd i) hp_real.le
          _ = (n : ℝ) * M ^ p.toReal := by simp
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum (one_div_nonneg.2 hp_real.le)
      rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hM_nn _),
        ← Real.rpow_mul hM_nn, mul_one_div_cancel hp_real.ne', Real.rpow_one] at hpow
      exact hpow
  · have hq0 : q ≠ 0 := (pos_of_gt hpq).ne'
    have hq_real : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
    rw [PiLp.norm_eq_sum hp_real, PiLp.norm_eq_sum hq_real]
    simpa [Real.norm_eq_abs] using lp_norm_le_card_mul x hp_real hpq_real

end LpFacts

/-! ### 2. Repeated Rolle Root Counting and Monotone Crossing Helpers -/

section RolleCounting

/-- Strict monotonicity of `f` on a convex set `s` from positive `HasDerivAt` values on
`interior s`. -/
theorem strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hfd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior s, 0 < f' x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [(hfd x (interior_subset hx)).deriv]; exact hpos x hx

/-- Strict antitonicity of `f` on a convex set `s` from negative `HasDerivAt` values on
`interior s`. -/
theorem strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hfd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ interior s, f' x < 0) :
    StrictAntiOn f s :=
  strictAntiOn_of_deriv_neg hs (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [(hfd x (interior_subset hx)).deriv]; exact hneg x hx

/-- Repeated Rolle's theorem: if `f : ℝ → ℝ` is continuous on `[a, b]` and vanishes at `n + 1`
strictly increasing points in `[a, b]`, then `deriv f` vanishes at `n` strictly increasing points
interlaced between them. -/
theorem exists_strictMono_deriv_eq_zero {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (r : Fin (n + 1) → ℝ) (hmono : StrictMono r) (ha : a ≤ r 0)
    (hb : r ⟨n, Nat.lt_succ_self n⟩ ≤ b) (hzero : ∀ k : Fin (n + 1), f (r k) = 0) :
    ∃ r' : Fin n → ℝ, StrictMono r' ∧
      (∀ k : Fin n, r k.castSucc < r' k ∧ r' k < r k.succ) ∧
      (∀ k : Fin n, deriv f (r' k) = 0) := by
  have step : ∀ k : Fin n, ∃ c : ℝ,
      (r k.castSucc < c ∧ c < r k.succ) ∧ deriv f c = 0 := fun k ↦ by
    have hlt : r k.castSucc < r k.succ := hmono Fin.castSucc_lt_succ
    have hsub_cc : Icc (r k.castSucc) (r k.succ) ⊆ Icc a b :=
      Icc_subset_Icc (ha.trans (hmono.monotone (Fin.zero_le k.castSucc)))
        ((hmono.monotone (Fin.le_last k.succ)).trans hb)
    obtain ⟨c, hc_oo, hc_eq⟩ := exists_deriv_eq_zero hlt (hcont.mono hsub_cc)
      (by rw [hzero k.castSucc, hzero k.succ])
    exact ⟨c, hc_oo, hc_eq⟩
  choose r' hr'_oo hr'_deriv using step
  refine ⟨r', fun j k hjk ↦ ?_, hr'_oo, hr'_deriv⟩
  have hj_lt : r' j < r j.succ := (hr'_oo j).2
  have hk_gt : r k.castSucc < r' k := (hr'_oo k).1
  have hle : r j.succ ≤ r k.castSucc := hmono.monotone hjk
  linarith

/-- Root-counting bound via Rolle's theorem: if `deriv f` vanishes at most once on `(a, b)`,
then `f` vanishes at most twice on `[a, b]`. -/
theorem atMostTwo_roots_of_atMostOne_deriv_root {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, deriv f x = 0 → deriv f y = 0 → x = y)
    {r₀ r₁ r₂ : ℝ} (h01 : r₀ < r₁) (h12 : r₁ < r₂)
    (ha : a ≤ r₀) (hb : r₂ ≤ b) (hz₀ : f r₀ = 0) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) :
    False := by
  let r : Fin 3 → ℝ := ![r₀, r₁, r₂]
  have hmono : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> linarith
  have hzero : ∀ k : Fin 3, f (r k) = 0 := fun k ↦ by fin_cases k <;> simp [r, hz₀, hz₁, hz₂]
  obtain ⟨r', hr'_mono, hr'_oo, hr'_deriv⟩ :=
    exists_strictMono_deriv_eq_zero hcont r hmono ha hb hzero
  have h0_lt : r 0 < r' 0 := (hr'_oo 0).1
  have h0_gt : r' 0 < r 1 := (hr'_oo 0).2
  have h1_lt : r 1 < r' 1 := (hr'_oo 1).1
  have h1_gt : r' 1 < r 2 := (hr'_oo 1).2
  change r₀ < r' 0 at h0_lt
  change r' 0 < r₁ at h0_gt
  change r₁ < r' 1 at h1_lt
  change r' 1 < r₂ at h1_gt
  have hr0_oo : r' 0 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hr1_oo : r' 1 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have heq := hderiv (r' 0) hr0_oo (r' 1) hr1_oo (hr'_deriv 0) (hr'_deriv 1)
  exact (hr'_mono (by decide : (0 : Fin 2) < 1)).ne heq

/-- If `f` vanishes at endpoints `a < b` and `deriv (deriv f)` has at most one root in `(a, b)`,
then `f` has at most one root in `(a, b)`. -/
theorem atMostOne_root_of_atMostOne_secondDeriv {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hcont1 : ContinuousOn (deriv f) (Ioo a b))
    (hderiv2 : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      deriv (deriv f) x = 0 → deriv (deriv f) y = 0 → x = y)
    (ha0 : f a = 0) (hb0 : f b = 0)
    (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (hfu : f u = 0) (hfv : f v = 0) :
    u = v := by
  by_contra huv
  wlog huv_lt : u < v generalizing u v
  · exact this v u hv hu hfv hfu (Ne.symm huv) ((ne_iff_lt_or_gt.1 huv).resolve_left huv_lt)
  let r : Fin 4 → ℝ := ![a, u, v, b]
  have hmono : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> linarith [hu.1, hv.2]
  have hzero : ∀ k : Fin 4, f (r k) = 0 := fun k ↦ by
    fin_cases k <;> simp [r, ha0, hfu, hfv, hb0]
  obtain ⟨r', hr'_mono, hr'_oo, hr'_deriv⟩ :=
    exists_strictMono_deriv_eq_zero hcont r hmono le_rfl le_rfl hzero
  have h0a : r 0 < r' 0 := (hr'_oo 0).1
  have h0u : r' 0 < r 1 := (hr'_oo 0).2
  have h1u : r 1 < r' 1 := (hr'_oo 1).1
  have h1v : r' 1 < r 2 := (hr'_oo 1).2
  have h2v : r 2 < r' 2 := (hr'_oo 2).1
  have h2b : r' 2 < r 3 := (hr'_oo 2).2
  change a < r' 0 at h0a
  change r' 0 < u at h0u
  change u < r' 1 at h1u
  change r' 1 < v at h1v
  change v < r' 2 at h2v
  change r' 2 < b at h2b
  have hsub1 : Icc (r' 0) (r' 2) ⊆ Ioo a b := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨r'', hr''_mono, hr''_oo, hr''_deriv⟩ :=
    exists_strictMono_deriv_eq_zero (hcont1.mono hsub1) r' hr'_mono le_rfl le_rfl hr'_deriv
  have k0a : r' 0 < r'' 0 := (hr''_oo 0).1
  have k0b : r'' 0 < r' 1 := (hr''_oo 0).2
  have k1a : r' 1 < r'' 1 := (hr''_oo 1).1
  have k1b : r'' 1 < r' 2 := (hr''_oo 1).2
  change r' 0 < r'' 0 at k0a
  change r'' 0 < r' 1 at k0b
  change r' 1 < r'' 1 at k1a
  change r'' 1 < r' 2 at k1b
  have hr0_oo : r'' 0 ∈ Ioo a b := ⟨by linarith, by linarith [hv.2]⟩
  have hr1_oo : r'' 1 ∈ Ioo a b := ⟨by linarith [hu.1], by linarith⟩
  have heq := hderiv2 (r'' 0) hr0_oo (r'' 1) hr1_oo (hr''_deriv 0) (hr''_deriv 1)
  exact (hr''_mono (by decide : (0 : Fin 2) < 1)).ne heq

/-- If `f` vanishes at `a < b`, `deriv (deriv f)` has at most one root in `(a, b)`, and
`a < z < x < y < b` with `f z < 0`, then we cannot have `0 ≤ f x` and `f y ≤ 0`. -/
theorem not_neg_nonneg_nonpos_of_atMostOne_secondDeriv {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hcont1 : ContinuousOn (deriv f) (Ioo a b))
    (hderiv2 : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      deriv (deriv f) x = 0 → deriv (deriv f) y = 0 → x = y)
    (ha0 : f a = 0) (hb0 : f b = 0)
    {z x y : ℝ} (hza : a < z) (hzx : z < x) (hxy : x < y) (hyb : y < b)
    (hfz : f z < 0) (hfx : 0 ≤ f x) (hfy : f y ≤ 0) : False := by
  have huniq := atMostOne_root_of_atMostOne_secondDeriv hcont hcont1 hderiv2 ha0 hb0
  have hx_oo : x ∈ Ioo a b := ⟨hza.trans hzx, hxy.trans hyb⟩
  have hy_oo : y ∈ Ioo a b := ⟨(hza.trans hzx).trans hxy, hyb⟩
  rcases eq_or_lt_of_le hfx with hfx0 | hfx_pos
  · rcases eq_or_lt_of_le hfy with hfy0 | hfy_neg
    · exact hxy.ne (huniq x y hx_oo hy_oo hfx0.symm hfy0)
    · by_cases hex_pos : ∃ w ∈ Ioo x b, 0 < f w
      · obtain ⟨w, hw_oo, hfw⟩ := hex_pos
        rcases lt_trichotomy w y with hwy | rfl | hyw
        · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo' hwy.le
            (hcont.mono (Icc_subset_Icc (hx_oo.1.le.trans hw_oo.1.le) hy_oo.2.le)) ⟨hfy_neg, hfw⟩
          have hxr₁ : x ≠ r₁ := by linarith [hw_oo.1, hr₁_oo.1]
          exact hxr₁ (huniq x r₁ hx_oo
            ⟨hx_oo.1.trans (hw_oo.1.trans hr₁_oo.1), hr₁_oo.2.trans hyb⟩ hfx0.symm hr₁)
        · linarith
        · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hyw.le
            (hcont.mono (Icc_subset_Icc hy_oo.1.le hw_oo.2.le)) ⟨hfy_neg, hfw⟩
          have hxr₁ : x ≠ r₁ := by linarith [hr₁_oo.1]
          exact hxr₁ (huniq x r₁ hx_oo
            ⟨hy_oo.1.trans hr₁_oo.1, hr₁_oo.2.trans hw_oo.2⟩ hfx0.symm hr₁)
      · push Not at hex_pos
        by_cases hex_left : ∃ u ∈ Ioo z x, 0 < f u
        · obtain ⟨u, hu_oo, hfu⟩ := hex_left
          obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hu_oo.1.le
            (hcont.mono (Icc_subset_Icc hza.le (hu_oo.2.le.trans hx_oo.2.le))) ⟨hfz, hfu⟩
          have hr₁x : r₁ ≠ x := by linarith [hr₁_oo.2, hu_oo.2]
          exact hr₁x (huniq r₁ x
            ⟨hza.trans hr₁_oo.1, hr₁_oo.2.trans (hu_oo.2.trans hx_oo.2)⟩ hx_oo hr₁ hfx0.symm)
        · push Not at hex_left
          have hloc : IsLocalMax f x := by
            rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
            refine ⟨Ioo z b, fun w hw ↦ ?_, isOpen_Ioo, ⟨hzx, hxy.trans hyb⟩⟩
            rcases lt_trichotomy w x with hwx | rfl | hxw
            · exact le_of_le_of_eq (hex_left w ⟨hw.1, hwx⟩) hfx0
            · exact le_rfl
            · exact le_of_le_of_eq (hex_pos w ⟨hxw, hw.2⟩) hfx0
          obtain ⟨c₁, hc₁_oo, hc₁_eq⟩ := exists_deriv_eq_zero hx_oo.1
            (hcont.mono (Icc_subset_Icc_right hx_oo.2.le)) (ha0.trans hfx0)
          obtain ⟨c₂, hc₂_oo, hc₂_eq⟩ := exists_deriv_eq_zero hx_oo.2
            (hcont.mono (Icc_subset_Icc_left hx_oo.1.le)) (hfx0.symm.trans hb0.symm)
          have hsub1 : Icc c₁ c₂ ⊆ Ioo a b :=
            fun w hw ↦ ⟨by linarith [hc₁_oo.1, hw.1], by linarith [hc₂_oo.2, hw.2]⟩
          exact atMostTwo_roots_of_atMostOne_deriv_root (hcont1.mono hsub1)
            (fun p hp q hq ↦
              hderiv2 p ⟨by linarith [hc₁_oo.1, hp.1], by linarith [hc₂_oo.2, hp.2]⟩
                q ⟨by linarith [hc₁_oo.1, hq.1], by linarith [hc₂_oo.2, hq.2]⟩)
            hc₁_oo.2 hc₂_oo.1 le_rfl le_rfl hc₁_eq hloc.deriv_eq_zero hc₂_eq
  · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hzx.le
      (hcont.mono (Icc_subset_Icc hza.le hx_oo.2.le)) ⟨hfz, hfx_pos⟩
    rcases eq_or_lt_of_le hfy with hfy0 | hfy_neg
    · have hr₁y : r₁ ≠ y := by linarith [hr₁_oo.2]
      exact hr₁y (huniq r₁ y ⟨hza.trans hr₁_oo.1, hr₁_oo.2.trans hx_oo.2⟩ hy_oo hr₁ hfy0)
    · obtain ⟨r₂, hr₂_oo, hr₂⟩ := intermediate_value_Ioo' hxy.le
        (hcont.mono (Icc_subset_Icc hx_oo.1.le hy_oo.2.le)) ⟨hfy_neg, hfx_pos⟩
      have hr₁₂ : r₁ ≠ r₂ := by linarith [hr₁_oo.2, hr₂_oo.1]
      exact hr₁₂ (huniq r₁ r₂ ⟨hza.trans hr₁_oo.1, hr₁_oo.2.trans hx_oo.2⟩
        ⟨hx_oo.1.trans hr₂_oo.1, hr₂_oo.2.trans hyb⟩ hr₁ hr₂)

/-- Dual crossing exclusion: if `f` vanishes at `a < b`, `deriv (deriv f)` has at most one root in
`(a, b)`, and `a < x < y < z < b` with `f z < 0`, then we cannot have `f x ≤ 0` and `0 ≤ f y`. -/
theorem not_nonpos_nonneg_neg_of_atMostOne_secondDeriv {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hcont1 : ContinuousOn (deriv f) (Ioo a b))
    (hderiv2 : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      deriv (deriv f) x = 0 → deriv (deriv f) y = 0 → x = y)
    (ha0 : f a = 0) (hb0 : f b = 0)
    {x y z : ℝ} (hax : a < x) (hxy : x < y) (hyz : y < z) (hzb : z < b)
    (hfx : f x ≤ 0) (hfy : 0 ≤ f y) (hfz : f z < 0) : False := by
  have huniq := atMostOne_root_of_atMostOne_secondDeriv hcont hcont1 hderiv2 ha0 hb0
  have hx_oo : x ∈ Ioo a b := ⟨hax, hxy.trans (hyz.trans hzb)⟩
  have hy_oo : y ∈ Ioo a b := ⟨hax.trans hxy, hyz.trans hzb⟩
  rcases eq_or_lt_of_le hfy with hfy0 | hfy_pos
  · rcases eq_or_lt_of_le hfx with hfx0 | hfx_neg
    · exact hxy.ne (huniq x y hx_oo hy_oo hfx0 hfy0.symm)
    · by_cases hex_pos : ∃ w ∈ Ioo a y, 0 < f w
      · obtain ⟨w, hw_oo, hfw⟩ := hex_pos
        rcases lt_trichotomy w x with hwx | rfl | hxw
        · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo' hwx.le
            (hcont.mono (Icc_subset_Icc hw_oo.1.le hx_oo.2.le)) ⟨hfx_neg, hfw⟩
          have hr₁y : r₁ ≠ y := by linarith [hr₁_oo.2]
          exact hr₁y (huniq r₁ y ⟨hw_oo.1.trans hr₁_oo.1, hr₁_oo.2.trans hx_oo.2⟩
            hy_oo hr₁ hfy0.symm)
        · linarith
        · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hxw.le
            (hcont.mono (Icc_subset_Icc hx_oo.1.le (hw_oo.2.le.trans hy_oo.2.le))) ⟨hfx_neg, hfw⟩
          have hr₁y : r₁ ≠ y := by linarith [hr₁_oo.2, hw_oo.2]
          exact hr₁y (huniq r₁ y
            ⟨hx_oo.1.trans hr₁_oo.1, hr₁_oo.2.trans (hw_oo.2.trans hy_oo.2)⟩ hy_oo hr₁ hfy0.symm)
      · push Not at hex_pos
        by_cases hex_right : ∃ u ∈ Ioo y z, 0 < f u
        · obtain ⟨u, hu_oo, hfu⟩ := hex_right
          obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo' hu_oo.2.le
            (hcont.mono (Icc_subset_Icc (hy_oo.1.le.trans hu_oo.1.le) hzb.le)) ⟨hfz, hfu⟩
          have hyr₁ : y ≠ r₁ := by linarith [hu_oo.1, hr₁_oo.1]
          exact hyr₁ (huniq y r₁ hy_oo
            ⟨hy_oo.1.trans (hu_oo.1.trans hr₁_oo.1), hr₁_oo.2.trans hzb⟩ hfy0.symm hr₁)
        · push Not at hex_right
          have hloc : IsLocalMax f y := by
            rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
            refine ⟨Ioo a z, fun w hw ↦ ?_, isOpen_Ioo, ⟨hax.trans hxy, hyz⟩⟩
            rcases lt_trichotomy w y with hwy | rfl | hyw
            · exact le_of_le_of_eq (hex_pos w ⟨hw.1, hwy⟩) hfy0
            · exact le_rfl
            · exact le_of_le_of_eq (hex_right w ⟨hyw, hw.2⟩) hfy0
          obtain ⟨c₁, hc₁_oo, hc₁_eq⟩ := exists_deriv_eq_zero hy_oo.1
            (hcont.mono (Icc_subset_Icc_right hy_oo.2.le)) (ha0.trans hfy0)
          obtain ⟨c₂, hc₂_oo, hc₂_eq⟩ := exists_deriv_eq_zero hy_oo.2
            (hcont.mono (Icc_subset_Icc_left hy_oo.1.le)) (hfy0.symm.trans hb0.symm)
          have hsub1 : Icc c₁ c₂ ⊆ Ioo a b :=
            fun w hw ↦ ⟨by linarith [hc₁_oo.1, hw.1], by linarith [hc₂_oo.2, hw.2]⟩
          exact atMostTwo_roots_of_atMostOne_deriv_root (hcont1.mono hsub1)
            (fun p hp q hq ↦
              hderiv2 p ⟨by linarith [hc₁_oo.1, hp.1], by linarith [hc₂_oo.2, hp.2]⟩
                q ⟨by linarith [hc₁_oo.1, hq.1], by linarith [hc₂_oo.2, hq.2]⟩)
            hc₁_oo.2 hc₂_oo.1 le_rfl le_rfl hc₁_eq hloc.deriv_eq_zero hc₂_eq
  · obtain ⟨r₂, hr₂_oo, hr₂⟩ := intermediate_value_Ioo' hyz.le
      (hcont.mono (Icc_subset_Icc hy_oo.1.le hzb.le)) ⟨hfz, hfy_pos⟩
    rcases eq_or_lt_of_le hfx with hfx0 | hfx_neg
    · have hxr₂ : x ≠ r₂ := by linarith [hr₂_oo.1]
      exact hxr₂ (huniq x r₂ hx_oo ⟨hy_oo.1.trans hr₂_oo.1, hr₂_oo.2.trans hzb⟩ hfx0 hr₂)
    · obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hxy.le
        (hcont.mono (Icc_subset_Icc hx_oo.1.le hy_oo.2.le)) ⟨hfx_neg, hfy_pos⟩
      have hr₁₂ : r₁ ≠ r₂ := by linarith [hr₁_oo.2, hr₂_oo.1]
      exact hr₁₂ (huniq r₁ r₂ ⟨hx_oo.1.trans hr₁_oo.1, hr₁_oo.2.trans (hyz.trans hzb)⟩
        ⟨hy_oo.1.trans hr₂_oo.1, hr₂_oo.2.trans hzb⟩ hr₁ hr₂)

/-- Monotone crossing principle on `[a, b]`: if `deriv f x ≤ 0 → ∀ y ∈ (x, b), deriv f y < 0`,
then `min (f a) (f b) ≤ f t` for all `t ∈ [a, b]`, with strict inequality on `(a, b)`. -/
theorem min_le_of_deriv_nonpos_persistent {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hpers : ∀ x ∈ Ioo a b, deriv f x ≤ 0 → ∀ y ∈ Ioo x b, deriv f y < 0) :
    (∀ t ∈ Icc a b, min (f a) (f b) ≤ f t) ∧
      (∀ t ∈ Ioo a b, min (f a) (f b) < f t) := by
  have hstrict : ∀ t ∈ Ioo a b, min (f a) (f b) < f t := fun t ht ↦ by
    by_cases hex : ∃ x ∈ Ioo a t, deriv f x ≤ 0
    · obtain ⟨x, hx_oo, hdx⟩ := hex
      have hanti : StrictAntiOn f (Icc t b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc t b)
          (hcont.mono (Icc_subset_Icc_left ht.1.le)) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        exact hpers x ⟨hx_oo.1, hx_oo.2.trans ht.2⟩ hdx y ⟨hx_oo.2.trans hy.1, hy.2⟩
      exact lt_of_le_of_lt (min_le_right _ _)
        (hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2)
    · push Not at hex
      have hmono : StrictMonoOn f (Icc a t) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a t)
          (hcont.mono (Icc_subset_Icc_right ht.2.le)) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        exact hex y hy
      exact lt_of_le_of_lt (min_le_left _ _)
        (hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1)
  refine ⟨fun t ht ↦ ?_, hstrict⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact min_le_left _ _
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · exact min_le_right _ _
  exact (hstrict t ⟨hat, htb⟩).le

/-- Dual monotone crossing principle on `[a, b]`: if `0 ≤ deriv f x → ∀ y ∈ (x, b), 0 < deriv f y`,
then `f t ≤ max (f a) (f b)` for all `t ∈ [a, b]`, with strict inequality on `(a, b)`. -/
theorem le_max_of_deriv_nonneg_persistent {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hpers : ∀ x ∈ Ioo a b, 0 ≤ deriv f x → ∀ y ∈ Ioo x b, 0 < deriv f y) :
    (∀ t ∈ Icc a b, f t ≤ max (f a) (f b)) ∧
      (∀ t ∈ Ioo a b, f t < max (f a) (f b)) := by
  have hmin := min_le_of_deriv_nonpos_persistent (f := -f) hab hcont.neg fun x hx hdx y hy ↦ by
    rw [deriv.neg] at hdx ⊢
    linarith [hpers x hx (by linarith) y hy]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hmin.1 t ht
    simp only [Pi.neg_apply, min_neg_neg] at h
    linarith
  · have h := hmin.2 t ht
    simp only [Pi.neg_apply, min_neg_neg] at h
    linarith

/-- Asymptotic extension of strict interior minimum: if `min (f a) (f b) < f t` on every
bounded `(a, b) ⊆ [1, ∞)` and `f t → L` as `t → ∞`, then `min L (f 1) < f t` for all `t > 1`. -/
theorem min_limit_lt_of_forall_Ioo {f : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto f atTop (nhds L))
    (hbd : ∀ a b : ℝ, 1 ≤ a → a < b → ContinuousOn f (Icc a b) ∧
      ∀ t ∈ Ioo a b, min (f a) (f b) < f t)
    {t : ℝ} (ht : 1 < t) : min L (f 1) < f t := by
  have hle : min L (f 1) ≤ f t := by
    have hlt_ev : ∀ᶠ T : ℝ in atTop, min (f 1) (f T) ≤ f t :=
      eventually_atTop.2
        ⟨t + 1, fun T hT ↦ ((hbd 1 T le_rfl (by linarith)).2 t ⟨ht, by linarith⟩).le⟩
    have htend : Tendsto (fun T : ℝ ↦ min (f 1) (f T)) atTop (nhds (min (f 1) L)) :=
      tendsto_const_nhds.min hlim
    simpa only [min_comm L (f 1)] using le_of_tendsto_of_frequently htend hlt_ev.frequently
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hft_le1 : f t ≤ f 1 := heq.symm ▸ min_le_right _ _
    have hft_leL : f t ≤ L := heq.symm ▸ min_le_left _ _
    let t₁ : ℝ := (1 + t) / 2
    let t₂ : ℝ := t + 1
    have ht₁_eq : t₁ = (1 + t) / 2 := rfl
    have ht₂_eq : t₂ = t + 1 := rfl
    have ht₁_oo : t₁ ∈ Ioo 1 t := ⟨by linarith, by linarith⟩
    have h1 : f t < f t₁ := by
      have hm := (hbd 1 t le_rfl ht).2 t₁ ht₁_oo
      rwa [min_eq_right hft_le1] at hm
    have h2 : f t₂ < f t := by
      have hm := (hbd t₁ t₂ (by linarith) (by linarith)).2 t ⟨by linarith, by linarith⟩
      rcases min_cases (f t₁) (f t₂) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · linarith
      · linarith
    have h3 : ∀ᶠ T : ℝ in atTop, f T ≤ f t₂ := by
      refine eventually_atTop.2 ⟨t₂ + 1, fun T hT ↦ ?_⟩
      have hm := (hbd t T (by linarith) (by linarith)).2 t₂ ⟨by linarith, by linarith⟩
      rcases min_cases (f t) (f T) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · linarith
      · linarith
    have hL_le : L ≤ f t₂ := le_of_tendsto hlim h3
    linarith
  · exact hlt

/-- Asymptotic extension of strict interior maximum: if `f t < max (f a) (f b)` on every
bounded `(a, b) ⊆ [1, ∞)` and `f t → L` as `t → ∞`, then `f t < max L (f 1)` for all `t > 1`. -/
theorem lt_max_limit_of_forall_Ioo {f : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto f atTop (nhds L))
    (hbd : ∀ a b : ℝ, 1 ≤ a → a < b → ContinuousOn f (Icc a b) ∧
      ∀ t ∈ Ioo a b, f t < max (f a) (f b))
    {t : ℝ} (ht : 1 < t) : f t < max L (f 1) := by
  have hmin := min_limit_lt_of_forall_Ioo (f := -f) (L := -L) hlim.neg
    (fun a b ha hab ↦ ⟨(hbd a b ha hab).1.neg, fun s hs ↦ by
      simp only [Pi.neg_apply, min_neg_neg]
      exact neg_lt_neg ((hbd a b ha hab).2 s hs)⟩) ht
  simp only [Pi.neg_apply, min_neg_neg, neg_lt_neg_iff] at hmin
  exact hmin

end RolleCounting

end Papers.arxiv_2606_14698

end

end
