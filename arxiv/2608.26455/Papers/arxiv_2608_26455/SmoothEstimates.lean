module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, "A Neighboring-Denominator
   Variant of the Erdős--Mahler Conjecture", arXiv:2608.26455,
   https://arxiv.org/abs/2608.26455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SmoothNumbers

import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.SmoothNumbers

/-!
# $p$-Adic Estimates for Smooth Integers

This module formalizes the $p$-adic linear-form and smooth-congruence estimates from Section 2.2
of Diego Marques, *A Neighboring-Denominator Variant of the Erdős--Mahler Conjecture*
(`arXiv:2608.26455`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_26455.yu_padicValRat_prod_zpow_sub_one`: fixed-base consequence of Kunrui
  Yu's $p$-adic linear forms in logarithms bound for $\mathrm{ord}_p(\prod_i \ell_i^{b_i} - 1)$.
- `Papers.arxiv_2608_26455.smooth_congruence_log_le_nat`: natural-number bound
  $\log B \le C_S \log \log A$ for coprime $S$-smooth natural numbers $A \ge A_0$ and $B$
  satisfying $B \mid A^2 - 1$.
- `Papers.arxiv_2608_26455.smooth_congruence_log_le`: integer version of the smooth-congruence
  bound $\log B \le C_S \log \log A$ for coprime $S$-smooth integers $A, B \in \mathbb{Z}$ with
  $A \ge A_0$, $B > 1$, and $B \mid A^2 - 1$.

## Source correspondence

- `05SET.tex` (`lem:Yu-special`, `eq:Yu-special`):
  `Papers.arxiv_2608_26455.yu_padicValRat_prod_zpow_sub_one`.
- `05SET.tex` (`lem:smooth-congruence`, `eq:divides-abstract`,
  `eq:smooth-congruence`):
  `Papers.arxiv_2608_26455.smooth_congruence_log_le_nat`,
  `Papers.arxiv_2608_26455.smooth_congruence_log_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26455

private theorem prod_orderEmbOfFin {α β : Type*} [CommMonoid β] [LinearOrder α]
    (S : Finset α) (f : α → β) :
    (∏ j : Fin S.card, f (S.orderEmbOfFin rfl j)) = ∏ x ∈ S, f x := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext x; simp
  conv_rhs => rw [← hmap, Finset.prod_map]
  rfl

/-- **Fixed-base $p$-adic linear-form bound**: for any prime $p$ and any $r$ fixed primes
$\ell_1, \dots, \ell_r$, there exists a constant $C > 0$ depending only on
$p, r, \ell_1, \dots, \ell_r$ such that for all integer exponents $b_1, \dots, b_r$ satisfying
$\prod_{i=1}^r \ell_i^{b_i} \ne 1$,
\[
  \mathrm{ord}_p\Bigl(\prod_{i=1}^r \ell_i^{b_i} - 1\Bigr) \le
    C \log\Bigl(2 + \max_{1 \le i \le r} |b_i|\Bigr).
\]
This strictly generalizes the fixed-base estimate by holding even without requiring
$\ell_i \ne p$. -/
theorem yu_padicValRat_prod_zpow_sub_one {p r : ℕ} (hp : p.Prime)
    (ℓ : Fin r → ℕ) (hℓ : ∀ i, (ℓ i).Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Fin r → ℤ,
      (∏ i, (ℓ i : ℚ) ^ b i) ≠ 1 →
      (padicValRat p ((∏ i, (ℓ i : ℚ) ^ b i) - 1) : ℝ) ≤
        C * Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) := by
  refine ⟨NumberField.yuPadicConst r 1 1 1 p *
      ∏ i, NumberField.yuModifiedLogHeight 1 1 p (ℓ i : ℚ), ?_, fun b hprod => ?_⟩
  · refine mul_pos (NumberField.yuPadicConst_pos le_rfl le_rfl hp.one_lt.le) ?_
    exact Finset.prod_pos fun i _ => NumberField.yuModifiedLogHeight_pos le_rfl 1 p (ℓ i : ℚ)
  · by_cases hr : r = 0
    · subst hr
      simp at hprod
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr
      have hα : ∀ i, (ℓ i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (hℓ i).ne_zero
      have hb : b ≠ 0 := by
        intro hb0
        apply hprod
        simp [hb0]
      have hΞ : (∏ i, (ℓ i : ℚ) ^ b i) - 1 ≠ 0 := sub_ne_zero.mpr hprod
      have hyu := Rat.yu_padicValRat_prod_zpow_sub_one_le hp hr_pos
        (fun i => (ℓ i : ℚ)) hα b hb hΞ
      have hbi : ∃ i₀ : Fin r, b i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hb (funext h)
      obtain ⟨i₀, hi₀⟩ := hbi
      have h1_sup : 1 ≤ Finset.univ.sup fun i => (b i).natAbs :=
        (Int.natAbs_pos.mpr hi₀).trans_le
          (Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i₀))
      have hB_le : NumberField.yuMaxExponent b ≤
          2 + Finset.univ.sup fun i => (b i).natAbs := by
        rw [NumberField.yuMaxExponent_def]
        exact max_le (Nat.le_add_left _ 2) (by omega)
      have hB_pos : (0 : ℝ) < (NumberField.yuMaxExponent b : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (NumberField.three_le_yuMaxExponent b)
      have hB_real : (NumberField.yuMaxExponent b : ℝ) ≤
          2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) := by
        exact_mod_cast hB_le
      have hlog_le : Real.log (NumberField.yuMaxExponent b : ℝ) ≤
          Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) :=
        Real.log_le_log hB_pos hB_real
      have hC_nn : 0 ≤ NumberField.yuPadicConst r 1 1 1 p :=
        NumberField.yuPadicConst_nonneg r 1 1 1 p
      have hH_nn : 0 ≤ ∏ i, NumberField.yuModifiedLogHeight 1 1 p (ℓ i : ℚ) :=
        Finset.prod_nonneg fun i _ => NumberField.yuModifiedLogHeight_nonneg 1 1 p (ℓ i : ℚ)
      calc (padicValRat p ((∏ i, (ℓ i : ℚ) ^ b i) - 1) : ℝ)
        _ ≤ NumberField.yuPadicConst r 1 1 1 p *
              Real.log (NumberField.yuMaxExponent b : ℝ) *
              ∏ i, NumberField.yuModifiedLogHeight 1 1 p (ℓ i : ℚ) := hyu
        _ ≤ NumberField.yuPadicConst r 1 1 1 p *
              Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) *
              ∏ i, NumberField.yuModifiedLogHeight 1 1 p (ℓ i : ℚ) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC_nn) hH_nn
        _ = (NumberField.yuPadicConst r 1 1 1 p *
              ∏ i, NumberField.yuModifiedLogHeight 1 1 p (ℓ i : ℚ)) *
              Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) := by ring

private theorem two_add_two_mul_log_div_log_two_le {A : ℕ} (hA : 16 ≤ A) :
    2 + 2 * Real.log (A : ℝ) / Real.log 2 ≤ (Real.log (A : ℝ)) ^ 3 ∧
      Real.exp 1 < Real.log (A : ℝ) := by
  have hA_ge : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlogA_ge : 4 * Real.log 2 ≤ Real.log (A : ℝ) :=
    hlog16 ▸ Real.log_le_log (by norm_num) hA_ge
  have hexp_lt : Real.exp 1 < Real.log (A : ℝ) := by
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  refine ⟨?_, hexp_lt⟩
  set x : ℝ := Real.log (A : ℝ)
  have hx_ge : (277 / 100 : ℝ) ≤ x := by linarith [Real.log_two_gt_d9]
  have hx2 : (7 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx3 : 7 * x ≤ x ^ 3 := by nlinarith
  have hlog2_mul : 7 * x * Real.log 2 ≤ x ^ 3 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hx3 hlog2_pos.le
  have hlin : 2 * Real.log 2 + 2 * x ≤ 7 * x * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hmul : (2 + 2 * x / Real.log 2) * Real.log 2 ≤ x ^ 3 * Real.log 2 := by
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne']
    exact hlin.trans hlog2_mul
  exact (le_div_iff₀ hlog2_pos).mpr hmul |>.trans_eq (by
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne'])

private theorem smooth_congruence_prime_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p ∈ S) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ A B : ℕ, 16 ≤ A → Nat.Coprime A B →
      A ∈ Nat.factoredNumbers S → (B : ℤ) ∣ (A : ℤ) ^ 2 - 1 →
      (padicValNat p B : ℝ) ≤ C_p * Real.log (Real.log (A : ℝ)) := by
  have hp_prime : p.Prime := hS p hp
  have : Fact p.Prime := ⟨hp_prime⟩
  set S_p := S.erase p
  let ℓ : Fin S_p.card → ℕ := S_p.orderEmbOfFin rfl
  have hℓ : ∀ i, (ℓ i).Prime := fun i =>
    hS _ (Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem S_p rfl i))
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := yu_padicValRat_prod_zpow_sub_one hp_prime ℓ hℓ
  refine ⟨3 * C₀, by positivity, fun A B hA hcop hAS hdvd => ?_⟩
  obtain ⟨hlog_le_cube, hexp_lt⟩ := two_add_two_mul_log_div_log_two_le hA
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hloglogA_pos : 0 < Real.log (Real.log (A : ℝ)) :=
    Real.log_pos (h1_lt_e.trans hexp_lt)
  by_cases hpB : p ∣ B
  · have hp_ndvd_A : ¬ p ∣ A := fun hpA =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
    have hASp : A ∈ Nat.factoredNumbers S_p := by
      rw [Nat.mem_factoredNumbers'] at hAS ⊢
      intro q hq hqA
      exact Finset.mem_erase.mpr ⟨fun hqp => hp_ndvd_A (hqp ▸ hqA), hAS q hq hqA⟩
    have hA_prod : ∏ q ∈ S_p, q ^ padicValNat q A = A :=
      TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers
        (fun q hq => hS q (Finset.mem_of_mem_erase hq)) hASp
    let b : Fin S_p.card → ℤ := fun i => 2 * (padicValNat (ℓ i) A : ℤ)
    have hprod_eq : (∏ i : Fin S_p.card, (ℓ i : ℚ) ^ b i) = (A : ℚ) ^ 2 := by
      have hterm : ∀ i : Fin S_p.card,
          (ℓ i : ℚ) ^ b i = ((ℓ i : ℚ) ^ padicValNat (ℓ i) A) ^ 2 := by
        intro i
        simp only [b, mul_comm (2 : ℤ), zpow_mul, zpow_natCast]
        norm_cast
      simp_rw [hterm, Finset.prod_pow]
      have hprod_rat : (∏ i : Fin S_p.card, (ℓ i : ℚ) ^ padicValNat (ℓ i) A) = (A : ℚ) := by
        rw [prod_orderEmbOfFin S_p (fun q => (q : ℚ) ^ padicValNat q A)]
        exact_mod_cast hA_prod
      rw [hprod_rat]
    have hprod_ne : (∏ i : Fin S_p.card, (ℓ i : ℚ) ^ b i) ≠ 1 := by
      rw [hprod_eq]
      have hA2 : (2 : ℚ) ≤ (A : ℚ) := by exact_mod_cast (by omega : 2 ≤ A)
      nlinarith
    have hyu := hC₀_bound b hprod_ne
    rw [hprod_eq] at hyu
    have hN_pos : 0 < A ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith : 1 < A ^ 2)
    have hN_ne : A ^ 2 - 1 ≠ 0 := hN_pos.ne'
    have hN_int : ((A ^ 2 - 1 : ℕ) : ℤ) = (A : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ A ^ 2), Nat.cast_pow, Nat.cast_one]
    have hN_rat : ((A ^ 2 - 1 : ℕ) : ℚ) = (A : ℚ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ A ^ 2), Nat.cast_pow, Nat.cast_one]
    have hBN : B ∣ A ^ 2 - 1 := Int.natCast_dvd_natCast.mp (hN_int.symm ▸ hdvd)
    have hval_le : padicValNat p B ≤ padicValNat p (A ^ 2 - 1) := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def, ← multiplicity_dvd_iff_le hN_ne]
      exact dvd_trans (pow_multiplicity_dvd p B) hBN
    have hval_eq : (padicValNat p (A ^ 2 - 1) : ℤ) = padicValRat p ((A : ℚ) ^ 2 - 1) := by
      rw [← hN_rat, padicValRat.of_nat, Nat.padicValNat_def]
    have hval_leR : (padicValNat p B : ℝ) ≤ (padicValRat p ((A : ℚ) ^ 2 - 1) : ℝ) := by
      calc (padicValNat p B : ℝ)
        _ ≤ (padicValNat p (A ^ 2 - 1) : ℝ) := by exact_mod_cast hval_le
        _ = (padicValRat p ((A : ℚ) ^ 2 - 1) : ℝ) := by exact_mod_cast hval_eq
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogA_nn : 0 ≤ Real.log (A : ℝ) := (Real.exp_pos 1).trans hexp_lt |>.le
    set M : ℝ := 2 * Real.log (A : ℝ) / Real.log 2
    have hM_nn : 0 ≤ M := by positivity
    have hb_le : ∀ i : Fin S_p.card, ((b i).natAbs : ℝ) ≤ M := by
      intro i
      have hi_abs : (b i).natAbs = 2 * padicValNat (ℓ i) A := by
        simp only [b, Int.natAbs_mul, Int.natAbs_natCast]
        rfl
      have hpow_dvd : (ℓ i) ^ padicValNat (ℓ i) A ∣ A := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd (ℓ i) A
      have hpow_le : 2 ^ padicValNat (ℓ i) A ≤ A :=
        (Nat.pow_le_pow_left (hℓ i).two_le _).trans (Nat.le_of_dvd (by omega) hpow_dvd)
      have hpow_leR : (2 : ℝ) ^ padicValNat (ℓ i) A ≤ (A : ℝ) := by exact_mod_cast hpow_le
      have hlog_pow : (padicValNat (ℓ i) A : ℝ) * Real.log 2 ≤ Real.log (A : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow_leR
      have hval_div : (padicValNat (ℓ i) A : ℝ) ≤ Real.log (A : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog_pow
      rw [hi_abs, Nat.cast_mul, Nat.cast_ofNat]
      simpa only [M, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hval_div (by norm_num : (0 : ℝ) ≤ 2)
    have hsup_nat : (Finset.univ.sup fun i => (b i).natAbs) ≤ ⌊M⌋₊ :=
      Finset.sup_le fun i _ => Nat.le_floor (hb_le i)
    have hsup_real : ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) ≤ M :=
      (Nat.cast_le.mpr hsup_nat).trans (Nat.floor_le hM_nn)
    have harg_le : 2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) ≤
        (Real.log (A : ℝ)) ^ 3 :=
      (add_le_add_right hsup_real 2).trans hlog_le_cube
    have hlog_arg : Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) ≤
        3 * Real.log (Real.log (A : ℝ)) := by
      have hpos : 0 < 2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) := by positivity
      calc Real.log (2 + ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ))
        _ ≤ Real.log ((Real.log (A : ℝ)) ^ 3) := Real.log_le_log hpos harg_le
        _ = 3 * Real.log (Real.log (A : ℝ)) := by rw [Real.log_pow]; norm_num
    have hfinal := mul_le_mul_of_nonneg_left hlog_arg hC₀_pos.le
    linarith
  · have hval0 : padicValNat p B = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hpB
    rw [hval0, Nat.cast_zero]
    exact mul_nonneg (by positivity) hloglogA_pos.le

/-- **Smooth congruence bound** (natural-number version): for any finite set `S` of primes, there
exist constants $C_S > 0$ and $A_0 \ge 3$ such that whenever coprime $S$-smooth natural numbers
$A, B$ with $A \ge A_0$ satisfy $B \mid A^2 - 1$, one has $\log B \le C_S \log \log A$. This
strictly generalizes the $B > 1$ case since $B \in \mathbb{N}$ in `Nat.factoredNumbers S` is
already positive and $\log 1 = 0 \le C_S \log \log A$. -/
theorem smooth_congruence_log_le_nat (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∃ A₀ : ℕ, 3 ≤ A₀ ∧
      ∀ A B : ℕ, A₀ ≤ A → Nat.Coprime A B →
        A ∈ Nat.factoredNumbers S → B ∈ Nat.factoredNumbers S →
        (B : ℤ) ∣ (A : ℤ) ^ 2 - 1 →
        Real.log (B : ℝ) ≤ C_S * Real.log (Real.log (A : ℝ)) := by
  have hper : ∀ p : S, ∃ C_p : ℝ, 0 < C_p ∧
      ∀ A B : ℕ, 16 ≤ A → Nat.Coprime A B →
        A ∈ Nat.factoredNumbers S → (B : ℤ) ∣ (A : ℤ) ^ 2 - 1 →
        (padicValNat p.1 B : ℝ) ≤ C_p * Real.log (Real.log (A : ℝ)) :=
    fun p => smooth_congruence_prime_bound S hS p.2
  choose C_p _hC_pos hC_le using hper
  refine ⟨max 1 (∑ p : S, C_p p * Real.log (p.1 : ℝ)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    16, by decide, fun A B hA hcop hAS hBS hdvd => ?_⟩
  have hloglogA_pos : 0 < Real.log (Real.log (A : ℝ)) := by
    have hexp := (two_add_two_mul_log_div_log_two_le hA).2
    have h1_lt_e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.log_pos (h1_lt_e.trans hexp)
  have hB_prod : ∏ p ∈ S, p ^ padicValNat p B = B :=
    TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS hBS
  have hB_prodR : ∏ p ∈ S, (p : ℝ) ^ padicValNat p B = (B : ℝ) := by
    exact_mod_cast hB_prod
  have hlogB : Real.log (B : ℝ) = ∑ p ∈ S, (padicValNat p B : ℝ) * Real.log (p : ℝ) := by
    rw [← hB_prodR,
      Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  rw [hlogB, ← Finset.sum_coe_sort S (fun p => (padicValNat p B : ℝ) * Real.log (p : ℝ))]
  have hsum_le : (∑ p : S, (padicValNat p.1 B : ℝ) * Real.log (p.1 : ℝ)) ≤
      ∑ p : S, (C_p p * Real.log (p.1 : ℝ)) * Real.log (Real.log (A : ℝ)) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hlogp_nn : 0 ≤ Real.log (p.1 : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (hS p.1 p.2).one_lt.le)
    have h1 := mul_le_mul_of_nonneg_right (hC_le p A B hA hcop hAS hdvd) hlogp_nn
    linarith
  rw [← Finset.sum_mul] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hloglogA_pos.le)

/-- **Smooth congruence bound**: for any finite set `S` of primes, there exist constants
$C_S > 0$ and $A_0 \ge 3$ such that whenever coprime $S$-smooth integers $A, B$ with $A \ge A_0$
and $B > 1$ satisfy $B \mid A^2 - 1$, one has $\log B \le C_S \log \log A$. -/
theorem smooth_congruence_log_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∃ A₀ : ℕ, 3 ≤ A₀ ∧
      ∀ A B : ℤ, (A₀ : ℤ) ≤ A → 1 < B → IsCoprime A B →
        A.natAbs ∈ Nat.factoredNumbers S → B.natAbs ∈ Nat.factoredNumbers S →
        B ∣ A ^ 2 - 1 →
        Real.log (B : ℝ) ≤ C_S * Real.log (Real.log (A : ℝ)) := by
  obtain ⟨C_S, hC_pos, A₀, hA₀, hbound⟩ := smooth_congruence_log_le_nat S hS
  refine ⟨C_S, hC_pos, A₀, hA₀, fun A B hA hB hcop hAS hBS hdvd => ?_⟩
  have hA_nn : 0 ≤ A := by omega
  have hB_nn : 0 ≤ B := by omega
  have hA_eq : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA_nn
  have hB_eq : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hB_nn
  have hA_nat : A₀ ≤ A.natAbs := by omega
  have hcop_nat : Nat.Coprime A.natAbs B.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hdvd_nat : (B.natAbs : ℤ) ∣ (A.natAbs : ℤ) ^ 2 - 1 := by
    rwa [hA_eq, hB_eq]
  have hres := hbound A.natAbs B.natAbs hA_nat hcop_nat hAS hBS hdvd_nat
  have hA_real : (A.natAbs : ℝ) = (A : ℝ) := by
    rw [← Int.cast_natCast A.natAbs, hA_eq]
  have hB_real : (B.natAbs : ℝ) = (B : ℝ) := by
    rw [← Int.cast_natCast B.natAbs, hB_eq]
  rwa [hA_real, hB_real] at hres

end Papers.arxiv_2608_26455
