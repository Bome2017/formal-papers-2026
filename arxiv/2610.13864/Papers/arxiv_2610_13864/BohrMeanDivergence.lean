module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.AbscissaEnclosure
public import Papers.arxiv_2610_13864.BalancedDirichletSeries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bohr Mean-Value Oscillation and Half-Plane Divergence Witness

This module constructs a trigonometric Bohr-polynomial mean-value witness on the vertical line
$\mathrm{Re}(s) = 2 > r_2$ proving that there exists $t \in \mathbb{R}$ with
$\lVert 1 - 1 / \zeta(2 + i t) \rVert > 1 / 2$, so that the alternative balanced Stirling series
$\sum_{L=1}^\infty 2!\,S(L, 2)\,(1 - 1 / \zeta(s))^L$ of Remark 5.5 in `arXiv:2610.13864v1`
diverges at $s = 2 + i t$ despite $\mathrm{Re}(s) = 2 > r_2$, under standard Lean axioms.

## Main declarations

* `exists_re_eq_two_not_summable_altSeries`: existence of $t \in \mathbb{R}$ such that
  $1 / 2 < \lVert 1 - 1 / \zeta(2 + i t) \rVert$ and the $m = 2$ alternative balanced Stirling
  series diverges at $2 + i t$.
* `exists_re_gt_sumSystemAbscissa_two_not_summable_altSeries`: existence of $s \in \mathbb{C}$ with
  $r_2 < \mathrm{Re}(s)$ where the $m = 2$ alternative balanced Stirling series fails to converge.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 5
  (`\label{sec:DN}`), Remark 5.5 (line 949): `exists_re_eq_two_not_summable_altSeries`,
  `exists_re_gt_sumSystemAbscissa_two_not_summable_altSeries`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Filter Nat
open scoped Topology zeta Moebius LSeries.notation

/-! #### Bohr-mean divergence witness on $\mathrm{Re}(s) = 2 > r_2$ -/

private def bohrNum (P : Finset ℕ) {M : ℕ} (e : P → Fin M) : ℕ :=
  ∏ p : P, p.1 ^ (e p).1

private def bohrSign (P : Finset ℕ) {M : ℕ} (e : P → Fin M) : ℝ :=
  ∏ p : P, (-1 : ℝ) ^ (e p).1

private lemma bohrNum_pos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {M : ℕ} (e : P → Fin M) :
    0 < bohrNum P e :=
  Finset.prod_pos fun p _ ↦ pow_pos (hp p.1 p.2).pos _

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hInt, hEq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add hInt, by rw [intervalIntegral.integral_add hi_int hInt, hEq]⟩

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (q : α) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma bohrNum_factorization {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {M : ℕ}
    (e : P → Fin M) (q : ℕ) :
    (bohrNum P e).factorization q =
      if hq : q ∈ P then (e ⟨q, hq⟩).1 else 0 := by
  rw [bohrNum, Nat.factorization_prod fun p _ ↦ (pow_pos (hp p.1 p.2).pos _).ne',
    finsupp_finset_sum_apply]
  have hterm : ∀ p : P, (p.1 ^ (e p).1).factorization q = if p.1 = q then (e p).1 else 0 :=
    fun p ↦ by rw [(hp p.1 p.2).factorization_pow, Finsupp.single_apply]
  simp_rw [hterm]
  split_ifs with hq
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · exact fun p _ hpq ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (Subtype.ext hval) hpq
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ p.2) hq

private noncomputable def bohrPoly (P : Finset ℕ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ e : P → Fin M, (bohrSign P e : ℂ) * Complex.exp (Complex.I * (t * Real.log (bohrNum P e : ℝ)))

private noncomputable def bohrWeight (P : Finset ℕ) (M : ℕ) (t : ℝ) : ℝ :=
  ‖bohrPoly P M t‖ ^ 2 / (M : ℝ) ^ #P

private lemma bohrWeight_nonneg (P : Finset ℕ) (M : ℕ) (t : ℝ) : 0 ≤ bohrWeight P M t :=
  div_nonneg (sq_nonneg _) (by positivity)

private lemma continuous_bohrWeight (P : Finset ℕ) (M : ℕ) : Continuous (bohrWeight P M) := by
  unfold bohrWeight bohrPoly
  fun_prop

private lemma bohrWeight_mul_cos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (M : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (t : ℝ) :
    bohrWeight P M t * Real.cos (t * Real.log (n : ℝ)) =
      (1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
        bohrSign P e₁ * bohrSign P e₂ *
          Real.cos ((Real.log (bohrNum P e₁ : ℝ) - Real.log ((n * bohrNum P e₂ : ℕ) : ℝ)) * t) := by
  have hcos : Real.cos (t * Real.log (n : ℝ)) =
      (Complex.exp (-(Complex.I * (t * Real.log (n : ℝ))))).re := by
    rw [show -(Complex.I * (t * Real.log (n : ℝ))) =
      ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hw_re : bohrWeight P M t * Real.cos (t * Real.log (n : ℝ)) =
      (((bohrWeight P M t : ℂ)) * Complex.exp (-(Complex.I * (t * Real.log (n : ℝ))))).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcos]
  have hw_complex : (bohrWeight P M t : ℂ) =
      ((1 / (M : ℝ) ^ #P : ℝ) : ℂ) * (bohrPoly P M t * starRingEnd ℂ (bohrPoly P M t)) := by
    rw [bohrWeight, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', one_div,
      Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul]
  rw [hw_re, hw_complex, mul_assoc, Complex.re_ofReal_mul]
  congr 1
  simp only [bohrPoly, map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (t * Real.log (bohrNum P e₂ : ℝ)))) =
      Complex.exp (-(Complex.I * (t * Real.log (bohrNum P e₂ : ℝ)))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, neg_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (bohrNum P e₂ : ℝ) := by exact_mod_cast bohrNum_pos hp e₂
  have hlog_mul : Real.log ((n * bohrNum P e₂ : ℕ) : ℝ) =
      Real.log (n : ℝ) + Real.log (bohrNum P e₂ : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hn_pos.ne' hb_pos.ne']
  rw [hconj_exp]
  have hexp_prod :
      (bohrSign P e₁ : ℂ) * Complex.exp (Complex.I * (t * Real.log (bohrNum P e₁ : ℝ))) *
        ((bohrSign P e₂ : ℂ) * Complex.exp (-(Complex.I * (t * Real.log (bohrNum P e₂ : ℝ))))) *
          Complex.exp (-(Complex.I * (t * Real.log (n : ℝ)))) =
      ((bohrSign P e₁ * bohrSign P e₂ : ℝ) : ℂ) *
        Complex.exp ((((Real.log (bohrNum P e₁ : ℝ) -
          Real.log ((n * bohrNum P e₂ : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    rw [hlog_mul]
    calc
      (bohrSign P e₁ : ℂ) * Complex.exp (Complex.I * (t * Real.log (bohrNum P e₁ : ℝ))) *
          ((bohrSign P e₂ : ℂ) * Complex.exp (-(Complex.I * (t * Real.log (bohrNum P e₂ : ℝ))))) *
            Complex.exp (-(Complex.I * (t * Real.log (n : ℝ))))
        = ((bohrSign P e₁ * bohrSign P e₂ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t * Real.log (bohrNum P e₁ : ℝ))) *
              Complex.exp (-(Complex.I * (t * Real.log (bohrNum P e₂ : ℝ)))) *
              Complex.exp (-(Complex.I * (t * Real.log (n : ℝ))))) := by push_cast; ring
      _ = ((bohrSign P e₁ * bohrSign P e₂ : ℝ) : ℂ) *
            Complex.exp ((((Real.log (bohrNum P e₁ : ℝ) -
              (Real.log (n : ℝ) + Real.log (bohrNum P e₂ : ℝ))) * t : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast; ring
  rw [hexp_prod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma tendsto_avg_integral_cos (ω : ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, Real.cos (ω * t)) atTop
      (𝓝 (if ω = 0 then 1 else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      sub_neg_eq_add, ← two_mul]
    exact (inv_mul_cancel₀ (by positivity)).symm
  · rw [ite_eq_right hω]
    have heval : ∀ T : ℝ,
        (∫ t in (-T)..T, Real.cos (ω * t)) = 2 * Real.sin (ω * T) / ω := fun T ↦ by
      have hd : ∀ t ∈ Set.uIcc (-T) T,
          HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t := by
          simpa only [Function.comp_def, mul_one] using
            (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
        convert h1.div_const ω using 1
        field_simp [hω]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by continuity) _ _)]
      rw [mul_neg, Real.sin_neg]
      ring
    simp_rw [heval]
    have h0 : ∀ᶠ T : ℝ in atTop, 0 ≤ |(2 * T)⁻¹ * (2 * Real.sin (ω * T) / ω)| :=
      Eventually.of_forall fun _ ↦ abs_nonneg _
    have hbd : ∀ᶠ T : ℝ in atTop,
        |(2 * T)⁻¹ * (2 * Real.sin (ω * T) / ω)| ≤ |ω|⁻¹ * T⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * T), abs_div, abs_mul,
        abs_of_pos zero_lt_two, mul_inv]
      have hsin : |Real.sin (ω * T)| ≤ 1 := Real.abs_sin_le_one _
      calc
        2⁻¹ * T⁻¹ * (2 * |Real.sin (ω * T)| / |ω|)
          = (|Real.sin (ω * T)| / |ω|) * T⁻¹ := by field_simp [hT.ne']
        _ ≤ (1 / |ω|) * T⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hT.le)
            exact div_le_div_of_nonneg_right hsin (abs_nonneg ω)
        _ = |ω|⁻¹ * T⁻¹ := by rw [one_div]
    have htend : Tendsto (fun T : ℝ ↦ |ω|⁻¹ * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul |ω|⁻¹
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' h0 hbd htend)

private lemma tendsto_bohrMean_mul_cos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (M : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
        bohrWeight P M t * Real.cos (t * Real.log (n : ℝ))) atTop
      (𝓝 ((1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
        if bohrNum P e₁ = n * bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0)) := by
  have hint_eq : ∀ T : ℝ,
      (2 * T)⁻¹ * (∫ t in (-T)..T, bohrWeight P M t * Real.cos (t * Real.log (n : ℝ))) =
        (1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
          bohrSign P e₁ * bohrSign P e₂ *
            ((2 * T)⁻¹ * ∫ t in (-T)..T,
              Real.cos ((Real.log (bohrNum P e₁ : ℝ) -
                Real.log ((n * bohrNum P e₂ : ℕ) : ℝ)) * t)) := fun T ↦ by
    simp_rw [bohrWeight_mul_cos hp M hn]
    rw [intervalIntegral.integral_const_mul,
      (intervalIntegral_finset_sum Finset.univ _ fun e₁ _ ↦
        (intervalIntegral_finset_sum Finset.univ _ fun e₂ _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _).1).2]
    have hinner : ∀ e₁ : P → Fin M,
        (∫ t in (-T)..T, ∑ e₂ : P → Fin M,
          bohrSign P e₁ * bohrSign P e₂ *
            Real.cos ((Real.log (bohrNum P e₁ : ℝ) -
              Real.log ((n * bohrNum P e₂ : ℕ) : ℝ)) * t)) =
        ∑ e₂ : P → Fin M, bohrSign P e₁ * bohrSign P e₂ *
          ∫ t in (-T)..T,
            Real.cos ((Real.log (bohrNum P e₁ : ℝ) -
              Real.log ((n * bohrNum P e₂ : ℕ) : ℝ)) * t) := fun e₁ ↦ by
      rw [(intervalIntegral_finset_sum Finset.univ _ fun e₂ _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _).2]
      exact Finset.sum_congr rfl fun e₂ _ ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [hinner]
    rw [← mul_assoc, mul_comm (2 * T)⁻¹, mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun e₁ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e₂ _ ↦ by ring)
  simp_rw [hint_eq]
  refine (tendsto_sum_finset Finset.univ fun e₁ _ ↦
    tendsto_sum_finset Finset.univ fun e₂ _ ↦ ?_).const_mul _
  have hlog_iff :
      Real.log (bohrNum P e₁ : ℝ) - Real.log ((n * bohrNum P e₂ : ℕ) : ℝ) = 0 ↔
        bohrNum P e₁ = n * bohrNum P e₂ := by
    have h1 : (0 : ℝ) < (bohrNum P e₁ : ℝ) := by exact_mod_cast bohrNum_pos hp e₁
    have h2 : (0 : ℝ) < ((n * bohrNum P e₂ : ℕ) : ℝ) :=
      by exact_mod_cast Nat.mul_pos hn (bohrNum_pos hp e₂)
    rw [sub_eq_zero, Real.log_injOn_pos.eq_iff h1 h2]
    exact_mod_cast Iff.rfl
  have ht := (tendsto_avg_integral_cos
    (Real.log (bohrNum P e₁ : ℝ) - Real.log ((n * bohrNum P e₂ : ℕ) : ℝ))).const_mul
    (bohrSign P e₁ * bohrSign P e₂)
  convert ht using 2
  by_cases hEq : bohrNum P e₁ = n * bohrNum P e₂
  · rw [ite_eq_left hEq, ite_eq_left (hlog_iff.mpr hEq), mul_one]
  · rw [ite_eq_right hEq, ite_eq_right (mt hlog_iff.mp hEq), mul_zero]

private lemma tendsto_bohrMean_weight {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {M : ℕ}
    (hM : 1 ≤ M) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, bohrWeight P M t) atTop (𝓝 1) := by
  have ht := tendsto_bohrMean_mul_cos hp M (n := 1) le_rfl
  simp only [Nat.cast_one, Real.log_one, mul_zero, Real.cos_zero, mul_one, one_mul] at ht
  have hinj : Function.Injective (bohrNum P (M := M)) := fun e₁ e₂ hEq ↦ by
    ext p
    have hf := congrArg (fun k ↦ k.factorization p.1) hEq
    simpa [bohrNum_factorization hp, p.2] using hf
  have hsum : (1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
      (if bohrNum P e₁ = bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0) = 1 := by
    have hdiag : ∀ e₁ : P → Fin M,
        (∑ e₂ : P → Fin M,
          if bohrNum P e₁ = bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0) = 1 :=
      fun e₁ ↦ by
        rw [Finset.sum_eq_single e₁]
        · rw [ite_eq_left rfl, bohrSign, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun p _ ↦ by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        · exact fun e₂ _ hne ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (hinj hEq).symm hne
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hM_ne : (M : ℝ) ^ #P ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : M ≠ 0))
    exact one_div_mul_cancel hM_ne
  rwa [hsum] at ht

private lemma bohrSum_prod_subset {P S : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hSP : S ⊆ P)
    {M : ℕ} (hM : 1 ≤ M) :
    (1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
        (if bohrNum P e₁ = (∏ p ∈ S, p) * bohrNum P e₂ then
          bohrSign P e₁ * bohrSign P e₂ else 0) =
      (-1 : ℝ) ^ #S * ∏ _p ∈ S, (((M : ℝ) - 1) / (M : ℝ)) := by
  classical
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hpS ↦ (hp p (hSP hpS)).pos
  have hprod_fact : ∀ q : ℕ,
      (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := fun q ↦ by
    rw [Nat.factorization_prod fun p hpS ↦ (hp p (hSP hpS)).ne_zero,
      finsupp_finset_sum_apply]
    have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := fun p hpS ↦ by
      rw [(hp p (hSP hpS)).factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hq
    · rw [Finset.sum_eq_single q (fun _ _ hpq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpq)
        (fun hmem ↦ absurd hq hmem), ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun _ hpS ↦
        ite_eq_right_iff.mpr fun hpq ↦ absurd (hpq ▸ hpS) hq
  have hcond_iff : ∀ e₁ e₂ : P → Fin M,
      (bohrNum P e₁ = (∏ p ∈ S, p) * bohrNum P e₂) ↔
        ∀ p : P, (e₁ p).1 = (if p.1 ∈ S then 1 else 0) + (e₂ p).1 := fun e₁ e₂ ↦ by
    refine ⟨fun hEq p ↦ ?_, fun hall ↦ ?_⟩
    · have hf := congrArg (fun k ↦ k.factorization p.1) hEq
      rw [Nat.factorization_mul hprod_pos.ne' (bohrNum_pos hp e₂).ne', Finsupp.add_apply,
        bohrNum_factorization hp, bohrNum_factorization hp, dite_eq_left p.2,
        dite_eq_left p.2, hprod_fact] at hf
      exact hf
    · refine Nat.factorization_inj (bohrNum_pos hp e₁).ne'
        (Nat.mul_pos hprod_pos (bohrNum_pos hp e₂)).ne' (Finsupp.ext fun q ↦ ?_)
      rw [Nat.factorization_mul hprod_pos.ne' (bohrNum_pos hp e₂).ne', Finsupp.add_apply,
        bohrNum_factorization hp, bohrNum_factorization hp, hprod_fact]
      by_cases hqP : q ∈ P
      · rw [dite_eq_left hqP, dite_eq_left hqP]
        exact hall ⟨q, hqP⟩
      · have hqS : q ∉ S := fun hqS ↦ hqP (hSP hqS)
        simp [hqP, hqS]
  let g : P → Fin M × Fin M → ℝ := fun p pair ↦
    if pair.1.1 = (if p.1 ∈ S then 1 else 0) + pair.2.1 then
      (-1 : ℝ) ^ pair.1.1 * (-1 : ℝ) ^ pair.2.1
    else 0
  have hrewrite :
      (∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
        if bohrNum P e₁ = (∏ p ∈ S, p) * bohrNum P e₂ then
          bohrSign P e₁ * bohrSign P e₂ else 0) =
      ∏ p : P, ∑ pair : Fin M × Fin M, g p pair := by
    rw [Fintype.prod_sum]
    let eqv : ((P → Fin M) × (P → Fin M)) ≃ (P → Fin M × Fin M) :=
      { toFun := fun ab p ↦ (ab.1 p, ab.2 p)
        invFun := fun f ↦ (fun p ↦ (f p).1, fun p ↦ (f p).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp_rw [hcond_iff]
    by_cases hall : ∀ p : P, (ab.1 p).1 = (if p.1 ∈ S then 1 else 0) + (ab.2 p).1
    · rw [ite_eq_left hall, bohrSign, bohrSign, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [g, eqv, hall p]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨p₀, hp₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [g, eqv, hp₀])).symm
  have hfactor : ∀ p : P,
      (∑ pair : Fin M × Fin M, g p pair) =
        if p.1 ∈ S then -((M : ℝ) - 1) else (M : ℝ) := fun p ↦ by
    rw [Fintype.sum_prod_type]
    by_cases hpS : p.1 ∈ S
    · rw [ite_eq_left hpS]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hM
      have hrow : ∀ j₁ : Fin (m' + 1),
          (∑ j₂ : Fin (m' + 1), g p (j₁, j₂)) = if 1 ≤ j₁.1 then -1 else 0 := fun j₁ ↦ by
        by_cases hj1 : 1 ≤ j₁.1
        · rw [ite_eq_left hj1, Finset.sum_eq_single ⟨j₁.1 - 1, by omega⟩]
          · simp only [g, hpS, ite_true]
            have hval : j₁.1 = 1 + (j₁.1 - 1) := by omega
            rw [ite_eq_left hval]
            conv_lhs => arg 1; rw [hval]
            rw [pow_add, pow_one, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
              one_pow, mul_one]
          · intro j₂ _ hj₂
            simp only [g, hpS, ite_true]
            refine ite_eq_right_iff.mpr fun hval ↦ absurd ?_ hj₂
            ext; change j₂.1 = j₁.1 - 1; omega
          · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
        · rw [ite_eq_right hj1]
          exact Finset.sum_eq_zero fun j₂ _ ↦ by
            simp only [g, hpS, ite_true]
            exact ite_eq_right_iff.mpr fun hval ↦ by omega
      simp_rw [hrow]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ite_false, zero_add,
        Fin.val_succ, Nat.le_add_left, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
    · rw [ite_eq_right hpS]
      have hrow : ∀ j₁ : Fin M, (∑ j₂ : Fin M, g p (j₁, j₂)) = 1 := fun j₁ ↦ by
        rw [Finset.sum_eq_single j₁]
        · simp only [g, hpS, ite_false, zero_add, ite_true, ← pow_add, ← two_mul, pow_mul,
            neg_one_sq, one_pow]
        · intro j₂ _ hj₂
          simp only [g, hpS, ite_false, zero_add]
          exact ite_eq_right_iff.mpr fun hval ↦ absurd (Fin.ext hval.symm) hj₂
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hrewrite]
  simp_rw [hfactor]
  have hprod_coe : (∏ p : P, if p.1 ∈ S then -((M : ℝ) - 1) else (M : ℝ)) =
      ∏ p ∈ P, if p ∈ S then -((M : ℝ) - 1) else (M : ℝ) :=
    Finset.prod_coe_sort P (fun p ↦ if p ∈ S then -((M : ℝ) - 1) else (M : ℝ))
  rw [hprod_coe]
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hdiv_prod : (1 / (M : ℝ) ^ #P) *
      (∏ p ∈ P, if p ∈ S then -((M : ℝ) - 1) else (M : ℝ)) =
      ∏ p ∈ P, if p ∈ S then -(((M : ℝ) - 1) / (M : ℝ)) else 1 := by
    rw [show (1 / (M : ℝ) ^ #P) = ∏ _p ∈ P, ((M : ℝ))⁻¹ by
      rw [Finset.prod_const, inv_pow, one_div], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs
    · field_simp [hM_ne]
    · exact inv_mul_cancel₀ hM_ne
  rw [hdiv_prod, ← Finset.prod_filter (p := (· ∈ S)),
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSP]
  have hsign : (∏ p ∈ S, -(((M : ℝ) - 1) / (M : ℝ))) =
      (∏ _p ∈ S, (-1 : ℝ)) * ∏ p ∈ S, (((M : ℝ) - 1) / (M : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hsign, Finset.prod_const]

private lemma exists_re_one_div_riemannZeta_sub_one_gt_of_prod {P : Finset ℕ}
    (hpP : ∀ p ∈ P, p.Prime) {M : ℕ} (hM : 1 ≤ M) {c : ℝ}
    (hc : c < (∏ p ∈ P, (1 + ((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2))) - 1) :
    ∃ t : ℝ, c < (1 / riemannZeta (2 + t * Complex.I) - 1).re := by
  classical
  by_contra! hall
  set S_val : ℝ := (∏ p ∈ P, (1 + ((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2))) - 1
  set ε : ℝ := (S_val - c) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h2_re : 1 < (2 : ℂ).re := by norm_num
  have hsum_maj : Summable (fun n : ℕ ↦ ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) n‖) :=
    (LSeriesSummable_balancedDivisor 1 h2_re).norm
  have htend_tail : Tendsto (fun N : ℕ ↦
      ∑' k : ℕ, ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) (k + N)‖) atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add (fun n : ℕ ↦ ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) n‖)
    simpa [hsum_maj.hasSum.tsum_eq] using h
  let D_P : ℕ := ∏ p ∈ P, p
  obtain ⟨N, hN_ge, htail_lt⟩ : ∃ N : ℕ, D_P + 1 ≤ N ∧
      (∑' k : ℕ, ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) (k + N)‖) < ε := by
    rcases ((eventually_ge_atTop (D_P + 1)).and
      (htend_tail.eventually (gt_mem_nhds hε_pos))).exists with ⟨N, h1, h2⟩
    exact ⟨N, h1, h2⟩
  have hterm_re : ∀ (t : ℝ) (n : ℕ),
      (-LSeries.term ↗(balancedDivisor 1) (2 + t * Complex.I) n).re =
        if 2 ≤ n then ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ)) else 0 := by
    intro t n
    rcases n with _ | _ | n'
    · simp
    · simp [LSeries.term_of_ne_zero]
    · have hn2 : 2 ≤ n' + 2 := by omega
      have hn0 : n' + 2 ≠ 0 := by omega
      have hn1 : n' + 2 ≠ 1 := by omega
      have hbal1 : balancedDivisor 1 (n' + 2) = -μ (n' + 2) := by
        rw [balancedDivisor_eq_one_sub_moebius_pow 1, pow_one, sub_apply, one_apply_ne hn1,
          zero_sub]
      rw [ite_eq_left hn2, LSeries.term_of_ne_zero hn0, hbal1, Int.cast_neg, neg_div, neg_neg]
      have hn_pos : (0 : ℝ) < ((n' + 2 : ℕ) : ℝ) := by positivity
      have hcpow : ((n' + 2 : ℕ) : ℂ) ^ (2 + (t : ℂ) * Complex.I) =
          (((n' + 2 : ℕ) : ℝ) ^ 2 : ℝ) *
            Complex.exp (((t * Real.log ((n' + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0),
          show ((n' + 2 : ℕ) : ℂ) = (((n' + 2 : ℕ) : ℝ) : ℂ) by norm_cast,
          ← Complex.ofReal_log hn_pos.le,
          show ((Real.log ((n' + 2 : ℕ) : ℝ) : ℂ) * (2 + (t : ℂ) * Complex.I)) =
            (((2 : ℝ) * Real.log ((n' + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
              (((t * Real.log ((n' + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, ← Complex.ofReal_exp,
          show (2 : ℝ) * Real.log ((n' + 2 : ℕ) : ℝ) =
            Real.log (((n' + 2 : ℕ) : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [hcpow, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg,
        show -(((t * Real.log ((n' + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((-(t * Real.log ((n' + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hlower_t : ∀ t : ℝ,
      bohrWeight P M t * (∑ n ∈ Finset.Icc 2 (N - 1),
          ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ))) -
        ε * bohrWeight P M t ≤ c * bohrWeight P M t := fun t ↦ by
    have hre_s : 1 < (2 + (t : ℂ) * Complex.I).re := by simp
    have hhas := (Complex.reCLM.hasSum (LSeriesHasSum_balancedDivisor 1 hre_s).neg)
    simp only [pow_one] at hhas
    have hval_rhs : Complex.reCLM (-(1 - 1 / riemannZeta (2 + (t : ℂ) * Complex.I))) =
        (1 / riemannZeta (2 + (t : ℂ) * Complex.I) - 1).re := by
      change (-(1 - 1 / riemannZeta (2 + (t : ℂ) * Complex.I))).re = _; congr 1; ring
    rw [hval_rhs] at hhas
    have hsplit := (hasSum_nat_add_iff' N).mpr hhas
    have hhead : ∑ n ∈ Finset.range N,
        (Complex.reCLM (-LSeries.term ↗(balancedDivisor 1) (2 + (t : ℂ) * Complex.I) n)) =
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ)) := by
      change ∑ n ∈ Finset.range N,
          (-LSeries.term ↗(balancedDivisor 1) (2 + (t : ℂ) * Complex.I) n).re = _
      simp_rw [hterm_re]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      have : 1 ≤ N := by omega
      omega
    have hmaj_shift : Summable (fun k : ℕ ↦
        ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) (k + N)‖) :=
      hsum_maj.comp_injective fun _ _ h ↦ by omega
    have htail_norm : ∀ k : ℕ,
        ‖Complex.reCLM (-LSeries.term ↗(balancedDivisor 1) (2 + (t : ℂ) * Complex.I) (k + N))‖ ≤
          ‖LSeries.term ↗(balancedDivisor 1) (2 : ℂ) (k + N)‖ := fun k ↦ by
      change |(-LSeries.term ↗(balancedDivisor 1) (2 + (t : ℂ) * Complex.I) (k + N)).re| ≤ _
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_neg]
      rcases eq_or_ne (k + N) 0 with h0 | hne0
      · simp [h0]
      · rw [LSeries.term_of_ne_zero hne0, LSeries.term_of_ne_zero hne0, norm_div, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hne0),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hne0)]
        simp
    have htail_abs : |(1 / riemannZeta (2 + (t : ℂ) * Complex.I) - 1).re -
        ∑ n ∈ Finset.Icc 2 (N - 1),
          ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ))| ≤ ε := by
      rw [← hhead, ← hsplit.tsum_eq]
      have hnorm_sum : Summable (fun k : ℕ ↦
          ‖Complex.reCLM
            (-LSeries.term ↗(balancedDivisor 1) (2 + (t : ℂ) * Complex.I) (k + N))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_norm hmaj_shift
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        ((hnorm_sum.tsum_le_tsum htail_norm hmaj_shift).trans htail_lt.le)
    have hre_ge : (∑ n ∈ Finset.Icc 2 (N - 1),
        ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ))) - ε ≤
        (1 / riemannZeta (2 + (t : ℂ) * Complex.I) - 1).re := by
      linarith [(abs_sub_le_iff.mp htail_abs).2]
    have hre_le := hall t
    have hw0 := bohrWeight_nonneg P M t
    nlinarith
  let A : Finset ℕ := (P.powerset.erase ∅).image (fun S ↦ ∏ p ∈ S, p)
  have hA_sub : A ⊆ Finset.Icc 2 (N - 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨S, hS, rfl⟩
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    obtain ⟨p₀, hp₀⟩ := hSne
    have hge2 : 2 ≤ ∏ p ∈ S, p := by
      have hdvd : p₀ ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hp₀
      have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp' ↦ (hpP p (hSP hp')).pos
      exact (hpP p₀ (hSP hp₀)).two_le.trans (Nat.le_of_dvd hpos hdvd)
    have hleD : ∏ p ∈ S, p ≤ D_P :=
      Finset.prod_le_prod_of_subset_of_one_le hSP fun p hp' _ ↦ (hpP p hp').one_lt.le
    exact Finset.mem_Icc.mpr ⟨hge2, by omega⟩
  have hmean_head :
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
        bohrWeight P M t * ∑ n ∈ Finset.Icc 2 (N - 1),
          ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ))) atTop (𝓝 S_val) := by
    have hterm_lim : ∀ n ∈ Finset.Icc 2 (N - 1),
        Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
          ((μ n : ℝ) / (n : ℝ) ^ 2) * (bohrWeight P M t * Real.cos (t * Real.log (n : ℝ))))
          atTop (𝓝 (if n ∈ A then
            ((μ n : ℝ) / (n : ℝ) ^ 2) *
              ((1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
                if bohrNum P e₁ = n * bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0)
          else 0)) := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have ht := (tendsto_bohrMean_mul_cos hpP M hn1).const_mul ((μ n : ℝ) / (n : ℝ) ^ 2)
      have heq_int : ∀ T : ℝ,
          ((μ n : ℝ) / (n : ℝ) ^ 2) * ((2 * T)⁻¹ * ∫ t in (-T)..T,
            bohrWeight P M t * Real.cos (t * Real.log (n : ℝ))) =
          (2 * T)⁻¹ * ∫ t in (-T)..T,
            ((μ n : ℝ) / (n : ℝ) ^ 2) * (bohrWeight P M t * Real.cos (t * Real.log (n : ℝ))) :=
        fun T ↦ by rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [heq_int] at ht
      by_cases hnA : n ∈ A
      · rwa [ite_eq_left hnA]
      · rw [ite_eq_right hnA]
        by_cases hsq : Squarefree n
        · have hex_q : ∃ q ∈ n.primeFactors, q ∉ P := by
            by_contra! hsubP
            apply hnA
            refine Finset.mem_image.mpr ⟨n.primeFactors, ?_,
              Nat.prod_primeFactors_of_squarefree hsq⟩
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr hsubP⟩
            intro hemp
            have h1 := Nat.prod_primeFactors_of_squarefree hsq
            rw [hemp, Finset.prod_empty] at h1
            have := (Finset.mem_Icc.mp hn).1
            omega
          obtain ⟨q, hqn, hqP⟩ := hex_q
          have hzero : (∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
              if bohrNum P e₁ = n * bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0) = 0 :=
            Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦
              ite_eq_right_iff.mpr fun hEq ↦ by
                have hf := congrArg (fun k ↦ k.factorization q) hEq
                rw [bohrNum_factorization hpP, dite_eq_right hqP,
                  Nat.factorization_mul (by omega) (bohrNum_pos hpP e₂).ne',
                  Finsupp.add_apply] at hf
                have hq_pos : 0 < n.factorization q :=
                  Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqn)
                    (by omega) (Nat.dvd_of_mem_primeFactors hqn)
                omega
          simpa [hzero] using ht
        · have hmu0 : μ n = 0 := moebius_eq_zero_of_not_squarefree hsq
          simp [hmu0]
    have hsum_lim := tendsto_sum_finset (Finset.Icc 2 (N - 1)) hterm_lim
    have hrewrite_int : ∀ T : ℝ,
        (∑ n ∈ Finset.Icc 2 (N - 1),
          (2 * T)⁻¹ * ∫ t in (-T)..T,
            ((μ n : ℝ) / (n : ℝ) ^ 2) * (bohrWeight P M t * Real.cos (t * Real.log (n : ℝ)))) =
        (2 * T)⁻¹ * ∫ t in (-T)..T,
          bohrWeight P M t * ∑ n ∈ Finset.Icc 2 (N - 1),
            ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ)) := fun T ↦ by
      have hbw := continuous_bohrWeight P M
      rw [← Finset.mul_sum, ← (intervalIntegral_finset_sum (Finset.Icc 2 (N - 1)) _ fun n _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _).2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hrewrite_int] at hsum_lim
    have hlim_eq :
        (∑ n ∈ Finset.Icc 2 (N - 1),
          if n ∈ A then
            ((μ n : ℝ) / (n : ℝ) ^ 2) *
              ((1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
                if bohrNum P e₁ = n * bohrNum P e₂ then bohrSign P e₁ * bohrSign P e₂ else 0)
          else 0) = S_val := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub]
      have hinj_prod : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (P.powerset.erase ∅) := by
        intro S₁ hS₁ S₂ hS₂ hEq
        have hSP₁ : S₁ ⊆ P := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₁).2
        have hSP₂ : S₂ ⊆ P := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂).2
        ext q
        have hf := congrArg (fun k ↦ k.factorization q) hEq
        rw [Nat.factorization_prod fun p hp' ↦ (hpP p (hSP₁ hp')).ne_zero,
          Nat.factorization_prod fun p hp' ↦ (hpP p (hSP₂ hp')).ne_zero,
          finsupp_finset_sum_apply, finsupp_finset_sum_apply] at hf
        have ht1 : ∀ p ∈ S₁, p.factorization q = if p = q then 1 else 0 := fun p hp' ↦ by
          rw [(hpP p (hSP₁ hp')).factorization, Finsupp.single_apply]
        have ht2 : ∀ p ∈ S₂, p.factorization q = if p = q then 1 else 0 := fun p hp' ↦ by
          rw [(hpP p (hSP₂ hp')).factorization, Finsupp.single_apply]
        rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2] at hf
        simp only [Finset.sum_ite_eq'] at hf
        by_cases h1 : q ∈ S₁ <;> by_cases h2 : q ∈ S₂ <;> simp [h1, h2] at hf ⊢
      rw [Finset.sum_image hinj_prod]
      have heval_S : ∀ S ∈ P.powerset.erase ∅,
          ((μ (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) *
            ((1 / (M : ℝ) ^ #P) * ∑ e₁ : P → Fin M, ∑ e₂ : P → Fin M,
              if bohrNum P e₁ = (∏ p ∈ S, p) * bohrNum P e₂ then
                bohrSign P e₁ * bohrSign P e₂ else 0) =
          ∏ p ∈ S, (((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2)) := by
        intro S hS
        have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
        rw [bohrSum_prod_subset hpP hSP hM]
        have hmuS : μ (∏ p ∈ S, p) = (-1 : ℤ) ^ #S := by
          clear hS
          induction S using Finset.induction_on with
          | empty => simp
          | insert a T haT ih =>
            have hTP : T ⊆ P := fun x hx ↦ hSP (Finset.mem_insert_of_mem hx)
            have ha_prime : a.Prime := hpP a (hSP (Finset.mem_insert_self a T))
            have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
              Nat.Coprime.prod_right fun b hb ↦
                (Nat.coprime_primes ha_prime (hpP b (hTP hb))).mpr fun h ↦ haT (h ▸ hb)
            rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT, _root_.pow_succ',
              isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime ha_prime,
              ih hTP]
        rw [hmuS, Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_prod, ← Finset.prod_pow]
        have hsign2 : ((-1 : ℝ) ^ #S / ∏ p ∈ S, (p : ℝ) ^ 2) *
            ((-1 : ℝ) ^ #S * ∏ _p ∈ S, (((M : ℝ) - 1) / (M : ℝ))) =
            (∏ p ∈ S, (((M : ℝ) - 1) / (M : ℝ))) / (∏ p ∈ S, (p : ℝ) ^ 2) := by
          have hs2 : (-1 : ℝ) ^ #S * (-1 : ℝ) ^ #S = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc
            ((-1 : ℝ) ^ #S / ∏ p ∈ S, (p : ℝ) ^ 2) *
                ((-1 : ℝ) ^ #S * ∏ _p ∈ S, (((M : ℝ) - 1) / (M : ℝ)))
              = ((-1 : ℝ) ^ #S * (-1 : ℝ) ^ #S) *
                  ((∏ p ∈ S, (((M : ℝ) - 1) / (M : ℝ))) / (∏ p ∈ S, (p : ℝ) ^ 2)) := by ring
            _ = _ := by rw [hs2, one_mul]
        rw [hsign2, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ div_div _ _ _
      rw [Finset.sum_congr rfl heval_S]
      have hexp_pow : ∀ Q : Finset ℕ,
          (∏ p ∈ Q, (1 + ((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2))) =
            ∑ S ∈ Q.powerset, ∏ p ∈ S, (((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2)) := by
        intro Q
        induction Q using Finset.induction_on with
        | empty => simp
        | insert a T haT ih =>
          rw [Finset.prod_insert haT, ih, Finset.powerset_insert,
            Finset.sum_union (Finset.disjoint_iff_ne.mpr fun S₁ h₁ S₂ h₂ hEq ↦ by
              rcases Finset.mem_image.mp h₂ with ⟨U, _, rfl⟩
              exact haT (Finset.mem_powerset.mp h₁ (hEq ▸ Finset.mem_insert_self a U))),
            Finset.sum_image fun U₁ _ U₂ _ hEq ↦ by
              ext x
              by_cases hxa : x = a
              · subst hxa
                have h1 : x ∉ U₁ := fun h ↦ haT (Finset.mem_powerset.mp ‹_› h)
                have h2 : x ∉ U₂ := fun h ↦ haT (Finset.mem_powerset.mp ‹_› h)
                simp [h1, h2]
              · have := Finset.ext_iff.mp hEq x
                simpa [hxa] using this]
          have hins : ∀ U ∈ T.powerset,
              (∏ p ∈ insert a U, (((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2))) =
                (((M : ℝ) - 1) / ((M : ℝ) * (a : ℝ) ^ 2)) *
                  ∏ p ∈ U, (((M : ℝ) - 1) / ((M : ℝ) * (p : ℝ) ^ 2)) := fun U hU ↦
            Finset.prod_insert fun haU ↦ haT (Finset.mem_powerset.mp hU haU)
          rw [Finset.sum_congr rfl hins, ← Finset.mul_sum]; ring
      have hexpP := hexp_pow P
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P), Finset.prod_empty] at hexpP
      dsimp [S_val]; linarith
    rwa [hlim_eq] at hsum_lim
  have hmean_wt := tendsto_bohrMean_weight hpP hM
  have hineq_T : ∀ᶠ T : ℝ in atTop,
      (2 * T)⁻¹ * (∫ t in (-T)..T, bohrWeight P M t *
        ∑ n ∈ Finset.Icc 2 (N - 1), ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ))) -
      ε * ((2 * T)⁻¹ * ∫ t in (-T)..T, bohrWeight P M t) ≤
        c * ((2 * T)⁻¹ * ∫ t in (-T)..T, bohrWeight P M t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hbw := continuous_bohrWeight P M
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ bohrWeight P M t *
        ∑ n ∈ Finset.Icc 2 (N - 1), ((μ n : ℝ) / (n : ℝ) ^ 2) * Real.cos (t * Real.log (n : ℝ)))
        MeasureTheory.volume (-T) T :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable (bohrWeight P M) MeasureTheory.volume (-T) T :=
      hbw.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (hint1.sub (hint2.const_mul ε)) (hint2.const_mul c)
      fun t _ ↦ hlower_t t
    rw [intervalIntegral.integral_sub hint1 (hint2.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (2 * T)⁻¹)
    linarith
  have hlim_le := le_of_tendsto_of_tendsto
    (hmean_head.sub (hmean_wt.const_mul ε)) (hmean_wt.const_mul c) hineq_T
  dsimp [ε] at hlim_le
  linarith

/-- **Divergence witness on the vertical line $\mathrm{Re}(s) = 2$**: there exists
$t \in \mathbb{R}$ such that $\frac{1}{2} < \lVert 1 - 1 / \zeta(2 + i t) \rVert$ and the
alternative balanced Stirling series at $m = 2$ fails to converge at $s = 2 + i t$. -/
theorem exists_re_eq_two_not_summable_altSeries :
    ∃ t : ℝ, 1 / 2 < ‖1 - 1 / riemannZeta (2 + t * Complex.I)‖ ∧
      ¬ Summable (fun j : {j : ℕ // 1 ≤ j} ↦
        (Nat.factorial 2 * j.1.stirlingSecond 2 : ℂ) *
          (1 - 1 / riemannZeta (2 + t * Complex.I)) ^ j.1) := by
  have hpP : ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), p.Prime := by decide
  obtain ⟨t, ht⟩ := exists_re_one_div_riemannZeta_sub_one_gt_of_prod hpP (M := 100) (by decide)
    (c := 1 / 2) (by norm_num)
  have hnorm : 1 / 2 < ‖1 - 1 / riemannZeta (2 + t * Complex.I)‖ := by
    rw [← norm_neg, show -(1 - 1 / riemannZeta (2 + t * Complex.I)) =
      1 / riemannZeta (2 + t * Complex.I) - 1 by ring]
    exact lt_of_lt_of_le ht (Complex.re_le_norm _)
  refine ⟨t, hnorm, ?_⟩
  rw [summable_stirlingSecond_mul_pow_iff (by decide : 1 ≤ 2)]
  push_cast; linarith

/-- **Complex half-plane divergence witness**: there exists $s \in \mathbb{C}$ with
$r_2 < \mathrm{Re}(s)$ such that the alternative balanced Stirling series
$\sum_{L=1}^\infty 2!\,S(L, 2)\,(1 - 1 / \zeta(s))^L$ fails to converge. -/
theorem exists_re_gt_sumSystemAbscissa_two_not_summable_altSeries :
    ∃ s : ℂ, sumSystemAbscissa 2 < s.re ∧
      ¬ Summable (fun j : {j : ℕ // 1 ≤ j} ↦
        (Nat.factorial 2 * j.1.stirlingSecond 2 : ℂ) * (1 - 1 / riemannZeta s) ^ j.1) := by
  obtain ⟨t, _, hnsum⟩ := exists_re_eq_two_not_summable_altSeries
  refine ⟨2 + t * Complex.I, ?_, hnsum⟩
  have hre : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  rw [hre]
  exact lt_trans sumSystemAbscissa_two_lt (by norm_num)


end Papers.arxiv_2610_13864
