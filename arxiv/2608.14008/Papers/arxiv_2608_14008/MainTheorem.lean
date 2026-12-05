module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "Cesaro Means along
   Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points", arXiv:2608.14008v1,
   https://arxiv.org/abs/2608.14008v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Polynomial.IntValued
public import Papers.arxiv_2608_14008.CesaroKernel

import Papers.arxiv_2608_14008.KernelMajorant
import Papers.arxiv_2608_14008.MajorantCriterion

/-!
# Main Convergence Theorem, Zalcwasser Corollaries, and Intended-Domain Witness

This module completes the formalization of pointwise and almost-everywhere Cesàro summability of
trigonometric Fourier partial sums along polynomial subsequences on
$\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ under standard Lean axioms:

1. Exact equivalence between integer-valued polynomials $P \in \mathrm{Int}(\mathbb{Z})$
   (`Polynomial.intValued ℤ ℚ`) of degree $r \ge 2$ with positive leading coefficient and strictly
   increasing sequences $a = (a_k)_{k \ge 1}$ of positive integers satisfying $a_k = P(k)$ for all
   sufficiently large $k$.
2. Pointwise convergence $\sigma_{N,\alpha}^a f(x) \to f(x)$ as $N \to \infty$ for all
   $0 < \alpha \le 1$, every integrable function $f \in L^1(\mathbb{T})$, and every Lebesgue point
   $x \in \mathbb{T}$ of $f$, both in sequence-first form and in integer-valued polynomial form.
3. Almost-everywhere convergence on $\mathbb{T}$, power-subsequence convergence for $a_k = k^r$
   ($r \ge 2$, $0 < \alpha \le 1$) answering both of Zalcwasser's 1936 problems at every Lebesgue
   point and almost everywhere, Zalcwasser's 1936 square-subsequence arithmetic-mean formula
   $\frac{1}{m + 1} \sum_{k=0}^m S_{k^2} f(x) \to f(x)$, and the specialization to real-valued
   $g \in L^1(\mathbb{T})$.
4. A concrete non-degenerate intended-domain witness $(\alpha, P, a, f, x)$ simultaneously
   inhabiting all hypotheses of the main theorem together with strict fractional order
   $\alpha = 1/2 \in (0, 1)$, non-integral rational polynomial $P(X) = \binom{X}{2} + X^2 \in
   \mathrm{Int}(\mathbb{Z}) \setminus \mathbb{Z}[X]$, genuinely perturbed initial term
   $a_1 \ne P(1)$, and a discontinuous indicator function $f \in L^1(\mathbb{T})$ at its Lebesgue
   point $x = 0$.

## Main declarations

* `Papers.«arxiv-2608.14008».mem_intValued_of_eventually_natCast_eq_eval`,
  `Papers.«arxiv-2608.14008».exists_strictMonoOn_pos_eventually_eq_of_mem_intValued`,
  `Papers.«arxiv-2608.14008».mem_intValued_iff_exists_strictMonoOn_pos_eventually_eq`:
  characterization of $\mathrm{Int}(\mathbb{Z})$ polynomials of degree $\ge 2$ with positive
  leading coefficient via eventually polynomial strictly increasing positive integer sequences.
* `Papers.«arxiv-2608.14008».tendsto_cesaroSubseqMean_of_isLebesguePoint`,
  `Papers.«arxiv-2608.14008».exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued`:
  pointwise $(C, \alpha)$ convergence at every Lebesgue point along eventually polynomial
  subsequences and for integer-valued polynomials $P \in \mathrm{Int}(\mathbb{Z})$.
* `Papers.«arxiv-2608.14008».ae_tendsto_cesaroSubseqMean`: almost-everywhere $(C, \alpha)$
  convergence on $\mathbb{T}$ along eventually polynomial subsequences.
* `Papers.«arxiv-2608.14008».tendsto_cesaroSubseqMean_pow_of_isLebesguePoint`,
  `Papers.«arxiv-2608.14008».ae_tendsto_cesaroSubseqMean_pow`: pointwise Lebesgue-point and
  almost-everywhere $(C, \alpha)$ convergence along $n_k = k^r$ ($r \ge 2$, $0 < \alpha \le 1$).
* `Papers.«arxiv-2608.14008».tendsto_zalcwasser_sq_of_isLebesguePoint`,
  `Papers.«arxiv-2608.14008».ae_tendsto_zalcwasser_sq`: pointwise Lebesgue-point and
  almost-everywhere convergence of $\frac{1}{m+1} \sum_{k=0}^m S_{k^2} f(x)$.
* `Papers.«arxiv-2608.14008».isLebesguePoint_ofReal_iff`,
  `Papers.«arxiv-2608.14008».tendsto_re_cesaroSubseqMean_of_real`,
  `Papers.«arxiv-2608.14008».ae_tendsto_re_cesaroSubseqMean_of_real`: real-valued
  $L^1(\mathbb{T})$ Lebesgue-point characterization and $(C, \alpha)$ convergence corollaries.
* `Papers.«arxiv-2608.14008».exists_intended_domain_witness`: non-degenerate joint inhabitation
  witness for all hypotheses of the main theorem.

## Source correspondence

* Section 1 (Introduction, lines 127–170 of `Cesaro_polynomial_subsequences.tex`):
  Zalcwasser's Eq. `(1.1)` `\label{k2}` (`tendsto_zalcwasser_sq_of_isLebesguePoint`,
  `ae_tendsto_zalcwasser_sq`), Zalcwasser's problems `(1)` and `(2)`
  (`tendsto_cesaroSubseqMean_pow_of_isLebesguePoint`, `ae_tendsto_cesaroSubseqMean_pow`), and
  Theorem `\label{main}` (`tendsto_cesaroSubseqMean_of_isLebesguePoint`,
  `exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued`).
* Section 2 (Proof of the Main Result, lines 364–505 of `Cesaro_polynomial_subsequences.tex`):
  synthesis of the polynomial Cesàro kernel majorant on $(0, 1]$ with the Lebesgue-point majorant
  convergence criterion at $\delta_0 = 1 \le \pi$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics Polynomial
open scoped Finset Topology

namespace Papers.arxiv_2608_14008

/-! ### 1. Integer-Valued Polynomial Sequence Characterizations -/

/-- Any rational polynomial $P \in \mathbb{Q}[X]$ whose values at $k \in \mathbb{N}$ eventually
agree with an integer-valued sequence $a : \mathbb{N} \to \mathbb{N}$ belongs to
$\mathrm{Int}(\mathbb{Z})$ (`Polynomial.intValued ℤ ℚ`). -/
theorem mem_intValued_of_eventually_natCast_eq_eval {P : Polynomial ℚ} {a : ℕ → ℕ}
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) :
    P ∈ Polynomial.intValued ℤ ℚ := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ha_poly
  let Q : Polynomial ℚ := P.comp (Polynomial.X + Polynomial.C (K₀ : ℚ))
  have hQ : Q ∈ Polynomial.intValued ℤ ℚ := by
    refine ((Polynomial.mem_intValued_int_tfae ℚ Q).out 2 1).mp fun m _ ↦ ?_
    refine ⟨(a (m + K₀) : ℤ), ?_⟩
    have hm : (a (m + K₀) : ℚ) = P.eval ((m + K₀ : ℕ) : ℚ) :=
      hK₀ (m + K₀) (Nat.le_add_left K₀ m)
    simp only [Q, eq_intCast, Int.cast_natCast, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add, hm]
  have hshift := Polynomial.comp_X_add_C_algebraMap_mem_intValued hQ (-(K₀ : ℤ))
  have hcomp : Q.comp (Polynomial.X + Polynomial.C (algebraMap ℤ ℚ (-(K₀ : ℤ)))) = P := by
    dsimp only [Q]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_assoc, ← Polynomial.C_add, eq_intCast, Int.cast_neg, Int.cast_natCast, neg_add_cancel,
      Polynomial.C_0, add_zero, Polynomial.comp_X]
  rwa [hcomp] at hshift

private lemma pow_add_one_sub_pow_bounds {x : ℚ} (hx : 1 ≤ x) :
    ∀ i : ℕ, 1 ≤ i →
      0 ≤ (x + 1) ^ i - x ^ i ∧ (x + 1) ^ i - x ^ i ≤ (3 : ℚ) ^ i * x ^ (i - 1) := by
  intro i hi
  induction i with
  | zero => exact absurd hi (by decide)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, pow_one, add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one]
      norm_num
    · obtain ⟨h0, hup⟩ := ih hm
      have hx0 : 0 ≤ x := by linarith
      have hdecomp : (x + 1) ^ (m + 1) - x ^ (m + 1) =
          (x + 1) * ((x + 1) ^ m - x ^ m) + x ^ m := by ring
      refine ⟨by rw [hdecomp]; positivity, ?_⟩
      have hxm : x * x ^ (m - 1) = x ^ m := by
        conv_lhs => lhs; rw [← pow_one x]
        rw [← pow_add, Nat.add_sub_cancel' hm]
      have hprod : (x + 1) * ((x + 1) ^ m - x ^ m) ≤ 2 * (3 : ℚ) ^ m * x ^ m := by
        calc
          (x + 1) * ((x + 1) ^ m - x ^ m)
              ≤ (2 * x) * ((3 : ℚ) ^ m * x ^ (m - 1)) :=
                mul_le_mul (by linarith) hup h0 (by positivity)
          _ = 2 * (3 : ℚ) ^ m * (x * x ^ (m - 1)) := by ring
          _ = 2 * (3 : ℚ) ^ m * x ^ m := by rw [hxm]
      have h1_le_3m : x ^ m ≤ (3 : ℚ) ^ m * x ^ m := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)) (pow_nonneg hx0 m)
      rw [hdecomp, Nat.add_sub_cancel, pow_succ]
      linarith

private lemma exists_nat_step_ge_two {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree)
    (hP_lead : 0 < P.leadingCoeff) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → 2 ≤ P.eval ((k + 1 : ℕ) : ℚ) - P.eval (k : ℚ) := by
  let r : ℕ := P.natDegree
  let c_r : ℚ := P.leadingCoeff
  let B : ℚ := ∑ i ∈ Finset.range r, |P.coeff i| * (3 : ℚ) ^ r
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  let K₀ : ℕ := max 1 (Nat.ceil ((B + 2) / c_r))
  refine ⟨K₀, le_max_left _ _, fun k hk ↦ ?_⟩
  let x : ℚ := (k : ℚ)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr ((le_max_left 1 (Nat.ceil ((B + 2) / c_r))).trans hk)
  have hx0 : 0 ≤ x := by linarith
  have hdiv : (B + 2) / c_r ≤ x :=
    (Nat.le_ceil ((B + 2) / c_r)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hk))
  have hcx : B + 2 ≤ c_r * x := by
    rw [mul_comm]
    exact (div_le_iff₀ hP_lead).mp hdiv
  have heval_diff : P.eval (x + 1) - P.eval x =
      (∑ i ∈ Finset.range r, P.coeff i * ((x + 1) ^ i - x ^ i)) +
        c_r * ((x + 1) ^ r - x ^ r) := by
    have he1 : P.eval (x + 1) =
        (∑ i ∈ Finset.range r, P.coeff i * (x + 1) ^ i) + c_r * (x + 1) ^ r := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    have he2 : P.eval x =
        (∑ i ∈ Finset.range r, P.coeff i * x ^ i) + c_r * x ^ r := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [he1, he2, show ∀ a₁ b₁ a₂ b₂ : ℚ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by
      intros; ring, ← Finset.sum_sub_distrib, ← mul_sub]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm) rfl
  have hlow_abs : |∑ i ∈ Finset.range r, P.coeff i * ((x + 1) ^ i - x ^ i)| ≤
      B * x ^ (r - 2) := by
    calc
      |∑ i ∈ Finset.range r, P.coeff i * ((x + 1) ^ i - x ^ i)|
          ≤ ∑ i ∈ Finset.range r, |P.coeff i * ((x + 1) ^ i - x ^ i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range r, (|P.coeff i| * (3 : ℚ) ^ r) * x ^ (r - 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · simp only [pow_zero, sub_self, mul_zero, abs_zero]
              positivity
            · obtain ⟨hd0, hdup⟩ := pow_add_one_sub_pow_bounds hx1 i hi_pos
              rw [abs_mul, abs_of_nonneg hd0, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact hdup.trans (mul_le_mul
                (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hi.le)
                (pow_le_pow_right₀ hx1 (by omega : i - 1 ≤ r - 2))
                (pow_nonneg hx0 _) (by positivity))
      _ = B * x ^ (r - 2) := (Finset.sum_mul _ _ _).symm
  have hlead_ge : c_r * x * x ^ (r - 2) ≤ c_r * ((x + 1) ^ r - x ^ r) := by
    have hpow_ge : x ^ (r - 1) ≤ (x + 1) ^ r - x ^ r := by
      have h1 : x ^ (r - 1) ≤ (x + 1) ^ (r - 1) :=
        pow_le_pow_left₀ hx0 (by linarith) (r - 1)
      have h2 : x ^ (r - 1) * (x + 1) ≤ (x + 1) ^ (r - 1) * (x + 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega : 1 ≤ r)
      have hxr : x ^ (r - 1) * x = x ^ r := by rw [← pow_succ, hr1]
      have hx1r : (x + 1) ^ (r - 1) * (x + 1) = (x + 1) ^ r := by rw [← pow_succ, hr1]
      linarith [show x ^ (r - 1) * (x + 1) = x ^ (r - 1) * x + x ^ (r - 1) by ring]
    have hxr2 : x * x ^ (r - 2) = x ^ (r - 1) := by
      conv_lhs => lhs; rw [← pow_one x]
      rw [← pow_add, show 1 + (r - 2) = r - 1 by omega]
    calc
      c_r * x * x ^ (r - 2) = c_r * (x * x ^ (r - 2)) := by ring
      _ = c_r * x ^ (r - 1) := by rw [hxr2]
      _ ≤ c_r * ((x + 1) ^ r - x ^ r) := mul_le_mul_of_nonneg_left hpow_ge hP_lead.le
  have hx_pow_ge1 : (1 : ℚ) ≤ x ^ (r - 2) := one_le_pow₀ hx1
  have hdiff_ge : (c_r * x - B) * x ^ (r - 2) ≤ P.eval (x + 1) - P.eval x := by
    have hlow := neg_le_of_abs_le hlow_abs
    rw [heval_diff]
    linarith
  have htwo_le : 2 ≤ (c_r * x - B) * x ^ (r - 2) := by
    calc
      (2 : ℚ) = 2 * 1 := (mul_one 2).symm
      _ ≤ (c_r * x - B) * x ^ (r - 2) :=
          mul_le_mul (by linarith) hx_pow_ge1 zero_le_one (by linarith)
  rw [Nat.cast_add, Nat.cast_one]
  exact htwo_le.trans hdiff_ge

/-- Every integer-valued polynomial $P \in \mathrm{Int}(\mathbb{Z})$ of degree $r \ge 2$ with
positive leading coefficient admits a strictly increasing sequence $a = (a_k)_{k \ge 1}$ of
positive integers such that $a_k = P(k)$ for all sufficiently large $k$. -/
theorem exists_strictMonoOn_pos_eventually_eq_of_mem_intValued {P : Polynomial ℚ}
    (hP_int : P ∈ Polynomial.intValued ℤ ℚ) (hP_deg : 2 ≤ P.natDegree)
    (hP_lead : 0 < P.leadingCoeff) :
    ∃ a : ℕ → ℕ, (∀ k, 1 ≤ k → 0 < a k) ∧ StrictMonoOn a (Set.Ici 1) ∧
      (∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) := by
  obtain ⟨K₀, hK₀_ge1, hK₀⟩ := exists_nat_step_ge_two hP_deg hP_lead
  have hiter : ∀ j : ℕ, P.eval (K₀ : ℚ) + 2 * (j : ℚ) ≤ P.eval ((K₀ + j : ℕ) : ℚ) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have hstep := hK₀ (K₀ + m) (Nat.le_add_right K₀ m)
      rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega]
      push_cast at ih hstep ⊢
      linarith
  let J : ℕ := Nat.ceil ((K₀ : ℚ) + 1 - P.eval (K₀ : ℚ))
  let K₁ : ℕ := K₀ + J
  have hgt_id : ∀ k : ℕ, K₁ ≤ k → (k : ℚ) < P.eval (k : ℚ) := fun k hk ↦ by
    have hk0 : K₀ ≤ k := (Nat.le_add_right K₀ J).trans hk
    have hkj : K₀ + (k - K₀) = k := Nat.add_sub_of_le hk0
    have hjJ : J ≤ k - K₀ := by omega
    have hj_ge : (K₀ : ℚ) + 1 - P.eval (K₀ : ℚ) ≤ ((k - K₀ : ℕ) : ℚ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hjJ)
    have hit := hiter (k - K₀)
    rw [hkj] at hit
    have hk_cast : (K₀ : ℚ) + ((k - K₀ : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast hkj
    have hj_nn : (0 : ℚ) ≤ ((k - K₀ : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  let z : ℕ → ℤ :=
    fun k ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective (k : ℤ) ⟨P, hP_int⟩
  have hz_cast : ∀ k : ℕ, ((z k : ℤ) : ℚ) = P.eval (k : ℚ) := fun k ↦ by
    simpa only [z, eq_intCast, Int.cast_natCast] using
      Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective (k : ℤ) ⟨P, hP_int⟩
  have hz_gt_k : ∀ k : ℕ, K₁ ≤ k → (k : ℤ) < z k := fun k hk ↦ by
    exact_mod_cast (by rw [hz_cast]; exact hgt_id k hk : ((k : ℤ) : ℚ) < (z k : ℚ))
  have hz_step : ∀ k : ℕ, K₁ ≤ k → z k < z (k + 1) := fun k hk ↦ by
    have h2 := hK₀ k ((Nat.le_add_right K₀ J).trans hk)
    exact_mod_cast (by rw [hz_cast, hz_cast]; linarith : (z k : ℚ) < (z (k + 1) : ℚ))
  let a : ℕ → ℕ := fun k ↦ if k < K₁ then k else (z k).toNat
  have ha_pos : ∀ k : ℕ, 1 ≤ k → 0 < a k := fun k hk ↦ by
    dsimp only [a]; split_ifs with hlt
    · omega
    · push Not at hlt
      have hzk : (0 : ℤ) < z k := lt_trans (by omega : (0 : ℤ) < (k : ℤ)) (hz_gt_k k hlt)
      omega
  have ha_succ : ∀ k : ℕ, a k < a (k + 1) := fun k ↦ by
    dsimp only [a]; split_ifs with h1 h2 h2
    · omega
    · push Not at h2; have hzK := hz_gt_k (k + 1) h2; omega
    · omega
    · push Not at h1
      have hzk_pos : 0 ≤ z k := le_of_lt (lt_trans (by omega : (0 : ℤ) < (k : ℤ)) (hz_gt_k k h1))
      have hst := hz_step k h1; omega
  have ha_mono : StrictMonoOn a (Set.Ici 1) := by
    intro m _ n _ hmn
    have hrec : ∀ {q : ℕ}, m < q → a m < a q := fun {q} hmq ↦ by
      induction hmq with
      | refl => exact ha_succ m
      | step _ ih => exact ih.trans (ha_succ _)
    exact hrec hmn
  refine ⟨a, ha_pos, ha_mono, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop K₁] with k hk
  dsimp only [a]; split_ifs with hlt
  · omega
  · have hzk_nn : 0 ≤ z k := le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg k) (hz_gt_k k hk))
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hzk_nn, hz_cast]

/-- For a polynomial $P \in \mathbb{Q}[X]$ of degree $r \ge 2$ with positive leading coefficient,
membership $P \in \mathrm{Int}(\mathbb{Z})$ is equivalent to the existence of a strictly increasing
sequence of positive integers eventually equal to $P(k)$. -/
theorem mem_intValued_iff_exists_strictMonoOn_pos_eventually_eq {P : Polynomial ℚ}
    (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff) :
    P ∈ Polynomial.intValued ℤ ℚ ↔
      ∃ a : ℕ → ℕ, (∀ k, 1 ≤ k → 0 < a k) ∧ StrictMonoOn a (Set.Ici 1) ∧
        (∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) :=
  ⟨fun hP_int ↦ exists_strictMonoOn_pos_eventually_eq_of_mem_intValued hP_int hP_deg hP_lead,
    fun ⟨_, _, _, ha_poly⟩ ↦ mem_intValued_of_eventually_natCast_eq_eval ha_poly⟩

/-! ### 2. Main Pointwise Convergence Theorem at Lebesgue Points -/

/-- **Pointwise $(C, \alpha)$ convergence along eventually polynomial subsequences at Lebesgue
points**: let $0 < \alpha \le 1$, let $P \in \mathbb{Q}[X]$ be a polynomial of degree $r \ge 2$
with positive leading coefficient, and let $a = (a_k)_{k \ge 1}$ be a strictly increasing sequence
of positive integers such that $a_k = P(k)$ for all sufficiently large $k$ (which automatically
forces $P \in \mathrm{Int}(\mathbb{Z})$ by `mem_intValued_of_eventually_natCast_eq_eval`). Then for
every integrable function $f \in L^1(\mathbb{T})$ and every Lebesgue point $x$ of $f$,
$\sigma_{N,\alpha}^a f(x) \to f(x)$ as $N \to \infty$. -/
theorem tendsto_cesaroSubseqMean_of_isLebesguePoint {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k) (ha_mono : StrictMonoOn a (Set.Ici 1))
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ))
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)} (hx : IsLebesguePoint f x) :
    Filter.Tendsto (fun N ↦ cesaroSubseqMean α a N f x) Filter.atTop (nhds (f x)) := by
  obtain ⟨_, _, _, _, hM_nonneg, hM_anti, hM_ac, hK_le, hM_sup⟩ :=
    exists_polyCesaroMajorant_package hα_pos hα_le hP_deg hP_lead ha_pos ha_poly
  exact tendsto_cesaroSubseqMean_of_majorant hα_pos hα_le ha_pos ha_mono zero_lt_one
    (by linarith [Real.two_le_pi]) hM_nonneg hM_anti hM_ac hK_le hM_sup hf hx

/-- **Integer-valued polynomial formulation of subsequential $(C, \alpha)$ convergence**: for every
$0 < \alpha \le 1$ and every integer-valued polynomial $P \in \mathrm{Int}(\mathbb{Z})$ of degree
$r \ge 2$ with positive leading coefficient, there exists a strictly increasing sequence
$a = (a_k)_{k \ge 1}$ of positive integers eventually equal to $P(k)$ along which
$\sigma_{N,\alpha}^a f(x) \to f(x)$ at every Lebesgue point $x$ of every $f \in L^1(\mathbb{T})$. -/
theorem exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_int : P ∈ Polynomial.intValued ℤ ℚ)
    (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff) :
    ∃ a : ℕ → ℕ, (∀ k, 1 ≤ k → 0 < a k) ∧ StrictMonoOn a (Set.Ici 1) ∧
      (∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) ∧
      ∀ {f : AddCircle (2 * Real.pi) → ℂ}, MeasureTheory.Integrable f →
        ∀ {x : AddCircle (2 * Real.pi)}, IsLebesguePoint f x →
          Filter.Tendsto (fun N ↦ cesaroSubseqMean α a N f x) Filter.atTop (nhds (f x)) := by
  obtain ⟨a, ha_pos, ha_mono, ha_poly⟩ :=
    exists_strictMonoOn_pos_eventually_eq_of_mem_intValued hP_int hP_deg hP_lead
  exact ⟨a, ha_pos, ha_mono, ha_poly, fun {f} hf {x} hx ↦
    tendsto_cesaroSubseqMean_of_isLebesguePoint hα_pos hα_le hP_deg hP_lead ha_pos ha_mono
      ha_poly hf hx⟩

/-! ### 3. Almost-Everywhere, Zalcwasser Power-Subsequence, and Real-Valued Corollaries -/

/-- **Almost-everywhere $(C, \alpha)$ convergence along eventually polynomial subsequences**: under
the hypotheses of `tendsto_cesaroSubseqMean_of_isLebesguePoint`, $\sigma_{N,\alpha}^a f(x) \to f(x)$
for almost every $x \in \mathbb{T}$. -/
theorem ae_tendsto_cesaroSubseqMean {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k) (ha_mono : StrictMonoOn a (Set.Ici 1))
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ))
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f) :
    ∀ᵐ x : AddCircle (2 * Real.pi),
      Filter.Tendsto (fun N ↦ cesaroSubseqMean α a N f x) Filter.atTop (nhds (f x)) := by
  filter_upwards [ae_isLebesguePoint hf] with x hx
  exact tendsto_cesaroSubseqMean_of_isLebesguePoint hα_pos hα_le hP_deg hP_lead ha_pos ha_mono
    ha_poly hf hx

/-- **Affirmative solution to Zalcwasser's problems at Lebesgue points**: for every
$0 < \alpha \le 1$, every exponent $r \ge 2$, every integrable $f \in L^1(\mathbb{T})$, and every
Lebesgue point $x$ of $f$, the $(C, \alpha)$ means along the $r$-th power subsequence $n_k = k^r$
converge to $f(x)$. -/
theorem tendsto_cesaroSubseqMean_pow_of_isLebesguePoint {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {r : ℕ} (hr : 2 ≤ r) {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)} (hx : IsLebesguePoint f x) :
    Filter.Tendsto (fun N ↦ cesaroSubseqMean α (· ^ r) N f x) Filter.atTop (nhds (f x)) := by
  let P : Polynomial ℚ := Polynomial.X ^ r
  have hP_deg : 2 ≤ P.natDegree := by simpa only [P, Polynomial.natDegree_X_pow] using hr
  have hP_lead : 0 < P.leadingCoeff := by
    rw [(Polynomial.monic_X_pow r).leadingCoeff]
    exact zero_lt_one
  have ha_pos : ∀ k : ℕ, 1 ≤ k → 0 < k ^ r := fun k hk ↦ pow_pos (by omega) r
  have ha_mono : StrictMonoOn (· ^ r) (Set.Ici 1) :=
    fun _ _ _ _ hmn ↦ Nat.pow_lt_pow_left hmn (by omega : r ≠ 0)
  have ha_poly : ∀ᶠ k : ℕ in Filter.atTop, ((k ^ r : ℕ) : ℚ) = P.eval (k : ℚ) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [P]
      rw [Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow]
  exact tendsto_cesaroSubseqMean_of_isLebesguePoint hα_pos hα_le hP_deg hP_lead ha_pos ha_mono
    ha_poly hf hx

/-- **Almost-everywhere $(C, \alpha)$ convergence along $r$-th power subsequences**: for every
$0 < \alpha \le 1$, every $r \ge 2$, and every $f \in L^1(\mathbb{T})$,
$\sigma_{N,\alpha}^{(k^r)} f(x) \to f(x)$ almost everywhere on $\mathbb{T}$. -/
theorem ae_tendsto_cesaroSubseqMean_pow {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {r : ℕ} (hr : 2 ≤ r) {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f) :
    ∀ᵐ x : AddCircle (2 * Real.pi),
      Filter.Tendsto (fun N ↦ cesaroSubseqMean α (· ^ r) N f x) Filter.atTop (nhds (f x)) := by
  filter_upwards [ae_isLebesguePoint hf] with x hx
  exact tendsto_cesaroSubseqMean_pow_of_isLebesguePoint hα_pos hα_le hr hf hx

/-- **Zalcwasser's square-subsequence arithmetic-mean convergence at Lebesgue points**: for every
$f \in L^1(\mathbb{T})$ and every Lebesgue point $x$ of $f$,
$$\frac{1}{m + 1} \sum_{k = 0}^m S_{k^2} f(x) \longrightarrow f(x) \qquad (m \to \infty).$$ -/
theorem tendsto_zalcwasser_sq_of_isLebesguePoint
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)} (hx : IsLebesguePoint f x) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ •
        ∑ k ∈ Finset.range (m + 1), AddCircle.circlePartialSum (k ^ 2) f x)
      Filter.atTop (nhds (f x)) := by
  have hmain := tendsto_cesaroSubseqMean_pow_of_isLebesguePoint zero_lt_one le_rfl
    (le_rfl : 2 ≤ 2) hf hx
  have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hhead : Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ • AddCircle.circlePartialSum 0 f x)
      Filter.atTop (nhds (0 : ℂ)) := by
    simpa only [zero_smul] using hinv.smul_const (AddCircle.circlePartialSum 0 f x)
  have hratio : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * (m : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
    have hsub : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 1)⁻¹)
        Filter.atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm1]
    ring
  have hcomb : Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ • AddCircle.circlePartialSum 0 f x +
        (((m : ℝ) + 1)⁻¹ * (m : ℝ)) • cesaroSubseqMean 1 (· ^ 2) m f x)
      Filter.atTop (nhds (f x)) := by
    simpa only [one_smul, zero_add] using hhead.add (hratio.smul hmain)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : 0 ∉ Finset.Icc 1 m := by simp
  have hces := cesaroSubseqMean_one_order (· ^ 2) hm f x
  have hsum_icc : ∑ k ∈ Finset.Icc 1 m, AddCircle.circlePartialSum (k ^ 2) f x =
      (m : ℝ) • cesaroSubseqMean 1 (· ^ 2) m f x := by
    rw [hces, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  rw [hrange, Finset.sum_insert h0_not, zero_pow (by decide), smul_add, hsum_icc, smul_smul]

/-- **Zalcwasser's 1936 theorem**: for every $f \in L^1(\mathbb{T})$,
$\frac{1}{m + 1} \sum_{k = 0}^m S_{k^2} f(x) \to f(x)$ almost everywhere on $\mathbb{T}$. -/
theorem ae_tendsto_zalcwasser_sq
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f) :
    ∀ᵐ x : AddCircle (2 * Real.pi),
      Filter.Tendsto
        (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ •
          ∑ k ∈ Finset.range (m + 1), AddCircle.circlePartialSum (k ^ 2) f x)
        Filter.atTop (nhds (f x)) := by
  filter_upwards [ae_isLebesguePoint hf] with x hx
  exact tendsto_zalcwasser_sq_of_isLebesguePoint hf hx

/-- For a real-valued function $g : \mathbb{T} \to \mathbb{R}$, $x$ is a Lebesgue point of its
complexification $y \mapsto (g(y) : \mathbb{C})$ if and only if
$\int_{-h}^h |g(x + t) - g(x)|\,dt = o(h)$ as $h \downarrow 0$. -/
theorem isLebesguePoint_ofReal_iff (g : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    IsLebesguePoint (fun y ↦ (g y : ℂ)) x ↔
      (fun h : ℝ ↦ ∫ t in (-h)..h, |g (x + (t : AddCircle (2 * Real.pi))) - g x|)
        =o[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [isLebesguePoint_iff]
  have heq : (fun h : ℝ ↦ ∫ t in (-h)..h, ‖(g (x + (t : AddCircle (2 * Real.pi))) : ℂ) -
      (g x : ℂ)‖) =
      fun h : ℝ ↦ ∫ t in (-h)..h, |g (x + (t : AddCircle (2 * Real.pi))) - g x| := by
    ext h
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq]

/-- **Real-valued $L^1(\mathbb{T})$ specialization at Lebesgue points**: for $0 < \alpha \le 1$,
every polynomial $P \in \mathbb{Q}[X]$ of degree $r \ge 2$ with positive leading coefficient, every
strictly increasing positive integer sequence $a$ eventually equal to $P(k)$, and every real-valued
integrable function $g \in L^1(\mathbb{T})$, at each Lebesgue point $x$ of $y \mapsto (g(y) :
\mathbb{C})$ the real parts of $\sigma_{N,\alpha}^a g(x)$ converge to $g(x)$. -/
theorem tendsto_re_cesaroSubseqMean_of_real {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k) (ha_mono : StrictMonoOn a (Set.Ici 1))
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ))
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : MeasureTheory.Integrable g)
    {x : AddCircle (2 * Real.pi)} (hx : IsLebesguePoint (fun y ↦ (g y : ℂ)) x) :
    Filter.Tendsto (fun N ↦ (cesaroSubseqMean α a N (fun y ↦ (g y : ℂ)) x).re)
      Filter.atTop (nhds (g x)) := by
  have hc := tendsto_cesaroSubseqMean_of_isLebesguePoint hα_pos hα_le hP_deg hP_lead ha_pos ha_mono
    ha_poly hg.ofReal hx
  rw [← Complex.ofReal_re (g x)]
  exact (Complex.continuous_re.tendsto (g x : ℂ)).comp hc

/-- **Almost-everywhere $(C, \alpha)$ convergence for real-valued $g \in L^1(\mathbb{T})$**: under
the hypotheses of `tendsto_re_cesaroSubseqMean_of_real`, the real parts of
$\sigma_{N,\alpha}^a g(x)$ converge to $g(x)$ almost everywhere on $\mathbb{T}$. -/
theorem ae_tendsto_re_cesaroSubseqMean_of_real {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k) (ha_mono : StrictMonoOn a (Set.Ici 1))
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ))
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : MeasureTheory.Integrable g) :
    ∀ᵐ x : AddCircle (2 * Real.pi),
      Filter.Tendsto (fun N ↦ (cesaroSubseqMean α a N (fun y ↦ (g y : ℂ)) x).re)
        Filter.atTop (nhds (g x)) := by
  filter_upwards [ae_isLebesguePoint hg.ofReal] with x hx
  exact tendsto_re_cesaroSubseqMean_of_real hα_pos hα_le hP_deg hP_lead ha_pos ha_mono ha_poly hg hx

/-! ### 4. Concrete Non-Degenerate Intended-Domain Joint Inhabitation Witness -/

/-- **Non-degenerate intended-domain joint inhabitation witness**: exhibits an explicit tuple
$(\alpha, P, a, f, x)$ simultaneously inhabiting every hypothesis of
`tendsto_cesaroSubseqMean_of_isLebesguePoint` and
`exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued`, while avoiding all degenerate edge
cases:
* $\alpha = 1 / 2 \in (0, 1)$ is strictly fractional;
* $P(X) = \binom{X}{2} + X^2 = \frac{3}{2} X^2 - \frac{1}{2} X$ belongs to
  $\mathrm{Int}(\mathbb{Z}) \setminus \mathbb{Z}[X]$ with $\deg P = 2$ and positive leading
  coefficient $3 / 2$;
* $a_1 = 2 \ne 1 = P(1)$ and $a_k = \binom{k}{2} + k^2 = P(k)$ for $k \ge 2$, so $a$ is strictly
  increasing on $[1, \infty)$ with a genuine finite-prefix perturbation;
* $f = \mathbf{1}_{[-\pi/2, \pi/2]}$ on $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ is integrable
  and genuinely discontinuous on $\mathbb{T}$, while $x = 0 \in \mathbb{T}$ is a Lebesgue point of
  $f$;
* $\sigma_{N,\alpha}^a f(x) \to f(x)$ as $N \to \infty$. -/
theorem exists_intended_domain_witness :
    ∃ (α : ℝ) (P : Polynomial ℚ) (a : ℕ → ℕ)
      (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)),
      (0 < α ∧ α < 1) ∧
      (P ∈ Polynomial.intValued ℤ ℚ ∧ P ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) ∧
      (P.natDegree = 2 ∧ 0 < P.leadingCoeff) ∧
      ((∀ k, 1 ≤ k → 0 < a k) ∧ StrictMonoOn a (Set.Ici 1) ∧
        (a 1 : ℚ) ≠ P.eval (1 : ℚ) ∧
        (∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ))) ∧
      (MeasureTheory.Integrable f ∧ ¬ Continuous f ∧ IsLebesguePoint f x) ∧
      Filter.Tendsto (fun N ↦ cesaroSubseqMean α a N f x) Filter.atTop (nhds (f x)) := by
  let α : ℝ := 1 / 2
  let P : Polynomial ℚ := Ring.choose (Polynomial.X : Polynomial ℚ) 2 + Polynomial.X ^ 2
  let a : ℕ → ℕ := fun k ↦ if k = 1 then 2 else k.choose 2 + k ^ 2
  let S : Set (AddCircle (2 * Real.pi)) :=
    (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) '' Set.Icc (-Real.pi / 2) (Real.pi / 2)
  let f : AddCircle (2 * Real.pi) → ℂ := Set.indicator S (fun _ ↦ 1)
  let x : AddCircle (2 * Real.pi) := 0
  have hα : 0 < α ∧ α < 1 := by dsimp [α]; norm_num
  have hP_int : P ∈ Polynomial.intValued ℤ ℚ :=
    (Polynomial.intValued ℤ ℚ).add_mem Polynomial.ringChoose_X_two_mem_intValued
      ((Polynomial.intValued ℤ ℚ).pow_mem Polynomial.X_mem_intValued 2)
  have hP_not_intCast : P ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    rintro ⟨q, hq⟩
    refine Polynomial.ringChoose_X_two_notMem_range_map_intCast ⟨q - Polynomial.X ^ 2, ?_⟩
    rw [Polynomial.map_sub, hq, Polynomial.map_pow, Polynomial.map_X]; dsimp [P]; ring
  have h2choose : 2 * Ring.choose (Polynomial.X : Polynomial ℚ) 2 =
      Polynomial.X * (Polynomial.X - 1) := by
    refine Polynomial.funext fun q ↦ ?_
    have hch := Ring.map_choose (Polynomial.evalRingHom q) (Polynomial.X : Polynomial ℚ) 2
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at hch
    rw [← map_ofNat Polynomial.C 2, Polynomial.eval_mul, Polynomial.eval_C, hch,
      Ring.choose_eq_smul, descPochhammer_succ_left, descPochhammer_succ_left,
      descPochhammer_zero, Polynomial.one_comp, mul_one, Polynomial.X_comp,
      smeval_mul, smeval_X, smeval_sub, smeval_X, smeval_one,
      show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have h2P : 2 * P = 3 * Polynomial.X ^ 2 - Polynomial.X := by
    dsimp [P]; rw [mul_add, h2choose]; ring
  have h2coeff : ∀ m : ℕ,
      2 * P.coeff m = (3 * (Polynomial.X : Polynomial ℚ) ^ 2 - Polynomial.X).coeff m := fun m ↦ by
    rw [← h2P, ← map_ofNat Polynomial.C 2, Polynomial.coeff_C_mul]
  have hP_coeff2 : P.coeff 2 = 3 / 2 := by
    have h := h2coeff 2
    simp [← map_ofNat Polynomial.C 3, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h; linarith
  have hP_deg : P.natDegree = 2 := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      have h := h2coeff m
      have hm2 : m ≠ 2 := by omega
      have hm1 : 1 ≠ m := by omega
      simp [← map_ofNat Polynomial.C 3, Polynomial.coeff_X_pow, Polynomial.coeff_X, hm2, hm1] at h
      linarith)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff2]; norm_num))
  have hP_lead : 0 < P.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree, hP_deg, hP_coeff2]; norm_num
  have hP_eval_nat : ∀ k : ℕ, P.eval (k : ℚ) = ((k.choose 2 + k ^ 2 : ℕ) : ℚ) := fun k ↦ by
    have hch := Ring.map_choose (Polynomial.evalRingHom (k : ℚ)) (Polynomial.X : Polynomial ℚ) 2
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Ring.choose_natCast] at hch
    dsimp [P]
    rw [Polynomial.eval_add, hch, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add,
      Nat.cast_pow]
  have ha_pos : ∀ k : ℕ, 1 ≤ k → 0 < a k := fun k hk ↦ by
    dsimp [a]; split_ifs with hk1
    · decide
    · exact Nat.add_pos_right _ (pow_pos (by omega) 2)
  have ha_mono : StrictMonoOn a (Set.Ici 1) := by
    intro m hm n _ hmn; rw [Set.mem_Ici] at hm; dsimp [a]; split_ifs with hm1 hn1 hn1
    · omega
    · have hsq : 4 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ n) 2; omega
    · omega
    · exact Nat.add_lt_add_of_le_of_lt (Nat.choose_le_choose 2 hmn.le)
        (Nat.pow_lt_pow_left hmn (by decide))
  have ha1_ne : (a 1 : ℚ) ≠ P.eval (1 : ℚ) := by
    rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, hP_eval_nat 1]; dsimp [a]; norm_num
  have ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    dsimp [a]; split_ifs with hk1
    · omega
    · exact (hP_eval_nat k).symm
  have hS_meas : MeasurableSet S :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))).isClosed.measurableSet
  have hf_int : MeasureTheory.Integrable f := (integrable_const (1 : ℂ)).indicator hS_meas
  have hnot_mem_S : ∀ {t : ℝ}, Real.pi / 2 < t → t < Real.pi →
      (t : AddCircle (2 * Real.pi)) ∉ S := by
    rintro t ht1 ht2 ⟨s, hs, hst⟩
    have hs_ioc : s ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩
    have ht_ioc : t ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith [hs.2, (AddCircle.coe_eq_coe_iff_of_mem_Ioc hs_ioc ht_ioc).mp hst]
  have hf_not_cont : ¬ Continuous f := fun hcont ↦ by
    let u : ℕ → ℝ := fun n ↦ Real.pi / 2 + Real.pi / (2 * ((n : ℝ) + 2))
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds (Real.pi / 2)) := by
      have hden : Filter.Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop zero_lt_two
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.pi * (2 * ((n : ℝ) + 2))⁻¹)
          Filter.atTop (nhds (Real.pi * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
      rw [mul_zero] at h0
      have hsum : Filter.Tendsto (fun n : ℕ ↦ Real.pi / 2 + Real.pi * (2 * ((n : ℝ) + 2))⁻¹)
          Filter.atTop (nhds (Real.pi / 2 + 0)) := tendsto_const_nhds.add h0
      rw [add_zero] at hsum
      exact hsum.congr fun n ↦ by dsimp only [u]; ring
    have hf_lift : Continuous (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) :=
      hcont.comp (AddCircle.continuous_mk' (2 * Real.pi))
    have htend1 : Filter.Tendsto (fun n : ℕ ↦ f ((u n : ℝ) : AddCircle (2 * Real.pi)))
        Filter.atTop (nhds (1 : ℂ)) := by
      have hval : f ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 1 :=
        Set.indicator_of_mem (s := S) ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩ _
      rw [← hval]; exact (hf_lift.tendsto (Real.pi / 2)).comp hu_tend
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ f ((u n : ℝ) : AddCircle (2 * Real.pi)))
        Filter.atTop (nhds (0 : ℂ)) :=
      tendsto_const_nhds.congr fun n ↦ by
        have hun_gt : Real.pi / 2 < u n := by
          dsimp [u]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * ((n : ℝ) + 2))]
        have hun_lt : u n < Real.pi := by
          dsimp [u]
          linarith [div_lt_div_of_pos_left Real.pi_pos zero_lt_two
            (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) < 2 * ((n : ℝ) + 2))]
        exact (Set.indicator_of_notMem (hnot_mem_S hun_gt hun_lt) _).symm
    exact zero_ne_one (tendsto_nhds_unique htend0 htend1)
  have hx_leb : IsLebesguePoint f x := by
    rw [isLebesguePoint_iff]
    refine (Asymptotics.isLittleO_zero (E' := ℝ) (id : ℝ → ℝ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with h ⟨hh_pos, hh_lt⟩
    have hfx : f x = 1 := Set.indicator_of_mem (s := S)
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, QuotientAddGroup.mk_zero _⟩ _
    have hint : (∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖) =
        ∫ _ in (-h)..h, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : -h ≤ h)] at ht
        have hft : f (t : AddCircle (2 * Real.pi)) = 1 :=
          Set.indicator_of_mem (s := S) ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩ _
        have hx_add : x + (t : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) :=
          zero_add _
        rw [hx_add, hft, hfx, sub_self, norm_zero]
    rw [hint, intervalIntegral.integral_zero]
  have htend := tendsto_cesaroSubseqMean_of_isLebesguePoint hα.1 hα.2.le (hP_deg.symm ▸ le_rfl)
    hP_lead ha_pos ha_mono ha_poly hf_int hx_leb
  exact ⟨α, P, a, f, x, hα, ⟨hP_int, hP_not_intCast⟩, ⟨hP_deg, hP_lead⟩,
    ⟨ha_pos, ha_mono, ha1_ne, ha_poly⟩, ⟨hf_int, hf_not_cont, hx_leb⟩, htend⟩

end Papers.arxiv_2608_14008
