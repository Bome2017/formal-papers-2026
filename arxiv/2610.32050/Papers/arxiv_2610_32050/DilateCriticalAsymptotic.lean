/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxuan Chen, Chance Crigler, Shengtao
   Ding, Dana Paquin, Julian Schennach, "On the magic positivity of the Ehrhart polynomials of
   dilated base polytope of minimal matroid", arXiv:2610.32050,
   https://arxiv.org/abs/2610.32050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32050.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Papers.arxiv_2610_32050.DilateSubcritical
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Critical $(n - k)$-th Dilate and Asymptotic Magic Positivity for arXiv:2610.32050

This module formalizes Section 3 and the asymptotic main theorem of
`Magic_Positivity.tex` (`arXiv:2610.32050v1`, `arXiv:2610.32050`)
under standard Lean axioms. It establishes the magic-positive-basis expansions of
$Q_{k,n}((n-k)x)$ and $S_{k,n}((n-k)x)$ in terms of the generating polynomials $A(x)$ and $B(x)$,
derives the discrete convolution criterion $D_{k,n}((n-k)x)$ magic positive $\iff [x^u](A(x)B(x))
\ge 0$, proves the positivity and boundary vanishing of $\gamma_s = [x^s]A(x)$, establishes the
unsigned-Stirling dominant asymptotic of $\alpha_r = [x^r]B(x)$ as $n \to \infty$, and concludes
that $D_{k,n}((n-k)x)$ (and hence the $(n-k)$-th dilate of the base polytope $B(T_{k,n})$) is
eventually magic positive for fixed $k$ as $n \to \infty$, confirming Konoike's conjecture
$m\text{-index}(B(T_{k,n})) = n - k$ for all sufficiently large $n$.

## Main declarations

- `Papers.«arxiv-2610.32050».Qpoly_critical_eq_sum_gamma`,
  `Papers.«arxiv-2610.32050».Qpoly_critical_magicCoeff`: expansion of $Q_{k,n}((n-k)x)$ in the
  degree-$(n-k)$ magic basis with coefficients $\gamma_s = [x^s]A(x)$.
- `Papers.«arxiv-2610.32050».Spoly_critical_eq_sum_Bpoly`,
  `Papers.«arxiv-2610.32050».Spoly_critical_magicCoeff`,
  `Papers.«arxiv-2610.32050».alphaCoeff_critical_eq_Bpoly_coeff`,
  `Papers.«arxiv-2610.32050».alphaFormulaFull_critical_eq_Bpoly_coeff`: expansion of
  $S_{k,n}((n-k)x)$ in the degree-$(k-1)$ magic basis via $B(x)$ and signed Stirling numbers.
- `Papers.«arxiv-2610.32050».Dpoly_critical_magicCoeff_eq_mul_coeff`,
  `Papers.«arxiv-2610.32050».Dpoly_critical_isMagicPositive_iff`,
  `Papers.«arxiv-2610.32050».minimalMatroid_critical_isDilateMagicPositive_iff`: discrete
  convolution identity and nonnegativity criterion on $A(x)B(x)$.
- `Papers.«arxiv-2610.32050».gammaCoeff_pos_of_lt`,
  `Papers.«arxiv-2610.32050».gammaCoeff_top_eq_zero`,
  `Papers.«arxiv-2610.32050».gammaCoeff_eventually_pos`,
  `Papers.«arxiv-2610.32050».gammaCoeff_source_formula_counterexample`: strict positivity of
  $\gamma_s$ for $0 \le s \le n - k - 1$ and vanishing $\gamma_{n-k} = 0$ for all $k < n$.
- `Papers.«arxiv-2610.32050».Bpoly_coeff_div_pow_tendsto`,
  `Papers.«arxiv-2610.32050».Bpoly_coeff_eventually_pos`,
  `Papers.«arxiv-2610.32050».alphaCoeff_critical_eventually_pos`: unsigned-Stirling asymptotic
  limit $((k-1)!)^{-2} \genfrac{[}{]}{0pt}{}{k}{r+1}$ and eventual strict positivity of
  $\alpha_r$ for $0 \le r \le k - 1$ when $1 \le k$.
- `Papers.«arxiv-2610.32050».Dpoly_critical_eventually_isMagicPositive`,
  `Papers.«arxiv-2610.32050».minimalMatroid_critical_eventually_isDilateMagicPositive`,
  `Papers.«arxiv-2610.32050».minimalMatroid_eventually_mIndex_le`,
  `Papers.«arxiv-2610.32050».minimalMatroid_eventually_mIndex_eq`,
  `Papers.«arxiv-2610.32050».minimalMatroid_eventually_atTop_mIndex_eq`: eventual magic positivity
  of $D_{k,n}((n-k)x)$ and $B(T_{k,n})$ at dilation $n - k$, and asymptotic determination
  $\mathrm{m\text{-}index}(B(T_{k,n})) = n - k$.

## Source correspondence

In `Magic_Positivity.tex` (`arXiv:2610.32050v1`):
- `\label{lemQkn}`: `Apoly_natDegree_le`, `Qpoly_critical_eq_sum_gamma`,
  `Qpoly_critical_magicCoeff`.
- `\label{lemSkn}` and Section 3 convolution paragraphs: `Bpoly_natDegree_le`,
  `Spoly_critical_eq_sum_Bpoly`, `Spoly_critical_magicCoeff`,
  `alphaCoeff_critical_eq_Bpoly_coeff`, `alphaFormulaFull_critical_eq_Bpoly_coeff`,
  `Dpoly_critical_magicCoeff_eq_mul_coeff`, `Dpoly_critical_isMagicPositive_iff`,
  `minimalMatroid_critical_isDilateMagicPositive_iff`.
- `\label{lem:gamma:asymp}`: `gammaCoeff_pos_of_lt`, `gammaCoeff_top_eq_zero`,
  `gammaCoeff_nonneg`, `gammaCoeff_eventually_pos`,
  `gammaCoeff_source_formula_counterexample`.
- `\label{lem:beta:asymp}`: `coeff_prod_linear_eq_stirlingFirst_mul_pow`,
  `Bpoly_coeff_div_pow_tendsto`, `alphaCoeff_critical_div_pow_tendsto`,
  `Bpoly_coeff_eventually_pos`, `alphaCoeff_critical_eventually_pos`, `Bpoly_zero_eq_zero`.
- `\label{thm: asymptotic}`: `Dpoly_critical_eventually_isMagicPositive`,
  `Dpoly_critical_eventually_atTop_isMagicPositive`,
  `minimalMatroid_critical_eventually_isDilateMagicPositive`,
  `minimalMatroid_eventually_mIndex_le`, `minimalMatroid_eventually_mIndex_eq`,
  `minimalMatroid_eventually_atTop_mIndex_eq`.

## Formalization notes

In Lemma 7 (`\label{lem:gamma:asymp}`), the source states $\gamma_s > 0$ eventually for
$0 \le s \le n - k$. Because the $p = n - k$ factor of $A(x) = \prod_{p=1}^{n-k}
(1 + (\frac{n-k}{p} - 1)x)$ equals $1 + 0 \cdot x = 1$, $A(x)$ has degree $n - k - 1$ for all
$k < n$, so $\gamma_{n-k} = 0$ identically (`gammaCoeff_top_eq_zero`,
`gammaCoeff_source_formula_counterexample`), whereas $\gamma_s > 0$ holds for every $k < n$ and
$0 \le s \le n - k - 1$ (`gammaCoeff_pos_of_lt`). Since magic positivity requires nonnegativity
of all magic-basis coordinates, $\gamma_{n-k} = 0 \ge 0$ leaves the asymptotic main theorem
intact. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_32050

open Polynomial Matroid Filter

/-! ### 1. Multiplicative Homogenization in the Magic Basis -/

/-- Sends a polynomial $P(X) = \sum_{s=0}^{d} c_s X^s$ to $\sum_{s=0}^{d} c_s X^s (X + 1)^{d - s}$
in the degree-`d` magic basis. -/
private noncomputable def magicHomog (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ s ∈ Finset.range (d + 1), C (P.coeff s) * Polynomial.magicBasis ℝ d s

private lemma magicHomog_def (d : ℕ) (P : ℝ[X]) :
    magicHomog d P =
      ∑ s ∈ Finset.range (d + 1), C (P.coeff s) * Polynomial.magicBasis ℝ d s := rfl

private lemma natDegree_magicHomog_le (d : ℕ) (P : ℝ[X]) :
    (magicHomog d P).natDegree ≤ d := by
  rw [magicHomog_def]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  exact (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_magicBasis_le hsd)

private lemma magicCoeff_magicHomog {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (i : ℕ) :
    (magicHomog d P).magicCoeff d i = P.coeff i := by
  by_cases hi : i ≤ d
  · exact Polynomial.magicCoeff_eq_of_eq_sum (fun s ↦ P.coeff s) (magicHomog_def d P) hi
  · have hgt : d < i := Nat.lt_of_not_ge hi
    rw [Polynomial.magicCoeff_of_gt hgt, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt)]

private lemma magicHomog_mul {d₁ d₂ : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ d₁)
    (hQ : Q.natDegree ≤ d₂) :
    magicHomog d₁ P * magicHomog d₂ Q = magicHomog (d₁ + d₂) (P * Q) := by
  have hf : (magicHomog d₁ P).natDegree ≤ d₁ := natDegree_magicHomog_le d₁ P
  have hg : (magicHomog d₂ Q).natDegree ≤ d₂ := natDegree_magicHomog_le d₂ Q
  have hfg : (magicHomog d₁ P * magicHomog d₂ Q).natDegree ≤ d₁ + d₂ :=
    natDegree_mul_le.trans (Nat.add_le_add hf hg)
  conv_lhs => rw [← Polynomial.magicCoeff_sum_magicBasis hfg]
  conv_rhs => rw [magicHomog_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hud : u ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  congr 2
  rw [Polynomial.magicCoeff_mul hf hg hud, coeff_mul]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [magicCoeff_magicHomog hP, magicCoeff_magicHomog hQ]

private lemma magicHomog_zero_one : magicHomog 0 1 = 1 := by
  have h10 : (1 : ℝ[X]).coeff 0 = 1 := by simp
  rw [magicHomog_def, Finset.sum_range_one, h10, map_one, Polynomial.magicBasis_zero,
    pow_zero, mul_one]

private lemma magicHomog_one_linear (a b : ℝ) :
    magicHomog 1 (C a + C b * X) = C a * (X + 1) + C b * X := by
  rw [magicHomog_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (C a + C b * X).coeff 0 = a := by simp
  have h1 : (C a + C b * X).coeff 1 = b := by simp
  rw [h0, h1, Polynomial.magicBasis_zero, Polynomial.magicBasis_self, pow_one, pow_one]

private lemma magicHomog_one_one_sub_X : magicHomog 1 (1 - X) = 1 := by
  have heq : (1 - X : ℝ[X]) = C 1 + C (-1) * X := by
    rw [map_one, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  rw [heq, magicHomog_one_linear, map_one, map_neg, map_one]
  ring

private lemma natDegree_linear_le (a b : ℝ) : (C a + C b * X : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C a).trans_le (Nat.zero_le 1)) ?_)
  exact (natDegree_C_mul_le b X).trans natDegree_X_le

private lemma natDegree_one_sub_X_le : (1 - X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)

private lemma magicHomog_pow_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) (m : ℕ) :
    magicHomog m (P ^ m) = (magicHomog 1 P) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, magicHomog_zero_one]
  | succ m ih =>
    have hPm : (P ^ m).natDegree ≤ m :=
      natDegree_pow_le.trans (by simpa [Nat.mul_one] using Nat.mul_le_mul_left m hP)
    rw [pow_succ, pow_succ, ← magicHomog_mul hPm hP, ih]

private lemma natDegree_prod_le_card {ι : Type*} (s : Finset ι) (F : ι → ℝ[X])
    (hF : ∀ x ∈ s, (F x).natDegree ≤ 1) :
    (∏ x ∈ s, F x).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : (F a).natDegree ≤ 1 := hF a (Finset.mem_insert_self a s)
    have hs1 : (∏ x ∈ s, F x).natDegree ≤ s.card :=
      ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
    exact (natDegree_mul_le.trans (Nat.add_le_add ha1 hs1)).trans_eq (Nat.add_comm 1 s.card)

private lemma magicHomog_prod_one {ι : Type*} (s : Finset ι) (F : ι → ℝ[X])
    (hF : ∀ x ∈ s, (F x).natDegree ≤ 1) :
    magicHomog s.card (∏ x ∈ s, F x) = ∏ x ∈ s, magicHomog 1 (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty, Finset.prod_empty, magicHomog_zero_one]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      Nat.add_comm s.card 1]
    have ha1 : (F a).natDegree ≤ 1 := hF a (Finset.mem_insert_self a s)
    have hs1 : (∏ x ∈ s, F x).natDegree ≤ s.card :=
      natDegree_prod_le_card s F fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
    rw [← magicHomog_mul ha1 hs1, ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)]

private lemma magicHomog_C_mul (d : ℕ) (c : ℝ) (P : ℝ[X]) :
    magicHomog d (C c * P) = C c * magicHomog d P := by
  rw [magicHomog_def, magicHomog_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private lemma magicHomog_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (d : ℕ) :
    magicHomog d (∑ x ∈ s, F x) = ∑ x ∈ s, magicHomog d (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, magicHomog_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, magicHomog_def, magicHomog_def,
      magicHomog_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeff_add, map_add, add_mul]

/-! ### 2. Expansion of $Q_{k,n}((n-k)x)$ in the Magic Basis -/

/-- For `k < n`, the `p = n - k` factor of `Apoly k n` equals `1`, reducing the product to
`Finset.Icc 1 (n - k - 1)`. -/
theorem Apoly_eq_prod_Icc_sub_one {k n : ℕ} (hkn : k < n) :
    Apoly k n =
      ∏ p ∈ Finset.Icc 1 (n - k - 1), (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X) := by
  rw [Apoly_def]
  have hm : 1 ≤ n - k := by omega
  have hins : Finset.Icc 1 (n - k) = insert (n - k) (Finset.Icc 1 (n - k - 1)) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n - k ∉ Finset.Icc 1 (n - k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hins, Finset.prod_insert hnot]
  have hsub : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hkn.le).symm
  have hne : (((n - k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop : 1 + C (((n - k : ℝ) / ((n - k : ℕ) : ℝ)) - 1) * X = (1 : ℝ[X]) := by
    rw [hsub, div_self hne, sub_self, map_zero, zero_mul, add_zero]
  rw [htop, one_mul]

/-- Degree bound `(Apoly k n).natDegree ≤ n - k - 1` for all `k, n : ℕ`. -/
theorem Apoly_natDegree_le (k n : ℕ) : (Apoly k n).natDegree ≤ n - k - 1 := by
  by_cases hkn : k < n
  · rw [Apoly_eq_prod_Icc_sub_one hkn]
    refine (natDegree_prod_le_card _ _ fun p _ ↦ ?_).trans ?_
    · rw [← C_1]
      exact natDegree_linear_le 1 _
    · rw [Nat.card_Icc]
      omega
  · have h0 : n - k = 0 := by omega
    rw [Apoly_def, h0]
    simp

/-- Degree bound `(Apoly k n).natDegree ≤ n - k` for all `k, n : ℕ`. -/
theorem Apoly_natDegree_le_sub (k n : ℕ) : (Apoly k n).natDegree ≤ n - k :=
  (Apoly_natDegree_le k n).trans (Nat.sub_le _ _)

private lemma prod_Icc_cast_eq_factorial (m : ℕ) :
    (∏ p ∈ Finset.Icc 1 m, (p : ℝ)) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.prod_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul]

/-- Expansion of $Q_{k,n}((n-k)x)$ in the degree-`(n - k)` magic basis with coefficients
$\gamma_s$. -/
theorem Qpoly_critical_eq_sum_gamma (k n : ℕ) :
    (Qpoly k n).comp (C ((n - k : ℕ) : ℝ) * X) =
      ∑ s ∈ Finset.range (n - k + 1),
        C (gammaCoeff k n s) * Polynomial.magicBasis ℝ (n - k) s := by
  have hcard : (Finset.Icc 1 (n - k)).card = n - k := by
    rw [Nat.card_Icc]
    omega
  have hlin : ∀ p ∈ Finset.Icc 1 (n - k),
      (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X : ℝ[X]).natDegree ≤ 1 := by
    intro p _
    rw [← C_1]
    exact natDegree_linear_le 1 _
  simp_rw [gammaCoeff_def]
  have hrhs :
      ∑ s ∈ Finset.range (n - k + 1), C ((Apoly k n).coeff s) * Polynomial.magicBasis ℝ (n - k) s =
        ∏ p ∈ Finset.Icc 1 (n - k),
          magicHomog 1 (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X) := by
    rw [← magicHomog_def, Apoly_def]
    have hp := magicHomog_prod_one (Finset.Icc 1 (n - k))
      (fun p ↦ 1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X) hlin
    rwa [hcard] at hp
  rw [hrhs]
  by_cases hkn : k < n
  · set m : ℕ := n - k with hm_def
    have hm_pos : 1 ≤ m := by omega
    have hsub : (n : ℝ) - (k : ℝ) = (m : ℝ) := (Nat.cast_sub hkn.le).symm
    rw [Qpoly_comp_eq_prod]
    have hrelabel :
        ∏ i ∈ Finset.range m, (C (m : ℝ) * X + C (((m - i : ℕ) : ℝ))) =
          ∏ p ∈ Finset.Icc 1 m, (C (m : ℝ) * X + C (p : ℝ)) := by
      refine Finset.prod_nbij' (fun i ↦ m - i) (fun p ↦ m - p)
        (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc] at hp
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range] at hi
        omega
      · rw [Finset.mem_Icc] at hp
        omega
    rw [hrelabel]
    have hfac :
        ∏ p ∈ Finset.Icc 1 m,
            magicHomog 1 (1 + C (((n - k : ℝ) / (p : ℝ)) - 1) * X) =
          ∏ p ∈ Finset.Icc 1 m,
            C ((p : ℝ)⁻¹) * (C (m : ℝ) * X + C (p : ℝ)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pos : (p : ℝ) ≠ 0 := by
        rw [Finset.mem_Icc] at hp
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [← C_1, magicHomog_one_linear, map_one, one_mul, hsub, div_eq_inv_mul, map_sub, map_mul,
        map_one]
      have hinv : C (p : ℝ)⁻¹ * C (p : ℝ) = (1 : ℝ[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hp_pos, map_one]
      calc
        X + 1 + (C (p : ℝ)⁻¹ * C (m : ℝ) - 1) * X
          = C (p : ℝ)⁻¹ * C (m : ℝ) * X + 1 := by ring
        _ = C (p : ℝ)⁻¹ * C (m : ℝ) * X + C (p : ℝ)⁻¹ * C (p : ℝ) := by rw [hinv]
        _ = C (p : ℝ)⁻¹ * (C (m : ℝ) * X + C (p : ℝ)) := by ring
    rw [hfac, Finset.prod_mul_distrib]
    congr 1
    rw [← map_prod, Finset.prod_inv_distrib, prod_Icc_cast_eq_factorial]
  · have hm0 : n - k = 0 := by omega
    rw [Qpoly_comp_eq_prod, hm0]
    simp

/-- Degree-`(n - k)` magic-basis coordinates of $Q_{k,n}((n-k)x)$ equal $\gamma_s$ for all
`s ≤ n - k`. -/
theorem Qpoly_critical_magicCoeff (k n : ℕ) {s : ℕ} (hs : s ≤ n - k) :
    ((Qpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).magicCoeff (n - k) s =
      gammaCoeff k n s :=
  Polynomial.magicCoeff_eq_of_eq_sum (gammaCoeff k n) (Qpoly_critical_eq_sum_gamma k n) hs

/-! ### 3. Expansion of $S_{k,n}((n-k)x)$, Signed Stirling Identity, and $A(x) B(x)$ Criterion -/

/-- Boundary vanishing `Bpoly 0 n = 0` at rank `k = 0`. -/
theorem Bpoly_zero_eq_zero (n : ℕ) : Bpoly 0 n = 0 := by
  rw [Bpoly_def, Finset.range_zero, Finset.sum_empty]

/-- Degree bound `(Bpoly k n).natDegree ≤ k - 1` for all `k, n : ℕ`. -/
theorem Bpoly_natDegree_le (k n : ℕ) : (Bpoly k n).natDegree ≤ k - 1 := by
  rw [Bpoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have h1 : (C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
      (1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ k - 1 - j := by
    refine (natDegree_C_mul_le _ _).trans ?_
    have hp : ((1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ (k - 1 - j) * 1 :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left (k - 1 - j) natDegree_one_sub_X_le)
    rwa [Nat.mul_one] at hp
  have h2 : (∏ i ∈ Finset.range j,
      (C ((j - i : ℕ) : ℝ) +
        C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).natDegree ≤ j := by
    have hp := natDegree_prod_le_card (Finset.range j)
      (fun i ↦ C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)
      (fun _ _ ↦ natDegree_linear_le _ _)
    rwa [Finset.card_range] at hp
  exact (natDegree_mul_le.trans (Nat.add_le_add h1 h2)).trans (by omega)

/-- Expansion of $S_{k,n}((n-k)x)$ in the degree-`(k - 1)` magic basis with coefficients
`[x^r] B(x)` for `1 ≤ k`. -/
theorem Spoly_critical_eq_sum_Bpoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Spoly k n).comp (C ((n - k : ℕ) : ℝ) * X) =
      ∑ r ∈ Finset.range k,
        C ((Bpoly k n).coeff r) * Polynomial.magicBasis ℝ (k - 1) r := by
  have hrange : Finset.range k = Finset.range (k - 1 + 1) :=
    congrArg Finset.range (by omega)
  rw [hrange, ← magicHomog_def (k - 1) (Bpoly k n), Bpoly_def, Spoly_def, sum_comp, magicHomog_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k - 1 := by
    rw [Finset.mem_range] at hj
    omega
  rw [mul_comp, C_comp, prod_comp, mul_assoc, magicHomog_C_mul]
  congr 1
  have hdeg1 : ((1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ k - 1 - j := by
    have hp : ((1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ (k - 1 - j) * 1 :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left (k - 1 - j) natDegree_one_sub_X_le)
    rwa [Nat.mul_one] at hp
  set F : ℕ → ℝ[X] := fun i ↦
    C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X
  have hdeg2 : (∏ i ∈ Finset.range j, F i).natDegree ≤ j := by
    have hp := natDegree_prod_le_card (Finset.range j) F (fun _ _ ↦ natDegree_linear_le _ _)
    rwa [Finset.card_range] at hp
  have hmul := (magicHomog_mul hdeg1 hdeg2).symm
  rw [show k - 1 - j + j = k - 1 by omega] at hmul
  rw [hmul, magicHomog_pow_one natDegree_one_sub_X_le, magicHomog_one_one_sub_X, one_pow, one_mul]
  have hhom : magicHomog j (∏ i ∈ Finset.range j, F i) =
      ∏ i ∈ Finset.range j, magicHomog 1 (F i) := by
    have hp := magicHomog_prod_one (Finset.range j) F (fun _ _ ↦ natDegree_linear_le _ _)
    rwa [Finset.card_range] at hp
  rw [hhom]
  have href := (Finset.prod_range_reflect
    (fun i ↦ (X + C ((i + 1 : ℕ) : ℝ)).comp (C ((n - k : ℕ) : ℝ) * X)) j).symm
  rw [href]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hij : i < j := Finset.mem_range.mp hi
  have hidx : j - 1 - i + 1 = j - i := by omega
  have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij.le
  rw [hidx, add_comp, X_comp, C_comp]
  dsimp only [F]
  rw [magicHomog_one_linear, hcast, map_sub, map_add, map_sub]
  ring

/-- Degree-`(k - 1)` magic-basis coordinates of $S_{k,n}((n-k)x)$ equal `(Bpoly k n).coeff r` for
`1 ≤ k` and `r ≤ k - 1`. -/
theorem Spoly_critical_magicCoeff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {r : ℕ} (hr : r ≤ k - 1) :
    ((Spoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).magicCoeff (k - 1) r =
      (Bpoly k n).coeff r := by
  have heq :
      (Spoly k n).comp (C ((n - k : ℕ) : ℝ) * X) =
        ∑ s ∈ Finset.range (k - 1 + 1),
          C ((Bpoly k n).coeff s) * Polynomial.magicBasis ℝ (k - 1) s := by
    rw [show k - 1 + 1 = k by omega]
    exact Spoly_critical_eq_sum_Bpoly hk n
  exact Polynomial.magicCoeff_eq_of_eq_sum (fun s ↦ (Bpoly k n).coeff s) heq hr

/-- For `1 ≤ k`, `k < n`, and `r ≤ k - 1`, `alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r` equals
`(Bpoly k n).coeff r`. -/
theorem alphaCoeff_critical_eq_Bpoly_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {r : ℕ}
    (hr : r ≤ k - 1) :
    alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r = (Bpoly k n).coeff r := by
  rw [alphaCoeff_nat hkn, Spoly_critical_magicCoeff hk n hr]

/-- Equivalence of the truncated (`min(i, r)`) and full (`i`) signed-Stirling summation formulas
for $\alpha_r$. -/
theorem alphaFormula_eq_alphaFormulaFull (k : ℕ) (n σ : ℝ) (r : ℕ) :
    alphaFormula k n σ r = alphaFormulaFull k n σ r := by
  rw [alphaFormula_def, alphaFormulaFull_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc
    ∑ t ∈ Finset.range (min i r + 1),
        (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
          ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
      = ∑ t ∈ Finset.range (min i r + 1),
          if t ≤ r then
            (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
              ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
          else 0 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htr : t ≤ r := by
            rw [Finset.mem_range] at ht
            omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]
    _ = ∑ t ∈ Finset.range (i + 1),
          if t ≤ r then
            (i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t) *
              ((-1 : ℝ) ^ (r - t) * ((k - 1 - t).choose (r - t) : ℝ))
          else 0 := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot ↦ ?_
          rw [Finset.mem_range] at ht hnot
          exact ite_eq_right_iff.mpr fun htr ↦ absurd (by omega : t < min i r + 1) hnot

private lemma prod_sub_homog_eq_sum_signedStirlingFirst (Y Z : ℝ[X]) (j : ℕ) :
    ∏ l ∈ Finset.range j, (Z - C (l : ℝ) * Y) =
      ∑ i ∈ Finset.range (j + 1),
        C (Nat.signedStirlingFirst j i : ℝ) * Y ^ (j - i) * Z ^ i := by
  induction j with
  | zero =>
    rw [Finset.prod_range_zero, Finset.sum_range_one, Nat.signedStirlingFirst_zero_zero,
      Int.cast_one, map_one, tsub_zero, pow_zero, pow_zero, mul_one, mul_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, sub_eq_add_neg, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hshift1 :
        ∑ i ∈ Finset.range (j + 1),
            C (Nat.signedStirlingFirst j i : ℝ) * Y ^ (j - i) * Z ^ i * Z =
          ∑ i ∈ Finset.range (j + 2),
            C (if i = 0 then (0 : ℝ) else (Nat.signedStirlingFirst j (i - 1) : ℝ)) *
              Y ^ (j + 1 - i) * Z ^ i := by
      conv_rhs => rw [Finset.sum_range_succ' _ (j + 1)]
      simp only [↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_sub_cancel, Nat.add_sub_add_right,
        pow_succ]
      ring
    have hshift2 :
        ∑ i ∈ Finset.range (j + 1),
            C (Nat.signedStirlingFirst j i : ℝ) * Y ^ (j - i) * Z ^ i * -(C (j : ℝ) * Y) =
          ∑ i ∈ Finset.range (j + 2),
            C (-(j : ℝ) * (Nat.signedStirlingFirst j i : ℝ)) *
              Y ^ (j + 1 - i) * Z ^ i := by
      rw [Finset.sum_range_succ (n := j + 1), Nat.signedStirlingFirst_eq_zero_of_lt (lt_add_one j),
        Int.cast_zero, mul_zero, map_zero, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : j + 1 - i = j - i + 1 := by omega
      rw [hsub, pow_succ, map_mul, map_neg]
      ring
    rw [hshift1, hshift2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← add_mul, ← map_add]
    congr 3
    cases i with
    | zero =>
      simp only [↓reduceIte, zero_add]
      cases j with
      | zero =>
        rw [Nat.signedStirlingFirst_succ_zero, Nat.cast_zero, Int.cast_zero]
        ring
      | succ m =>
        rw [Nat.signedStirlingFirst_succ_zero, Nat.signedStirlingFirst_succ_zero, Int.cast_zero]
        ring
    | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_sub_cancel,
        Nat.signedStirlingFirst_succ_succ]
      push_cast
      ring

private lemma coeff_one_sub_X_pow (m s : ℕ) :
    ((1 - X : ℝ[X]) ^ m).coeff s = (-1 : ℝ) ^ s * (m.choose s : ℝ) := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero => simp
    | succ s => simp [Nat.choose_zero_succ, coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, ih s]
    cases s with
    | zero => simp
    | succ s =>
      rw [coeff_mul_X, ih s, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- Signed-Stirling and binomial-coefficient derivation of
`alphaFormulaFull k (n : ℝ) ((n - k : ℕ) : ℝ) r = (Bpoly k n).coeff r` for `k < n`. -/
theorem alphaFormulaFull_critical_eq_Bpoly_coeff {k n : ℕ} (hkn : k < n) (r : ℕ) :
    alphaFormulaFull k (n : ℝ) ((n - k : ℕ) : ℝ) r = (Bpoly k n).coeff r := by
  rw [alphaFormulaFull_def, Bpoly_def, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have harg : (n : ℝ) - (k : ℝ) - 1 + (j : ℝ) = (((n - k - 1 + j : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hkn.le, Nat.cast_one]
  rw [harg, Ring.choose_natCast, mul_assoc (C _), coeff_C_mul]
  congr 1
  set σ : ℝ := ((n - k : ℕ) : ℝ)
  set Y : ℝ[X] := 1 - X
  set Z : ℝ[X] := C σ * X + C (j : ℝ) * Y
  have hprod :
      ∏ i ∈ Finset.range j,
          (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + σ) * X) =
        ∏ i ∈ Finset.range j, (Z - C (i : ℝ) * Y) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi
    have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij.le
    dsimp only [Y, Z]
    rw [hcast, map_sub, map_add, map_sub]
    ring
  rw [hprod, prod_sub_homog_eq_sum_signedStirlingFirst, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowY : Y ^ (k - 1 - j) * (C (Nat.signedStirlingFirst j i : ℝ) * Y ^ (j - i) * Z ^ i) =
      C (Nat.signedStirlingFirst j i : ℝ) * (Y ^ (k - 1 - i) * Z ^ i) := by
    have hsub : k - 1 - j + (j - i) = k - 1 - i := by omega
    calc
      Y ^ (k - 1 - j) * (C (Nat.signedStirlingFirst j i : ℝ) * Y ^ (j - i) * Z ^ i)
        = C (Nat.signedStirlingFirst j i : ℝ) * (Y ^ (k - 1 - j) * Y ^ (j - i)) * Z ^ i := by ring
      _ = C (Nat.signedStirlingFirst j i : ℝ) * (Y ^ (k - 1 - i) * Z ^ i) := by
        rw [← pow_add, hsub, mul_assoc]
  rw [hpowY, coeff_C_mul]
  congr 1
  have hZpow : Z ^ i =
      ∑ t ∈ Finset.range (i + 1),
        C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * X ^ t * Y ^ (i - t) := by
    dsimp only [Z]
    rw [(Commute.all (C σ * X) (C (j : ℝ) * Y)).add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, map_mul, map_mul]
    ring
  rw [hZpow, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hti : t ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hterm :
      Y ^ (k - 1 - i) * (C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * X ^ t * Y ^ (i - t)) =
        C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * (X ^ t * Y ^ (k - 1 - t)) := by
    have hsub : k - 1 - i + (i - t) = k - 1 - t := by omega
    calc
      Y ^ (k - 1 - i) * (C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * X ^ t * Y ^ (i - t))
        = C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * X ^ t *
            (Y ^ (k - 1 - i) * Y ^ (i - t)) := by ring
      _ = C ((i.choose t : ℝ) * σ ^ t * (j : ℝ) ^ (i - t)) * (X ^ t * Y ^ (k - 1 - t)) := by
        rw [← pow_add, hsub, mul_assoc]
  rw [hterm, coeff_C_mul, coeff_X_pow_mul']
  dsimp only [Y]
  by_cases htr : t ≤ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htr h), ite_eq_left_iff.mpr (fun h ↦ absurd htr h),
      coeff_one_sub_X_pow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htr), ite_eq_right_iff.mpr (fun h ↦ absurd h htr),
      mul_zero]

/-- Truncated signed-Stirling formula `alphaFormula` at critical dilation `σ = n - k` equals
`(Bpoly k n).coeff r` for `k < n`. -/
theorem alphaFormula_critical_eq_Bpoly_coeff {k n : ℕ} (hkn : k < n) (r : ℕ) :
    alphaFormula k (n : ℝ) ((n - k : ℕ) : ℝ) r = (Bpoly k n).coeff r := by
  rw [alphaFormula_eq_alphaFormulaFull, alphaFormulaFull_critical_eq_Bpoly_coeff hkn]

private lemma Qpoly_critical_magicCoeff_all (k n a : ℕ) :
    ((Qpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).magicCoeff (n - k) a = (Apoly k n).coeff a := by
  by_cases ha : a ≤ n - k
  · rw [Qpoly_critical_magicCoeff k n ha, gammaCoeff_def]
  · have hgt : n - k < a := Nat.lt_of_not_ge ha
    rw [Polynomial.magicCoeff_of_gt hgt,
      coeff_eq_zero_of_natDegree_lt ((Apoly_natDegree_le_sub k n).trans_lt hgt)]

private lemma Spoly_critical_magicCoeff_all {k : ℕ} (hk : 1 ≤ k) (n b : ℕ) :
    ((Spoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).magicCoeff (k - 1) b = (Bpoly k n).coeff b := by
  by_cases hb : b ≤ k - 1
  · exact Spoly_critical_magicCoeff hk n hb
  · have hgt : k - 1 < b := Nat.lt_of_not_ge hb
    rw [Polynomial.magicCoeff_of_gt hgt,
      coeff_eq_zero_of_natDegree_lt ((Bpoly_natDegree_le k n).trans_lt hgt)]

/-- Discrete convolution identity for the degree-`(n - 1)` magic-basis coordinates of
$D_{k,n}((n-k)x)$ in terms of the product $A(x) B(x)$. -/
theorem Dpoly_critical_magicCoeff_eq_mul_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {u : ℕ}
    (hu : u ≤ n - 1) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).magicCoeff (n - 1) u =
      (((n - 1).choose (k - 1) : ℝ)⁻¹) * (Apoly k n * Bpoly k n).coeff u := by
  rw [Dpoly_comp_magicCoeff_eq_antidiagonal hk hkn ((n - k : ℕ) : ℝ) hu, coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Qpoly_critical_magicCoeff_all, Spoly_critical_magicCoeff_all hk]

/-- Exact degree `n - 1` of the critical dilate `(Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)` for
`1 ≤ k < n`. -/
theorem Dpoly_critical_natDegree {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).natDegree = n - 1 := by
  have hσ : (((n - k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : (C ((n - k : ℕ) : ℝ) * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hσ, natDegree_X]
  rw [natDegree_comp, natDegree_Dpoly hk hkn, hlin, mul_one]

/-- Magic-positivity criterion at the critical dilate `n - k`: $D_{k,n}((n-k)x)$ is magic positive
if and only if every coefficient `[x^u](A(x) B(x))` (`u ≤ n - 1`) is nonnegative. -/
theorem Dpoly_critical_isMagicPositive_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive ↔
      ∀ u ≤ n - 1, 0 ≤ (Apoly k n * Bpoly k n).coeff u := by
  rw [Polynomial.isMagicPositive_iff, Dpoly_critical_natDegree hk hkn]
  have hc : 0 < (((n - 1).choose (k - 1) : ℝ)⁻¹) := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hmul := h u hu
    rw [Dpoly_critical_magicCoeff_eq_mul_coeff hk hkn hu] at hmul
    exact nonneg_of_mul_nonneg_right hmul hc
  · rw [Dpoly_critical_magicCoeff_eq_mul_coeff hk hkn hu]
    exact mul_nonneg hc.le (h u hu)

/-- Matroid-level magic-positivity criterion at the critical dilate `n - k`: for `1 ≤ k < n`, the
`(n - k)`-th dilate of `minimalMatroid k n` is magic positive if and only if every coefficient
`[x^u](A(x) B(x))` (`u ≤ n - 1`) is nonnegative. -/
theorem minimalMatroid_critical_isDilateMagicPositive_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsDilateMagicPositive (n - k) ↔
      ∀ u ≤ n - 1, 0 ≤ (Apoly k n * Bpoly k n).coeff u :=
  (minimalMatroid_isDilateMagicPositive_iff_Dpoly hk hkn (n - k)).trans
    (Dpoly_critical_isMagicPositive_iff hk hkn)

/-! ### 4. Positivity and Boundary Vanishing of $\gamma_s$ -/

private lemma coeff_prod_one_add_nonneg_and_pos {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    (∀ r : ℕ, 0 ≤ (∏ i ∈ s, (1 + C (a i) * X)).coeff r) ∧
      (∀ r ≤ s.card, 0 < (∏ i ∈ s, (1 + C (a i) * X)).coeff r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
    · rw [Finset.prod_empty, coeff_one]
      split_ifs <;> norm_num
    · have hr0 : r = 0 := by
        rw [Finset.card_empty] at hr
        omega
      subst hr0
      simp
  | insert x s hx ih =>
    obtain ⟨ih_nonneg, ih_pos⟩ := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hax : 0 < a x := ha x (Finset.mem_insert_self x s)
    set P : ℝ[X] := ∏ i ∈ s, (1 + C (a i) * X)
    have hexpand : (1 + C (a x) * X) * P = P + C (a x) * (X * P) := by ring
    refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
    · rw [Finset.prod_insert hx, hexpand, coeff_add, coeff_C_mul]
      cases r with
      | zero =>
        rw [coeff_X_mul_zero, mul_zero, add_zero]
        exact ih_nonneg 0
      | succ r =>
        rw [coeff_X_mul]
        exact add_nonneg (ih_nonneg (r + 1)) (mul_nonneg hax.le (ih_nonneg r))
    · rw [Finset.card_insert_of_notMem hx] at hr
      rw [Finset.prod_insert hx, hexpand, coeff_add, coeff_C_mul]
      cases r with
      | zero =>
        rw [coeff_X_mul_zero, mul_zero, add_zero]
        exact ih_pos 0 (Nat.zero_le _)
      | succ r =>
        rw [coeff_X_mul]
        exact add_pos_of_nonneg_of_pos (ih_nonneg (r + 1))
          (mul_pos hax (ih_pos r (by omega)))

/-- For every `k < n` and `s ≤ n - k - 1`, the coefficient $\gamma_s$ of $A(x)$ is strictly
positive. -/
theorem gammaCoeff_pos_of_lt {k n s : ℕ} (hkn : k < n) (hs : s ≤ n - k - 1) :
    0 < gammaCoeff k n s := by
  rw [gammaCoeff_def, Apoly_eq_prod_Icc_sub_one hkn]
  have hcard : s ≤ (Finset.Icc 1 (n - k - 1)).card := by
    rw [Nat.card_Icc]
    omega
  refine (coeff_prod_one_add_nonneg_and_pos (Finset.Icc 1 (n - k - 1))
    (fun p ↦ ((n - k : ℝ) / (p : ℝ)) - 1) ?_).2 s hcard
  intro p hp
  rw [Finset.mem_Icc] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hplt : (p : ℝ) < (n : ℝ) - (k : ℝ) := by
    rw [← Nat.cast_sub hkn.le]
    exact Nat.cast_lt.mpr (by omega)
  have hdiv : 1 < ((n - k : ℝ) / (p : ℝ)) := (one_lt_div hp_pos).mpr hplt
  linarith

/-- For every `k < n`, the top index `s = n - k` has `gammaCoeff k n (n - k) = 0` because the
`p = n - k` factor of `Apoly k n` is constant `1`. -/
theorem gammaCoeff_top_eq_zero {k n : ℕ} (hkn : k < n) :
    gammaCoeff k n (n - k) = 0 := by
  rw [gammaCoeff_def]
  exact coeff_eq_zero_of_natDegree_lt ((Apoly_natDegree_le k n).trans_lt (by omega))

/-- Every coefficient `gammaCoeff k n s` (`k, n, s : ℕ`) is nonnegative. -/
theorem gammaCoeff_nonneg (k n s : ℕ) : 0 ≤ gammaCoeff k n s := by
  by_cases hkn : k < n
  · rw [gammaCoeff_def, Apoly_eq_prod_Icc_sub_one hkn]
    refine (coeff_prod_one_add_nonneg_and_pos (Finset.Icc 1 (n - k - 1))
      (fun p ↦ ((n - k : ℝ) / (p : ℝ)) - 1) ?_).1 s
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hplt : (p : ℝ) < (n : ℝ) - (k : ℝ) := by
      rw [← Nat.cast_sub hkn.le]
      exact Nat.cast_lt.mpr (by omega)
    have hdiv : 1 < ((n - k : ℝ) / (p : ℝ)) := (one_lt_div hp_pos).mpr hplt
    linarith
  · have h0 : n - k = 0 := by omega
    rw [gammaCoeff_def, Apoly_def, h0]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, coeff_one]
    split_ifs <;> norm_num

/-- Repaired eventual positivity of $\gamma_s$: for every `k : ℕ`, there exists `N > k` such that
for all `n ≥ N` and `0 ≤ s ≤ n - k - 1`, `0 < gammaCoeff k n s`. -/
theorem gammaCoeff_eventually_pos (k : ℕ) :
    ∃ N : ℕ, k < N ∧ ∀ n, N ≤ n → ∀ s ≤ n - k - 1, 0 < gammaCoeff k n s :=
  ⟨k + 1, lt_add_one k, fun _ hn _ hs ↦ gammaCoeff_pos_of_lt hn hs⟩

/-- Filter formulation of eventual strict positivity of `gammaCoeff k n s` for `s ≤ n - k - 1`. -/
theorem gammaCoeff_eventually_atTop_pos (k : ℕ) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ s ≤ n - k - 1, 0 < gammaCoeff k n s :=
  Filter.eventually_atTop.mpr ⟨k + 1, fun _ hn _ hs ↦ gammaCoeff_pos_of_lt hn hs⟩

/-- Concrete disproof of the literal upper-endpoint inequality $\gamma_s > 0$ at $s = n - k$: for
every `k < n`, `gammaCoeff k n (n - k) = 0`, and in particular at rank `k = 1` there is no
threshold `N` above which `gammaCoeff 1 n s > 0` holds for all `s ≤ n - 1`. -/
theorem gammaCoeff_source_formula_counterexample :
    (∀ k n : ℕ, k < n → gammaCoeff k n (n - k) = 0) ∧
      ¬ (∃ N : ℕ, ∀ n, N ≤ n → ∀ s ≤ n - 1, 0 < gammaCoeff 1 n s) := by
  refine ⟨fun k n hkn ↦ gammaCoeff_top_eq_zero hkn, ?_⟩
  rintro ⟨N, hN⟩
  set n : ℕ := max N 2
  have h1n : 1 < n := lt_of_lt_of_le (by omega : 1 < 2) (le_max_right N 2)
  have hpos : 0 < gammaCoeff 1 n (n - 1) := hN n (le_max_left N 2) (n - 1) le_rfl
  rw [gammaCoeff_top_eq_zero h1n] at hpos
  exact lt_irrefl 0 hpos

/-! ### 5. Unsigned-Stirling Asymptotics and Eventual Positivity of $\alpha_r$ -/

private lemma ascPochhammer_succ_eq_X_mul_prod (j : ℕ) :
    ascPochhammer ℝ (j + 1) = X * ∏ m ∈ Finset.range j, (X + C ((m + 1 : ℕ) : ℝ)) := by
  induction j with
  | zero =>
    rw [Finset.prod_range_zero, mul_one, ascPochhammer_one]
  | succ j ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, mul_assoc]
    simp [Nat.cast_add]

private lemma coeff_comp_C_mul_X (P : ℝ[X]) (s : ℝ) (r : ℕ) :
    (P.comp (C s * X)).coeff r = P.coeff r * s ^ r := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, coeff_add, ihp, ihq, add_mul]
  | monomial d a =>
    rw [monomial_comp, mul_pow, ← map_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases hdr : d = r
    · subst hdr
      simp
    · have hne : r ≠ d := Ne.symm hdr
      simp [hne]

/-- Unsigned Stirling identity for the dilated rising-factorial product
$\prod_{m=1}^{j} (m + s X) = \sum_{r=0}^{j} \genfrac{[}{]}{0pt}{}{j+1}{r+1} s^r X^r$. -/
theorem coeff_prod_linear_eq_stirlingFirst_mul_pow (j r : ℕ) (s : ℝ) :
    (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C s * X)).coeff r =
      (Nat.stirlingFirst (j + 1) (r + 1) : ℝ) * s ^ r := by
  have hcomp :
      ∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C s * X) =
        (∏ m ∈ Finset.range j, (X + C ((m + 1 : ℕ) : ℝ))).comp (C s * X) := by
    rw [prod_comp]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [add_comp, X_comp, C_comp, add_comm]
  have hbase :
      (∏ m ∈ Finset.range j, (X + C ((m + 1 : ℕ) : ℝ))).coeff r =
        (Nat.stirlingFirst (j + 1) (r + 1) : ℝ) := by
    have hX := congrArg (fun P : ℝ[X] ↦ P.coeff (r + 1)) (ascPochhammer_succ_eq_X_mul_prod j)
    rw [coeff_ascPochhammer, coeff_X_mul] at hX
    exact hX.symm
  rw [hcomp, coeff_comp_C_mul_X, hbase]

private lemma coeff_prod_linear_sandwich {j : ℕ} {L U : ℝ} (b : ℕ → ℝ) (hL : 0 ≤ L)
    (hbL : ∀ m < j, L ≤ b m) (hbU : ∀ m < j, b m ≤ U) :
    ∀ r : ℕ,
      0 ≤ (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C L * X)).coeff r ∧
        (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C L * X)).coeff r ≤
          (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C (b m) * X)).coeff r ∧
        (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C (b m) * X)).coeff r ≤
          (∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C U * X)).coeff r := by
  induction j with
  | zero =>
    intro r
    simp only [Finset.prod_range_zero, coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    have ih' := ih (fun m hm ↦ hbL m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hbU m (Nat.lt_succ_of_lt hm))
    intro r
    set PL := ∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C L * X)
    set PB := ∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C (b m) * X)
    set PU := ∏ m ∈ Finset.range j, (C ((m + 1 : ℕ) : ℝ) + C U * X)
    have ha_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
    have hbjL : L ≤ b j := hbL j (lt_add_one j)
    have hbjU : b j ≤ U := hbU j (lt_add_one j)
    have hbj_nn : 0 ≤ b j := hL.trans hbjL
    have hU_nn : 0 ≤ U := hbj_nn.trans hbjU
    have hexp (c : ℝ) (P : ℝ[X]) :
        P * (C ((j + 1 : ℕ) : ℝ) + C c * X) = C ((j + 1 : ℕ) : ℝ) * P + C c * (X * P) := by ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      hexp L PL, hexp (b j) PB, hexp U PU]
    cases r with
    | zero =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
      obtain ⟨h0, h1, h2⟩ := ih' 0
      exact ⟨mul_nonneg ha_nn h0, mul_le_mul_of_nonneg_left h1 ha_nn,
        mul_le_mul_of_nonneg_left h2 ha_nn⟩
    | succ r =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul]
      obtain ⟨h0_s, h1_s, h2_s⟩ := ih' (r + 1)
      obtain ⟨h0_r, h1_r, h2_r⟩ := ih' r
      have hPB_r_nn : 0 ≤ PB.coeff r := h0_r.trans h1_r
      refine ⟨add_nonneg (mul_nonneg ha_nn h0_s) (mul_nonneg hL h0_r),
        add_le_add (mul_le_mul_of_nonneg_left h1_s ha_nn)
          (mul_le_mul hbjL h1_r h0_r hbj_nn),
        add_le_add (mul_le_mul_of_nonneg_left h2_s ha_nn)
          (mul_le_mul hbjU h2_r hPB_r_nn hU_nn)⟩

private lemma prod_Bpoly_reindexed (k n j : ℕ) :
    ∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X) =
      ∏ m ∈ Finset.range j,
        (C ((m + 1 : ℕ) : ℝ) + C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X) := by
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmj : m < j := Finset.mem_range.mp hm
  have h1 : j - (j - 1 - m) = m + 1 := by omega
  have h2 : ((j - 1 - m : ℕ) : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ) =
      ((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    have hsub : ((j - 1 - m : ℕ) : ℝ) = (j : ℝ) - 1 - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ j - 1), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [hsub]
    push_cast
    ring
  rw [h1, h2]

private lemma choose_mul_factorial_ge_pow (m d : ℕ) :
    ((m - d : ℕ) : ℝ) ^ d ≤ (m.choose d : ℝ) * (d.factorial : ℝ) := by
  have hnat : (m - d) ^ d ≤ m.descFactorial d := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      (m - d) ^ d = ∏ _i ∈ Finset.range d, (m - d) := by simp
      _ ≤ ∏ i ∈ Finset.range d, (m - i) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        omega
  have heq : m.choose d * d.factorial = m.descFactorial d := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  exact_mod_cast hnat.trans_eq heq.symm

private lemma choose_mul_factorial_le_pow (m d : ℕ) :
    (m.choose d : ℝ) * (d.factorial : ℝ) ≤ (m : ℝ) ^ d := by
  have hnat : m.choose d * d.factorial ≤ m ^ d := by
    calc
      m.choose d * d.factorial = d.factorial * m.choose d := Nat.mul_comm _ _
      _ = m.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose m d).symm
      _ ≤ m ^ d := Nat.descFactorial_le_pow m d
  exact_mod_cast hnat

private lemma stirlingFirst_le_factorial (m r : ℕ) :
    Nat.stirlingFirst m r ≤ m.factorial := by
  by_cases hrm : r ≤ m
  · rw [← Nat.sum_stirlingFirst m]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma stirlingFirst_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [Nat.stirlingFirst_self]
      exact zero_lt_one
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.stirlingFirst_succ_succ]
      rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hm
      · subst h0
        have h1 : 0 < Nat.stirlingFirst n 1 := ih (le_refl 1) (by omega)
        have hn1 : 1 ≤ n := by omega
        exact Nat.lt_of_lt_of_le (Nat.mul_pos hn1 h1) (Nat.le_add_right _ _)
      · have hm_pos : 0 < Nat.stirlingFirst n m := ih hm (by omega)
        exact Nat.lt_of_lt_of_le hm_pos (Nat.le_add_left _ _)

private lemma choose_le_two_pow (m s : ℕ) : m.choose s ≤ 2 ^ m := by
  by_cases hsm : s ≤ m
  · rw [← Nat.sum_range_choose m]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma Bpoly_inner_sandwich {k n j : ℕ} (hj : j < k) (hn : 2 * k ≤ n) (r : ℕ) :
    0 ≤ (∏ m ∈ Finset.range j,
        (C ((m + 1 : ℕ) : ℝ) + C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff r ∧
      (Nat.stirlingFirst (j + 1) (r + 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ r ≤
        (∏ m ∈ Finset.range j,
          (C ((m + 1 : ℕ) : ℝ) + C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff r ∧
      (∏ m ∈ Finset.range j,
        (C ((m + 1 : ℕ) : ℝ) + C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff r ≤
        (Nat.stirlingFirst (j + 1) (r + 1) : ℝ) * (n : ℝ) ^ r := by
  have hsnd := (coeff_prod_linear_sandwich (j := j) (L := ((n - 2 * k : ℕ) : ℝ))
    (U := (n : ℝ)) (fun m ↦ ((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) (by positivity)
    (fun m hm ↦ by
      have hsub : n - 2 * k ≤ n - k - (m + 1) := by omega
      calc ((n - 2 * k : ℕ) : ℝ)
        _ ≤ ((n - k - (m + 1) : ℕ) : ℝ) := by exact_mod_cast hsub
        _ = ((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := Nat.cast_sub (by omega))
    (fun m _ ↦ by
      have hle : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
      have hmpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      linarith)) r
  obtain ⟨h0, h1, h2⟩ := hsnd
  have h1' := h1
  have h2' := h2
  rw [coeff_prod_linear_eq_stirlingFirst_mul_pow] at h1' h2'
  exact ⟨h0.trans h1, h1', h2'⟩

private lemma Bpoly_subdominant_abs_le {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k - 1)
    (hn : 2 * k ≤ n) :
    |∑ j ∈ Finset.range (k - 1),
        (C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) * (1 - X) ^ (k - 1 - j) *
          ∏ i ∈ Finset.range j,
            (C ((j - i : ℕ) : ℝ) +
              C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).coeff r| ≤
      (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r) := by
  set term : ℕ → ℝ := fun j ↦
    (C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) * (1 - X) ^ (k - 1 - j) *
      ∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).coeff r
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hterm_bound : ∀ j ∈ Finset.range (k - 1),
      |term j| ≤ (k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r) := by
    intro j hj
    have hjk : j ≤ k - 2 := by
      rw [Finset.mem_range] at hj
      omega
    dsimp only [term]
    rw [mul_assoc, coeff_C_mul, abs_mul]
    have hcj_nn : 0 ≤ ((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹ := by positivity
    have hcj_le : |((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹| ≤
        (n : ℝ) ^ (k - 2) := by
      rw [abs_of_nonneg hcj_nn]
      have h1 := choose_mul_factorial_le_pow (n - k - 1 + j) j
      have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have h2 : ((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹ ≤
          ((n - k - 1 + j : ℕ) : ℝ) ^ j := by
        calc
          ((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹
            ≤ ((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (inv_le_one_of_one_le₀ hfac1).trans hfac1
          _ ≤ ((n - k - 1 + j : ℕ) : ℝ) ^ j := h1
      have h3 : ((n - k - 1 + j : ℕ) : ℝ) ^ j ≤ (n : ℝ) ^ j := by
        have hsub : n - k - 1 + j ≤ n := by omega
        exact_mod_cast Nat.pow_le_pow_left hsub j
      exact (h2.trans h3).trans (pow_le_pow_right₀ hn1 hjk)
    have hconv_le :
        |((1 - X) ^ (k - 1 - j) *
          ∏ i ∈ Finset.range j,
            (C ((j - i : ℕ) : ℝ) +
              C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).coeff r| ≤
          (k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ r := by
      rw [prod_Bpoly_reindexed, coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : ((Finset.antidiagonal r).card : ℝ) ≤ (k : ℝ) := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : r + 1 ≤ k)
      calc
        ∑ ab ∈ Finset.antidiagonal r,
            |((1 - X : ℝ[X]) ^ (k - 1 - j)).coeff ab.1 *
              (∏ m ∈ Finset.range j,
                (C ((m + 1 : ℕ) : ℝ) +
                  C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff ab.2|
          ≤ ∑ _ab ∈ Finset.antidiagonal r,
              ((2 : ℝ) ^ k * ((k.factorial : ℝ) * (n : ℝ) ^ r)) := by
            refine Finset.sum_le_sum fun ab hab ↦ ?_
            rw [Finset.mem_antidiagonal] at hab
            rw [abs_mul, coeff_one_sub_X_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
              one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hbin : (((k - 1 - j).choose ab.1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
              calc
                (((k - 1 - j).choose ab.1 : ℕ) : ℝ)
                  ≤ ((2 ^ (k - 1 - j) : ℕ) : ℝ) := by exact_mod_cast choose_le_two_pow _ _
                _ = (2 : ℝ) ^ (k - 1 - j) := by simp
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            obtain ⟨hP_nn, _, hU⟩ := Bpoly_inner_sandwich (k := k) (n := n) (j := j)
              (by omega) hn ab.2
            rw [abs_of_nonneg hP_nn]
            have hP_le : (∏ m ∈ Finset.range j,
                (C ((m + 1 : ℕ) : ℝ) +
                  C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff ab.2 ≤
                (k.factorial : ℝ) * (n : ℝ) ^ r := by
              have hst : (Nat.stirlingFirst (j + 1) (ab.2 + 1) : ℝ) ≤ (k.factorial : ℝ) := by
                have h1 := stirlingFirst_le_factorial (j + 1) (ab.2 + 1)
                have h2 : (j + 1).factorial ≤ k.factorial := Nat.factorial_le (by omega)
                exact_mod_cast h1.trans h2
              exact hU.trans (mul_le_mul hst (pow_le_pow_right₀ hn1 (by omega : ab.2 ≤ r))
                (by positivity) (by positivity))
            exact mul_le_mul hbin hP_le hP_nn (by positivity)
        _ = ((Finset.antidiagonal r).card : ℝ) *
            ((2 : ℝ) ^ k * ((k.factorial : ℝ) * (n : ℝ) ^ r)) := by simp
        _ ≤ (k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ r := by
          have := mul_le_mul_of_nonneg_right hcard
            (by positivity : 0 ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * (n : ℝ) ^ r))
          linarith
    calc
      |((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹| *
          |((1 - X) ^ (k - 1 - j) *
            ∏ i ∈ Finset.range j,
              (C ((j - i : ℕ) : ℝ) +
                C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).coeff r|
        ≤ (n : ℝ) ^ (k - 2) * ((k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ r) :=
          mul_le_mul hcj_le hconv_le (abs_nonneg _) (by positivity)
      _ = (k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r) := by
        rw [pow_add]
        ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j ∈ Finset.range (k - 1), |term j|
      ≤ ∑ _j ∈ Finset.range (k - 1),
          ((k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r)) :=
        Finset.sum_le_sum hterm_bound
    _ = (((k - 1 : ℕ) : ℝ)) *
        ((k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r)) := by simp
    _ ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r) := by
      have hk1 : (((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have := mul_le_mul_of_nonneg_right hk1
        (by positivity :
          0 ≤ (k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (k - 2 + r))
      linarith

/-- Two-sided polynomial sandwich for `(Bpoly k n).coeff r` when `2 ≤ k`, `r ≤ k - 1`, and
`2 * k ≤ n`. -/
private lemma Bpoly_coeff_two_sided_bound {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k - 1)
    (hn : 2 * k ≤ n) :
    let lead : ℝ := (((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ)
    let err : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)
    lead * ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) - err * (n : ℝ) ^ (k - 2 + r) ≤
        (Bpoly k n).coeff r ∧
      (Bpoly k n).coeff r ≤
        lead * (n : ℝ) ^ (k - 1 + r) + err * (n : ℝ) ^ (k - 2 + r) := by
  intro lead err
  set term : ℕ → ℝ := fun j ↦
    (C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) * (1 - X) ^ (k - 1 - j) *
      ∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).coeff r
  have hrange : Finset.range k = Finset.range ((k - 1) + 1) :=
    congrArg Finset.range (by omega)
  have hsplit : (Bpoly k n).coeff r =
      (∑ j ∈ Finset.range (k - 1), term j) + term (k - 1) := by
    rw [Bpoly_def, finsetSum_coeff, hrange, Finset.sum_range_succ]
  set Ptop : ℝ := (∏ m ∈ Finset.range (k - 1),
    (C ((m + 1 : ℕ) : ℝ) + C (((n - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * X)).coeff r
  obtain ⟨hPtop_nn, hPlo, hPhi⟩ : 0 ≤ Ptop ∧
      (Nat.stirlingFirst ((k - 1) + 1) (r + 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ r ≤ Ptop ∧
      Ptop ≤ (Nat.stirlingFirst ((k - 1) + 1) (r + 1) : ℝ) * (n : ℝ) ^ r :=
    Bpoly_inner_sandwich (k := k) (n := n) (j := k - 1) (by omega) hn r
  rw [show (k - 1) + 1 = k by omega] at hPlo hPhi
  have htop_eq : term (k - 1) =
      (((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹) * Ptop := by
    dsimp only [term, Ptop]
    rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, prod_Bpoly_reindexed,
      show n - k - 1 + (k - 1) = n - 2 by omega]
  have htop_low : lead * ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) ≤ term (k - 1) := by
    rw [htop_eq]
    have hch : ((n - 2 * k : ℕ) : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹ ≤
        ((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹ := by
      have h1 := choose_mul_factorial_ge_pow (n - 2) (k - 1)
      have hsub_le : n - 2 * k ≤ n - 2 - (k - 1) := by omega
      have h2 : ((n - 2 * k : ℕ) : ℝ) ^ (k - 1) ≤ ((n - 2 - (k - 1) : ℕ) : ℝ) ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_left hsub_le (k - 1)
      have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
      calc
        ((n - 2 * k : ℕ) : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹
          ≤ (((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)) *
              (((k - 1).factorial : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)
        _ = ((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹ := by
          field_simp [hfac_pos.ne']
    have heq_lhs : lead * ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) =
        (((n - 2 * k : ℕ) : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹) *
          ((Nat.stirlingFirst k (r + 1) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ r) := by
      dsimp only [lead]
      rw [pow_add]
      ring
    rw [heq_lhs]
    exact mul_le_mul hch hPlo (by positivity) (by positivity)
  have htop_high : term (k - 1) ≤ lead * (n : ℝ) ^ (k - 1 + r) := by
    rw [htop_eq]
    have hch : ((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹ ≤
        (n : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹ := by
      have h1 := choose_mul_factorial_le_pow (n - 2) (k - 1)
      have h2 : ((n - 2 : ℕ) : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le n 2) (k - 1)
      have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
      calc
        ((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹
          = (((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)) *
              (((k - 1).factorial : ℝ) ^ 2)⁻¹ := by
            field_simp [hfac_pos.ne']
        _ ≤ (n : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    have heq_rhs : (((n : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)⁻¹) *
        ((Nat.stirlingFirst k (r + 1) : ℝ) * (n : ℝ) ^ r)) =
        lead * (n : ℝ) ^ (k - 1 + r) := by
      dsimp only [lead]
      rw [pow_add]
      ring
    rw [← heq_rhs]
    exact mul_le_mul hch hPhi hPtop_nn (by positivity)
  obtain ⟨herr_lo, herr_hi⟩ := abs_le.mp (Bpoly_subdominant_abs_le hk hr hn)
  rw [hsplit]
  constructor <;> linarith

private lemma Bpoly_one_eq_one (n : ℕ) : Bpoly 1 n = 1 := by
  rw [Bpoly_def, Finset.sum_range_one]
  simp

/-- Dominant unsigned-Stirling asymptotic limit for `[x^r] B(x)`: for fixed `1 ≤ k` and
`r ≤ k - 1`, `(Bpoly k n).coeff r / n ^ (k - 1 + r)` converges as `n → ∞` to
`(((k - 1).factorial : ℝ) ^ 2)⁻¹ * Nat.stirlingFirst k (r + 1)`. -/
theorem Bpoly_coeff_div_pow_tendsto {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) :
    Filter.Tendsto (fun n : ℕ ↦ (Bpoly k n).coeff r / (n : ℝ) ^ (k - 1 + r))
      Filter.atTop
      (nhds ((((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ))) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hr0 : r = 0 := by omega
    subst hr0
    have h10 : (1 : ℝ[X]).coeff 0 = 1 := by simp
    simp only [Bpoly_one_eq_one, h10, Nat.sub_self, zero_add, pow_zero, div_one,
      Nat.factorial_zero, Nat.cast_one, one_pow, inv_one, one_mul, Nat.stirlingFirst_self]
    exact tendsto_const_nhds
  · have hk2 : 2 ≤ k := by omega
    set lead : ℝ := (((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ)
    set err : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlo_lim : Filter.Tendsto
        (fun n : ℕ ↦ lead * (1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹) ^ (k - 1 + r) - err * (n : ℝ)⁻¹)
        Filter.atTop (nhds lead) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹)
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (hinv.const_mul (2 * (k : ℝ)))
      have h2 : Filter.Tendsto
          (fun n : ℕ ↦ lead * (1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹) ^ (k - 1 + r))
          Filter.atTop (nhds lead) := by
        simpa using (h1.pow (k - 1 + r)).const_mul lead
      simpa using h2.sub (hinv.const_mul err)
    have hhi_lim : Filter.Tendsto
        (fun n : ℕ ↦ lead + err * (n : ℝ)⁻¹) Filter.atTop (nhds lead) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul err)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨2 * k, fun n hn ↦ ?_⟩
      obtain ⟨hlo, _⟩ := Bpoly_coeff_two_sided_bound hk2 hr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hpow_pos : 0 < (n : ℝ) ^ (k - 1 + r) := pow_pos hn_pos _
      rw [le_div_iff₀ hpow_pos]
      have h1 : (1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹) ^ (k - 1 + r) * (n : ℝ) ^ (k - 1 + r) =
          ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) := by
        rw [← mul_pow]
        congr 1
        rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_two]
        field_simp [hn_pos.ne']
      have h2 : (n : ℝ)⁻¹ * (n : ℝ) ^ (k - 1 + r) = (n : ℝ) ^ (k - 2 + r) := by
        rw [show k - 1 + r = (k - 2 + r) + 1 by omega, pow_succ]
        field_simp [hn_pos.ne']
      calc
        (lead * (1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹) ^ (k - 1 + r) - err * (n : ℝ)⁻¹) *
            (n : ℝ) ^ (k - 1 + r)
          = lead * ((1 - (2 * (k : ℝ)) * (n : ℝ)⁻¹) ^ (k - 1 + r) * (n : ℝ) ^ (k - 1 + r)) -
              err * ((n : ℝ)⁻¹ * (n : ℝ) ^ (k - 1 + r)) := by ring
        _ = lead * ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) - err * (n : ℝ) ^ (k - 2 + r) := by
          rw [h1, h2]
        _ ≤ (Bpoly k n).coeff r := hlo
    · refine Filter.eventually_atTop.mpr ⟨2 * k, fun n hn ↦ ?_⟩
      obtain ⟨_, hhi⟩ := Bpoly_coeff_two_sided_bound hk2 hr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hpow_pos : 0 < (n : ℝ) ^ (k - 1 + r) := pow_pos hn_pos _
      rw [div_le_iff₀ hpow_pos]
      have h2 : (n : ℝ)⁻¹ * (n : ℝ) ^ (k - 1 + r) = (n : ℝ) ^ (k - 2 + r) := by
        rw [show k - 1 + r = (k - 2 + r) + 1 by omega, pow_succ]
        field_simp [hn_pos.ne']
      calc
        (Bpoly k n).coeff r
          ≤ lead * (n : ℝ) ^ (k - 1 + r) + err * (n : ℝ) ^ (k - 2 + r) := hhi
        _ = lead * (n : ℝ) ^ (k - 1 + r) + err * ((n : ℝ)⁻¹ * (n : ℝ) ^ (k - 1 + r)) := by
          rw [h2]
        _ = (lead + err * (n : ℝ)⁻¹) * (n : ℝ) ^ (k - 1 + r) := by ring

/-- Dominant unsigned-Stirling asymptotic limit for the magic-basis coordinate $\alpha_r$ at
critical dilation `n - k`. -/
theorem alphaCoeff_critical_div_pow_tendsto {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r / (n : ℝ) ^ (k - 1 + r))
      Filter.atTop
      (nhds ((((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ))) := by
  refine (Bpoly_coeff_div_pow_tendsto hk hr).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
  dsimp only
  rw [alphaCoeff_critical_eq_Bpoly_coeff hk hn hr]

/-- For fixed `1 ≤ k`, there exists `N > k` such that `(Bpoly k n).coeff r > 0` for all `n ≥ N`
and `0 ≤ r ≤ k - 1`. -/
theorem Bpoly_coeff_eventually_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, k < N ∧ ∀ n, N ≤ n → ∀ r ≤ k - 1, 0 < (Bpoly k n).coeff r := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨2, by omega, fun n _ r hr ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have h10 : (1 : ℝ[X]).coeff 0 = 1 := by simp
    rw [Bpoly_one_eq_one, h10]
    exact zero_lt_one
  · have hk2 : 2 ≤ k := by omega
    set c : ℝ := (((k - 1).factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k))⁻¹
    set err : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)
    have hc_pos : 0 < c := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (err / c)
    refine ⟨max (4 * k) M, by omega, fun n hn r hr ↦ ?_⟩
    have hn4k : 4 * k ≤ n := (le_max_left (4 * k) M).trans hn
    have hnM : M ≤ n := (le_max_right (4 * k) M).trans hn
    obtain ⟨hlo, _⟩ := Bpoly_coeff_two_sided_bound hk2 hr (by omega : 2 * k ≤ n)
    have hst_pos : (1 : ℝ) ≤ (Nat.stirlingFirst k (r + 1) : ℝ) := by
      exact_mod_cast stirlingFirst_pos (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ k)
    have hhalf : (n : ℝ) / 2 ≤ ((n - 2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_two]
      have h4 : ((4 * k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4k
      rw [Nat.cast_mul, Nat.cast_ofNat] at h4
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hpow_half : ((n : ℝ) / 2) ^ (k - 1 + r) ≤ ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) :=
      pow_le_pow_left₀ (by positivity) hhalf _
    have h2pow : (2 : ℝ) ^ (k - 1 + r) ≤ (2 : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlead_ge : c * (n : ℝ) ^ (k - 1 + r) ≤
        ((((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ)) *
          ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) := by
      calc
        c * (n : ℝ) ^ (k - 1 + r)
          = (((k - 1).factorial : ℝ) ^ 2)⁻¹ * 1 *
              ((n : ℝ) ^ (k - 1 + r) / (2 : ℝ) ^ (2 * k)) := by
            dsimp only [c]
            ring
        _ ≤ (((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ) *
              ((n : ℝ) ^ (k - 1 + r) / (2 : ℝ) ^ (k - 1 + r)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hst_pos (by positivity)) ?_
              (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
        _ = ((((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ)) *
              ((n : ℝ) / 2) ^ (k - 1 + r) := by rw [div_pow]
        _ ≤ ((((k - 1).factorial : ℝ) ^ 2)⁻¹ * (Nat.stirlingFirst k (r + 1) : ℝ)) *
              ((n - 2 * k : ℕ) : ℝ) ^ (k - 1 + r) :=
            mul_le_mul_of_nonneg_left hpow_half (by positivity)
    have hcn : err < c * (n : ℝ) := by
      have hlt : err / c < (n : ℝ) := hM.trans_le (by exact_mod_cast hnM)
      linarith [(div_lt_iff₀ hc_pos).mp hlt]
    have hstrict : err * (n : ℝ) ^ (k - 2 + r) < c * (n : ℝ) ^ (k - 1 + r) := by
      rw [show k - 1 + r = (k - 2 + r) + 1 by omega, pow_succ]
      calc
        err * (n : ℝ) ^ (k - 2 + r)
          < (c * (n : ℝ)) * (n : ℝ) ^ (k - 2 + r) :=
            mul_lt_mul_of_pos_right hcn (pow_pos hn_pos _)
        _ = c * ((n : ℝ) ^ (k - 2 + r) * (n : ℝ)) := by ring
    linarith

/-- Filter formulation of eventual strict positivity of `(Bpoly k n).coeff r` for `1 ≤ k` and
`r ≤ k - 1`. -/
theorem Bpoly_coeff_eventually_atTop_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ r ≤ k - 1, 0 < (Bpoly k n).coeff r := by
  obtain ⟨N, _, hN⟩ := Bpoly_coeff_eventually_pos hk
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- For fixed `1 ≤ k`, there exists `N > k` such that the critical magic-basis coordinate
`alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r` is strictly positive for all `n ≥ N` and
`0 ≤ r ≤ k - 1`. -/
theorem alphaCoeff_critical_eventually_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, k < N ∧ ∀ n, N ≤ n → ∀ r ≤ k - 1, 0 < alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r := by
  obtain ⟨N, hkN, hN⟩ := Bpoly_coeff_eventually_pos hk
  refine ⟨N, hkN, fun n hn r hr ↦ ?_⟩
  rw [alphaCoeff_critical_eq_Bpoly_coeff hk (hkN.trans_le hn) hr]
  exact hN n hn r hr

/-- Filter formulation of eventual strict positivity of `alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r`
for `1 ≤ k` and `r ≤ k - 1`. -/
theorem alphaCoeff_critical_eventually_atTop_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ r ≤ k - 1, 0 < alphaCoeff k (n : ℝ) ((n - k : ℕ) : ℝ) r := by
  obtain ⟨N, _, hN⟩ := alphaCoeff_critical_eventually_pos hk
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-! ### 6. Asymptotic Magic Positivity of $D_{k,n}((n-k)x)$ and $B(T_{k,n})$ -/

/-- Boundary vanishing `Dpoly 0 n = 0` at rank `k = 0`. -/
theorem Dpoly_zero_eq_zero (n : ℕ) : Dpoly 0 n = 0 := by
  rw [Dpoly_eq_mul, Spoly_def, Finset.range_zero, Finset.sum_empty, mul_zero, mul_zero]

/-- For every fixed `k : ℕ`, there exists `N > k` such that $D_{k,n}((n-k)x)$ is magic positive
for all `n ≥ N`. -/
theorem Dpoly_critical_eventually_isMagicPositive (k : ℕ) :
    ∃ N : ℕ, k < N ∧
      ∀ n, N ≤ n → ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive := by
  by_cases hk : 1 ≤ k
  · obtain ⟨N, hkN, hN⟩ := Bpoly_coeff_eventually_pos hk
    refine ⟨N, hkN, fun n hn ↦ ?_⟩
    have hkn : k < n := hkN.trans_le hn
    rw [Dpoly_critical_isMagicPositive_iff hk hkn]
    intro u _
    rw [coeff_mul]
    refine Finset.sum_nonneg fun ab _ ↦ mul_nonneg ?_ ?_
    · rw [← gammaCoeff_def]
      exact gammaCoeff_nonneg k n ab.1
    · by_cases hb : ab.2 ≤ k - 1
      · exact (hN n hn ab.2 hb).le
      · rw [coeff_eq_zero_of_natDegree_lt ((Bpoly_natDegree_le k n).trans_lt (by omega))]
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [Dpoly_zero_eq_zero, zero_comp]
    exact Polynomial.isMagicPositive_zero

/-- Filter formulation of eventual magic positivity of $D_{k,n}((n-k)x)$ as `n → ∞`. -/
theorem Dpoly_critical_eventually_atTop_isMagicPositive (k : ℕ) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive := by
  obtain ⟨N, _, hN⟩ := Dpoly_critical_eventually_isMagicPositive k
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- For every fixed rank `1 ≤ k`, there exists `N > k` such that the `(n - k)`-th dilate of the
minimal matroid base polytope $B(T_{k,n})$ is magic positive for all `n ≥ N`. -/
theorem minimalMatroid_critical_eventually_isDilateMagicPositive {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, k < N ∧ ∀ n, N ≤ n → (minimalMatroid k n).IsDilateMagicPositive (n - k) := by
  obtain ⟨N, hkN, hN⟩ := Dpoly_critical_eventually_isMagicPositive k
  refine ⟨N, hkN, fun n hn ↦ ?_⟩
  exact (minimalMatroid_isDilateMagicPositive_iff_Dpoly hk (hkN.trans_le hn) (n - k)).mpr (hN n hn)

/-- Filter formulation of eventual magic positivity of the `(n - k)`-th dilate of
`minimalMatroid k n` for `1 ≤ k`. -/
theorem minimalMatroid_critical_eventually_atTop_isDilateMagicPositive {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ (n : ℕ) in Filter.atTop, (minimalMatroid k n).IsDilateMagicPositive (n - k) := by
  obtain ⟨N, _, hN⟩ := minimalMatroid_critical_eventually_isDilateMagicPositive hk
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- Asymptotic upper bound on the $m$-index: for fixed `1 ≤ k`, there exists `N > k` such that
`(minimalMatroid k n).mIndex ≤ n - k` for all `n ≥ N`. -/
theorem minimalMatroid_eventually_mIndex_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, k < N ∧ ∀ n, N ≤ n → (minimalMatroid k n).mIndex ≤ n - k := by
  obtain ⟨N, hkN, hN⟩ := minimalMatroid_critical_eventually_isDilateMagicPositive hk
  refine ⟨N, hkN, fun n hn ↦ ?_⟩
  have hkn : k < n := hkN.trans_le hn
  exact Matroid.mIndex_le_of_isDilateMagicPositive (by omega : 0 < n - k) (hN n hn)

/-- Asymptotic resolution of Konoike's minimal matroid $m$-index conjecture: for every fixed rank
`1 ≤ k`, there exists `N ≥ 2 * k + 2` such that `(minimalMatroid k n).mIndex = n - k` for all
`n ≥ N`. -/
theorem minimalMatroid_eventually_mIndex_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, 2 * k + 2 ≤ N ∧ ∀ n, N ≤ n → (minimalMatroid k n).mIndex = n - k := by
  obtain ⟨N₀, hkN₀, hle⟩ := minimalMatroid_eventually_mIndex_le hk
  refine ⟨max N₀ (2 * k + 2), le_max_right _ _, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hsub : k < n / 2 := by
    have : 2 * k + 2 ≤ n := (le_max_right _ _).trans hn
    omega
  exact le_antisymm (hle n hn0) (minimalMatroid_subcritical_le_mIndex hk hsub)

/-- Filter formulation of `(minimalMatroid k n).mIndex = n - k` eventually as `n → ∞` for fixed
`1 ≤ k`. -/
theorem minimalMatroid_eventually_atTop_mIndex_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ (n : ℕ) in Filter.atTop, (minimalMatroid k n).mIndex = n - k := by
  obtain ⟨N, _, hN⟩ := minimalMatroid_eventually_mIndex_eq hk
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

end Papers.arxiv_2610_32050
