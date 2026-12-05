module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2609_11070.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Inverse-Totient Counting and the Primorial Comparison Family

Effective inverse-totient counting bounds and the primorial rational phase family under standard
Lean axioms for Nicolas Robles, *Effective estimates for exponential sums with multiplicative
coefficients* (`arXiv:2609.11070`):

- The second-moment estimate $\sum_{1 \le n \le X} (n / \varphi(n))^2 \le e^6 X$ and the linear
  inverse-totient count $\#\{r \ge 1 : \varphi(r) \le H\} \le (1 + 4 e^6) H$ for $H \ge 1$.
- The primorial modulus $r = \prod_{p \le z} p$, totient ratio $H = r / \varphi(r)$, exponential
  length $N = \lfloor \exp(\sqrt{r H}) \rfloor$, minimal congruent denominator $M \equiv -1
  \pmod r$ above $N / (r H^2)$, and reduced rational phase $\alpha = ((M + 1)/r) / M = 1/r +
  1/(r M)$.
- Admissibility and uniqueness of $1/r$ at scale $Q_0 = N / (\log N)^3$, showing that the
  displacement-free major-arc bound has order $O(N / \log N)$ while Bachman's displacement bound
  exceeds $N / \log N$ by an unbounded factor $\asymp \sqrt{\log(2 H)}$.
- The denominator dichotomy ($q \le 2r$ or $M/2 < q \le M$) for all reduced $b/q$ with
  $|\alpha - b/q| \le q^{-2}$, and unbounded separation across the three $R$-form bounds.

## Main declarations

- `Papers.«arxiv-2609.11070».sum_Icc_sq_div_totient_le`, `finite_pos_totient_le`,
  `card_filter_totient_le`, `exists_inverse_totient_card_le`
- `Papers.«arxiv-2609.11070».primorialModulus`, `primorialTotientRatio`, `primorialLength`,
  `primorialTarget`, `primorialDenom`, `primorialPhase`
- `Papers.«arxiv-2609.11070».primorialTotientRatio_ge_harmonic`,
  `tendsto_primorialTotientRatio_atTop`, `log_log_primorialModulus_le_two_mul`
- `Papers.«arxiv-2609.11070».primorialDenom_dvd_add_one`, `primorialTarget_le_primorialDenom`,
  `primorialDenom_lt_add_primorialModulus`, `primorialDenom_le_of_dvd_add_one`,
  `primorialPhase_eq_inv_add`, `isCoprime_primorialPhase_num_den`
- `Papers.«arxiv-2609.11070».eventually_primorial_main_approx`,
  `eventually_unique_primorial_main_approx`, `tendsto_bachman_displacement_ratio_atTop`
- `Papers.«arxiv-2609.11070».eventually_primorialPhase_denom_dichotomy`,
  `eventually_primorial_R_approx_and_robles_le`, `exists_bachman_and_mv_R_rhs_ge`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{lem:inverse-totient}`, `\label{eq:inverse-totient-count}`: `sum_Icc_sq_div_totient_le`,
  `finite_pos_totient_le`, `card_filter_totient_le`, `exists_inverse_totient_card_le`.
- `\label{rem:comparison}`: `primorialModulus`..`exists_bachman_and_mv_R_rhs_ge`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Effective inverse-totient counting bound -/

private noncomputable def invTotientSqKernel (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 else 0

private lemma invTotientSqKernel_nonneg (d : ℕ) : 0 ≤ invTotientSqKernel d := by
  dsimp [invTotientSqKernel]; split_ifs with hsq
  · refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by linarith) (sq_nonneg _)
  · exact le_rfl

private lemma prod_primeFactors_one_add_eq_sum_squarefree (w : ℕ → ℝ) {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (1 + w p) =
      ∑ a ∈ d.divisors.filter Squarefree, ∏ p ∈ a.primeFactors, w p := by
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors d).toFinset = d.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hd, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powerset] at hs
  rw [s.prod_val, Function.id_def,
    Nat.primeFactors_prod (fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp))]

private lemma sq_div_totient_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    ((n : ℝ) / (n.totient : ℝ)) ^ 2 = ∑ d ∈ n.divisors, invTotientSqKernel d := by
  rw [Nat.div_totient_eq_prod_primeFactors hn, ← Finset.prod_pow]
  have hfac : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
      ∏ p ∈ n.primeFactors, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_pow, one_add_div (pow_ne_zero 2 (by linarith : (p : ℝ) - 1 ≠ 0))]; congr 1; ring
  rw [hfac, prod_primeFactors_one_add_eq_sum_squarefree _ hn, Finset.sum_filter]; rfl

/-- Second-moment upper bound $\sum_{1 \le n \le X} (n / \varphi(n))^2 \le e^6 X$ for all real
$X \ge 1$. -/
theorem sum_Icc_sq_div_totient_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ 2 ≤ Real.exp 6 * X := by
  set M : ℕ := ⌊X⌋₊
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hX
  have hMX : (M : ℝ) ≤ X := Nat.floor_le hX0
  have hconv : ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / (n.totient : ℝ)) ^ 2 =
      ∑ d ∈ Finset.Icc 1 M, invTotientSqKernel d * ((M / d : ℕ) : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / (n.totient : ℝ)) ^ 2 =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, invTotientSqKernel d :=
      Finset.sum_congr rfl fun n hn ↦
        sq_div_totient_eq_sum_divisors (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [h1, Nat.sum_Icc_sum_divisors M (fun d _ ↦ invTotientSqKernel d)]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]
  have hstep1 : ∑ d ∈ Finset.Icc 1 M, invTotientSqKernel d * ((M / d : ℕ) : ℝ) ≤
      X * ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, invTotientSqKernel d / (d : ℝ) := by
    have hflt : ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, invTotientSqKernel d / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, invTotientSqKernel d / (d : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hsq : Squarefree d <;> simp [invTotientSqKernel, hsq]
    rw [hflt, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hdiv_le : ((M / d : ℕ) : ℝ) ≤ X / (d : ℝ) := (le_div_iff₀ hd_pos).mpr
      ((by exact_mod_cast Nat.div_mul_le_self M d : ((M / d : ℕ) : ℝ) * d ≤ M).trans hMX)
    exact (mul_le_mul_of_nonneg_left hdiv_le (invTotientSqKernel_nonneg d)).trans_eq (by ring)
  let P : ℕ := primorial M
  have hP0 : P ≠ 0 := primorial_ne_zero M
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ P.divisors.filter Squarefree := fun d hd ↦ by
    obtain ⟨hd_Icc, hsq⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial (Finset.mem_Icc.mp hd_Icc).2), hP0⟩, hsq⟩
  have hprod_eq : ∑ d ∈ P.divisors.filter Squarefree, invTotientSqKernel d / (d : ℝ) =
      ∏ p ∈ Nat.primesLE M, (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2 * (p : ℝ))) := by
    rw [← primeFactors_primorial M, prod_primeFactors_one_add_eq_sum_squarefree _ hP0]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    simp only [invTotientSqKernel, hsq, ↓reduceIte, hd_eq, ← Finset.prod_div_distrib, div_div]
  have hprod_bound : ∏ p ∈ Nat.primesLE M,
        (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2 * (p : ℝ))) ≤
      ∏ p ∈ Nat.primesLE M, Real.exp (6 / (p : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      exact add_nonneg zero_le_one (div_nonneg (by linarith)
        (mul_nonneg (sq_nonneg _) (by linarith)))
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hrat : (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2 * (p : ℝ)) ≤ 6 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hp1_pos) hp_pos) (sq_pos_of_pos hp_pos)]
        nlinarith [sq_nonneg ((p : ℝ) - 2)]
      exact (add_le_add_right hrat 1).trans
        (by rw [add_comm]; exact Real.add_one_le_exp (6 / (p : ℝ) ^ 2))
  have hexp_le : Real.exp (∑ p ∈ Nat.primesLE M, 6 / (p : ℝ) ^ 2) ≤ Real.exp 6 := by
    refine Real.exp_le_exp.mpr ?_
    have hsub_p : Nat.primesLE M ⊆ Finset.Ioc 1 M := fun p hp ↦
      Finset.mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_lt, (Nat.mem_primesLE.mp hp).1⟩
    have hsq_sum := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide) hM1
    norm_num at hsq_sum
    have hMinv : 0 ≤ (M : ℝ)⁻¹ := by positivity
    calc ∑ p ∈ Nat.primesLE M, 6 / (p : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Ioc 1 M, 6 * ((m : ℝ) ^ 2)⁻¹ := by
          simp_rw [div_eq_mul_inv]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ ↦ by positivity
      _ = 6 * ∑ m ∈ Finset.Ioc 1 M, ((m : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * (1 - (M : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hsq_sum (by positivity)
      _ ≤ 6 := by linarith
  have hsum_le : ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, invTotientSqKernel d / (d : ℝ) ≤
      Real.exp 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ ↦ div_nonneg (invTotientSqKernel_nonneg d) (by positivity))).trans
      (hprod_eq.trans_le (hprod_bound.trans ((Real.exp_sum _ _).symm.trans_le hexp_le)))
  rw [hconv]
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hsum_le hX0).trans_eq (mul_comm _ _))

/-- Finiteness of the set of positive integers $r \ge 1$ with $\varphi(r) \le H$. -/
theorem finite_pos_totient_le {H : ℝ} :
    {r : ℕ | 1 ≤ r ∧ (r.totient : ℝ) ≤ H}.Finite := by
  refine (Set.finite_Iic ⌊Real.exp 6 * max 1 H ^ 2⌋₊).subset fun r ⟨hr1, hrH⟩ ↦ ?_
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have hmax_pos : 0 < max 1 H := zero_lt_one.trans_le (le_max_left 1 H)
  have hdiv : (r : ℝ) / max 1 H ≤ (r : ℝ) / (r.totient : ℝ) :=
    div_le_div_of_nonneg_left hr_pos.le htot_pos (hrH.trans (le_max_right 1 H))
  have hmem : r ∈ Finset.Icc 1 ⌊(r : ℝ)⌋₊ := by simp [hr1]
  have hsq_le : ((r : ℝ) / max 1 H) ^ 2 ≤ Real.exp 6 * (r : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hdiv 2).trans
      ((Finset.single_le_sum (f := fun n : ℕ ↦ ((n : ℝ) / (n.totient : ℝ)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem).trans (sum_Icc_sq_div_totient_le (by exact_mod_cast hr1)))
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hmax_pos)] at hsq_le
  exact Set.mem_Iic.mpr (Nat.le_floor (by nlinarith))

/-- Uniform dyadic-shell upper bound $\#\{1 \le r \le M : \varphi(r) \le H\} \le (1 + 4 e^6) H$
for all real $H \ge 1$ and all $M \in \mathbb{N}$. -/
theorem card_filter_totient_le {H : ℝ} (hH : 1 ≤ H) (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun r ↦ (r.totient : ℝ) ≤ H)).card : ℝ) ≤
      (1 + 4 * Real.exp 6) * H := by
  classical
  have hH_pos : 0 < H := zero_lt_one.trans_le hH
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun r ↦ (r.totient : ℝ) ≤ H)
  let S0 : Finset ℕ := S.filter (fun r ↦ (r : ℝ) ≤ H)
  let S1 : Finset ℕ := S.filter (fun r ↦ ¬ (r : ℝ) ≤ H)
  have hsplit : (S.card : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) := by
    exact_mod_cast
      (Finset.card_filter_add_card_filter_not (s := S) (fun r : ℕ ↦ (r : ℝ) ≤ H)).symm
  have hS0_le : (S0.card : ℝ) ≤ H := by
    have hsub0 : S0 ⊆ Finset.Icc 1 ⌊H⌋₊ := fun r hr ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1,
        Nat.le_floor (Finset.mem_filter.mp hr).2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub0)).trans
      ((by simp : ((Finset.Icc 1 ⌊H⌋₊).card : ℝ) = (⌊H⌋₊ : ℝ)).trans_le (Nat.floor_le hH_pos.le))
  let D : ℕ → Finset ℕ := fun j ↦
    S.filter (fun r ↦ (2 : ℝ) ^ j * H < (r : ℝ) ∧ (r : ℝ) ≤ (2 : ℝ) ^ (j + 1) * H)
  have hcover : S1 ⊆ (Finset.range M).biUnion D := by
    intro r hr; obtain ⟨hrS, hnot⟩ := Finset.mem_filter.mp hr
    have hrH_gt : H < (r : ℝ) := not_le.mp hnot
    have hrM : r ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
    have hM_bound : (r : ℝ) ≤ (2 : ℝ) ^ M * H := by
      have hr_lt_pow : (r : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast hrM.trans_lt Nat.lt_two_pow_self
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) M]
    have hex : ∃ k : ℕ, (r : ℝ) ≤ (2 : ℝ) ^ k * H := ⟨M, hM_bound⟩
    let k0 : ℕ := Nat.find hex
    have hk0_spec : (r : ℝ) ≤ (2 : ℝ) ^ k0 * H := Nat.find_spec hex
    have hk0_le_M : k0 ≤ M := Nat.find_min' hex hM_bound
    have hk0_pos : 1 ≤ k0 := by
      by_contra! hk0
      have hk0_eq : k0 = 0 := by omega
      rw [hk0_eq, pow_zero, one_mul] at hk0_spec; linarith
    refine Finset.mem_biUnion.mpr ⟨k0 - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨hrS, not_le.mp (Nat.find_min hex (by omega)),
      by simpa [Nat.sub_add_cancel hk0_pos] using hk0_spec⟩
  have hDj_le : ∀ j : ℕ, ((D j).card : ℝ) ≤ 2 * Real.exp 6 * H * ((1 / 2 : ℝ) ^ j) := fun j ↦ by
    have hX_ge : 1 ≤ (2 : ℝ) ^ (j + 1) * H := by
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j + 1)]
    have hsub_j : D j ⊆ Finset.Icc 1 ⌊(2 : ℝ) ^ (j + 1) * H⌋₊ := fun r hr ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1,
        Nat.le_floor (Finset.mem_filter.mp hr).2.2⟩
    have hmom : (4 : ℝ) ^ j * ((D j).card : ℝ) ≤ Real.exp 6 * ((2 : ℝ) ^ (j + 1) * H) := by
      calc (4 : ℝ) ^ j * ((D j).card : ℝ)
          = ∑ _r ∈ D j, (4 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ D j, ((r : ℝ) / (r.totient : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            obtain ⟨hrS, hr_lo, _⟩ := Finset.mem_filter.mp hr
            obtain ⟨hr_Icc, htot_le⟩ := Finset.mem_filter.mp hrS
            have htot_pos : (0 : ℝ) < r.totient :=
              Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hr_Icc).1)
            have hquot_gt : (2 : ℝ) ^ j ≤ (r : ℝ) / (r.totient : ℝ) :=
              ((le_div_iff₀ hH_pos).mpr hr_lo.le).trans
                (div_le_div_of_nonneg_left (by positivity) htot_pos htot_le)
            have h42 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            exact h42.trans_le (pow_le_pow_left₀ (by positivity) hquot_gt 2)
        _ ≤ ∑ r ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ (j + 1) * H⌋₊, ((r : ℝ) / (r.totient : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun _ _ _ ↦ sq_nonneg _
        _ ≤ Real.exp 6 * ((2 : ℝ) ^ (j + 1) * H) := sum_Icc_sq_div_totient_le hX_ge
    rw [← le_div_iff₀' (by positivity : (0 : ℝ) < (4 : ℝ) ^ j)] at hmom
    refine hmom.trans_eq ?_
    have h24 : (2 : ℝ) ^ (j + 1) / (4 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ j := by
      have h4_eq : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      rw [pow_succ', h4_eq, one_div, inv_pow]; field_simp [h2j_ne]
    calc Real.exp 6 * ((2 : ℝ) ^ (j + 1) * H) / (4 : ℝ) ^ j
        = Real.exp 6 * H * ((2 : ℝ) ^ (j + 1) / (4 : ℝ) ^ j) := by ring
      _ = 2 * Real.exp 6 * H * ((1 / 2 : ℝ) ^ j) := by rw [h24]; ring
  have hgeom : ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num) M]
    have h1 : (((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1)) = 2 * (1 - (1 / 2 : ℝ) ^ M) := by ring
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    linarith
  have hS1_le : (S1.card : ℝ) ≤ 4 * Real.exp 6 * H := by
    calc (S1.card : ℝ)
        ≤ (((Finset.range M).biUnion D).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.range M, ((D j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range M, 2 * Real.exp 6 * H * ((1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hDj_le j
      _ = 2 * Real.exp 6 * H * ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Real.exp 6 * H * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * Real.exp 6 * H := by ring
  linarith

/-- Effective linear inverse-totient counting bound: there exists an absolute constant
$C_\varphi > 0$ such that $\#\{r \ge 1 : \varphi(r) \le H\} \le C_\varphi H$ for all real
$H \ge 1$. -/
theorem exists_inverse_totient_card_le :
    ∃ C_φ > 0, ∀ ⦃H : ℝ⦄, 1 ≤ H →
      (Set.ncard {r : ℕ | 1 ≤ r ∧ (r.totient : ℝ) ≤ H} : ℝ) ≤ C_φ * H := by
  refine ⟨1 + 4 * Real.exp 6, by positivity, fun H hH ↦ ?_⟩
  have hfin := finite_pos_totient_le (H := H)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let M : ℕ := hfin.toFinset.sup id
  have hsub : hfin.toFinset ⊆ (Finset.Icc 1 M).filter (fun r ↦ (r.totient : ℝ) ≤ H) := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hfin.mem_toFinset.mp hr).1,
      Finset.le_sup (f := id) hr⟩, (hfin.mem_toFinset.mp hr).2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_filter_totient_le hH M)

/-! ### Primorial separation family: definitions and arithmetic properties -/

/-- The primorial modulus $r(z) = \prod_{p \le z} p$. -/
def primorialModulus (z : ℕ) : ℕ := primorial z
/-- Definitional equality for `primorialModulus`. -/
theorem primorialModulus_def (z : ℕ) : primorialModulus z = primorial z := by rfl
/-- The primorial totient ratio $H(z) = r(z) / \varphi(r(z))$. -/
noncomputable def primorialTotientRatio (z : ℕ) : ℝ :=
  (primorialModulus z : ℝ) / ((primorialModulus z).totient : ℝ)
/-- Definitional equality for `primorialTotientRatio`. -/
theorem primorialTotientRatio_def (z : ℕ) :
    primorialTotientRatio z =
      (primorialModulus z : ℝ) / ((primorialModulus z).totient : ℝ) := by rfl
/-- The primorial exponential length $N(z) = \lfloor \exp(\sqrt{r(z) H(z)}) \rfloor$. -/
noncomputable def primorialLength (z : ℕ) : ℕ :=
  ⌊Real.exp (Real.sqrt ((primorialModulus z : ℝ) * primorialTotientRatio z))⌋₊
/-- Definitional equality for `primorialLength`. -/
theorem primorialLength_def (z : ℕ) :
    primorialLength z =
      ⌊Real.exp (Real.sqrt ((primorialModulus z : ℝ) * primorialTotientRatio z))⌋₊ := by rfl
/-- The target denominator scale $N(z) / (r(z) H(z)^2)$. -/
noncomputable def primorialTarget (z : ℕ) : ℝ :=
  (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * primorialTotientRatio z ^ 2)
/-- Definitional equality for `primorialTarget`. -/
theorem primorialTarget_def (z : ℕ) :
    primorialTarget z =
      (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * primorialTotientRatio z ^ 2) := by rfl
/-- The least integer $M(z) \equiv -1 \pmod{r(z)}$ satisfying $M(z) \ge N(z) / (r(z) H(z)^2)$. -/
noncomputable def primorialDenom (z : ℕ) : ℕ :=
  ⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ * primorialModulus z - 1
/-- Definitional equality for `primorialDenom`. -/
theorem primorialDenom_def (z : ℕ) :
    primorialDenom z =
      ⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ * primorialModulus z - 1 := by rfl
/-- The reduced rational phase $\alpha(z) = ((M(z) + 1) / r(z)) / M(z)$. -/
noncomputable def primorialPhase (z : ℕ) : ℝ :=
  (((primorialDenom z + 1) / primorialModulus z : ℕ) : ℝ) / (primorialDenom z : ℝ)
/-- Definitional equality for `primorialPhase`. -/
theorem primorialPhase_def (z : ℕ) :
    primorialPhase z =
      (((primorialDenom z + 1) / primorialModulus z : ℕ) : ℝ) / (primorialDenom z : ℝ) := by rfl

private lemma one_le_primorialModulus (z : ℕ) : 1 ≤ primorialModulus z := primorial_pos z
private lemma primorialModulus_pos_real (z : ℕ) : (0 : ℝ) < primorialModulus z :=
  Nat.cast_pos.mpr (one_le_primorialModulus z)
private lemma one_le_primorialTotientRatio (z : ℕ) : 1 ≤ primorialTotientRatio z := by
  rw [primorialTotientRatio_def]
  exact (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (one_le_primorialModulus z)))).mpr
    (Nat.cast_le.mpr (Nat.totient_le _))
private lemma primorialTotientRatio_pos (z : ℕ) : 0 < primorialTotientRatio z :=
  zero_lt_one.trans_le (one_le_primorialTotientRatio z)
private lemma primorialTotientRatio_le_modulus (z : ℕ) :
    primorialTotientRatio z ≤ (primorialModulus z : ℝ) := by
  rw [primorialTotientRatio_def]
  exact div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (Nat.totient_pos.mpr (one_le_primorialModulus z)))
private lemma primorialTotient_eq_div (z : ℕ) :
    ((primorialModulus z).totient : ℝ) = (primorialModulus z : ℝ) / primorialTotientRatio z := by
  have htot_ne : ((primorialModulus z).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (one_le_primorialModulus z)).ne'
  have hr_ne := (primorialModulus_pos_real z).ne'
  rw [primorialTotientRatio_def]; field_simp [htot_ne, hr_ne]
private lemma two_le_primorialLength (z : ℕ) : 2 ≤ primorialLength z := by
  rw [primorialLength_def]
  have hr1 : (1 : ℝ) ≤ primorialModulus z := Nat.one_le_cast.mpr (one_le_primorialModulus z)
  have hH1 := one_le_primorialTotientRatio z
  have hsqrt : 1 ≤ Real.sqrt ((primorialModulus z : ℝ) * primorialTotientRatio z) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  exact Nat.le_floor ((by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
    (Real.exp_le_exp.mpr hsqrt))
private lemma primorialLength_pos_real (z : ℕ) : (0 : ℝ) < primorialLength z := by
  exact_mod_cast (Nat.zero_lt_two.trans_le (two_le_primorialLength z))
private lemma primorialTarget_pos (z : ℕ) : 0 < primorialTarget z :=
  div_pos (primorialLength_pos_real z)
    (mul_pos (primorialModulus_pos_real z) (sq_pos_of_pos (primorialTotientRatio_pos z)))
private lemma primorialLength_div_target (z : ℕ) :
    (primorialLength z : ℝ) / primorialTarget z =
      (primorialModulus z : ℝ) * primorialTotientRatio z ^ 2 := by
  have hN := (primorialLength_pos_real z).ne'; have hr := (primorialModulus_pos_real z).ne'
  have hH := (primorialTotientRatio_pos z).ne'
  rw [primorialTarget_def]; field_simp [hN, hr, hH]
private lemma two_le_ceil_mul_primorialModulus (z : ℕ) :
    2 ≤ ⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ * primorialModulus z := by
  set k : ℕ := ⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊
  have hk1 : 1 ≤ k :=
    Nat.ceil_pos.mpr (div_pos (by linarith [primorialTarget_pos z]) (primorialModulus_pos_real z))
  rcases lt_or_ge (primorialModulus z) 2 with hr | hr
  · have hr_eq : primorialModulus z = 1 := by have := one_le_primorialModulus z; omega
    have hH_eq : primorialTotientRatio z = 1 := by simp [primorialTotientRatio_def, hr_eq]
    have hT_ge : 2 ≤ primorialTarget z := by
      rw [primorialTarget_def, hr_eq, hH_eq]
      have hN : (2 : ℝ) ≤ primorialLength z := by exact_mod_cast two_le_primorialLength z
      linarith
    rw [hr_eq, mul_one]
    exact Nat.lt_ceil.mpr (by rw [hr_eq, Nat.cast_one, div_one]; linarith)
  · nlinarith
private lemma one_le_primorialDenom (z : ℕ) : 1 ≤ primorialDenom z := by
  rw [primorialDenom_def]; have := two_le_ceil_mul_primorialModulus z; omega
private lemma primorialDenom_pos_real (z : ℕ) : (0 : ℝ) < primorialDenom z :=
  Nat.cast_pos.mpr (one_le_primorialDenom z)
private lemma primorialDenom_add_one_eq (z : ℕ) :
    primorialDenom z + 1 =
      ⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ * primorialModulus z := by
  rw [primorialDenom_def]; have := two_le_ceil_mul_primorialModulus z; omega

private lemma sum_smooth_inv_le_prod (z : ℕ) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ P), (n : ℝ)⁻¹ ≤
        ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  refine Finset.induction ?_ ?_
  · intro _
    have hsub :
        (Finset.Icc 1 z).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn; obtain ⟨hn_Icc, hemp⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
      have hpf : n.primeFactors = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p hp ↦ Finset.notMem_empty p (hemp p hp)
      rcases Nat.primeFactors_eq_empty.mp hpf with rfl | rfl
      · omega
      · simp
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)),
          (n : ℝ)⁻¹
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∏ p ∈ (∅ : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by simp
  · intro q P hqP ih hP_prime
    have hq : q.Prime := hP_prime q (Finset.mem_insert_self q P)
    have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ hP_prime p (Finset.mem_insert_of_mem hp)
    let U : Finset ℕ := (Finset.Icc 1 z).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ P)
    let U' : Finset ℕ := (Finset.Icc 1 z).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ insert q P)
    let φ : ℕ → ℕ × ℕ := fun n ↦ (ordCompl[q] n, n.factorization q)
    have hmap : ∀ n ∈ U', φ n ∈ U ×ˢ Finset.range (z + 1) := by
      intro n hn; obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn_Icc
      have hn0 : n ≠ 0 := by omega
      have hm_pf : ∀ p ∈ (ordCompl[q] n).primeFactors, p ∈ P := fun p hp ↦ by
        have hp_dvd_m : p ∣ ordCompl[q] n := Nat.dvd_of_mem_primeFactors hp
        have hp_ins : p ∈ insert q P := hn_pf p (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, hp_dvd_m.trans (Nat.ordCompl_dvd n q), hn0⟩)
        rcases Finset.mem_insert.mp hp_ins with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq hn0 hp_dvd_m)
        · exact hpP
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos q hn0, (Nat.ordCompl_le n q).trans hnz⟩, hm_pf⟩,
        Finset.mem_range.mpr ((Nat.factorization_lt q hn0).trans_le (by omega))⟩
    have hinj : Set.InjOn φ U' := fun a _ b _ hab ↦ by
      dsimp [φ] at hab; injection hab with hm hk
      calc a = ordProj[q] a * ordCompl[q] a := (Nat.ordProj_mul_ordCompl_eq_self a q).symm
        _ = ordProj[q] b * ordCompl[q] b := congrArg₂ (· * ·) (congrArg (q ^ ·) hk) hm
        _ = b := Nat.ordProj_mul_ordCompl_eq_self b q
    have hsum_img : ∑ n ∈ U', (n : ℝ)⁻¹ =
        ∑ t ∈ U'.image φ, (t.1 : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ t.2 := by
      rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hfac := congrArg (Nat.cast : ℕ → ℝ) (Nat.ordProj_mul_ordCompl_eq_self n q).symm
      rw [Nat.cast_mul, Nat.cast_pow, mul_comm] at hfac
      dsimp [φ]; rw [hfac, mul_inv, inv_pow]
    have hsub : U'.image φ ⊆ U ×ˢ Finset.range (z + 1) := fun t ht ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht; exact hmap n hn
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hq_inv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : ∑ k ∈ Finset.range (z + 1), ((q : ℝ)⁻¹) ^ k ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      rw [geom_sum_eq hq_inv_lt.ne (z + 1)]
      have hpow_nn : 0 ≤ ((q : ℝ)⁻¹) ^ (z + 1) := by positivity
      have h1 : (((q : ℝ)⁻¹) ^ (z + 1) - 1) / ((q : ℝ)⁻¹ - 1) =
          (1 - ((q : ℝ)⁻¹) ^ (z + 1)) / (1 - (q : ℝ)⁻¹) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      have h2 : 1 / (1 - (q : ℝ)⁻¹) = (q : ℝ) / ((q : ℝ) - 1) := by
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        rw [div_eq_div_iff (by linarith) (by linarith)]; field_simp [hq0]
      rw [h1, ← h2]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    rw [Finset.prod_insert hqP]
    calc ∑ n ∈ U', (n : ℝ)⁻¹
        = ∑ t ∈ U'.image φ, (t.1 : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ t.2 := hsum_img
      _ ≤ ∑ t ∈ U ×ˢ Finset.range (z + 1), (t.1 : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ t.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ m ∈ U, (m : ℝ)⁻¹) * ∑ k ∈ Finset.range (z + 1), ((q : ℝ)⁻¹) ^ k := by
          rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only; rw [← Finset.mul_sum]
      _ ≤ (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) * ((q : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul (ih hP) hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun p hp ↦ by
              have : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
              exact div_nonneg (by linarith) (by linarith))
      _ = (q : ℝ) / ((q : ℝ) - 1) * ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := mul_comm _ _

/-- Harmonic lower bound $H(z) = r(z) / \varphi(r(z)) \ge \sum_{n = 1}^z n^{-1}$ for every
$z \in \mathbb{N}$. -/
theorem primorialTotientRatio_ge_harmonic (z : ℕ) :
    ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ ≤ primorialTotientRatio z := by
  rw [primorialTotientRatio_def, primorialModulus_def,
    Nat.div_totient_eq_prod_primeFactors (primorial_ne_zero z), primeFactors_primorial]
  have hflt : (Finset.Icc 1 z).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ∈ Nat.primesLE z) =
      Finset.Icc 1 z := by
    rw [Finset.filter_eq_self]; intro n hn p hp
    obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnz,
        Nat.prime_of_mem_primeFactors hp⟩
  rw [← hflt]
  exact sum_smooth_inv_le_prod z (Nat.primesLE z) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2)

/-- Divergence $H(z) = r(z) / \varphi(r(z)) \to \infty$ as $z \to \infty$. -/
theorem tendsto_primorialTotientRatio_atTop :
    Filter.Tendsto primorialTotientRatio Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono primorialTotientRatio_ge_harmonic ?_
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun z ↦ ?_
  exact Finset.sum_nbij' (· + 1) (· - 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hi; omega⟩)
    (fun d hd ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega))
    (fun _ _ ↦ by omega) (fun d hd ↦ by rw [Finset.mem_Icc] at hd; omega)
    (fun _ _ ↦ by push_cast; rw [one_div])

private lemma log_add_one_le_harmonic :
    ∀ z : ℕ, Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := by
  intro z; induction z with
  | zero => simp
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hstep : Real.log (((z + 1 : ℕ) : ℝ) + 1) - Real.log ((z : ℝ) + 1) ≤
        ((z + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div (by positivity) hz1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      push_cast; rw [inv_eq_one_div]; field_simp [hz1.ne']; linarith
    linarith

/-- Double-logarithmic lower bound $\log \log r(z) \le 2 H(z)$ for all integers $z \ge 3$. -/
theorem log_log_primorialModulus_le_two_mul {z : ℕ} (hz : 3 ≤ z) :
    Real.log (Real.log (primorialModulus z : ℝ)) ≤ 2 * primorialTotientRatio z := by
  have hr6 : 6 ≤ primorialModulus z := by
    rw [primorialModulus_def]; exact (by decide : primorial 3 = 6) ▸ primorial_mono hz
  have hlogr_pos : 0 < Real.log (primorialModulus z : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < primorialModulus z))
  have hz_pos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hlogr_le : Real.log (primorialModulus z : ℝ) ≤ (z : ℝ) ^ 2 := by
    rw [primorialModulus_def, primorial_eq_prod_primesLE, Nat.cast_prod,
      Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)]
    have hsub : Nat.primesLE z ⊆ Finset.Icc 2 z := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
    have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
    calc ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE z, Real.log (z : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ Real.log_le_log
            (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos)
            (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1)
      _ = ((Nat.primesLE z).card : ℝ) * Real.log (z : ℝ) := by simp
      _ ≤ ((Finset.Icc 2 z).card : ℝ) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hlogz_nn
      _ ≤ (z : ℝ) * Real.log (z : ℝ) := mul_le_mul_of_nonneg_right
          (by simp only [Nat.card_Icc]; exact_mod_cast (by omega : z + 1 - 2 ≤ z)) hlogz_nn
      _ ≤ (z : ℝ) ^ 2 := by
          nlinarith [(Real.log_le_sub_one_of_pos hz_pos).trans (by linarith : (z : ℝ) - 1 ≤ z)]
  calc Real.log (Real.log (primorialModulus z : ℝ))
      ≤ Real.log ((z : ℝ) ^ 2) := Real.log_le_log hlogr_pos hlogr_le
    _ = 2 * Real.log (z : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.log ((z : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos (by linarith)) two_pos.le
    _ ≤ 2 * primorialTotientRatio z := mul_le_mul_of_nonneg_left
        ((log_add_one_le_harmonic z).trans (primorialTotientRatio_ge_harmonic z)) two_pos.le

/-- Congruence $M(z) \equiv -1 \pmod{r(z)}$, stated as $r(z) \mid M(z) + 1$. -/
theorem primorialDenom_dvd_add_one (z : ℕ) :
    primorialModulus z ∣ primorialDenom z + 1 := by
  rw [primorialDenom_add_one_eq]; exact dvd_mul_left _ _

/-- Lower bound $M(z) \ge N(z) / (r(z) H(z)^2)$ for the primorial denominator. -/
theorem primorialTarget_le_primorialDenom (z : ℕ) :
    primorialTarget z ≤ (primorialDenom z : ℝ) := by
  have hr_pos := primorialModulus_pos_real z
  have hceil := (div_le_iff₀ hr_pos).mp
    (Nat.le_ceil ((primorialTarget z + 1) / (primorialModulus z : ℝ)))
  have heq : (⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ : ℝ) *
      (primorialModulus z : ℝ) = (primorialDenom z : ℝ) + 1 := by
    exact_mod_cast (primorialDenom_add_one_eq z).symm
  linarith

/-- Upper bound $M(z) < N(z) / (r(z) H(z)^2) + r(z)$ on the rounding gap of $M(z)$. -/
theorem primorialDenom_lt_add_primorialModulus (z : ℕ) :
    (primorialDenom z : ℝ) < primorialTarget z + (primorialModulus z : ℝ) := by
  have hr_pos := primorialModulus_pos_real z
  have hpos : 0 < (primorialTarget z + 1) / (primorialModulus z : ℝ) :=
    div_pos (by linarith [primorialTarget_pos z]) hr_pos
  have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hpos.le) hr_pos
  rw [add_mul, div_mul_cancel₀ _ hr_pos.ne', one_mul] at hmul
  have heq : (⌈(primorialTarget z + 1) / (primorialModulus z : ℝ)⌉₊ : ℝ) *
      (primorialModulus z : ℝ) = (primorialDenom z : ℝ) + 1 := by
    exact_mod_cast (primorialDenom_add_one_eq z).symm
  linarith

/-- Minimality of `primorialDenom z`: every integer $m$ satisfying $r(z) \mid m + 1$ and
$m \ge N(z) / (r(z) H(z)^2)$ satisfies `primorialDenom z ≤ m`. -/
theorem primorialDenom_le_of_dvd_add_one {z m : ℕ}
    (hdvd : primorialModulus z ∣ m + 1) (hle : primorialTarget z ≤ (m : ℝ)) :
    primorialDenom z ≤ m := by
  obtain ⟨j, hj⟩ := hdvd
  have hquot : (primorialTarget z + 1) / (primorialModulus z : ℝ) ≤ (j : ℝ) := by
    rw [div_le_iff₀ (primorialModulus_pos_real z), mul_comm]
    have hjR : (primorialModulus z : ℝ) * (j : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hj.symm
    linarith
  have hmul : primorialDenom z + 1 ≤ m + 1 := by
    rw [primorialDenom_add_one_eq, hj, mul_comm (primorialModulus z) j]
    exact Nat.mul_le_mul_right _ (Nat.ceil_le.mpr hquot)
  omega

/-- Decomposition $\alpha(z) = \frac{1}{r(z)} + \frac{1}{r(z) M(z)}$. -/
theorem primorialPhase_eq_inv_add (z : ℕ) :
    primorialPhase z =
      1 / (primorialModulus z : ℝ) +
        1 / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ)) := by
  rw [primorialPhase_def]
  have hr_pos := primorialModulus_pos_real z; have hM_pos := primorialDenom_pos_real z
  have hnum : (((primorialDenom z + 1) / primorialModulus z : ℕ) : ℝ) =
      ((primorialDenom z : ℝ) + 1) / (primorialModulus z : ℝ) := (eq_div_iff hr_pos.ne').mpr
    (by exact_mod_cast Nat.div_mul_cancel (primorialDenom_dvd_add_one z))
  rw [hnum]; field_simp [hr_pos.ne', hM_pos.ne']

/-- Coprimality $\gcd((M(z) + 1) / r(z), M(z)) = 1$ showing that the rational phase
$\alpha(z) = ((M(z) + 1) / r(z)) / M(z)$ is in lowest terms. -/
theorem isCoprime_primorialPhase_num_den (z : ℕ) :
    IsCoprime (((primorialDenom z + 1) / primorialModulus z : ℕ) : ℤ)
      (primorialDenom z : ℤ) := by
  refine ⟨(primorialModulus z : ℤ), -1, ?_⟩
  have hdivZ : (primorialModulus z : ℤ) *
      (((primorialDenom z + 1) / primorialModulus z : ℕ) : ℤ) = (primorialDenom z : ℤ) + 1 := by
    rw [mul_comm]; exact_mod_cast Nat.div_mul_cancel (primorialDenom_dvd_add_one z)
  linarith

/-! ### Asymptotics, major-arc admissibility, uniqueness, and Bachman displacement separation -/

private noncomputable def primorialScale (z : ℕ) : ℝ :=
  Real.sqrt ((primorialModulus z : ℝ) * primorialTotientRatio z)
private lemma primorialScale_sq (z : ℕ) :
    primorialScale z ^ 2 = (primorialModulus z : ℝ) * primorialTotientRatio z :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (primorialTotientRatio_pos z).le)
private lemma log_primorialLength_le_scale (z : ℕ) :
    Real.log (primorialLength z : ℝ) ≤ primorialScale z := by
  have hle : (primorialLength z : ℝ) ≤ Real.exp (primorialScale z) := by
    rw [primorialLength_def, ← primorialScale]; exact Nat.floor_le (Real.exp_pos _).le
  exact (Real.log_le_log (primorialLength_pos_real z) hle).trans_eq (Real.log_exp _)
private lemma tendsto_primorialModulus_atTop :
    Filter.Tendsto (fun z : ℕ ↦ (primorialModulus z : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun z : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  rw [primorialModulus_def]; exact_mod_cast le_primorial_self
private lemma tendsto_log_primorialModulus_atTop :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (primorialModulus z : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_primorialModulus_atTop
private lemma tendsto_primorialScale_atTop :
    Filter.Tendsto primorialScale Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun z : ℕ ↦ ?_)
    (Real.tendsto_sqrt_atTop.comp tendsto_primorialModulus_atTop)
  exact Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_primorialTotientRatio z))
private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx.le]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)) two_pos.le
    _ ≤ 2 * Real.sqrt x := by linarith
private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
private lemma exp_three_lt_twenty_one : Real.exp 3 < 21 := by
  have he2_lt : Real.exp 2 < 7.4 := by
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos 2]

private lemma primorialTotientRatio_le_const_mul_log_log :
    ∃ K > 0, ∀ᶠ z : ℕ in Filter.atTop,
      primorialTotientRatio z ≤ K * Real.log (Real.log (primorialModulus z : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_div_totient_le_log_log
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [tendsto_primorialModulus_atTop.eventually_ge_atTop 30] with z hz
  have hbound := hC (one_le_primorialModulus z); rw [← primorialTotientRatio_def] at hbound
  have h3r_le : 3 * (primorialModulus z : ℝ) ≤ (primorialModulus z : ℝ) ^ 2 := by nlinarith
  have hlog_3r : Real.log (3 * (primorialModulus z : ℝ)) ≤
      2 * Real.log (primorialModulus z : ℝ) :=
    (Real.log_le_log (by positivity) h3r_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlogr_ge2 : 2 ≤ Real.log (primorialModulus z : ℝ) := (Real.log_exp 2).symm.trans_le
    (Real.log_le_log (Real.exp_pos 2) (exp_two_lt_eight.le.trans (by linarith)))
  have h2sq : 2 * Real.log (primorialModulus z : ℝ) ≤ Real.log (primorialModulus z : ℝ) ^ 2 := by
    nlinarith
  have hloglog : Real.log (Real.log (3 * (primorialModulus z : ℝ))) ≤
      2 * Real.log (Real.log (primorialModulus z : ℝ)) :=
    (Real.log_le_log (Real.log_pos (by linarith)) (hlog_3r.trans h2sq)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  nlinarith

private lemma eventually_primorial_asymptotic_bounds :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N : ℝ := (primorialLength z : ℝ); let r : ℝ := (primorialModulus z : ℝ)
      let u : ℝ := primorialScale z; let T : ℝ := primorialTarget z
      let M : ℝ := (primorialDenom z : ℝ); let L : ℝ := Real.log N; let Q₀ : ℝ := N / L ^ 3
      3 ≤ N ∧ 4 ≤ u ∧ (1 / 2) * u ≤ L ∧ L ≤ u ∧ r ≤ (1 / 4) * T ∧ T ≤ M ∧ M ≤ 2 * T ∧
        4 * r < Q₀ ∧ 4 * Q₀ < T ∧ 3 ≤ N / M ∧ N ≤ M ^ 2 := by
  obtain ⟨K, hK_pos, hK⟩ := primorialTotientRatio_le_const_mul_log_log
  let F10 : ℝ := (Nat.factorial 10 : ℝ)
  have hF10_pos : 0 < F10 := by dsimp [F10]; positivity
  filter_upwards [tendsto_primorialScale_atTop.eventually_ge_atTop (max 16 (16 * F10 + 1)),
    tendsto_primorialModulus_atTop.eventually_ge_atTop (max 30 ((2048 * K) ^ 2 + 1)),
    hK] with z hu_big hr_big hH_K
  dsimp only
  set N : ℝ := (primorialLength z : ℝ); set r : ℝ := (primorialModulus z : ℝ)
  set H : ℝ := primorialTotientRatio z; set u : ℝ := primorialScale z
  set T : ℝ := primorialTarget z; set M : ℝ := (primorialDenom z : ℝ)
  set L : ℝ := Real.log N; set Q₀ : ℝ := N / L ^ 3
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu_big; have hu_pos : 0 < u := by linarith
  have hr30 : 30 ≤ r := (le_max_left _ _).trans hr_big; have hr_pos : 0 < r := by linarith
  have hH1 : 1 ≤ H := one_le_primorialTotientRatio z; have hH_pos : 0 < H := by linarith
  have hHr : H ≤ r := primorialTotientRatio_le_modulus z
  have hu_sq : u ^ 2 = r * H := primorialScale_sq z
  have hexp_ge8 : 8 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hN_gt : Real.exp u - 1 < N := by
    dsimp [N]; rw [primorialLength_def, ← primorialScale]
    exact sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have hN_half : (1 / 2) * Real.exp u ≤ N := by linarith
  have hN3 : 3 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hL_le : L ≤ u := log_primorialLength_le_scale z
  have hL_ge : (1 / 2) * u ≤ L := by
    have hlog_half := Real.log_le_log (by positivity) hN_half
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hlog_half
    linarith [Real.log_two_lt_d9]
  have hL_pos : 0 < L := by linarith
  have hN_pow10 : u ^ 10 / (2 * F10) ≤ N :=
    (by ring : u ^ 10 / (2 * F10) = (1 / 2) * (u ^ 10 / F10)).trans_le
      ((mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp u hu_pos.le 10)
        (by positivity)).trans hN_half)
  have hu_fac : 16 * F10 < u := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hu_big)
  have hr2H4_le_u8 : r ^ 2 * H ^ 4 ≤ u ^ 8 := by
    have hr4H4 : r ^ 4 * H ^ 4 = u ^ 8 :=
      (by ring : r ^ 4 * H ^ 4 = (r * H) ^ 4).trans (by rw [← hu_sq]; ring)
    rw [← hr4H4]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith : 1 ≤ r) (by omega : 2 ≤ 4)) (by positivity)
  have hu8_lt_N : 4 * u ^ 8 < N := by
    refine lt_of_lt_of_le ?_ hN_pow10; rw [lt_div_iff₀ (by positivity)]
    have hu2 : 8 * F10 < u ^ 2 := by nlinarith
    exact (by ring : 4 * u ^ 8 * (2 * F10) = u ^ 8 * (8 * F10)).trans_lt
      ((mul_lt_mul_of_pos_left hu2 (by positivity)).trans_eq (by ring))
  have hT_eq : T = N / (r * H ^ 2) := rfl
  have hr_quarter_T : r ≤ (1 / 4) * T := by
    have h4r_le : 4 * r ≤ N / (r * H ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : r * (r * H ^ 2) ≤ r ^ 2 * H ^ 4 :=
        (by ring : r * (r * H ^ 2) = r ^ 2 * H ^ 2).trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH1 (by omega)) (sq_nonneg r))
      linarith
    linarith [hT_eq]
  have hT_le_M : T ≤ M := primorialTarget_le_primorialDenom z
  have hM_le_2T : M ≤ 2 * T := by linarith [primorialDenom_lt_add_primorialModulus z]
  have h4r_lt_Q0 : 4 * r < Q₀ := by
    change 4 * r < N / L ^ 3; rw [lt_div_iff₀ (by positivity)]
    have hlhs : 4 * r * L ^ 3 ≤ 4 * u ^ 5 := by
      have hr_u2 : r ≤ u ^ 2 := by nlinarith
      have hL3 : L ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hL_pos.le hL_le 3
      exact (by gcongr : 4 * r * L ^ 3 ≤ 4 * u ^ 2 * u ^ 3).trans_eq (by ring)
    have : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have h4Q0_lt_T : 4 * Q₀ < T := by
    have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith)
    have hH_sqrt : H ≤ 2 * K * Real.sqrt r :=
      (hH_K.trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hlogr_pos).trans (by linarith)) hK_pos.le)).trans
        ((mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hr_pos) hK_pos.le).trans_eq (by ring))
    have hr_sqrt_gt : 2048 * K < Real.sqrt r := (Real.lt_sqrt (by positivity)).mpr
      (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hr_big))
    have h1024H_lt_r : 1024 * H < r :=
      (by linarith : 1024 * H ≤ 2048 * K * Real.sqrt r).trans_lt
        ((mul_lt_mul_of_pos_right hr_sqrt_gt (Real.sqrt_pos.mpr hr_pos)).trans_eq
          (Real.mul_self_sqrt hr_pos.le))
    have h32H_lt_u : 32 * H < u := by
      have : (32 * H) ^ 2 < u ^ 2 := by rw [hu_sq]; nlinarith
      nlinarith
    have h4rH2_lt_L3 : 4 * (r * H ^ 2) < L ^ 3 := by
      have h8L3 : u ^ 3 ≤ 8 * L ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) hL_ge 3; linarith
      have hmul : 32 * (r * H ^ 2) < u ^ 3 :=
        (by rw [hu_sq]; ring : 32 * (r * H ^ 2) = 32 * H * u ^ 2).trans_lt
          ((mul_lt_mul_of_pos_right h32H_lt_u (by positivity)).trans_eq (by ring))
      linarith
    change 4 * (N / L ^ 3) < N / (r * H ^ 2)
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    exact (by ring : 4 * N * (r * H ^ 2) = N * (4 * (r * H ^ 2))).trans_lt
      (mul_lt_mul_of_pos_left h4rH2_lt_L3 hN_pos)
  have h3_le_NM : 3 ≤ N / M := by
    rw [le_div_iff₀ (primorialDenom_pos_real z)]
    have h6T_le_N : 6 * T ≤ N := by
      rw [hT_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hrH2 : 6 ≤ r * H ^ 2 := by have := one_le_pow₀ hH1 (n := 2); nlinarith
      nlinarith
    linarith
  have hN_le_M2 : N ≤ M ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (primorialTarget_pos z).le hT_le_M 2)
    rw [primorialTarget_def, div_pow, le_div_iff₀ (by positivity)]
    exact (by ring : N * (r * H ^ 2) ^ 2 = N * (r ^ 2 * H ^ 4)).trans_le
      ((mul_le_mul_of_nonneg_left (by linarith) hN_pos.le).trans_eq (sq N).symm)
  exact ⟨hN3, by linarith, hL_ge, hL_le, hr_quarter_T, hT_le_M, hM_le_2T, h4r_lt_Q0, h4Q0_lt_T,
    h3_le_NM, hN_le_M2⟩

/-- Eventual admissibility of the major-arc approximant $1 / r(z)$ at scale
$Q_0 = N / (\log N)^3$, together with the $O(N / \log N)$ upper bound on the displacement term. -/
theorem eventually_primorial_main_approx :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N : ℝ := (primorialLength z : ℝ); let r : ℕ := primorialModulus z
      let M : ℝ := (primorialDenom z : ℝ); let Q₀ : ℝ := N / Real.log N ^ 3
      3 ≤ N ∧ 1 ≤ r ∧ (r : ℝ) ≤ Q₀ ∧ |(1 : ℝ) / ((r : ℝ) * M)| ≤ 1 / ((r : ℝ) * Q₀) ∧
        N / Real.sqrt ((r.totient : ℝ) * max 1 (N * (1 / ((r : ℝ) * M)))) ≤
          2 * (N / Real.log N) := by
  filter_upwards [eventually_primorial_asymptotic_bounds] with z hz
  obtain ⟨hN3, _, _, hL_le, _, hT_le_M, hM_le_2T, h4r_lt_Q0, h4Q0_lt_T, _, _⟩ := hz
  dsimp only
  have hr_pos := primorialModulus_pos_real z; have hH_pos := primorialTotientRatio_pos z
  have hM_pos := primorialDenom_pos_real z
  have hL_pos : 0 < Real.log (primorialLength z : ℝ) := Real.log_pos (by linarith)
  set Q₀ : ℝ := (primorialLength z : ℝ) / Real.log (primorialLength z : ℝ) ^ 3
  have hQ0_pos : 0 < Q₀ := by positivity
  have hQ0_le_M : Q₀ ≤ (primorialDenom z : ℝ) :=
    (by linarith : Q₀ ≤ primorialTarget z).trans hT_le_M
  refine ⟨hN3, one_le_primorialModulus z, by linarith, ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (mul_pos hr_pos hQ0_pos)
      (mul_le_mul_of_nonneg_left hQ0_le_M hr_pos.le)
  · set B : ℝ := max 1 ((primorialLength z : ℝ) *
        (1 / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ))))
    have hB_ge : (primorialLength z : ℝ) /
        ((primorialModulus z : ℝ) * (primorialDenom z : ℝ)) ≤ B := by simp [B, div_eq_mul_inv]
    have hNHM : (primorialModulus z : ℝ) * primorialTotientRatio z / 2 ≤
        (primorialLength z : ℝ) / (primorialTotientRatio z * (primorialDenom z : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hH_pos hM_pos)]
      have hHM : primorialTotientRatio z * (primorialDenom z : ℝ) ≤
          2 * (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * primorialTotientRatio z) :=
        (mul_le_mul_of_nonneg_left hM_le_2T hH_pos.le).trans_eq
          (by rw [primorialTarget_def]; field_simp [hr_pos.ne', hH_pos.ne'])
      exact (mul_le_mul_of_nonneg_left hHM (by positivity)).trans_eq
        (by field_simp [hr_pos.ne', hH_pos.ne'])
    have hphiB_ge : Real.log (primorialLength z : ℝ) ^ 2 / 4 ≤
        ((primorialModulus z).totient : ℝ) * B := by
      have hL2 : Real.log (primorialLength z : ℝ) ^ 2 ≤
          (primorialModulus z : ℝ) * primorialTotientRatio z :=
        (pow_le_pow_left₀ hL_pos.le hL_le 2).trans_eq (primorialScale_sq z)
      calc Real.log (primorialLength z : ℝ) ^ 2 / 4
          ≤ (primorialModulus z : ℝ) * primorialTotientRatio z / 2 := by nlinarith
        _ ≤ (primorialLength z : ℝ) / (primorialTotientRatio z * (primorialDenom z : ℝ)) := hNHM
        _ = ((primorialModulus z).totient : ℝ) *
              ((primorialLength z : ℝ) /
                ((primorialModulus z : ℝ) * (primorialDenom z : ℝ))) := by
            rw [primorialTotient_eq_div z]; field_simp [hr_pos.ne', hH_pos.ne', hM_pos.ne']
        _ ≤ ((primorialModulus z).totient : ℝ) * B :=
            mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg _)
    have hsqrt_ge : Real.log (primorialLength z : ℝ) / 2 ≤
        Real.sqrt (((primorialModulus z).totient : ℝ) * B) :=
      (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hL_pos.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le] :
        Real.log (primorialLength z : ℝ) / 2 =
          Real.sqrt (Real.log (primorialLength z : ℝ) ^ 2 / 4)).trans_le
        (Real.sqrt_le_sqrt hphiB_ge)
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsqrt_ge).trans_eq
      (by ring)
private lemma eq_of_div_eq_of_isCoprime {a b : ℤ} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (q : ℤ))
    (heq : (a : ℝ) / (p : ℝ) = (b : ℝ) / (q : ℝ)) : a = b ∧ p = q := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmulZ : a * (q : ℤ) = b * (p : ℤ) := by
    exact_mod_cast (div_eq_div_iff hp_pos.ne' hq_pos.ne').mp heq
  have hpq : p = q := Nat.dvd_antisymm
    (Int.ofNat_dvd.mp (ha.symm.dvd_of_dvd_mul_left ⟨b, by linarith⟩))
    (Int.ofNat_dvd.mp (hb.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
  subst hpq; exact ⟨mul_right_cancel₀ (by omega : (p : ℤ) ≠ 0) hmulZ, rfl⟩
private lemma one_div_mul_le_abs_sub_of_div_ne {a b : ℤ} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hne : (a : ℝ) / (p : ℝ) ≠ (b : ℝ) / (q : ℝ)) :
    1 / ((p : ℝ) * (q : ℝ)) ≤ |(a : ℝ) / (p : ℝ) - (b : ℝ) / (q : ℝ)| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul_ne : a * (q : ℤ) ≠ (p : ℤ) * b := fun heq ↦ hne <| by
    rw [div_eq_div_iff hp_pos.ne' hq_pos.ne']
    have hR : (a : ℝ) * (q : ℝ) = (p : ℝ) * (b : ℝ) := by exact_mod_cast heq
    linarith
  have habsR : (1 : ℝ) ≤ |(a : ℝ) * (q : ℝ) - (p : ℝ) * (b : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmul_ne)
  rw [div_sub_div _ _ hp_pos.ne' hq_pos.ne', abs_div, abs_of_pos (mul_pos hp_pos hq_pos)]
  exact div_le_div_of_nonneg_right habsR (mul_pos hp_pos hq_pos).le

/-- Eventual uniqueness of the admissible major-arc approximant $1 / r(z)$ at scale
$Q_0 = N / (\log N)^3$. -/
theorem eventually_unique_primorial_main_approx :
    ∀ᶠ z : ℕ in Filter.atTop,
      let N : ℝ := (primorialLength z : ℝ); let Q₀ : ℝ := N / Real.log N ^ 3
      ∀ ⦃b : ℤ⦄ ⦃s : ℕ⦄, IsCoprime b (s : ℤ) → 1 ≤ s → (s : ℝ) ≤ Q₀ →
        |primorialPhase z - (b : ℝ) / (s : ℝ)| ≤ 1 / ((s : ℝ) * Q₀) →
        b = 1 ∧ s = primorialModulus z := by
  filter_upwards [eventually_primorial_asymptotic_bounds] with z hz
  dsimp only; intro b s hcop hs1 hsQ0 happrox
  obtain ⟨_, _, _, _, _, hT_le_M, _, h4r_lt_Q0, h4Q0_lt_T, _, _⟩ := hz
  set r : ℕ := primorialModulus z; set M : ℝ := (primorialDenom z : ℝ)
  set Q₀ : ℝ := (primorialLength z : ℝ) / Real.log (primorialLength z : ℝ) ^ 3
  have hr1 : 1 ≤ r := one_le_primorialModulus z
  have hr_pos : (0 : ℝ) < r := primorialModulus_pos_real z
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hQ0_pos : 0 < Q₀ := by linarith
  have hM_pos : 0 < M := primorialDenom_pos_real z
  have heq_div : (b : ℝ) / (s : ℝ) = ((1 : ℤ) : ℝ) / (r : ℝ) := by
    by_contra hne
    have hgap := one_div_mul_le_abs_sub_of_div_ne hs1 hr1 hne
    have hphase : primorialPhase z - ((1 : ℤ) : ℝ) / (r : ℝ) = 1 / ((r : ℝ) * M) := by
      rw [primorialPhase_eq_inv_add z]; push_cast; ring
    have htri : |(b : ℝ) / (s : ℝ) - ((1 : ℤ) : ℝ) / (r : ℝ)| ≤
        1 / ((s : ℝ) * Q₀) + 1 / ((r : ℝ) * M) :=
      ((by ring_nf : |(b : ℝ) / (s : ℝ) - ((1 : ℤ) : ℝ) / (r : ℝ)| =
          |(primorialPhase z - ((1 : ℤ) : ℝ) / (r : ℝ)) -
            (primorialPhase z - (b : ℝ) / (s : ℝ))|).trans_le (abs_sub _ _)).trans
        (by rw [hphase, abs_of_pos (by positivity)]; linarith)
    have hle := mul_le_mul_of_nonneg_left (hgap.trans htri) (mul_pos hr_pos hs_pos).le
    have h1 : (r : ℝ) * (s : ℝ) * (1 / ((s : ℝ) * (r : ℝ))) = 1 := by
      field_simp [hr_pos.ne', hs_pos.ne']
    have h2 : (r : ℝ) * (s : ℝ) * (1 / ((s : ℝ) * Q₀) + 1 / ((r : ℝ) * M)) =
        (r : ℝ) / Q₀ + (s : ℝ) / M := by
      field_simp [hr_pos.ne', hs_pos.ne', hQ0_pos.ne', hM_pos.ne']
    have hrQ0 : (r : ℝ) / Q₀ < 1 / 4 := (div_lt_iff₀ hQ0_pos).mpr (by linarith)
    have hsM : (s : ℝ) / M < 1 / 4 := (div_lt_iff₀ hM_pos).mpr (by linarith)
    linarith
  exact eq_of_div_eq_of_isCoprime hs1 hr1 hcop isCoprime_one_left heq_div

/-- Divergence of the ratio of Bachman's displacement bound (evaluated at the unique admissible
approximant $1 / r(z)$) to $N(z) / \log N(z)$ as $z \to \infty$. -/
theorem tendsto_bachman_displacement_ratio_atTop :
    Filter.Tendsto (fun z : ℕ ↦
      let N : ℝ := (primorialLength z : ℝ); let r : ℕ := primorialModulus z
      let B : ℝ := max 1 (N * |primorialPhase z - 1 / (r : ℝ)|)
      (N / Real.log N + N / Real.sqrt ((r.totient : ℝ) * B) * Real.sqrt (Real.log (2 * B))) /
        (N / Real.log N))
      Filter.atTop Filter.atTop := by
  have hlow : ∀ᶠ z : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * Real.sqrt (Real.log (primorialTotientRatio z)) ≤
        (let N : ℝ := (primorialLength z : ℝ); let r : ℕ := primorialModulus z
        let B : ℝ := max 1 (N * |primorialPhase z - 1 / (r : ℝ)|)
        (N / Real.log N + N / Real.sqrt ((r.totient : ℝ) * B) * Real.sqrt (Real.log (2 * B))) /
          (N / Real.log N)) := by
    filter_upwards [eventually_primorial_asymptotic_bounds,
      tendsto_primorialTotientRatio_atTop.eventually_ge_atTop 2] with z hz hH2
    obtain ⟨hN3, _, hL_ge, _, _, hT_le_M, hM_le_2T, _, _, _, _⟩ := hz
    dsimp only
    have hr_pos := primorialModulus_pos_real z; have hM_pos := primorialDenom_pos_real z
    have hH_pos := primorialTotientRatio_pos z; have hN_pos := primorialLength_pos_real z
    set L : ℝ := Real.log (primorialLength z : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    set B : ℝ := max 1 ((primorialLength z : ℝ) *
      |primorialPhase z - 1 / (primorialModulus z : ℝ)|)
    have hbeta : |primorialPhase z - 1 / (primorialModulus z : ℝ)| =
        1 / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ)) := by
      rw [primorialPhase_eq_inv_add z, add_sub_cancel_left, abs_of_pos (by positivity)]
    have hNrM_ge : primorialTotientRatio z ^ 2 / 2 ≤
        (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ)) := by
      have h1 := div_le_div_of_nonneg_left hN_pos.le (mul_pos hr_pos hM_pos)
        (mul_le_mul_of_nonneg_left hM_le_2T hr_pos.le)
      have h2 : (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * (2 * primorialTarget z)) =
          primorialTotientRatio z ^ 2 / 2 := by
        rw [primorialTarget_def]; field_simp [hN_pos.ne', hr_pos.ne', hH_pos.ne']
      rwa [h2] at h1
    have hB_eq : B =
        (primorialLength z : ℝ) / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ)) := by
      dsimp [B]; rw [hbeta, mul_one_div, max_eq_right (by nlinarith)]
    have h2B_ge_H : primorialTotientRatio z ≤ 2 * B := by rw [hB_eq]; nlinarith
    have hphiB_le : ((primorialModulus z).totient : ℝ) * B ≤ primorialScale z ^ 2 := by
      rw [primorialTotient_eq_div z, hB_eq, primorialScale_sq z]
      have hNHM := div_le_div_of_nonneg_left hN_pos.le (mul_pos hH_pos (primorialTarget_pos z))
        (mul_le_mul_of_nonneg_left hT_le_M hH_pos.le)
      have hNHT : (primorialLength z : ℝ) / (primorialTotientRatio z * primorialTarget z) =
          (primorialModulus z : ℝ) * primorialTotientRatio z := by
        rw [primorialTarget_def]; field_simp [hN_pos.ne', hr_pos.ne', hH_pos.ne']
      exact (by field_simp [hr_pos.ne', hH_pos.ne', hM_pos.ne'] :
        ((primorialModulus z : ℝ) / primorialTotientRatio z) *
          ((primorialLength z : ℝ) / ((primorialModulus z : ℝ) * (primorialDenom z : ℝ))) =
          (primorialLength z : ℝ) / (primorialTotientRatio z * (primorialDenom z : ℝ))).trans_le
        (hNHM.trans_eq hNHT)
    have hsqrt_le : Real.sqrt (((primorialModulus z).totient : ℝ) * B) ≤ 2 * L :=
      (Real.sqrt_le_sqrt hphiB_le).trans ((Real.sqrt_sq (by linarith)).trans_le (by linarith))
    have hphiB_pos : 0 < Real.sqrt (((primorialModulus z).totient : ℝ) * B) := by
      rw [hB_eq]
      have : (0 : ℝ) < (primorialModulus z).totient :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (one_le_primorialModulus z))
      positivity
    have hlog_mono : Real.sqrt (Real.log (primorialTotientRatio z)) ≤
        Real.sqrt (Real.log (2 * B)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hH_pos h2B_ge_H)
    have hNL_pos : 0 < (primorialLength z : ℝ) / L := div_pos hN_pos hL_pos
    calc (1 / 2 : ℝ) * Real.sqrt (Real.log (primorialTotientRatio z))
        = ((primorialLength z : ℝ) / (2 * L) *
            Real.sqrt (Real.log (primorialTotientRatio z))) /
            ((primorialLength z : ℝ) / L) := by field_simp [hN_pos.ne', hL_pos.ne']
      _ ≤ ((primorialLength z : ℝ) / Real.sqrt (((primorialModulus z).totient : ℝ) * B) *
            Real.sqrt (Real.log (2 * B))) / ((primorialLength z : ℝ) / L) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_left hN_pos.le hphiB_pos hsqrt_le) hlog_mono
              (Real.sqrt_nonneg _) (by positivity)) hNL_pos.le
      _ ≤ ((primorialLength z : ℝ) / L +
            (primorialLength z : ℝ) / Real.sqrt (((primorialModulus z).totient : ℝ) * B) *
              Real.sqrt (Real.log (2 * B))) / ((primorialLength z : ℝ) / L) :=
          div_le_div_of_nonneg_right (by linarith) hNL_pos.le
  exact Filter.tendsto_atTop_mono' Filter.atTop hlow (Filter.Tendsto.const_mul_atTop
    (by positivity) (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_primorialTotientRatio_atTop)))

/-! ### Denominator dichotomy and $R$-form order separation -/

private lemma primorialPhase_denom_dichotomy_all (z : ℕ) {b : ℤ} {q : ℕ}
    (hq1 : 1 ≤ q) (hcop : IsCoprime b (q : ℤ))
    (happrox : |primorialPhase z - (b : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    q ≤ 2 * primorialModulus z ∨
      ((primorialDenom z : ℝ) / 2 < (q : ℝ) ∧ q ≤ primorialDenom z) := by
  set r : ℕ := primorialModulus z; set M : ℕ := primorialDenom z
  set a_z : ℤ := (((M + 1) / r : ℕ) : ℤ)
  have hr1 : 1 ≤ r := one_le_primorialModulus z; have hM1 : 1 ≤ M := one_le_primorialDenom z
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hr_pos : (0 : ℝ) < r := primorialModulus_pos_real z
  have hM_pos : (0 : ℝ) < M := primorialDenom_pos_real z
  have hphase_eq : primorialPhase z = (a_z : ℝ) / (M : ℝ) := by
    rw [primorialPhase_def]; push_cast [a_z]; rfl
  by_cases heq_alpha : (b : ℝ) / (q : ℝ) = primorialPhase z
  · right
    have hqM : q = M := (eq_of_div_eq_of_isCoprime hq1 hM1 hcop
      (isCoprime_primorialPhase_num_den z) (heq_alpha.trans hphase_eq)).2
    subst hqM; exact ⟨by linarith, le_rfl⟩
  · have hgap_M : 1 / ((M : ℝ) * (q : ℝ)) ≤ |primorialPhase z - (b : ℝ) / (q : ℝ)| := by
      rw [hphase_eq]; exact one_div_mul_le_abs_sub_of_div_ne hM1 hq1 (Ne.symm heq_alpha)
    have hq_le_M_real : (q : ℝ) ≤ (M : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hgap_M.trans happrox)
        (mul_pos hM_pos (sq_pos_of_pos hq_pos)).le
      have h1 : (M : ℝ) * (q : ℝ) ^ 2 * (1 / ((M : ℝ) * (q : ℝ))) = (q : ℝ) := by
        field_simp [hM_pos.ne', hq_pos.ne']
      have h2 : (M : ℝ) * (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) = (M : ℝ) := by field_simp [hq_pos.ne']
      linarith
    have hq_le_M : q ≤ M := by exact_mod_cast hq_le_M_real
    rcases le_or_gt q (2 * r) with hq2r | hq2r
    · exact Or.inl hq2r
    · right; refine ⟨?_, hq_le_M⟩
      have hne_r : (b : ℝ) / (q : ℝ) ≠ ((1 : ℤ) : ℝ) / (r : ℝ) := fun heq_r ↦ by
        have := (eq_of_div_eq_of_isCoprime hq1 hr1 hcop isCoprime_one_left heq_r).2; omega
      have hgap_r := one_div_mul_le_abs_sub_of_div_ne hq1 hr1 hne_r
      have hphase_r : primorialPhase z - ((1 : ℤ) : ℝ) / (r : ℝ) = 1 / ((r : ℝ) * (M : ℝ)) := by
        rw [primorialPhase_eq_inv_add z]; push_cast; ring
      have htri : |(b : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (r : ℝ)| ≤
          1 / (q : ℝ) ^ 2 + 1 / ((r : ℝ) * (M : ℝ)) :=
        ((by ring_nf : |(b : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (r : ℝ)| =
            |(primorialPhase z - ((1 : ℤ) : ℝ) / (r : ℝ)) -
              (primorialPhase z - (b : ℝ) / (q : ℝ))|).trans_le (abs_sub _ _)).trans
          (by rw [hphase_r, abs_of_pos (by positivity)]; linarith)
      have hmul := mul_le_mul_of_nonneg_left (hgap_r.trans htri) (mul_pos hr_pos hq_pos).le
      have h1 : (r : ℝ) * (q : ℝ) * (1 / ((q : ℝ) * (r : ℝ))) = 1 := by
        field_simp [hr_pos.ne', hq_pos.ne']
      have h2 : (r : ℝ) * (q : ℝ) * (1 / (q : ℝ) ^ 2 + 1 / ((r : ℝ) * (M : ℝ))) =
          (r : ℝ) / (q : ℝ) + (q : ℝ) / (M : ℝ) := by
        field_simp [hr_pos.ne', hq_pos.ne', hM_pos.ne']
      have h2rq : 2 * (r : ℝ) < q := by exact_mod_cast hq2r
      have hrq_lt : (r : ℝ) / (q : ℝ) < 1 / 2 :=
        (div_lt_div_iff₀ hq_pos two_pos).mpr (by linarith)
      have hqM_gt : (1 : ℝ) / 2 < (q : ℝ) / (M : ℝ) := by linarith
      rw [div_lt_div_iff₀ two_pos hM_pos] at hqM_gt; linarith

/-- Denominator dichotomy for $\alpha(z)$: eventually in $z$, every reduced fraction $b / q$ with
$|\alpha(z) - b / q| \le q^{-2}$ satisfies $q \le 2 r(z)$ or $M(z) / 2 < q \le M(z)$. -/
theorem eventually_primorialPhase_denom_dichotomy :
    ∀ᶠ z : ℕ in Filter.atTop, ∀ ⦃b : ℤ⦄ ⦃q : ℕ⦄, 1 ≤ q → IsCoprime b (q : ℤ) →
      |primorialPhase z - (b : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      q ≤ 2 * primorialModulus z ∨
        ((primorialDenom z : ℝ) / 2 < (q : ℝ) ∧ q ≤ primorialDenom z) :=
  Filter.Eventually.of_forall fun z _ _ hq1 hcop happrox ↦
    primorialPhase_denom_dichotomy_all z hq1 hcop happrox

/-- Admissibility of $(a_0, q, R) = ((M(z)+1)/r(z), M(z), N(z)/M(z))$ and $O(N(z)/\log N(z))$
bound on the double-logarithmic minor-arc expression. -/
theorem eventually_primorial_R_approx_and_robles_le :
    ∃ C₀ > 0, ∀ᶠ z : ℕ in Filter.atTop,
      let N : ℝ := (primorialLength z : ℝ); let r : ℕ := primorialModulus z
      let M : ℕ := primorialDenom z; let a₀ : ℤ := (((M + 1) / r : ℕ) : ℤ)
      let R : ℝ := N / (M : ℝ)
      3 ≤ N ∧ IsCoprime a₀ (M : ℤ) ∧ |primorialPhase z - (a₀ : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) ^ 2 ∧
        3 ≤ R ∧ R ≤ (M : ℝ) ∧ (M : ℝ) ≤ N / R ∧
        N / Real.log N + N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R))) ≤
          C₀ * (N / Real.log N) := by
  refine ⟨5, by positivity, ?_⟩
  filter_upwards [eventually_primorial_asymptotic_bounds,
    tendsto_log_primorialModulus_atTop.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 3] with z hz hlogr4 hz3
  obtain ⟨hN3, _, _, hL_le, _, hT_le_M, hM_le_2T, _, _, h3_le_R, hN_le_M2⟩ := hz
  dsimp only
  have hr_pos := primorialModulus_pos_real z; have hM_pos := primorialDenom_pos_real z
  have hN_pos := primorialLength_pos_real z; have hH_pos := primorialTotientRatio_pos z
  set L : ℝ := Real.log (primorialLength z : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set R : ℝ := (primorialLength z : ℝ) / (primorialDenom z : ℝ)
  have hR_le_M : R ≤ (primorialDenom z : ℝ) := (div_le_iff₀ hM_pos).mpr (by nlinarith)
  have hM_le_NR : (primorialDenom z : ℝ) ≤ (primorialLength z : ℝ) / R := by
    have : (primorialLength z : ℝ) / R = (primorialDenom z : ℝ) := by
      dsimp [R]; field_simp [hN_pos.ne', hM_pos.ne']
    linarith
  refine ⟨hN3, isCoprime_primorialPhase_num_den z, ?_, h3_le_R, hR_le_M, hM_le_NR, ?_⟩
  · rw [primorialPhase_def, Int.cast_natCast, sub_self, abs_zero]; positivity
  · have hR_le : R ≤ (primorialModulus z : ℝ) * primorialTotientRatio z ^ 2 :=
      (div_le_div_of_nonneg_left hN_pos.le (primorialTarget_pos z) hT_le_M).trans_eq
        (primorialLength_div_target z)
    have hr6 : (6 : ℝ) ≤ primorialModulus z := by
      rw [primorialModulus_def]
      exact_mod_cast ((by decide : primorial 3 = 6) ▸ primorial_mono hz3)
    have h3R_le_r4 : 3 * R ≤ (primorialModulus z : ℝ) ^ 4 := by
      have h1 : R ≤ (primorialModulus z : ℝ) ^ 3 :=
        hR_le.trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hH_pos.le (primorialTotientRatio_le_modulus z) 2) hr_pos.le).trans_eq
          (by ring))
      nlinarith
    have hlog3R_le : Real.log (3 * R) ≤ Real.log (primorialModulus z : ℝ) ^ 2 := by
      have h1 : Real.log (3 * R) ≤ 4 * Real.log (primorialModulus z : ℝ) :=
        (Real.log_le_log (by positivity) h3R_le_r4).trans_eq (by rw [Real.log_pow]; norm_num)
      nlinarith
    have hloglog_le : Real.log (Real.log (3 * R)) ≤ 4 * primorialTotientRatio z := by
      have h1 : Real.log (Real.log (3 * R)) ≤ 2 * Real.log (Real.log (primorialModulus z : ℝ)) :=
        (Real.log_le_log (Real.log_pos (by linarith)) hlog3R_le).trans_eq
          (by rw [Real.log_pow]; norm_num)
      linarith [log_log_primorialModulus_le_two_mul hz3]
    have hsqrt_ll : Real.sqrt (Real.log (Real.log (3 * R))) ≤
        2 * Real.sqrt (primorialTotientRatio z) :=
      (Real.sqrt_le_sqrt hloglog_le).trans_eq (by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq two_pos.le])
    have hR_ge : L ^ 2 * primorialTotientRatio z / 4 ≤ R := by
      have hR_ge1 : (primorialModulus z : ℝ) * primorialTotientRatio z ^ 2 / 2 ≤ R :=
        (by rw [primorialTarget_def]; field_simp [hN_pos.ne', hr_pos.ne', hH_pos.ne'] :
          (primorialModulus z : ℝ) * primorialTotientRatio z ^ 2 / 2 =
            (primorialLength z : ℝ) / (2 * primorialTarget z)).trans_le
          (div_le_div_of_nonneg_left hN_pos.le hM_pos hM_le_2T)
      have hL2 : L ^ 2 ≤ (primorialModulus z : ℝ) * primorialTotientRatio z :=
        (pow_le_pow_left₀ hL_pos.le hL_le 2).trans_eq (primorialScale_sq z)
      nlinarith
    have hsqrtR_ge : L * Real.sqrt (primorialTotientRatio z) / 2 ≤ Real.sqrt R :=
      (by rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le] :
        L * Real.sqrt (primorialTotientRatio z) / 2 =
          Real.sqrt (L ^ 2 * primorialTotientRatio z / 4)).trans_le (Real.sqrt_le_sqrt hR_ge)
    have hsqrtH_pos : 0 < Real.sqrt (primorialTotientRatio z) := Real.sqrt_pos.mpr hH_pos
    have hterm_le : (primorialLength z : ℝ) / Real.sqrt R *
        Real.sqrt (Real.log (Real.log (3 * R))) ≤ 4 * ((primorialLength z : ℝ) / L) :=
      (mul_le_mul (div_le_div_of_nonneg_left hN_pos.le (by positivity) hsqrtR_ge) hsqrt_ll
        (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by field_simp [hL_pos.ne', hsqrtH_pos.ne']; ring)
    linarith

private lemma three_lt_log_of_twenty_one_le {s : ℝ} (hs : 21 ≤ s) : 3 < Real.log s :=
  (Real.log_exp 3).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 3) (exp_three_lt_twenty_one.trans_le hs))
private lemma log_div_log_le_exp_sub_div_three {s t : ℝ} (hs : 21 ≤ s) (hst : s ≤ t) :
    Real.log t / Real.log s ≤ Real.exp ((Real.log t - Real.log s) / 3) := by
  have hx3 : 3 < Real.log s := three_lt_log_of_twenty_one_le hs
  have hx_pos : 0 < Real.log s := by linarith
  have hd_nn : 0 ≤ Real.log t - Real.log s := sub_nonneg.mpr (Real.log_le_log (by linarith) hst)
  have h1 : Real.log t / Real.log s = 1 + (Real.log t - Real.log s) / Real.log s := by
    field_simp [hx_pos.ne']; ring
  have h2 : (Real.log t - Real.log s) / Real.log s ≤ (Real.log t - Real.log s) / 3 :=
    div_le_div_of_nonneg_left hd_nn three_pos hx3.le
  exact (h1.trans_le (add_le_add_right h2 1)).trans
    (by rw [add_comm]; exact Real.add_one_le_exp _)
private lemma log_rpow_three_halves_div_sqrt_anti {s t : ℝ} (hs : 21 ≤ s) (hst : s ≤ t) :
    Real.log t ^ ((3 : ℝ) / 2) / Real.sqrt t ≤ Real.log s ^ ((3 : ℝ) / 2) / Real.sqrt s := by
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have hx_pos : 0 < Real.log s := zero_lt_three.trans (three_lt_log_of_twenty_one_le hs)
  have hy_nn : 0 ≤ Real.log t := hx_pos.le.trans (Real.log_le_log hs_pos hst)
  have hcube : (Real.log t / Real.log s) ^ 3 ≤ t / s := by
    refine (pow_le_pow_left₀ (by positivity)
      (log_div_log_le_exp_sub_div_three hs hst) 3).trans_eq ?_
    rw [← Real.exp_nat_mul]
    have h3 : (3 : ℕ) * ((Real.log t - Real.log s) / 3) = Real.log t - Real.log s := by
      push_cast; ring
    rw [h3, Real.exp_sub, Real.exp_log ht_pos, Real.exp_log hs_pos]
  have hdiv_cube : Real.log t ^ 3 / t ≤ Real.log s ^ 3 / s := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hs_pos] at hcube
    rw [div_le_div_iff₀ ht_pos hs_pos]; nlinarith
  have hrw : ∀ u : ℝ, 1 ≤ u →
      Real.log u ^ ((3 : ℝ) / 2) / Real.sqrt u = Real.sqrt ((Real.log u) ^ 3 / u) := fun u hu ↦ by
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
    rw [Real.sqrt_div (pow_nonneg hlu 3), Real.sqrt_eq_rpow ((Real.log u) ^ 3),
      ← Real.rpow_natCast (Real.log u) 3, ← Real.rpow_mul hlu]; norm_num
  rw [hrw t (by linarith), hrw s (by linarith)]; exact Real.sqrt_le_sqrt hdiv_cube
private lemma sqrt_log_mul_log_log_div_sqrt_anti {s t : ℝ} (hs : 21 ≤ s) (hst : s ≤ t) :
    Real.sqrt (Real.log t * Real.log (Real.log t)) / Real.sqrt t ≤
      Real.sqrt (Real.log s * Real.log (Real.log s)) / Real.sqrt s := by
  set x : ℝ := Real.log s; set y : ℝ := Real.log t
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have hx3 : 3 < x := three_lt_log_of_twenty_one_le hs; have hx_pos : 0 < x := by linarith
  have hxy : x ≤ y := Real.log_le_log hs_pos hst; have hy_pos : 0 < y := by linarith
  have hlogx_gt1 : 1 < Real.log x := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogy_ge : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hlogy_pos : 0 < Real.log y := by linarith
  set d : ℝ := y - x
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hxy
  have hlogy_le : Real.log y / Real.log x ≤ Real.exp (d / 3) := by
    have hdiff : Real.log y - Real.log x ≤ d / 3 := by
      rw [← Real.log_div hy_pos.ne' hx_pos.ne']
      calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = d / x := by dsimp [d]; field_simp [hx_pos.ne']
        _ ≤ d / 3 := div_le_div_of_nonneg_left hd_nn three_pos hx3.le
    have hquot : (Real.log y - Real.log x) / Real.log x ≤ d / 3 :=
      (div_le_self (sub_nonneg.mpr hlogy_ge) hlogx_gt1.le).trans hdiff
    have h1 : Real.log y / Real.log x = 1 + (Real.log y - Real.log x) / Real.log x := by
      field_simp [hlogx_pos.ne']; ring
    exact (h1.trans_le (add_le_add_right hquot 1)).trans
      (by rw [add_comm]; exact Real.add_one_le_exp (d / 3))
  have hprod_le : (y / x) * (Real.log y / Real.log x) ≤ t / s := by
    calc (y / x) * (Real.log y / Real.log x)
        ≤ Real.exp (d / 3) * Real.exp (d / 3) :=
          mul_le_mul (log_div_log_le_exp_sub_div_three hs hst) hlogy_le
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * d / 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
      _ = t / s := by dsimp [d]; rw [Real.exp_sub, Real.exp_log ht_pos, Real.exp_log hs_pos]
  have hdiv : (y * Real.log y) / t ≤ (x * Real.log x) / s := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hs_pos] at hprod_le
    rw [div_le_div_iff₀ ht_pos hs_pos]; nlinarith
  rw [← Real.sqrt_div (by positivity), ← Real.sqrt_div (by positivity)]
  exact Real.sqrt_le_sqrt hdiv
private lemma bachman_R_rhs_ge_of_bounds {N L r H K R : ℝ}
    (hN_pos : 0 < N) (hL_pos : 0 < L) (hr_pos : 0 < r) (hH1 : 1 ≤ H) (hK_pos : 0 < K)
    (hH_K : H ≤ K * Real.log (Real.log r)) (hlogr_ge1 : 1 ≤ Real.log r)
    (hlogr2_le_32L : Real.log r ^ 2 ≤ 32 * L)
    (hsqrt_Rstar : Real.sqrt (2 * r * H ^ 2) ≤ 4 * L * Real.sqrt H)
    (hR3 : 3 ≤ R) (hR_le : R ≤ 2 * r * H ^ 2) :
    min (1 / 640) (1 / (4 * Real.sqrt K)) * ((N / L) * Real.sqrt (Real.log r)) ≤
      N / L + N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R)) := by
  set Rstar : ℝ := 2 * r * H ^ 2
  have hH_pos : 0 < H := zero_lt_one.trans_le hH1; have hNL_nn : 0 ≤ N / L := by positivity
  rcases lt_or_ge R 21 with hR21 | hR21
  · have hsqrtR_le5 : Real.sqrt R ≤ 5 := (Real.sqrt_le_left (by positivity)).mpr (by linarith)
    have hlog3_gt : (13 : ℝ) / 12 < Real.log 3 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 / 3)
      rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at h1
      linarith [Real.exp_one_lt_d9]
    have hloglog3_ge : (1 / 16 : ℝ) ≤ Real.log (Real.log 3) := by
      have hlog3_pos : 0 < Real.log 3 := by linarith
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog3_pos); rw [Real.log_inv] at h2
      have hinv : (Real.log 3)⁻¹ < 12 / 13 := by
        rw [inv_eq_one_div, div_lt_div_iff₀ hlog3_pos (by norm_num)]; linarith
      linarith
    have hprod_ge : (1 / 16 : ℝ) ≤ Real.log R * Real.log (Real.log R) := by
      have hlR : Real.log 3 ≤ Real.log R := Real.log_le_log three_pos hR3
      have hllR := Real.log_le_log (by linarith) hlR; nlinarith
    have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt (Real.log R * Real.log (Real.log R)) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)],
        show ((1 / 4 : ℝ) ^ 2) = 1 / 16 by norm_num]
      exact Real.sqrt_le_sqrt hprod_ge
    have hsecond_ge : (1 / 20 : ℝ) * N ≤
        N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R)) :=
      (by ring : (1 / 20 : ℝ) * N = N / 5 * (1 / 4)).trans_le
        (mul_le_mul (div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr (by linarith))
          hsqrtR_le5) hsqrt_ge (by positivity) (by positivity))
    have hsqrt_le_32L : Real.sqrt (Real.log r) ≤ 32 * L := by
      have h1 : Real.sqrt (Real.log r) ≤ Real.log r := by
        nlinarith [Real.sq_sqrt (zero_le_one.trans hlogr_ge1), Real.sqrt_nonneg (Real.log r)]
      nlinarith
    calc min (1 / 640) (1 / (4 * Real.sqrt K)) * ((N / L) * Real.sqrt (Real.log r))
        ≤ (1 / 640) * ((N / L) * (32 * L)) :=
          mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left hsqrt_le_32L hNL_nn)
            (by positivity) (by positivity)
      _ = (1 / 20) * N := by field_simp [hL_pos.ne']; ring
      _ ≤ N / L + N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R)) := by linarith
  · have hRstar_ge_r : r ≤ Rstar := by have := one_le_pow₀ hH1 (n := 2); dsimp [Rstar]; nlinarith
    have hanti := sqrt_log_mul_log_log_div_sqrt_anti hR21 hR_le
    have hl_mono : Real.log r ≤ Real.log Rstar := Real.log_le_log hr_pos hRstar_ge_r
    have hll_mono : Real.log (Real.log r) ≤ Real.log (Real.log Rstar) :=
      Real.log_le_log (zero_lt_one.trans_le hlogr_ge1) hl_mono
    have hll_H : H / K ≤ Real.log (Real.log r) := (div_le_iff₀' hK_pos).mpr hH_K
    have hnum_ge : Real.sqrt (Real.log r) * (Real.sqrt H / Real.sqrt K) ≤
        Real.sqrt (Real.log Rstar * Real.log (Real.log Rstar)) := by
      have h1 : Real.log r * (H / K) ≤ Real.log Rstar * Real.log (Real.log Rstar) :=
        (mul_le_mul hl_mono hll_H (by positivity) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hll_mono (by linarith))
      exact (by rw [Real.sqrt_mul (zero_le_one.trans hlogr_ge1), Real.sqrt_div hH_pos.le] :
        Real.sqrt (Real.log r) * (Real.sqrt H / Real.sqrt K) =
          Real.sqrt (Real.log r * (H / K))).trans_le (Real.sqrt_le_sqrt h1)
    have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
    have hsecond_ge : (1 / (4 * Real.sqrt K)) * ((N / L) * Real.sqrt (Real.log r)) ≤
        N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R)) := by
      calc (1 / (4 * Real.sqrt K)) * ((N / L) * Real.sqrt (Real.log r))
          = N * ((Real.sqrt (Real.log r) * (Real.sqrt H / Real.sqrt K)) /
              (4 * L * Real.sqrt H)) := by field_simp [hL_pos.ne', hsqrtH_pos.ne', hsqrtK_pos.ne']
        _ ≤ N * (Real.sqrt (Real.log Rstar * Real.log (Real.log Rstar)) / Real.sqrt Rstar) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (Real.sqrt_nonneg _) hnum_ge
              (Real.sqrt_pos.mpr (hr_pos.trans_le hRstar_ge_r)) hsqrt_Rstar) hN_pos.le
        _ ≤ N * (Real.sqrt (Real.log R * Real.log (Real.log R)) / Real.sqrt R) :=
            mul_le_mul_of_nonneg_left hanti hN_pos.le
        _ = N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R)) := by ring
    have hnn : 0 ≤ (N / L) * Real.sqrt (Real.log r) := by positivity
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1 / 640) (1 / (4 * Real.sqrt K))) hnn]
private lemma mv_R_rhs_ge_of_bounds {N L r H R : ℝ}
    (hN_pos : 0 < N) (hL_pos : 0 < L) (hr_pos : 0 < r) (hH1 : 1 ≤ H)
    (hlogr_ge1 : 1 ≤ Real.log r) (hlogr2_le_32L : Real.log r ^ 2 ≤ 32 * L)
    (hsqrt_Rstar : Real.sqrt (2 * r * H ^ 2) ≤ 4 * L * Real.sqrt H)
    (hR2 : 2 ≤ R) (hR_le : R ≤ 2 * r * H ^ 2) :
    min (1 / 640) (1 / 4) * ((N / L) * (Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H)) ≤
      N / L + N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2) := by
  set Rstar : ℝ := 2 * r * H ^ 2
  have hH_pos : 0 < H := zero_lt_one.trans_le hH1; have hNL_nn : 0 ≤ N / L := by positivity
  rcases lt_or_ge R 21 with hR21 | hR21
  · have hsqrtR_le5 : Real.sqrt R ≤ 5 := (Real.sqrt_le_left (by positivity)).mpr (by linarith)
    have hlogR_ge : (1 / 2 : ℝ) ≤ Real.log R :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log two_pos hR2)
    have hrpow_ge : (1 / 4 : ℝ) ≤ Real.log R ^ ((3 : ℝ) / 2) :=
      ((by rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
           exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by norm_num) :
         (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2))).trans
        (Real.rpow_le_rpow (by positivity) hlogR_ge (by positivity))
    have hsecond_ge : (1 / 20 : ℝ) * N ≤ N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2) :=
      (by ring : (1 / 20 : ℝ) * N = N / 5 * (1 / 4)).trans_le
        (mul_le_mul (div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr (by linarith))
          hsqrtR_le5) hrpow_ge (by positivity) (by positivity))
    have hfac_le_32L : Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H ≤ 32 * L := by
      have hsqrtH_ge1 : 1 ≤ Real.sqrt H := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH1
      have hrpow_le_sq : Real.log r ^ ((3 : ℝ) / 2) ≤ Real.log r ^ 2 := by
        rw [← Real.rpow_natCast (Real.log r) 2]
        exact Real.rpow_le_rpow_of_exponent_le hlogr_ge1 (by norm_num)
      have hrpow_nn : 0 ≤ Real.log r ^ ((3 : ℝ) / 2) :=
        Real.rpow_nonneg (zero_le_one.trans hlogr_ge1) _
      exact ((div_le_self hrpow_nn hsqrtH_ge1).trans hrpow_le_sq).trans hlogr2_le_32L
    calc min (1 / 640) (1 / 4) * ((N / L) * (Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H))
        ≤ (1 / 640) * ((N / L) * (32 * L)) :=
          mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left hfac_le_32L hNL_nn)
            (by positivity) (by positivity)
      _ = (1 / 20) * N := by field_simp [hL_pos.ne']; ring
      _ ≤ N / L + N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2) := by linarith
  · have hRstar_ge_r : r ≤ Rstar := by have := one_le_pow₀ hH1 (n := 2); dsimp [Rstar]; nlinarith
    have hanti := log_rpow_three_halves_div_sqrt_anti hR21 hR_le
    have hrpow_mono : Real.log r ^ ((3 : ℝ) / 2) ≤ Real.log Rstar ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (zero_le_one.trans hlogr_ge1)
        (Real.log_le_log hr_pos hRstar_ge_r) (by positivity)
    have hrpow_nn : 0 ≤ Real.log Rstar ^ ((3 : ℝ) / 2) :=
      (Real.rpow_nonneg (zero_le_one.trans hlogr_ge1) _).trans hrpow_mono
    have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hsecond_ge : (1 / 4 : ℝ) * ((N / L) * (Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H)) ≤
        N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2) := by
      calc (1 / 4 : ℝ) * ((N / L) * (Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H))
          = N * (Real.log r ^ ((3 : ℝ) / 2) / (4 * L * Real.sqrt H)) := by
            field_simp [hL_pos.ne', hsqrtH_pos.ne']
        _ ≤ N * (Real.log Rstar ^ ((3 : ℝ) / 2) / Real.sqrt Rstar) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ hrpow_nn hrpow_mono
              (Real.sqrt_pos.mpr (hr_pos.trans_le hRstar_ge_r)) hsqrt_Rstar) hN_pos.le
        _ ≤ N * (Real.log R ^ ((3 : ℝ) / 2) / Real.sqrt R) :=
            mul_le_mul_of_nonneg_left hanti hN_pos.le
        _ = N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2) := by ring
    have hnn : 0 ≤ (N / L) * (Real.log r ^ ((3 : ℝ) / 2) / Real.sqrt H) :=
      mul_nonneg hNL_nn (div_nonneg (Real.rpow_nonneg (zero_le_one.trans hlogr_ge1) _)
        (Real.sqrt_nonneg H))
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1 / 640) (1 / 4)) hnn]

/-- Uniform lower bounds on Bachman's and Montgomery–Vaughan's $R$-form right-hand sides across
all admissible choices $(a_0, q, R)$ for $\alpha(z)$, together with unbounded order separation. -/
theorem exists_bachman_and_mv_R_rhs_ge :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ᶠ z : ℕ in Filter.atTop,
        let N : ℝ := (primorialLength z : ℝ); let r : ℕ := primorialModulus z
        ∀ ⦃a₀ : ℤ⦄ ⦃q : ℕ⦄ ⦃R : ℝ⦄,
          IsCoprime a₀ (q : ℤ) → |primorialPhase z - (a₀ : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
          R ≤ (q : ℝ) ∧ (q : ℝ) ≤ N / R →
          (3 ≤ R → c₁ * ((N / Real.log N) * Real.sqrt (Real.log (r : ℝ))) ≤
              N / Real.log N + N / Real.sqrt R * Real.sqrt (Real.log R * Real.log (Real.log R))) ∧
          (2 ≤ R → c₂ * ((N / Real.log N) *
                (Real.log (r : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (primorialTotientRatio z))) ≤
              N / Real.log N + N / Real.sqrt R * Real.log R ^ ((3 : ℝ) / 2))) ∧
      Filter.Tendsto (fun z : ℕ ↦ Real.sqrt (Real.log (primorialModulus z : ℝ)))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun z : ℕ ↦
        (Real.log (primorialModulus z : ℝ) ^ ((3 : ℝ) / 2) /
          Real.sqrt (primorialTotientRatio z)) /
          Real.sqrt (Real.log (primorialModulus z : ℝ)))
        Filter.atTop Filter.atTop := by
  obtain ⟨K, hK_pos, hK⟩ := primorialTotientRatio_le_const_mul_log_log
  refine ⟨min (1 / 640) (1 / (4 * Real.sqrt K)), lt_min (by positivity) (by positivity),
    min (1 / 640) (1 / 4), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
  · filter_upwards [eventually_primorial_asymptotic_bounds, hK,
      tendsto_primorialModulus_atTop.eventually_ge_atTop 30] with z hz hH_K hr30
    dsimp only; obtain ⟨hN3, _, hL_ge, _, _, hT_le_M, _, _, _, _, _⟩ := hz
    intro a₀ q R hcop happrox ⟨hRq, hqNR⟩
    set N : ℝ := (primorialLength z : ℝ); set r : ℕ := primorialModulus z
    set H : ℝ := primorialTotientRatio z; set L : ℝ := Real.log N
    have hr_pos : (0 : ℝ) < r := primorialModulus_pos_real z
    have hH1 : 1 ≤ H := one_le_primorialTotientRatio z
    have hN_pos : 0 < N := primorialLength_pos_real z
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    have hlogr_ge1 : 1 ≤ Real.log (r : ℝ) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hR_le_Rstar : 2 ≤ R → R ≤ 2 * (r : ℝ) * H ^ 2 := fun hR2 ↦ by
      have hq1 : 1 ≤ q := by exact_mod_cast (by linarith [hR2.trans hRq] : (1 : ℝ) ≤ q)
      rcases primorialPhase_denom_dichotomy_all z hq1 hcop happrox with hq2r | ⟨hqM_gt, _⟩
      · exact (hRq.trans (by exact_mod_cast hq2r)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH1))
      · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
        calc R ≤ N / (q : ℝ) :=
              (le_div_iff₀ hq_pos).mpr ((le_div_iff₀' (by linarith : 0 < R)).mp hqNR)
          _ ≤ N / ((primorialDenom z : ℝ) / 2) := div_le_div_of_nonneg_left hN_pos.le
              (div_pos (primorialDenom_pos_real z) two_pos) hqM_gt.le
          _ = 2 * (N / (primorialDenom z : ℝ)) := by ring
          _ ≤ 2 * (N / primorialTarget z) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hN_pos.le (primorialTarget_pos z) hT_le_M) two_pos.le
          _ = 2 * (r : ℝ) * H ^ 2 := by rw [primorialLength_div_target z]; ring
    have hsqrt_Rstar : Real.sqrt (2 * (r : ℝ) * H ^ 2) ≤ 4 * L * Real.sqrt H := by
      have hRstar_eq : 2 * (r : ℝ) * H ^ 2 = 2 * primorialScale z ^ 2 * H := by
        rw [primorialScale_sq z]; ring
      have hu_nn : 0 ≤ primorialScale z := by linarith
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
      calc Real.sqrt (2 * (r : ℝ) * H ^ 2)
          = Real.sqrt 2 * primorialScale z * Real.sqrt H := by
            rw [hRstar_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le,
              Real.sqrt_sq hu_nn]
        _ ≤ 2 * (2 * L) * Real.sqrt H := mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt2_le (by linarith) hu_nn two_pos.le) (Real.sqrt_nonneg H)
        _ = 4 * L * Real.sqrt H := by ring
    have hlogr2_le_32L : Real.log (r : ℝ) ^ 2 ≤ 32 * L := by
      have hlog_q : Real.log (r : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (r : ℝ)) := by
        have h1 : Real.log (Real.sqrt (r : ℝ) ^ 2) = 2 * Real.log (Real.sqrt (r : ℝ)) := by
          rw [Real.log_pow]; norm_num
        rw [Real.sq_sqrt hr_pos.le] at h1
        linarith [log_le_two_mul_sqrt (Real.sqrt_pos.mpr hr_pos)]
      have hsqr_le_u : Real.sqrt (r : ℝ) ≤ primorialScale z := by
        rw [primorialScale]; exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hr_pos.le hH1)
      calc Real.log (r : ℝ) ^ 2
          ≤ (4 * Real.sqrt (Real.sqrt (r : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlog_q 2
        _ = 16 * Real.sqrt (r : ℝ) := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
        _ ≤ 16 * primorialScale z := mul_le_mul_of_nonneg_left hsqr_le_u (by positivity)
        _ ≤ 32 * L := by linarith
    exact ⟨fun hR3 ↦ bachman_R_rhs_ge_of_bounds hN_pos hL_pos hr_pos hH1 hK_pos hH_K hlogr_ge1
      hlogr2_le_32L hsqrt_Rstar hR3 (hR_le_Rstar (by linarith)),
      fun hR2 ↦ mv_R_rhs_ge_of_bounds hN_pos hL_pos hr_pos hH1 hlogr_ge1 hlogr2_le_32L
        hsqrt_Rstar hR2 (hR_le_Rstar hR2)⟩
  · exact Real.tendsto_sqrt_atTop.comp tendsto_log_primorialModulus_atTop
  · have hlow : ∀ᶠ z : ℕ in Filter.atTop,
        (1 / Real.sqrt K) * Real.sqrt (Real.log (primorialModulus z : ℝ)) ≤
          (Real.log (primorialModulus z : ℝ) ^ ((3 : ℝ) / 2) /
            Real.sqrt (primorialTotientRatio z)) /
            Real.sqrt (Real.log (primorialModulus z : ℝ)) := by
      filter_upwards [hK,
        tendsto_log_primorialModulus_atTop.eventually_ge_atTop 2] with z hH_K hl2
      set lr : ℝ := Real.log (primorialModulus z : ℝ)
      have hlr_pos : 0 < lr := by linarith
      have hH_pos := primorialTotientRatio_pos z
      have hH_le_Klr : primorialTotientRatio z ≤ K * lr := hH_K.trans
        (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hlr_pos).trans (by linarith))
          hK_pos.le)
      have hsqrtH_le : Real.sqrt (primorialTotientRatio z) ≤ Real.sqrt K * Real.sqrt lr :=
        (Real.sqrt_le_sqrt hH_le_Klr).trans_eq (Real.sqrt_mul hK_pos.le lr)
      have hrpow_eq : lr ^ ((3 : ℝ) / 2) = lr * Real.sqrt lr := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlr_pos.le (by norm_num)]; norm_num
      have hsqrt_lr_pos : 0 < Real.sqrt lr := Real.sqrt_pos.mpr hlr_pos
      have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
      have hsqrtH_pos : 0 < Real.sqrt (primorialTotientRatio z) := Real.sqrt_pos.mpr hH_pos
      rw [hrpow_eq]
      calc (1 / Real.sqrt K) * Real.sqrt lr
          = lr / (Real.sqrt K * Real.sqrt lr) := by
            have := Real.mul_self_sqrt hlr_pos.le
            field_simp [hsqrtK_pos.ne', hsqrt_lr_pos.ne']; linarith
        _ ≤ lr / Real.sqrt (primorialTotientRatio z) :=
            div_le_div_of_nonneg_left hlr_pos.le hsqrtH_pos hsqrtH_le
        _ = (lr * Real.sqrt lr / Real.sqrt (primorialTotientRatio z)) / Real.sqrt lr := by
            field_simp [hsqrtH_pos.ne', hsqrt_lr_pos.ne']
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow (Filter.Tendsto.const_mul_atTop
      (by positivity) (Real.tendsto_sqrt_atTop.comp tendsto_log_primorialModulus_atTop))

end Papers.arxiv_2609_11070
