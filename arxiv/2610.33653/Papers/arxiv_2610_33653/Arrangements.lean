module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2610_33653.CaseFour
public import Papers.arxiv_2610_33653.Defs
public import Papers.arxiv_2610_33653.HamiltonCycles
public import Papers.arxiv_2610_33653.Rays
public import Papers.arxiv_2610_33653.TillsonDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrangements and Volume Lower Bounds in the Triangle Region

This module formalizes Section 6 Proposition 6.1 (`\label{prop:arr}`, `\label{eq:ST}`) and
Section 1 Theorem 1.6 (`\label{thm:arrangement}`) of `arXiv:2610.33653v1`:
- In the triangle region $b \le a + 1$, $a \le b + 1$, $1 \le a + b$ (with $a, b \ge 0$), every
  nonnegative tuple $x \in [0, \infty)^n$ satisfies $S T \le (n - 1) (\sum_{i=1}^n x_i^c)^2$, where
  $S = \sum_i x_i$ and $T = \sum_i \sum_{j \ne i} x_i^a x_j^b$.
- Consequently, any uniform directed cycle cover $\pi_1, \dots, \pi_m$ of multiplicity $\Lambda$
  contains at least one cyclic order $\pi_k$ for which $x \circ \pi_k$ satisfies the cyclic
  arrangement inequality.
- Combining Proposition 6.1 with $n = 4$ (Proposition 3.1) and the minimal cycle covers of Lemma 6.2
  yields Theorem 1.6:
  (i) every nonnegative tuple in the triangle region admits a rearrangement satisfying the cyclic
      arrangement inequality;
  (ii) for any bounded, Lebesgue measurable, permutation-invariant subset
       $R \subseteq [0, \infty)^n$, the valid subset $\lambda(R)$ satisfies
       $\mathrm{vol}\, \lambda(R) \ge \mathrm{vol}\, R / (n - 1)$ for all $n \ge 2$ with
       $n \ne 6$, and $\mathrm{vol}\, \lambda(R) \ge \mathrm{vol}\, R / 10$ for $n = 6$.

## Main declarations

- `Papers.«arxiv-2610.33653».offDiagPairSum`: the off-diagonal pair sum
  $T = \sum_{i} \sum_{j \ne i} x_i^a x_j^b$.
- `Papers.«arxiv-2610.33653».prop_arr_ineq`: Proposition 6.1 (`\label{eq:ST}`),
  $S T \le (n - 1) (\sum_i x_i^c)^2$.
- `Papers.«arxiv-2610.33653».prop_arr_cycleCover`: Proposition 6.1 (`\label{prop:arr}`),
  existence of a valid cyclic order in any uniform directed cycle cover.
- `Papers.«arxiv-2610.33653».thm_arrangement_exists`: Theorem 1.6(i), existence of a valid
  rearrangement for every $n \ge 0$ in the triangle region.
- `Papers.«arxiv-2610.33653».validArrangementSet`,
  `Papers.«arxiv-2610.33653».thm_arrangement_volume`: Theorem 1.6(ii), Lebesgue volume lower bound
  for permutation-invariant bounded measurable sets.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 6 (`\label{prop:arr}`, `\label{eq:ST}`): `offDiagPairSum`, `prop_arr_ineq`,
  `prop_arr_cycleCover`.
- Section 1 (`\label{thm:arrangement}`) and Section 6
  (`Proof of Theorem~\ref{thm:arrangement}(ii)`): `thm_arrangement_exists`,
  `validArrangementSet`, `thm_arrangement_volume`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- The off-diagonal pair sum $T = \sum_{i=1}^n \sum_{j \ne i} x_i^a x_j^b$. -/
noncomputable def offDiagPairSum {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i ^ a * x j ^ b

lemma offDiagPairSum_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    offDiagPairSum a b x = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i ^ a * x j ^ b := rfl

private lemma rpow_add_of_add_pos {u a b : ℝ} (hu : 0 ≤ u) (hab : 0 < a + b) :
    u ^ a * u ^ b = u ^ (a + b) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow hab.ne']
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b ≠ 0 := by linarith
      rw [Real.zero_rpow hb0, mul_zero]
    · rw [Real.zero_rpow ha0, zero_mul]
  · exact (Real.rpow_add hu_pos a b).symm

/-- Decomposition $T = (\sum_i x_i^a)(\sum_j x_j^b) - \sum_i x_i^{a+b}$ when $a + b > 0$. -/
private lemma offDiagPairSum_eq_mul_sub {n : ℕ} {a b : ℝ} (hab : 0 < a + b)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    offDiagPairSum a b x =
      (∑ i : Fin n, x i ^ a) * (∑ j : Fin n, x j ^ b) - ∑ i : Fin n, x i ^ (a + b) := by
  rw [offDiagPairSum_def, Finset.sum_mul]
  have hterm : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, x i ^ a * x j ^ b =
        x i ^ a * (∑ j : Fin n, x j ^ b) - x i ^ (a + b) := by
    intro i
    rw [← Finset.mul_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ i),
      mul_sub, rpow_add_of_add_pos (hx i) hab]
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- Power-mean bound $\sigma_t \le \sigma_c^{t / c}$ for $0 \le t \le c$ and $c > 0$. -/
private lemma powerMean_le_rpow_div {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) :
    powerMean x t ≤ powerMean x c ^ (t / c) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [powerMean_def, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  · have hmono := powerMean_rpow_inv_mono hn hx ht_pos htc
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (powerMean_nonneg hx t) (1 / t))
      hmono ht
    rwa [← Real.rpow_mul (powerMean_nonneg hx t),
      show (1 / t) * t = 1 by field_simp [ht_pos.ne'],
      Real.rpow_one,
      ← Real.rpow_mul (powerMean_nonneg hx c),
      show (1 / c) * t = t / c by ring] at hpow

/-- Proposition 6.1 (`\label{eq:ST}`): in the triangle region $b \le a + 1$, $a \le b + 1$,
$1 \le a + b$ (with $a, b \ge 0$), for every nonnegative tuple
$x : \mathrm{Fin}\, n \to \mathbb{R}$,
$$S T \le (n - 1) \left(\sum_{i=1}^n x_i^c\right)^2.$$ -/
theorem prop_arr_ineq {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (htri : InTriangleRegion a b)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin n, x i) * offDiagPairSum a b x ≤
      ((n : ℝ) - 1) * (∑ i : Fin n, x i ^ exponentC a b) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [offDiagPairSum_def]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [inTriangleRegion_def] at htri
  obtain ⟨hba, hab1, hab⟩ := htri
  set c := exponentC a b
  have hc_def : c = (a + b + 1) / 2 := exponentC_def a b
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h1c : 1 ≤ c := by linarith
  have hac : a ≤ c := by linarith
  have hbc : b ≤ c := by linarith
  have hab_pos : 0 < a + b := by linarith
  -- Express sums via power means `σ_t = powerMean x t`:
  have hsum_eq : ∀ t : ℝ, ∑ i : Fin n, x i ^ t = (n : ℝ) * powerMean x t := by
    intro t; rw [powerMean_def, mul_div_cancel₀ _ hn_ne]
  have hS : ∑ i : Fin n, x i = (n : ℝ) * powerMean x 1 := by
    simpa using hsum_eq 1
  have hT : offDiagPairSum a b x =
      (n : ℝ) ^ 2 * powerMean x a * powerMean x b - (n : ℝ) * powerMean x (a + b) := by
    rw [offDiagPairSum_eq_mul_sub hab_pos hx, hsum_eq a, hsum_eq b, hsum_eq (a + b)]
    ring
  -- Step 1: `σ_1 * σ_a * σ_b ≤ σ_c ^ 2`.
  have hσ1 : powerMean x 1 ≤ powerMean x c ^ (1 / c) :=
    powerMean_le_rpow_div hn hx zero_le_one h1c
  have hσa : powerMean x a ≤ powerMean x c ^ (a / c) :=
    powerMean_le_rpow_div hn hx ha hac
  have hσb : powerMean x b ≤ powerMean x c ^ (b / c) :=
    powerMean_le_rpow_div hn hx hb hbc
  have hσc_nn : 0 ≤ powerMean x c := powerMean_nonneg hx c
  have hprod_le : powerMean x 1 * powerMean x a * powerMean x b ≤ powerMean x c ^ 2 := by
    calc powerMean x 1 * powerMean x a * powerMean x b
        ≤ powerMean x c ^ (1 / c) * powerMean x c ^ (a / c) * powerMean x c ^ (b / c) := by
          refine mul_le_mul (mul_le_mul hσ1 hσa (powerMean_nonneg hx a) (Real.rpow_nonneg hσc_nn _))
            hσb (powerMean_nonneg hx b)
            (mul_nonneg (Real.rpow_nonneg hσc_nn _) (Real.rpow_nonneg hσc_nn _))
      _ = powerMean x c ^ 2 := by
          have h1a : powerMean x c ^ (1 / c) * powerMean x c ^ (a / c) =
              powerMean x c ^ (1 / c + a / c) := by
            rcases eq_or_lt_of_le hσc_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow (by positivity), zero_mul,
                Real.zero_rpow (by positivity)]
            · exact (Real.rpow_add hpos _ _).symm
          have h1ab : powerMean x c ^ (1 / c + a / c) * powerMean x c ^ (b / c) =
              powerMean x c ^ (1 / c + a / c + b / c) := by
            rcases eq_or_lt_of_le hσc_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow (by positivity), zero_mul,
                Real.zero_rpow (by positivity)]
            · exact (Real.rpow_add hpos _ _).symm
          rw [h1a, h1ab]
          have hexp : 1 / c + a / c + b / c = 2 := by
            rw [hc_def]; field_simp [hc_ne]; ring
          rw [hexp, Real.rpow_two]
  -- Step 2: Cauchy-Schwarz gives `σ_c ^ 2 ≤ σ_1 * σ_{a+b}`.
  have hexp_pos : (0 : ℝ) < 1 / 2 + (a + b) / 2 := by linarith
  have hcs_sum : (∑ i : Fin n, x i ^ c) ^ 2 ≤
      (∑ i : Fin n, x i) * (∑ i : Fin n, x i ^ (a + b)) := by
    have hsplit : ∀ i : Fin n, x i ^ c = x i ^ (1 / 2 : ℝ) * x i ^ ((a + b) / 2) := by
      intro i
      rw [rpow_add_of_add_pos (hx i) hexp_pos]
      congr 1; rw [hc_def]; ring
    have hsq1 : ∀ i : Fin n, (x i ^ (1 / 2 : ℝ)) ^ 2 = x i := by
      intro i
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
      norm_num
    have hsq2 : ∀ i : Fin n, (x i ^ ((a + b) / 2)) ^ 2 = x i ^ (a + b) := by
      intro i
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
      congr 1; push_cast; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ x i ^ (1 / 2 : ℝ)) (fun i ↦ x i ^ ((a + b) / 2))
    simp_rw [← hsplit, hsq1, hsq2] at hcs
    exact hcs
  have hcs : powerMean x c ^ 2 ≤ powerMean x 1 * powerMean x (a + b) := by
    rw [hsum_eq c, hS, hsum_eq (a + b)] at hcs_sum
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  -- Combine Steps 1 and 2:
  rw [hS, hT, hsum_eq c]
  have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) * powerMean x 1 *
        ((n : ℝ) ^ 2 * powerMean x a * powerMean x b - (n : ℝ) * powerMean x (a + b))
      = (n : ℝ) ^ 3 * (powerMean x 1 * powerMean x a * powerMean x b) -
          (n : ℝ) ^ 2 * (powerMean x 1 * powerMean x (a + b)) := by ring
    _ ≤ (n : ℝ) ^ 3 * powerMean x c ^ 2 - (n : ℝ) ^ 2 * powerMean x c ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hprod_le hn3_nn,
            mul_le_mul_of_nonneg_left hcs hn2_nn]
    _ = ((n : ℝ) - 1) * ((n : ℝ) * powerMean x c) ^ 2 := by ring

/-- Summing `cyclicSum a b (x ∘ π k)` over a directed cycle cover `π` of multiplicity `Λ` yields
`Λ * offDiagPairSum a b x`. -/
lemma sum_cyclicSum_of_isDirectedCycleCover {n m Λ : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    {π : Fin m → Equiv.Perm (Fin n)} (hπ : IsDirectedCycleCover n m Λ π) (x : Fin n → ℝ) :
    ∑ k : Fin m, cyclicSum a b (x ∘ π k) = (Λ : ℝ) * offDiagPairSum a b x := by
  let φ : Fin m × Fin n → Fin n × Fin n := fun p ↦ (π p.1 p.2, π p.1 (cycNext p.2))
  have hcyc_ne : ∀ t : Fin n, cycNext t ≠ t := by
    intro t h
    have hv := congrArg Fin.val h
    simp only [cycNext_val] at hv
    by_cases ht : t.val + 1 < n
    · rw [Nat.mod_eq_of_lt ht] at hv; omega
    · have : t.val = n - 1 := by omega
      rw [this, show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega
  have hstep1 : ∑ k : Fin m, cyclicSum a b (x ∘ π k) =
      ∑ p : Fin m × Fin n, x (φ p).1 ^ a * x (φ p).2 ^ b := by
    simp only [cyclicSum_def, Function.comp_apply, Fintype.sum_prod_type]
    rfl
  rw [hstep1, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin m × Fin n)) φ
      (fun p ↦ x (φ p).1 ^ a * x (φ p).2 ^ b)]
  have huniv_prod : (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) := rfl
  rw [huniv_prod, Finset.sum_product, offDiagPairSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag_zero :
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n ↦ φ p = (i, i)),
        x (φ p).1 ^ a * x (φ p).2 ^ b) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, φ] at hp
    exact absurd ((π p.1).injective (hp.2.trans hp.1.symm)) (hcyc_ne p.2)
  rw [hdiag_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hcongr : ∀ p ∈ Finset.univ.filter (fun p : Fin m × Fin n ↦ φ p = (i, j)),
      x (φ p).1 ^ a * x (φ p).2 ^ b = x i ^ a * x j ^ b := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun p : Fin m × Fin n ↦ φ p = (i, j))).card = Λ := by
    convert hπ i j hij using 2
    ext p
    simp [φ, Prod.ext_iff]
  rw [hcard]

/-- Proposition 6.1 (`\label{prop:arr}`): if $(a, b)$ lies in the triangle region ($a, b \ge 0$)
and $\pi_1, \dots, \pi_m$ is a uniform directed cycle cover of multiplicity $\Lambda \ge 1$ with
$m = \Lambda (n - 1)$, then some $\pi_k$ satisfies the cyclic arrangement inequality for
$x \circ \pi_k$. -/
theorem prop_arr_cycleCover {n m Λ : ℕ} (hn : 2 ≤ n) (hΛ : 1 ≤ Λ) (hm : m = Λ * (n - 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (htri : InTriangleRegion a b)
    {π : Fin m → Equiv.Perm (Fin n)} (hπ : IsDirectedCycleCover n m Λ π)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ k : Fin m,
      (∑ i : Fin n, (x ∘ π k) i) * cyclicSum a b (x ∘ π k) ≤
        (∑ i : Fin n, (x ∘ π k) i ^ exponentC a b) ^ 2 := by
  have hm_pos : 0 < m := by
    have : 0 < n - 1 := by omega
    rw [hm]; exact Nat.mul_pos hΛ this
  have hΛ_pos : (0 : ℝ) < Λ := by positivity
  have hm_real : (m : ℝ) = (Λ : ℝ) * ((n : ℝ) - 1) := by
    rw [hm, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  -- Sum the LHS over `k : Fin m`:
  have hinv_sum : ∀ k : Fin m, ∑ i : Fin n, (x ∘ π k) i = ∑ i : Fin n, x i :=
    fun k ↦ Equiv.sum_comp (π k) x
  have hinv_pow : ∀ k : Fin m,
      ∑ i : Fin n, (x ∘ π k) i ^ exponentC a b = ∑ i : Fin n, x i ^ exponentC a b :=
    fun k ↦ Equiv.sum_comp (π k) (fun i ↦ x i ^ exponentC a b)
  set S := ∑ i : Fin n, x i
  set Rhs := (∑ i : Fin n, x i ^ exponentC a b) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hx i
  have htotal : (∑ k : Fin m, S * cyclicSum a b (x ∘ π k)) ≤ (∑ _k : Fin m, Rhs) := by
    rw [← Finset.mul_sum, sum_cyclicSum_of_isDirectedCycleCover hn a b hπ x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_real]
    have hST := prop_arr_ineq ha hb htri hx
    calc S * ((Λ : ℝ) * offDiagPairSum a b x)
        = (Λ : ℝ) * (S * offDiagPairSum a b x) := by ring
      _ ≤ (Λ : ℝ) * (((n : ℝ) - 1) * Rhs) :=
          mul_le_mul_of_nonneg_left hST hΛ_pos.le
      _ = (Λ : ℝ) * ((n : ℝ) - 1) * Rhs := by ring
  by_contra hno
  push Not at hno
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
  have hstrict : (∑ _k : Fin m, Rhs) < ∑ k : Fin m, S * cyclicSum a b (x ∘ π k) := by
    refine Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ ↦ ?_
    have hk := hno k
    rwa [hinv_sum k, hinv_pow k] at hk
  linarith

/-- In a uniform directed cycle cover `π : Fin m → Equiv.Perm (Fin n)` of multiplicity `Λ`,
every ordered pair `(i, j)` (`i ≠ j`) appears as `(π k t, π k (cycNext t))` in `Λ` pairs
`(k, t)`. -/
private lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (t : Fin n) : cycNext t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext_val] at hv
  by_cases ht : t.val + 1 < n
  · rw [Nat.mod_eq_of_lt ht] at hv; omega
  · have : t.val = n - 1 := by omega
    rw [this, show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega

/-- Averaging `cyclicSum a b (x ∘ σ)` over all `σ : Equiv.Perm (Fin n)` (`n ≥ 2`):
`((n : ℝ) - 1) * ∑ σ, cyclicSum a b (x ∘ σ) = (Nat.factorial n : ℝ) * offDiagPairSum a b x`. -/
private lemma mul_sum_perm_cyclicSum {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (x : Fin n → ℝ) :
    ((n : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin n), cyclicSum a b (x ∘ σ) =
      (Nat.factorial n : ℝ) * offDiagPairSum a b x := by
  have hcyc_ne := cycNext_ne_self hn
  let Off := {p : Fin n × Fin n // p.1 ≠ p.2}
  -- Fiber cardinality of `σ ↦ (σ t, σ (cycNext t))` over any `(i, j) ∈ Off` is independent
  -- of `(i, j)`.
  have hfiber_eq : ∀ (t : Fin n) (p₁ p₂ : Off),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ t = p₁.1.1 ∧ σ (cycNext t) = p₁.1.2).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ t = p₂.1.1 ∧ σ (cycNext t) = p₂.1.2).card := by
    intro t ⟨⟨a₁, b₁⟩, hab₁⟩ ⟨⟨a₂, b₂⟩, hab₂⟩
    -- Build an explicit permutation `τ : Equiv.Perm (Fin n)` mapping `a₁ ↦ a₂` and `b₁ ↦ b₂`.
    let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a₁ a₂
    let τ : Equiv.Perm (Fin n) := τ₁.trans (Equiv.swap (τ₁ b₁) b₂)
    have hτa : τ a₁ = a₂ := by
      simp only [τ, τ₁, Equiv.trans_apply, Equiv.swap_apply_left]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have h' : Equiv.swap a₁ a₂ a₂ = Equiv.swap a₁ a₂ (Equiv.swap a₁ a₂ b₁) :=
          congrArg (Equiv.swap a₁ a₂) h
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_self] at h'
        exact hab₁ h'
      · intro h; dsimp at hab₂; exact hab₂ h
    have hτb : τ b₁ = b₂ := by
      simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left]
    refine Finset.card_bij (fun σ _ ↦ σ.trans τ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hσ.1, hτa], by simp [hσ.2, hτb]⟩
    · intro σ₁ _ σ₂ _ h
      ext i
      exact congrArg Fin.val (τ.injective (Equiv.ext_iff.mp h i))
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      refine ⟨σ'.trans τ.symm, ?_, by ext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [hσ'.1, ← hτa], by simp [hσ'.2, ← hτb]⟩
  -- Fiber cardinality is also independent of the index `t : Fin n` via cyclic shift powers.
  have hpow_val : ∀ (m : ℕ) (k : Fin n),
      (((cycShiftPerm n) ^ m) k).val = (k.val + m) % n := by
    intro m
    induction m with
    | zero =>
        intro k
        simp [Nat.mod_eq_of_lt k.isLt]
    | succ m ih =>
        intro k
        rw [pow_succ', Equiv.Perm.mul_apply, cycShiftPerm_apply, cycNext_val, ih k,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hfiber_t : ∀ (t₁ t₂ : Fin n) (p : Off),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ t₁ = p.1.1 ∧ σ (cycNext t₁) = p.1.2).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ t₂ = p.1.1 ∧ σ (cycNext t₂) = p.1.2).card := by
    intro t₁ t₂ p
    let s := (t₁.val + n - t₂.val) % n
    let ρ : Equiv.Perm (Fin n) := (cycShiftPerm n) ^ s
    have hρ1 : ρ t₂ = t₁ := by
      ext
      rw [hpow_val]
      have ht2 : t₂.val < n := t₂.isLt
      have ht1 : t₁.val < n := t₁.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show t₂.val + (t₁.val + n - t₂.val) = n + t₁.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt ht1]
    have hρ2 : ρ (cycNext t₂) = cycNext t₁ := by
      have hcomm : ρ (cycNext t₂) = cycNext (ρ t₂) := by
        dsimp [ρ]
        rw [← cycShiftPerm_apply, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ',
          Equiv.Perm.mul_apply, cycShiftPerm_apply]
      rw [hcomm, hρ1]
    refine Finset.card_bij (fun σ _ ↦ ρ.trans σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hσ ⊢
      rw [hρ1, hρ2]
      exact hσ
    · intro σ₁ _ σ₂ _ h
      ext i
      have hi := Equiv.ext_iff.mp h (ρ.symm i)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hi
      exact congrArg Fin.val hi
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      refine ⟨ρ.symm.trans σ', ?_, by ext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      rw [← hρ2, Equiv.symm_apply_apply, ← hρ1, Equiv.symm_apply_apply]
      exact hσ'
  -- Fix a reference pair `p₀ : Off`.
  let p₀ : Off := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    by intro h; have := congrArg Fin.val h; simp at this⟩
  let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    σ ⟨0, by omega⟩ = p₀.1.1 ∧ σ (cycNext ⟨0, by omega⟩) = p₀.1.2).card
  -- For every `t : Fin n`, `n * (n - 1) * c = n.factorial`.
  have hc_mul : ∀ t : Fin n, n * (n - 1) * c = Nat.factorial n := by
    intro t
    let ψ : Equiv.Perm (Fin n) → Off := fun σ ↦
      ⟨(σ t, σ (cycNext t)), fun h ↦ hcyc_ne t (σ.injective h.symm)⟩
    have hsum_fibers :
        ∑ p : Off, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p).card =
          Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp
      · intro p _ q _ hpq
        refine Finset.disjoint_left.mpr fun σ h1 h2 ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hpq (h1.symm.trans h2)
    have hconst : ∀ p : Off,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p).card = c := by
      intro p
      have heq1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p).card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            σ t = p.1.1 ∧ σ (cycNext t) = p.1.2).card := by
        congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨congrArg (fun q : Off ↦ q.1.1) h, congrArg (fun q : Off ↦ q.1.2) h⟩,
          fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)⟩
      rw [heq1, hfiber_eq t p p₀, hfiber_t t ⟨0, by omega⟩ p₀]
    rw [Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin] at hsum_fibers
    have hcard_off : Fintype.card Off = n * (n - 1) := by
      have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = Fintype.card (Fin n) :=
        Fintype.card_congr
          { toFun := fun p : {p : Fin n × Fin n // p.1 = p.2} ↦ p.1.1
            invFun := fun i : Fin n ↦ ⟨(i, i), rfl⟩
            left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
              dsimp at h ⊢; exact Subtype.ext (Prod.ext rfl h)
            right_inv := fun _ ↦ rfl }
      simp only [Off, Fintype.card_subtype_compl, Fintype.card_prod, hdiag, Fintype.card_fin]
      cases n with
      | zero => omega
      | succ k =>
          have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          rw [hsub]
          have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
          exact Nat.sub_eq_of_eq_add hmul
    rw [hcard_off] at hsum_fibers
    exact hsum_fibers
  -- Compute `∑ σ, cyclicSum a b (x ∘ σ)` by swapping the `σ` and `t` sums.
  have hsum_t : ∀ t : Fin n,
      (∑ σ : Equiv.Perm (Fin n), x (σ t) ^ a * x (σ (cycNext t)) ^ b) =
        (c : ℝ) * offDiagPairSum a b x := by
    intro t
    let ψ : Equiv.Perm (Fin n) → Off := fun σ ↦
      ⟨(σ t, σ (cycNext t)), fun h ↦ hcyc_ne t (σ.injective h.symm)⟩
    have hrew : (∑ σ : Equiv.Perm (Fin n), x (σ t) ^ a * x (σ (cycNext t)) ^ b) =
        ∑ σ : Equiv.Perm (Fin n), x (ψ σ).1.1 ^ a * x (ψ σ).1.2 ^ b := rfl
    rw [hrew, ← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) ψ
      (fun σ ↦ x (ψ σ).1.1 ^ a * x (ψ σ).1.2 ^ b)]
    have hfib_term : ∀ p : Off,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p),
          x (ψ σ).1.1 ^ a * x (ψ σ).1.2 ^ b) =
        (c : ℝ) * (x p.1.1 ^ a * x p.1.2 ^ b) := by
      intro p
      have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p),
          x (ψ σ).1.1 ^ a * x (ψ σ).1.2 ^ b = x p.1.1 ^ a * x p.1.2 ^ b := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rw [hσ]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_p : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p).card = c := by
        have heq1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ψ σ = p).card =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              σ t = p.1.1 ∧ σ (cycNext t) = p.1.2).card := by
          congr 1; ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨congrArg (fun q : Off ↦ q.1.1) h, congrArg (fun q : Off ↦ q.1.2) h⟩,
            fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)⟩
        rw [heq1, hfiber_eq t p p₀, hfiber_t t ⟨0, by omega⟩ p₀]
      rw [hcard_p]
    rw [Finset.sum_congr rfl fun p _ ↦ hfib_term p, ← Finset.mul_sum]
    congr 1
    rw [offDiagPairSum_def]
    have hsum_off : (∑ p : Off, x p.1.1 ^ a * x p.1.2 ^ b) =
        ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then x p.1 ^ a * x p.2 ^ b else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
        (fun p ↦ by simp) (fun p ↦ x p.1 ^ a * x p.2 ^ b), Finset.sum_filter]
    rw [hsum_off, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hij]
  have htotal : (∑ σ : Equiv.Perm (Fin n), cyclicSum a b (x ∘ σ)) =
      (n : ℝ) * ((c : ℝ) * offDiagPairSum a b x) := by
    simp only [cyclicSum_def, Function.comp_apply]
    rw [Finset.sum_comm]
    simp [hsum_t]
  rw [htotal]
  have hc_real : ((n : ℝ) - 1) * ((n : ℝ) * (c : ℝ)) = (Nat.factorial n : ℝ) := by
    have hnat := hc_mul ⟨0, by omega⟩
    have hcast : ((n * (n - 1) * c : ℕ) : ℝ) = (Nat.factorial n : ℝ) := congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    linarith
  calc ((n : ℝ) - 1) * ((n : ℝ) * ((c : ℝ) * offDiagPairSum a b x))
      = (((n : ℝ) - 1) * ((n : ℝ) * (c : ℝ))) * offDiagPairSum a b x := by ring
    _ = (Nat.factorial n : ℝ) * offDiagPairSum a b x := by rw [hc_real]

/-- Theorem 1.6(i) (`\label{thm:arrangement}`): in the triangle region $b \le a + 1$, $a \le b + 1$,
$1 \le a + b$ (with $a, b \ge 0$), any $n$ nonnegative numbers $x_1, \dots, x_n \ge 0$ can be
rearranged as $x \circ \sigma$ so that the cyclic arrangement inequality holds.
Proved unconditionally for all $n \ge 0$ by averaging over all $n!$ permutations. -/
theorem thm_arrangement_exists {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htri : InTriangleRegion a b) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, (x ∘ σ) i) * cyclicSum a b (x ∘ σ) ≤
        (∑ i : Fin n, (x ∘ σ) i ^ exponentC a b) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨Equiv.refl _, holdsFor_zero a b x hx⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨Equiv.refl _, holdsFor_one ha hb x hx⟩
  have hn2 : 2 ≤ n := by omega
  have hinv_sum : ∀ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (x ∘ σ) i = ∑ i : Fin n, x i :=
    fun σ ↦ Equiv.sum_comp σ x
  have hinv_pow : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, (x ∘ σ) i ^ exponentC a b = ∑ i : Fin n, x i ^ exponentC a b :=
    fun σ ↦ Equiv.sum_comp σ (fun i ↦ x i ^ exponentC a b)
  set S := ∑ i : Fin n, x i
  set Rhs := (∑ i : Fin n, x i ^ exponentC a b) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hx i
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have htotal : (∑ σ : Equiv.Perm (Fin n), S * cyclicSum a b (x ∘ σ)) ≤
      (∑ _σ : Equiv.Perm (Fin n), Rhs) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have havg := mul_sum_perm_cyclicSum hn2 a b x
    have hST := prop_arr_ineq ha hb htri hx
    have hmul1 : ((n : ℝ) - 1) * (S * ∑ σ : Equiv.Perm (Fin n), cyclicSum a b (x ∘ σ)) =
        (Nat.factorial n : ℝ) * (S * offDiagPairSum a b x) := by
      calc ((n : ℝ) - 1) * (S * ∑ σ : Equiv.Perm (Fin n), cyclicSum a b (x ∘ σ))
          = S * (((n : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin n), cyclicSum a b (x ∘ σ)) := by ring
        _ = S * ((Nat.factorial n : ℝ) * offDiagPairSum a b x) := by rw [havg]
        _ = (Nat.factorial n : ℝ) * (S * offDiagPairSum a b x) := by ring
    have hmul2 : (Nat.factorial n : ℝ) * (S * offDiagPairSum a b x) ≤
        ((n : ℝ) - 1) * ((Nat.factorial n : ℝ) * Rhs) := by
      have hfac_nn : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := Nat.cast_nonneg _
      calc (Nat.factorial n : ℝ) * (S * offDiagPairSum a b x)
          ≤ (Nat.factorial n : ℝ) * (((n : ℝ) - 1) * Rhs) :=
            mul_le_mul_of_nonneg_left hST hfac_nn
        _ = ((n : ℝ) - 1) * ((Nat.factorial n : ℝ) * Rhs) := by ring
    nlinarith
  by_contra hno
  push Not at hno
  have huniv_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨Equiv.refl _⟩
  have hstrict : (∑ _σ : Equiv.Perm (Fin n), Rhs) <
      ∑ σ : Equiv.Perm (Fin n), S * cyclicSum a b (x ∘ σ) := by
    refine Finset.sum_lt_sum_of_nonempty huniv_ne fun σ _ ↦ ?_
    have hσ := hno σ
    rwa [hinv_sum σ, hinv_pow σ] at hσ
  linarith

/-- The subset $\lambda([0, \infty)^n) \subseteq \mathrm{Fin}\, n \to \mathbb{R}$ of nonnegative
$n$-tuples satisfying the cyclic arrangement inequality for exponents `(a, b)`. -/
def validArrangementSet (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧
    (∑ i : Fin n, x i) * cyclicSum a b x ≤ (∑ i : Fin n, x i ^ exponentC a b) ^ 2}

/-- Theorem 1.6(ii) (`\label{thm:arrangement}`): in the triangle region ($a, b \ge 0$), for any
bounded, Lebesgue measurable, permutation-invariant subset $R \subseteq [0, \infty)^n$
($n \ge 2$),
$$\mathrm{vol}\, \lambda(R) \ge \frac{\mathrm{vol}\, R}{n - 1} \quad (n \ne 6), \qquad
  \mathrm{vol}\, \lambda(R) \ge \frac{\mathrm{vol}\, R}{10} \quad (n = 6).$$
Proved unconditionally for all $n \ge 2$ under standard Lean axioms. -/
theorem thm_arrangement_volume {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htri : InTriangleRegion a b) {R : Set (Fin n → ℝ)}
    (hR_nonneg : ∀ x ∈ R, ∀ i, 0 ≤ x i)
    (hR_bdd : Bornology.IsBounded R)
    (hR_meas : MeasurableSet R)
    (hR_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), x ∈ R → x ∘ σ ∈ R) :
    (n ≠ 6 →
      (MeasureTheory.volume R).toReal / ((n : ℝ) - 1) ≤
        (MeasureTheory.volume (R ∩ validArrangementSet n a b)).toReal) ∧
    (n = 6 →
      (MeasureTheory.volume R).toReal / 10 ≤
        (MeasureTheory.volume (R ∩ validArrangementSet n a b)).toReal) := by
  have hfin : MeasureTheory.volume R < ⊤ := hR_bdd.measure_lt_top
  have h_cover_bound : ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin n)),
      (∀ x ∈ R, ∃ k : Fin m, x ∘ π k ∈ validArrangementSet n a b) →
      MeasureTheory.volume R ≤
        (m : ENNReal) * MeasureTheory.volume (R ∩ validArrangementSet n a b) := by
    intro m π hcov
    have hsub : R ⊆ ⋃ k : Fin m,
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm) ⁻¹'
          (R ∩ validArrangementSet n a b) := by
      intro x hxR
      obtain ⟨k, hk⟩ := hcov x hxR
      rw [Set.mem_iUnion]
      refine ⟨k, ?_⟩
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm x) ∈
        R ∩ validArrangementSet n a b
      have hcomp :
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm x) = x ∘ π k := by
        ext i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rw [hcomp]
      exact ⟨hR_perm (π k) x hxR, hk⟩
    calc MeasureTheory.volume R
        ≤ MeasureTheory.volume (⋃ k : Fin m,
            (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm) ⁻¹'
              (R ∩ validArrangementSet n a b)) := MeasureTheory.measure_mono hsub
      _ ≤ ∑' k : Fin m, MeasureTheory.volume
            ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm) ⁻¹'
              (R ∩ validArrangementSet n a b)) := MeasureTheory.measure_iUnion_le _
      _ = ∑ k : Fin m, MeasureTheory.volume
            ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm) ⁻¹'
              (R ∩ validArrangementSet n a b)) := tsum_fintype _
      _ = ∑ _k : Fin m, MeasureTheory.volume (R ∩ validArrangementSet n a b) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft
            (fun _ : Fin n ↦ ℝ) (π k).symm
          exact hmp.measure_preimage_emb
            (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (π k).symm).measurableEmbedding _
      _ = (m : ENNReal) * MeasureTheory.volume (R ∩ validArrangementSet n a b) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun hn6 ↦ ?_, fun hn6 ↦ ?_⟩
  · by_cases hn4 : n = 4
    · subst hn4
      have heq : R ∩ validArrangementSet 4 a b = R := by
        ext x
        simp only [Set.mem_inter_iff, validArrangementSet, Set.mem_ofPred_eq,
          and_iff_left_iff_imp]
        intro hxR
        exact ⟨hR_nonneg x hxR, holdsFor_four htri x (hR_nonneg x hxR)⟩
      rw [heq]
      have hpos : (0 : ℝ) ≤ (MeasureTheory.volume R).toReal := ENNReal.toReal_nonneg
      have hden : (1 : ℝ) ≤ (4 : ℝ) - 1 := by norm_num
      exact div_le_self hpos hden
    · obtain ⟨π, hπ⟩ := (lem_hamilton n hn).1 hn4 hn6
      have hvol_le := h_cover_bound (n - 1) π fun x hxR ↦ by
        obtain ⟨k, hk⟩ := prop_arr_cycleCover (Λ := 1) hn le_rfl (Nat.one_mul (n - 1)).symm
          ha hb htri hπ (hR_nonneg x hxR)
        exact ⟨k, fun i ↦ hR_nonneg x hxR (π k i), hk⟩
      have hfin_inter : MeasureTheory.volume (R ∩ validArrangementSet n a b) < ⊤ :=
        lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hfin
      have htoReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin_inter.ne) hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at htoReal
      have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (div_le_iff₀' hn_sub_pos).mpr htoReal
  · subst hn6
    obtain ⟨π, hπ⟩ := exists_directedCycleCover_six
    have hvol_le := h_cover_bound 10 π fun x hxR ↦ by
      obtain ⟨k, hk⟩ := prop_arr_cycleCover (by omega : 2 ≤ 6) (by omega : 1 ≤ 2) rfl ha hb
        htri hπ (hR_nonneg x hxR)
      exact ⟨k, fun i ↦ hR_nonneg x hxR (π k i), hk⟩
    have hfin_inter : MeasureTheory.volume (R ∩ validArrangementSet 6 a b) < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hfin
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin_inter.ne) hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
    push_cast at htoReal
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 10)).mpr htoReal

end Papers.arxiv_2610_33653
