module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01019.HilbertAux
public import Papers.arxiv_2601_01019.SemiformalCalculus

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Semiformal Proof of the Transcendence of $\mathrm{e}$

This module completes the semiformal proof of the transcendence of $\mathrm{e}$ over $\mathbb{Z}$
and $\mathbb{Q}$ from Section 3 of Martin Klazar's paper *"The transcendence of $\mathrm{e}$ via
formal power series"* (`arXiv:2601.01019v8`) under standard Lean axioms:

1. **Exponential Newton-integral bound**:
   `isEntire_X_pow_mul_rescale_neg_one_formalExp`, `abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg`,
   and `abs_newtonInt_X_pow_mul_exp_neg_le` establish the bound
   $\left|\int_0^x t^k \cdot \mathrm{Exp}(-t)\right| \le x^{k + 1} \mathrm{e}^x$ for all $x \ge 0$
   and $k \in \mathbb{N}$ directly from two values of the formal primitive.
2. **Semiformal Euler identity**:
   `X_pow_mul_rescale_neg_one_formalExp_eq_mk`, `hasImproperNewtonInt_X_pow_mul_exp_neg`,
   `improperNewtonIntExists_X_pow_mul_exp_neg`, `improperNewtonInt_X_pow_mul_exp_neg`, and
   `improperNewtonInt_mk_alternating_factorial` prove
   $\int_0^{+\infty} x^k \cdot \mathrm{Exp}(-x) =
   \int_0^{+\infty} \sum_{n \ge k} \frac{(-1)^{n - k}}{(n - k)!} x^n = k!$
   by induction on $k \in \mathbb{N}$ using the formal derivative identity
   $(x^k \mathrm{Exp}(-x))' = k x^{k - 1} \mathrm{Exp}(-x) - x^k \mathrm{Exp}(-x)$ and the
   semiformal Newton integral of a derivative.
3. **Semiformal transcendence of $\mathrm{e}$**:
   `klazar_exp_relation_ne_zero` proves $\sum_{j=0}^n a_j \mathrm{e}^j \ne 0$ for all $n > 0$
   and $a_0, \dots, a_n \in \mathbb{Z}$ with $a_0 \ne 0$ by splitting
   $\int_0^{+\infty} p_r(x) \mathrm{Exp}(-x) = \int_0^j + \int_j^{+\infty}$, computing the tail sum
   $B_r$ via semiformal Taylor shifts, bounding the finite part $A_r$ exponentially in $r$, and
   comparing against the factorial growth of $|B_r|$; `klazar_transcendental_exp_one` deduces
   transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and $\mathbb{Q}$, accompanied by concrete
   non-degenerate benchmark instantiations.

## Main declarations

* `Papers.arxiv_2601_01019.isEntire_X_pow_mul_rescale_neg_one_formalExp`: entireness of
  $X^k \cdot \mathrm{Exp}(-X)$.
* `Papers.arxiv_2601_01019.abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg`: bound
  $\left|\int_0^x t^k \cdot \mathrm{Exp}(-t)\right| \le x^{k + 1} \mathrm{e}^x$ for $x \ge 0$.
* `Papers.arxiv_2601_01019.abs_newtonInt_X_pow_mul_exp_neg_le`: specialization to
  $x = i \in \mathbb{N}$.
* `Papers.arxiv_2601_01019.X_pow_mul_rescale_neg_one_formalExp_eq_mk`: explicit coefficient
  expansion $X^k \cdot \mathrm{Exp}(-X) = \sum_{n \ge k} \frac{(-1)^{n - k}}{(n - k)!} X^n$.
* `Papers.arxiv_2601_01019.hasImproperNewtonInt_X_pow_mul_exp_neg`,
  `Papers.arxiv_2601_01019.improperNewtonIntExists_X_pow_mul_exp_neg`,
  `Papers.arxiv_2601_01019.improperNewtonInt_X_pow_mul_exp_neg`,
  `Papers.arxiv_2601_01019.improperNewtonInt_mk_alternating_factorial`: semiformal Euler
  identity
  $\int_0^{+\infty} x^k \cdot \mathrm{Exp}(-x) =
  \int_0^{+\infty} \sum_{n \ge k} \frac{(-1)^{n - k}}{(n - k)!} x^n = k!$.
* `Papers.arxiv_2601_01019.klazar_exp_relation_ne_zero`: nonvanishing of integer exponential
  relations $\sum_{j=0}^n a_j \mathrm{e}^j \ne 0$ with $n > 0$ and $a_0 \ne 0$.
* `Papers.arxiv_2601_01019.klazar_transcendental_exp_one`: transcendence of $\mathrm{e}$ over
  $\mathbb{Z}$ and $\mathbb{Q}$.
* `Papers.arxiv_2601_01019.benchmark_improperNewtonInt_sq_exp_neg`,
  `Papers.arxiv_2601_01019.benchmark_exp_quadratic_relation_ne_zero`: concrete benchmark
  instantiations.

## Source correspondence

`SFtwoP.tex` (`arXiv:2601.01019v8`, Section 3, lines 873–1022):

* Proposition `\ref{prop_fakeLM}` (lines 877–883):
  `abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg`, `abs_newtonInt_X_pow_mul_exp_neg_le`.
* Proposition `\ref{prop_formalEuId}` (Euler's identity, lines 897–903):
  `X_pow_mul_rescale_neg_one_formalExp_eq_mk`, `hasImproperNewtonInt_X_pow_mul_exp_neg`,
  `improperNewtonIntExists_X_pow_mul_exp_neg`, `improperNewtonInt_X_pow_mul_exp_neg`,
  `improperNewtonInt_mk_alternating_factorial`.
* Semiformal proof of the transcendence of $\mathrm{e}$ (lines 955–1022):
  `klazar_exp_relation_ne_zero`, `klazar_transcendental_exp_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_01019

open Filter Topology
open scoped Nat Polynomial PowerSeries

/-! ### 1. Exponential bound on finite Newton integrals -/

/-- For every $k \in \mathbb{N}$, the formal power series $X^k \cdot \mathrm{Exp}(-X)$ is
entire. -/
theorem isEntire_X_pow_mul_rescale_neg_one_formalExp (k : ℕ) :
    (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp).IsEntire :=
  (PowerSeries.isEntire_X.pow k).mul (isEntire_formalExp.rescale (-1))

/-- For any $x \ge 0$ and $k \in \mathbb{N}$, the Newton integral of $X^k \cdot \mathrm{Exp}(-X)$
on $[0, x]$ satisfies
$\left|\int_0^x t^k \cdot \mathrm{Exp}(-t)\right| \le x^{k + 1} \mathrm{e}^x$. -/
theorem abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |newtonInt (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp) 0 x| ≤
      x ^ (k + 1) * Real.exp x := by
  let f : ℝ⟦X⟧ := PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp
  let F : ℝ⟦X⟧ := MvPowerSeries.primitive () f
  have hf : f.IsEntire := isEntire_X_pow_mul_rescale_neg_one_formalExp k
  have hF : F.IsEntire := isEntire_primitive_real hf
  have hF0 : F.evalAt (0 : ℝ) = 0 := by
    rw [PowerSeries.evalAt_at_zero, constantCoeff_primitive, map_zero]
  rw [newtonInt_def, hF0, sub_zero, ← Real.norm_eq_abs]
  refine (hF.norm_evalAt_le x).trans ?_
  let g : ℕ → ℝ := fun m ↦ ‖PowerSeries.coeff m F‖ * ‖x‖ ^ m
  have hg : Summable g := hF.summable_norm_coeff_mul_pow ‖x‖
  have hsplit : (∑' m : ℕ, g m) = ∑' m : ℕ, g (m + (k + 1)) := by
    have hsum := hg.sum_add_tsum_nat_add (k + 1)
    have hzero : (∑ m ∈ Finset.range (k + 1), g m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      cases m with
      | zero =>
        simp only [g, F, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_primitive, norm_zero, zero_mul]
      | succ n =>
        have hnk : n < k := Nat.succ_lt_succ_iff.mp hm
        have hfn : PowerSeries.coeff n f = 0 := by
          have hdvd : (PowerSeries.X : ℝ⟦X⟧) ^ k ∣ f := dvd_mul_right _ _
          exact PowerSeries.X_pow_dvd_iff.mp hdvd n hnk
        simp only [g, F, coeff_primitive_succ, hfn, mul_zero, norm_zero, zero_mul]
    rw [hzero, zero_add] at hsum
    exact hsum.symm
  rw [hsplit]
  have hbound : ∀ m : ℕ, g (m + (k + 1)) ≤ x ^ (k + 1) * (x ^ m / (m ! : ℝ)) := by
    intro m
    have hm_eq : m + (k + 1) = (m + k) + 1 := by omega
    have hcoeff_f : PowerSeries.coeff (m + k) f = (-1 : ℝ) ^ m * (m ! : ℝ)⁻¹ := by
      dsimp only [f]
      rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale, coeff_formalExp]
    have hcoeff_F : PowerSeries.coeff (m + (k + 1)) F =
        ((m + k + 1 : ℕ) : ℝ)⁻¹ * ((-1 : ℝ) ^ m * (m ! : ℝ)⁻¹) := by
      rw [hm_eq]
      dsimp only [F]
      rw [coeff_primitive_succ, hcoeff_f]
      simp only [map_inv₀, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    have hnorm_F : ‖PowerSeries.coeff (m + (k + 1)) F‖ ≤ (m ! : ℝ)⁻¹ := by
      rw [hcoeff_F, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, Real.norm_natCast, Real.norm_natCast]
      have hge1 : (1 : ℝ) ≤ (m + k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (m + k)
      have hinv1 : ((m + k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      calc
        ((m + k + 1 : ℕ) : ℝ)⁻¹ * (m ! : ℝ)⁻¹
            ≤ 1 * (m ! : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hinv1 (by positivity)
        _ = (m ! : ℝ)⁻¹ := one_mul _
    have hnorm_x : ‖x‖ ^ (m + (k + 1)) = x ^ (k + 1) * x ^ m := by
      rw [Real.norm_of_nonneg hx, pow_add, mul_comm (x ^ m)]
    calc
      g (m + (k + 1)) = ‖PowerSeries.coeff (m + (k + 1)) F‖ * ‖x‖ ^ (m + (k + 1)) := rfl
      _ ≤ (m ! : ℝ)⁻¹ * (x ^ (k + 1) * x ^ m) := by
          rw [hnorm_x]
          exact mul_le_mul_of_nonneg_right hnorm_F (by positivity)
      _ = x ^ (k + 1) * (x ^ m / (m ! : ℝ)) := by ring
  have hs1 : Summable (fun m : ℕ ↦ g (m + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr hg
  have hs2 : Summable (fun m : ℕ ↦ x ^ (k + 1) * (x ^ m / (m ! : ℝ))) :=
    (Real.summable_pow_div_factorial x).mul_left (x ^ (k + 1))
  refine (hs1.tsum_le_tsum hbound hs2).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- For all $i, k \in \mathbb{N}$,
$\left|\int_0^i x^k \cdot \mathrm{Exp}(-x)\right| \le i^{k + 1} \mathrm{e}^i$. -/
theorem abs_newtonInt_X_pow_mul_exp_neg_le (i k : ℕ) :
    |newtonInt (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp) 0 (i : ℝ)| ≤
      (i : ℝ) ^ (k + 1) * Real.exp (i : ℝ) :=
  abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg (Nat.cast_nonneg i) k

/-! ### 2. Semiformal Euler identity -/

/-- For every $k \in \mathbb{N}$, the improper Newton integral of $X^k \cdot \mathrm{Exp}(-X)$ on
$[0, +\infty)$ exists and equals $k!$. -/
theorem hasImproperNewtonInt_X_pow_mul_exp_neg (k : ℕ) :
    HasImproperNewtonInt (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp) 0 (k ! : ℝ) := by
  induction k with
  | zero =>
    simpa using hasImproperNewtonInt_rescale_neg_one_formalExp
  | succ k ih =>
    let F : ℕ → ℝ⟦X⟧ := fun m ↦ PowerSeries.X ^ m * PowerSeries.rescale (-1) formalExp
    have hFk : (F k).IsEntire := isEntire_X_pow_mul_rescale_neg_one_formalExp k
    have hFk1 : (F (k + 1)).IsEntire := isEntire_X_pow_mul_rescale_neg_one_formalExp (k + 1)
    have hdX : d⁄dX (PowerSeries.X ^ (k + 1) : ℝ⟦X⟧) =
        ((k + 1 : ℕ) : ℝ) • PowerSeries.X ^ k := by
      ext n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      split_ifs with h1 h2 h2
      · obtain rfl : n = k := Nat.succ.inj h1
        simp
      · omega
      · omega
      · simp
    have hderiv : d⁄dX (F (k + 1)) = ((k + 1 : ℕ) : ℝ) • F k + (-1 : ℝ) • F (k + 1) := by
      dsimp only [F]
      rw [derivative_mul_leibniz, derivative_rescale_smul, derivative_formalExp, hdX,
        mul_smul_comm, smul_mul_assoc, add_comm]
    have hFk1_eq : F (k + 1) = ((k + 1 : ℕ) : ℝ) • F k + (-1 : ℝ) • d⁄dX (F (k + 1)) := by
      ext n
      simp only [hderiv, map_add, PowerSeries.coeff_smul, smul_eq_mul]
      ring
    have hd_lim : HasImproperNewtonInt (d⁄dX (F (k + 1))) 0 0 := by
      rw [hasImproperNewtonInt_def]
      have heval : ∀ x : ℝ, (F (k + 1)).evalAt x = x ^ (k + 1) * Real.exp (-x) := by
        intro x
        dsimp only [F]
        rw [(PowerSeries.isEntire_X.pow (k + 1)).evalAt_mul (isEntire_formalExp.rescale (-1)) x,
          PowerSeries.isEntire_X.evalAt_pow (k + 1) x, PowerSeries.evalAt_X x,
          evalAt_rescale_formalExp (-1) x, neg_one_mul]
      have hnewton : ∀ b : ℝ,
          newtonInt (d⁄dX (F (k + 1))) 0 b = b ^ (k + 1) * Real.exp (-b) := by
        intro b
        rw [newtonInt_derivative hFk1 0 b, heval b, heval 0, zero_pow (Nat.succ_ne_zero k),
          zero_mul, sub_zero]
      simp_rw [hnewton]
      exact Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
    have hcomb := hasImproperNewtonInt_linear_comb hFk hFk1.derivative
      ((k + 1 : ℕ) : ℝ) (-1 : ℝ) ih hd_lim
    rw [← hFk1_eq] at hcomb
    have hfact : ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) + (-1 : ℝ) * 0 = (((k + 1)! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    rwa [hfact] at hcomb

/-- For every $k \in \mathbb{N}$, the improper Newton integral
$\int_0^{+\infty} x^k \cdot \mathrm{Exp}(-x)$ exists. -/
theorem improperNewtonIntExists_X_pow_mul_exp_neg (k : ℕ) :
    ImproperNewtonIntExists (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp) 0 :=
  (hasImproperNewtonInt_X_pow_mul_exp_neg k).exists

/-- For every $k \in \mathbb{N}$,
$\int_0^{+\infty} x^k \cdot \mathrm{Exp}(-x) = k!$. -/
theorem improperNewtonInt_X_pow_mul_exp_neg (k : ℕ) :
    improperNewtonInt (PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp) 0 = (k ! : ℝ) :=
  (hasImproperNewtonInt_X_pow_mul_exp_neg k).improperNewtonInt_eq

/-- Explicit coefficient expansion of $X^k \cdot \mathrm{Exp}(-X)$:
$X^k \cdot \mathrm{Exp}(-X) = \sum_{n \ge k} \frac{(-1)^{n - k}}{(n - k)!} X^n$. -/
theorem X_pow_mul_rescale_neg_one_formalExp_eq_mk (k : ℕ) :
    PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp =
      PowerSeries.mk fun n : ℕ ↦
        if k ≤ n then (-1 : ℝ) ^ (n - k) / ((n - k)! : ℝ) else 0 := by
  ext n
  rw [PowerSeries.coeff_mk]
  split_ifs with hkn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale, coeff_formalExp,
      Nat.add_sub_cancel, div_eq_mul_inv]
  · have hnk : n < k := lt_of_not_ge hkn
    have hdvd : (PowerSeries.X : ℝ⟦X⟧) ^ k ∣
        PowerSeries.X ^ k * PowerSeries.rescale (-1) formalExp := dvd_mul_right _ _
    exact PowerSeries.X_pow_dvd_iff.mp hdvd n hnk

/-- Semiformal Euler identity in explicit series form:
$\int_0^{+\infty} \sum_{n \ge k} \frac{(-1)^{n - k}}{(n - k)!} x^n = k!$. -/
theorem improperNewtonInt_mk_alternating_factorial (k : ℕ) :
    improperNewtonInt
      (PowerSeries.mk fun n : ℕ ↦
        if k ≤ n then (-1 : ℝ) ^ (n - k) / ((n - k)! : ℝ) else 0) 0 = (k ! : ℝ) := by
  rw [← X_pow_mul_rescale_neg_one_formalExp_eq_mk k, improperNewtonInt_X_pow_mul_exp_neg k]

/-! ### 3. Semiformal proof of the transcendence of $\mathrm{e}$ -/

private lemma coe_polynomial_eq_sum_range (q : ℝ[X]) {M : ℕ} (hM : q.natDegree ≤ M) :
    (q : ℝ⟦X⟧) = ∑ s ∈ Finset.range (M + 1), q.coeff s • PowerSeries.X ^ s := by
  ext k
  rw [Polynomial.coeff_coe, map_sum (PowerSeries.coeff k)]
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hk : k < M + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro s _ hsk
      rw [PowerSeries.coeff_X_pow, ite_eq_right hsk.symm, mul_zero]
    · intro hk_mem
      exact absurd (Finset.mem_range.mpr hk) hk_mem
  · rw [not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM hk)]
    refine (Finset.sum_eq_zero fun s hs ↦ ?_).symm
    have hsk : s ≠ k := by
      rw [Finset.mem_range] at hs
      omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right hsk.symm, mul_zero]

private lemma newtonInt_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ⟦X⟧)
    (hg : ∀ i ∈ s, (g i).IsEntire) (u v : ℝ) :
    newtonInt (∑ i ∈ s, g i) u v = ∑ i ∈ s, newtonInt (g i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [newtonInt_def]
  | @insert a s has ih =>
    have ha : (g a).IsEntire := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, (g i).IsEntire := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_ent : (∑ i ∈ s, g i).IsEntire := PowerSeries.IsEntire.sum hs
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hcomb : g a + ∑ i ∈ s, g i = (1 : ℝ) • g a + (1 : ℝ) • ∑ i ∈ s, g i := by
      rw [one_smul, one_smul]
    rw [hcomb, newtonInt_linear_comb ha hsum_ent u v 1 1, one_mul, one_mul, ih hs]

private lemma improperNewtonIntExists_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ⟦X⟧)
    (hg : ∀ i ∈ s, (g i).IsEntire) (u : ℝ) (hint : ∀ i ∈ s, ImproperNewtonIntExists (g i) u) :
    ImproperNewtonIntExists (∑ i ∈ s, g i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [newtonInt_def]
  | @insert a s has ih =>
    have ha : (g a).IsEntire := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, (g i).IsEntire := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_ent : (∑ i ∈ s, g i).IsEntire := PowerSeries.IsEntire.sum hs
    have hint_a : ImproperNewtonIntExists (g a) u := hint a (Finset.mem_insert_self a s)
    have hint_s : ImproperNewtonIntExists (∑ i ∈ s, g i) u :=
      ih hs (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert has]
    have hcomb : g a + ∑ i ∈ s, g i = (1 : ℝ) • g a + (1 : ℝ) • ∑ i ∈ s, g i := by
      rw [one_smul, one_smul]
    rw [hcomb]
    exact improperNewtonIntExists_linear_comb ha hsum_ent 1 1 hint_a hint_s

private lemma improperNewtonInt_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ⟦X⟧)
    (hg : ∀ i ∈ s, (g i).IsEntire) (u : ℝ) (hint : ∀ i ∈ s, ImproperNewtonIntExists (g i) u) :
    improperNewtonInt (∑ i ∈ s, g i) u = ∑ i ∈ s, improperNewtonInt (g i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : HasImproperNewtonInt (0 : ℝ⟦X⟧) u 0 := by
      simp [newtonInt_def]
    simpa using h0.improperNewtonInt_eq
  | @insert a s has ih =>
    have ha : (g a).IsEntire := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, (g i).IsEntire := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_ent : (∑ i ∈ s, g i).IsEntire := PowerSeries.IsEntire.sum hs
    have hint_a : ImproperNewtonIntExists (g a) u := hint a (Finset.mem_insert_self a s)
    have hint_s : ImproperNewtonIntExists (∑ i ∈ s, g i) u :=
      improperNewtonIntExists_finset_sum s g hs u (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hcomb : g a + ∑ i ∈ s, g i = (1 : ℝ) • g a + (1 : ℝ) • ∑ i ∈ s, g i := by
      rw [one_smul, one_smul]
    rw [hcomb, improperNewtonInt_linear_comb ha hsum_ent 1 1 hint_a hint_s, one_mul, one_mul,
      ih hs (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

private lemma improperNewtonIntExists_smul_zero {f : ℝ⟦X⟧} (hf : f.IsEntire) (c : ℝ)
    (h : ImproperNewtonIntExists f 0) :
    ImproperNewtonIntExists (c • f) 0 := by
  have h0 : ImproperNewtonIntExists (0 : ℝ⟦X⟧) 0 :=
    ⟨0, by simp [newtonInt_def]⟩
  have hcomb : c • f = c • f + (0 : ℝ) • (0 : ℝ⟦X⟧) := by simp
  rw [hcomb]
  exact improperNewtonIntExists_linear_comb hf PowerSeries.isEntire_zero c 0 h h0

private lemma improperNewtonInt_smul_zero {f : ℝ⟦X⟧} (hf : f.IsEntire) (c : ℝ)
    (h : ImproperNewtonIntExists f 0) :
    improperNewtonInt (c • f) 0 = c * improperNewtonInt f 0 := by
  have h0 : ImproperNewtonIntExists (0 : ℝ⟦X⟧) 0 :=
    ⟨0, by simp [newtonInt_def]⟩
  have hcomb : c • f = c • f + (0 : ℝ) • (0 : ℝ⟦X⟧) := by simp
  rw [hcomb, improperNewtonInt_linear_comb hf PowerSeries.isEntire_zero c 0 h h0, zero_mul,
    add_zero]

private lemma improperNewtonInt_smul {f : ℝ⟦X⟧} (hf : f.IsEntire) (c u : ℝ)
    (h : ImproperNewtonIntExists f u) :
    improperNewtonInt (c • f) u = c * improperNewtonInt f u := by
  have h0 : ImproperNewtonIntExists (0 : ℝ⟦X⟧) u :=
    ⟨0, by simp [newtonInt_def]⟩
  have hcomb : c • f = c • f + (0 : ℝ) • (0 : ℝ⟦X⟧) := by simp
  rw [hcomb, improperNewtonInt_linear_comb hf PowerSeries.isEntire_zero c 0 h h0, zero_mul,
    add_zero]

private lemma poly_mul_exp_neg_eq_sum (q : ℝ[X]) {M : ℕ} (hM : q.natDegree ≤ M) :
    (q : ℝ⟦X⟧) * PowerSeries.rescale (-1) formalExp =
      ∑ s ∈ Finset.range (M + 1),
        q.coeff s • (PowerSeries.X ^ s * PowerSeries.rescale (-1) formalExp) := by
  rw [coe_polynomial_eq_sum_range q hM, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc]

private lemma improperNewtonIntExists_poly_mul_exp_neg (q : ℝ[X]) (u : ℝ) :
    ImproperNewtonIntExists ((q : ℝ⟦X⟧) * PowerSeries.rescale (-1) formalExp) u := by
  rw [← improperNewtonIntExists_add_adjacent_iff _ 0 u,
    poly_mul_exp_neg_eq_sum q le_rfl]
  refine improperNewtonIntExists_finset_sum _ _ (fun s _ ↦ ?_) 0 (fun s _ ↦ ?_)
  · exact (isEntire_X_pow_mul_rescale_neg_one_formalExp s).smul (q.coeff s)
  · exact improperNewtonIntExists_smul_zero
      (isEntire_X_pow_mul_rescale_neg_one_formalExp s) (q.coeff s)
      (improperNewtonIntExists_X_pow_mul_exp_neg s)

private lemma improperNewtonInt_poly_mul_exp_neg_zero (q : ℝ[X]) {M : ℕ}
    (hM : q.natDegree ≤ M) :
    improperNewtonInt ((q : ℝ⟦X⟧) * PowerSeries.rescale (-1) formalExp) 0 =
      ∑ s ∈ Finset.range (M + 1), q.coeff s * (s ! : ℝ) := by
  rw [poly_mul_exp_neg_eq_sum q hM, improperNewtonInt_finset_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [improperNewtonInt_smul_zero (isEntire_X_pow_mul_rescale_neg_one_formalExp s)
      (q.coeff s) (improperNewtonIntExists_X_pow_mul_exp_neg s),
      improperNewtonInt_X_pow_mul_exp_neg s]
  · intro s _
    exact (isEntire_X_pow_mul_rescale_neg_one_formalExp s).smul (q.coeff s)
  · intro s _
    exact improperNewtonIntExists_smul_zero
      (isEntire_X_pow_mul_rescale_neg_one_formalExp s) (q.coeff s)
      (improperNewtonIntExists_X_pow_mul_exp_neg s)

private lemma exp_mul_improperNewtonInt_hilbertPoly (n r j : ℕ) :
    Real.exp (j : ℝ) *
      improperNewtonInt
        (((Polynomial.map (Int.castRingHom ℝ) (hilbertPoly n r) : ℝ[X]) : ℝ⟦X⟧) *
          PowerSeries.rescale (-1) formalExp) (j : ℝ) =
      ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
        ((Polynomial.taylor (j : ℤ) (hilbertPoly n r)).coeff s : ℝ) * (s ! : ℝ) := by
  let pR : ℝ[X] := Polynomial.map (Int.castRingHom ℝ) (hilbertPoly n r)
  let E : ℝ⟦X⟧ := PowerSeries.rescale (-1) formalExp
  have hpR : (pR : ℝ⟦X⟧).IsEntire := PowerSeries.isEntire_coe pR
  have hE : E.IsEntire := isEntire_formalExp.rescale (-1)
  have hf_ent : ((pR : ℝ⟦X⟧) * E).IsEntire := hpR.mul hE
  have hf_ex : ImproperNewtonIntExists ((pR : ℝ⟦X⟧) * E) (j : ℝ) :=
    improperNewtonIntExists_poly_mul_exp_neg pR (j : ℝ)
  have hshift_exp : shift (-(j : ℝ)) E = Real.exp (j : ℝ) • E := by
    have hdiv : (j : ℝ) / (-1 : ℝ) = -(j : ℝ) := by ring
    have h := shift_rescale_formalExp (a := (-1 : ℝ)) (b := (j : ℝ)) (by norm_num)
    rwa [hdiv] at h
  have hsmul_eq : Real.exp (j : ℝ) • ((pR : ℝ⟦X⟧) * E) = (pR : ℝ⟦X⟧) * shift (-(j : ℝ)) E := by
    rw [hshift_exp, mul_smul_comm]
  have hshift_ent : ((pR : ℝ⟦X⟧) * shift (-(j : ℝ)) E).IsEntire := hpR.mul (isEntire_shift hE)
  have hshift_ex : ImproperNewtonIntExists ((pR : ℝ⟦X⟧) * shift (-(j : ℝ)) E) (0 + (j : ℝ)) := by
    rw [← hsmul_eq, zero_add]
    exact improperNewtonIntExists_add_adjacent_iff _ 0 (j : ℝ) |>.mp
      (improperNewtonIntExists_smul_zero hf_ent (Real.exp (j : ℝ))
        (improperNewtonIntExists_poly_mul_exp_neg pR 0))
  have hcalc : Real.exp (j : ℝ) * improperNewtonInt ((pR : ℝ⟦X⟧) * E) (j : ℝ) =
      improperNewtonInt
        (((Polynomial.taylor (j : ℝ) pR : ℝ[X]) : ℝ⟦X⟧) * E) 0 := by
    rw [← improperNewtonInt_smul hf_ent (Real.exp (j : ℝ)) (j : ℝ) hf_ex, hsmul_eq]
    conv_lhs => arg 2; rw [← zero_add (j : ℝ)]
    rw [← improperNewtonInt_shift hshift_ent 0 (j : ℝ) (Or.inr hshift_ex),
      shift_mul hpR (isEntire_shift hE) (j : ℝ), shift_polynomial (j : ℝ) pR,
      shift_shift hE (-(j : ℝ)) (j : ℝ), neg_add_cancel, shift_zero]
  rw [hcalc]
  have hdeg : (Polynomial.taylor (j : ℝ) pR).natDegree ≤ (n + 1) * (r + 1) := by
    rw [Polynomial.natDegree_taylor]
    exact (Polynomial.natDegree_map_le).trans (natDegree_hilbertPoly_le n r)
  rw [improperNewtonInt_poly_mul_exp_neg_zero (Polynomial.taylor (j : ℝ) pR) hdeg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have htaylor : Polynomial.taylor (j : ℝ) pR =
      Polynomial.map (Int.castRingHom ℝ) (Polynomial.taylor (j : ℤ) (hilbertPoly n r)) := by
    change Polynomial.taylor (algebraMap ℤ ℝ (j : ℤ))
        (Polynomial.map (algebraMap ℤ ℝ) (hilbertPoly n r)) =
      Polynomial.map (algebraMap ℤ ℝ) (Polynomial.taylor (j : ℤ) (hilbertPoly n r))
    exact (Polynomial.map_taylor (hilbertPoly n r) (j : ℤ) (algebraMap ℤ ℝ)).symm
  rw [htaylor, Polynomial.coeff_map, eq_intCast]

/-- Main theorem of Section 3: for any $n > 0$ and integers $a_0, \dots, a_n$ with $a_0 \ne 0$,
$\sum_{j=0}^n a_j \mathrm{e}^j \ne 0$, proved via Klazar's semiformal Newton integration
argument. -/
theorem klazar_exp_relation_ne_zero {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → ℤ)
    (ha0 : a 0 ≠ 0) :
    ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) ≠ 0 := by
  intro hsum
  obtain ⟨L, _, hL_bound⟩ := exists_coeff_bound_hilbertPoly n
  let K : ℝ := 2 * (L : ℝ) * (n : ℝ) ^ (n + 1)
  let D : ℝ := (n + 2 : ℝ) * (L : ℝ) * (n : ℝ) ^ (n + 2) * Real.exp (n : ℝ)
  let C : ℝ := (∑ j : Fin (n + 1), |(a j : ℝ)| * Real.exp (j : ℝ)) * D
  have htend : Filter.Tendsto (fun r : ℕ ↦ C * (K ^ r / (r ! : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul C
  have hev : ∀ᶠ r : ℕ in Filter.atTop, C * (K ^ r / (r ! : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  obtain ⟨r, hr_ge, _, _, hr_fact⟩ := exists_hilbertB_ne_zero n a ha0 R₀
  let pR : ℝ[X] := Polynomial.map (Int.castRingHom ℝ) (hilbertPoly n r)
  let E : ℝ⟦X⟧ := PowerSeries.rescale (-1) formalExp
  let f : ℝ⟦X⟧ := (pR : ℝ⟦X⟧) * E
  let I : ℝ := improperNewtonInt f 0
  have hf_ex0 : ImproperNewtonIntExists f 0 := improperNewtonIntExists_poly_mul_exp_neg pR 0
  have hsplit : ∀ j : Fin (n + 1),
      (a j : ℝ) * Real.exp (j : ℝ) * I =
        (a j : ℝ) * Real.exp (j : ℝ) * newtonInt f 0 (j : ℝ) +
          (a j : ℝ) * Real.exp (j : ℝ) * improperNewtonInt f (j : ℝ) := by
    intro j
    have hI : I = newtonInt f 0 (j : ℝ) + improperNewtonInt f (j : ℝ) :=
      improperNewtonInt_add_adjacent f 0 (j : ℝ) (Or.inl hf_ex0)
    rw [hI, mul_add]
  let A : ℝ := ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) * newtonInt f 0 (j : ℝ)
  have hB_eq : (∑ j : Fin (n + 1),
      (a j : ℝ) * Real.exp (j : ℝ) * improperNewtonInt f (j : ℝ)) = (hilbertB n a r : ℝ) := by
    rw [hilbertB_def]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
    exact congrArg ((a j : ℝ) * ·) (exp_mul_improperNewtonInt_hilbertPoly n r j)
  have hAB : A + (hilbertB n a r : ℝ) = 0 := by
    calc
      A + (hilbertB n a r : ℝ)
          = ∑ j : Fin (n + 1),
              ((a j : ℝ) * Real.exp (j : ℝ) * newtonInt f 0 (j : ℝ) +
                (a j : ℝ) * Real.exp (j : ℝ) * improperNewtonInt f (j : ℝ)) := by
            rw [← hB_eq, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) * I := by
            refine Finset.sum_congr rfl fun j _ ↦ (hsplit j).symm
      _ = (∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ)) * I := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hsum, zero_mul]
  have hB_abs : |(hilbertB n a r : ℝ)| = |A| := by
    rw [eq_neg_of_add_eq_zero_right hAB, abs_neg]
  have hdeg_pR : pR.natDegree ≤ (n + 1) * (r + 1) :=
    (Polynomial.natDegree_map_le).trans (natDegree_hilbertPoly_le n r)
  have hnewton_j : ∀ j : Fin (n + 1), |newtonInt f 0 (j : ℝ)| ≤ D * K ^ r := by
    intro j
    have hf_sum : f = ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
        pR.coeff s • (PowerSeries.X ^ s * E) :=
      poly_mul_exp_neg_eq_sum pR hdeg_pR
    have hlin : newtonInt f 0 (j : ℝ) =
        ∑ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
          pR.coeff s * newtonInt (PowerSeries.X ^ s * E) 0 (j : ℝ) := by
      rw [hf_sum, newtonInt_finset_sum]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h0 : (0 : ℝ⟦X⟧).IsEntire := PowerSeries.isEntire_zero
        have hs_ent : (PowerSeries.X ^ s * E).IsEntire :=
          isEntire_X_pow_mul_rescale_neg_one_formalExp s
        have hsmul : pR.coeff s • (PowerSeries.X ^ s * E) =
            pR.coeff s • (PowerSeries.X ^ s * E) + (0 : ℝ) • (0 : ℝ⟦X⟧) := by simp
        rw [hsmul, newtonInt_linear_comb hs_ent h0 0 (j : ℝ) (pR.coeff s) 0, zero_mul, add_zero]
      · intro s _
        exact (isEntire_X_pow_mul_rescale_neg_one_formalExp s).smul (pR.coeff s)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hjn : ((j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hexp_jn : Real.exp ((j : ℕ) : ℝ) ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hjn
    have hterm : ∀ s ∈ Finset.range ((n + 1) * (r + 1) + 1),
        |pR.coeff s * newtonInt (PowerSeries.X ^ s * E) 0 (j : ℝ)| ≤
          (L : ℝ) ^ (r + 1) * ((n : ℝ) ^ ((n + 1) * (r + 1) + 1) * Real.exp (n : ℝ)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [abs_mul]
      have hcoeff_le : |pR.coeff s| ≤ (L : ℝ) ^ (r + 1) := by
        have h1 : pR.coeff s = ((hilbertPoly n r).coeff s : ℝ) := by
          dsimp only [pR]
          rw [Polynomial.coeff_map, eq_intCast]
        rw [h1]
        exact_mod_cast hL_bound r s
      have hint_le : |newtonInt (PowerSeries.X ^ s * E) 0 ((j : ℕ) : ℝ)| ≤
          (n : ℝ) ^ ((n + 1) * (r + 1) + 1) * Real.exp (n : ℝ) := by
        refine (abs_newtonInt_X_pow_mul_exp_neg_le (j : ℕ) s).trans ?_
        have hpow_le : ((j : ℕ) : ℝ) ^ (s + 1) ≤ (n : ℝ) ^ ((n + 1) * (r + 1) + 1) := by
          calc
            ((j : ℕ) : ℝ) ^ (s + 1)
                ≤ (n : ℝ) ^ (s + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hjn (s + 1)
            _ ≤ (n : ℝ) ^ ((n + 1) * (r + 1) + 1) :=
                pow_le_pow_right₀ hn1 (by omega)
        exact mul_le_mul hpow_le hexp_jn (Real.exp_pos _).le (by positivity)
      exact mul_le_mul hcoeff_le hint_le (abs_nonneg _) (by positivity)
    have hsum_le : |newtonInt f 0 (j : ℝ)| ≤
        (((n + 1) * (r + 1) + 1 : ℕ) : ℝ) *
          ((L : ℝ) ^ (r + 1) * ((n : ℝ) ^ ((n + 1) * (r + 1) + 1) * Real.exp (n : ℝ))) := by
      rw [hlin]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcount_le : (((n + 1) * (r + 1) + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) * (2 : ℝ) ^ r := by
      have hr2 : r + 1 ≤ 2 ^ r := Nat.lt_pow_self (n := r) (by norm_num : 1 < 2)
      have hnat_le : (n + 1) * (r + 1) + 1 ≤ (n + 2) * 2 ^ r := by
        calc
          (n + 1) * (r + 1) + 1
              ≤ (n + 1) * (r + 1) + (r + 1) := Nat.add_le_add_left (Nat.le_add_left 1 r) _
          _ = (n + 2) * (r + 1) := by ring
          _ ≤ (n + 2) * 2 ^ r := Nat.mul_le_mul_left (n + 2) hr2
      exact_mod_cast hnat_le
    refine hsum_le.trans ?_
    calc
      (((n + 1) * (r + 1) + 1 : ℕ) : ℝ) *
          ((L : ℝ) ^ (r + 1) * ((n : ℝ) ^ ((n + 1) * (r + 1) + 1) * Real.exp (n : ℝ)))
          ≤ (n + 2 : ℝ) * (2 : ℝ) ^ r *
              ((L : ℝ) ^ (r + 1) * ((n : ℝ) ^ ((n + 1) * (r + 1) + 1) * Real.exp (n : ℝ))) := by
            gcongr
      _ = D * K ^ r := by
          simp only [D, K]
          have hpow1 : (L : ℝ) ^ (r + 1) = (L : ℝ) * (L : ℝ) ^ r := pow_succ' (L : ℝ) r
          have hpow2 : (n : ℝ) ^ ((n + 1) * (r + 1) + 1) =
              (n : ℝ) ^ (n + 2) * ((n : ℝ) ^ (n + 1)) ^ r := by
            have hexp_eq : (n + 1) * (r + 1) + 1 = (n + 2) + (n + 1) * r := by ring
            rw [hexp_eq, pow_add, pow_mul]
          rw [hpow1, hpow2]
          ring
  have hA_le : |A| ≤ C * K ^ r := by
    calc
      |A| ≤ ∑ j : Fin (n + 1), |(a j : ℝ) * Real.exp (j : ℝ) * newtonInt f 0 (j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (n + 1), |(a j : ℝ)| * Real.exp (j : ℝ) * (D * K ^ r) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnewton_j j) (Real.exp_pos _).le) (abs_nonneg _)
      _ = C * K ^ r := by
        rw [← Finset.sum_mul, ← mul_assoc]
  have hlt : C * K ^ r < (r ! : ℝ) := by
    have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have h1 := hR₀ r hr_ge
    rw [← mul_div_assoc] at h1
    exact (div_lt_one hrf_pos).mp h1
  linarith

/-- Transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and over $\mathbb{Q}$, proved via Klazar's
semiformal Newton integration argument. -/
theorem klazar_transcendental_exp_one :
    Transcendental ℤ (Real.exp 1) ∧ Transcendental ℚ (Real.exp 1) := by
  have h := transcendental_exp_one_of_forall_relation_ne_zero
    (fun n a hn ha0 ↦ klazar_exp_relation_ne_zero hn a ha0)
  exact ⟨h.1, h.2.1⟩

/-! ### 4. Concrete benchmark witnesses -/

/-- Benchmark instantiation of the semiformal Euler identity for $k = 2$:
$\int_0^{+\infty} x^2 \cdot \mathrm{Exp}(-x) = 2$. -/
theorem benchmark_improperNewtonInt_sq_exp_neg :
    improperNewtonInt (PowerSeries.X ^ 2 * PowerSeries.rescale (-1) formalExp) 0 = 2 := by
  rw [improperNewtonInt_X_pow_mul_exp_neg 2]
  norm_num

/-- Non-degenerate benchmark instantiation of `klazar_exp_relation_ne_zero` for the quadratic
integer combination $\mathrm{e}^2 - 7\mathrm{e} + 1 \ne 0$. -/
theorem benchmark_exp_quadratic_relation_ne_zero :
    Real.exp 2 - 7 * Real.exp 1 + 1 ≠ 0 := by
  let a : Fin 3 → ℤ := ![1, -7, 1]
  have h := klazar_exp_relation_ne_zero (by omega : 0 < 2) a (by decide)
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = -7 := rfl
  have ha2 : a 2 = 1 := rfl
  have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [Fin.sum_univ_three, ha0, ha1, ha2, hv0, hv1, hv2] at h
  convert h using 1
  rw [Int.cast_one, Int.cast_neg, Int.cast_ofNat, CharP.cast_eq_zero, Nat.cast_one,
    Nat.cast_ofNat, Real.exp_zero]
  ring

end Papers.arxiv_2601_01019
