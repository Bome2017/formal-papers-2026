module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Defect Coefficient Estimates for Powers of Monic Polynomials

For a monic complex polynomial $q(x) = x^m + c_{m-1} x^{m-1} + \cdots + c_0$ of degree $m \ge 1$
and $q(x)^n = \sum_{k=0}^{mn} p_{n,k} x^k$, this module formalizes the asymptotic expansion and
uniform exponential majorant for the defect coefficients $p_{n, mn - \ell}$, together with the
locally uniform convergence of the associated principal-part polynomials $R_n(\zeta)$ to
$\exp(-(c_{m-1}/m)\zeta)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05189.defectMajorantPoly`: the polynomial
  $\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j \in \mathbb{R}[t]$ with zero constant term.
* `Papers.arxiv_2604_05189.defectMajorantSeries`: the formal power series
  $E(t) = \exp\!\left(\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j\right) \in \mathbb{R}[\![t]\!]$.
* `Papers.arxiv_2604_05189.defectMajorantFun`: the real majorant function
  $t \mapsto \exp\!\left(\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j\right)$.
* `Papers.arxiv_2604_05189.hasSum_defectMajorantSeries`: absolute convergence and power-series
  summation $\sum_{\ell \ge 0} ([t^\ell] E(t))\, t^\ell = E(t)$ for all $t \in \mathbb{R}$.
* `Papers.arxiv_2604_05189.pow_coeff_top`: top-degree coefficient identity $p_{n, mn} = 1$.
* `Papers.arxiv_2604_05189.pow_coeff_defect_isBigO`: asymptotic expansion
  $p_{n, mn - \ell} = \binom{n}{\ell} c_{m-1}^\ell + O(n^{\ell - 1})$ for $\ell \ge 1$.
* `Papers.arxiv_2604_05189.norm_pow_coeff_defect_mul_factorial_div_le`: uniform factorial-scaled
  bound $|p_{n, mn - \ell}|\, \frac{(mn - \ell)!}{(mn)!} \le [t^\ell] E(t)$ for $n \ge 1$ and
  $\ell \le mn$.
* `Papers.arxiv_2604_05189.sum_norm_pow_coeff_defect_le_defectMajorantFun`: generating-function
  estimate $\sum_{\ell=0}^{mn} |p_{n, mn - \ell}|\, \frac{(mn - \ell)!}{(mn)!}\, t^\ell \le E(t)$
  for $n \ge 1$ and $t \ge 0$.
* `Papers.arxiv_2604_05189.tendsto_signed_defect_coeff`: termwise limit
  $(-1)^\ell p_{n, mn - \ell}\, \frac{(mn - \ell)!}{(mn)!} \to \frac{1}{\ell!}(-c_{m-1}/m)^\ell$.
* `Papers.arxiv_2604_05189.defectSum`: the principal-part polynomial
  $R_n(\zeta) = \sum_{\ell=0}^{mn} (-1)^\ell p_{n, mn - \ell}\frac{(mn-\ell)!}{(mn)!}\zeta^\ell$.
* `Papers.arxiv_2604_05189.tendstoUniformlyOn_defectSum_exp`,
  `Papers.arxiv_2604_05189.tendstoLocallyUniformly_defectSum_exp`, and
  `Papers.arxiv_2604_05189.tendsto_defectPoly_exp`: uniform convergence on closed disks, locally
  uniform convergence on $\mathbb{C}$, and pointwise convergence
  $R_n(\zeta) \to \exp(-(c_{m-1}/m)\zeta)$.

## Source correspondence

* `arXiv:2604.05189v1`, Appendix A (`\label{app:coefficients}`), Lemma 21 (`\label{lemDefect}`):
  `pow_coeff_top`, `pow_coeff_defect_isBigO`, `norm_pow_coeff_defect_mul_factorial_div_le`,
  `sum_norm_pow_coeff_defect_le_defectMajorantFun`, and `hasSum_defectMajorantSeries`.
* `arXiv:2604.05189v1`, Section 4.3, proof of Lemma 11 (`\label{lem_growth_m}`):
  `defectSum`, `tendsto_signed_defect_coeff`, `tendstoUniformlyOn_defectSum_exp`,
  `tendstoLocallyUniformly_defectSum_exp`, and `tendsto_defectPoly_exp`.

-/

@[expose] public section

namespace Papers.arxiv_2604_05189

open scoped Topology

/-! ### Exponential majorant polynomial, formal power series, and real evaluation -/

/-- The real polynomial $\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j$ governing the exponential majorant
for the defect coefficients of powers of a polynomial $q \in \mathbb{C}[x]$ of degree $m$. -/
noncomputable def defectMajorantPoly (q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 q.natDegree,
    Polynomial.C (‖q.coeff (q.natDegree - j)‖ / (q.natDegree : ℝ)) * Polynomial.X ^ j

/-- Explicit sum formula for `defectMajorantPoly`. -/
theorem defectMajorantPoly_def (q : Polynomial ℂ) :
    defectMajorantPoly q =
      ∑ j ∈ Finset.Icc 1 q.natDegree,
        Polynomial.C (‖q.coeff (q.natDegree - j)‖ / (q.natDegree : ℝ)) * Polynomial.X ^ j :=
  rfl

/-- Coefficient of `defectMajorantPoly` at index `j`. -/
@[simp, grind =]
theorem coeff_defectMajorantPoly (q : Polynomial ℂ) (j : ℕ) :
    (defectMajorantPoly q).coeff j =
      if 1 ≤ j ∧ j ≤ q.natDegree then
        ‖q.coeff (q.natDegree - j)‖ / (q.natDegree : ℝ)
      else 0 := by
  rw [defectMajorantPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : 1 ≤ j ∧ j ≤ q.natDegree
  · have hmem : j ∈ Finset.Icc 1 q.natDegree := Finset.mem_Icc.mpr hj
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      exact ite_eq_right (Ne.symm hkj)
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro k hk
    have hkj : j ≠ k := by
      intro hEq
      subst hEq
      exact hj (Finset.mem_Icc.mp hk)
    exact ite_eq_right hkj

/-- The constant coefficient of `defectMajorantPoly q` vanishes. -/
@[grind =]
theorem coeff_zero_defectMajorantPoly (q : Polynomial ℂ) :
    (defectMajorantPoly q).coeff 0 = 0 := by
  simp

/-- Every coefficient of `defectMajorantPoly q` is nonnegative. -/
theorem coeff_defectMajorantPoly_nonneg (q : Polynomial ℂ) (j : ℕ) :
    0 ≤ (defectMajorantPoly q).coeff j := by
  rw [coeff_defectMajorantPoly]
  split_ifs
  · positivity
  · exact le_rfl

/-- Evaluation of `defectMajorantPoly q` at a real point `t`. -/
@[simp, grind =]
theorem eval_defectMajorantPoly (q : Polynomial ℂ) (t : ℝ) :
    (defectMajorantPoly q).eval t =
      ∑ j ∈ Finset.Icc 1 q.natDegree,
        (‖q.coeff (q.natDegree - j)‖ / (q.natDegree : ℝ)) * t ^ j := by
  rw [defectMajorantPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private theorem coeff_pow_nonneg_of_coeff_nonneg {P : Polynomial ℝ}
    (hP : ∀ j, 0 ≤ P.coeff j) : ∀ (s j : ℕ), 0 ≤ (P ^ s).coeff j
  | 0, j => by
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> positivity
  | s + 1, j => by
    rw [pow_succ, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (coeff_pow_nonneg_of_coeff_nonneg hP s p.1) (hP p.2)

private theorem coeff_pow_eq_zero_of_lt_of_coeff_zero {R : Type*} [CommRing R] {P : Polynomial R}
    (hP : P.coeff 0 = 0) {s ℓ : ℕ} (hℓ : ℓ < s) : (P ^ s).coeff ℓ = 0 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hP) s
  rw [hr, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hℓ)]

/-- Formal power series majorant
$E(t) = \exp\!\left(\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j\right) \in \mathbb{R}[\![t]\!]$. -/
noncomputable def defectMajorantSeries (q : Polynomial ℂ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (defectMajorantPoly q : PowerSeries ℝ)

/-- Explicit substitution formula for `defectMajorantSeries`. -/
theorem defectMajorantSeries_def (q : Polynomial ℂ) :
    defectMajorantSeries q =
      (PowerSeries.exp ℝ).subst (defectMajorantPoly q : PowerSeries ℝ) :=
  rfl

/-- `defectMajorantPoly q` can be substituted into any formal power series since its constant term
is zero. -/
theorem hasSubst_defectMajorantPoly (q : Polynomial ℂ) :
    PowerSeries.HasSubst (defectMajorantPoly q : PowerSeries ℝ) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_defectMajorantPoly]

/-- Finite-sum formula for the $\ell$-th coefficient of `defectMajorantSeries q`. -/
theorem coeff_defectMajorantSeries_eq_sum (q : Polynomial ℂ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (defectMajorantSeries q) =
      ∑ s ∈ Finset.range (ℓ + 1),
        (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ := by
  rw [defectMajorantSeries_def, PowerSeries.coeff_subst' (hasSubst_defectMajorantPoly q)]
  have hsupp :
      Function.support
        (fun s : ℕ ↦
          PowerSeries.coeff s (PowerSeries.exp ℝ) •
            PowerSeries.coeff ℓ ((defectMajorantPoly q : PowerSeries ℝ) ^ s)) ⊆
        (Finset.range (ℓ + 1) : Set ℕ) := by
    intro s hs
    rw [Function.mem_support] at hs
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_range, not_lt, Nat.succ_le_iff] at hnot
    apply hs
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe,
      coeff_pow_eq_zero_of_lt_of_coeff_zero (coeff_zero_defectMajorantPoly q) hnot, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PowerSeries.coeff_exp, ← Polynomial.coe_pow, Polynomial.coeff_coe, smul_eq_mul]
  simp [one_div]

/-- The constant coefficient of `defectMajorantSeries q` equals $1$. -/
@[simp, grind =]
theorem coeff_zero_defectMajorantSeries (q : Polynomial ℂ) :
    PowerSeries.coeff 0 (defectMajorantSeries q) = 1 := by
  rw [coeff_defectMajorantSeries_eq_sum]
  simp

/-- Every coefficient of `defectMajorantSeries q` is nonnegative. -/
theorem coeff_defectMajorantSeries_nonneg (q : Polynomial ℂ) (ℓ : ℕ) :
    0 ≤ PowerSeries.coeff ℓ (defectMajorantSeries q) := by
  rw [coeff_defectMajorantSeries_eq_sum]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (by positivity) ?_
  exact coeff_pow_nonneg_of_coeff_nonneg (coeff_defectMajorantPoly_nonneg q) s ℓ

/-- Real-valued exponential majorant function
$E(t) = \exp\!\left(\sum_{j=1}^m \frac{|c_{m-j}|}{m} t^j\right)$. -/
noncomputable def defectMajorantFun (q : Polynomial ℂ) (t : ℝ) : ℝ :=
  Real.exp ((defectMajorantPoly q).eval t)

/-- Unfolding identity for `defectMajorantFun`. -/
theorem defectMajorantFun_def (q : Polynomial ℂ) (t : ℝ) :
    defectMajorantFun q t = Real.exp ((defectMajorantPoly q).eval t) :=
  rfl

/-- Explicit exponential-sum formula for `defectMajorantFun q t`. -/
@[grind =]
theorem defectMajorantFun_apply (q : Polynomial ℂ) (t : ℝ) :
    defectMajorantFun q t =
      Real.exp
        (∑ j ∈ Finset.Icc 1 q.natDegree,
          (‖q.coeff (q.natDegree - j)‖ / (q.natDegree : ℝ)) * t ^ j) := by
  rw [defectMajorantFun_def, eval_defectMajorantPoly]

/-- At $t = 0$, the exponential majorant equals $1$. -/
@[simp, grind =]
theorem defectMajorantFun_zero (q : Polynomial ℂ) :
    defectMajorantFun q 0 = 1 := by
  rw [defectMajorantFun_def, Polynomial.eval_eq_sum_range]
  have hsum :
      ∑ i ∈ Finset.range ((defectMajorantPoly q).natDegree + 1),
        (defectMajorantPoly q).coeff i * (0 : ℝ) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [zero_pow hi]
  rw [hsum, Real.exp_zero]

/-- `defectMajorantFun q t` is strictly positive for all `t : ℝ`. -/
theorem defectMajorantFun_pos (q : Polynomial ℂ) (t : ℝ) :
    0 < defectMajorantFun q t :=
  Real.exp_pos _

/-- `defectMajorantFun q t` is nonnegative for all `t : ℝ`. -/
theorem defectMajorantFun_nonneg (q : Polynomial ℂ) (t : ℝ) :
    0 ≤ defectMajorantFun q t :=
  (defectMajorantFun_pos q t).le

private theorem hasSum_inv_factorial_mul_pow_real (y : ℝ) :
    HasSum (fun s : ℕ ↦ (s.factorial : ℝ)⁻¹ * y ^ s) (Real.exp y) := by
  have h := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun s ↦ ?_
  ring

private theorem hasSum_majorant_row (q : Polynomial ℂ) (x : ℝ) (s : ℕ) :
    HasSum
      (fun ℓ : ℕ ↦ (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ * x ^ ℓ)
      ((s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q).eval x) ^ s) := by
  let P := defectMajorantPoly q
  have hfin :
      ∀ ℓ ∉ Finset.range ((P ^ s).natDegree + 1),
        (s.factorial : ℝ)⁻¹ * (P ^ s).coeff ℓ * x ^ ℓ = 0 := by
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hℓ
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hℓ, mul_zero, zero_mul]
  have hsum :
      (∑ ℓ ∈ Finset.range ((P ^ s).natDegree + 1),
          (s.factorial : ℝ)⁻¹ * (P ^ s).coeff ℓ * x ^ ℓ) =
        (s.factorial : ℝ)⁻¹ * (P.eval x) ^ s := by
    calc
      (∑ ℓ ∈ Finset.range ((P ^ s).natDegree + 1),
          (s.factorial : ℝ)⁻¹ * (P ^ s).coeff ℓ * x ^ ℓ)
        = (s.factorial : ℝ)⁻¹ *
            ∑ ℓ ∈ Finset.range ((P ^ s).natDegree + 1), (P ^ s).coeff ℓ * x ^ ℓ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          ring
      _ = (s.factorial : ℝ)⁻¹ * (P ^ s).eval x := by rw [← Polynomial.eval_eq_sum_range]
      _ = (s.factorial : ℝ)⁻¹ * (P.eval x) ^ s := by rw [Polynomial.eval_pow]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

private theorem hasSum_majorant_col (q : Polynomial ℂ) (x : ℝ) (ℓ : ℕ) :
    HasSum
      (fun s : ℕ ↦ (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ * x ^ ℓ)
      (PowerSeries.coeff ℓ (defectMajorantSeries q) * x ^ ℓ) := by
  have hfin :
      ∀ s ∉ Finset.range (ℓ + 1),
        (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ * x ^ ℓ = 0 := by
    intro s hs
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
    rw [coeff_pow_eq_zero_of_lt_of_coeff_zero (coeff_zero_defectMajorantPoly q) hs,
      mul_zero, zero_mul]
  rw [coeff_defectMajorantSeries_eq_sum, Finset.sum_mul]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- The power series `defectMajorantSeries q` converges everywhere on `ℝ` to
`defectMajorantFun q t`. -/
theorem hasSum_defectMajorantSeries (q : Polynomial ℂ) (t : ℝ) :
    HasSum (fun ℓ : ℕ ↦ PowerSeries.coeff ℓ (defectMajorantSeries q) * t ^ ℓ)
      (defectMajorantFun q t) := by
  let term : ℝ → ℕ × ℕ → ℝ := fun x p ↦
    (p.1.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ p.1).coeff p.2 * x ^ p.2
  have hterm_nonneg : 0 ≤ term |t| := by
    intro p
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    exact coeff_pow_nonneg_of_coeff_nonneg (coeff_defectMajorantPoly_nonneg q) p.1 p.2
  have hsum_abs : Summable (term |t|) := by
    rw [summable_prod_of_nonneg hterm_nonneg]
    refine ⟨fun s ↦ (hasSum_majorant_row q |t| s).summable, ?_⟩
    have hrow_eq :
        (fun s : ℕ ↦ ∑' ℓ : ℕ, term |t| (s, ℓ)) =
          fun s : ℕ ↦ (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q).eval |t|) ^ s := by
      ext s
      exact (hasSum_majorant_row q |t| s).tsum_eq
    rw [hrow_eq]
    exact (hasSum_inv_factorial_mul_pow_real ((defectMajorantPoly q).eval |t|)).summable
  have hsum_t : Summable (term t) := by
    refine Summable.of_norm_bounded hsum_abs fun p ↦ ?_
    have hc_nonneg : 0 ≤ ((defectMajorantPoly q) ^ p.1).coeff p.2 :=
      coeff_pow_nonneg_of_coeff_nonneg (coeff_defectMajorantPoly_nonneg q) p.1 p.2
    have hf_nonneg : 0 ≤ (p.1.factorial : ℝ)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf_nonneg, abs_of_nonneg hc_nonneg,
      abs_pow]
  have hS_row :
      HasSum (fun s : ℕ ↦ (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q).eval t) ^ s)
        (∑' p : ℕ × ℕ, term t p) :=
    hsum_t.hasSum.prod_fiberwise (hasSum_majorant_row q t)
  have hS_eq : (∑' p : ℕ × ℕ, term t p) = defectMajorantFun q t :=
    hS_row.unique (hasSum_inv_factorial_mul_pow_real ((defectMajorantPoly q).eval t))
  have hswap : HasSum (fun p : ℕ × ℕ ↦ term t p.swap) (defectMajorantFun q t) := by
    rw [← hS_eq]
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum_t.hasSum
  exact hswap.prod_fiberwise (hasSum_majorant_col q t)

/-- The majorant power series `∑ ℓ, ([t^ℓ] E(t)) R^ℓ` is summable for every `R : ℝ`. -/
theorem summable_defectMajorantSeries (q : Polynomial ℂ) (R : ℝ) :
    Summable (fun ℓ : ℕ ↦ PowerSeries.coeff ℓ (defectMajorantSeries q) * R ^ ℓ) :=
  (hasSum_defectMajorantSeries q R).summable

/-- Total sum identity for `defectMajorantSeries q` at any `t : ℝ`. -/
theorem tsum_defectMajorantSeries (q : Polynomial ℂ) (t : ℝ) :
    (∑' ℓ : ℕ, PowerSeries.coeff ℓ (defectMajorantSeries q) * t ^ ℓ) = defectMajorantFun q t :=
  (hasSum_defectMajorantSeries q t).tsum_eq

/-! ### Reversed-polynomial representation and defect coefficient estimates -/

private theorem reflect_pow_eq_reverse_pow (q : Polynomial ℂ) :
    ∀ n : ℕ, Polynomial.reflect (q.natDegree * n) (q ^ n) = q.reverse ^ n
  | 0 => by simp
  | n + 1 => by
    have hdeg : (q ^ n).natDegree ≤ q.natDegree * n := by
      rw [mul_comm]
      exact Polynomial.natDegree_pow_le
    rw [Nat.mul_succ, pow_succ, Polynomial.reflect_mul (q ^ n) q hdeg le_rfl,
      reflect_pow_eq_reverse_pow q n, ← Polynomial.reverse, pow_succ]

private theorem pow_coeff_sub_eq_reverse_pow_coeff (q : Polynomial ℂ) {n ℓ : ℕ}
    (hℓ : ℓ ≤ q.natDegree * n) :
    (q ^ n).coeff (q.natDegree * n - ℓ) = (q.reverse ^ n).coeff ℓ := by
  rw [← reflect_pow_eq_reverse_pow q n, Polynomial.coeff_reflect, Polynomial.revAt_le hℓ]

/-- For a monic polynomial `q`, the top-degree coefficient `(q ^ n).coeff (q.natDegree * n)` is
equal to `1`. -/
theorem pow_coeff_top {q : Polynomial ℂ} (hq : q.Monic) (n : ℕ) :
    (q ^ n).coeff (q.natDegree * n) = 1 := by
  have hdeg : (q ^ n).natDegree = q.natDegree * n := by
    rw [hq.natDegree_pow, mul_comm]
  rw [← hdeg]
  exact (hq.pow n).leadingCoeff

private noncomputable def defectLowerPoly (q : Polynomial ℂ) : Polynomial ℂ :=
  q.reverse - 1

private theorem coeff_zero_defectLowerPoly {q : Polynomial ℂ} (hq : q.Monic) :
    (defectLowerPoly q).coeff 0 = 0 := by
  rw [defectLowerPoly, Polynomial.coeff_sub, Polynomial.coeff_zero_reverse, hq.leadingCoeff,
    AddMonoidAlgebra.coeff_one_zero, sub_self]

private theorem coeff_one_defectLowerPoly {q : Polynomial ℂ} (hm : 1 ≤ q.natDegree) :
    (defectLowerPoly q).coeff 1 = q.coeff (q.natDegree - 1) := by
  rw [defectLowerPoly, Polynomial.coeff_sub, Polynomial.coeff_reverse, Polynomial.revAt_le hm,
    Polynomial.coeff_one, ite_eq_right one_ne_zero, sub_zero]

private theorem norm_coeff_defectLowerPoly_eq {q : Polynomial ℂ} (hq : q.Monic) (j : ℕ) :
    ‖(defectLowerPoly q).coeff j‖ =
      (q.natDegree : ℝ) * (defectMajorantPoly q).coeff j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [coeff_zero_defectLowerPoly hq, coeff_zero_defectMajorantPoly, norm_zero, mul_zero]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    rw [defectLowerPoly, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right hj0, sub_zero,
      coeff_defectMajorantPoly]
    by_cases hjm : j ≤ q.natDegree
    · have hm_pos : (q.natDegree : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hj1.trans hjm))
      rw [ite_eq_left ⟨hj1, hjm⟩, Polynomial.coeff_reverse, Polynomial.revAt_le hjm,
        mul_div_cancel₀ _ hm_pos]
    · have hgt : q.natDegree < j := not_le.mp hjm
      have hrev_gt : q.reverse.natDegree < j := q.reverse_natDegree_le.trans_lt hgt
      rw [ite_eq_right (fun h ↦ hjm h.2), Polynomial.coeff_eq_zero_of_natDegree_lt hrev_gt,
        norm_zero, mul_zero]

private theorem coeff_self_defectLowerPoly_pow {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (ℓ : ℕ) :
    ((defectLowerPoly q) ^ ℓ).coeff ℓ = q.coeff (q.natDegree - 1) ^ ℓ := by
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr (coeff_zero_defectLowerPoly hq)
  have hr0 : r.coeff 0 = q.coeff (q.natDegree - 1) := by
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hr
    simpa [Polynomial.coeff_X_mul_zero, coeff_one_defectLowerPoly hm] using h1.symm
  calc
    ((defectLowerPoly q) ^ ℓ).coeff ℓ = (Polynomial.X ^ ℓ * r ^ ℓ).coeff ℓ := by
      rw [hr, mul_pow]
    _ = (r ^ ℓ).coeff 0 := by simp [Polynomial.coeff_X_pow_mul']
    _ = r.coeff 0 ^ ℓ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
    _ = q.coeff (q.natDegree - 1) ^ ℓ := by rw [hr0]

private theorem coeff_reverse_pow_eq_sum {q : Polynomial ℂ} (hq : q.Monic) (n ℓ : ℕ) :
    (q.reverse ^ n).coeff ℓ =
      ∑ s ∈ Finset.range (ℓ + 1), (n.choose s : ℂ) * ((defectLowerPoly q) ^ s).coeff ℓ := by
  let g := defectLowerPoly q
  have hrev : q.reverse = g + 1 := by
    dsimp [g, defectLowerPoly]
    ring
  rw [hrev, add_pow, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ s : ℕ,
        (g ^ s * (1 : Polynomial ℂ) ^ (n - s) * (n.choose s : Polynomial ℂ)).coeff ℓ =
          (n.choose s : ℂ) * (g ^ s).coeff ℓ := by
    intro s
    rw [one_pow, mul_one, Polynomial.coeff_mul_natCast, mul_comm]
  simp_rw [hterm]
  have hsub1 :
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℂ) * (g ^ s).coeff ℓ =
        ∑ s ∈ Finset.range (max n ℓ + 1), (n.choose s : ℂ) * (g ^ s).coeff ℓ := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left n ℓ))) ?_
    intro s _ hs
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
    rw [Nat.choose_eq_zero_of_lt hs, Nat.cast_zero, zero_mul]
  have hsub2 :
      ∑ s ∈ Finset.range (ℓ + 1), (n.choose s : ℂ) * (g ^ s).coeff ℓ =
        ∑ s ∈ Finset.range (max n ℓ + 1), (n.choose s : ℂ) * (g ^ s).coeff ℓ := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right n ℓ))) ?_
    intro s _ hs
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
    rw [coeff_pow_eq_zero_of_lt_of_coeff_zero (coeff_zero_defectLowerPoly hq) hs, mul_zero]
  exact hsub1.trans hsub2.symm

private theorem choose_le_pow (n s : ℕ) : n.choose s ≤ n ^ s := by
  have h1 : n.choose s ≤ s.factorial * n.choose s :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n s)

/-- Asymptotic formula for the defect coefficients of `q ^ n`: for `q` monic of degree `m ≥ 1`
and fixed `ℓ ≥ 1`, `(q ^ n).coeff (m * n - ℓ) = C(n, ℓ) * c_{m-1} ^ ℓ + O(n ^ (ℓ - 1))` as
`n → ∞`. -/
theorem pow_coeff_defect_isBigO {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦
      (q ^ n).coeff (q.natDegree * n - ℓ) -
        (n.choose ℓ : ℂ) * q.coeff (q.natDegree - 1) ^ ℓ) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (ℓ - 1))) := by
  let g := defectLowerPoly q
  refine Asymptotics.IsBigO.of_bound (∑ s ∈ Finset.range ℓ, ‖(g ^ s).coeff ℓ‖) ?_
  filter_upwards [Filter.Ici_mem_atTop ℓ] with n hn
  rw [Set.mem_Ici] at hn
  have hn1 : 1 ≤ n := hℓ.trans hn
  have hℓ_le_mn : ℓ ≤ q.natDegree * n :=
    hn.trans (Nat.le_mul_of_pos_left n hm)
  have hdiff :
      (q ^ n).coeff (q.natDegree * n - ℓ) -
          (n.choose ℓ : ℂ) * q.coeff (q.natDegree - 1) ^ ℓ =
        ∑ s ∈ Finset.range ℓ, (n.choose s : ℂ) * (g ^ s).coeff ℓ := by
    rw [pow_coeff_sub_eq_reverse_pow_coeff q hℓ_le_mn, coeff_reverse_pow_eq_sum hq n ℓ,
      Finset.sum_range_succ, coeff_self_defectLowerPoly_pow hq hm ℓ, add_sub_cancel_right]
  rw [hdiff, Real.norm_of_nonneg (by positivity)]
  calc
    ‖∑ s ∈ Finset.range ℓ, (n.choose s : ℂ) * (g ^ s).coeff ℓ‖
      ≤ ∑ s ∈ Finset.range ℓ, ‖(n.choose s : ℂ) * (g ^ s).coeff ℓ‖ := norm_sum_le _ _
    _ = ∑ s ∈ Finset.range ℓ, (n.choose s : ℝ) * ‖(g ^ s).coeff ℓ‖ := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ s ∈ Finset.range ℓ, (n : ℝ) ^ (ℓ - 1) * ‖(g ^ s).coeff ℓ‖ := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hpow : n.choose s ≤ n ^ (ℓ - 1) :=
        (choose_le_pow n s).trans (Nat.pow_le_pow_right hn1 (Nat.le_sub_one_of_lt hs))
      have hpow_real : (n.choose s : ℝ) ≤ (n : ℝ) ^ (ℓ - 1) := by exact_mod_cast hpow
      exact mul_le_mul_of_nonneg_right hpow_real (norm_nonneg _)
    _ = (∑ s ∈ Finset.range ℓ, ‖(g ^ s).coeff ℓ‖) * (n : ℝ) ^ (ℓ - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring

private theorem norm_pow_coeff_le_pow_coeff {f : Polynomial ℂ} {P : Polynomial ℝ}
    (hP_nonneg : ∀ j, 0 ≤ P.coeff j) (hfP : ∀ j, ‖f.coeff j‖ ≤ P.coeff j) :
    ∀ (s ℓ : ℕ), ‖(f ^ s).coeff ℓ‖ ≤ (P ^ s).coeff ℓ
  | 0, ℓ => by
    rw [pow_zero, pow_zero, Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs <;> simp
  | s + 1, ℓ => by
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_pow_coeff_le_pow_coeff hP_nonneg hfP s p.1) (hfP p.2) (norm_nonneg _)
      (coeff_pow_nonneg_of_coeff_nonneg hP_nonneg s p.1)

private theorem norm_coeff_defectLowerPoly_pow_le {q : Polynomial ℂ} (hq : q.Monic) (s ℓ : ℕ) :
    ‖((defectLowerPoly q) ^ s).coeff ℓ‖ ≤
      (q.natDegree : ℝ) ^ s * ((defectMajorantPoly q) ^ s).coeff ℓ := by
  let Q : Polynomial ℝ := Polynomial.C (q.natDegree : ℝ) * defectMajorantPoly q
  have hQ_nonneg : ∀ j, 0 ≤ Q.coeff j := by
    intro j
    rw [Polynomial.coeff_C_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (coeff_defectMajorantPoly_nonneg q j)
  have hfQ : ∀ j, ‖(defectLowerPoly q).coeff j‖ ≤ Q.coeff j := by
    intro j
    rw [Polynomial.coeff_C_mul, norm_coeff_defectLowerPoly_eq hq j]
  have hpow : Q ^ s = Polynomial.C ((q.natDegree : ℝ) ^ s) * (defectMajorantPoly q) ^ s := by
    rw [mul_pow, ← Polynomial.C_pow]
  have h := norm_pow_coeff_le_pow_coeff hQ_nonneg hfQ s ℓ
  rwa [hpow, Polynomial.coeff_C_mul] at h

private theorem pow_mul_descFactorial_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∀ s : ℕ, m ^ s * n.descFactorial s ≤ (m * n).descFactorial s
  | 0 => by simp
  | s + 1 => by
    have hsub : m * (n - s) ≤ m * n - s := by
      rw [Nat.mul_sub]
      exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left s hm) (m * n)
    rw [pow_succ', Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc
      (m * m ^ s) * ((n - s) * n.descFactorial s)
        = (m * (n - s)) * (m ^ s * n.descFactorial s) := by ring
      _ ≤ (m * n - s) * (m * n).descFactorial s :=
        Nat.mul_le_mul hsub (pow_mul_descFactorial_le hm n s)

private theorem choose_mul_factorial_div_mul_pow_le {m n ℓ s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hℓ : ℓ ≤ m * n) (hs : s ≤ ℓ) :
    (n.choose s : ℝ) * (((m * n - ℓ).factorial : ℝ) / ((m * n).factorial : ℝ)) * (m : ℝ) ^ s ≤
      (s.factorial : ℝ)⁻¹ := by
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hmn_fac_pos : (0 : ℝ) < ((m * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (hmn_pos.trans_le (Nat.self_le_factorial _))
  have hs_mn : s ≤ m * n := hs.trans hℓ
  have hsub_fac : ((m * n - ℓ).factorial : ℝ) ≤ ((m * n - s).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le_sub_left hs (m * n))
  have hdesc_eq :
      (((m * n - s).factorial : ℝ) * ((m * n).descFactorial s : ℝ)) =
        ((m * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hs_mn
  have hdesc_pos : (0 : ℝ) < ((m * n).descFactorial s : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs_mn)
  have hchoose_eq : (s.factorial : ℝ) * (n.choose s : ℝ) = (n.descFactorial s : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n s).symm
  have hdesc_le :
      (m : ℝ) ^ s * (n.descFactorial s : ℝ) ≤ ((m * n).descFactorial s : ℝ) := by
    exact_mod_cast pow_mul_descFactorial_le hm n s
  have hsfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hsub_ne : ((m * n - s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    (n.choose s : ℝ) * (((m * n - ℓ).factorial : ℝ) / ((m * n).factorial : ℝ)) * (m : ℝ) ^ s
      ≤ (n.choose s : ℝ) *
          (((m * n - s).factorial : ℝ) / ((m * n).factorial : ℝ)) * (m : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsub_fac hmn_fac_pos.le) (Nat.cast_nonneg _))
          (by positivity)
    _ = ((s.factorial : ℝ)⁻¹) *
          (((m : ℝ) ^ s * (n.descFactorial s : ℝ)) / ((m * n).descFactorial s : ℝ)) := by
        rw [← hdesc_eq, ← hchoose_eq]
        field_simp [hsfac_pos.ne', hdesc_pos.ne', hsub_ne]
    _ ≤ (s.factorial : ℝ)⁻¹ * 1 := by
        gcongr
        exact (div_le_one hdesc_pos).mpr hdesc_le
    _ = (s.factorial : ℝ)⁻¹ := mul_one _

/-- Uniform coefficient majorant for powers of a monic polynomial `q` of degree `m ≥ 1`: for
`n ≥ 1` and `ℓ ≤ m * n`, `‖(q ^ n).coeff (m * n - ℓ)‖ * ((m * n - ℓ)! / (m * n)!)` is at most
the `ℓ`-th coefficient of `defectMajorantSeries q`. -/
theorem norm_pow_coeff_defect_mul_factorial_div_le {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ q.natDegree * n) :
    ‖(q ^ n).coeff (q.natDegree * n - ℓ)‖ *
        (((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)) ≤
      PowerSeries.coeff ℓ (defectMajorantSeries q) := by
  let g := defectLowerPoly q
  let facRatio : ℝ :=
    ((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)
  have hfacRatio_nonneg : 0 ≤ facRatio := by positivity
  rw [pow_coeff_sub_eq_reverse_pow_coeff q hℓ, coeff_reverse_pow_eq_sum hq n ℓ,
    coeff_defectMajorantSeries_eq_sum]
  calc
    ‖∑ s ∈ Finset.range (ℓ + 1), (n.choose s : ℂ) * (g ^ s).coeff ℓ‖ * facRatio
      ≤ (∑ s ∈ Finset.range (ℓ + 1), (n.choose s : ℝ) * ‖(g ^ s).coeff ℓ‖) * facRatio := by
        refine mul_le_mul_of_nonneg_right ?_ hfacRatio_nonneg
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [norm_mul, Complex.norm_natCast]
    _ = ∑ s ∈ Finset.range (ℓ + 1), (n.choose s : ℝ) * facRatio * ‖(g ^ s).coeff ℓ‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ ≤ ∑ s ∈ Finset.range (ℓ + 1),
          (n.choose s : ℝ) * facRatio *
            ((q.natDegree : ℝ) ^ s * ((defectMajorantPoly q) ^ s).coeff ℓ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_coeff_defectLowerPoly_pow_le hq s ℓ)
          (mul_nonneg (Nat.cast_nonneg _) hfacRatio_nonneg)
    _ ≤ ∑ s ∈ Finset.range (ℓ + 1),
          (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_le : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hP_nonneg : 0 ≤ ((defectMajorantPoly q) ^ s).coeff ℓ :=
          coeff_pow_nonneg_of_coeff_nonneg (coeff_defectMajorantPoly_nonneg q) s ℓ
        calc
          (n.choose s : ℝ) * facRatio *
              ((q.natDegree : ℝ) ^ s * ((defectMajorantPoly q) ^ s).coeff ℓ)
            = ((n.choose s : ℝ) * facRatio * (q.natDegree : ℝ) ^ s) *
                ((defectMajorantPoly q) ^ s).coeff ℓ := by ring
          _ ≤ (s.factorial : ℝ)⁻¹ * ((defectMajorantPoly q) ^ s).coeff ℓ :=
            mul_le_mul_of_nonneg_right
              (choose_mul_factorial_div_mul_pow_le hm hn hℓ hs_le) hP_nonneg

/-- Generating-function bound for the factorial-scaled defect coefficients of `q ^ n` at any
nonnegative real argument `t ≥ 0`. -/
theorem sum_norm_pow_coeff_defect_le_defectMajorantFun {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
        ‖(q ^ n).coeff (q.natDegree * n - ℓ)‖ *
          (((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)) * t ^ ℓ ≤
      defectMajorantFun q t := by
  calc
    ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
        ‖(q ^ n).coeff (q.natDegree * n - ℓ)‖ *
          (((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)) * t ^ ℓ
      ≤ ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
          PowerSeries.coeff ℓ (defectMajorantSeries q) * t ^ ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓ_le : ℓ ≤ q.natDegree * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        exact mul_le_mul_of_nonneg_right
          (norm_pow_coeff_defect_mul_factorial_div_le hq hm hn hℓ_le) (pow_nonneg ht ℓ)
    _ ≤ ∑' ℓ : ℕ, PowerSeries.coeff ℓ (defectMajorantSeries q) * t ^ ℓ := by
        refine (summable_defectMajorantSeries q t).sum_le_tsum _ fun ℓ _ ↦ ?_
        exact mul_nonneg (coeff_defectMajorantSeries_nonneg q ℓ) (pow_nonneg ht ℓ)
    _ = defectMajorantFun q t := tsum_defectMajorantSeries q t

/-! ### Factorial-ratio asymptotics and principal-part polynomial convergence -/

private theorem factorial_sub_div_factorial_eq_inv_descFactorial (𝕜 : Type*) [Field 𝕜]
    [CharZero 𝕜] {N ℓ : ℕ} (hℓ : ℓ ≤ N) :
    ((N - ℓ).factorial : 𝕜) / (N.factorial : 𝕜) = ((N.descFactorial ℓ : 𝕜))⁻¹ := by
  have hdesc : ((N - ℓ).factorial : 𝕜) * (N.descFactorial ℓ : 𝕜) = (N.factorial : 𝕜) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hℓ
  have hne : ((N - ℓ).factorial : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hdesc, ← div_div, div_self hne, one_div]

private theorem tendsto_descFactorial_div_pow {a : ℕ} (ha : 1 ≤ a) :
    ∀ d : ℕ,
      Filter.Tendsto
        (fun n : ℕ ↦ (((a * n).descFactorial d : ℝ) / (n : ℝ) ^ d))
        Filter.atTop (nhds ((a : ℝ) ^ d))
  | 0 => by simp
  | d + 1 => by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlin : Filter.Tendsto (fun n : ℕ ↦ (a : ℝ) - (d : ℝ) * (n : ℝ)⁻¹)
        Filter.atTop (nhds (a : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hmul :
        Filter.Tendsto
          (fun n : ℕ ↦
            ((a : ℝ) - (d : ℝ) * (n : ℝ)⁻¹) * (((a * n).descFactorial d : ℝ) / (n : ℝ) ^ d))
          Filter.atTop (nhds ((a : ℝ) ^ (d + 1))) := by
      rw [pow_succ']
      exact hlin.mul (tendsto_descFactorial_div_pow ha d)
    refine hmul.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (max d 1)] with n hn
    rw [Set.mem_Ici] at hn
    have hd_le_n : d ≤ n := (le_max_left d 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right d 1).trans hn)
    have hd_le_an : d ≤ a * n := hd_le_n.trans (Nat.le_mul_of_pos_left n ha)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hd_le_an, Nat.cast_mul, pow_succ']
    field_simp [hn_pos.ne']

private theorem tendsto_choose_div_descFactorial {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.choose ℓ : ℝ) / ((m * n).descFactorial ℓ : ℝ))
      Filter.atTop (nhds ((ℓ.factorial : ℝ)⁻¹ * ((m : ℝ) ^ ℓ)⁻¹)) := by
  have hm_pow_ne : (m : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by lia))
  have h1 := tendsto_descFactorial_div_pow le_rfl ℓ
  have hm_lim := tendsto_descFactorial_div_pow hm ℓ
  have hnum :
      Filter.Tendsto
        (fun n : ℕ ↦ (ℓ.factorial : ℝ)⁻¹ * (((1 * n).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ))
        Filter.atTop (nhds ((ℓ.factorial : ℝ)⁻¹)) := by
    have h := (tendsto_const_nhds (x := (ℓ.factorial : ℝ)⁻¹)).mul h1
    simpa using h
  have hquot :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((ℓ.factorial : ℝ)⁻¹ * (((1 * n).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ)) /
            (((m * n).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ))
        Filter.atTop (nhds ((ℓ.factorial : ℝ)⁻¹ * ((m : ℝ) ^ ℓ)⁻¹)) := by
    rw [← div_eq_mul_inv]
    exact Filter.Tendsto.div hnum hm_lim hm_pow_ne
  refine hquot.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  rw [Set.mem_Ici] at hn
  have hn_pow_ne : (n : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by lia))
  have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hchoose_eq : (ℓ.factorial : ℝ) * (n.choose ℓ : ℝ) = (n.descFactorial ℓ : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n ℓ).symm
  rw [one_mul, ← hchoose_eq, mul_div_assoc', inv_mul_cancel_left₀ hfac_ne,
    div_div_div_cancel_right₀ hn_pow_ne]

private theorem tendsto_pow_sub_one_div_descFactorial {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ (ℓ - 1)) / ((m * n).descFactorial ℓ : ℝ))
      Filter.atTop (nhds 0) := by
  have hm_pow_ne : (m : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by lia))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hquot :
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ / (((m * n).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ))
        Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) / (m : ℝ) ^ ℓ = 0 := zero_div _
    rw [← h0]
    exact Filter.Tendsto.div hinv (tendsto_descFactorial_div_pow hm ℓ) hm_pow_ne
  refine hquot.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  rw [Set.mem_Ici] at hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hpow_split : (n : ℝ) ^ ℓ = (n : ℝ) ^ (ℓ - 1) * (n : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
  rw [hpow_split]
  have hpow_ne : (n : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hn_ne
  field_simp [hn_ne, hpow_ne]

/-- Termwise limit of the signed factorial-scaled defect coefficients: for `q` monic of degree
`m ≥ 1` and fixed `ℓ : ℕ`,
`(-1)^ℓ * (q ^ n).coeff (m * n - ℓ) * ((m * n - ℓ)! / (m * n)!) → (ℓ!)⁻¹ * (-(c_{m-1} / m))^ℓ`
as `n → ∞`. -/
theorem tendsto_signed_defect_coeff {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (ℓ : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if ℓ ≤ q.natDegree * n then
          (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
            (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ))
        else 0)
      Filter.atTop
      (nhds (((ℓ.factorial : ℂ))⁻¹ * (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ))) ^ ℓ)) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · have hcongr :
        (fun n : ℕ ↦
          if 0 ≤ q.natDegree * n then
            (-1 : ℂ) ^ 0 * (q ^ n).coeff (q.natDegree * n - 0) *
              (((q.natDegree * n - 0).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ))
          else 0) = fun _ : ℕ ↦ (1 : ℂ) := by
      ext n
      have hfac : ((q.natDegree * n).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [pow_coeff_top hq n, hfac]
    rw [hcongr]
    simp
  · have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
    let m := q.natDegree
    let c := q.coeff (m - 1)
    let err : ℕ → ℂ := fun n ↦ (q ^ n).coeff (m * n - ℓ) - (n.choose ℓ : ℂ) * c ^ ℓ
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (pow_coeff_defect_isBigO hq hm hℓ)
    have herr_lim :
        Filter.Tendsto
          (fun n : ℕ ↦
            (-1 : ℂ) ^ ℓ * err n *
              (((m * n - ℓ).factorial : ℂ) / ((m * n).factorial : ℂ)))
          Filter.atTop (nhds 0) := by
      have hbound_lim :
          Filter.Tendsto
            (fun n : ℕ ↦ C * (((n : ℝ) ^ (ℓ - 1)) / ((m * n).descFactorial ℓ : ℝ)))
            Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_sub_one_div_descFactorial hm hℓ)
      refine squeeze_zero_norm' ?_ hbound_lim
      filter_upwards [Filter.Ici_mem_atTop ℓ, hC] with n hn hCn
      rw [Set.mem_Ici] at hn
      have hℓ_mn : ℓ ≤ m * n := hn.trans (Nat.le_mul_of_pos_left n hm)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_div,
        Complex.norm_natCast, Complex.norm_natCast,
        factorial_sub_div_factorial_eq_inv_descFactorial ℝ hℓ_mn]
      rw [Real.norm_of_nonneg (by positivity)] at hCn
      calc
        ‖err n‖ * (((m * n).descFactorial ℓ : ℝ))⁻¹
          ≤ (C * (n : ℝ) ^ (ℓ - 1)) * (((m * n).descFactorial ℓ : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hCn (by positivity)
        _ = C * (((n : ℝ) ^ (ℓ - 1)) / ((m * n).descFactorial ℓ : ℝ)) := by
            rw [mul_assoc, div_eq_mul_inv]
    have hmain_lim :
        Filter.Tendsto
          (fun n : ℕ ↦
            (((n.choose ℓ : ℝ) / ((m * n).descFactorial ℓ : ℝ) : ℝ) : ℂ) * (-c) ^ ℓ)
          Filter.atTop
          (nhds (((ℓ.factorial : ℂ))⁻¹ * (-(c / (m : ℂ))) ^ ℓ)) := by
      have h1 :=
        ((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_choose_div_descFactorial hm ℓ)).mul
          (tendsto_const_nhds (x := (-c) ^ ℓ))
      have htarget :
          ((((ℓ.factorial : ℝ)⁻¹ * ((m : ℝ) ^ ℓ)⁻¹ : ℝ) : ℂ) * (-c) ^ ℓ) =
            ((ℓ.factorial : ℂ))⁻¹ * (-(c / (m : ℂ))) ^ ℓ := by
        push_cast
        rw [← neg_div, div_pow, div_eq_mul_inv]
        ring
      rwa [htarget] at h1
    have hsum_lim := hmain_lim.add herr_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop ℓ] with n hn
    rw [Set.mem_Ici] at hn
    have hℓ_mn : ℓ ≤ m * n := hn.trans (Nat.le_mul_of_pos_left n hm)
    rw [ite_eq_left hℓ_mn, factorial_sub_div_factorial_eq_inv_descFactorial ℂ hℓ_mn]
    dsimp [err, m, c]
    push_cast
    rw [neg_eq_neg_one_mul (q.coeff (q.natDegree - 1)), mul_pow, div_eq_mul_inv]
    ring

/-- Unconditional version of `tendsto_signed_defect_coeff` without the `ℓ ≤ q.natDegree * n` guard,
since `ℓ ≤ q.natDegree * n` holds eventually as `n → ∞` when `1 ≤ q.natDegree`. -/
theorem tendsto_signed_defect_coeff' {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (ℓ : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
          (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ)))
      Filter.atTop
      (nhds (((ℓ.factorial : ℂ))⁻¹ * (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ))) ^ ℓ)) := by
  refine (tendsto_signed_defect_coeff hq hm ℓ).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop ℓ] with n hn
  rw [Set.mem_Ici] at hn
  exact ite_eq_left (hn.trans (Nat.le_mul_of_pos_left n hm))

/-- Principal-part polynomial
$R_n(\zeta) = \sum_{\ell=0}^{mn} (-1)^\ell p_{n, mn-\ell} \frac{(mn-\ell)!}{(mn)!} \zeta^\ell$
arising from the action of $P(D)^n$ on a simple pole $\zeta^{-1}$. -/
noncomputable def defectSum (q : Polynomial ℂ) (n : ℕ) (ζ : ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
    (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
      (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ)) * ζ ^ ℓ

/-- Explicit finite-sum formula for `defectSum`. -/
theorem defectSum_def (q : Polynomial ℂ) (n : ℕ) (ζ : ℂ) :
    defectSum q n ζ =
      ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
        (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
          (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ)) * ζ ^ ℓ :=
  rfl

/-- At $\zeta = 0$, the principal-part polynomial `defectSum q n 0` equals $1$ for monic `q`. -/
@[simp, grind =]
theorem defectSum_zero_right {q : Polynomial ℂ} (hq : q.Monic) (n : ℕ) :
    defectSum q n 0 = 1 := by
  rw [defectSum_def, Finset.sum_eq_single 0]
  · have hfac : ((q.natDegree * n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [pow_coeff_top hq n, hfac]
  · intro ℓ _ hℓ0
    simp [zero_pow hℓ0]
  · simp

/-- Uniform majorant bound `‖defectSum q n ζ‖ ≤ defectMajorantFun q ‖ζ‖` for `n ≥ 1`. -/
theorem norm_defectSum_le_defectMajorantFun {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) {n : ℕ} (hn : 1 ≤ n) (ζ : ℂ) :
    ‖defectSum q n ζ‖ ≤ defectMajorantFun q ‖ζ‖ := by
  rw [defectSum_def]
  calc
    ‖∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
        (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
          (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ)) * ζ ^ ℓ‖
      ≤ ∑ ℓ ∈ Finset.range (q.natDegree * n + 1),
          ‖(q ^ n).coeff (q.natDegree * n - ℓ)‖ *
            (((q.natDegree * n - ℓ).factorial : ℝ) / ((q.natDegree * n).factorial : ℝ)) *
            ‖ζ‖ ^ ℓ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    _ ≤ defectMajorantFun q ‖ζ‖ :=
        sum_norm_pow_coeff_defect_le_defectMajorantFun hq hm hn (norm_nonneg ζ)

private noncomputable def signedDefectSeq (q : Polynomial ℂ) (n ℓ : ℕ) : ℂ :=
  if ℓ ≤ q.natDegree * n then
    (-1 : ℂ) ^ ℓ * (q ^ n).coeff (q.natDegree * n - ℓ) *
      (((q.natDegree * n - ℓ).factorial : ℂ) / ((q.natDegree * n).factorial : ℂ))
  else 0

private noncomputable def limitDefectSeq (q : Polynomial ℂ) (ℓ : ℕ) : ℂ :=
  ((ℓ.factorial : ℂ))⁻¹ * (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ))) ^ ℓ

private theorem hasSum_signedDefectSeq (q : Polynomial ℂ) (n : ℕ) (ζ : ℂ) :
    HasSum (fun ℓ : ℕ ↦ signedDefectSeq q n ℓ * ζ ^ ℓ) (defectSum q n ζ) := by
  have hfin :
      ∀ ℓ ∉ Finset.range (q.natDegree * n + 1), signedDefectSeq q n ℓ * ζ ^ ℓ = 0 := by
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hℓ
    simp [signedDefectSeq, not_le.mpr hℓ]
  have hsum :
      (∑ ℓ ∈ Finset.range (q.natDegree * n + 1), signedDefectSeq q n ℓ * ζ ^ ℓ) =
        defectSum q n ζ := by
    rw [defectSum_def]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ q.natDegree * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    simp [signedDefectSeq, hℓ_le]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

private theorem hasSum_limitDefectSeq (q : Polynomial ℂ) (ζ : ℂ) :
    HasSum (fun ℓ : ℕ ↦ limitDefectSeq q ℓ * ζ ^ ℓ)
      (Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ)) := by
  have h :=
    NormedSpace.expSeries_div_hasSum_exp
      (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun ℓ ↦ ?_
  dsimp [limitDefectSeq]
  rw [mul_pow, div_eq_inv_mul]
  ring

private theorem norm_signedDefectSeq_le {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ‖signedDefectSeq q n ℓ‖ ≤ PowerSeries.coeff ℓ (defectMajorantSeries q) := by
  dsimp [signedDefectSeq]
  split_ifs with hℓ
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_div,
      Complex.norm_natCast, Complex.norm_natCast]
    exact norm_pow_coeff_defect_mul_factorial_div_le hq hm hn hℓ
  · rw [norm_zero]
    exact coeff_defectMajorantSeries_nonneg q ℓ

private theorem norm_limitDefectSeq_le {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (ℓ : ℕ) :
    ‖limitDefectSeq q ℓ‖ ≤ PowerSeries.coeff ℓ (defectMajorantSeries q) := by
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ ‖signedDefectSeq q n ℓ‖) Filter.atTop
        (nhds ‖limitDefectSeq q ℓ‖) :=
    (tendsto_signed_defect_coeff hq hm ℓ).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  exact norm_signedDefectSeq_le hq hm hn ℓ

/-- Uniform convergence of `defectSum q n` to $\zeta \mapsto \exp(-(c_{m-1}/m)\zeta)$ on every
closed disk `Metric.closedBall 0 R`. -/
theorem tendstoUniformlyOn_defectSum_exp {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (R : ℝ) :
    TendstoUniformlyOn
      (fun n ζ ↦ defectSum q n ζ)
      (fun ζ ↦ Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ))
      Filter.atTop (Metric.closedBall 0 R) := by
  let M : ℝ := max R 0
  let u : ℕ → ℝ := fun ℓ ↦ 2 * (PowerSeries.coeff ℓ (defectMajorantSeries q) * M ^ ℓ)
  have hu : Summable u := (summable_defectMajorantSeries q M).mul_left 2
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp (tendsto_sum_nat_add u)).2 (ε / 2) (half_pos hε))
  have hfin_zero :
      Filter.Tendsto
        (fun n : ℕ ↦ ∑ ℓ ∈ Finset.range K, ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖ * M ^ ℓ)
        Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _ℓ ∈ Finset.range K, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun ℓ _ ↦ ?_
    have hsig :
        Filter.Tendsto (fun n ↦ signedDefectSeq q n ℓ) Filter.atTop (nhds (limitDefectSeq q ℓ)) :=
      tendsto_signed_defect_coeff hq hm ℓ
    simpa using (hsig.sub (tendsto_const_nhds (x := limitDefectSeq q ℓ))).norm.mul
      (tendsto_const_nhds (x := M ^ ℓ))
  have hev_fin := (tendsto_order.mp hfin_zero).2 (ε / 2) (half_pos hε)
  filter_upwards [Filter.Ici_mem_atTop 1, hev_fin] with n hn1 hn_fin ζ hζ
  rw [Set.mem_Ici] at hn1
  rw [Metric.mem_closedBall, dist_zero_right] at hζ
  have hζM : ‖ζ‖ ≤ M := hζ.trans (le_max_left R 0)
  let diff : ℕ → ℂ := fun ℓ ↦ (signedDefectSeq q n ℓ - limitDefectSeq q ℓ) * ζ ^ ℓ
  have hdiff_le : ∀ ℓ : ℕ, ‖diff ℓ‖ ≤ u ℓ := by
    intro ℓ
    have h1 : ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖ ≤
        2 * PowerSeries.coeff ℓ (defectMajorantSeries q) := by
      calc
        ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖
          ≤ ‖signedDefectSeq q n ℓ‖ + ‖limitDefectSeq q ℓ‖ := norm_sub_le _ _
        _ ≤ PowerSeries.coeff ℓ (defectMajorantSeries q) +
              PowerSeries.coeff ℓ (defectMajorantSeries q) :=
            add_le_add (norm_signedDefectSeq_le hq hm hn1 ℓ) (norm_limitDefectSeq_le hq hm ℓ)
        _ = 2 * PowerSeries.coeff ℓ (defectMajorantSeries q) := by ring
    calc
      ‖diff ℓ‖ = ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖ * ‖ζ‖ ^ ℓ := by
        rw [norm_mul, norm_pow]
      _ ≤ (2 * PowerSeries.coeff ℓ (defectMajorantSeries q)) * M ^ ℓ := by
        refine mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg ζ) hζM ℓ) (by positivity) ?_
        exact mul_nonneg (by positivity) (coeff_defectMajorantSeries_nonneg q ℓ)
      _ = u ℓ := by ring
  have hdiff_norm_sum : Summable (fun ℓ : ℕ ↦ ‖diff ℓ‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_le hu
  have hhasSum_diff :
      HasSum diff
        (defectSum q n ζ -
          Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ)) := by
    refine ((hasSum_signedDefectSeq q n ζ).sub (hasSum_limitDefectSeq q ζ)).congr_fun fun ℓ ↦ ?_
    dsimp [diff]
    ring
  rw [dist_comm, dist_eq_norm, ← hhasSum_diff.tsum_eq,
    ← hdiff_norm_sum.of_norm.sum_add_tsum_nat_add K]
  have hhead :
      ‖∑ ℓ ∈ Finset.range K, diff ℓ‖ ≤
        ∑ ℓ ∈ Finset.range K, ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖ * M ^ ℓ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζM ℓ) (norm_nonneg _)
  have hshift_norm_sum : Summable (fun m : ℕ ↦ ‖diff (m + K)‖) :=
    (summable_nat_add_iff K).mpr hdiff_norm_sum
  have hshift_u_sum : Summable (fun m : ℕ ↦ u (m + K)) :=
    (summable_nat_add_iff K).mpr hu
  have htail :
      ‖∑' m : ℕ, diff (m + K)‖ ≤ ∑' m : ℕ, u (m + K) := by
    refine (norm_tsum_le_tsum_norm hshift_norm_sum).trans ?_
    exact hshift_norm_sum.tsum_le_tsum (fun m ↦ hdiff_le (m + K)) hshift_u_sum
  calc
    ‖(∑ ℓ ∈ Finset.range K, diff ℓ) + ∑' m : ℕ, diff (m + K)‖
      ≤ ‖∑ ℓ ∈ Finset.range K, diff ℓ‖ + ‖∑' m : ℕ, diff (m + K)‖ := norm_add_le _ _
    _ ≤ (∑ ℓ ∈ Finset.range K, ‖signedDefectSeq q n ℓ - limitDefectSeq q ℓ‖ * M ^ ℓ) +
          ∑' m : ℕ, u (m + K) := add_le_add hhead htail
    _ < ε / 2 + ε / 2 := add_lt_add hn_fin (hK K le_rfl)
    _ = ε := add_halves ε

/-- Locally uniform convergence of `defectSum q n` to $\zeta \mapsto \exp(-(c_{m-1}/m)\zeta)$ on
the entire complex plane $\mathbb{C}$. -/
theorem tendstoLocallyUniformly_defectSum_exp {q : Polynomial ℂ} (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) :
    TendstoLocallyUniformly
      (fun n ζ ↦ defectSum q n ζ)
      (fun ζ ↦ Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ))
      Filter.atTop := by
  intro v hv z
  refine ⟨Metric.closedBall 0 (‖z‖ + 1), ?_, tendstoUniformlyOn_defectSum_exp hq hm (‖z‖ + 1) v hv⟩
  refine Metric.closedBall_mem_nhds_of_mem ?_
  rw [Metric.mem_ball, dist_zero_right]
  linarith

/-- Pointwise convergence of the principal-part polynomial `defectSum q n ζ` to
$\exp(-(c_{m-1}/m)\zeta)$ for every $\zeta \in \mathbb{C}$. -/
theorem tendsto_defectPoly_exp {q : Polynomial ℂ} (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (ζ : ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ defectSum q n ζ) Filter.atTop
      (nhds (Complex.exp (-(q.coeff (q.natDegree - 1) / (q.natDegree : ℂ)) * ζ))) :=
  (tendstoUniformlyOn_defectSum_exp hq hm ‖ζ‖).tendsto_at (by simp)

end Papers.arxiv_2604_05189

end
