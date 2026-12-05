module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.Defs
public import PaperLib.NumberTheory.Pretentious.HalaszMeanValue
public import PaperLib.NumberTheory.Pretentious.EulerProductBridge

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Harmonic, Plancherel, Mellin, Lipschitz, and Exponential-Tail Estimates

Elementary harmonic-sum bounds, the Dirichlet-convolution implication of Goldmakher's conjecture,
the $L^2$ Mellin--Plancherel identity, the $L^1$ Mellin upper bound, multiplicative-window
Lipschitz bounds, and exponential-tail integral inequalities used in Section 1 and Section 4 of
Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`):

* Elementary harmonic and divisor-convolution partial-sum bounds, including
  `|\tilde{M}_{1 \ast f}(X)| \le 5 \log X` for $X \ge 2$.
* Pointwise and global implications from Goldmakher's logarithmic partial-sum bound to the
  averaged convolution bound `|\tilde{M}_{1 \ast f}(x)| \ll 1 + \exp(\mathcal{R}_f(x))`.
* The $L^2$ Mellin--Plancherel identity relating `L(s, 1 \ast f)` on the vertical line
  `\mathrm{Re}(s) = \sigma = 1 + 1 / \log x` to `\tilde{M}_{1 \ast f}(e^v)`.
* Multiplicative-window Lipschitz bounds for `L_f` and `\tilde{M}_{1 \ast f}` on `[z, e z]`.
* The $L^1$ Mellin integral upper bound for `|L(\sigma + it, 1 \ast f)| / |\sigma + it|`.
* Explicit upper bounds for the exponential-tail integrals `\int_T^\infty y^2 e^{-2y}\,dy` and
  `\int_T^\infty (2 + y) e^{-y}\,dy`.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29111.norm_logPartialSum_le_one_add_log`
* `Papers.arxiv_2605_29111.norm_avgPartialSum_zeta_mul_le_two_add_log`
* `Papers.arxiv_2605_29111.norm_avgPartialSum_zeta_mul_le_mul_log`
* `Papers.arxiv_2605_29111.sum_norm_zeta_mul_le`
* `Papers.arxiv_2605_29111.exists_avgPartialSum_bound_of_logPartialSum_bound`
* `Papers.arxiv_2605_29111.goldmakherConjecture_imp_altGoldmakherConjecture`
* `Papers.arxiv_2605_29111.plancherel_avgPartialSum_zeta_mul`
* `Papers.arxiv_2605_29111.norm_logPartialSum_sub_le_of_le_mul_exp`
* `Papers.arxiv_2605_29111.norm_avgPartialSum_zeta_mul_sub_le_of_le_mul_exp`
* `Papers.arxiv_2605_29111.norm_LSeries_zeta_mul_div_le_integral_avgPartialSum`
* `Papers.arxiv_2605_29111.setIntegral_Ioi_sq_mul_exp_neg_two_le`
* `Papers.arxiv_2605_29111.setIntegral_Ioi_self_mul_exp_neg_le`

## Source correspondence

Corresponds to Section 1 and Section 4 of `GoldConjV3.tex`:
* `conj:Gold` → `conj:altGold` (`eq:Goldforh`, `eq:M1fy`):
  `exists_avgPartialSum_bound_of_logPartialSum_bound`,
  `goldmakherConjecture_imp_altGoldmakherConjecture`
* `lem:HR`: `norm_avgPartialSum_zeta_mul_le_mul_log`
* `lem:Planch`: `plancherel_avgPartialSum_zeta_mul`
* `eq:Tail`: `setIntegral_Ioi_sq_mul_exp_neg_two_le`
* `eq:Lipfor1f`: `norm_logPartialSum_sub_le_of_le_mul_exp`,
  `norm_avgPartialSum_zeta_mul_sub_le_of_le_mul_exp`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29111

open Complex Finset Filter MeasureTheory
open scoped BigOperators Topology

/-! ### Elementary Harmonic and Convolution Partial-Sum Bounds -/

private lemma one_div_succ_le_log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
  have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  linarith

private lemma sum_Ioc_one_div_le_log_sub_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm]
    have hstep := one_div_succ_le_log_succ_sub_log (ha.trans hm)
    linarith

private lemma sum_Icc_one_div_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max 1 (n : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hset : Finset.Icc 1 n = insert 1 (Finset.Ioc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Ioc 1 n := by simp
    rw [hset, Finset.sum_insert hnot]
    have htail := sum_Ioc_one_div_le_log_sub_log le_rfl hn1
    have hmax : max (1 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast hn1)
    rw [hmax]
    simp only [Nat.cast_one, div_one, Real.log_one, sub_zero] at htail ⊢
    linarith

/-- For any `1`-bounded arithmetic function `f` and any `x ≥ 1`, the logarithmic partial sum
satisfies `‖logPartialSum f x‖ ≤ 1 + Real.log x`. -/
theorem norm_logPartialSum_le_one_add_log {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖logPartialSum f x‖ ≤ 1 + Real.log x := by
  rw [logPartialSum_def]
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
    _ ≤ 1 + Real.log (max 1 (⌊x⌋₊ : ℝ)) := sum_Icc_one_div_le_one_add_log ⌊x⌋₊
    _ ≤ 1 + Real.log x := by
        gcongr
        exact max_le hx (Nat.floor_le hx0)

/-- For any `1`-bounded arithmetic function `f` and any `x ≥ 1`, the averaged convolution partial
sum satisfies `‖avgPartialSum (zeta * f) x‖ ≤ 2 + Real.log x`. -/
theorem norm_avgPartialSum_zeta_mul_le_two_add_log {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ ≤
      2 + Real.log x := by
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  have h1 := norm_logPartialSum_le_one_add_log hf hx
  have h2 := norm_logPartialSum_sub_avgPartialSum_le f hf hx
  have htri : ‖avgPartialSum g x‖ ≤
      ‖logPartialSum f x‖ + ‖logPartialSum f x - avgPartialSum g x‖ := by
    calc
      ‖avgPartialSum g x‖ = ‖logPartialSum f x - (logPartialSum f x - avgPartialSum g x)‖ := by
        ring_nf
      _ ≤ ‖logPartialSum f x‖ + ‖logPartialSum f x - avgPartialSum g x‖ := norm_sub_le _ _
  linarith

/-- For any `1`-bounded completely multiplicative function `f` and any `X ≥ 2`, the averaged
convolution partial sum satisfies `‖avgPartialSum (zeta * f) X‖ ≤ 5 * Real.log X`. -/
theorem norm_avgPartialSum_zeta_mul_le_mul_log {f : ArithmeticFunction ℂ}
    (hf : IsOneBoundedCompMult f) {X : ℝ} (hX : 2 ≤ X) :
    ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) X‖ ≤
      5 * Real.log X := by
  have h1 := norm_avgPartialSum_zeta_mul_le_two_add_log hf.2 (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX
  linarith

/-- For any `1`-bounded arithmetic function `f` and any `n : ℕ`, the `L¹` partial sum of
`zeta * f` up to `n` is bounded by `(1 + Real.log (max 1 n)) * n`. -/
theorem sum_norm_zeta_mul_le {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ‖((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) k‖ ≤
        (1 + Real.log (max 1 (n : ℝ))) * n := by
  calc
    ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) k‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ∑ _d ∈ k.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [ArithmeticFunction.coe_zeta_mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ hf d)
    _ = ∑ a ∈ Finset.Icc 1 n, ∑ _b ∈ Finset.Icc 1 (n / a), (1 : ℝ) :=
        Nat.sum_Icc_sum_divisors n (fun _ _ ↦ (1 : ℝ))
    _ ≤ ∑ a ∈ Finset.Icc 1 n, ((1 : ℝ) / (a : ℝ)) * (n : ℝ) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
          one_div_mul_eq_div, le_div_iff₀ ha_pos]
        have hnat : (n / a) * a ≤ n := by
          rw [mul_comm]
          exact Nat.mul_div_le n a
        exact_mod_cast hnat
    _ = (∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / (a : ℝ)) * (n : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_Icc_one_div_le_one_add_log n) (Nat.cast_nonneg n)

/-! ### Consequence of Goldmakher's Conjecture for Convolution Partial Sums -/

/-- Pointwise quantitative bridge from a logarithmic partial-sum bound in terms of the pretentious
distance to an averaged convolution partial-sum bound in terms of `exp (primeReSum f y)`. -/
theorem exists_avgPartialSum_bound_of_logPartialSum_bound :
    ∃ K₀ > 0, ∀ {f : ArithmeticFunction ℂ}, IsOneBoundedCompMult f →
      ∀ {C : ℝ}, 0 < C → ∀ {y : ℝ}, 1 ≤ y →
        ‖logPartialSum f y‖ ≤
          C * (1 + Real.log y *
            Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) y ^ 2)) →
        ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) y‖ ≤
          K₀ * (C + 1) * (1 + Real.exp (primeReSum f y)) := by
  rcases Pretentious.exists_log_mul_exp_neg_distanceSq_bounds with ⟨_, C₀, _, hC₀, hbounds⟩
  refine ⟨C₀ + 3, by linarith, fun {f} hf {C} hC {y} hy hlog ↦ ?_⟩
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  have hexp_pos : 0 < Real.exp (primeReSum f y) := Real.exp_pos _
  by_cases hy2 : 2 ≤ y
  · have htri : ‖avgPartialSum g y‖ ≤ ‖logPartialSum f y‖ + 1 := by
      have hdiff := norm_logPartialSum_sub_avgPartialSum_le f hf.2 hy
      have h1 : ‖avgPartialSum g y‖ ≤
          ‖logPartialSum f y‖ + ‖logPartialSum f y - avgPartialSum g y‖ := by
        calc
          ‖avgPartialSum g y‖
            = ‖logPartialSum f y - (logPartialSum f y - avgPartialSum g y)‖ := by ring_nf
          _ ≤ ‖logPartialSum f y‖ + ‖logPartialSum f y - avgPartialSum g y‖ := norm_sub_le _ _
      linarith
    have hsq : Pretentious.distance f (Pretentious.archTwist 0) y ^ 2 =
        Pretentious.distanceSq f (Pretentious.archTwist 0) y := by
      rw [Pretentious.distance_def, Pretentious.distanceSq_def]
      exact Pretentious.sq_distanceOn (fun p _ ↦ hf.2 p)
        (fun p _ ↦ Pretentious.norm_archTwist_le_one 0 p)
    have hmer := (hbounds (fun p _ ↦ hf.2 p) hy2).2
    rw [← primeReSum_def] at hmer
    rw [hsq] at hlog
    have hlog' : ‖logPartialSum f y‖ ≤ C * (1 + C₀ * Real.exp (primeReSum f y)) :=
      hlog.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    nlinarith
  · push Not at hy2
    have havg := norm_avgPartialSum_zeta_mul_le_two_add_log hf.2 hy
    have hlog_le : Real.log y ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy)
      linarith
    have hprod : (3 : ℝ) ≤ (C₀ + 3) * (C + 1) := by nlinarith
    have hbound : (3 : ℝ) ≤ (C₀ + 3) * (C + 1) * (1 + Real.exp (primeReSum f y)) := by nlinarith
    linarith

/-- Goldmakher's conjecture implies its averaged Dirichlet-convolution consequence. -/
theorem goldmakherConjecture_imp_altGoldmakherConjecture :
    GoldmakherConjecture → AltGoldmakherConjecture := by
  intro hG f hf
  rcases exists_avgPartialSum_bound_of_logPartialSum_bound with ⟨K₀, hK₀, hbound⟩
  rcases hG f hf with ⟨C, hC, hCbound⟩
  refine ⟨K₀ * (C + 1), by positivity, fun {x} hx ↦ ?_⟩
  have hlog : ‖logPartialSum f x‖ ≤
      C * (1 + Real.log x *
        Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x ^ 2)) := by
    rw [← smoothLogPartialSum_self_eq_logPartialSum f hx]
    exact hCbound hx le_rfl
  exact hbound hf hC hx hlog

/-! ### Mellin--Plancherel $L^2$ Identity -/

/-- Mellin--Plancherel $L^2$ identity for `LSeries (zeta * f)` on the vertical line
`σ = 1 + 1 / Real.log x` ($x \ge 3$). -/
theorem plancherel_avgPartialSum_zeta_mul {f : ArithmeticFunction ℂ}
    (hf : IsOneBoundedCompMult f) {x : ℝ} (hx : 3 ≤ x) :
    let σ : ℝ := 1 + 1 / Real.log x
    let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
    Integrable
      (fun t : ℝ ↦ ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2)) volume ∧
    ∫ t : ℝ, ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ ^ 2 / (σ ^ 2 + t ^ 2) =
      2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ),
        ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * (σ - 1) * v) := by
  intro σ g
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hσ : 1 < σ := by
    dsimp only [σ]
    linarith [one_div_pos.mpr hlogx_pos]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖g k‖ ≤
      (1 : ℝ) * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    rw [one_mul]
    exact sum_norm_zeta_mul_le hf.2 n
  have hpl := Pretentious.mellin_plancherel_of_sum_le (a := g) (A := 1) zero_le_one hsum hσ
  have hlhs : ∀ t : ℝ,
      ‖LSeries g ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
        ‖LSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 / (σ ^ 2 + t ^ 2) := fun t ↦ by
    have hden : ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_two]
    rw [norm_div, div_pow, hden]
  have hrhs : ∀ v : ℝ,
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g n‖ ^ 2 * Real.exp (-2 * σ * v) =
        ‖avgPartialSum g (Real.exp v)‖ ^ 2 * Real.exp (-2 * (σ - 1) * v) := fun v ↦ by
    rw [avgPartialSum_def, partialSum_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos v).le, div_pow]
    have hpos : 0 < Real.exp v := Real.exp_pos v
    have hexp : Real.exp (-2 * σ * v) = Real.exp (-2 * (σ - 1) * v) / Real.exp v ^ 2 := by
      rw [eq_div_iff (pow_pos hpos 2).ne', sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hlhs] using hpl.1
  · simpa only [hlhs, hrhs] using hpl.2

/-! ### Multiplicative-Window Lipschitz Bounds -/

/-- For any `1`-bounded arithmetic function `f` and any `1 ≤ z ≤ Z ≤ e * z`, the logarithmic
partial sum varies by at most `2`. -/
theorem norm_logPartialSum_sub_le_of_le_mul_exp {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {z Z : ℝ} (hz : 1 ≤ z) (hlo : z ≤ Z) (hhi : Z ≤ Real.exp 1 * z) :
    ‖logPartialSum f Z - logPartialSum f z‖ ≤ 2 := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hZ0 : 0 ≤ Z := hz0.trans hlo
  have hflz1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hfl_le : ⌊z⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hlo
  have hsplit : Finset.Icc 1 ⌊Z⌋₊ = Finset.Icc 1 ⌊z⌋₊ ∪ Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊z⌋₊) (Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
  have hdiff : logPartialSum f Z - logPartialSum f z =
      ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊, f n / (n : ℂ) := by
    rw [logPartialSum_def, logPartialSum_def, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff]
  have hflz_pos : (0 : ℝ) < (⌊z⌋₊ : ℝ) := Nat.cast_pos.mpr hflz1
  have hflZ_pos : (0 : ℝ) < (⌊Z⌋₊ : ℝ) := Nat.cast_pos.mpr (hflz1.trans hfl_le)
  have hflz_ge1 : (1 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hflz1
  have hz_lt : z ≤ 2 * (⌊z⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one z]
  have hratio : (⌊Z⌋₊ : ℝ) / (⌊z⌋₊ : ℝ) ≤ 2 * Real.exp 1 := by
    rw [div_le_iff₀ hflz_pos]
    calc
      (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le hZ0
      _ ≤ Real.exp 1 * z := hhi
      _ ≤ Real.exp 1 * (2 * (⌊z⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_lt (Real.exp_pos 1).le
      _ = 2 * Real.exp 1 * (⌊z⌋₊ : ℝ) := by ring
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  calc
    ‖∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊, f n / (n : ℂ)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊Z⌋₊, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
    _ ≤ Real.log (⌊Z⌋₊ : ℝ) - Real.log (⌊z⌋₊ : ℝ) :=
        sum_Ioc_one_div_le_log_sub_log hflz1 hfl_le
    _ = Real.log ((⌊Z⌋₊ : ℝ) / (⌊z⌋₊ : ℝ)) := (Real.log_div hflZ_pos.ne' hflz_pos.ne').symm
    _ ≤ Real.log (2 * Real.exp 1) :=
        Real.log_le_log (div_pos hflZ_pos hflz_pos) hratio
    _ = Real.log 2 + 1 := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    _ ≤ 2 := by linarith

/-- For any `1`-bounded arithmetic function `f` and any `1 ≤ z ≤ Z ≤ e * z`, the averaged
convolution partial sum `avgPartialSum (zeta * f)` varies by at most `4`. -/
theorem norm_avgPartialSum_zeta_mul_sub_le_of_le_mul_exp {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {z Z : ℝ} (hz : 1 ≤ z) (hlo : z ≤ Z) (hhi : Z ≤ Real.exp 1 * z) :
    ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) Z -
      avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) z‖ ≤
        4 := by
  let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
  have hZ : 1 ≤ Z := hz.trans hlo
  have h1 := norm_logPartialSum_sub_avgPartialSum_le f hf hZ
  have h2 := norm_logPartialSum_sub_le_of_le_mul_exp hf hz hlo hhi
  have h3 := norm_logPartialSum_sub_avgPartialSum_le f hf hz
  have hdecomp : avgPartialSum g Z - avgPartialSum g z =
      (avgPartialSum g Z - logPartialSum f Z) +
        ((logPartialSum f Z - logPartialSum f z) + (logPartialSum f z - avgPartialSum g z)) := by
    ring
  calc
    ‖avgPartialSum g Z - avgPartialSum g z‖
      ≤ ‖avgPartialSum g Z - logPartialSum f Z‖ +
          ‖(logPartialSum f Z - logPartialSum f z) +
            (logPartialSum f z - avgPartialSum g z)‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ ‖avgPartialSum g Z - logPartialSum f Z‖ +
          (‖logPartialSum f Z - logPartialSum f z‖ +
            ‖logPartialSum f z - avgPartialSum g z‖) := by
        gcongr
        exact norm_add_le _ _
    _ = ‖logPartialSum f Z - avgPartialSum g Z‖ +
          (‖logPartialSum f Z - logPartialSum f z‖ +
            ‖logPartialSum f z - avgPartialSum g z‖) := by
        rw [norm_sub_rev]
    _ ≤ 4 := by linarith

/-! ### $L^1$ Mellin Integral Upper Bound -/

/-- $L^1$ Mellin integral upper bound for `LSeries (zeta * f)` at `σ + I * t` with `σ > 1`,
together with integrability of the majorant on `(0, ∞)`. -/
theorem norm_LSeries_zeta_mul_div_le_integral_avgPartialSum {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    let g : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n
    IntegrableOn (fun v : ℝ ↦ ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ - 1) * v))
      (Set.Ioi 0) volume ∧
    ‖LSeries g ((σ : ℂ) + Complex.I * t)‖ / ‖(σ : ℂ) + Complex.I * t‖ ≤
      ∫ v in Set.Ioi (0 : ℝ), ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ - 1) * v) := by
  intro g
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  set ε : ℝ := (σ - 1) / 2
  set r : ℝ := 1 + ε
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hs_re : r < s.re := by
    have hs_eq : s.re = σ := by simp [s]
    dsimp only [r, ε]
    linarith
  have hs_ne : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hS_meas : Measurable fun v : ℝ ↦ partialSum g (Real.exp v) := by
    have hfl : Measurable fun v : ℝ ↦ ⌊Real.exp v⌋₊ :=
      Monotone.measurable fun _ _ hxy ↦ Nat.floor_mono (Real.exp_le_exp.mpr hxy)
    have hcomp : (fun v : ℝ ↦ partialSum g (Real.exp v)) =
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, g k) ∘ fun v : ℝ ↦ ⌊Real.exp v⌋₊ := by
      ext v
      rw [partialSum_def, Function.comp_apply]
    rw [hcomp]
    exact (measurable_of_countable (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, g k)).comp hfl
  have havg_meas : Measurable fun v : ℝ ↦ avgPartialSum g (Real.exp v) := by
    have hdiv_eq : (fun v : ℝ ↦ avgPartialSum g (Real.exp v)) =
        (fun v : ℝ ↦ partialSum g (Real.exp v)) / (Complex.ofReal ∘ Real.exp) := by
      ext v
      rw [avgPartialSum_def, Pi.div_apply, Function.comp_apply]
    rw [hdiv_eq]
    exact hS_meas.div (Complex.continuous_ofReal.measurable.comp Real.measurable_exp)
  have hint : IntegrableOn (fun v : ℝ ↦ ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ - 1) * v))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun v : ℝ ↦ (2 + 1 / ε) * Real.exp (-ε * v))
        (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 + 1 / ε)
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ ↦ ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ - 1) * v))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (havg_meas.norm.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    have havg_le : ‖avgPartialSum g (Real.exp v)‖ ≤ 2 + v := by
      have h1 := norm_avgPartialSum_zeta_mul_le_two_add_log hf (Real.one_le_exp hv_pos.le)
      rwa [Real.log_exp] at h1
    have h1_le : 1 ≤ Real.exp (ε * v) := Real.one_le_exp (by positivity)
    have hv_le : v ≤ (1 / ε) * Real.exp (ε * v) := by
      have h2 := Real.add_one_le_exp (ε * v)
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have h2v_le : 2 + v ≤ (2 + 1 / ε) * Real.exp (ε * v) := by nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    calc
      ‖avgPartialSum g (Real.exp v)‖ * Real.exp (-(σ - 1) * v)
        ≤ ((2 + 1 / ε) * Real.exp (ε * v)) * Real.exp (-(σ - 1) * v) :=
          mul_le_mul_of_nonneg_right (havg_le.trans h2v_le) (Real.exp_pos _).le
      _ = (2 + 1 / ε) * (Real.exp (ε * v) * Real.exp (-(σ - 1) * v)) := by ring
      _ = (2 + 1 / ε) * Real.exp (-ε * v) := by
          rw [← Real.exp_add]
          congr 2
          dsimp only [ε]
          ring
  refine ⟨hint, ?_⟩
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖g k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + 1 / ε, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le r)]
    have hlog_le : Real.log (n : ℝ) ≤ (1 / ε) * (n : ℝ) ^ ε := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ε)
      rw [Real.log_rpow hn_pos] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
    have hpow_split : (n : ℝ) ^ r = (n : ℝ) ^ ε * (n : ℝ) := by
      dsimp only [r]
      rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    have hsum_n := sum_norm_zeta_mul_le hf n
    rw [max_eq_right hn1] at hsum_n
    calc
      ∑ k ∈ Finset.Icc 1 n, ‖g k‖
        ≤ (1 + Real.log (n : ℝ)) * (n : ℝ) := hsum_n
      _ ≤ ((n : ℝ) ^ ε + (1 / ε) * (n : ℝ) ^ ε) * (n : ℝ) := by gcongr
      _ = (1 + 1 / ε) * (n : ℝ) ^ r := by rw [hpow_split]; ring
  have hL := LSeries_eq_mul_integral' g (by dsimp only [r]; linarith) hs_re hO
  have hdiv : LSeries g s / s =
      ∫ v in Set.Ioi (0 : ℝ), avgPartialSum g (Real.exp v) * Complex.exp ((1 - s) * (v : ℂ)) := by
    rw [show LSeries g s / s = ∫ u in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, g k) * (u : ℂ) ^ (-(s + 1)) by
        rw [hL, mul_div_cancel_left₀ _ hs_ne]]
    have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr hv,
        fun hy ↦ ⟨Real.log y, Real.log_pos hy, Real.exp_log (zero_lt_one.trans hy)⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hexp_ne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'
    rw [abs_of_pos (Real.exp_pos v), Complex.real_smul, avgPartialSum_def, partialSum_def]
    have hpow : ((Real.exp v : ℝ) : ℂ) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1)) =
        Complex.exp ((1 - s) * (v : ℂ)) / ((Real.exp v : ℝ) : ℂ) := by
      rw [eq_div_iff hexp_ne, Complex.cpow_def_of_ne_zero hexp_ne,
        ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    calc
      ((Real.exp v : ℝ) : ℂ) *
          ((∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g k) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1)))
        = (∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g k) *
            (((Real.exp v : ℝ) : ℂ) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by ring
      _ = (∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g k) *
            (Complex.exp ((1 - s) * (v : ℂ)) / ((Real.exp v : ℝ) : ℂ)) := by rw [hpow]
      _ = (∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g k) / ((Real.exp v : ℝ) : ℂ) *
            Complex.exp ((1 - s) * (v : ℂ)) := by ring
  rw [← norm_div, hdiv]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  congr 2
  have hre : ((1 - s) * (v : ℂ)).re = -(σ - 1) * v := by
    simp [s]
  rw [hre]

/-! ### Exponential-Tail Integral Bounds -/

/-- For `T ≥ 1`, the tail integral `∫_{T}^{∞} y^2 e^{-2y} dy` is bounded by `2 T^2 e^{-2T}`. -/
theorem setIntegral_Ioi_sq_mul_exp_neg_two_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y in Set.Ioi T, y ^ 2 * Real.exp (-2 * y) ≤ 2 * T ^ 2 * Real.exp (-2 * T) := by
  let F : ℝ → ℝ := fun y ↦ -((2 * y ^ 2 + 2 * y + 1) / 4) * Real.exp (-2 * y)
  have hderiv : ∀ y ∈ Set.Ici T, HasDerivAt F (y ^ 2 * Real.exp (-2 * y)) y := fun y _ ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ -((2 * u ^ 2 + 2 * u + 1) / 4)) (-(y + 1 / 2)) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -((2 * u ^ 2 + 2 * u + 1) / 4))
          (-((2 * ((2 : ℕ) * y ^ (2 - 1)) + 2 * 1) / 4)) y :=
        (((((hasDerivAt_pow 2 y).const_mul (2 : ℝ)).add
          ((hasDerivAt_id y).const_mul (2 : ℝ))).add_const (1 : ℝ)).div_const 4).neg
      exact h1.congr_deriv (by norm_num; ring)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * y)) y := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) y := by
        simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    convert hpoly.mul hexp using 1
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ 2 * y) atTop atTop :=
      tendsto_id.const_mul_atTop two_pos
    have h2 : Tendsto (fun y : ℝ ↦ y ^ 2 * Real.exp (-2 * y)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul
      have h' : Tendsto (fun y : ℝ ↦ (1 / 4 : ℝ) * ((2 * y) ^ 2 * Real.exp (-(2 * y))))
          atTop (𝓝 ((1 / 4 : ℝ) * 0)) := h.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at h'
      refine h'.congr fun y ↦ ?_
      rw [show -(2 * y) = -2 * y by ring]
      ring
    have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-2 * y)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
      have h' : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * ((2 * y) ^ 1 * Real.exp (-(2 * y))))
          atTop (𝓝 ((1 / 2 : ℝ) * 0)) := h.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h'
      refine h'.congr fun y ↦ ?_
      rw [pow_one, show -(2 * y) = -2 * y by ring]
      ring
    have h0 : Tendsto (fun y : ℝ ↦ Real.exp (-2 * y)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hmul
      refine h.congr fun y ↦ ?_
      dsimp only [Function.comp_apply]
      rw [pow_zero, one_mul, show -(2 * y) = -2 * y by ring]
    have hcomb := ((h2.const_mul (-(1 / 2 : ℝ))).add (h1.const_mul (-(1 / 2 : ℝ)))).add
      (h0.const_mul (-(1 / 4 : ℝ)))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun y ↦ ?_
    dsimp only [F]
    ring
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y _ ↦ by positivity) htend
  rw [heq]
  dsimp only [F]
  have hpoly_le : (2 * T ^ 2 + 2 * T + 1) / 4 ≤ 2 * T ^ 2 := by nlinarith
  have h1 : 0 - -((2 * T ^ 2 + 2 * T + 1) / 4) * Real.exp (-2 * T) =
      ((2 * T ^ 2 + 2 * T + 1) / 4) * Real.exp (-2 * T) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le

/-- For `T ≥ 1`, the tail integral `∫_{T}^{∞} (2 + y) e^{-y} dy` is bounded by `4 T e^{-T}`. -/
theorem setIntegral_Ioi_self_mul_exp_neg_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y in Set.Ioi T, (2 + y) * Real.exp (-y) ≤ 4 * T * Real.exp (-T) := by
  let G : ℝ → ℝ := fun y ↦ -(y + 3) * Real.exp (-y)
  have hderiv : ∀ y ∈ Set.Ici T, HasDerivAt G ((2 + y) * Real.exp (-y)) y := fun y _ ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ -(u + 3)) (-1) y :=
      ((hasDerivAt_id y).add_const (3 : ℝ)).neg
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    convert hpoly.mul hexp using 1
    ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) := by
      simpa [pow_zero] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hcomb := (h1.neg).add (h0.const_mul (-3 : ℝ))
    simp only [neg_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr fun y ↦ ?_
    dsimp only [G]
    ring
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y hy ↦ by
      have hy1 : 1 ≤ y := hT.trans (Set.mem_Ioi.mp hy).le
      positivity) htend
  rw [heq]
  dsimp only [G]
  have h1 : 0 - -(T + 3) * Real.exp (-T) = (T + 3) * Real.exp (-T) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Papers.arxiv_2605_29111
