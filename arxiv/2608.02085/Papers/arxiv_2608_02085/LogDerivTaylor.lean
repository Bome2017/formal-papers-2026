module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02085.PhiFun

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Logarithmic-Derivative Taylor Series Extractor and First Derivative at Poles

This module formalizes the logarithmic-derivative Taylor series machinery and the first-derivative
real-part identity from Section 3.2 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang,
*Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Logarithmic-derivative Taylor series extractor**: general recurrence relating
   `PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f 0)` to
   `TauCeti.taylorSeries (logDeriv f) 0`, explicit expansions up to order $4$, additivity for
   `logDeriv (phiFun a ζ)`, exact coefficients up to order $3$ for `logDeriv (phiFactor ζ m)`,
   and the specialization at $\zeta = -1$.
2. **First derivative at a pole (`lem:first-derivative`)**: explicit logarithmic derivative
   `deriv (phiFun a ζ) 0 / phiFun a ζ 0`, real part $\frac{1}{2} \sum_i a_i > 0$ on the unit
   circle and at poles of `restrictedPartitionGenFun a`, and nonvanishing of `deriv (phiFun a ζ) 0`.

## Main declarations

* `Papers.arxiv_2608_02085.nat_add_one_mul_coeff_taylorSeries_eq`,
  `coeff_taylorSeries_one_eq`, `coeff_taylorSeries_two_eq`, `coeff_taylorSeries_three_eq`,
  `coeff_taylorSeries_four_eq`: general recurrence and order-$1$ through $4$ Taylor coefficient
  formulas via `logDeriv`.
* `Papers.arxiv_2608_02085.coeff_taylorSeries_logDeriv_phiFun`,
  `coeff_taylorSeries_logDeriv_phiFun_nil`, `coeff_taylorSeries_logDeriv_phiFun_cons`,
  `coeff_taylorSeries_logDeriv_phiFun_append`, `coeff_taylorSeries_logDeriv_phiFun_replicate`,
  `coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one`,
  `coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one`,
  `coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one`,
  `coeff_three_taylorSeries_logDeriv_phiFactor_of_pow_eq_one`,
  `coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one`,
  `coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one`,
  `coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one`,
  `coeff_three_taylorSeries_logDeriv_phiFactor_of_pow_ne_one`,
  `coeff_logDeriv_phiFun_neg_one`: logarithmic-derivative Taylor coefficients for `phiFun` and
  `phiFactor`.
* `Papers.arxiv_2608_02085.logDeriv_phiFun_zero`, `re_neg_div_one_sub_of_norm_eq_one`,
  `re_logDeriv_phiFun_zero`, `deriv_phiFun_zero_ne_zero_of_norm_eq_one`,
  `re_logDeriv_phiFun_zero_of_pole`: first derivative and positive real part at roots of unity and
  poles.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 3.2):
* , , :
  `logDeriv_phiFun_zero`, `re_neg_div_one_sub_of_norm_eq_one`, `re_logDeriv_phiFun_zero`,
  `deriv_phiFun_zero_ne_zero_of_norm_eq_one`, `re_logDeriv_phiFun_zero_of_pole`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology BigOperators Real
open Filter Complex

/-! ### Logarithmic-derivative Taylor series extractor and `phiFactor` coefficients -/

private lemma analyticAt_logDeriv_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    AnalyticAt ℂ (logDeriv f) 0 :=
  hf.deriv.div hf hf0

private lemma taylorSeries_neg_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    TauCeti.taylorSeries (-g) 0 = -TauCeti.taylorSeries g 0 := by
  have hsum : TauCeti.taylorSeries g 0 + TauCeti.taylorSeries (-g) 0 = 0 := by
    rw [← TauCeti.taylorSeries_add hg hg.neg, add_neg_cancel]
    change TauCeti.taylorSeries (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0
    rw [TauCeti.taylorSeries_const, map_zero]
  exact eq_neg_of_add_eq_zero_right hsum

private lemma taylorSeries_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    TauCeti.taylorSeries (∑ i ∈ s, g i) 0 = ∑ i ∈ s, TauCeti.taylorSeries (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change TauCeti.taylorSeries (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0
    rw [TauCeti.taylorSeries_const, map_zero]
  | @insert a s has ih =>
    have ha : AnalyticAt ℂ (g a) 0 := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, AnalyticAt ℂ (g i) 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_fn : (∑ i ∈ s, g i) = fun x ↦ ∑ i ∈ s, g i x := funext fun x ↦ Finset.sum_apply x s g
    have hsum_an : AnalyticAt ℂ (∑ i ∈ s, g i) 0 := by
      rw [hsum_fn]
      exact Finset.analyticAt_fun_sum (𝕜 := ℂ) (E := ℂ) (F := ℂ) s fun i hi ↦ hs i hi
    rw [Finset.sum_insert has, Finset.sum_insert has, TauCeti.taylorSeries_add ha hsum_an, ih hs]

/-- Recurrence expressing `((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f 0)`
as a Cauchy convolution with `TauCeti.taylorSeries (logDeriv f) 0` for any `f : ℂ → ℂ` analytic
and nonzero at `0`. -/
theorem nat_add_one_mul_coeff_taylorSeries_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 ≠ 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f 0) =
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (TauCeti.taylorSeries (logDeriv f) 0) *
          PowerSeries.coeff (n - i) (TauCeti.taylorSeries f 0) := by
  have hlog : AnalyticAt ℂ (logDeriv f) 0 := analyticAt_logDeriv_zero hf hf0
  have hderiv_eq : deriv f =ᶠ[𝓝 0] logDeriv f * f := by
    filter_upwards [hf.continuousAt.eventually_ne hf0] with t ht
    exact (div_mul_cancel₀ (deriv f t) ht).symm
  have hlhs :
      ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f 0) =
        PowerSeries.coeff n (TauCeti.taylorSeries (deriv f) 0) := by
    rw [coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv hf (n + 1),
      coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv hf.deriv n,
      iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]
  rw [hlhs, TauCeti.taylorSeries_congr hderiv_eq, TauCeti.taylorSeries_mul hlog hf,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma logDeriv_taylorSeries_system {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) =
        PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
          PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) ∧
      2 * PowerSeries.coeff 2 (TauCeti.taylorSeries f 0) =
        PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) ∧
      3 * PowerSeries.coeff 3 (TauCeti.taylorSeries f 0) =
        PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 2 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) ∧
      4 * PowerSeries.coeff 4 (TauCeti.taylorSeries f 0) =
        PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 3 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 2 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) +
          PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv f) 0) *
            PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) := by
  have h0 := nat_add_one_mul_coeff_taylorSeries_eq hf hf0 0
  have h1 := nat_add_one_mul_coeff_taylorSeries_eq hf hf0 1
  have h2 := nat_add_one_mul_coeff_taylorSeries_eq hf hf0 2
  have h3 := nat_add_one_mul_coeff_taylorSeries_eq hf hf0 3
  rw [Finset.range_one, Finset.sum_singleton] at h0
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at h3
  norm_num1 at h0 h1 h2 h3
  rw [one_mul] at h0
  exact ⟨h0, h1, h2, h3⟩

/-- First Taylor coefficient of `f : ℂ → ℂ` at `0` in terms of `f 0` and
`TauCeti.taylorSeries (logDeriv f) 0`. -/
theorem coeff_taylorSeries_one_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries f 0) =
      f 0 * PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) := by
  have h0 := (logDeriv_taylorSeries_system hf hf0).1
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) = f 0 := by
    simp [TauCeti.coeff_taylorSeries]
  rw [h0, hc0, mul_comm]

/-- Second Taylor coefficient of `f : ℂ → ℂ` at `0` in terms of `f 0` and
`TauCeti.taylorSeries (logDeriv f) 0`. -/
theorem coeff_taylorSeries_two_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    PowerSeries.coeff 2 (TauCeti.taylorSeries f 0) =
      f 0 * (PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) ^ 2 +
        PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0)) / 2 := by
  have h1 := (logDeriv_taylorSeries_system hf hf0).2.1
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) = f 0 := by
    simp [TauCeti.coeff_taylorSeries]
  have hc1 := coeff_taylorSeries_one_eq hf hf0
  rw [hc0, hc1] at h1
  linear_combination h1 / 2

/-- Third Taylor coefficient of `f : ℂ → ℂ` at `0` in terms of `f 0` and
`TauCeti.taylorSeries (logDeriv f) 0`. -/
theorem coeff_taylorSeries_three_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    PowerSeries.coeff 3 (TauCeti.taylorSeries f 0) =
      f 0 * (PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) ^ 3 +
        3 * PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) +
        2 * PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv f) 0)) / 6 := by
  have h2 := (logDeriv_taylorSeries_system hf hf0).2.2.1
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) = f 0 := by
    simp [TauCeti.coeff_taylorSeries]
  have hc1 := coeff_taylorSeries_one_eq hf hf0
  have hc2 := coeff_taylorSeries_two_eq hf hf0
  rw [hc0, hc1, hc2] at h2
  linear_combination h2 / 3

/-- Fourth Taylor coefficient of `f : ℂ → ℂ` at `0` in terms of `f 0` and
`TauCeti.taylorSeries (logDeriv f) 0`. -/
theorem coeff_taylorSeries_four_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    PowerSeries.coeff 4 (TauCeti.taylorSeries f 0) =
      f 0 * (PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) ^ 4 +
        6 * PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) ^ 2 *
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) +
        3 * PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv f) 0) ^ 2 +
        8 * PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv f) 0) *
          PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv f) 0) +
        6 * PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv f) 0)) / 24 := by
  have h3 := (logDeriv_taylorSeries_system hf hf0).2.2.2
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries f 0) = f 0 := by
    simp [TauCeti.coeff_taylorSeries]
  have hc1 := coeff_taylorSeries_one_eq hf hf0
  have hc2 := coeff_taylorSeries_two_eq hf hf0
  have hc3 := coeff_taylorSeries_three_eq hf hf0
  rw [hc0, hc1, hc2, hc3] at h3
  linear_combination h3 / 4

/-- Additivity of Taylor coefficients of `logDeriv (phiFun a ζ)` across factors of `a`. -/
theorem coeff_taylorSeries_logDeriv_phiFun {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) =
      ∑ i : Fin a.length,
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ a[i])) 0) := by
  have hfn : phiFun a ζ = ∏ i ∈ (Finset.univ : Finset (Fin a.length)), phiFactor ζ a[i] := by
    funext t
    rw [phiFun_def, Finset.prod_apply]
  have h_an : ∀ i : Fin a.length, AnalyticAt ℂ (phiFactor ζ a[i]) 0 := fun i ↦
    analyticAt_phiFactor_zero ζ (ha a[i] (List.getElem_mem i.isLt))
  have h_ne : ∀ i : Fin a.length, phiFactor ζ a[i] 0 ≠ 0 := fun i ↦
    phiFactor_zero_ne_zero ζ (ha a[i] (List.getElem_mem i.isLt))
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i ∈ (Finset.univ : Finset (Fin a.length)),
      phiFactor ζ a[i] t ≠ 0 ∧ DifferentiableAt ℂ (phiFactor ζ a[i]) t := by
    rw [Finset.eventually_all]
    intro i _
    exact (h_an i).continuousAt.eventually_ne (h_ne i) |>.and
      ((h_an i).eventually_analyticAt.mono fun t ht ↦ ht.differentiableAt)
  have hlog : logDeriv (phiFun a ζ) =ᶠ[𝓝 0] ∑ i : Fin a.length, logDeriv (phiFactor ζ a[i]) := by
    filter_upwards [hev] with t ht
    rw [hfn, logDeriv_prod (fun i hi ↦ (ht i hi).1) (fun i hi ↦ (ht i hi).2), Finset.sum_apply]
  rw [TauCeti.taylorSeries_congr hlog, taylorSeries_finset_sum _ _ fun i _ ↦
    analyticAt_logDeriv_zero (h_an i) (h_ne i), map_sum]

/-- `logDeriv (phiFun [] ζ)` has zero Taylor coefficients at `0`. -/
theorem coeff_taylorSeries_logDeriv_phiFun_nil (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun [] ζ)) 0) = 0 := by
  rw [coeff_taylorSeries_logDeriv_phiFun fun _ h ↦ by simp at h]
  simp

/-- Cons formula for Taylor coefficients of `logDeriv (phiFun (m :: a) ζ)`. -/
theorem coeff_taylorSeries_logDeriv_phiFun_cons {m : ℕ} (hm : 0 < m) {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun (m :: a) ζ)) 0) =
      PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) := by
  have hma : ∀ x ∈ m :: a, 0 < x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact hm
    · exact ha x hxa
  rw [coeff_taylorSeries_logDeriv_phiFun hma ζ k, coeff_taylorSeries_logDeriv_phiFun ha ζ k]
  exact Fin.sum_univ_succ (n := a.length) fun i : Fin (m :: a).length ↦
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ (m :: a)[i])) 0)

/-- Append formula for Taylor coefficients of `logDeriv (phiFun (a ++ b) ζ)`. -/
theorem coeff_taylorSeries_logDeriv_phiFun_append {a b : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hb : ∀ x ∈ b, 0 < x) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun (a ++ b) ζ)) 0) =
      PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun b ζ)) 0) := by
  induction a with
  | nil => rw [List.nil_append, coeff_taylorSeries_logDeriv_phiFun_nil, zero_add]
  | cons m rest ih =>
    have hm : 0 < m := ha m (by simp)
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx ↦ ha x (by simp [hx])
    rw [List.cons_append, coeff_taylorSeries_logDeriv_phiFun_cons hm
      (fun x hx ↦ (List.mem_append.mp hx).elim (hrest x) (hb x)),
      coeff_taylorSeries_logDeriv_phiFun_cons hm hrest, ih hrest, add_assoc]

/-- Replicate formula for Taylor coefficients of `logDeriv (phiFun (List.replicate n m) ζ)`. -/
theorem coeff_taylorSeries_logDeriv_phiFun_replicate (n : ℕ) {m : ℕ} (hm : 0 < m) (ζ : ℂ)
    (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun (List.replicate n m) ζ)) 0) =
      (n : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, coeff_taylorSeries_logDeriv_phiFun_nil, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [List.replicate_succ, coeff_taylorSeries_logDeriv_phiFun_cons hm
      (fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; exact hm), ih, Nat.cast_succ]
    ring

private lemma logDeriv_inv_eventuallyEq {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    logDeriv (fun t : ℂ ↦ (g t)⁻¹) =ᶠ[𝓝 0] -logDeriv g := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), g t ≠ 0 ∧ DifferentiableAt ℂ g t :=
    (hg.continuousAt.eventually_ne hg0).and
      (hg.eventually_analyticAt.mono fun t ht ↦ ht.differentiableAt)
  filter_upwards [hev] with t ⟨ht0, htd⟩
  have hmul : logDeriv ((fun s ↦ (g s)⁻¹) * g) t =
      logDeriv (fun s ↦ (g s)⁻¹) t + logDeriv g t :=
    logDeriv_mul t (inv_ne_zero ht0) ht0 (htd.inv ht0) htd
  have h1 : (fun s ↦ (g s)⁻¹) * g =ᶠ[𝓝 t] fun _ ↦ (1 : ℂ) := by
    filter_upwards [htd.continuousAt.eventually_ne ht0] with s hs
    exact inv_mul_cancel₀ hs
  have h0 : logDeriv ((fun s ↦ (g s)⁻¹) * g) t = 0 := by
    rw [(logDeriv_congr_nhds h1).eq_of_nhds, logDeriv_const, Pi.zero_apply]
  exact eq_neg_of_add_eq_zero_left (hmul.symm.trans h0)

private lemma coeff_taylorSeries_cexp_const_mul (c : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (fun t : ℂ ↦ Complex.exp (c * t)) 0) =
      c ^ k / (k.factorial : ℂ) := by
  have han : AnalyticAt ℂ (fun t : ℂ ↦ Complex.exp (c * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  rw [coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv han k]
  have hderiv : ∀ n : ℕ, iteratedDeriv n (fun t : ℂ ↦ Complex.exp (c * t)) 0 = c ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun t : ℂ ↦ Complex.exp (c * t)) =
          fun t : ℂ ↦ c * Complex.exp (c * t) := by
        funext t
        have hdt : HasDerivAt (fun s : ℂ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).cexp
        exact hdt.deriv
      rw [hd, iteratedDeriv_const_mul_field, ih, pow_succ']
  rw [hderiv k, div_eq_inv_mul]

private lemma taylorSeries_logDeriv_phiFactor_of_pow_eq_one_aux {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ζ ^ m = 1) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = (m : ℂ) / 2 ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        -((m : ℂ) ^ 2) / 12 ∧
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = 0 ∧
      PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        (m : ℂ) ^ 4 / 720 := by
  let g : ℂ → ℂ := fun t ↦ dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 t
  have hphi_eq : phiFactor ζ m = fun t ↦ (g t)⁻¹ := funext fun t ↦ by
    rw [phiFactor_def, ite_eq_left h]
  have hf_an : AnalyticAt ℂ (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 :=
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)
  have hg_an : AnalyticAt ℂ g 0 := hf_an.dslope 0
  have hg0 : g 0 = (m : ℂ) := by
    have hd : HasDerivAt (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) (m : ℂ) 0 := by
      have h0 : HasDerivAt (fun s : ℂ ↦ -(m : ℂ) * s) (-(m : ℂ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(m : ℂ))
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub h0.cexp
    rw [show g 0 = dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 0 from rfl,
      dslope_same, hd.deriv]
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; exact Nat.cast_ne_zero.mpr hm.ne'
  have hxg : (fun t : ℂ ↦ t - 0) * g = fun t : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * t) := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp
    · simp only [Pi.mul_apply, g, dslope_of_ne _ ht, slope_def_field, sub_zero, mul_zero,
        Complex.exp_zero, sub_self, mul_div_cancel₀ _ ht]
  have hmul : PowerSeries.X * TauCeti.taylorSeries g 0 =
      TauCeti.taylorSeries (fun t : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * t)) 0 := by
    have hid0 : AnalyticAt ℂ (fun t : ℂ ↦ t - 0) 0 := analyticAt_id.sub analyticAt_const
    rw [← TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ)),
      ← TauCeti.taylorSeries_mul hid0 hg_an]
    exact congrArg (TauCeti.taylorSeries · 0) hxg
  have hg_coeff : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries g 0) =
      -(-(m : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ) := fun k ↦ by
    rw [← PowerSeries.coeff_succ_X_mul k (TauCeti.taylorSeries g 0), hmul]
    have hexp : (fun t : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * t)) =
        (fun _ : ℂ ↦ (1 : ℂ)) + -(fun t : ℂ ↦ Complex.exp (-(m : ℂ) * t)) := rfl
    have hexp_an : AnalyticAt ℂ (fun t : ℂ ↦ Complex.exp (-(m : ℂ) * t)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    rw [hexp, TauCeti.taylorSeries_add analyticAt_const hexp_an.neg, TauCeti.taylorSeries_const,
      taylorSeries_neg_of_analyticAt hexp_an, map_add, map_neg, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero k), zero_add, coeff_taylorSeries_cexp_const_mul, neg_div]
  have hc_log : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      -PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv g) 0) := fun k ↦ by
    have hlog : logDeriv (phiFactor ζ m) =ᶠ[𝓝 0] -logDeriv g := by
      rw [hphi_eq]; exact logDeriv_inv_eventuallyEq hg_an hg0_ne
    rw [TauCeti.taylorSeries_congr hlog,
      taylorSeries_neg_of_analyticAt (analyticAt_logDeriv_zero hg_an hg0_ne), map_neg]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries g 0) = (m : ℂ) := by rw [hg_coeff 0]; simp
  have hc1 : PowerSeries.coeff 1 (TauCeti.taylorSeries g 0) = -((m : ℂ) ^ 2) / 2 := by
    rw [hg_coeff 1]; norm_num
  have hc2 : PowerSeries.coeff 2 (TauCeti.taylorSeries g 0) = (m : ℂ) ^ 3 / 6 := by
    rw [hg_coeff 2]; norm_num; ring
  have hc3 : PowerSeries.coeff 3 (TauCeti.taylorSeries g 0) = -((m : ℂ) ^ 4) / 24 := by
    rw [hg_coeff 3]; norm_num; ring
  have hc4 : PowerSeries.coeff 4 (TauCeti.taylorSeries g 0) = (m : ℂ) ^ 5 / 120 := by
    rw [hg_coeff 4]; norm_num; ring
  obtain ⟨hr0, hr1, hr2, hr3⟩ := logDeriv_taylorSeries_system hg_an hg0_ne
  rw [hc0, hc1] at hr0; rw [hc0, hc1, hc2] at hr1
  rw [hc0, hc1, hc2, hc3] at hr2; rw [hc0, hc1, hc2, hc3, hc4] at hr3
  have hl0 : PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv g) 0) = -((m : ℂ) / 2) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination -hr0 :
      (m : ℂ) * (_ + (m : ℂ) / 2) = 0)).resolve_left hm_ne)
  rw [hl0] at hr1 hr2 hr3
  have hl1 : PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv g) 0) = (m : ℂ) ^ 2 / 12 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hr1 :
      (m : ℂ) * (_ - (m : ℂ) ^ 2 / 12) = 0)).resolve_left hm_ne)
  rw [hl1] at hr2 hr3
  have hl2 : PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv g) 0) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hr2 : (m : ℂ) * _ = 0)).resolve_left hm_ne
  rw [hl2] at hr3
  have hl3 : PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv g) 0) = -((m : ℂ) ^ 4 / 720) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination -hr3 :
      (m : ℂ) * (_ + (m : ℂ) ^ 4 / 720) = 0)).resolve_left hm_ne)
  simp only [hc_log, hl0, hl1, hl2, hl3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Order-`0` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m = 1` (`0 < m`). -/
theorem coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ζ ^ m = 1) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = (m : ℂ) / 2 :=
  (taylorSeries_logDeriv_phiFactor_of_pow_eq_one_aux hm h).1

/-- Order-`1` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m = 1` (`0 < m`). -/
theorem coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ζ ^ m = 1) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = -((m : ℂ) ^ 2) / 12 :=
  (taylorSeries_logDeriv_phiFactor_of_pow_eq_one_aux hm h).2.1

/-- Order-`2` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m = 1` (`0 < m`). -/
theorem coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ζ ^ m = 1) :
    PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = 0 :=
  (taylorSeries_logDeriv_phiFactor_of_pow_eq_one_aux hm h).2.2.1

/-- Order-`3` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m = 1` (`0 < m`). -/
theorem coeff_three_taylorSeries_logDeriv_phiFactor_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ζ ^ m = 1) :
    PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) = (m : ℂ) ^ 4 / 720 :=
  (taylorSeries_logDeriv_phiFactor_of_pow_eq_one_aux hm h).2.2.2

private lemma taylorSeries_logDeriv_phiFactor_of_pow_ne_one_aux {ζ : ℂ} {m : ℕ} (h : ζ ^ m ≠ 1) :
    let z := ζ ^ m
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        -((m : ℂ) * z / (1 - z)) ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        (m : ℂ) ^ 2 * z / (1 - z) ^ 2 ∧
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        -((m : ℂ) ^ 3 * z * (1 + z) / (2 * (1 - z) ^ 3)) ∧
      PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
        (m : ℂ) ^ 4 * z * (1 + 4 * z + z ^ 2) / (6 * (1 - z) ^ 4) := by
  let z : ℂ := ζ ^ m
  let hfn : ℂ → ℂ := fun t ↦ 1 - z * Complex.exp (-(m : ℂ) * t)
  have hphi_eq : phiFactor ζ m = fun t ↦ (hfn t)⁻¹ := funext fun t ↦ by
    rw [phiFactor_def, ite_eq_right h]
    congr 2
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    ring
  have hexp_an : AnalyticAt ℂ (fun t : ℂ ↦ Complex.exp (-(m : ℂ) * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hh_an : AnalyticAt ℂ hfn 0 := analyticAt_const.sub (analyticAt_const.mul hexp_an)
  have hh0 : hfn 0 = 1 - z := by simp [hfn]
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hh0_ne : hfn 0 ≠ 0 := by rw [hh0]; exact h1z_ne
  have hh_coeff : ∀ k ≥ 1, PowerSeries.coeff k (TauCeti.taylorSeries hfn 0) =
      -z * (-(m : ℂ)) ^ k / (k.factorial : ℂ) := fun k hk ↦ by
    have hsplit : hfn = (fun _ : ℂ ↦ (1 : ℂ)) +
        (fun _ : ℂ ↦ -z) * (fun t : ℂ ↦ Complex.exp (-(m : ℂ) * t)) := by
      funext t; simp [hfn, sub_eq_add_neg]
    rw [hsplit, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul hexp_an),
      TauCeti.taylorSeries_mul analyticAt_const hexp_an, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, map_add, PowerSeries.coeff_C,
      ite_eq_right (Nat.one_le_iff_ne_zero.mp hk), zero_add, PowerSeries.coeff_C_mul,
      coeff_taylorSeries_cexp_const_mul]
    ring
  have hc_log : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      -PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv hfn) 0) := fun k ↦ by
    have hlog : logDeriv (phiFactor ζ m) =ᶠ[𝓝 0] -logDeriv hfn := by
      rw [hphi_eq]; exact logDeriv_inv_eventuallyEq hh_an hh0_ne
    rw [TauCeti.taylorSeries_congr hlog,
      taylorSeries_neg_of_analyticAt (analyticAt_logDeriv_zero hh_an hh0_ne), map_neg]
  have hc0 : PowerSeries.coeff 0 (TauCeti.taylorSeries hfn 0) = 1 - z := by
    simp [TauCeti.coeff_taylorSeries, hh0]
  have hc1 : PowerSeries.coeff 1 (TauCeti.taylorSeries hfn 0) = (m : ℂ) * z := by
    rw [hh_coeff 1 (by norm_num)]; norm_num; ring
  have hc2 : PowerSeries.coeff 2 (TauCeti.taylorSeries hfn 0) = -((m : ℂ) ^ 2 * z) / 2 := by
    rw [hh_coeff 2 (by norm_num)]; norm_num; ring
  have hc3 : PowerSeries.coeff 3 (TauCeti.taylorSeries hfn 0) = (m : ℂ) ^ 3 * z / 6 := by
    rw [hh_coeff 3 (by norm_num)]; norm_num; ring
  have hc4 : PowerSeries.coeff 4 (TauCeti.taylorSeries hfn 0) = -((m : ℂ) ^ 4 * z) / 24 := by
    rw [hh_coeff 4 (by norm_num)]; norm_num; ring
  obtain ⟨hr0, hr1, hr2, hr3⟩ := logDeriv_taylorSeries_system hh_an hh0_ne
  rw [hc0, hc1] at hr0; rw [hc0, hc1, hc2] at hr1
  rw [hc0, hc1, hc2, hc3] at hr2; rw [hc0, hc1, hc2, hc3, hc4] at hr3
  have hl0 : PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv hfn) 0) =
      (m : ℂ) * z / (1 - z) :=
    eq_div_of_mul_eq h1z_ne hr0.symm
  rw [hl0] at hr1 hr2 hr3
  have hl1 : PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv hfn) 0) =
      -((m : ℂ) ^ 2 * z / (1 - z) ^ 2) := by
    rw [← neg_div]
    refine eq_div_of_mul_eq (pow_ne_zero 2 h1z_ne) ?_
    field_simp [h1z_ne] at hr1
    linear_combination -hr1
  rw [hl1] at hr2 hr3
  have hl2 : PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv hfn) 0) =
      (m : ℂ) ^ 3 * z * (1 + z) / (2 * (1 - z) ^ 3) := by
    refine eq_div_of_mul_eq (mul_ne_zero (by norm_num) (pow_ne_zero 3 h1z_ne)) ?_
    field_simp [h1z_ne] at hr2
    linear_combination -hr2 / 6
  rw [hl2] at hr3
  have hl3 : PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv hfn) 0) =
      -((m : ℂ) ^ 4 * z * (1 + 4 * z + z ^ 2) / (6 * (1 - z) ^ 4)) := by
    rw [← neg_div]
    refine eq_div_of_mul_eq (mul_ne_zero (by norm_num) (pow_ne_zero 4 h1z_ne)) ?_
    field_simp [h1z_ne] at hr3
    linear_combination -hr3 / 48
  simp only [hc_log, hl0, hl1, hl2, hl3, neg_neg]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Order-`0` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m ≠ 1`. -/
theorem coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one {ζ : ℂ} {m : ℕ} (h : ζ ^ m ≠ 1) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      -((m : ℂ) * (ζ ^ m) / (1 - ζ ^ m)) :=
  (taylorSeries_logDeriv_phiFactor_of_pow_ne_one_aux h).1

/-- Order-`1` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m ≠ 1`. -/
theorem coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one {ζ : ℂ} {m : ℕ} (h : ζ ^ m ≠ 1) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      (m : ℂ) ^ 2 * (ζ ^ m) / (1 - ζ ^ m) ^ 2 :=
  (taylorSeries_logDeriv_phiFactor_of_pow_ne_one_aux h).2.1

/-- Order-`2` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m ≠ 1`. -/
theorem coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one {ζ : ℂ} {m : ℕ} (h : ζ ^ m ≠ 1) :
    PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      -((m : ℂ) ^ 3 * (ζ ^ m) * (1 + ζ ^ m) / (2 * (1 - ζ ^ m) ^ 3)) :=
  (taylorSeries_logDeriv_phiFactor_of_pow_ne_one_aux h).2.2.1

/-- Order-`3` Taylor coefficient of `logDeriv (phiFactor ζ m)` at `0` when `ζ ^ m ≠ 1`. -/
theorem coeff_three_taylorSeries_logDeriv_phiFactor_of_pow_ne_one {ζ : ℂ} {m : ℕ}
    (h : ζ ^ m ≠ 1) :
    PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv (phiFactor ζ m)) 0) =
      (m : ℂ) ^ 4 * (ζ ^ m) * (1 + 4 * (ζ ^ m) + (ζ ^ m) ^ 2) / (6 * (1 - ζ ^ m) ^ 4) :=
  (taylorSeries_logDeriv_phiFactor_of_pow_ne_one_aux h).2.2.2

private lemma sum_fin_list (a : List ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin a.length, f a[i]) = (a.map f).sum := by
  induction a with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons]
    refine (Fin.sum_univ_succ (n := rest.length)
      fun i : Fin (x :: rest).length ↦ f (x :: rest)[i]).trans ?_
    change f x + (∑ i : Fin rest.length, f rest[i]) = f x + (rest.map f).sum
    rw [ih]

private lemma neg_one_pow_cases (m : ℕ) :
    (2 ∣ m ∧ (-1 : ℂ) ^ m = 1) ∨ (¬ 2 ∣ m ∧ (-1 : ℂ) ^ m = -1) := by
  by_cases h2 : 2 ∣ m
  · exact Or.inl ⟨h2, (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp h2)).neg_one_pow⟩
  · have hodd : Odd m := Nat.not_even_iff_odd.mp fun hev ↦ h2 hev.two_dvd
    exact Or.inr ⟨h2, hodd.neg_one_pow⟩

/-- Explicit order-`0`, `1`, and `2` Taylor coefficients of `logDeriv (phiFun a (-1))` at `0`
for any list `a` of positive integers. -/
theorem coeff_logDeriv_phiFun_neg_one {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a (-1))) 0) =
        (a.map fun x : ℕ ↦ (x : ℂ)).sum / 2 ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a (-1))) 0) =
        (a.map fun x : ℕ ↦
          if 2 ∣ x then -((x : ℂ) ^ 2 / 12) else -((x : ℂ) ^ 2 / 4)).sum ∧
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFun a (-1))) 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_taylorSeries_logDeriv_phiFun ha (-1) 0, ← sum_fin_list, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hai : 0 < a[i] := ha a[i] (List.getElem_mem i.isLt)
    rcases neg_one_pow_cases a[i] with ⟨_, hp⟩ | ⟨_, hp⟩
    · exact coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hai hp
    · rw [coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one (by rw [hp]; norm_num), hp]
      ring
  · rw [coeff_taylorSeries_logDeriv_phiFun ha (-1) 1, ← sum_fin_list]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hai : 0 < a[i] := ha a[i] (List.getElem_mem i.isLt)
    rcases neg_one_pow_cases a[i] with ⟨h2, hp⟩ | ⟨h2, hp⟩
    · rw [ite_eq_left h2, coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hai hp]; ring
    · rw [ite_eq_right h2, coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one
        (by rw [hp]; norm_num), hp]; ring
  · rw [coeff_taylorSeries_logDeriv_phiFun ha (-1) 2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hai : 0 < a[i] := ha a[i] (List.getElem_mem i.isLt)
    rcases neg_one_pow_cases a[i] with ⟨_, hp⟩ | ⟨_, hp⟩
    · exact coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hai hp
    · rw [coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one (by rw [hp]; norm_num), hp]
      ring

/-! ### First derivative and positive real part at roots of unity -/

/-- Exact logarithmic derivative of `phiFun a ζ` at `t = 0`:
`(∑_{ζ^{a_i} = 1} a_i) / 2 - ∑_{ζ^{a_i} ≠ 1} a_i ζ^{a_i} / (1 - ζ^{a_i})`. -/
theorem logDeriv_phiFun_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) :
    deriv (phiFun a ζ) 0 / phiFun a ζ 0 =
      (∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] = 1),
        (a[i] : ℂ)) / 2 -
        ∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] ≠ 1),
          (a[i] : ℂ) * ζ ^ a[i] / (1 - ζ ^ a[i]) := by
  have h0 : deriv (phiFun a ζ) 0 / phiFun a ζ 0 =
      PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) := by
    rw [TauCeti.coeff_taylorSeries]
    rfl
  rw [h0, coeff_taylorSeries_logDeriv_phiFun ha ζ 0]
  have hsum :
      (∑ i : Fin a.length,
          PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ζ a[i])) 0)) =
        ∑ i : Fin a.length,
          if ζ ^ a[i] = 1 then (a[i] : ℂ) / 2
          else -((a[i] : ℂ) * ζ ^ a[i] / (1 - ζ ^ a[i])) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hai : 0 < a[i] := ha a[i] (List.getElem_mem i.isLt)
    by_cases h : ζ ^ a[i] = 1
    · rw [ite_eq_left h, coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hai h]
    · rw [ite_eq_right h, coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one h]
  rw [hsum, Finset.sum_ite, Finset.sum_div, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- For any `z : ℂ` with `‖z‖ = 1` and `z ≠ 1`, `(-(z / (1 - z))).re = 1 / 2`. -/
theorem re_neg_div_one_sub_of_norm_eq_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    (-(z / (1 - z))).re = 1 / 2 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have hre_ne : 1 - z.re ≠ 0 := by
    intro heq
    have hzr : z.re = 1 := by linarith
    have hzi : z.im = 0 := by nlinarith
    exact hz (Complex.ext hzr hzi)
  have hden : Complex.normSq (1 - z) = 2 * (1 - z.re) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub]
    linarith
  rw [Complex.neg_re, Complex.div_re, hden]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  field_simp [hre_ne]
  linarith

/-- For any `ζ : ℂ` on the unit circle `‖ζ‖ = 1`, the real part of
`deriv (phiFun a ζ) 0 / phiFun a ζ 0` equals `(1 / 2 : ℝ) * ∑ i : Fin a.length, (a[i] : ℝ)`. -/
theorem re_logDeriv_phiFun_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {ζ : ℂ} (hnorm : ‖ζ‖ = 1) :
    (deriv (phiFun a ζ) 0 / phiFun a ζ 0).re = (1 / 2 : ℝ) * ∑ i : Fin a.length, (a[i] : ℝ) := by
  rw [logDeriv_phiFun_zero ha ζ, Complex.sub_re, Complex.div_ofNat_re, Complex.re_sum,
    Complex.re_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, div_eq_inv_mul, Finset.mul_sum]
  have h1 :
      (∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] = 1),
          (2 : ℝ)⁻¹ * ((a[i] : ℂ).re)) =
        ∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] = 1),
          (1 / 2 : ℝ) * (a[i] : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [one_div]
  have h2 :
      (∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] ≠ 1),
          -((a[i] : ℂ) * ζ ^ a[i] / (1 - ζ ^ a[i])).re) =
        ∑ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] ≠ 1),
          (1 / 2 : ℝ) * (a[i] : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne1 : ζ ^ a[i] ≠ 1 := (Finset.mem_filter.mp hi).2
    have hznorm : ‖ζ ^ a[i]‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hre := re_neg_div_one_sub_of_norm_eq_one hznorm hne1
    have hmul : -((a[i] : ℂ) * ζ ^ a[i] / (1 - ζ ^ a[i])) =
        ((a[i] : ℝ) : ℂ) * (-(ζ ^ a[i] / (1 - ζ ^ a[i]))) := by
      simp [mul_div_assoc]
    rw [← Complex.neg_re, hmul, Complex.re_ofReal_mul, hre]
    ring
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]

/-- Nonvanishing of `deriv (phiFun a ζ) 0` at every unit-modulus point `‖ζ‖ = 1` when `a ≠ []` has
positive entries. -/
theorem deriv_phiFun_zero_ne_zero_of_norm_eq_one {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {ζ : ℂ} (hnorm : ‖ζ‖ = 1) :
    deriv (phiFun a ζ) 0 ≠ 0 := by
  have hlen : 0 < a.length := List.length_pos_of_ne_nil hne
  have hsum_pos : 0 < ∑ i : Fin a.length, (a[i] : ℝ) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
    exact Nat.cast_pos.mpr (ha a[i] (List.getElem_mem i.isLt))
  have hre_pos : 0 < (deriv (phiFun a ζ) 0 / phiFun a ζ 0).re := by
    rw [re_logDeriv_phiFun_zero ha hnorm]
    positivity
  intro h0
  rw [h0, zero_div, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- At any pole `ζ` of `restrictedPartitionGenFun a`, the logarithmic derivative
`deriv (phiFun a ζ) 0 / phiFun a ζ 0` has real part `(1 / 2 : ℝ) * ∑ i, (a[i] : ℝ) > 0`, and in
particular `deriv (phiFun a ζ) 0 ≠ 0`. -/
theorem re_logDeriv_phiFun_zero_of_pole {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {ζ : ℂ}
    (hζ : meromorphicOrderAt (restrictedPartitionGenFun a) ζ < 0) :
    (deriv (phiFun a ζ) 0 / phiFun a ζ 0).re = (1 / 2 : ℝ) * ∑ i : Fin a.length, (a[i] : ℝ) ∧
      0 < (deriv (phiFun a ζ) 0 / phiFun a ζ 0).re ∧ deriv (phiFun a ζ) 0 ≠ 0 := by
  have hmu : ζ ∈ muFinset (listLcm a) :=
    mem_muFinset_of_meromorphicOrderAt_restrictedPartitionGenFun_lt_zero ha hζ
  have hN : 0 < listLcm a := listLcm_pos ha
  have hnorm : ‖ζ‖ = 1 := by
    have hpow : ζ ^ listLcm a = 1 := (mem_muFinset_iff hN).mp hmu
    have h1 : ‖ζ‖ ^ listLcm a = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN.ne').mp h1
  have hne : a ≠ [] := by
    intro h0
    rw [meromorphicOrderAt_restrictedPartitionGenFun ha ζ, h0, divMultiplicity_nil] at hζ
    simp at hζ
  have hre := re_logDeriv_phiFun_zero ha hnorm
  have hlen : 0 < a.length := List.length_pos_of_ne_nil hne
  have hsum_pos : 0 < ∑ i : Fin a.length, (a[i] : ℝ) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
    exact Nat.cast_pos.mpr (ha a[i] (List.getElem_mem i.isLt))
  have hpos : 0 < (deriv (phiFun a ζ) 0 / phiFun a ζ 0).re := by
    rw [hre]
    positivity
  exact ⟨hre, hpos, deriv_phiFun_zero_ne_zero_of_norm_eq_one ha hne hnorm⟩

end Papers.arxiv_2608_02085
