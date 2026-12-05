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

public import Papers.arxiv_2608_02085.Defs
public import TauCeti.Analysis.Analytic.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Pole Orders and Holomorphic Local Factors $\Phi_\zeta(t)$

This module formalizes the pole-order analysis and local regularizing factor $\Phi_\zeta(t)$ from
Section 3.1 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang, *Counterexamples to the Minimum
Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Pole orders of $R_{\boldsymbol{a}}(x)$ (`lem:pole-order`)**: meromorphy of
   `restrictedPartitionGenFun a` on $\mathbb{C}$, exact pole order
   `meromorphicOrderAt (restrictedPartitionGenFun a) ζ = -(divMultiplicity a (orderOf ζ) : ℤ)`
   (and `-(divMultiplicity a m : ℤ)` at a primitive $m$-th root of unity), and containment of
   every pole inside `muFinset (listLcm a)`.
2. **Holomorphic local factor $\Phi_\zeta(t)$ (`phiFactor`, `phiFun`, `lem:Phi-regular`)**: the
   removable-singularity extension of $t^{s_\zeta} R_{\boldsymbol{a}}(\zeta e^{-t})$ via
   `dslope`, its relation
   `phiFun a ζ t = t ^ s_ζ * restrictedPartitionGenFun a (ζ * exp (-t))` for $t \ne 0$, analyticity
   at $t = 0$, the explicit nonzero product value `phiFun_zero_eq`, and `phiFun_zero_ne_zero`.
3. **Taylor coefficient formula**: bridge
   `PowerSeries.coeff r (TauCeti.taylorSeries f z₀) = (r! : ℂ)⁻¹ * iteratedDeriv r f z₀` for
   functions analytic at $z_0$.

## Main declarations

* `Papers.arxiv_2608_02085.meromorphicAt_restrictedPartitionGenFun`,
  `meromorphicOrderAt_restrictedPartitionGenFun_eq_neg_card`,
  `meromorphicOrderAt_restrictedPartitionGenFun`,
  `meromorphicOrderAt_restrictedPartitionGenFun_of_isPrimitiveRoot`,
  `mem_muFinset_of_meromorphicOrderAt_restrictedPartitionGenFun_lt_zero`: meromorphy, pole orders
  at roots of unity, and containment in $\mu_N$.
* `Papers.arxiv_2608_02085.phiFactor`, `phiFactor_def`, `phiFactor_zero_of_pow_eq_one`,
  `phiFactor_zero_of_pow_ne_one`, `phiFactor_zero_ne_zero`, `phiFactor_eq_of_ne_zero`,
  `analyticAt_phiFactor_zero`: individual regularizing factors.
* `Papers.arxiv_2608_02085.phiFun`, `phiFun_def`, `phiFun_nil`, `phiFun_cons`, `phiFun_append`,
  `phiFun_replicate`, `phiFun_eq_pow_mul_restrictedPartitionGenFun_of_ne_zero`,
  `phiFun_eq_divMultiplicity_of_ne_zero`, `analyticAt_phiFun_zero`, `phiFun_zero_eq`,
  `phiFun_zero_ne_zero`: local holomorphic factor $\Phi_\zeta(t)$ and its regularity and value at
  $t = 0$.
* `Papers.arxiv_2608_02085.coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv`: Taylor
  coefficient and iterated derivative relation.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 3.1
):
* : `meromorphicOrderAt_restrictedPartitionGenFun`,
  `meromorphicOrderAt_restrictedPartitionGenFun_of_isPrimitiveRoot`,
  `mem_muFinset_of_meromorphicOrderAt_restrictedPartitionGenFun_lt_zero`.
* , : `phiFun`,
  `analyticAt_phiFun_zero`, `phiFun_zero_eq`, `phiFun_zero_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology BigOperators Real
open Filter Metric Complex

/-! ### Pole orders of `restrictedPartitionGenFun` -/

/-- For any list `a : List ℕ`, `restrictedPartitionGenFun a` is meromorphic at every point of
`ℂ`. -/
theorem meromorphicAt_restrictedPartitionGenFun (a : List ℕ) (z : ℂ) :
    MeromorphicAt (restrictedPartitionGenFun a) z := by
  have hfn : restrictedPartitionGenFun a = fun w : ℂ ↦ ∏ i : Fin a.length, (1 - w ^ a[i])⁻¹ :=
    funext (restrictedPartitionGenFun_def a)
  rw [hfn]
  refine MeromorphicAt.fun_prod fun i _ ↦ ?_
  exact ((analyticAt_const.sub (analyticAt_id.pow a[i])).meromorphicAt).inv

private lemma meromorphicOrderAt_one_sub_pow_inv {m : ℕ} (hm : 0 < m) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ (1 - w ^ m)⁻¹) z = if z ^ m = 1 then (-1 : ℤ) else 0 := by
  by_cases hz : z ^ m = 1
  · rw [ite_eq_left hz]
    change meromorphicOrderAt ((fun w : ℂ ↦ 1 - w ^ m)⁻¹) z = (-1 : ℤ)
    rw [meromorphicOrderAt_inv]
    have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ m) z :=
      analyticAt_const.sub (analyticAt_id.pow m)
    have hzero : 1 - z ^ m = 0 := sub_eq_zero.mpr hz.symm
    have hz_ne : z ≠ 0 := by
      intro h0
      subst h0
      rw [zero_pow hm.ne'] at hz
      exact zero_ne_one hz
    have hderiv : deriv (fun w : ℂ ↦ 1 - w ^ m) z ≠ 0 := by
      have hd : HasDerivAt (fun w : ℂ ↦ 1 - w ^ m) (-(m : ℂ) * z ^ (m - 1)) z := by
        simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow m z)
      rw [hd.deriv]
      exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')) (pow_ne_zero _ hz_ne)
    have hsub : (fun w : ℂ ↦ (1 - w ^ m) - (1 - z ^ m)) = fun w : ℂ ↦ 1 - w ^ m := by
      funext w
      rw [hzero, sub_zero]
    have ha1 : analyticOrderAt (fun w : ℂ ↦ 1 - w ^ m) z = 1 := by
      simpa only [hsub] using han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hderiv
    rw [han.meromorphicOrderAt_eq, ha1]
    rfl
  · rw [ite_eq_right hz]
    have hne : (1 - z ^ m)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hz))
    have han : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w ^ m)⁻¹) z :=
      (analyticAt_const.sub (analyticAt_id.pow m)).inv (sub_ne_zero.mpr (Ne.symm hz))
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
    rfl

/-- Exact meromorphic order of `restrictedPartitionGenFun a` at any point `z : ℂ`: equals
`-#{i : Fin a.length | z ^ a[i] = 1}`. -/
theorem meromorphicOrderAt_restrictedPartitionGenFun_eq_neg_card {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (z : ℂ) :
    meromorphicOrderAt (restrictedPartitionGenFun a) z =
      (-(#((Finset.univ : Finset (Fin a.length)).filter fun i ↦ z ^ a[i] = 1) : ℤ) :
        WithTop ℤ) := by
  have hfn : restrictedPartitionGenFun a = fun w : ℂ ↦ ∏ i : Fin a.length, (1 - w ^ a[i])⁻¹ :=
    funext (restrictedPartitionGenFun_def a)
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin a.length)),
      MeromorphicAt (fun w : ℂ ↦ (1 - w ^ a[i])⁻¹) z := fun i _ ↦ by
    change MeromorphicAt ((fun w : ℂ ↦ 1 - w ^ a[i])⁻¹) z
    exact ((analyticAt_const.sub (analyticAt_id.pow a[i])).meromorphicAt).inv
  rw [hfn, meromorphicOrderAt_fun_prod hm]
  simp_rw [fun i : Fin a.length ↦
    meromorphicOrderAt_one_sub_pow_inv (ha a[i] (List.getElem_mem i.isLt)) z]
  rw [← WithTop.coe_sum]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- At any `ζ : ℂ`, the meromorphic order of `restrictedPartitionGenFun a` equals
`-(divMultiplicity a (orderOf ζ) : ℤ)`. -/
theorem meromorphicOrderAt_restrictedPartitionGenFun {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) :
    meromorphicOrderAt (restrictedPartitionGenFun a) ζ = -(divMultiplicity a (orderOf ζ) : ℤ) := by
  rw [meromorphicOrderAt_restrictedPartitionGenFun_eq_neg_card ha ζ, divMultiplicity_def]
  have hfilt :
      ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ ζ ^ a[i] = 1) =
        (Finset.univ : Finset (Fin a.length)).filter fun i ↦ orderOf ζ ∣ a[i] := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderOf_dvd_iff_pow_eq_one]
  rw [hfilt]

/-- At a primitive `m`-th root of unity `ζ : ℂ`, `restrictedPartitionGenFun a` has pole order
`divMultiplicity a m`. -/
theorem meromorphicOrderAt_restrictedPartitionGenFun_of_isPrimitiveRoot {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) :
    meromorphicOrderAt (restrictedPartitionGenFun a) ζ = -(divMultiplicity a m : ℤ) := by
  rw [meromorphicOrderAt_restrictedPartitionGenFun ha ζ, hζ.eq_orderOf]

/-- Every pole of `restrictedPartitionGenFun a` (i.e. any `z : ℂ` with negative meromorphic order)
belongs to `muFinset (listLcm a)`. -/
theorem mem_muFinset_of_meromorphicOrderAt_restrictedPartitionGenFun_lt_zero {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {z : ℂ}
    (hz : meromorphicOrderAt (restrictedPartitionGenFun a) z < 0) :
    z ∈ muFinset (listLcm a) := by
  rw [meromorphicOrderAt_restrictedPartitionGenFun_eq_neg_card ha z] at hz
  have hlt : -(#((Finset.univ : Finset (Fin a.length)).filter fun i ↦ z ^ a[i] = 1) : ℤ) < 0 :=
    WithTop.coe_lt_coe.mp (by simpa using hz)
  have hpos : 0 < #((Finset.univ : Finset (Fin a.length)).filter fun i ↦ z ^ a[i] = 1) := by
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have hpow : z ^ a[i] = 1 := (Finset.mem_filter.mp hi).2
  have hdvd : a[i] ∣ listLcm a := dvd_listLcm_of_mem (List.getElem_mem i.isLt)
  obtain ⟨q, hq⟩ := hdvd
  rw [mem_muFinset_iff (listLcm_pos ha), hq, pow_mul, hpow, one_pow]

/-! ### Regularized local factor `Φ_ζ(t)` -/

/-- Single denominator factor `(t / (1 - exp (-m * t)))` when `ζ ^ m = 1` (extended analytically
to `m⁻¹` at `t = 0` via `dslope`), and `(1 - (ζ * exp (-t)) ^ m)⁻¹` when `ζ ^ m ≠ 1`. -/
noncomputable def phiFactor (ζ : ℂ) (m : ℕ) (t : ℂ) : ℂ :=
  if ζ ^ m = 1 then (dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 t)⁻¹
  else (1 - (ζ * Complex.exp (-t)) ^ m)⁻¹

/-- Definitional formula for `phiFactor`. -/
theorem phiFactor_def (ζ : ℂ) (m : ℕ) (t : ℂ) :
    phiFactor ζ m t =
      if ζ ^ m = 1 then (dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 t)⁻¹
      else (1 - (ζ * Complex.exp (-t)) ^ m)⁻¹ :=
  rfl

private lemma deriv_one_sub_exp_neg_mul_zero (m : ℕ) :
    deriv (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 = (m : ℂ) := by
  have hd : HasDerivAt (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) (m : ℂ) 0 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ -(m : ℂ) * s) (-(m : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(m : ℂ))
    have h1 := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub h0.cexp)
    simpa using h1
  exact hd.deriv

/-- Evaluation of `phiFactor ζ m 0` when `ζ ^ m = 1`. -/
@[simp, grind =]
theorem phiFactor_zero_of_pow_eq_one {ζ : ℂ} {m : ℕ} (h : ζ ^ m = 1) :
    phiFactor ζ m 0 = (m : ℂ)⁻¹ := by
  rw [phiFactor_def, ite_eq_left h, dslope_same, deriv_one_sub_exp_neg_mul_zero]

/-- Evaluation of `phiFactor ζ m 0` when `ζ ^ m ≠ 1`. -/
@[simp, grind =]
theorem phiFactor_zero_of_pow_ne_one {ζ : ℂ} {m : ℕ} (h : ζ ^ m ≠ 1) :
    phiFactor ζ m 0 = (1 - ζ ^ m)⁻¹ := by
  simp [phiFactor_def, h]

/-- For every `m > 0`, `phiFactor ζ m 0 ≠ 0`. -/
theorem phiFactor_zero_ne_zero (ζ : ℂ) {m : ℕ} (hm : 0 < m) : phiFactor ζ m 0 ≠ 0 := by
  by_cases h : ζ ^ m = 1
  · rw [phiFactor_zero_of_pow_eq_one h]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  · rw [phiFactor_zero_of_pow_ne_one h]
    exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm h))

/-- For `t ≠ 0`, `phiFactor ζ m t` equals
`(if ζ ^ m = 1 then t else 1) * (1 - (ζ * exp (-t)) ^ m)⁻¹`. -/
theorem phiFactor_eq_of_ne_zero (ζ : ℂ) (m : ℕ) {t : ℂ} (ht : t ≠ 0) :
    phiFactor ζ m t =
      (if ζ ^ m = 1 then t else 1) * (1 - (ζ * Complex.exp (-t)) ^ m)⁻¹ := by
  rw [phiFactor_def]
  by_cases h : ζ ^ m = 1
  · rw [ite_eq_left h, ite_eq_left h, dslope_of_ne _ ht, slope_def_field]
    have h0 : (1 - Complex.exp (-(m : ℂ) * 0)) = 0 := by simp
    have hexp : (ζ * Complex.exp (-t)) ^ m = Complex.exp (-(m : ℂ) * t) := by
      rw [mul_pow, h, one_mul, ← Complex.exp_nat_mul]
      ring_nf
    rw [h0, sub_zero, sub_zero, inv_div, hexp, div_eq_mul_inv]
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

/-- Analyticity of `phiFactor ζ m` at `t = 0` for every `m > 0`. -/
theorem analyticAt_phiFactor_zero (ζ : ℂ) {m : ℕ} (hm : 0 < m) :
    AnalyticAt ℂ (phiFactor ζ m) 0 := by
  by_cases h : ζ ^ m = 1
  · have hfn : phiFactor ζ m = fun t : ℂ ↦
        (dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 t)⁻¹ :=
      funext fun t ↦ by rw [phiFactor_def, ite_eq_left h]
    rw [hfn]
    have hg : AnalyticAt ℂ (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 :=
      analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)
    have hne : dslope (fun s : ℂ ↦ 1 - Complex.exp (-(m : ℂ) * s)) 0 0 ≠ 0 := by
      rw [dslope_same, deriv_one_sub_exp_neg_mul_zero]
      exact Nat.cast_ne_zero.mpr hm.ne'
    exact (hg.dslope 0).inv hne
  · have hfn : phiFactor ζ m = fun t : ℂ ↦ (1 - (ζ * Complex.exp (-t)) ^ m)⁻¹ :=
      funext fun t ↦ by rw [phiFactor_def, ite_eq_right h]
    rw [hfn]
    have hg : AnalyticAt ℂ (fun t : ℂ ↦ 1 - (ζ * Complex.exp (-t)) ^ m) 0 :=
      analyticAt_const.sub ((analyticAt_const.mul analyticAt_id.neg.cexp).pow m)
    have hne : (1 - (ζ * Complex.exp (-0)) ^ m) ≠ 0 := by
      simpa using sub_ne_zero.mpr (Ne.symm h)
    exact hg.inv hne

/-- The holomorphic local factor `Φ_ζ(t) = t ^ s_ζ * R_a(ζ * exp (-t))` associated to `a : List ℕ`
at `ζ : ℂ`, resolved across the removable singularity at `t = 0`. -/
noncomputable def phiFun (a : List ℕ) (ζ : ℂ) (t : ℂ) : ℂ :=
  ∏ i : Fin a.length, phiFactor ζ a[i] t

/-- Definitional formula for `phiFun`. -/
theorem phiFun_def (a : List ℕ) (ζ : ℂ) (t : ℂ) :
    phiFun a ζ t = ∏ i : Fin a.length, phiFactor ζ a[i] t :=
  rfl

/-- `phiFun` on the empty list `[]` is `1`. -/
@[simp, grind =]
theorem phiFun_nil (ζ t : ℂ) : phiFun [] ζ t = 1 := by
  simp [phiFun_def]

/-- Cons formula for `phiFun`. -/
@[simp, grind =]
theorem phiFun_cons (m : ℕ) (a : List ℕ) (ζ t : ℂ) :
    phiFun (m :: a) ζ t = phiFactor ζ m t * phiFun a ζ t := by
  rw [phiFun_def, phiFun_def]
  exact Fin.prod_univ_succ (n := a.length) fun i : Fin (m :: a).length ↦ phiFactor ζ (m :: a)[i] t

/-- Multiplicativity of `phiFun` under list concatenation. -/
theorem phiFun_append (a b : List ℕ) (ζ t : ℂ) :
    phiFun (a ++ b) ζ t = phiFun a ζ t * phiFun b ζ t := by
  induction a with
  | nil => simp
  | cons m rest ih => simp [ih, mul_assoc]

/-- Power formula for `phiFun` on `List.replicate n m`. -/
theorem phiFun_replicate (n m : ℕ) (ζ t : ℂ) :
    phiFun (List.replicate n m) ζ t = phiFactor ζ m t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

/-- On any punctured point `t ≠ 0`, `phiFun a ζ t` equals
`t ^ #{i | ζ ^ a[i] = 1} * restrictedPartitionGenFun a (ζ * exp (-t))`. -/
theorem phiFun_eq_pow_mul_restrictedPartitionGenFun_of_ne_zero (a : List ℕ) (ζ : ℂ) {t : ℂ}
    (ht : t ≠ 0) :
    phiFun a ζ t =
      t ^ #((Finset.univ : Finset (Fin a.length)).filter fun i ↦ ζ ^ a[i] = 1) *
        restrictedPartitionGenFun a (ζ * Complex.exp (-t)) := by
  rw [phiFun_def, restrictedPartitionGenFun_def]
  simp_rw [fun i : Fin a.length ↦ phiFactor_eq_of_ne_zero ζ a[i] ht]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]

/-- At any `ζ : ℂ` and `t ≠ 0`,
`phiFun a ζ t = t ^ divMultiplicity a (orderOf ζ) * restrictedPartitionGenFun a (ζ * exp (-t))`. -/
theorem phiFun_eq_divMultiplicity_of_ne_zero (a : List ℕ) (ζ : ℂ) {t : ℂ} (ht : t ≠ 0) :
    phiFun a ζ t =
      t ^ divMultiplicity a (orderOf ζ) * restrictedPartitionGenFun a (ζ * Complex.exp (-t)) := by
  rw [phiFun_eq_pow_mul_restrictedPartitionGenFun_of_ne_zero a ζ ht, divMultiplicity_def]
  have hfilt :
      ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ ζ ^ a[i] = 1) =
        (Finset.univ : Finset (Fin a.length)).filter fun i ↦ orderOf ζ ∣ a[i] := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderOf_dvd_iff_pow_eq_one]
  rw [hfilt]

/-- `phiFun a ζ` is analytic at `t = 0` whenever all entries of `a` are positive. -/
theorem analyticAt_phiFun_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) :
    AnalyticAt ℂ (phiFun a ζ) 0 := by
  have hfn : phiFun a ζ = fun t : ℂ ↦ ∏ i : Fin a.length, phiFactor ζ a[i] t :=
    funext (phiFun_def a ζ)
  rw [hfn]
  exact Finset.analyticAt_fun_prod (𝕜 := ℂ) (E := ℂ) (A := ℂ) Finset.univ fun i _ ↦
    analyticAt_phiFactor_zero ζ (ha a[i] (List.getElem_mem i.isLt))

/-- Explicit product formula for `phiFun a ζ 0`:
`(∏ i with ζ ^ a[i] = 1, a[i]⁻¹) * (∏ i with ζ ^ a[i] ≠ 1, (1 - ζ ^ a[i])⁻¹)`. -/
theorem phiFun_zero_eq (a : List ℕ) (ζ : ℂ) :
    phiFun a ζ 0 =
      (∏ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] = 1),
        (a[i] : ℂ)⁻¹) *
        (∏ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i ↦ ζ ^ a[i] ≠ 1),
          (1 - ζ ^ a[i])⁻¹) := by
  rw [phiFun_def]
  have hprod :
      (∏ i : Fin a.length, phiFactor ζ a[i] 0) =
        ∏ i : Fin a.length, if ζ ^ a[i] = 1 then (a[i] : ℂ)⁻¹ else (1 - ζ ^ a[i])⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : ζ ^ a[i] = 1
    · rw [phiFactor_zero_of_pow_eq_one h, ite_eq_left h]
    · rw [phiFactor_zero_of_pow_ne_one h, ite_eq_right h]
  rw [hprod, Finset.prod_ite]

/-- `phiFun a ζ 0 ≠ 0` whenever all entries of `a` are positive. -/
theorem phiFun_zero_ne_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (ζ : ℂ) : phiFun a ζ 0 ≠ 0 := by
  rw [phiFun_zero_eq]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (ha a[i] (List.getElem_mem i.isLt)).ne')
  · exact inv_ne_zero (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.symm)

/-- For any function `f : ℂ → ℂ` analytic at `z₀`, the `r`-th Taylor coefficient
`(TauCeti.taylorSeries f z₀).coeff r` equals `(r ! : ℂ)⁻¹ * iteratedDeriv r f z₀`. -/
theorem coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (r : ℕ) :
    PowerSeries.coeff r (TauCeti.taylorSeries f z₀) =
      (r.factorial : ℂ)⁻¹ * iteratedDeriv r f z₀ := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r₀, hr₀⟩ := hp
  have hp_at : HasFPowerSeriesAt f p z₀ := ⟨r₀, hr₀⟩
  rw [hp_at.coeff_taylorSeries r]
  have hfac := hr₀.factorial_smul (1 : ℂ) r
  have hiter : iteratedFDeriv ℂ r f z₀ (fun _ ↦ (1 : ℂ)) = iteratedDeriv r f z₀ := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter, nsmul_eq_mul, show (fun _ : Fin r ↦ (1 : ℂ)) = 1 from rfl] at hfac
  have hr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [FormalMultilinearSeries.coeff, ← hfac]
  field_simp

end Papers.arxiv_2608_02085
