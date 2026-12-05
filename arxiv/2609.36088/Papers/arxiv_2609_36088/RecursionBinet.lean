module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.Defs
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Generating Function, Unreduced Recursion, and Binet Formula for $\mathrm{SU}(N)$ Verlinde Sums

This module formalizes positivity and integrality of the alcove roots $r_x$, the formal and
analytic generating function identity for $V_n(N, m)$ including uniform and absolute
convergence on closed balls and compact subsets, the unreduced linear recursion, and the Binet
formula from Jorgenson, Karlsson, and Smajlović, *Resultants, Recursive Formulas and Binet
Formulas for $\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088`, `v1`), verified under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».alcoveRoot_pos`, `isIntegral_alcoveRoot_complex`,
  `isIntegral_alcoveRoot`: positivity and integrality of $r_x$ for $x \in \mathcal{A}(m, N)$.
* `Papers.«arxiv-2609.36088».verlindePoly_eq_prod_distinctRoots`, `sum_rootMult`: factorization
  of $D_N(w)$ over distinct roots with multiplicities.
* `Papers.«arxiv-2609.36088».verlindePowerSeries`, `verlindePowerSeries_eq_formal`,
  `verlindePowerSeries_mul_denom_eq_numer`: formal power series generating function.
* `Papers.«arxiv-2609.36088».minAlcoveRoot`, `verlindeSeries_tendstoUniformlyOn_closedBall`,
  `verlindeSeries_tendstoUniformlyOn_compact`, `tsum_verlindeSum_eq`: uniform and absolute
  convergence and analytic equality inside $|\tau| < \min_x r_x / c_{N, m}$.
* `Papers.«arxiv-2609.36088».natDegree_verlindeDenomPoly`, `natDegree_verlindeNumerPoly_le`,
  `verlindeSum_unreduced_recursion`: degree bounds, rational generating function, and unreduced
  linear recursion for $V_n(N, m)$.
* `Papers.«arxiv-2609.36088».verlindeSum_eq_binet_inv`, `verlindeSum_eq_binet`: Binet formulas
  in terms of distinct roots $a$ and rescaled reciprocals $y_a = c_{N, m} / a$.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Sections 2.2–2.3 and Section 4 (`lem:vandermonde`, `prop:gf`, `eq:gf`,
  Main Theorem (ii)–(iv), `thm:recursion`, `thm:binet`, `arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Alcove roots as positive real algebraic integers -/

section AlcoveRoots

private lemma alcoveRoot_eq_one_of_le_one {m N : ℕ} (hN : N ≤ 1) (x : Fin (N - 1) → ℤ) :
    alcoveRoot m x = 1 := by
  rw [alcoveRoot_def]
  refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b hb ↦ False.elim ?_
  have hab : a < b := Finset.mem_Ioi.mp hb
  have ha1 : a.1 < b.1 := hab
  have hbN : b.1 < N := b.isLt
  omega

/-- Every alcove root $r_x$ for $x \in \mathcal{A}(m, N)$ is strictly positive. -/
theorem alcoveRoot_pos {m N : ℕ} {x : Fin (N - 1) → ℤ} (hx : x ∈ alcove m N) :
    0 < alcoveRoot m x := by
  rw [alcoveRoot_def]
  refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
  have hab : a < b := Finset.mem_Ioi.mp hb
  have hN2 : 2 ≤ N := by
    have ha1 : a.1 < b.1 := hab; have hbN : b.1 < N := b.isLt; omega
  have hm1 : 1 ≤ m := by
    obtain ⟨_, hbds⟩ := mem_alcove_iff.mp hx; have h0 := hbds ⟨0, by omega⟩; omega
  have hmono := strictMono_alcoveExtFin (by omega) hx hab
  have hba := alcoveExtFin_bounds (by omega) hm1 hx a
  have hbb := alcoveExtFin_bounds (by omega) hm1 hx b
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hpos_num : (0 : ℝ) < ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) := by
    exact_mod_cast Int.sub_pos.mpr hmono
  have hlt_m : ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : alcoveExtFin x b - alcoveExtFin x a < (m : ℤ))
  have hsin :
      0 < Real.sin (Real.pi * ((alcoveExtFin x b - alcoveExtFin x a : ℤ) : ℝ) / (m : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hpos_num) hm_pos) ?_
    rw [div_lt_iff₀ hm_pos]
    exact mul_lt_mul_of_pos_left hlt_m Real.pi_pos
  positivity

/-- Every $m$-th root of unity `circleRoot m z` for $m \ne 0$ is an algebraic integer. -/
theorem isIntegral_circleRoot {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    IsIntegral ℤ (circleRoot m z) := by
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hm) ?_
  rw [circleRoot_pow_eq_one hm z]; exact isIntegral_one

/-- Viewed in $\mathbb{C}$, every alcove root $r_x$ for $x \in \mathcal{A}(m, N)$ is integral
over $\mathbb{Z}$. -/
theorem isIntegral_alcoveRoot_complex {m N : ℕ} {x : Fin (N - 1) → ℤ} (hx : x ∈ alcove m N) :
    IsIntegral ℤ (alcoveRoot m x : ℂ) := by
  by_cases hm : m = 0
  · subst hm
    have hN1 : N ≤ 1 := by
      by_contra hN
      obtain ⟨_, hbds⟩ := mem_alcove_iff.mp hx; have h0 := hbds ⟨0, by omega⟩; omega
    rw [alcoveRoot_eq_one_of_le_one hN1, Complex.ofReal_one]; exact isIntegral_one
  · rw [alcoveRoot_eq_normSq_vandermondeProd, ← Complex.mul_conj]
    have hv : IsIntegral ℤ (vandermondeProd (alcoveTupleC m x)) := by
      rw [vandermondeProd_def]
      refine Finset.prod_induction _ (IsIntegral ℤ) (fun _ _ ha hb ↦ ha.mul hb) isIntegral_one
        fun a _ ↦ Finset.prod_induction _ (IsIntegral ℤ)
          (fun _ _ ha hb ↦ ha.mul hb) isIntegral_one fun b _ ↦ ?_
      simp only [alcoveTupleC_apply]
      exact (isIntegral_circleRoot hm _).sub (isIntegral_circleRoot hm _)
    exact hv.mul (map_isIntegral_int (starRingEnd ℂ) hv)

/-- Every alcove root $r_x$ for $x \in \mathcal{A}(m, N)$ is a real algebraic integer. -/
theorem isIntegral_alcoveRoot {m N : ℕ} {x : Fin (N - 1) → ℤ} (hx : x ∈ alcove m N) :
    IsIntegral ℤ (alcoveRoot m x) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mp (isIntegral_alcoveRoot_complex hx)

/-- Every element of `distinctRoots m N` is strictly positive. -/
theorem distinctRoots_pos (m N : ℕ) : ∀ a ∈ distinctRoots m N, 0 < a := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := mem_distinctRoots_iff.mp ha; exact alcoveRoot_pos hx

/-- A real number $a$ has positive multiplicity `rootMult m N a` iff `a ∈ distinctRoots m N`. -/
@[simp]
theorem rootMult_pos_iff {m N : ℕ} {a : ℝ} : 0 < rootMult m N a ↔ a ∈ distinctRoots m N := by
  rw [rootMult_def, Finset.card_pos, mem_distinctRoots_iff]
  simp only [Finset.Nonempty, Finset.mem_filter]

/-- The multiplicities `rootMult m N a` over `distinctRoots m N` sum to `(alcove m N).card`. -/
theorem sum_rootMult (m N : ℕ) :
    ∑ a ∈ distinctRoots m N, rootMult m N a = (alcove m N).card := by
  classical
  have hmaps : ∀ x ∈ alcove m N, alcoveRoot m x ∈ distinctRoots m N :=
    fun x hx ↦ mem_distinctRoots_iff.mpr ⟨x, hx, rfl⟩
  have hsum :
      ∑ a ∈ distinctRoots m N, rootMult m N a =
        ∑ a ∈ distinctRoots m N,
          ∑ _x ∈ (alcove m N).filter (fun x ↦ alcoveRoot m x = a), (1 : ℕ) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [rootMult_def, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1), Finset.sum_const, smul_eq_mul,
    mul_one]

/-- Grouping the linear factors of `verlindePoly m N` by distinct root values yields
$\prod_{a} (w - a)^{\mu(a)}$. -/
theorem verlindePoly_eq_prod_distinctRoots (m N : ℕ) :
    verlindePoly m N = ∏ a ∈ distinctRoots m N, (X - C a) ^ rootMult m N a := by
  classical
  rw [verlindePoly_def]
  have hmaps : ∀ x ∈ alcove m N, alcoveRoot m x ∈ distinctRoots m N :=
    fun x hx ↦ mem_distinctRoots_iff.mpr ⟨x, hx, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun x ↦ X - C (alcoveRoot m x))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [rootMult_def, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

end AlcoveRoots

/-! ### Generating function of $V_n(N, m)$ -/

section GeneratingFunction

/-- The ordinary generating function $\sum_{n \ge 0} V_n(N, m) \tau^n$ as a formal power series
over $\mathbb{R}$. -/
noncomputable def verlindePowerSeries (N m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ verlindeSum n N m

theorem verlindePowerSeries_def (N m : ℕ) :
    verlindePowerSeries N m = PowerSeries.mk fun n ↦ verlindeSum n N m := by rfl

@[simp]
theorem coeff_verlindePowerSeries (n N m : ℕ) :
    PowerSeries.coeff n (verlindePowerSeries N m) = verlindeSum n N m := by
  rw [verlindePowerSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_verlindePowerSeries (N m : ℕ) :
    PowerSeries.constantCoeff (verlindePowerSeries N m) = 2 * (alcoveCard N m : ℝ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_verlindePowerSeries]
  exact verlindeSum_zero N m

/-- Mapping coefficients of `verlindePowerSeries N m` into $\mathbb{C}$ produces the complex
generating series $\sum_{n \ge 0} (V_n(N, m) : \mathbb{C}) \tau^n$. -/
theorem verlindePowerSeries_map_ofReal (N m : ℕ) :
    (verlindePowerSeries N m).map Complex.ofRealHom =
      PowerSeries.mk fun n ↦ (verlindeSum n N m : ℂ) := by ext n; simp

/-- Constant coefficient of `verlindeDenomPoly m N`. -/
theorem verlindeDenomPoly_coeff_zero (m N : ℕ) :
    (verlindeDenomPoly m N).coeff 0 =
      (-1) ^ (alcove m N).card * ∏ x ∈ alcove m N, alcoveRoot m x := by
  rw [verlindeDenomPoly_def, coeff_zero_eq_eval_zero, eval_comp]
  simp only [eval_mul, eval_C, eval_X, mul_zero]
  rw [verlindePoly_def, eval_prod]
  have hneg : ∀ x ∈ alcove m N, (X - C (alcoveRoot m x)).eval 0 = (-1 : ℝ) * alcoveRoot m x :=
    fun x _ ↦ by simp only [eval_sub, eval_X, eval_C]; ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]

/-- The constant term of `verlindeDenomPoly m N` is nonzero. -/
theorem verlindeDenomPoly_coeff_zero_ne_zero (m N : ℕ) :
    (verlindeDenomPoly m N).coeff 0 ≠ 0 := by
  rw [verlindeDenomPoly_coeff_zero]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (ne_of_gt (Finset.prod_pos fun x hx ↦ alcoveRoot_pos hx))

/-- `verlindeDenomPoly m N` has nonzero constant coefficient in `PowerSeries ℝ`. -/
theorem constantCoeff_verlindeDenomPoly_ne_zero (m N : ℕ) :
    PowerSeries.constantCoeff (verlindeDenomPoly m N : PowerSeries ℝ) ≠ 0 := by
  rw [Polynomial.constantCoeff_coe]; exact verlindeDenomPoly_coeff_zero_ne_zero m N

/-- `verlindeDenomPoly m N` mapped to $\mathbb{C}$ has nonzero constant coefficient in
`PowerSeries ℂ`. -/
theorem constantCoeff_verlindeDenomPoly_complex_ne_zero (m N : ℕ) :
    PowerSeries.constantCoeff
      ((verlindeDenomPoly m N).map Complex.ofRealHom : PowerSeries ℂ) ≠ 0 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
  exact Complex.ofReal_ne_zero.mpr (verlindeDenomPoly_coeff_zero_ne_zero m N)

private lemma powerSeries_geom_eq_sub_inv (c r : ℝ) (hr : r ≠ 0) :
    PowerSeries.C 1 - PowerSeries.C c * PowerSeries.X *
        ((C c * X - C r : ℝ[X]) : PowerSeries ℝ)⁻¹ =
      PowerSeries.mk fun n ↦ (c / r) ^ n := by
  let L : PowerSeries ℝ := ((C c * X - C r : ℝ[X]) : PowerSeries ℝ)
  have hLc0 : PowerSeries.constantCoeff L ≠ 0 := by simp [L, neg_ne_zero.mpr hr]
  have hL : L = PowerSeries.C c * PowerSeries.X - PowerSeries.C r := by simp [L]
  have hmul_rhs : (PowerSeries.mk fun n ↦ (c / r) ^ n) * L = -PowerSeries.C r := by
    rw [hL, mul_sub, ← mul_assoc]
    ext n; cases n with
    | zero => simp
    | succ n =>
      simp only [map_sub, map_neg, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, neg_zero]
      rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hr, sub_self]
  have hmul_lhs :
      (PowerSeries.C 1 - PowerSeries.C c * PowerSeries.X * L⁻¹) * L = -PowerSeries.C r := by
    rw [sub_mul, map_one, one_mul, mul_assoc, PowerSeries.inv_mul_cancel L hLc0, mul_one, hL]
    ring
  have hres := congrArg (· * L⁻¹) (hmul_lhs.trans hmul_rhs.symm)
  simpa only [mul_assoc, PowerSeries.mul_inv_cancel L hLc0, mul_one] using hres

private lemma verlindeDenomPoly_eq_prod_linear (m N : ℕ) :
    verlindeDenomPoly m N =
      ∏ x ∈ alcove m N, (C (verlindeScale N m : ℝ) * X - C (alcoveRoot m x)) := by
  rw [verlindeDenomPoly_def, verlindePoly_def, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun x _ ↦ by simp

private lemma verlindePoly_deriv_comp_eq_sum_erase (m N : ℕ) :
    (verlindePoly m N).derivative.comp (C (verlindeScale N m : ℝ) * X) =
      ∑ x ∈ alcove m N,
        ∏ y ∈ (alcove m N).erase x, (C (verlindeScale N m : ℝ) * X - C (alcoveRoot m y)) := by
  classical
  rw [verlindePoly_def, Polynomial.derivative_prod_finset, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.derivative_X_sub_C, mul_one, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun y _ ↦ by simp

/-- Formal power series identity for the generating function $\sum_{n \ge 0} V_n(N, m) \tau^n$
in `PowerSeries ℝ`. -/
theorem verlindePowerSeries_eq_formal {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    verlindePowerSeries N m =
      2 * (PowerSeries.C (alcoveCard N m : ℝ) -
        PowerSeries.C (verlindeScale N m : ℝ) * PowerSeries.X *
          (((verlindePoly m N).derivative.comp
            (C (verlindeScale N m : ℝ) * X) : ℝ[X]) : PowerSeries ℝ) *
          (verlindeDenomPoly m N : PowerSeries ℝ)⁻¹) := by
  classical
  let c : ℝ := (verlindeScale N m : ℝ)
  let Q : PowerSeries ℝ := (verlindeDenomPoly m N : PowerSeries ℝ)
  have hQc : PowerSeries.constantCoeff Q ≠ 0 := constantCoeff_verlindeDenomPoly_ne_zero m N
  have hQ_prod :
      Q = ∏ y ∈ alcove m N, ((C c * X - C (alcoveRoot m y) : ℝ[X]) : PowerSeries ℝ) := by
    simp only [Q, verlindeDenomPoly_eq_prod_linear,
      Polynomial.coeToPowerSeries.ringHom_apply.symm, map_prod, c]
  have hsum_inv :
      (((verlindePoly m N).derivative.comp (C c * X) : ℝ[X]) : PowerSeries ℝ) * Q⁻¹ =
        ∑ x ∈ alcove m N, ((C c * X - C (alcoveRoot m x) : ℝ[X]) : PowerSeries ℝ)⁻¹ := by
    rw [verlindePoly_deriv_comp_eq_sum_erase]
    have hcoe_sum :
        ((∑ x ∈ alcove m N, ∏ y ∈ (alcove m N).erase x,
            (C c * X - C (alcoveRoot m y)) : ℝ[X]) : PowerSeries ℝ) =
          ∑ x ∈ alcove m N, ∏ y ∈ (alcove m N).erase x,
            ((C c * X - C (alcoveRoot m y) : ℝ[X]) : PowerSeries ℝ) := by
      simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_prod]
    rw [hcoe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    let Lx : PowerSeries ℝ := ((C c * X - C (alcoveRoot m x) : ℝ[X]) : PowerSeries ℝ)
    have hLxc : PowerSeries.constantCoeff Lx ≠ 0 := by
      simp [Lx, neg_ne_zero.mpr (ne_of_gt (alcoveRoot_pos hx))]
    have hfac :
        Lx * ∏ y ∈ (alcove m N).erase x,
            ((C c * X - C (alcoveRoot m y) : ℝ[X]) : PowerSeries ℝ) = Q :=
      hQ_prod ▸ Finset.mul_prod_erase (alcove m N)
        (fun y ↦ ((C c * X - C (alcoveRoot m y) : ℝ[X]) : PowerSeries ℝ)) hx
    have hstep := congrArg (fun z ↦ Lx⁻¹ * z * Q⁻¹) hfac
    rw [← mul_assoc Lx⁻¹ Lx _, PowerSeries.inv_mul_cancel Lx hLxc, one_mul, mul_assoc,
      PowerSeries.mul_inv_cancel Q hQc, mul_one] at hstep
    exact hstep
  have hser :
      verlindePowerSeries N m =
        2 * ∑ x ∈ alcove m N, PowerSeries.mk fun n ↦ (c / alcoveRoot m x) ^ n := by
    ext n
    have hC2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := rfl
    rw [coeff_verlindePowerSeries, verlindeSum_eq_sum hm, hC2, PowerSeries.coeff_C_mul, map_sum]
    simp only [PowerSeries.coeff_mk, div_eq_mul_inv, Finset.mul_sum, c]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow]; ring
  rw [hser]; congr 1
  have hterms :
      ∑ x ∈ alcove m N, PowerSeries.mk (fun n ↦ (c / alcoveRoot m x) ^ n) =
        ∑ x ∈ alcove m N, (PowerSeries.C (1 : ℝ) - PowerSeries.C c * PowerSeries.X *
          ((C c * X - C (alcoveRoot m x) : ℝ[X]) : PowerSeries ℝ)⁻¹) :=
    Finset.sum_congr rfl fun x hx ↦
      (powerSeries_geom_eq_sub_inv c (alcoveRoot m x) (ne_of_gt (alcoveRoot_pos hx))).symm
  rw [hterms, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, map_one, mul_one,
    ← map_natCast PowerSeries.C, card_alcove hm, ← Finset.mul_sum, ← hsum_inv]
  simp only [c, Q, ← mul_assoc]

/-- Cleared-denominator formal power series identity for `verlindePowerSeries N m`. -/
theorem verlindePowerSeries_mul_denom_eq_numer {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    verlindePowerSeries N m * (verlindeDenomPoly m N : PowerSeries ℝ) =
      (verlindeNumerPoly m N : PowerSeries ℝ) := by
  have hQc := constantCoeff_verlindeDenomPoly_ne_zero m N
  rw [verlindePowerSeries_eq_formal hm N, mul_assoc, sub_mul]
  simp only [mul_assoc, PowerSeries.inv_mul_cancel _ hQc, mul_one]
  rw [verlindeNumerPoly_def]
  simp only [coe_mul, coe_sub, coe_C, coe_X, mul_assoc]; rfl

/-- Formal power series identity for `verlindePowerSeries N m` mapped to $\mathbb{C}$. -/
theorem verlindePowerSeries_map_ofReal_mul_denom_eq_numer {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (verlindePowerSeries N m).map Complex.ofRealHom *
        ((verlindeDenomPoly m N).map Complex.ofRealHom : PowerSeries ℂ) =
      ((verlindeNumerPoly m N).map Complex.ofRealHom : PowerSeries ℂ) := by
  have h := congrArg (PowerSeries.map Complex.ofRealHom)
    (verlindePowerSeries_mul_denom_eq_numer hm N)
  simpa only [map_mul, Polynomial.polynomial_map_coe] using h

/-- Formal power series identity for the generating function in `PowerSeries ℂ`. -/
theorem verlindePowerSeries_map_ofReal_eq_formal {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (verlindePowerSeries N m).map Complex.ofRealHom =
      2 * (PowerSeries.C (alcoveCard N m : ℂ) -
        PowerSeries.C (verlindeScale N m : ℂ) * PowerSeries.X *
          ((((verlindePoly m N).derivative.comp
            (C (verlindeScale N m : ℝ) * X)).map Complex.ofRealHom : ℂ[X]) : PowerSeries ℂ) *
          ((verlindeDenomPoly m N).map Complex.ofRealHom : PowerSeries ℂ)⁻¹) := by
  have h := congrArg (PowerSeries.map Complex.ofRealHom) (verlindePowerSeries_eq_formal hm N)
  have hinv : ((verlindeDenomPoly m N : PowerSeries ℝ)⁻¹).map Complex.ofRealHom =
      ((verlindeDenomPoly m N).map Complex.ofRealHom : PowerSeries ℂ)⁻¹ := by
    refine (PowerSeries.eq_inv_iff_mul_eq_one
      (constantCoeff_verlindeDenomPoly_complex_ne_zero m N)).mpr ?_
    rw [Polynomial.polynomial_map_coe, ← map_mul,
      PowerSeries.inv_mul_cancel _ (constantCoeff_verlindeDenomPoly_ne_zero m N), map_one]
  simpa only [map_mul, map_sub, PowerSeries.map_C, PowerSeries.map_X, map_ofNat,
    Complex.ofRealHom_eq_coe, Complex.ofReal_natCast, Polynomial.polynomial_map_coe,
    hinv] using h

/-- The minimum alcove root $\min_{x \in \mathcal{A}(m, N)} r_x$ for $1 \le N \le m$. -/
noncomputable def minAlcoveRoot (m N : ℕ) (hN : 1 ≤ N) (hm : N ≤ m) : ℝ :=
  (alcove m N).inf' (alcove_nonempty hN hm) (alcoveRoot m)

theorem minAlcoveRoot_def (m N : ℕ) (hN : 1 ≤ N) (hm : N ≤ m) :
    minAlcoveRoot m N hN hm = (alcove m N).inf' (alcove_nonempty hN hm) (alcoveRoot m) := by rfl

theorem minAlcoveRoot_le {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) : minAlcoveRoot m N hN hm ≤ alcoveRoot m x :=
  Finset.inf'_le (alcoveRoot m) hx

/-- Positivity of $\min_{x \in \mathcal{A}(m, N)} r_x$ for $1 \le N \le m$. -/
theorem minAlcoveRoot_pos {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) :
    0 < minAlcoveRoot m N hN hm := by
  obtain ⟨x, hx, hmin⟩ := (alcove m N).exists_mem_eq_inf' (alcove_nonempty hN hm) (alcoveRoot m)
  rw [minAlcoveRoot_def, hmin]; exact alcoveRoot_pos hx

/-- Positivity of the convergence radius $\min_x r_x / c_{N, m}$ for $1 \le N \le m$. -/
theorem minAlcoveRoot_div_scale_pos {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) :
    0 < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ) :=
  div_pos (minAlcoveRoot_pos hN hm) (Nat.cast_pos.mpr (verlindeScale_pos hN (by omega)))

/-- Every Verlinde sum $V_n(N, m)$ is nonnegative. -/
theorem verlindeSum_nonneg (m N n : ℕ) : 0 ≤ verlindeSum n N m := by
  by_cases hn : n = 0
  · subst hn; rw [verlindeSum_zero]; positivity
  · rw [verlindeSum_of_ne_zero hn]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x hx ↦ inv_nonneg.mpr (pow_nonneg (le_of_lt (alcoveRoot_pos hx)) n))

/-- Upper bound $V_n(N, m) \le 2 M_N(m) (c_{N, m} / \min_x r_x)^n$. -/
theorem verlindeSum_le_geom {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) (n : ℕ) :
    verlindeSum n N m ≤
      2 * (alcoveCard N m : ℝ) *
        ((verlindeScale N m : ℝ) / minAlcoveRoot m N hN hm) ^ n := by
  have hm1 : 1 ≤ m := by omega
  have hrmin := minAlcoveRoot_pos hN hm
  rw [verlindeSum_eq_sum hm1]
  have hsum_le : ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹ ≤
      (alcoveCard N m : ℝ) * (minAlcoveRoot m N hN hm ^ n)⁻¹ := by
    have h1 := Finset.sum_le_sum fun x hx ↦ inv_anti₀ (pow_pos hrmin n)
      (pow_le_pow_left₀ (le_of_lt hrmin) (minAlcoveRoot_le hN hm hx) n)
    rwa [Finset.sum_const, nsmul_eq_mul, card_alcove hm1] at h1
  calc 2 * (verlindeScale N m : ℝ) ^ n * ∑ x ∈ alcove m N, (alcoveRoot m x ^ n)⁻¹
      ≤ 2 * (verlindeScale N m : ℝ) ^ n *
          ((alcoveCard N m : ℝ) * (minAlcoveRoot m N hN hm ^ n)⁻¹) := by gcongr
    _ = 2 * (alcoveCard N m : ℝ) *
          ((verlindeScale N m : ℝ) / minAlcoveRoot m N hN hm) ^ n := by
        rw [div_pow, div_eq_mul_inv]; ring

private lemma verlinde_weierstrass_bound {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {R : ℝ}
    (hR : R < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    let rmax := max R 0
    let ρ := (verlindeScale N m : ℝ) / minAlcoveRoot m N hN hm * rmax
    Summable (fun n : ℕ ↦ 2 * (alcoveCard N m : ℝ) * ρ ^ n) ∧
      ∀ n : ℕ, ∀ τ : ℂ, ‖τ‖ ≤ R →
        ‖(verlindeSum n N m : ℂ) * τ ^ n‖ ≤ 2 * (alcoveCard N m : ℝ) * ρ ^ n := by
  intro rmax ρ
  have hrmin := minAlcoveRoot_pos hN hm
  have hc : (0 : ℝ) < (verlindeScale N m : ℝ) :=
    Nat.cast_pos.mpr (verlindeScale_pos hN (by omega))
  have hrmax_lt : rmax < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ) :=
    max_lt hR (div_pos hrmin hc)
  have hρ_nonneg : 0 ≤ ρ :=
    mul_nonneg (div_nonneg (le_of_lt hc) (le_of_lt hrmin)) (le_max_right R 0)
  have hρ_lt : ρ < 1 := by
    calc ρ < (verlindeScale N m : ℝ) / minAlcoveRoot m N hN hm *
          (minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :=
          mul_lt_mul_of_pos_left hrmax_lt (div_pos hc hrmin)
      _ = 1 := by field_simp [ne_of_gt hc, ne_of_gt hrmin]
  refine ⟨(summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left _, fun n τ hτ ↦ ?_⟩
  have hτ_le : ‖τ‖ ≤ rmax := hτ.trans (le_max_left R 0)
  calc
    ‖(verlindeSum n N m : ℂ) * τ ^ n‖ = verlindeSum n N m * ‖τ‖ ^ n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        abs_of_nonneg (verlindeSum_nonneg m N n)]
    _ ≤ (2 * (alcoveCard N m : ℝ) *
          ((verlindeScale N m : ℝ) / minAlcoveRoot m N hN hm) ^ n) * rmax ^ n := by
      gcongr; exact verlindeSum_le_geom hN hm n
    _ = 2 * (alcoveCard N m : ℝ) * ρ ^ n := by rw [mul_assoc, ← mul_pow]

/-- Uniform convergence of the Verlinde generating series on any closed disk $|\tau| \le R$ with
$R < \min_x r_x / c_{N, m}$. -/
theorem verlindeSeries_tendstoUniformlyOn_closedBall {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m)
    {R : ℝ} (hR : R < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    TendstoUniformlyOn
      (fun k τ ↦ ∑ n ∈ Finset.range k, (verlindeSum n N m : ℂ) * τ ^ n)
      (fun τ ↦ ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n)
      Filter.atTop {τ : ℂ | ‖τ‖ ≤ R} := by
  obtain ⟨hsumm, hbd⟩ := verlinde_weierstrass_bound hN hm hR
  exact tendstoUniformlyOn_tsum_nat hsumm hbd

/-- Uniform convergence of the norm series $\sum |V_n(N, m) \tau^n|$ on any closed disk
$|\tau| \le R < \min_x r_x / c_{N, m}$. -/
theorem verlindeSeries_norm_tendstoUniformlyOn_closedBall {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m)
    {R : ℝ} (hR : R < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    TendstoUniformlyOn
      (fun k τ ↦ ∑ n ∈ Finset.range k, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
      (fun τ ↦ ∑' n : ℕ, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
      Filter.atTop {τ : ℂ | ‖τ‖ ≤ R} := by
  obtain ⟨hsumm, hbd⟩ := verlinde_weierstrass_bound hN hm hR
  refine tendstoUniformlyOn_tsum_nat hsumm fun n τ hτ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd n τ hτ

private lemma compact_subset_closedBall {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {K : Set ℂ}
    (hK : IsCompact K)
    (hKsub : K ⊆ {τ : ℂ | ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)}) :
    ∃ R : ℝ, R < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ) ∧ K ⊆ {τ : ℂ | ‖τ‖ ≤ R} := by
  by_cases hKne : K.Nonempty
  · obtain ⟨τ₀, hτ₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖τ₀‖, hKsub hτ₀, fun τ hτ ↦ hmax hτ⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨0, minAlcoveRoot_div_scale_pos hN hm, Set.empty_subset _⟩

/-- Uniform convergence of the Verlinde generating series on every compact subset $K$ of the open
disk $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem verlindeSeries_tendstoUniformlyOn_compact {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m)
    {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ {τ : ℂ | ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)}) :
    TendstoUniformlyOn
      (fun k τ ↦ ∑ n ∈ Finset.range k, (verlindeSum n N m : ℂ) * τ ^ n)
      (fun τ ↦ ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n)
      Filter.atTop K := by
  obtain ⟨R, hR, hsub⟩ := compact_subset_closedBall hN hm hK hKsub
  exact (verlindeSeries_tendstoUniformlyOn_closedBall hN hm hR).mono hsub

/-- Uniform convergence of the norm series $\sum |V_n(N, m) \tau^n|$ on every compact subset $K$
of $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem verlindeSeries_norm_tendstoUniformlyOn_compact {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m)
    {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ {τ : ℂ | ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)}) :
    TendstoUniformlyOn
      (fun k τ ↦ ∑ n ∈ Finset.range k, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
      (fun τ ↦ ∑' n : ℕ, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
      Filter.atTop K := by
  obtain ⟨R, hR, hsub⟩ := compact_subset_closedBall hN hm hK hKsub
  exact (verlindeSeries_norm_tendstoUniformlyOn_closedBall hN hm hR).mono hsub

/-- Absolute summability of the Verlinde generating series at every $\tau \in \mathbb{C}$ with
$|\tau| < \min_x r_x / c_{N, m}$. -/
theorem summable_norm_verlindeSeries_term {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    Summable (fun n : ℕ ↦ ‖(verlindeSum n N m : ℂ) * τ ^ n‖) := by
  obtain ⟨hsumm, hbd⟩ := verlinde_weierstrass_bound hN hm hτ
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbd n τ le_rfl) hsumm

private lemma norm_scale_mul_lt {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    ‖(verlindeScale N m : ℂ) * τ‖ < minAlcoveRoot m N hN hm := by
  have hc : (0 : ℝ) < (verlindeScale N m : ℝ) :=
    Nat.cast_pos.mpr (verlindeScale_pos hN (by omega))
  rw [norm_mul, Complex.norm_natCast]
  exact (mul_lt_mul_of_pos_left hτ hc).trans_eq (mul_div_cancel₀ _ (ne_of_gt hc))

/-- Non-vanishing of $D_N(c_{N, m} \tau)$ for $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem verlindePoly_aeval_ne_zero {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N) ≠ 0 := by
  have hw_lt := norm_scale_mul_lt hN hm hτ
  rw [verlindePoly_def, map_prod, Finset.prod_ne_zero_iff]
  intro x hx heq
  simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap] at heq
  have hnorm : ‖(verlindeScale N m : ℂ) * τ‖ = alcoveRoot m x := by
    rw [sub_eq_zero.mp heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (alcoveRoot_pos hx)]
  linarith [minAlcoveRoot_le hN hm hx]

/-- Analytic generating function identity inside the convergence disk
$|\tau| < \min_x r_x / c_{N, m}$. -/
theorem tsum_verlindeSum_eq {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n =
      2 * ((alcoveCard N m : ℂ) - ((verlindeScale N m : ℂ) * τ) *
        (Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N).derivative /
          Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N))) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let w : ℂ := (verlindeScale N m : ℂ) * τ
  have hw_lt : ‖w‖ < minAlcoveRoot m N hN hm := norm_scale_mul_lt hN hm hτ
  have hterm_hasSum : ∀ x ∈ alcove m N,
      HasSum (fun n : ℕ ↦ (w / (alcoveRoot m x : ℂ)) ^ n)
        (1 - w / (w - (alcoveRoot m x : ℂ))) := by
    intro x hx
    have hrx_pos := alcoveRoot_pos hx
    have hrx_ne : (alcoveRoot m x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrx_pos)
    have hnorm : ‖w / (alcoveRoot m x : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrx_pos, div_lt_one hrx_pos]
      exact lt_of_lt_of_le hw_lt (minAlcoveRoot_le hN hm hx)
    have hwr_ne : w - (alcoveRoot m x : ℂ) ≠ 0 := fun heq ↦ by
      have hnorm_eq : ‖w‖ = alcoveRoot m x := by
        rw [sub_eq_zero.mp heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrx_pos]
      linarith [minAlcoveRoot_le hN hm hx]
    have hrw_ne : (alcoveRoot m x : ℂ) - w ≠ 0 := fun h ↦ hwr_ne (by linear_combination -h)
    have halg : (1 - w / (alcoveRoot m x : ℂ))⁻¹ = 1 - w / (w - (alcoveRoot m x : ℂ)) := by
      field_simp [hrx_ne, hwr_ne, hrw_ne]; ring
    rw [← halg]; exact hasSum_geometric_of_norm_lt_one hnorm
  have hsum_hasSum := hasSum_sum hterm_hasSum
  have hrewrite :
      (fun n : ℕ ↦ (verlindeSum n N m : ℂ) * τ ^ n) =
        fun n ↦ 2 * ∑ x ∈ alcove m N, (w / (alcoveRoot m x : ℂ)) ^ n := by
    funext n; rw [verlindeSum_eq_sum hm1]; push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [w, mul_pow, div_eq_mul_inv]; ring
  have hlog :
      Polynomial.aeval w (verlindePoly m N).derivative / Polynomial.aeval w (verlindePoly m N) =
        ∑ x ∈ alcove m N, (w - (alcoveRoot m x : ℂ))⁻¹ := by
    have hae : ∀ y : Fin (N - 1) → ℤ,
        Polynomial.aeval w (X - C (alcoveRoot m y)) = w - (alcoveRoot m y : ℂ) :=
      fun _ ↦ by simp [Complex.coe_algebraMap]
    rw [verlindePoly_def, Polynomial.derivative_prod_finset, map_sum, map_prod,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Polynomial.derivative_X_sub_C, mul_one, map_prod]
    have hD_ne : ∏ y ∈ alcove m N, (w - (alcoveRoot m y : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro y hy heq
      have hnorm : ‖w‖ = alcoveRoot m y := by
        rw [sub_eq_zero.mp heq, Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_pos (alcoveRoot_pos hy)
      linarith [minAlcoveRoot_le hN hm hy]
    simp_rw [hae]
    have hfac := Finset.mul_prod_erase (alcove m N) (fun y ↦ w - (alcoveRoot m y : ℂ)) hx
    have hrest_ne : ∏ y ∈ (alcove m N).erase x, (w - (alcoveRoot m y : ℂ)) ≠ 0 := fun h ↦
      hD_ne (hfac.symm.trans (by rw [h, mul_zero]))
    rw [← hfac, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hrest_ne, one_mul]
  rw [hrewrite, hsum_hasSum.summable.tsum_mul_left, hsum_hasSum.tsum_eq,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_alcove hm1]
  simp only [div_eq_mul_inv, ← Finset.mul_sum, ← hlog]; rfl

end GeneratingFunction

/-! ### Unreduced linear recursion and Binet formula -/

section RecursionAndBinet

/-- Degree of the rescaled denominator polynomial $Q_N(\tau) = D_N(c_{N, m} \tau)$. -/
theorem natDegree_verlindeDenomPoly {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (verlindeDenomPoly m N).natDegree = alcoveCard N m := by
  rw [verlindeDenomPoly_def, Polynomial.natDegree_comp, natDegree_verlindePoly hm N]
  have hc : (verlindeScale N m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (verlindeScale_pos hN hm))
  rw [Polynomial.natDegree_C_mul_X _ hc, mul_one]

/-- The numerator polynomial $P_N(\tau)$ has degree strictly less than $M_N(m)$. -/
theorem degree_verlindeNumerPoly_lt {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (verlindeNumerPoly m N).degree < alcoveCard N m := by
  by_cases hM : alcoveCard N m = 0
  · have hdeg0 : (verlindePoly m N).natDegree = 0 := by rw [natDegree_verlindePoly hm N, hM]
    have hD1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_verlindePoly m N) hdeg0
    have hP0 : verlindeNumerPoly m N = 0 := by
      rw [verlindeNumerPoly_def, verlindeDenomPoly_def, hD1, hM]; simp
    rw [hP0, hM]; exact WithBot.bot_lt_coe 0
  · set M : ℕ := alcoveCard N m
    have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM
    let c : ℝ := (verlindeScale N m : ℝ)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (verlindeScale_pos hN hm))
    have hD_deg : (verlindePoly m N).natDegree = M := natDegree_verlindePoly hm N
    have hq_deg : (C c * X).natDegree = 1 := Polynomial.natDegree_C_mul_X c hc
    have hq_ne : (C c * X).natDegree ≠ 0 := by omega
    have hQ_deg : (verlindeDenomPoly m N).natDegree = M := natDegree_verlindeDenomPoly hN hm
    have hQ_lead : (verlindeDenomPoly m N).leadingCoeff = c ^ M := by
      rw [verlindeDenomPoly_def, Polynomial.leadingCoeff_comp hq_ne,
        (monic_verlindePoly m N).leadingCoeff, one_mul, Polynomial.leadingCoeff_C_mul_X, hD_deg]
    have hA_deg : (C (M : ℝ) * verlindeDenomPoly m N).natDegree ≤ M :=
      (Polynomial.natDegree_C_mul_le _ _).trans_eq hQ_deg
    have hDp_deg : (verlindePoly m N).derivative.natDegree ≤ M - 1 :=
      hD_deg ▸ Polynomial.natDegree_derivative_le (p := verlindePoly m N)
    have hB_deg : (C c * X * (verlindePoly m N).derivative.comp (C c * X)).natDegree ≤ M := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hq_deg, Polynomial.natDegree_comp, hq_deg, mul_one]; omega
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [verlindeNumerPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    rcases lt_or_eq_of_le hk with hk_gt | rfl
    · have hA0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg hk_gt)
      have hB0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB_deg hk_gt)
      rw [hA0, hB0, sub_self, mul_zero]
    · have hA_coeff : (C (M : ℝ) * verlindeDenomPoly m N).coeff M = (M : ℝ) * c ^ M := by
        rw [Polynomial.coeff_C_mul]; conv_lhs => rhs; rw [← hQ_deg]
        rw [Polynomial.coeff_natDegree, hQ_lead]
      have hDp_coeff : (verlindePoly m N).derivative.coeff (M - 1) = (M : ℝ) := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hM_pos]
        have hlead : (verlindePoly m N).coeff M = 1 := by
          rw [← hD_deg, Polynomial.coeff_natDegree, (monic_verlindePoly m N).leadingCoeff]
        rw [hlead, one_mul, Nat.cast_sub hM_pos, Nat.cast_one, sub_add_cancel]
      have hDp_eq_deg : (verlindePoly m N).derivative.natDegree = M - 1 :=
        le_antisymm hDp_deg (Polynomial.le_natDegree_of_ne_zero (by
          rw [hDp_coeff]; exact Nat.cast_ne_zero.mpr hM))
      have hcomp_eq_deg : ((verlindePoly m N).derivative.comp (C c * X)).natDegree = M - 1 := by
        rw [Polynomial.natDegree_comp, hq_deg, mul_one, hDp_eq_deg]
      have hcomp_coeff :
          ((verlindePoly m N).derivative.comp (C c * X)).coeff (M - 1) =
            (M : ℝ) * c ^ (M - 1) := by
        conv_lhs => rhs; rw [← hcomp_eq_deg]
        rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_comp hq_ne,
          Polynomial.leadingCoeff, hDp_eq_deg, hDp_coeff, Polynomial.leadingCoeff_C_mul_X]
      have hB_coeff :
          (C c * X * (verlindePoly m N).derivative.comp (C c * X)).coeff M = (M : ℝ) * c ^ M := by
        conv_lhs => rhs; rw [← Nat.sub_add_cancel hM_pos]
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcomp_coeff,
          mul_left_comm, ← pow_succ', Nat.sub_add_cancel hM_pos]
      rw [hA_coeff, hB_coeff, sub_self, mul_zero]

/-- The numerator polynomial $P_N(\tau)$ has `natDegree` at most $M_N(m) - 1$. -/
theorem natDegree_verlindeNumerPoly_le {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (verlindeNumerPoly m N).natDegree ≤ alcoveCard N m - 1 := by
  by_cases hP0 : verlindeNumerPoly m N = 0
  · rw [hP0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hdeg := degree_verlindeNumerPoly_lt hN hm
    rw [Polynomial.degree_eq_natDegree hP0] at hdeg
    exact Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hdeg)

/-- Rational generating function identity in `PowerSeries ℝ`:
$\sum_{n \ge 0} V_n(N, m) \tau^n = P_N(\tau) Q_N(\tau)^{-1}$. -/
theorem verlindePowerSeries_eq_numer_mul_denom_inv {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    verlindePowerSeries N m =
      (verlindeNumerPoly m N : PowerSeries ℝ) * (verlindeDenomPoly m N : PowerSeries ℝ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_verlindeDenomPoly_ne_zero m N)).mpr
    (verlindePowerSeries_mul_denom_eq_numer hm N)

/-- Rational generating function identity in `PowerSeries ℂ`. -/
theorem verlindePowerSeries_map_ofReal_eq_numer_mul_denom_inv {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (verlindePowerSeries N m).map Complex.ofRealHom =
      ((verlindeNumerPoly m N).map Complex.ofRealHom : PowerSeries ℂ) *
        ((verlindeDenomPoly m N).map Complex.ofRealHom : PowerSeries ℂ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_verlindeDenomPoly_complex_ne_zero m N)).mpr
    (verlindePowerSeries_map_ofReal_mul_denom_eq_numer hm N)

/-- Non-vanishing of $Q_N(\tau) = D_N(c_{N, m} \tau)$ for $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem verlindeDenomPoly_aeval_ne_zero {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    Polynomial.aeval τ (verlindeDenomPoly m N) ≠ 0 := by
  rw [verlindeDenomPoly_def, Polynomial.aeval_comp]
  simpa only [map_mul, aeval_C, aeval_X, Complex.coe_algebraMap,
    Complex.ofReal_natCast] using verlindePoly_aeval_ne_zero hN hm hτ

/-- Analytic rational generating function identity $\sum_{n=0}^{\infty} V_n(N, m) \tau^n =
P_N(\tau) / Q_N(\tau)$ for $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem tsum_verlindeSum_eq_div {m N : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) {τ : ℂ}
    (hτ : ‖τ‖ < minAlcoveRoot m N hN hm / (verlindeScale N m : ℝ)) :
    ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n =
      Polynomial.aeval τ (verlindeNumerPoly m N) /
        Polynomial.aeval τ (verlindeDenomPoly m N) := by
  rw [tsum_verlindeSum_eq hN hm hτ]
  have hQ := verlindeDenomPoly_aeval_ne_zero hN hm hτ
  have hD : Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N) =
      Polynomial.aeval τ (verlindeDenomPoly m N) := by
    rw [verlindeDenomPoly_def, Polynomial.aeval_comp]; simp
  have hP : Polynomial.aeval τ (verlindeNumerPoly m N) =
      2 * ((alcoveCard N m : ℂ) * Polynomial.aeval ((verlindeScale N m : ℂ) * τ)
          (verlindePoly m N) - ((verlindeScale N m : ℂ) * τ) *
          Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N).derivative) := by
    rw [verlindeNumerPoly_def]
    simp only [map_mul, map_sub, aeval_C, aeval_X, aeval_comp, Complex.coe_algebraMap,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, hD]
  rw [hP, hD]; field_simp [hQ]

/-- Unreduced linear recursion of order at most $M_N(m)$ satisfied by $(V_n(N, m))_{n \ge 0}$. -/
theorem verlindeSum_unreduced_recursion {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (min n (alcoveCard N m)),
      (verlindeDenomPoly m N).coeff k * verlindeSum (n - k) N m =
        if n ≤ alcoveCard N m then (verlindeNumerPoly m N).coeff n else 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) (verlindePowerSeries_mul_denom_eq_numer hm N)
  rw [mul_comm, PowerSeries.coeff_mul, Polynomial.coeff_coe] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ PowerSeries.coeff k (verlindeDenomPoly m N : PowerSeries ℝ) *
      PowerSeries.coeff l (verlindePowerSeries N m)) n] at hcoeff
  simp only [Polynomial.coeff_coe, coeff_verlindePowerSeries] at hcoeff
  have hIcc :
      ∑ k ∈ Finset.range (n + 1), (verlindeDenomPoly m N).coeff k * verlindeSum (n - k) N m =
        ∑ k ∈ Finset.Icc 0 (min n (alcoveCard N m)),
          (verlindeDenomPoly m N).coeff k * verlindeSum (n - k) N m := by
    rw [Nat.range_succ_eq_Icc_zero]; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun k hk hknot ↦ ?_
    rw [Finset.mem_Icc] at hk hknot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_verlindeDenomPoly hN hm]; omega), zero_mul]
  rw [← hIcc, hcoeff]; split_ifs with hn
  · rfl
  · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp (degree_verlindeNumerPoly_lt hN hm) n
      (by omega)

/-- Binet-type formula for $V_n(N, m)$ ($n \ge 1$) grouped by distinct root values $a$ with
multiplicities $\mu(a)$: $V_n(N, m) = 2 c_{N, m}^n \sum_a \mu(a) a^{-n}$. -/
theorem verlindeSum_eq_binet_inv {n : ℕ} (hn : 1 ≤ n) (N m : ℕ) :
    verlindeSum n N m =
      2 * (verlindeScale N m : ℝ) ^ n *
        ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * (a ^ n)⁻¹ := by
  classical
  rw [verlindeSum_of_ne_zero (by omega)]; congr 1
  have hmaps : ∀ x ∈ alcove m N, alcoveRoot m x ∈ distinctRoots m N :=
    fun x hx ↦ mem_distinctRoots_iff.mpr ⟨x, hx, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ (alcoveRoot m x ^ n)⁻¹)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [rootMult_def, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

/-- Binet formula for $V_n(N, m)$ ($n \ge 1$) in terms of the rescaled reciprocals
$y_a = c_{N, m} / a$: $V_n(N, m) = 2 \sum_a \mu(a) y_a^n$. -/
theorem verlindeSum_eq_binet {n : ℕ} (hn : 1 ≤ n) (N m : ℕ) :
    verlindeSum n N m =
      2 * ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * binetBase m N a ^ n := by
  rw [verlindeSum_eq_binet_inv hn N m, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [binetBase_def, div_pow, div_eq_mul_inv]; ring

end RecursionAndBinet

end Papers.arxiv_2609_36088
