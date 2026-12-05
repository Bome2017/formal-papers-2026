module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Companion Jacobi Theta Constant and Theta–Elliptic Parametrization

This module develops the real-nome Jacobi theta constants and their bridge to complete elliptic
integrals:

- The companion theta constant $\theta_2(x)$, modular inversions between $\theta_2$ and $\theta_4$,
  smoothness on $(0, \infty)$, and Jacobi's fourth-power identity
  $\theta_3(x)^4 = \theta_2(x)^4 + \theta_4(x)^4$.
- The modular parameter $m(L) = \theta_2(e^L)^4 / \theta_3(e^L)^4$, complete elliptic integrals
  $K(m), E(m)$, the combination $X(m) = E(m) - (1 - m) K(m)$, their derivatives, and Legendre's
  relation.
- Gauss's theta–elliptic identity $\theta_3(e^L)^2 = (2 / \pi) K(m(L))$ and period ratio
  $e^L = K(1 - m(L)) / K(m(L))$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology
open scoped NNReal

/-! ### 1. Companion Theta Constant $\theta_2$, Modular Inversions, and 4th-Power Identity -/

/-- The real-nome companion Jacobi theta constant
$\theta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n + 1/2)^2 x}$. -/
noncomputable def jacobiTheta2 (x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)

/-- Definitional series expansion of `jacobiTheta2`. -/
theorem jacobiTheta2_def (x : ℝ) :
    jacobiTheta2 x = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := by rfl

/-- The series defining `jacobiTheta2` is summable for every $x > 0$. -/
theorem summable_jacobiTheta2_term {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    (Real.summable_exp_neg_pi_mul_sq_int (by positivity : 0 < x / 4))
  refine Real.exp_le_exp.mpr ?_
  have hquad : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
    have hprod : (0 : ℤ) ≤ (3 * n + 1) * (n + 1) := by
      rcases le_or_gt 0 n with hn | hn
      · positivity
      · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn2
        · norm_num
        · nlinarith
    have hprodR : (0 : ℝ) ≤ (3 * (n : ℝ) + 1) * ((n : ℝ) + 1) := by exact_mod_cast hprod
    nlinarith
  nlinarith [mul_pos Real.pi_pos hx]

/-- `jacobiTheta2` is strictly positive on $(0, \infty)$. -/
theorem jacobiTheta2_pos {x : ℝ} (hx : 0 < x) : 0 < jacobiTheta2 x := by
  rw [jacobiTheta2_def]
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((summable_jacobiTheta2_term hx).le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le)

/-- Modular inversion relating $\theta_4(1/x)$ and $\theta_2(x)$ for $x > 0$. -/
theorem jacobiTheta4_inv {x : ℝ} (hx : 0 < x) :
    Real.jacobiTheta₄ (1 / x) = Real.sqrt x * jacobiTheta2 x := by
  have hc : (Real.jacobiTheta₄ (1 / x) : ℂ) =
      ↑((∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (1 / x))) /
        Real.sqrt (1 / x)) := by
    have hc0 := Real.ofReal_jacobiTheta₄ (1 / x)
    rw [TauCeti.jacobiTheta_one_add_I_mul] at hc0
    exact hc0
  have hr : Real.jacobiTheta₄ (1 / x) =
      (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (1 / x))) /
        Real.sqrt (1 / x) := Complex.ofReal_injective hc
  have hsum :
      (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (1 / x))) = jacobiTheta2 x := by
    rw [jacobiTheta2_def, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 1; field_simp; ring
  rw [hr, hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr hx).ne']

/-- Modular inversion relating $\theta_2(1/x)$ and $\theta_4(x)$ for $x > 0$. -/
theorem jacobiTheta2_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta2 (1 / x) = Real.sqrt x * Real.jacobiTheta₄ x := by
  have h := jacobiTheta4_inv (one_div_pos.mpr hx)
  rw [one_div_one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
  field_simp [(Real.sqrt_pos.mpr hx).ne'] at h ⊢
  linarith

/-- `Real.jacobiTheta₄` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_jacobiTheta4 : ContDiffOn ℝ ⊤ Real.jacobiTheta₄ (Set.Ioi 0) := by
  have h4 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 4 * x) (Set.Ioi 0) := contDiffOn_const.mul contDiffOn_id
  have h2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 * Real.jacobiTheta₃ (4 * x) - Real.jacobiTheta₃ x)
      (Set.Ioi 0) :=
    (contDiffOn_const.mul
      (Real.contDiffOn_jacobiTheta₃.comp h4 fun _ hx ↦ mul_pos (by norm_num) hx)).sub
      Real.contDiffOn_jacobiTheta₃
  exact h2.congr fun x hx ↦ by linarith [Real.jacobiTheta₃_add_jacobiTheta₄ hx]

/-- `jacobiTheta2` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_jacobiTheta2 : ContDiffOn ℝ ⊤ jacobiTheta2 (Set.Ioi 0) := by
  have hinv : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 1 / x) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun _ hx ↦ hx.ne'
  have hsqrt : ContDiffOn ℝ ⊤ Real.sqrt (Set.Ioi 0) := fun _ hx ↦
    (Real.contDiffAt_sqrt hx.ne').contDiffWithinAt
  have hq : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ Real.jacobiTheta₄ (1 / x) / Real.sqrt x) (Set.Ioi 0) :=
    (contDiffOn_jacobiTheta4.comp hinv fun _ hx ↦ one_div_pos.mpr hx).div hsqrt
      fun _ hx ↦ (Real.sqrt_pos.mpr hx).ne'
  exact hq.congr fun x hx ↦ by
    rw [jacobiTheta4_inv hx, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hx).ne']

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (u, v) => (u + v, u - v)
    | .inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | .inl (u, v) => by
      have hmod : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
    | .inr (u, v) => by
      have hmod : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv
    | (m, n) => by
      by_cases hmod : (m + n) % 2 = 0
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]; omega
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]; omega

private lemma tsum_int_prod_parity {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q))) +
        ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) := by
  have hcomp : Summable (F ∘ intProdParityEquiv) := (Equiv.summable_iff _).mpr hF
  rw [← intProdParityEquiv.tsum_eq F]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

private lemma summable_norm_theta3 {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ ‖Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ :=
  (Real.summable_exp_neg_pi_mul_sq_int hx).congr fun _ ↦
    (Real.norm_of_nonneg (Real.exp_pos _).le).symm

private lemma summable_norm_theta4 {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ ‖(-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ :=
  (Real.summable_exp_neg_pi_mul_sq_int hx).congr fun n ↦ by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma summable_norm_theta2 {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ ‖Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)‖ :=
  (summable_jacobiTheta2_term hx).congr fun _ ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm

/-- Quadratic theta difference identity $\theta_3(x)^2 - \theta_4(x)^2 = 2\theta_2(2x)^2$. -/
theorem jacobiTheta3_sq_sub_jacobiTheta4_sq {x : ℝ} (hx : 0 < x) :
    Real.jacobiTheta₃ x ^ 2 - Real.jacobiTheta₄ x ^ 2 = 2 * jacobiTheta2 (2 * x) ^ 2 := by
  have h3 := summable_norm_theta3 hx
  have h4 := summable_norm_theta4 hx
  have h2 := summable_norm_theta2 (mul_pos two_pos hx)
  have h3p := summable_mul_of_summable_norm h3 h3
  have h4p := summable_mul_of_summable_norm h4 h4
  let F : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x) -
      ((-1 : ℝ) ^ p.1 * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x)) *
        ((-1 : ℝ) ^ p.2 * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x))
  have hlhs : Real.jacobiTheta₃ x ^ 2 - Real.jacobiTheta₄ x ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, sq, Real.jacobiTheta₃_def, Real.jacobiTheta₄_def,
      tsum_mul_tsum_of_summable_norm h3 h3, tsum_mul_tsum_of_summable_norm h4 h4,
      ← h3p.tsum_sub h4p]
  have heven : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q)) = 0 := by
    rw [← tsum_zero]; refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hpow : (-1 : ℝ) ^ (u + v) * (-1 : ℝ) ^ (u - v) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show u + v + (u - v) = 2 * u by ring,
        zpow_mul]; norm_num
    linear_combination -(Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * x) *
      Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x)) * hpow
  have hodd : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = 2 * jacobiTheta2 (2 * x) ^ 2 := by
    rw [sq, jacobiTheta2_def, tsum_mul_tsum_of_summable_norm h2 h2, ← tsum_mul_left]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hpow : (-1 : ℝ) ^ (u + v + 1) * (-1 : ℝ) ^ (u - v) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show u + v + 1 + (u - v) = 2 * u + 1 by ring,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
    have hexp :
        Real.exp (-Real.pi * ((u + v + 1 : ℤ) : ℝ) ^ 2 * x) *
            Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x) =
          Real.exp (-Real.pi * ((u : ℝ) + 1 / 2) ^ 2 * (2 * x)) *
            Real.exp (-Real.pi * ((v : ℝ) + 1 / 2) ^ 2 * (2 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [← hexp]
    linear_combination -(Real.exp (-Real.pi * ((u + v + 1 : ℤ) : ℝ) ^ 2 * x) *
      Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x)) * hpow
  rw [hlhs, tsum_int_prod_parity (h3p.sub h4p), heven, hodd, zero_add]

/-- Duplication identity $\theta_2(x)^2 = 2\theta_2(2x)\theta_3(2x)$. -/
theorem jacobiTheta2_sq_eq {x : ℝ} (hx : 0 < x) :
    jacobiTheta2 x ^ 2 = 2 * jacobiTheta2 (2 * x) * Real.jacobiTheta₃ (2 * x) := by
  have h2x : 0 < 2 * x := mul_pos two_pos hx
  have h2 := summable_norm_theta2 hx
  have h2d := summable_norm_theta2 h2x
  have h3d := summable_norm_theta3 h2x
  let G : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-Real.pi * ((p.1 : ℝ) + 1 / 2) ^ 2 * x) *
      Real.exp (-Real.pi * ((p.2 : ℝ) + 1 / 2) ^ 2 * x)
  have hlhs : jacobiTheta2 x ^ 2 = ∑' p : ℤ × ℤ, G p := by
    rw [sq, jacobiTheta2_def, tsum_mul_tsum_of_summable_norm h2 h2]
  have heven : ∑' q : ℤ × ℤ, G (intProdParityEquiv (.inl q)) =
      jacobiTheta2 (2 * x) * Real.jacobiTheta₃ (2 * x) := by
    rw [jacobiTheta2_def, Real.jacobiTheta₃_def, tsum_mul_tsum_of_summable_norm h2d h3d]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [G, intProdParityEquiv, Equiv.coe_fn_mk]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hodd : ∑' q : ℤ × ℤ, G (intProdParityEquiv (.inr q)) =
      jacobiTheta2 (2 * x) * Real.jacobiTheta₃ (2 * x) := by
    rw [jacobiTheta2_def, Real.jacobiTheta₃_def, tsum_mul_tsum_of_summable_norm h2d h3d]
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.2, q.1 + 1)
        invFun := fun q ↦ (q.2 - 1, q.1)
        left_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, and_true]; omega
        right_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, true_and]; omega }
    conv_rhs => rw [← e.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [G, intProdParityEquiv, e, Equiv.coe_fn_mk]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h2 h2), heven, hodd]; ring

/-- **Jacobi's fourth-power identity**: $\theta_3(x)^4 = \theta_2(x)^4 + \theta_4(x)^4$ for
$x > 0$. -/
theorem jacobiTheta3_pow_four_eq {x : ℝ} (hx : 0 < x) :
    Real.jacobiTheta₃ x ^ 4 = jacobiTheta2 x ^ 4 + Real.jacobiTheta₄ x ^ 4 := by
  have h1 := jacobiTheta3_sq_sub_jacobiTheta4_sq hx
  have h2 := Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hx
  have h3 := jacobiTheta2_sq_eq hx
  have h4 : Real.jacobiTheta₃ x ^ 4 - Real.jacobiTheta₄ x ^ 4 =
      (Real.jacobiTheta₃ x ^ 2 - Real.jacobiTheta₄ x ^ 2) *
        (Real.jacobiTheta₃ x ^ 2 + Real.jacobiTheta₄ x ^ 2) := by ring
  rw [h1, show Real.jacobiTheta₃ x ^ 2 + Real.jacobiTheta₄ x ^ 2 =
    2 * Real.jacobiTheta₃ (2 * x) ^ 2 by linarith] at h4
  have h5 : jacobiTheta2 x ^ 4 = (jacobiTheta2 x ^ 2) ^ 2 := by ring
  rw [h5, h3]; linarith

/-! ### 2. Modular Parameter and Complete Elliptic Integrals -/

/-- The modular parameter $m(L) = \theta_2(e^L)^4 / \theta_3(e^L)^4$. -/
noncomputable def modularParam (L : ℝ) : ℝ :=
  (jacobiTheta2 (Real.exp L) / Real.jacobiTheta₃ (Real.exp L)) ^ 4

/-- Definitional expansion of `modularParam`. -/
theorem modularParam_def (L : ℝ) :
    modularParam L = (jacobiTheta2 (Real.exp L) / Real.jacobiTheta₃ (Real.exp L)) ^ 4 := by rfl

/-- Complementary modular parameter $1 - m(L) = \theta_4(e^L)^4 / \theta_3(e^L)^4$. -/
theorem one_sub_modularParam (L : ℝ) :
    1 - modularParam L = (Real.jacobiTheta₄ (Real.exp L) / Real.jacobiTheta₃ (Real.exp L)) ^ 4 := by
  have hx := Real.exp_pos L
  rw [modularParam_def, div_pow, div_pow]
  field_simp [(Real.jacobiTheta₃_pos hx).ne']
  linarith [jacobiTheta3_pow_four_eq hx]

/-- For every real $L$, $m(L) \in (0, 1)$. -/
theorem modularParam_mem_Ioo (L : ℝ) : modularParam L ∈ Set.Ioo 0 1 := by
  have hx := Real.exp_pos L
  refine ⟨by rw [modularParam_def]; exact pow_pos (div_pos (jacobiTheta2_pos hx)
      (Real.jacobiTheta₃_pos hx)) 4, ?_⟩
  have hpos : 0 < 1 - modularParam L := by
    rw [one_sub_modularParam]
    exact pow_pos (div_pos (Real.jacobiTheta₄_pos hx) (Real.jacobiTheta₃_pos hx)) 4
  linarith

/-- Reflection symmetry $m(-L) = 1 - m(L)$. -/
theorem modularParam_neg (L : ℝ) : modularParam (-L) = 1 - modularParam L := by
  have hx := Real.exp_pos L
  rw [modularParam_def, one_sub_modularParam, Real.exp_neg, ← one_div,
    jacobiTheta2_inv hx, Real.jacobiTheta₃_inv hx,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hx).ne']

/-- At $L = 0$, the modular parameter equals $1/2$. -/
theorem modularParam_zero : modularParam 0 = 1 / 2 := by
  have h := modularParam_neg 0; rw [neg_zero] at h; linarith

/-- `modularParam` is smooth on $\mathbb{R}$. -/
theorem contDiff_modularParam : ContDiff ℝ ⊤ modularParam := by
  rw [show modularParam = fun L ↦ (jacobiTheta2 (Real.exp L) / Real.jacobiTheta₃ (Real.exp L)) ^ 4
    from funext modularParam_def]
  exact ((contDiffOn_jacobiTheta2.comp_contDiff Real.contDiff_exp Real.exp_pos).div
    (Real.contDiffOn_jacobiTheta₃.comp_contDiff Real.contDiff_exp Real.exp_pos)
    fun L ↦ (Real.jacobiTheta₃_pos (Real.exp_pos L)).ne').pow 4

/-- Complete elliptic integral of the first kind parametrized by $m = k^2$:
$K(m) = \mathrm{legendreK}(\sqrt{m})$. -/
noncomputable def ellipticK (m : ℝ) : ℝ := TauCeti.Real.legendreK (Real.sqrt m)

/-- Definitional expansion of `ellipticK`. -/
theorem ellipticK_def (m : ℝ) : ellipticK m = TauCeti.Real.legendreK (Real.sqrt m) := by rfl

/-- Complete elliptic integral of the second kind parametrized by $m = k^2$:
$E(m) = \mathrm{legendreEc}(\sqrt{m})$. -/
noncomputable def ellipticE (m : ℝ) : ℝ := TauCeti.Real.legendreEc (Real.sqrt m)

/-- Definitional expansion of `ellipticE`. -/
theorem ellipticE_def (m : ℝ) : ellipticE m = TauCeti.Real.legendreEc (Real.sqrt m) := by rfl

/-- Auxiliary elliptic combination $X(m) = E(m) - (1 - m) K(m)$. -/
noncomputable def ellipticX (m : ℝ) : ℝ := ellipticE m - (1 - m) * ellipticK m

/-- Definitional expansion of `ellipticX`. -/
theorem ellipticX_def (m : ℝ) : ellipticX m = ellipticE m - (1 - m) * ellipticK m := by rfl

/-- `ellipticK` is strictly positive on $(0, 1)$. -/
theorem ellipticK_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) : 0 < ellipticK m := by
  rw [ellipticK_def]
  exact TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt hm.1.le]; exact hm.2)

/-- `ellipticE` is strictly positive everywhere. -/
theorem ellipticE_pos (m : ℝ) : 0 < ellipticE m := TauCeti.Real.legendreEc_pos (Real.sqrt m)

private lemma contDiffOn_sqrt_Ioo : ContDiffOn ℝ ⊤ Real.sqrt (Set.Ioo 0 1) :=
  fun _ hm ↦ (Real.contDiffAt_sqrt hm.1.ne').contDiffWithinAt

private lemma sqrt_mapsTo_Ioo : Set.MapsTo Real.sqrt (Set.Ioo 0 1) (Set.Ioo (-1) 1) :=
  fun m hm ↦ ⟨by linarith [Real.sqrt_pos.mpr hm.1],
    (Real.sqrt_lt_sqrt hm.1.le hm.2).trans_eq Real.sqrt_one⟩

/-- `ellipticK` is real-analytic (and hence smooth) on $(0, 1)$. -/
theorem contDiffOn_ellipticK : ContDiffOn ℝ ⊤ ellipticK (Set.Ioo 0 1) := by
  have hK : ContDiffOn ℝ ⊤ TauCeti.Real.legendreK (Set.Ioo (-1) 1) :=
    TauCeti.Real.analyticOnNhd_legendreK.contDiffOn isOpen_Ioo.uniqueDiffOn
  rw [show ellipticK = fun m ↦ TauCeti.Real.legendreK (Real.sqrt m) from funext ellipticK_def]
  exact hK.comp contDiffOn_sqrt_Ioo sqrt_mapsTo_Ioo

/-- `ellipticE` is real-analytic (and hence smooth) on $(0, 1)$. -/
theorem contDiffOn_ellipticE : ContDiffOn ℝ ⊤ ellipticE (Set.Ioo 0 1) := by
  have hE : ContDiffOn ℝ ⊤ TauCeti.Real.legendreEc (Set.Ioo (-1) 1) :=
    TauCeti.Real.analyticOnNhd_legendreEc.contDiffOn isOpen_Ioo.uniqueDiffOn
  rw [show ellipticE = fun m ↦ TauCeti.Real.legendreEc (Real.sqrt m) from funext ellipticE_def]
  exact hE.comp contDiffOn_sqrt_Ioo sqrt_mapsTo_Ioo

/-- `ellipticX` is real-analytic (and hence smooth) on $(0, 1)$. -/
theorem contDiffOn_ellipticX : ContDiffOn ℝ ⊤ ellipticX (Set.Ioo 0 1) := by
  rw [show ellipticX = fun m ↦ ellipticE m - (1 - m) * ellipticK m from funext ellipticX_def]
  exact contDiffOn_ellipticE.sub ((contDiffOn_const.sub contDiffOn_id).mul contDiffOn_ellipticK)

/-- Derivative of `ellipticK` on $(0, 1)$: $K'(m) = X(m) / (2 m (1 - m))$. -/
theorem hasDerivAt_ellipticK {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    HasDerivAt ellipticK (ellipticX m / (2 * m * (1 - m))) m := by
  have hk2 : Real.sqrt m ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  have hcomp := (TauCeti.Real.hasDerivAt_legendreK hk2).comp m (Real.hasDerivAt_sqrt hm.1.ne')
  refine hcomp.congr_deriv ?_
  rw [ellipticX_def, ellipticE_def, ellipticK_def, Real.sq_sqrt hm.1.le]
  field_simp [(Real.sqrt_pos.mpr hm.1).ne', sub_ne_zero.mpr hm.2.ne', hm.1.ne']
  rw [Real.sq_sqrt hm.1.le]; ring

/-- Derivative of `ellipticE` on $(0, 1)$: $E'(m) = (E(m) - K(m)) / (2 m)$. -/
theorem hasDerivAt_ellipticE {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    HasDerivAt ellipticE ((ellipticE m - ellipticK m) / (2 * m)) m := by
  have hk2 : Real.sqrt m ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  have hcomp := (TauCeti.Real.hasDerivAt_legendreEc hk2).comp m (Real.hasDerivAt_sqrt hm.1.ne')
  refine hcomp.congr_deriv ?_
  rw [ellipticE_def, ellipticK_def]
  field_simp [(Real.sqrt_pos.mpr hm.1).ne', hm.1.ne']
  rw [Real.sq_sqrt hm.1.le]

/-- Derivative of `ellipticX` on $(0, 1)$: $X'(m) = K(m) / 2$. -/
theorem hasDerivAt_ellipticX {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    HasDerivAt ellipticX (ellipticK m / 2) m := by
  rw [show ellipticX = fun u ↦ ellipticE u - (1 - u) * ellipticK u from funext ellipticX_def]
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) m :=
    ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring)
  refine ((hasDerivAt_ellipticE hm).fun_sub (hsub.fun_mul (hasDerivAt_ellipticK hm))).congr_deriv ?_
  rw [ellipticX_def]
  field_simp [hm.1.ne', sub_ne_zero.mpr hm.2.ne']; ring

/-- Derivative of $u \mapsto K(1 - u)$ on $(0, 1)$. -/
theorem hasDerivAt_ellipticK_one_sub {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    HasDerivAt (fun u ↦ ellipticK (1 - u)) (-ellipticX (1 - m) / (2 * (1 - m) * m)) m := by
  have hmc : 1 - m ∈ Set.Ioo 0 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) m :=
    ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring)
  exact ((hasDerivAt_ellipticK hmc).comp m h1).congr_deriv (by rw [sub_sub_cancel]; ring)

/-- `ellipticX` vanishes at $m = 0$. -/
theorem ellipticX_zero : ellipticX 0 = 0 := by
  rw [ellipticX_def, ellipticE_def, ellipticK_def, Real.sqrt_zero,
    TauCeti.Real.legendreEc_zero, TauCeti.Real.legendreK_zero]; ring

private lemma continuousOn_ellipticK_Ico : ContinuousOn ellipticK (Set.Ico 0 1) :=
  TauCeti.Real.continuousOn_legendreK.comp Real.continuous_sqrt.continuousOn
    fun u hu ↦ by change Real.sqrt u ^ 2 < 1; rw [Real.sq_sqrt hu.1]; exact hu.2

private lemma continuousOn_ellipticX_Ico : ContinuousOn ellipticX (Set.Ico 0 1) := by
  rw [show ellipticX = fun u ↦ ellipticE u - (1 - u) * ellipticK u from funext ellipticX_def]
  exact (TauCeti.Real.continuous_legendreEc.comp Real.continuous_sqrt).continuousOn.sub
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_ellipticK_Ico)

/-- `ellipticX` is strictly positive on $(0, 1)$. -/
theorem ellipticX_pos {m : ℝ} (hm : m ∈ Set.Ioo 0 1) : 0 < ellipticX m := by
  have hmono : StrictMonoOn ellipticX (Set.Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) continuousOn_ellipticX_Ico fun u hu ↦ by
      rw [interior_Ico] at hu; rw [(hasDerivAt_ellipticX hu).deriv]
      exact half_pos (ellipticK_pos hu)
  rw [← ellipticX_zero]; exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hm.1.le, hm.2⟩ hm.1

/-- Strict inequality $2 X(m) < m K(m)$ for all $m \in (0, 1)$. -/
theorem two_mul_ellipticX_lt {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    2 * ellipticX m < m * ellipticK m := by
  let g : ℝ → ℝ := fun u ↦ u * ellipticK u - 2 * ellipticX u
  have hg_cont : ContinuousOn g (Set.Ico 0 1) :=
    (continuousOn_id.mul continuousOn_ellipticK_Ico).sub
      (continuousOn_const.mul continuousOn_ellipticX_Ico)
  have hg_mono : StrictMonoOn g (Set.Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont fun u hu ↦ by
      rw [interior_Ico] at hu
      have hd : HasDerivAt g (ellipticX u / (2 * (1 - u))) u := by
        refine (((hasDerivAt_id' u).fun_mul (hasDerivAt_ellipticK hu)).fun_sub
          ((hasDerivAt_ellipticX hu).const_mul 2)).congr_deriv ?_
        field_simp [hu.1.ne', sub_ne_zero.mpr hu.2.ne']; ring
      rw [hd.deriv]; exact div_pos (ellipticX_pos hu) (by linarith [hu.2])
  have hlt : g 0 < g m := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hm.1.le, hm.2⟩ hm.1
  simp only [g, zero_mul, ellipticX_zero, mul_zero, sub_self] at hlt; linarith

/-- Legendre's relation in terms of `ellipticK` and `ellipticX`:
$X(m) K(1 - m) + X(1 - m) K(m) = \pi / 2$ for $m \in (0, 1)$. -/
theorem elliptic_legendre_X {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ellipticX m * ellipticK (1 - m) + ellipticX (1 - m) * ellipticK m = Real.pi / 2 := by
  have hk1 : Real.sqrt m < 1 := (Real.sqrt_lt_sqrt hm.1.le hm.2).trans_eq Real.sqrt_one
  have hleg := TauCeti.Real.legendre_relation (Real.sqrt_pos.mpr hm.1) hk1
  rw [Real.sq_sqrt hm.1.le] at hleg
  rw [ellipticX_def, ellipticX_def, ellipticE_def, ellipticE_def, ellipticK_def, ellipticK_def]
  linarith

/-! ### 3. Theta–Elliptic Bridge -/

/-- Gauss's theta–elliptic relation $\theta_3(e^L)^2 = (2 / \pi) K(m(L))$. -/
theorem jacobiTheta3_sq_eq_ellipticK (L : ℝ) :
    Real.jacobiTheta₃ (Real.exp L) ^ 2 = (2 / Real.pi) * ellipticK (modularParam L) := by
  have hx := Real.exp_pos L
  have hm := modularParam_mem_Ioo L
  have h3pos := Real.jacobiTheta₃_pos hx
  have hk2 : Real.sqrt (modularParam L) ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  have hK := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk2
  rw [Real.sq_sqrt hm.1.le] at hK
  have hsqrt : Real.sqrt (1 - modularParam L) =
      Real.jacobiTheta₄ (Real.exp L) ^ 2 / Real.jacobiTheta₃ (Real.exp L) ^ 2 := by
    rw [one_sub_modularParam, div_pow,
      show Real.jacobiTheta₄ (Real.exp L) ^ 4 / Real.jacobiTheta₃ (Real.exp L) ^ 4 =
        (Real.jacobiTheta₄ (Real.exp L) ^ 2 / Real.jacobiTheta₃ (Real.exp L) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hscale :
      (Real.jacobiTheta₃ (Real.exp L) ^ 2).toNNReal *
          NNReal.agm 1 (Real.sqrt (1 - modularParam L)).toNNReal = 1 := by
    rw [← NNReal.agm_mul_distrib, mul_one]
    have hmul : (Real.jacobiTheta₃ (Real.exp L) ^ 2).toNNReal *
          (Real.sqrt (1 - modularParam L)).toNNReal =
        (Real.jacobiTheta₄ (Real.exp L) ^ 2).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ (sq_nonneg _), hsqrt]
      field_simp [h3pos.ne']
    rw [hmul, Real.agm_jacobiTheta₃_sq_jacobiTheta₄_sq hx]
  have hscaleR : Real.jacobiTheta₃ (Real.exp L) ^ 2 *
      (NNReal.agm 1 (Real.sqrt (1 - modularParam L)).toNNReal : ℝ) = 1 := by
    simpa [Real.coe_toNNReal _ (sq_nonneg _)] using congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hscale
  have hagm_ne : (NNReal.agm 1 (Real.sqrt (1 - modularParam L)).toNNReal : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hscaleR; norm_num at hscaleR
  rw [ellipticK_def, hK]
  field_simp [Real.pi_ne_zero, hagm_ne]; linarith

/-- Classical period-ratio identity $e^L = K(1 - m(L)) / K(m(L))$. -/
theorem exp_eq_ellipticK_ratio (L : ℝ) :
    Real.exp L = ellipticK (1 - modularParam L) / ellipticK (modularParam L) := by
  have hx := Real.exp_pos L
  have h1 := jacobiTheta3_sq_eq_ellipticK L
  have h2 := jacobiTheta3_sq_eq_ellipticK (-L)
  rw [modularParam_neg, Real.exp_neg, ← one_div, Real.jacobiTheta₃_inv hx, mul_pow,
    Real.sq_sqrt hx.le, h1] at h2
  field_simp [(ellipticK_pos (modularParam_mem_Ioo L)).ne', Real.pi_ne_zero] at h2 ⊢; linarith

end Papers.arxiv_2608_19160
