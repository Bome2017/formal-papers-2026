module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.MellinBarnes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mellin--Barnes Sklyanin--Whittaker Integrals and Wronskian Formulas (Types $B_n$, $C_n$, $D_n$)

This module formalizes Section 3.2 of Taro Kimura, "Determinantal formulas for Sklyanin--Whittaker
integrals" (`arXiv:2603.12438v1`), establishing the single-variable Cauchy contour-integral and
bilateral residue-series evaluation, its macroscopic circle-integral identity and hypergeometric
expansion via `Hypergeometric.generalized` (Proposition 3.3), and the multi-variable contour
integral and Wronskian determinant formulas via `Hypergeometric.eulerThetaOp` for classical types
$B_n$, $C_n$, and $D_n$ (Theorem 3.4), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12438.psiSingleBCDIntegrand`,
  `Papers.arxiv_2603_12438.psiSingleBCD`, `Papers.arxiv_2603_12438.psiSingleBCD_eq_tsum`,
  `Papers.arxiv_2603_12438.psiSingleBCD_partialSum_eq_circleIntegral`,
  `Papers.arxiv_2603_12438.psiSingleBCD_eq_hypergeom`: single-variable bilateral Mellin--Barnes
  contour integral $\psi^\pm_\alpha(z)$, its Cauchy residue series, macroscopic circle integral,
  and ${}_{r+s} F_{r+s-1}$ hypergeometric representation (Proposition 3.3).
* `Papers.arxiv_2603_12438.psiTypeBCD`, `Papers.arxiv_2603_12438.rootGammaInvBCD`,
  `Papers.arxiv_2603_12438.sinRootProdPos`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCDIntegrand`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCD`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCD_eq_tsum`: normalized single-variable basis
  functions, reciprocal Gamma root products, positive-root sine products, and multi-variable
  Mellin--Barnes SW contour integral $\Psi_{G,I}(z)$ and residue series.
* `Papers.arxiv_2603_12438.mellinBarnesSWBCD_B_eq_wronskian`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCD_C_eq_wronskian`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCD_D_eq_wronskian`,
  `Papers.arxiv_2603_12438.mellinBarnesSWBCD_B_eq_wronskian_nonvacuity`: Wronskian determinant
  formulas for types $B_n$, $C_n$, and $D_n$ (Theorem 3.4) and $n = 2$ non-vacuity witness.

## Source correspondence

* `draft.v1.tex` (`arXiv:2603.12438v1`):
  * Eqs. (3.4b), (3.15), (3.16), (3.19), (3.20), (3.21): `psiSingleBCDIntegrand`,
    `psiSingleBCD`, `psiSingleBCD_eq_tsum`, `psiSingleBCD_eq_hypergeom`, `psiTypeBCD`,
    `mellinBarnesSWBCDIntegrand`, `mellinBarnesSWBCD`, `mellinBarnesSWBCD_eq_tsum`.
  * Eq. (3.22) (Theorem 3.4): `mellinBarnesSWBCD_B_eq_wronskian`,
    `mellinBarnesSWBCD_C_eq_wronskian`, `mellinBarnesSWBCD_D_eq_wronskian`.
-/

public section

namespace Papers.arxiv_2603_12438

open Finset Filter Matrix Polynomial Topology
open scoped Polynomial

/-! ### Subsection 3.2: Types $B_n$, $C_n$, $D_n$ Mellin--Barnes SW integral -/

/-- Integrand of the single-variable bilateral Mellin--Barnes integral $\psi^\pm_\alpha(z)$
(Eq. 3.16). -/
noncomputable def psiSingleBCDIntegrand {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (z x : ℂ) : ℂ :=
  ((∏ β : Fin r, Complex.Gamma (x - a β) * Complex.Gamma (-x - a β)) /
    (∏ β : Fin s, Complex.Gamma (x - b β) * Complex.Gamma (-x - b β))) * z ^ (-x)

/-- Definitional unfolding of `psiSingleBCDIntegrand`. -/
theorem psiSingleBCDIntegrand_def {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (z x : ℂ) :
    psiSingleBCDIntegrand a b z x =
      ((∏ β : Fin r, Complex.Gamma (x - a β) * Complex.Gamma (-x - a β)) /
        (∏ β : Fin s, Complex.Gamma (x - b β) * Complex.Gamma (-x - b β))) * z ^ (-x) := by
  rfl

/-- Single-variable bilateral Mellin--Barnes contour integral $\psi^\pm_\alpha(z)$ of types
$B_n, C_n, D_n$, defined as the sum of small-circle Cauchy contour integrals enclosing
$x = a_\alpha - m$ ($m \in \mathbb{N}$) (Eq. 3.16). -/
noncomputable def psiSingleBCD {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (z : ℂ) : ℂ :=
  ∑' m : ℕ, poleCircleIntegral (psiSingleBCDIntegrand a b z) (a α - (m : ℂ))

/-- Definitional unfolding of `psiSingleBCD`. -/
theorem psiSingleBCD_def {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (z : ℂ) :
    psiSingleBCD a b α z =
      ∑' m : ℕ, poleCircleIntegral (psiSingleBCDIntegrand a b z) (a α - (m : ℂ)) := by
  rfl

/-- Residue coefficient at $x = a_\alpha - m$ in the bilateral single-variable Mellin--Barnes
series $\psi^\pm_\alpha(z)$. -/
noncomputable def psiSingleBCDCoeff {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
    (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
        ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
      ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
        ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ))))

/-- Definitional unfolding of `psiSingleBCDCoeff`. -/
theorem psiSingleBCDCoeff_def {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (m : ℕ) :
    psiSingleBCDCoeff a b α m =
      ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
        (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
            ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
          ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
            ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ)))) := by
  rfl

private lemma analyticAt_gamma_neg_sub {a z : ℂ} (hz : ∀ k : ℕ, -z - a ≠ -(k : ℂ)) :
    AnalyticAt ℂ (fun x ↦ Complex.Gamma (-x - a)) z :=
  AnalyticAt.comp (f := fun x : ℂ ↦ -x) (analyticAt_gamma_sub hz) analyticAt_id.neg

private lemma analyticAt_inv_gamma_neg_sub (b z : ℂ) :
    AnalyticAt ℂ (fun x ↦ (Complex.Gamma (-x - b))⁻¹) z :=
  AnalyticAt.comp (f := fun x : ℂ ↦ -x) (analyticAt_inv_gamma_sub b (-z)) analyticAt_id.neg

private lemma meromorphicAt_gamma_neg_sub (a₀ z : ℂ) :
    MeromorphicAt (fun x ↦ Complex.Gamma (-x - a₀)) z := by
  let t : ℂ → ℂ := fun x ↦ -x - a₀
  have ht : AnalyticAt ℂ t z := analyticAt_id.neg.sub analyticAt_const
  exact (meromorphicAt_gamma (t z)).comp_analyticAt ht

private lemma poleCircleIntegral_psiSingleBCDIntegrand {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) {z : ℂ} (hz : z ≠ 0) (m : ℕ)
    (hsep : ∀ β ≠ α, ∀ k : ℕ, (a α - (m : ℂ)) - a β ≠ -(k : ℂ))
    (hadd : ∀ β : Fin r, ∀ k : ℕ, -(a α - (m : ℂ)) - a β ≠ -(k : ℂ)) :
    poleCircleIntegral (psiSingleBCDIntegrand a b z) (a α - (m : ℂ)) =
      z ^ (-a α + (m : ℂ)) * psiSingleBCDCoeff a b α m := by
  let x₀ : ℂ := a α - (m : ℂ)
  let φ : ℂ → ℂ := fun x ↦
    ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (x - a β)) *
        ∏ β : Fin r, Complex.Gamma (-x - a β)) *
      ((∏ β : Fin s, (Complex.Gamma (x - b β))⁻¹) *
        ∏ β : Fin s, (Complex.Gamma (-x - b β))⁻¹) * z ^ (-x)
  have heq : psiSingleBCDIntegrand a b z = fun x ↦ Complex.Gamma (x - a α) * φ x := by
    ext x
    simp only [psiSingleBCDIntegrand, φ, Finset.prod_mul_distrib, div_eq_mul_inv, mul_inv,
      Finset.prod_inv_distrib]
    rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ Complex.Gamma (x - a β)) (Finset.mem_univ α)]
    ring
  have hnum_sub : AnalyticAt ℂ
      (fun x ↦ ∏ β ∈ Finset.univ.erase α, Complex.Gamma (x - a β)) x₀ :=
    Finset.analyticAt_fun_prod _ fun β hβ ↦
      analyticAt_gamma_sub fun k ↦ hsep β (Finset.mem_erase.mp hβ).1 k
  have hnum_add : AnalyticAt ℂ (fun x ↦ ∏ β : Fin r, Complex.Gamma (-x - a β)) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_gamma_neg_sub (hadd β)
  have hden_sub : AnalyticAt ℂ (fun x ↦ ∏ β : Fin s, (Complex.Gamma (x - b β))⁻¹) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_sub (b β) x₀
  have hden_add : AnalyticAt ℂ (fun x ↦ ∏ β : Fin s, (Complex.Gamma (-x - b β))⁻¹) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_neg_sub (b β) x₀
  have hφ : AnalyticAt ℂ φ x₀ :=
    ((hnum_sub.mul hnum_add).mul (hden_sub.mul hden_add)).mul
      (analyticAt_cpow_const_left hz analyticAt_id.neg)
  rw [heq, poleCircleIntegral_mul_analyticAt hφ (meromorphicAt_gamma_sub (a α) x₀)
    (neg_one_le_meromorphicOrderAt_gamma_sub (a α) m), poleCircleIntegral_gamma_sub]
  dsimp only [φ, x₀, psiSingleBCDCoeff]
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv, ← div_eq_mul_inv]
  have hz_arg : -(a α - (m : ℂ)) = -a α + (m : ℂ) := by ring
  have ha_sub_arg : ∀ β, a α - (m : ℂ) - a β = a α - a β - (m : ℂ) := fun β ↦ by ring
  have ha_add_arg : ∀ β, -(a α - (m : ℂ)) - a β = -a α - a β + (m : ℂ) := fun β ↦ by ring
  have hb_sub_arg : ∀ β, a α - (m : ℂ) - b β = a α - b β - (m : ℂ) := fun β ↦ by ring
  have hb_add_arg : ∀ β, -(a α - (m : ℂ)) - b β = -a α - b β + (m : ℂ) := fun β ↦ by ring
  simp_rw [ha_add_arg, hb_add_arg, ha_sub_arg, hb_sub_arg, hz_arg]
  ring

/-- Cauchy residue series evaluation of `psiSingleBCD` under generic parameter separation
(Eq. 3.20). -/
theorem psiSingleBCD_eq_tsum {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    {z : ℂ} (hz : z ≠ 0)
    (ha_sub : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ)) :
    psiSingleBCD a b α z =
      ∑' m : ℕ,
        z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
              ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
            ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
              ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ)))) := by
  rw [psiSingleBCD]
  refine tsum_congr fun m ↦ ?_
  rw [poleCircleIntegral_psiSingleBCDIntegrand a b α hz m
    (fun β hβ k h0 ↦ ha_sub β hβ ((m : ℤ) - (k : ℤ)) (by push_cast; linear_combination h0))
    (fun β k h0 ↦ ha_add β (m + k) (by push_cast; linear_combination h0))]
  dsimp only [psiSingleBCDCoeff]
  ring

/-- Macroscopic Cauchy circle integral of `psiSingleBCDIntegrand` enclosing `{a α - k | k < M}`
and separated from all other poles equals the `M`-th partial sum of the residue series. -/
theorem psiSingleBCD_partialSum_eq_circleIntegral {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) {z : ℂ} (hz : z ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R) (M : ℕ)
    (ha_in : ∀ k < M, a α - (k : ℂ) ∈ Metric.ball c R)
    (ha_out : ∀ k ≥ M, a α - (k : ℂ) ∉ Metric.closedBall c R)
    (hother : ∀ β ≠ α, ∀ k : ℕ, a β - (k : ℂ) ∉ Metric.closedBall c R)
    (hadd_out : ∀ β : Fin r, ∀ k : ℕ, -a β + (k : ℂ) ∉ Metric.closedBall c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ x in C(c, R), psiSingleBCDIntegrand a b z x) =
      ∑ m ∈ Finset.range M,
        z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
              ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
            ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
              ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ)))) := by
  let S : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ a α - (k : ℂ))
  have heq : psiSingleBCDIntegrand a b z = fun y ↦
      ((∏ β : Fin r, Complex.Gamma (y - a β)) * ∏ β : Fin r, Complex.Gamma (-y - a β)) *
        (((∏ β : Fin s, (Complex.Gamma (y - b β))⁻¹) *
            ∏ β : Fin s, (Complex.Gamma (-y - b β))⁻¹) * z ^ (-y)) := by
    ext y
    simp only [psiSingleBCDIntegrand, Finset.prod_mul_distrib, div_eq_mul_inv, mul_inv,
      Finset.prod_inv_distrib]
    ring
  have hf_mero : MeromorphicOn (psiSingleBCDIntegrand a b z) (Metric.closedBall c R) := by
    intro x _
    rw [heq]
    have h1 : MeromorphicAt (fun y ↦ ∏ β : Fin r, Complex.Gamma (y - a β)) x :=
      MeromorphicAt.fun_prod fun β _ ↦ meromorphicAt_gamma_sub (a β) x
    have h2 : MeromorphicAt (fun y ↦ ∏ β : Fin r, Complex.Gamma (-y - a β)) x :=
      MeromorphicAt.fun_prod fun β _ ↦ meromorphicAt_gamma_neg_sub (a β) x
    have h3 : AnalyticAt ℂ (fun y ↦ ∏ β : Fin s, (Complex.Gamma (y - b β))⁻¹) x :=
      Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_sub (b β) x
    have h4 : AnalyticAt ℂ (fun y ↦ ∏ β : Fin s, (Complex.Gamma (-y - b β))⁻¹) x :=
      Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_neg_sub (b β) x
    exact (h1.mul h2).mul
      ((h3.mul h4).mul (analyticAt_cpow_const_left hz analyticAt_id.neg)).meromorphicAt
  have hS : (S : Set ℂ) ⊆ Metric.ball c R := by
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨k, hk, rfl⟩
    exact ha_in k (Finset.mem_range.mp hk)
  have hsupp : ∀ x ∈ Metric.closedBall c R,
      meromorphicOrderAt (psiSingleBCDIntegrand a b z) x < 0 → x ∈ S := by
    intro x hx hord
    by_contra hxS
    have hnonneg_sub : ∀ β : Fin r, ∀ k : ℕ, x - a β ≠ -(k : ℂ) := by
      intro β k hxk
      have hx_eq : x = a β - (k : ℂ) := by linear_combination hxk
      by_cases hβ : β = α
      · subst hβ
        have hk_ge : M ≤ k := by
          by_contra hk_lt
          exact hxS (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_le hk_lt),
            hx_eq.symm⟩)
        exact ha_out k hk_ge (hx_eq ▸ hx)
      · exact hother β hβ k (hx_eq ▸ hx)
    have hnonneg_add : ∀ β : Fin r, ∀ k : ℕ, -x - a β ≠ -(k : ℂ) := by
      intro β k hxk
      have hx_eq : x = -a β + (k : ℂ) := by linear_combination -hxk
      exact hadd_out β k (hx_eq ▸ hx)
    have han : AnalyticAt ℂ (psiSingleBCDIntegrand a b z) x := by
      rw [heq]
      have h1 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin r))
        fun β _ ↦ analyticAt_gamma_sub (hnonneg_sub β)
      have h2 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin r))
        fun β _ ↦ analyticAt_gamma_neg_sub (hnonneg_add β)
      have h3 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
        fun β _ ↦ analyticAt_inv_gamma_sub (b β) x
      have h4 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
        fun β _ ↦ analyticAt_inv_gamma_neg_sub (b β) x
      exact (h1.mul h2).mul
        ((h3.mul h4).mul (analyticAt_cpow_const_left hz analyticAt_id.neg))
    exact not_lt.mpr han.meromorphicOrderAt_nonneg hord
  rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_in : a α - (m : ℂ) ∈ Metric.closedBall c R :=
      Metric.ball_subset_closedBall (ha_in m (Finset.mem_range.mp hm))
    rw [poleCircleIntegral_psiSingleBCDIntegrand a b α hz m
      (fun β hβ k h0 ↦ hother β hβ k
        ((by linear_combination -h0 : a β - (k : ℂ) = a α - (m : ℂ)) ▸ hm_in))
      (fun β k h0 ↦ hadd_out β k
        ((by linear_combination h0 : -a β + (k : ℂ) = a α - (m : ℂ)) ▸ hm_in))]
    dsimp only [psiSingleBCDCoeff]
    ring
  · intro k₁ _ k₂ _ hk
    exact Nat.cast_injective (by linear_combination -hk)

private lemma psiSingleBCDCoeff_eq_pochhammer {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha_sub_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0)
    (hb_sub_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0)
    (ha_sub : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ))
    (hb_sub : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ))
    (hb_add : ∀ β : Fin s, ∀ k : ℕ, -a α - b β ≠ -(k : ℂ)) (m : ℕ) :
    psiSingleBCDCoeff a b α m =
      (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ∏ β : Fin r, Complex.Gamma (-a α - a β)) /
        ((∏ β : Fin s, Complex.Gamma (a α - b β)) *
          ∏ β : Fin s, Complex.Gamma (-a α - b β))) *
        (((∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β)) *
            ∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) /
          ((∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α)) *
            ∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β))) *
        (((-1 : ℂ) ^ (r + s)) ^ m / (m.factorial : ℂ)) := by
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  have hnum_sub :
      (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) =
        (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ((-1 : ℂ) ^ m) ^ (r - 1) *
          (∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α))⁻¹ := by
    have hstep : ∀ β ∈ Finset.univ.erase α,
        Complex.Gamma (a α - a β - (m : ℂ)) =
          Complex.Gamma (a α - a β) *
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + a β - a α))⁻¹ := by
      intro β hβ
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      have hshift := gamma_div_gamma_sub_nat (x := a α - a β) m (ha_sub_gam β hβ)
        (fun k _ h0 ↦ ha_sub β hne (k + 1) (by push_cast; linear_combination h0))
      rw [show 1 - (a α - a β) = 1 + a β - a α by ring] at hshift
      have hp_ne : (ascPochhammer ℂ m).eval (1 + a β - a α) ≠ 0 :=
        ascPochhammer_eval_ne_zero
          (fun k h0 ↦ ha_sub β hne (k + 1) (by push_cast; linear_combination -h0)) m
      have hs_ne : (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + a β - a α) ≠ 0 :=
        mul_ne_zero (pow_ne_zero m (by norm_num)) hp_ne
      have hsub_ne : Complex.Gamma (a α - a β - (m : ℂ)) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hshift; exact hs_ne hshift.symm
      rw [eq_mul_inv_iff_mul_eq₀ hs_ne]
      calc Complex.Gamma (a α - a β - (m : ℂ)) *
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + a β - a α))
        _ = Complex.Gamma (a α - a β - (m : ℂ)) *
              (Complex.Gamma (a α - a β) / Complex.Gamma (a α - a β - (m : ℂ))) := by rw [hshift]
        _ = Complex.Gamma (a α - a β) := mul_div_cancel₀ _ hsub_ne
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin]
    rw [neg_one_pow_inv, Finset.prod_inv_distrib,
      prod_finEraseEmb_eq_prod_erase α (fun β ↦ (ascPochhammer ℂ m).eval (1 + a β - a α))]
    ring
  have hnum_add :
      (∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) =
        (∏ β : Fin r, Complex.Gamma (-a α - a β)) *
          ∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    exact gamma_add_nat_eq m fun k _ h0 ↦ ha_add β k (by linear_combination h0)
  have hden_sub :
      (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ)))⁻¹ =
        (∏ β : Fin s, Complex.Gamma (a α - b β))⁻¹ *
          ((-1 : ℂ) ^ m) ^ s *
          (∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) := by
    have hstep : ∀ β : Fin s,
        Complex.Gamma (a α - b β - (m : ℂ)) =
          Complex.Gamma (a α - b β) *
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + b β - a α))⁻¹ := by
      intro β
      have hshift := gamma_div_gamma_sub_nat (x := a α - b β) m (hb_sub_gam β)
        (fun k _ h0 ↦ hb_sub β (k + 1) (by push_cast; linear_combination h0))
      rw [show 1 - (a α - b β) = 1 + b β - a α by ring] at hshift
      have hp_ne : (ascPochhammer ℂ m).eval (1 + b β - a α) ≠ 0 :=
        ascPochhammer_eval_ne_zero
          (fun k h0 ↦ hb_sub β (k + 1) (by push_cast; linear_combination -h0)) m
      have hs_ne : (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + b β - a α) ≠ 0 :=
        mul_ne_zero (pow_ne_zero m (by norm_num)) hp_ne
      have hsub_ne : Complex.Gamma (a α - b β - (m : ℂ)) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hshift; exact hs_ne hshift.symm
      rw [eq_mul_inv_iff_mul_eq₀ hs_ne]
      calc Complex.Gamma (a α - b β - (m : ℂ)) *
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + b β - a α))
        _ = Complex.Gamma (a α - b β - (m : ℂ)) *
              (Complex.Gamma (a α - b β) / Complex.Gamma (a α - b β - (m : ℂ))) := by rw [hshift]
        _ = Complex.Gamma (a α - b β) := mul_div_cancel₀ _ hsub_ne
    rw [Finset.prod_congr rfl (fun β _ ↦ hstep β), Finset.prod_mul_distrib]
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← inv_pow, inv_inv, Finset.prod_inv_distrib, inv_inv]
    ring
  have hden_add :
      (∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ)))⁻¹ =
        (∏ β : Fin s, Complex.Gamma (-a α - b β))⁻¹ *
          (∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β))⁻¹ := by
    have hprod : (∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ))) =
        (∏ β : Fin s, Complex.Gamma (-a α - b β)) *
          ∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      exact gamma_add_nat_eq m fun k _ h0 ↦ hb_add β k (by linear_combination h0)
    rw [hprod, mul_inv]
  simp only [psiSingleBCDCoeff, div_eq_mul_inv, mul_inv, hnum_sub, hnum_add, hden_sub, hden_add]
  have hsign : (-1 : ℂ) ^ m * (((-1 : ℂ) ^ m) ^ (r - 1) * ((-1 : ℂ) ^ m) ^ s) =
      ((-1 : ℂ) ^ (r + s)) ^ m := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1
    cases r with
    | zero => omega
    | succ r' => simp only [Nat.add_sub_cancel]; ring
  calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ *
        ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ((-1 : ℂ) ^ m) ^ (r - 1) *
          (∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α))⁻¹ *
          ((∏ β : Fin r, Complex.Gamma (-a α - a β)) *
            ∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β)) *
          ((∏ β : Fin s, Complex.Gamma (a α - b β))⁻¹ * ((-1 : ℂ) ^ m) ^ s *
            (∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) *
            ((∏ β : Fin s, Complex.Gamma (-a α - b β))⁻¹ *
              (∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β))⁻¹)))
    _ = (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          (∏ β : Fin r, Complex.Gamma (-a α - a β)) *
          ((∏ β : Fin s, Complex.Gamma (a α - b β))⁻¹ *
            (∏ β : Fin s, Complex.Gamma (-a α - b β))⁻¹) *
          ((∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β)) *
            (∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) *
            ((∏ j : Fin (r - 1),
                (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α))⁻¹ *
              (∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β))⁻¹)) *
          ((-1 : ℂ) ^ m * (((-1 : ℂ) ^ m) ^ (r - 1) * ((-1 : ℂ) ^ m) ^ s) *
            (m.factorial : ℂ)⁻¹) := by ring
    _ = _ := by rw [hsign]

/-- **Proposition 3.3** (Eq. 3.19): single-variable bilateral Mellin--Barnes contour integral
$\psi^\pm_\alpha(z)$ expressed as a generalized hypergeometric function ${}_{r+s} F_{r+s-1}$ via
`Hypergeometric.generalized`. -/
theorem psiSingleBCD_eq_hypergeom {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    {z : ℂ} (hz : z ≠ 0)
    (ha_sub : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ))
    (hb_sub : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ))
    (hb_add : ∀ β : Fin s, ∀ k : ℕ, -a α - b β ≠ -(k : ℂ)) :
    psiSingleBCD a b α z =
      (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ∏ β : Fin r, Complex.Gamma (-a α - a β)) /
        ((∏ β : Fin s, Complex.Gamma (a α - b β)) *
          ∏ β : Fin s, Complex.Gamma (-a α - b β))) *
        z ^ (-a α) *
        Hypergeometric.generalized
          (Fin.append (fun β : Fin r ↦ -a α - a β) (fun β : Fin s ↦ 1 + b β - a α))
          (Fin.append (fun j : Fin (r - 1) ↦ 1 + a (finEraseEmb α j) - a α)
            (fun β : Fin s ↦ -a α - b β))
          ((-1 : ℂ) ^ (r + s) * z) := by
  have ha_sub_nat : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ) :=
    fun β hβ k ↦ ha_sub β hβ (k : ℤ)
  rw [psiSingleBCD_eq_tsum a b α hz ha_sub ha_add]
  by_cases ha_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0
  · by_cases hb_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0
    · simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hc :=
        psiSingleBCDCoeff_eq_pochhammer a b α ha_gam hb_gam ha_sub_nat hb_sub ha_add hb_add m
      simp only [psiSingleBCDCoeff] at hc
      have hz_pow : z ^ (-a α + (m : ℂ)) = z ^ (-a α) * z ^ m := by
        rw [Complex.cpow_add _ _ hz, Complex.cpow_natCast]
      have happ1 : (∏ γ : Fin (r + s), (ascPochhammer ℂ m).eval
            (Fin.append (fun β : Fin r ↦ -a α - a β) (fun β : Fin s ↦ 1 + b β - a α) γ)) =
          (∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β)) *
            ∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α) := by
        rw [Fin.prod_univ_add]; simp
      have happ2 : (∏ γ : Fin ((r - 1) + s), (ascPochhammer ℂ m).eval
            (Fin.append (fun j : Fin (r - 1) ↦ 1 + a (finEraseEmb α j) - a α)
              (fun β : Fin s ↦ -a α - b β) γ)) =
          (∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α)) *
            ∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β) := by
        rw [Fin.prod_univ_add]; simp
      rw [happ1, happ2, mul_pow]
      calc z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
            (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
                ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
              ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
                ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ))))
        _ = z ^ (-a α) * z ^ m *
              (((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
                (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) *
                    ∏ β : Fin r, Complex.Gamma (-a α - a β + (m : ℂ))) /
                  ((∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) *
                    ∏ β : Fin s, Complex.Gamma (-a α - b β + (m : ℂ))))) := by
            rw [hz_pow]; ring
        _ = _ := by rw [hc]; ring
    · push Not at hb_gam
      obtain ⟨β₀, hβ₀⟩ := hb_gam
      obtain ⟨n₀, hn₀⟩ := (Complex.Gamma_eq_zero_iff _).mp hβ₀
      have hden0 : (∏ β : Fin s, Complex.Gamma (a α - b β)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ β₀) ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀, hn₀⟩)
      have hdm : ∀ m : ℕ, (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) = 0 := fun m ↦
        Finset.prod_eq_zero (Finset.mem_univ β₀)
          ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀ + m, by push_cast; linear_combination hn₀⟩)
      simp [hden0, hdm]
  · push Not at ha_gam
    obtain ⟨β₀, hβ₀_mem, hβ₀⟩ := ha_gam
    obtain ⟨n₀, hn₀⟩ := (Complex.Gamma_eq_zero_iff _).mp hβ₀
    have hnum0 : (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) = 0 :=
      Finset.prod_eq_zero hβ₀_mem ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀, hn₀⟩)
    have hnm : ∀ m : ℕ,
        (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) = 0 := fun m ↦
      Finset.prod_eq_zero hβ₀_mem
        ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀ + m, by push_cast; linear_combination hn₀⟩)
    simp [hnum0, hnm]

private lemma summable_psiSingleBCDCoeff {r s : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha_sub : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ))
    (hb_sub : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ))
    (hb_add : ∀ β : Fin s, ∀ k : ℕ, -a α - b β ≠ -(k : ℂ))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun m : ℕ ↦ ‖psiSingleBCDCoeff a b α m‖ * R ^ m) := by
  by_cases ha_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0
  · by_cases hb_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0
    · have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
      let u : Fin (r + s) → ℂ :=
        Fin.append (fun β : Fin r ↦ -a α - a β) (fun β : Fin s ↦ 1 + b β - a α)
      let v : Fin ((r - 1) + s) → ℂ :=
        Fin.append (fun j : Fin (r - 1) ↦ 1 + a (finEraseEmb α j) - a α)
          (fun β : Fin s ↦ -a α - b β)
      have hv_ne : ∀ j : Fin ((r - 1) + s), ∀ k : ℕ, v j ≠ -(k : ℂ) := by
        intro j k
        refine Fin.addCases ?_ ?_ j
        · intro j₁; simp only [v, Fin.append_left]; intro h0
          exact ha_sub (finEraseEmb α j₁) (finEraseEmb_ne α j₁) (k + 1)
            (by push_cast; linear_combination -h0)
        · intro j₂; simp only [v, Fin.append_right]; exact hb_add j₂ k
      have hbase := summable_pochhammer_ratio (p := r + s) (q := (r - 1) + s) (by omega)
        u v hv_ne hR0 hR1
      set C₀ := ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ∏ β : Fin r, Complex.Gamma (-a α - a β)) /
        ((∏ β : Fin s, Complex.Gamma (a α - b β)) *
          ∏ β : Fin s, Complex.Gamma (-a α - b β))
      have heq : (fun m : ℕ ↦ ‖psiSingleBCDCoeff a b α m‖ * R ^ m) =
          (fun m : ℕ ↦ ‖C₀‖ *
            (‖(∏ γ : Fin (r + s), (ascPochhammer ℂ m).eval (u γ)) /
              (∏ γ : Fin ((r - 1) + s), (ascPochhammer ℂ m).eval (v γ))‖ *
              (R ^ m / (m.factorial : ℝ)))) := by
        ext m
        rw [psiSingleBCDCoeff_eq_pochhammer a b α ha_gam hb_gam ha_sub hb_sub ha_add hb_add m]
        dsimp only [C₀]
        have hu_prod : (∏ γ : Fin (r + s), (ascPochhammer ℂ m).eval (u γ)) =
            (∏ β : Fin r, (ascPochhammer ℂ m).eval (-a α - a β)) *
              ∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α) := by
          simp only [u]; rw [Fin.prod_univ_add]; simp
        have hv_prod : (∏ γ : Fin ((r - 1) + s), (ascPochhammer ℂ m).eval (v γ)) =
            (∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α)) *
              ∏ β : Fin s, (ascPochhammer ℂ m).eval (-a α - b β) := by
          simp only [v]; rw [Fin.prod_univ_add]; simp
        simp only [hu_prod, hv_prod, norm_mul, norm_div, norm_pow, norm_neg,
          norm_one, one_pow, one_div, Complex.norm_natCast]
        ring
      rw [heq]; exact hbase.mul_left ‖C₀‖
    · push Not at hb_gam
      obtain ⟨β₀, hβ₀⟩ := hb_gam
      rw [Complex.Gamma_eq_zero_iff] at hβ₀
      obtain ⟨n₀, hn₀⟩ := hβ₀
      have hzero : (fun m : ℕ ↦ ‖psiSingleBCDCoeff a b α m‖ * R ^ m) = 0 := by
        ext m
        have hdm : (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ β₀)
            ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀ + m, ?_⟩)
          push_cast; linear_combination hn₀
        simp [psiSingleBCDCoeff, hdm]
      rw [hzero]; exact summable_zero
  · push Not at ha_gam
    obtain ⟨β₀, hβ₀_mem, hβ₀⟩ := ha_gam
    rw [Complex.Gamma_eq_zero_iff] at hβ₀
    obtain ⟨n₀, hn₀⟩ := hβ₀
    have hzero : (fun m : ℕ ↦ ‖psiSingleBCDCoeff a b α m‖ * R ^ m) = 0 := by
      ext m
      have hnm : (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) = 0 := by
        refine Finset.prod_eq_zero hβ₀_mem ((Complex.Gamma_eq_zero_iff _).mpr ⟨n₀ + m, ?_⟩)
        push_cast; linear_combination hn₀
      simp [psiSingleBCDCoeff, hnm]
    rw [hzero]; exact summable_zero

/-- Normalized single-variable basis function $\psi_{G,\alpha}(z)$ for $G = B_n, C_n, D_n$
(Eq. 3.21). -/
@[expose] noncomputable def psiTypeBCD {r s : ℕ} :
    ClassicalRootType → (Fin r → ℂ) → (Fin s → ℂ) → Fin r → ℂ → ℂ
  | .B, a, b, α, z =>
      Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
        ((∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))) *
        psiSingleBCD a b α (-z)
  | .C, a, b, α, z => psiSingleBCD a b α z
  | .D, a, b, α, z => psiSingleBCD a b α z
  | .A, a, b, α, z => psiSingleBCD a b α z

/-- Definitional unfolding of `psiTypeBCD`. -/
theorem psiTypeBCD_def {r s : ℕ} (G : ClassicalRootType) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (z : ℂ) :
    psiTypeBCD G a b α z = match G with
      | .B =>
          Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
            ((∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))) *
            psiSingleBCD a b α (-z)
      | .C => psiSingleBCD a b α z
      | .D => psiSingleBCD a b α z
      | .A => psiSingleBCD a b α z := by
  cases G <;> rfl

/-- Reciprocal Gamma root product $\prod_{\alpha \in R_G} \Gamma(\alpha(x))^{-1}$ for classical
root systems of types $B_n, C_n, D_n$. -/
@[expose] noncomputable def rootGammaInvBCD : ClassicalRootType → {n : ℕ} → (Fin n → ℂ) → ℂ
  | .A, _, x =>
      ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
        (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹
  | .B, _, x =>
      (∏ i : Fin _, (Complex.Gamma (x i))⁻¹ * (Complex.Gamma (-x i))⁻¹) *
        ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
          (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
            ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹)
  | .C, _, x =>
      (∏ i : Fin _, (Complex.Gamma (2 * x i))⁻¹ * (Complex.Gamma (-2 * x i))⁻¹) *
        ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
          (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
            ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹)
  | .D, _, x =>
      ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
        (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
          ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹)

/-- Definitional unfolding of `rootGammaInvBCD`. -/
theorem rootGammaInvBCD_def (G : ClassicalRootType) {n : ℕ} (x : Fin n → ℂ) :
    rootGammaInvBCD G x = match G with
      | .A =>
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹
      | .B =>
          (∏ i : Fin n, (Complex.Gamma (x i))⁻¹ * (Complex.Gamma (-x i))⁻¹) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
                ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹)
      | .C =>
          (∏ i : Fin n, (Complex.Gamma (2 * x i))⁻¹ * (Complex.Gamma (-2 * x i))⁻¹) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
                ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹)
      | .D =>
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (Complex.Gamma (x i - x j))⁻¹ * (Complex.Gamma (x j - x i))⁻¹ *
              ((Complex.Gamma (x i + x j))⁻¹ * (Complex.Gamma (-x i - x j))⁻¹) := by
  cases G <;> rfl

/-- Positive-root sine product $\prod_{\alpha \in R_G^+} \frac{\sin(\pi \alpha(v))}{\pi}$. -/
@[expose] noncomputable def sinRootProdPos : ClassicalRootType → {n : ℕ} → (Fin n → ℂ) → ℂ
  | .A, _, v =>
      ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
        Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)
  | .B, _, v =>
      (∏ i : Fin _, Complex.sin ((Real.pi : ℂ) * v i) / (Real.pi : ℂ)) *
        ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
          ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
            (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ)))
  | .C, _, v =>
      (∏ i : Fin _, Complex.sin ((Real.pi : ℂ) * (2 * v i)) / (Real.pi : ℂ)) *
        ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
          ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
            (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ)))
  | .D, _, v =>
      ∏ i : Fin _, ∏ j ∈ Finset.Ioi i,
        ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
          (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ)))

/-- Definitional unfolding of `sinRootProdPos`. -/
theorem sinRootProdPos_def (G : ClassicalRootType) {n : ℕ} (v : Fin n → ℂ) :
    sinRootProdPos G v = match G with
      | .A =>
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)
      | .B =>
          (∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * v i) / (Real.pi : ℂ)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
                (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ)))
      | .C =>
          (∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * (2 * v i)) / (Real.pi : ℂ)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
                (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ)))
      | .D =>
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((Complex.sin ((Real.pi : ℂ) * (v i - v j)) / (Real.pi : ℂ)) *
              (Complex.sin ((Real.pi : ℂ) * (v i + v j)) / (Real.pi : ℂ))) := by
  cases G <;> rfl

/-- Integrand of the multi-variable Mellin--Barnes SW integral $\Psi_{G,I}(z)$ for
$G = B_n, C_n, D_n$ (Eqs. 3.4b & 3.15). -/
noncomputable def mellinBarnesSWBCDIntegrand (G : ClassicalRootType) {r s n : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (z : ℂ) (x : Fin n → ℂ) : ℂ :=
  rootGammaInvBCD G x * ∏ i : Fin n, psiSingleBCDIntegrand a b z (x i)

/-- Definitional unfolding of `mellinBarnesSWBCDIntegrand`. -/
theorem mellinBarnesSWBCDIntegrand_def (G : ClassicalRootType) {r s n : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (z : ℂ) (x : Fin n → ℂ) :
    mellinBarnesSWBCDIntegrand G a b z x =
      rootGammaInvBCD G x * ∏ i : Fin n, psiSingleBCDIntegrand a b z (x i) := by
  rfl

/-- Multi-variable Mellin--Barnes SW contour integral $\Psi_{G,I}(z)$ for $G = B_n, C_n, D_n$,
defined as the sum over $m \in \mathbb{N}^n$ of iterated small-circle Cauchy contour integrals
around $x_i = a_{I(i)} - m_i$ (Eqs. 3.4b & 3.15). -/
noncomputable def mellinBarnesSWBCD (G : ClassicalRootType) {r s n : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (z : ℂ) : ℂ :=
  (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
    (if G = .B then (∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))
      else 1) *
    ∑' m : Fin n → ℕ,
      multiPoleContourIntegral (mellinBarnesSWBCDIntegrand G a b z)
        (fun i ↦ a (I i) - (m i : ℂ))

/-- Definitional unfolding of `mellinBarnesSWBCD`. -/
theorem mellinBarnesSWBCD_def (G : ClassicalRootType) {r s n : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (z : ℂ) :
    mellinBarnesSWBCD G a b I z =
      (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
        (if G = .B then
          (∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))
          else 1) *
        ∑' m : Fin n → ℕ,
          multiPoleContourIntegral (mellinBarnesSWBCDIntegrand G a b z)
            (fun i ↦ a (I i) - (m i : ℂ)) := by
  rfl

private lemma analyticAt_inv_gamma_of {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w ↦ (Complex.Gamma (f w))⁻¹) z :=
  (Complex.differentiable_one_div_Gamma.analyticAt (f z)).comp hf

private lemma analyticAt_rootGammaInvBCD_long {n : ℕ} (x : Fin n → ℂ) (i : Fin n)
    (hcoord : ∀ k : Fin n, AnalyticAt ℂ (fun w ↦ Function.update x i w k) (x i)) :
    AnalyticAt ℂ (fun w ↦ ∏ k₁ : Fin n, ∏ k₂ ∈ Finset.Ioi k₁,
      (Complex.Gamma (Function.update x i w k₁ - Function.update x i w k₂))⁻¹ *
        (Complex.Gamma (Function.update x i w k₂ - Function.update x i w k₁))⁻¹ *
        ((Complex.Gamma (Function.update x i w k₁ + Function.update x i w k₂))⁻¹ *
          (Complex.Gamma (-(Function.update x i w k₁) - Function.update x i w k₂))⁻¹)) (x i) :=
  Finset.analyticAt_fun_prod _ fun k₁ _ ↦ Finset.analyticAt_fun_prod _ fun k₂ _ ↦
    ((analyticAt_inv_gamma_of ((hcoord k₁).sub (hcoord k₂))).mul
      (analyticAt_inv_gamma_of ((hcoord k₂).sub (hcoord k₁)))).mul
      ((analyticAt_inv_gamma_of ((hcoord k₁).add (hcoord k₂))).mul
        (analyticAt_inv_gamma_of ((hcoord k₁).neg.sub (hcoord k₂))))

private lemma analyticAt_rootGammaInvBCD (G : ClassicalRootType) {n : ℕ}
    (x : Fin n → ℂ) (i : Fin n) :
    AnalyticAt ℂ (fun w ↦ rootGammaInvBCD G (Function.update x i w)) (x i) := by
  have hcoord : ∀ k : Fin n, AnalyticAt ℂ (fun w ↦ Function.update x i w k) (x i) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      fun_prop
    · simpa only [Function.update_of_ne hki] using analyticAt_const
  cases G with
  | A =>
    dsimp only [rootGammaInvBCD]
    refine Finset.analyticAt_fun_prod _ fun k₁ _ ↦ Finset.analyticAt_fun_prod _ fun k₂ _ ↦ ?_
    exact (analyticAt_inv_gamma_of ((hcoord k₁).sub (hcoord k₂))).mul
      (analyticAt_inv_gamma_of ((hcoord k₂).sub (hcoord k₁)))
  | B =>
    dsimp only [rootGammaInvBCD]
    refine (Finset.analyticAt_fun_prod _ fun k _ ↦ ?_).mul
      (analyticAt_rootGammaInvBCD_long x i hcoord)
    exact (analyticAt_inv_gamma_of (hcoord k)).mul (analyticAt_inv_gamma_of (hcoord k).neg)
  | C =>
    dsimp only [rootGammaInvBCD]
    refine (Finset.analyticAt_fun_prod _ fun k _ ↦ ?_).mul
      (analyticAt_rootGammaInvBCD_long x i hcoord)
    exact (analyticAt_inv_gamma_of (analyticAt_const.mul (hcoord k))).mul
      (analyticAt_inv_gamma_of (analyticAt_const.mul (hcoord k)))
  | D =>
    dsimp only [rootGammaInvBCD]
    exact analyticAt_rootGammaInvBCD_long x i hcoord

private lemma multiPoleContourIntegral_mellinBarnesSWBCDIntegrand (G : ClassicalRootType)
    {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) {z : ℂ} (hz : z ≠ 0)
    (ha_sub : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (ha_add : ∀ i : Fin n, ∀ β : Fin r, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ))
    (m : Fin n → ℕ) :
    multiPoleContourIntegral (mellinBarnesSWBCDIntegrand G a b z)
        (fun i ↦ a (I i) - (m i : ℂ)) =
      rootGammaInvBCD G (fun i ↦ a (I i) - (m i : ℂ)) *
        ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i) := by
  let poles : Fin n → ℂ := fun i ↦ a (I i) - (m i : ℂ)
  let p : Fin n → ℂ → ℂ := fun i w ↦ Complex.Gamma (w - a (I i))
  let G_fn : (Fin n → ℂ) → ℂ := fun x ↦
    rootGammaInvBCD G x *
      ∏ i : Fin n,
        ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (x i - a β)) *
            ∏ β : Fin r, Complex.Gamma (-x i - a β)) *
          ((∏ β : Fin s, (Complex.Gamma (x i - b β))⁻¹) *
            ∏ β : Fin s, (Complex.Gamma (-x i - b β))⁻¹) * z ^ (-(x i))
  let U : Fin n → Set ℂ := fun i ↦
    (⋂ β ∈ Finset.univ.erase (I i),
      (fun w : ℂ ↦ w - a β) ⁻¹' {u : ℂ | ∀ k : ℕ, u ≠ -(k : ℂ)}) ∩
    (⋂ β ∈ (Finset.univ : Finset (Fin r)),
      (fun w : ℂ ↦ -w - a β) ⁻¹' {u : ℂ | ∀ k : ℕ, u ≠ -(k : ℂ)})
  have hsplit : mellinBarnesSWBCDIntegrand G a b z = fun x ↦ G_fn x * ∏ i : Fin n, p i (x i) := by
    ext x
    simp only [mellinBarnesSWBCDIntegrand, G_fn, p]
    have hsingle : (∏ i : Fin n, psiSingleBCDIntegrand a b z (x i)) =
        (∏ i : Fin n,
          ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (x i - a β)) *
              ∏ β : Fin r, Complex.Gamma (-x i - a β)) *
            ((∏ β : Fin s, (Complex.Gamma (x i - b β))⁻¹) *
              ∏ β : Fin s, (Complex.Gamma (-x i - b β))⁻¹) * z ^ (-(x i))) *
          ∏ i : Fin n, Complex.Gamma (x i - a (I i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [psiSingleBCDIntegrand, Finset.prod_mul_distrib, div_eq_mul_inv, mul_inv,
        Finset.prod_inv_distrib]
      rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ Complex.Gamma (x i - a β))
        (Finset.mem_univ (I i))]
      ring
    rw [hsingle, mul_assoc]
  have hU_open : ∀ i : Fin n, IsOpen (U i) := fun i ↦
    (isOpen_biInter_finset fun β _ ↦
      isOpen_compl_neg_nat.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_biInter_finset fun β _ ↦
        isOpen_compl_neg_nat.preimage (continuous_id.neg.sub continuous_const))
  have hpoles_U : ∀ i : Fin n, poles i ∈ U i := by
    intro i
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, poles]
      intro β hβ k h0
      exact ha_sub i β (Finset.mem_erase.mp hβ).1 ((m i : ℤ) - (k : ℤ))
        (by push_cast; linear_combination h0)
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, poles]
      intro β _ k h0
      exact ha_add i β (m i + k) (by push_cast; linear_combination h0)
  have hG : ∀ x ∈ Set.pi Set.univ U, ∀ i : Fin n,
      AnalyticAt ℂ (fun w ↦ G_fn (Function.update x i w)) (x i) := by
    intro x hx i
    have hxi : x i ∈ U i := hx i (Set.mem_univ i)
    have hroot := analyticAt_rootGammaInvBCD G x i
    have hprod : AnalyticAt ℂ (fun w ↦ ∏ j : Fin n,
        ((∏ β ∈ Finset.univ.erase (I j), Complex.Gamma (Function.update x i w j - a β)) *
            ∏ β : Fin r, Complex.Gamma (-(Function.update x i w j) - a β)) *
          ((∏ β : Fin s, (Complex.Gamma (Function.update x i w j - b β))⁻¹) *
            ∏ β : Fin s, (Complex.Gamma (-(Function.update x i w j) - b β))⁻¹) *
          z ^ (-(Function.update x i w j))) (x i) := by
      refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hnum_sub := Finset.analyticAt_fun_prod (Finset.univ.erase (I j))
          fun β hβ ↦ analyticAt_gamma_sub ((Set.mem_iInter₂.mp hxi.1) β hβ)
        have hnum_add := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin r))
          fun β hβ ↦ analyticAt_gamma_neg_sub ((Set.mem_iInter₂.mp hxi.2) β hβ)
        have hden_sub := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
          fun β _ ↦ analyticAt_inv_gamma_sub (b β) (x j)
        have hden_add := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
          fun β _ ↦ analyticAt_inv_gamma_neg_sub (b β) (x j)
        exact ((hnum_sub.mul hnum_add).mul (hden_sub.mul hden_add)).mul
          (analyticAt_cpow_const_left hz analyticAt_id.neg)
      · simp only [Function.update_of_ne hj]
        exact analyticAt_const
    exact hroot.mul hprod
  change multiPoleContourIntegral (mellinBarnesSWBCDIntegrand G a b z) poles = _
  rw [hsplit, multiPoleContourIntegral_prod_eq G_fn p poles U hU_open hpoles_U hG
    (fun i ↦ meromorphicAt_gamma_sub (a (I i)) (poles i))
    (fun i ↦ neg_one_le_meromorphicOrderAt_gamma_sub (a (I i)) (m i))]
  have hres : (∏ i : Fin n, poleCircleIntegral (p i) (poles i)) =
      ∏ i : Fin n, (-1 : ℂ) ^ (m i) / ((m i).factorial : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ poleCircleIntegral_gamma_sub (a (I i)) (m i)
  rw [hres]
  dsimp only [G_fn, poles]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [psiSingleBCDCoeff]
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv, ← div_eq_mul_inv]
  have hz_arg : -(a (I i) - (m i : ℂ)) = -a (I i) + (m i : ℂ) := by ring
  have ha_sub_arg : ∀ β, a (I i) - (m i : ℂ) - a β = a (I i) - a β - (m i : ℂ) := fun β ↦ by ring
  have ha_add_arg : ∀ β, -(a (I i) - (m i : ℂ)) - a β = -a (I i) - a β + (m i : ℂ) :=
    fun β ↦ by ring
  have hb_sub_arg : ∀ β, a (I i) - (m i : ℂ) - b β = a (I i) - b β - (m i : ℂ) := fun β ↦ by ring
  have hb_add_arg : ∀ β, -(a (I i) - (m i : ℂ)) - b β = -a (I i) - b β + (m i : ℂ) :=
    fun β ↦ by ring
  simp_rw [ha_add_arg, hb_add_arg, ha_sub_arg, hb_sub_arg, hz_arg]
  ring

/-- Multi-pole Cauchy residue series evaluation of `mellinBarnesSWBCD` under generic parameter
separation (Eqs. 3.4b & 3.15). -/
theorem mellinBarnesSWBCD_eq_tsum (G : ClassicalRootType) {r s n : ℕ}
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) {z : ℂ} (hz : z ≠ 0)
    (ha_sub : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (ha_add : ∀ i : Fin n, ∀ β : Fin r, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ)) :
    mellinBarnesSWBCD G a b I z =
      (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
        (if G = .B then
          (∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))
          else 1) *
        ∑' m : Fin n → ℕ,
          rootGammaInvBCD G (fun i ↦ a (I i) - (m i : ℂ)) *
            ∏ i : Fin n,
              z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i) := by
  rw [mellinBarnesSWBCD]
  congr 1
  exact tsum_congr fun m ↦
    multiPoleContourIntegral_mellinBarnesSWBCDIntegrand G a b I hz ha_sub ha_add m

private lemma long_root_gamma_inv_pair {n : ℕ} (aI : Fin n → ℂ) (m : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Complex.Gamma ((aI i - (m i : ℂ)) - (aI j - (m j : ℂ))))⁻¹ *
        (Complex.Gamma ((aI j - (m j : ℂ)) - (aI i - (m i : ℂ))))⁻¹ *
        ((Complex.Gamma ((aI i - (m i : ℂ)) + (aI j - (m j : ℂ))))⁻¹ *
          (Complex.Gamma (-(aI i - (m i : ℂ)) - (aI j - (m j : ℂ))))⁻¹)) =
    sinRootProdPos .D aI *
      (-1 : ℂ) ^ (n * (n - 1) / 2) *
      (Matrix.of fun i j : Fin n ↦ (-aI i + (m i : ℂ)) ^ (2 * j.1)).det := by
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      (Complex.Gamma ((aI i - (m i : ℂ)) - (aI j - (m j : ℂ))))⁻¹ *
        (Complex.Gamma ((aI j - (m j : ℂ)) - (aI i - (m i : ℂ))))⁻¹ *
        ((Complex.Gamma ((aI i - (m i : ℂ)) + (aI j - (m j : ℂ))))⁻¹ *
          (Complex.Gamma (-(aI i - (m i : ℂ)) - (aI j - (m j : ℂ))))⁻¹) =
      ((Complex.sin ((Real.pi : ℂ) * (aI i - aI j)) / (Real.pi : ℂ)) *
        (Complex.sin ((Real.pi : ℂ) * (aI i + aI j)) / (Real.pi : ℂ))) *
        ((-(-aI j + (m j : ℂ)) ^ 2) - (-(-aI i + (m i : ℂ)) ^ 2)) := by
    intro i j _
    set xi := aI i - (m i : ℂ)
    set xj := aI j - (m j : ℂ)
    have hneg1 : xj - xi = -(xi - xj) := by ring
    have hneg2 : -xi - xj = -(xi + xj) := by ring
    rw [hneg1, hneg2, gamma_inv_mul_gamma_neg_inv (xi - xj), gamma_inv_mul_gamma_neg_inv (xi + xj)]
    have hsin_sub : Complex.sin ((Real.pi : ℂ) * (xi - xj)) =
        (-1 : ℂ) ^ (m i + m j) * Complex.sin ((Real.pi : ℂ) * (aI i - aI j)) := by
      let d : ℤ := (m j : ℤ) - (m i : ℤ)
      have harg : (Real.pi : ℂ) * (xi - xj) =
          (Real.pi : ℂ) * (aI i - aI j) + (d : ℂ) * (Real.pi : ℂ) := by
        simp only [xi, xj, d, Int.cast_sub, Int.cast_natCast]; ring
      rw [harg, sin_pi_add_int]
      dsimp [d]
      rw [neg_one_zpow_sub_eq_pow_add, add_comm (m j) (m i)]
    have hsin_add : Complex.sin ((Real.pi : ℂ) * (xi + xj)) =
        (-1 : ℂ) ^ (m i + m j) * Complex.sin ((Real.pi : ℂ) * (aI i + aI j)) := by
      let d : ℤ := -((m i + m j : ℕ) : ℤ)
      have harg : (Real.pi : ℂ) * (xi + xj) =
          (Real.pi : ℂ) * (aI i + aI j) + (d : ℂ) * (Real.pi : ℂ) := by
        simp only [xi, xj, d]; push_cast; ring
      rw [harg, sin_pi_add_int]
      dsimp [d]
      rw [_root_.zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast, ← pow_add,
        neg_one_pow_inv]
    rw [hsin_sub, hsin_add]
    have hsq1 : (-1 : ℂ) ^ (m i + m j) * (-1 : ℂ) ^ (m i + m j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsq2 : (-(xi - xj)) * (-(xi + xj)) =
        (-(-aI j + (m j : ℂ)) ^ 2) - (-(-aI i + (m i : ℂ)) ^ 2) := by
      simp only [xi, xj]; ring
    calc (-(xi - xj)) * (((-1 : ℂ) ^ (m i + m j) *
            Complex.sin ((Real.pi : ℂ) * (aI i - aI j))) / (Real.pi : ℂ)) *
          ((-(xi + xj)) * (((-1 : ℂ) ^ (m i + m j) *
            Complex.sin ((Real.pi : ℂ) * (aI i + aI j))) / (Real.pi : ℂ)))
      _ = ((-1 : ℂ) ^ (m i + m j) * (-1 : ℂ) ^ (m i + m j)) *
            ((Complex.sin ((Real.pi : ℂ) * (aI i - aI j)) / (Real.pi : ℂ)) *
              (Complex.sin ((Real.pi : ℂ) * (aI i + aI j)) / (Real.pi : ℂ))) *
            ((-(xi - xj)) * (-(xi + xj))) := by ring
      _ = _ := by rw [hsq1, one_mul, hsq2]
  simp_rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (hpair i)),
    Finset.prod_mul_distrib, prod_Ioi_sub_eq_det_vandermonde]
  have hcol_sign : (Matrix.of fun i j : Fin n ↦ (-(-aI i + (m i : ℂ)) ^ 2) ^ j.1).det =
      (-1 : ℂ) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ (-aI i + (m i : ℂ)) ^ (2 * j.1)).det := by
    have hdet_row_sign : (Matrix.of fun i j : Fin n ↦ (-(-aI i + (m i : ℂ)) ^ 2) ^ j.1).det =
        (∏ j : Fin n, (-1 : ℂ) ^ j.1) *
          (Matrix.of fun i j : Fin n ↦ (-aI i + (m i : ℂ)) ^ (2 * j.1)).det := by
      have hmat : (Matrix.of fun i j : Fin n ↦ (-(-aI i + (m i : ℂ)) ^ 2) ^ j.1) =
          Matrix.of fun i j : Fin n ↦
            (-1 : ℂ) ^ j.1 *
              (Matrix.of fun i j : Fin n ↦ (-aI i + (m i : ℂ)) ^ (2 * j.1)) i j := by
        ext i j; simp only [Matrix.of_apply]; rw [neg_eq_neg_one_mul, mul_pow, pow_mul]
      rw [hmat]
      exact Matrix.det_mul_row (fun j : Fin n ↦ (-1 : ℂ) ^ j.1)
        (Matrix.of fun i j : Fin n ↦ (-aI i + (m i : ℂ)) ^ (2 * j.1))
    rw [hdet_row_sign,
      Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin n ↦ j.1) (-1 : ℂ)]
    have hsum_j : ∑ j : Fin n, j.1 = n * (n - 1) / 2 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ k) n ▸ Finset.sum_range_id n
    rw [hsum_j]
  rw [hcol_sign]
  simp only [sinRootProdPos, ← Finset.prod_mul_distrib]
  ring

private lemma wronskian_BCD_series_eval {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha_sub : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ))
    (hb_sub : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ))
    (hb_add : ∀ β : Fin s, ∀ k : ℕ, -a α - b β ≠ -(k : ℂ))
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz_norm : ‖z‖ < 1) (ord : ℕ) :
    (Hypergeometric.eulerThetaOp^[ord]) (psiSingleBCD a b α) z =
      ∑' k : ℕ, (-a α + (k : ℂ)) ^ ord * psiSingleBCDCoeff a b α k * z ^ (-a α + (k : ℂ)) := by
  have ha_sub_nat : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ) :=
    fun β hβ k ↦ ha_sub β hβ (k : ℤ)
  let R : ℝ := (‖z‖ + 1) / 2
  have hzR : ‖z‖ < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hzR.le
  have hcoeff := summable_psiSingleBCDCoeff a b α ha_sub_nat hb_sub ha_add hb_add hR0 hR1
  have hopen : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ ‖w‖ < R} :=
    Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)
  have hcongr : ∀ k : ℕ, ∀ w : ℂ, w ∈ Complex.slitPlane → ‖w‖ < R →
      (Hypergeometric.eulerThetaOp^[k]) (psiSingleBCD a b α) w =
        (Hypergeometric.eulerThetaOp^[k]) (fun u : ℂ ↦
          ∑' m : ℕ, psiSingleBCDCoeff a b α m * u ^ (-a α + (m : ℂ))) w := by
    intro k
    induction k with
    | zero =>
      intro w hw _
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
        psiSingleBCD_eq_tsum a b α (Complex.slitPlane_ne_zero hw) ha_sub ha_add]
      refine tsum_congr fun m ↦ ?_
      dsimp only [psiSingleBCDCoeff]; ring
    | succ k ih =>
      intro w hw hwR
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine Hypergeometric.eulerThetaOp_congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hw, hwR⟩] with u hu
      exact ih u hu.1 hu.2
  rw [hcongr ord z hz_slit hzR, eulerThetaOp_iterate_tsum_cpow_add_nat hz_slit hzR hcoeff ord]
  refine tsum_congr fun k ↦ ?_; ring

private lemma psiTypeBCD_B_eq_mul_tsum {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha_sub : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ))
    (ha_add : ∀ β : Fin r, ∀ k : ℕ, -a α - a β ≠ -(k : ℂ))
    {w : ℂ} (hw_im : w.im < 0) :
    psiTypeBCD .B a b α w =
      ((∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))) *
        ∑' k : ℕ, ((-1 : ℂ) ^ k * psiSingleBCDCoeff a b α k) * w ^ (-a α + (k : ℂ)) := by
  have hw_neg0 : -w ≠ 0 := neg_ne_zero.mpr (fun h ↦ by simp [h] at hw_im)
  simp only [psiTypeBCD, psiSingleBCD_eq_tsum a b α hw_neg0 ha_sub ha_add, psiSingleBCDCoeff]
  rw [mul_comm (Complex.exp _) _, mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [cpow_neg_of_im_neg hw_im (-a α + (k : ℂ))]
  have hexp_k : Complex.exp ((Real.pi : ℂ) * Complex.I * (-a α + (k : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * a α) * (-1 : ℂ) ^ k := by
    have h1 : (Real.pi : ℂ) * Complex.I * (-a α + (k : ℂ)) =
        (-(Real.pi : ℂ) * Complex.I * a α) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hexp_cancel : Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * a α) = 1 := by
    rw [← Complex.exp_add]
    have : (Real.pi : ℂ) * Complex.I * a α + -(Real.pi : ℂ) * Complex.I * a α = 0 := by ring
    rw [this, Complex.exp_zero]
  rw [hexp_k]
  calc Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
        (Complex.exp (-(Real.pi : ℂ) * Complex.I * a α) * (-1 : ℂ) ^ k *
          w ^ (-a α + (k : ℂ)) * ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (k : ℂ))) *
              ∏ β : Fin r, Complex.Gamma (-a α - a β + (k : ℂ))) /
            ((∏ β : Fin s, Complex.Gamma (a α - b β - (k : ℂ))) *
              ∏ β : Fin s, Complex.Gamma (-a α - b β + (k : ℂ)))))
    _ = (Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * a α)) *
        ((-1 : ℂ) ^ k * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          (((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (k : ℂ))) *
              ∏ β : Fin r, Complex.Gamma (-a α - a β + (k : ℂ))) /
            ((∏ β : Fin s, Complex.Gamma (a α - b β - (k : ℂ))) *
              ∏ β : Fin s, Complex.Gamma (-a α - b β + (k : ℂ))))) *
          w ^ (-a α + (k : ℂ))) := by ring
    _ = _ := by rw [hexp_cancel, one_mul]

private lemma contour_mid_radius {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz_norm : ‖z‖ < 1) :
    z ≠ 0 ∧ 0 ≤ (‖z‖ + 1) / 2 ∧ ‖z‖ < (‖z‖ + 1) / 2 ∧ (‖z‖ + 1) / 2 < 1 :=
  ⟨Complex.slitPlane_ne_zero hz_slit, by linarith [norm_nonneg z], by linarith, by linarith⟩

/-- **Theorem 3.4 (Type $B_n$)** (Eq. 3.22): Wronskian determinant formula for the type-$B_n$
Mellin--Barnes SW contour integral ($n \ge 1$). -/
theorem mellinBarnesSWBCD_B_eq_wronskian {r s n : ℕ} (hn : 1 ≤ n)
    (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) {z : ℂ} (hz_im : z.im < 0) (hz_norm : ‖z‖ < 1)
    (ha_sub : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (hb_sub : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ))
    (ha_add : ∀ i : Fin n, ∀ β : Fin r, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ))
    (hb_add : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, -a (I i) - b β ≠ -(k : ℂ)) :
    (((∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))) ^ (n - 1)) *
      mellinBarnesSWBCD .B a b I z =
      (-1 : ℂ) ^ (n * (n - 1) / 2) *
        sinRootProdPos .B (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          (Hypergeometric.eulerThetaOp^[2 * j.1 + 1]) (psiTypeBCD .B a b (I i)) z).det := by
  obtain ⟨hz0, hR0, hzR, hR1⟩ := contour_mid_radius (Or.inr hz_im.ne) hz_norm
  have ha_sub_nat : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℕ, a (I i) - a β ≠ (k : ℂ) :=
    fun i β hβ k ↦ ha_sub i β hβ (k : ℤ)
  let R : ℝ := (‖z‖ + 1) / 2
  set G₀ := (∏ β : Fin r, Complex.Gamma (-a β)) / (∏ β : Fin s, Complex.Gamma (-b β))
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .B n : ℂ)) = 1 := by
    simp [weylGroupOrder_def, Nat.factorial_ne_zero]
  have hrew_sum : mellinBarnesSWBCD .B a b I z =
      G₀ * ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i))) *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i)) *
              z ^ (-a (I i) + (m i : ℂ))).det := by
    have hterm : ∀ m : Fin n → ℕ,
        (rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ)) *
          ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
        ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i))) *
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i)) *
              z ^ (-a (I i) + (m i : ℂ))).det := by
      intro m
      dsimp only [rootGammaInvBCD]
      rw [long_root_gamma_inv_pair (fun i ↦ a (I i)) m]
      have hshort : ∀ i : Fin n,
          (Complex.Gamma (a (I i) - (m i : ℂ)))⁻¹ *
            (Complex.Gamma (-(a (I i) - (m i : ℂ))))⁻¹ =
          (Complex.sin ((Real.pi : ℂ) * a (I i)) / (Real.pi : ℂ)) *
            ((-1 : ℂ) ^ (m i) * (-a (I i) + (m i : ℂ))) := by
        intro i
        rw [gamma_inv_mul_gamma_neg_inv]
        have hsin : Complex.sin ((Real.pi : ℂ) * (a (I i) - (m i : ℂ))) =
            (-1 : ℂ) ^ (m i) * Complex.sin ((Real.pi : ℂ) * a (I i)) := by
          let d : ℤ := -(m i : ℤ)
          have harg : (Real.pi : ℂ) * (a (I i) - (m i : ℂ)) =
              (Real.pi : ℂ) * a (I i) + (d : ℂ) * (Real.pi : ℂ) := by
            simp only [d, Int.cast_neg, Int.cast_natCast]; ring
          rw [harg, sin_pi_add_int]
          dsimp [d]
          rw [_root_.zpow_neg, zpow_natCast, neg_one_pow_inv]
        rw [hsin]
        have hneg : -(a (I i) - (m i : ℂ)) = -a (I i) + (m i : ℂ) := by ring
        rw [hneg]; ring
      simp_rw [hshort]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hprod_B :
          (∏ i : Fin n, (-1 : ℂ) ^ (m i)) *
            (∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
          ∏ i : Fin n,
            ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i) *
              z ^ (-a (I i) + (m i : ℂ))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
      have hdet_row :
          (∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
            (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det =
          (Matrix.of fun j i : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1)).det := by
        rw [← Matrix.det_transpose, ← Matrix.det_mul_row (fun i : Fin n ↦ -a (I i) + (m i : ℂ))]
        congr 1; ext j i; simp only [Matrix.transpose_apply, Matrix.of_apply, pow_succ']
      have hdet_col :
          (Matrix.of fun j i : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1)).det *
            ∏ i : Fin n,
              ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i) *
                z ^ (-a (I i) + (m i : ℂ))) =
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i)) *
              z ^ (-a (I i) + (m i : ℂ))).det := by
        rw [mul_comm, ← Matrix.det_mul_row
          (fun i : Fin n ↦ (-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i) *
            z ^ (-a (I i) + (m i : ℂ)))]
        congr 1; ext j i; simp only [Matrix.of_apply]; ring
      calc (((∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * a (I i)) / (Real.pi : ℂ)) *
              ((∏ i : Fin n, (-1 : ℂ) ^ (m i)) * ∏ i : Fin n, (-a (I i) + (m i : ℂ)))) *
            (sinRootProdPos .D (fun i ↦ a (I i)) * (-1 : ℂ) ^ (n * (n - 1) / 2) *
              (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det)) *
            ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)
        _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) *
              ((∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * a (I i)) / (Real.pi : ℂ)) *
                sinRootProdPos .D (fun i ↦ a (I i)))) *
              (((∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
                  (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
                ((∏ i : Fin n, (-1 : ℂ) ^ (m i)) *
                  ∏ i : Fin n,
                    z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i))) := by
            ring
        _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i))) *
              (((∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
                  (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
                ∏ i : Fin n,
                  ((-1 : ℂ) ^ (m i) * psiSingleBCDCoeff a b (I i) (m i) *
                    z ^ (-a (I i) + (m i : ℂ)))) := by
            rw [hprod_B]; dsimp only [sinRootProdPos]
        _ = _ := by rw [hdet_row, hdet_col]
    rw [mellinBarnesSWBCD_eq_tsum .B a b I hz0 ha_sub ha_add]
    simp only [hweyl, ↓reduceIte, one_mul, G₀]
    simp_rw [hterm]
    rw [tsum_mul_left, ← mul_assoc]
  have hcoeff_sum : ∀ i : Fin n,
      Summable (fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * psiSingleBCDCoeff a b (I i) k‖ * R ^ k) := by
    intro i
    convert summable_psiSingleBCDCoeff a b (I i) (ha_sub_nat i) (hb_sub i) (ha_add i) (hb_add i)
      hR0 hR1 using 3
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hentry_sum : ∀ j i : Fin n,
      Summable (fun k : ℕ ↦
        ‖(-a (I i) + (k : ℂ)) ^ (2 * j.1 + 1) *
          ((-1 : ℂ) ^ k * psiSingleBCDCoeff a b (I i) k *
            z ^ (-a (I i) + (k : ℂ)))‖) := fun j i ↦
    summable_wronskian_entry a (I i) (hcoeff_sum i) hz0 hzR (2 * j.1 + 1)
  have hentry_sum' : ∀ j i : Fin n,
      Summable (fun k : ℕ ↦
        ‖(-a (I i) + (k : ℂ)) ^ (2 * j.1 + 1) *
          ((-1 : ℂ) ^ k * psiSingleBCDCoeff a b (I i) k) *
          z ^ (-a (I i) + (k : ℂ))‖) := by
    intro j i; convert hentry_sum j i using 3; ring
  rw [hrew_sum, tsum_pi_det_eq_det_tsum _ hentry_sum']
  have hGpow : G₀ ^ (n - 1) * G₀ = ∏ _ : Fin n, G₀ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    cases n with | zero => omega | succ m => simp [pow_succ]
  calc G₀ ^ (n - 1) *
        (G₀ * ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i))) *
          (Matrix.of fun j i : Fin n ↦
            ∑' k : ℕ, (-a (I i) + (k : ℂ)) ^ (2 * j.1 + 1) *
              ((-1 : ℂ) ^ k * psiSingleBCDCoeff a b (I i) k) *
              z ^ (-a (I i) + (k : ℂ))).det)
    _ = (-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i)) *
          ((Matrix.of fun j i : Fin n ↦
            ∑' k : ℕ, (-a (I i) + (k : ℂ)) ^ (2 * j.1 + 1) *
              ((-1 : ℂ) ^ k * psiSingleBCDCoeff a b (I i) k) *
              z ^ (-a (I i) + (k : ℂ))).det * ∏ _ : Fin n, G₀) := by
        rw [← hGpow]; ring
    _ = _ := by
        rw [mul_comm _ (∏ _ : Fin n, G₀), ← Matrix.det_mul_row (fun _ : Fin n ↦ G₀),
          ← Matrix.det_transpose]
        congr 2; ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        rw [eulerThetaOp_phase_tsum_of_im_neg hz_im hzR G₀ (hcoeff_sum i)
          (fun _ hw_im ↦ psiTypeBCD_B_eq_mul_tsum a b (I i) (ha_sub i) (ha_add i) hw_im)
          (2 * j.1 + 1)]

/-- **Theorem 3.4 (Type $C_n$)** (Eq. 3.22): Wronskian determinant formula for the type-$C_n$
Mellin--Barnes SW contour integral. -/
theorem mellinBarnesSWBCD_C_eq_wronskian {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz_norm : ‖z‖ < 1)
    (ha_sub : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (hb_sub : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ))
    (ha_add : ∀ i : Fin n, ∀ β : Fin r, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ))
    (hb_add : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, -a (I i) - b β ≠ -(k : ℂ)) :
    mellinBarnesSWBCD .C a b I z =
      (-1 : ℂ) ^ (n * (n - 1) / 2) *
        sinRootProdPos .C (fun i ↦ a (I i)) *
        ((2 : ℂ) ^ n *
          (Matrix.of fun i j : Fin n ↦
            (Hypergeometric.eulerThetaOp^[2 * j.1 + 1]) (psiTypeBCD .C a b (I i)) z).det) := by
  obtain ⟨hz0, hR0, hzR, hR1⟩ := contour_mid_radius hz_slit hz_norm
  have ha_sub_nat : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℕ, a (I i) - a β ≠ (k : ℂ) :=
    fun i β hβ k ↦ ha_sub i β hβ (k : ℤ)
  let R : ℝ := (‖z‖ + 1) / 2
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .C n : ℂ)) = 1 := by
    simp [weylGroupOrder_def, Nat.factorial_ne_zero]
  have hrew_sum : mellinBarnesSWBCD .C a b I z =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .C (fun i ↦ a (I i)) * ((2 : ℂ) ^ n *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det) := by
    have hterm : ∀ m : Fin n → ℕ,
        (rootGammaInvBCD .C (fun i ↦ a (I i) - (m i : ℂ)) *
          ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
        ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .C (fun i ↦ a (I i)) * (2 : ℂ) ^ n) *
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det := by
      intro m
      dsimp only [rootGammaInvBCD]
      rw [long_root_gamma_inv_pair (fun i ↦ a (I i)) m]
      have hlong : ∀ i : Fin n,
          (Complex.Gamma (2 * (a (I i) - (m i : ℂ))))⁻¹ *
            (Complex.Gamma (-2 * (a (I i) - (m i : ℂ))))⁻¹ =
          2 * (Complex.sin ((Real.pi : ℂ) * (2 * a (I i))) / (Real.pi : ℂ)) *
            (-a (I i) + (m i : ℂ)) := by
        intro i
        rw [show -2 * (a (I i) - (m i : ℂ)) = -(2 * (a (I i) - (m i : ℂ))) by ring,
          gamma_inv_mul_gamma_neg_inv]
        have hsin : Complex.sin ((Real.pi : ℂ) * (2 * (a (I i) - (m i : ℂ)))) =
            Complex.sin ((Real.pi : ℂ) * (2 * a (I i))) := by
          let d : ℤ := -((2 * m i : ℕ) : ℤ)
          have harg : (Real.pi : ℂ) * (2 * (a (I i) - (m i : ℂ))) =
              (Real.pi : ℂ) * (2 * a (I i)) + (d : ℂ) * (Real.pi : ℂ) := by
            simp only [d]; push_cast; ring
          rw [harg, sin_pi_add_int]
          dsimp [d]
          rw [_root_.zpow_neg, _root_.zpow_mul, zpow_natCast,
            show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_pow, inv_one, one_mul]
        rw [hsin]
        have hneg : -(2 * (a (I i) - (m i : ℂ))) = 2 * (-a (I i) + (m i : ℂ)) := by ring
        rw [hneg]; ring
      simp_rw [hlong]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hprod_CD :
          (∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
          ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))) :=
        Finset.prod_congr rfl fun i _ ↦ mul_comm _ _
      have hdet_row :
          (∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
            (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det =
          (Matrix.of fun j i : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1)).det := by
        rw [← Matrix.det_transpose, ← Matrix.det_mul_row (fun i : Fin n ↦ -a (I i) + (m i : ℂ))]
        congr 1; ext j i; simp only [Matrix.transpose_apply, Matrix.of_apply, pow_succ']
      have hdet_col :
          (Matrix.of fun j i : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1)).det *
            ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))) =
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1 + 1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det := by
        rw [mul_comm, ← Matrix.det_mul_row
          (fun i : Fin n ↦ psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ)))]
        congr 1; ext j i; simp only [Matrix.of_apply]; ring
      calc (((2 : ℂ) ^ n *
                ∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * (2 * a (I i))) / (Real.pi : ℂ)) *
              ∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
            (sinRootProdPos .D (fun i ↦ a (I i)) * (-1 : ℂ) ^ (n * (n - 1) / 2) *
              (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
            ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)
        _ = (-1 : ℂ) ^ (n * (n - 1) / 2) *
              ((∏ i : Fin n, Complex.sin ((Real.pi : ℂ) * (2 * a (I i))) / (Real.pi : ℂ)) *
                sinRootProdPos .D (fun i ↦ a (I i))) *
              ((2 : ℂ) ^ n *
                (((∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
                    (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
                  ∏ i : Fin n,
                    z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i))) := by
            ring
        _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .C (fun i ↦ a (I i)) * (2 : ℂ) ^ n) *
              (((∏ i : Fin n, (-a (I i) + (m i : ℂ))) *
                  (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
                ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ)))) := by
            rw [hprod_CD]; dsimp only [sinRootProdPos]; ring
        _ = _ := by rw [hdet_row, hdet_col]
    rw [mellinBarnesSWBCD_eq_tsum .C a b I hz0 ha_sub ha_add]
    simp only [hweyl,
      show (ClassicalRootType.C = ClassicalRootType.B) = False by decide, ↓reduceIte, one_mul]
    simp_rw [hterm]
    rw [tsum_mul_left]; ring
  have hentry_sum : ∀ j i : Fin n,
      Summable (fun k : ℕ ↦
        ‖(-a (I i) + (k : ℂ)) ^ (2 * j.1 + 1) *
          psiSingleBCDCoeff a b (I i) k * z ^ (-a (I i) + (k : ℂ))‖) := by
    intro j i
    convert summable_wronskian_entry a (I i)
      (summable_psiSingleBCDCoeff a b (I i) (ha_sub_nat i) (hb_sub i) (ha_add i) (hb_add i)
        hR0 hR1)
      hz0 hzR (2 * j.1 + 1) using 3
    ring
  rw [hrew_sum, tsum_pi_det_eq_det_tsum _ hentry_sum, ← Matrix.det_transpose]
  congr 3; ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact (wronskian_BCD_series_eval a b (I i) (ha_sub i) (hb_sub i) (ha_add i) (hb_add i)
    hz_slit hz_norm (2 * j.1 + 1)).symm

/-- **Theorem 3.4 (Type $D_n$)** (Eq. 3.22): Wronskian determinant formula for the type-$D_n$
Mellin--Barnes SW contour integral ($n \ge 1$). -/
theorem mellinBarnesSWBCD_D_eq_wronskian {r s n : ℕ} (hn : 1 ≤ n)
    (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz_norm : ‖z‖ < 1)
    (ha_sub : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (hb_sub : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ))
    (ha_add : ∀ i : Fin n, ∀ β : Fin r, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ))
    (hb_add : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, -a (I i) - b β ≠ -(k : ℂ)) :
    mellinBarnesSWBCD .D a b I z =
      (-1 : ℂ) ^ (n * (n - 1) / 2) *
        sinRootProdPos .D (fun i ↦ a (I i)) *
        ((2 : ℂ) *
          (Matrix.of fun i j : Fin n ↦
            (Hypergeometric.eulerThetaOp^[2 * j.1]) (psiTypeBCD .D a b (I i)) z).det) := by
  obtain ⟨hz0, hR0, hzR, hR1⟩ := contour_mid_radius hz_slit hz_norm
  have ha_sub_nat : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℕ, a (I i) - a β ≠ (k : ℂ) :=
    fun i β hβ k ↦ ha_sub i β hβ (k : ℤ)
  let R : ℝ := (‖z‖ + 1) / 2
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .D n : ℂ)) = 2 := by
    simp only [weylGroupOrder_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [hfac, hpow]
  have hrew_sum : mellinBarnesSWBCD .D a b I z =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .D (fun i ↦ a (I i)) * ((2 : ℂ) *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det) := by
    have hterm : ∀ m : Fin n → ℕ,
        (rootGammaInvBCD .D (fun i ↦ a (I i) - (m i : ℂ)) *
          ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
        ((-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .D (fun i ↦ a (I i))) *
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det := by
      intro m
      dsimp only [rootGammaInvBCD]
      rw [long_root_gamma_inv_pair (fun i ↦ a (I i)) m]
      have hprod_CD :
          (∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
          ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))) :=
        Finset.prod_congr rfl fun i _ ↦ mul_comm _ _
      have hdet_col :
          (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det *
            ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))) =
          (Matrix.of fun j i : Fin n ↦
            (-a (I i) + (m i : ℂ)) ^ (2 * j.1) *
              psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ))).det := by
        rw [← Matrix.det_transpose, mul_comm, ← Matrix.det_mul_row
          (fun i : Fin n ↦ psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ)))]
        congr 1; ext j i; simp only [Matrix.transpose_apply, Matrix.of_apply]; ring
      calc (sinRootProdPos .D (fun i ↦ a (I i)) * (-1 : ℂ) ^ (n * (n - 1) / 2) *
            (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det) *
            ∏ i : Fin n, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)
        _ = (-1 : ℂ) ^ (n * (n - 1) / 2) * sinRootProdPos .D (fun i ↦ a (I i)) *
              ((Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ (2 * j.1)).det *
                ∏ i : Fin n, (psiSingleBCDCoeff a b (I i) (m i) * z ^ (-a (I i) + (m i : ℂ)))) := by
            rw [hprod_CD]; ring
        _ = _ := by rw [hdet_col]
    rw [mellinBarnesSWBCD_eq_tsum .D a b I hz0 ha_sub ha_add]
    simp only [hweyl,
      show (ClassicalRootType.D = ClassicalRootType.B) = False by decide, ↓reduceIte]
    simp_rw [hterm]
    rw [tsum_mul_left]; ring
  have hentry_sum : ∀ j i : Fin n,
      Summable (fun k : ℕ ↦
        ‖(-a (I i) + (k : ℂ)) ^ (2 * j.1) *
          psiSingleBCDCoeff a b (I i) k * z ^ (-a (I i) + (k : ℂ))‖) := by
    intro j i
    convert summable_wronskian_entry a (I i)
      (summable_psiSingleBCDCoeff a b (I i) (ha_sub_nat i) (hb_sub i) (ha_add i) (hb_add i)
        hR0 hR1)
      hz0 hzR (2 * j.1) using 3
    ring
  rw [hrew_sum, tsum_pi_det_eq_det_tsum _ hentry_sum, ← Matrix.det_transpose]
  congr 3; ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact (wronskian_BCD_series_eval a b (I i) (ha_sub i) (hb_sub i) (ha_add i) (hb_add i)
    hz_slit hz_norm (2 * j.1)).symm

private lemma complex_ne_intCast_of_abs_re {w : ℂ} (h0 : w.re ≠ 0) (h1 : |w.re| < 1) (k : ℤ) :
    w ≠ (k : ℂ) := by
  intro hk
  have hre : w.re = (k : ℝ) := by rw [hk, Complex.intCast_re]
  have habs : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp (hre ▸ h1)
  have h1' : -1 < k := by exact_mod_cast habs.1
  have h2' : k < 1 := by exact_mod_cast habs.2
  exact h0 (by simp [hre, (by omega : k = 0)])

/-- Non-vacuity witness for `mellinBarnesSWBCD_B_eq_wronskian` at rank $n = 2$ ($r = 2$, $s = 0$),
with separated parameters $a = (1/4, 3/8)$ satisfying all additive and subtractive pole-separation
hypotheses and $z = -\mathrm{i}/2$. -/
theorem mellinBarnesSWBCD_B_eq_wronskian_nonvacuity :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let z : ℂ := -Complex.I / 2
    ((1 ≤ 2 ∧ z.im < 0 ∧ ‖z‖ < 1 ∧
      (∀ i : Fin 2, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ)) ∧
      (∀ i : Fin 2, ∀ β : Fin 0, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ)) ∧
      (∀ i : Fin 2, ∀ β : Fin 2, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ)) ∧
      (∀ i : Fin 2, ∀ β : Fin 0, ∀ k : ℕ, -a (I i) - b β ≠ -(k : ℂ))) ∧
    (((∏ β : Fin 2, Complex.Gamma (-a β)) /
        (∏ β : Fin 0, Complex.Gamma (-b β))) ^ (2 - 1)) *
      mellinBarnesSWBCD .B a b I z =
      (-1 : ℂ) ^ (2 * (2 - 1) / 2) *
        sinRootProdPos .B (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin 2 ↦
          (Hypergeometric.eulerThetaOp^[2 * j.1 + 1]) (psiTypeBCD .B a b (I i)) z).det) := by
  intro a b I z
  have hn : 1 ≤ 2 := by omega
  have hz_im : z.im < 0 := by
    dsimp [z]
    simp only [Complex.div_ofNat_im, Complex.neg_im, Complex.I_im]
    norm_num
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have ha_sub : ∀ i : Fin 2, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ) := by
    intro i β hne k
    fin_cases i <;> fin_cases β
    all_goals first
      | exact absurd rfl hne
      | exact complex_ne_intCast_of_abs_re (by dsimp [a, I]; norm_num)
          (by dsimp [a, I]; norm_num) k
  have hb_sub : ∀ i : Fin 2, ∀ β : Fin 0, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ) :=
    fun _ β ↦ Fin.elim0 β
  have ha_add : ∀ i : Fin 2, ∀ β : Fin 2, ∀ k : ℕ, -a (I i) - a β ≠ -(k : ℂ) := by
    intro i β k
    rw [← Int.cast_natCast, ← Int.cast_neg]
    fin_cases i <;> fin_cases β
    all_goals
      refine complex_ne_intCast_of_abs_re ?_ ?_ (-(k : ℤ))
      · dsimp [a, I]; norm_num
      · dsimp [a, I]; norm_num
  have hb_add : ∀ i : Fin 2, ∀ β : Fin 0, ∀ k : ℕ, -a (I i) - b β ≠ -(k : ℂ) :=
    fun _ β ↦ Fin.elim0 β
  exact ⟨⟨hn, hz_im, hz_norm, ha_sub, hb_sub, ha_add, hb_add⟩,
    mellinBarnesSWBCD_B_eq_wronskian hn a b I hz_im hz_norm ha_sub hb_sub ha_add hb_add⟩

end Papers.arxiv_2603_12438
