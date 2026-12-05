module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16886.Stepsizes
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sublinear Convergence Guarantees for Monotone Variational Inequalities

Ergodic $O(1/K)$ restricted-gap convergence guarantees for the Extragradient (EG) and Past
Extragradient (PEG) methods on constrained monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
variational inequalities, together with unconstrained $1$-symmetric PEG best-iterate operator-norm
rates and refined guarantees free of exponential dependence on $\|x_0 - x^*\|$, formalized under
standard Lean axioms.

## Main declarations

- **Monotone Extragradient convergence**: `eg_monotone_norm_sub_sq_succ_le`,
  `eg_monotone_norm_sub_le`, `eg_monotone_half_step_sq_le`,
  `eg_monotone_extrap_mem_restrictedSet`, `eg_monotone_norm_x0_sub_sq_le`,
  `eg_monotone_convergence`.
- **Monotone Past Extragradient convergence**: `peg_monotone_lyapunov_succ_le`,
  `peg_monotone_lyapunov_le`, `peg_monotone_extrap_mem_restrictedSet`,
  `peg_monotone_norm_x0_sub_sq_le`, `peg_monotone_convergence`.
- **Unconstrained monotone Past Extragradient refinement**:
  `existsUnique_nu_peg_monotone_unconstrained`, `peg_monotone_unconstrained_min_gamma_sq_le`,
  `peg_monotone_unconstrained_min_sq_le`, `peg_monotone_unconstrained_min_le_no_exp`.

## Source correspondence

Formalizes `arXiv:2610.16886v1` (`main.tex`, Section 3.1 &
Appendix E.1, lines 490--536 and 1253--1441):
- Theorem 3.1 (`\label{thm: EG monotone}`, `main.tex:499-505, 1255-1321`):
  `eg_monotone_norm_sub_sq_succ_le`,
  `eg_monotone_norm_sub_le`, `eg_monotone_half_step_sq_le`,
  `eg_monotone_extrap_mem_restrictedSet`, `eg_monotone_norm_x0_sub_sq_le`,
  `eg_monotone_convergence`.
- Theorem 3.2 (`\label{thm: popov monotone}`, `main.tex:510-516, 1323-1376`):
  `peg_monotone_lyapunov_succ_le`, `peg_monotone_lyapunov_le`,
  `peg_monotone_extrap_mem_restrictedSet`, `peg_monotone_norm_x0_sub_sq_le`,
  `peg_monotone_convergence`.
- Corollary 3.3 (`\label{cor: popov monotone}`,
  `main.tex:525-534, 1378-1440`): `existsUnique_nu_peg_monotone_unconstrained`,
  `peg_monotone_unconstrained_min_gamma_sq_le`, `peg_monotone_unconstrained_min_sq_le`,
  `peg_monotone_unconstrained_min_le_no_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open Finset GameTheory MonotoneOperator Set
open scoped RealInnerProductSpace

/-! ### Auxiliary Scalar and Telescoping Lemmas -/

private lemma one_sub_cNu_sq_pos {α ν : ℝ} (hν : 0 < ν) (hcNu : cNu α ν < 1) :
    0 < 1 - cNu α ν ^ 2 := by
  have hc0 : 0 ≤ cNu α ν := cNu_nonneg hν.le
  nlinarith

private lemma one_sub_four_cNu_sq_nonneg {α ν : ℝ} (hν : 0 < ν) (hcNu : cNu α ν ≤ 1 / 2) :
    0 ≤ 1 - 4 * cNu α ν ^ 2 := by
  have hc0 : 0 ≤ cNu α ν := cNu_nonneg hν.le
  nlinarith

private lemma sum_range_le_of_step {a g : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, g k ≤ a k - a (k + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, g k ≤ a 0 := by
  have htel : ∑ k ∈ Finset.range K, g k ≤ a 0 - a K := by
    induction K with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      linarith [hstep m]
  linarith [ha K]

private lemma sum_gamma_pos_of_lower_bound {γ : ℕ → ℝ} {ugamma : ℝ} {K : ℕ}
    (hK : 0 < K) (hug : 0 < ugamma) (hγ : ∀ k, ugamma ≤ γ k) :
    0 < ∑ k ∈ Finset.range K, γ k := by
  have hKug_pos : 0 < (K : ℝ) * ugamma := by positivity
  have hle : (K : ℝ) * ugamma ≤ ∑ k ∈ Finset.range K, γ k := by
    calc
      (K : ℝ) * ugamma = ∑ _k ∈ Finset.range K, ugamma := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, γ k := Finset.sum_le_sum fun k _ ↦ hγ k
  exact hKug_pos.trans_le hle

/-! ### Monotone Extragradient Convergence -/

section EGMonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step Extragradient contraction relative to a variational inequality solution $x^*$:
$\|x_{k+1} - x^*\|^2 \le \|x_k - x^*\|^2 - (1 - C_\nu^2) \|x_k - \hat{x}_k\|^2$. -/
theorem eg_monotone_norm_sub_sq_succ_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - xStar‖ ^ 2 ≤
      ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 -
        (1 - cNu α ν ^ 2) *
          ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
            egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by
  have hν1 : ν < 1 := nu_lt_one_of_cNu_lt_one hν hcNu
  have hdesc := eg_monotone_descent hne hcomp hconv hF hmono hx0 hxStar.mem hν hν1 k
  have hγ_nn :=
    egGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hF.L1_nonneg hν.le F x0 k
  have hin_nn : 0 ≤ ⟪F xStar, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ :=
    hxStar.inner_nonneg (egExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k)
  have hterm_nn :
      0 ≤ 2 * egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F xStar, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ := by positivity
  linarith

/-- Boundedness $\|x_k - x^*\| \le \|x_0 - x^*\|$ of Extragradient iterates for monotone
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators when $C_\nu < 1$. -/
theorem eg_monotone_norm_sub_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖ := by
  have h1c : 0 < 1 - cNu α ν ^ 2 := one_sub_cNu_sq_pos hν hcNu
  have hsq : ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ m ihm =>
      have hstep :=
        eg_monotone_norm_sub_sq_succ_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu m
      have hhalf_nn :
          0 ≤ (1 - cNu α ν ^ 2) *
            ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 m -
              egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 m‖ ^ 2 := by positivity
      linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Half-step displacement bound $\|x_k - \hat{x}_k\|^2 \le \|x_0 - x^*\|^2 / (1 - C_\nu^2)$ for
monotone Extragradient iterates when $C_\nu < 1$. -/
theorem eg_monotone_half_step_sq_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
        egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 ≤
      ‖x0 - xStar‖ ^ 2 / (1 - cNu α ν ^ 2) := by
  have h1c : 0 < 1 - cNu α ν ^ 2 := one_sub_cNu_sq_pos hν hcNu
  have hstep := eg_monotone_norm_sub_sq_succ_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu k
  have hxk := eg_monotone_norm_sub_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu k
  have hxk_sq :
      ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar)]
  have hnext_nn :
      0 ≤ ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - xStar‖ ^ 2 := sq_nonneg _
  rw [le_div_iff₀ h1c, mul_comm]
  linarith

/-- Every extrapolated Extragradient iterate $\hat{x}_k$ belongs to the restricted ball
`egRestrictedSet U xStar x0 (cNu α ν)` when $C_\nu < 1$. -/
theorem eg_monotone_extrap_mem_restrictedSet {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (k : ℕ) :
    egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ egRestrictedSet U xStar x0 (cNu α ν) := by
  rw [mem_egRestrictedSet_iff]
  refine ⟨egExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k, ?_⟩
  let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHat := egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  have h1c : 0 < 1 - cNu α ν ^ 2 := one_sub_cNu_sq_pos hν hcNu
  let β := Real.sqrt (1 - cNu α ν ^ 2)
  have hβ : 0 < β := Real.sqrt_pos.mpr h1c
  have hβ_sq : β ^ 2 = 1 - cNu α ν ^ 2 := Real.sq_sqrt h1c.le
  have hyoung := norm_add_sq_le_young (xk - xStar) (xHat - xk) hβ
  rw [show (xk - xStar) + (xHat - xk) = xHat - xStar by abel, norm_sub_rev xHat xk] at hyoung
  have hxk := eg_monotone_norm_sub_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu k
  have hxk_sq : ‖xk - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (xk - xStar)]
  have hhalf : ‖xk - xHat‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 / β ^ 2 := by
    rw [hβ_sq]
    exact eg_monotone_half_step_sq_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu k
  have hcomb :
      (1 + β⁻¹) * ‖xk - xStar‖ ^ 2 + (1 + β) * ‖xk - xHat‖ ^ 2 ≤
        ((1 + β⁻¹) + (1 + β) / β ^ 2) * ‖x0 - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hxk_sq (show 0 ≤ 1 + β⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 1 + β by positivity)
    linarith [show (1 + β) * (‖x0 - xStar‖ ^ 2 / β ^ 2) =
      ((1 + β) / β ^ 2) * ‖x0 - xStar‖ ^ 2 by ring]
  have hid : (1 + β⁻¹) + (1 + β) / β ^ 2 = (1 + 1 / β) ^ 2 := by
    field_simp [hβ.ne']; ring
  exact hyoung.trans (hid ▸ hcomb)

/-- Diameter bound $\|x_0 - y\|^2 \le (2 + (1 - C_\nu^2)^{-1/2})^2 \|x_0 - x^*\|^2$ over the
Extragradient restricted set when $0 < \nu$ and $C_\nu < 1$. -/
theorem eg_monotone_norm_x0_sub_sq_le {U : Set E} (xStar x0 : E) {α ν : ℝ}
    (hν : 0 < ν) (hcNu : cNu α ν < 1) :
    ∀ y ∈ egRestrictedSet U xStar x0 (cNu α ν),
      ‖x0 - y‖ ^ 2 ≤ (2 + 1 / Real.sqrt (1 - cNu α ν ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  intro y hy
  have hy_sq := (mem_egRestrictedSet_iff.mp hy).2
  have hs_pos : 0 < Real.sqrt (1 - cNu α ν ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_cNu_sq_pos hν hcNu)
  let r := 1 + 1 / Real.sqrt (1 - cNu α ν ^ 2)
  have hr_pos : 0 < r := add_pos zero_lt_one (one_div_pos.mpr hs_pos)
  have hyoung := norm_add_sq_le_young (x0 - xStar) (xStar - y) (inv_pos.mpr hr_pos)
  rw [show (x0 - xStar) + (xStar - y) = x0 - y by abel, inv_inv, norm_sub_rev xStar y] at hyoung
  have hcomb :
      (1 + r) * ‖x0 - xStar‖ ^ 2 + (1 + r⁻¹) * ‖y - xStar‖ ^ 2 ≤
        ((1 + r) + (1 + r⁻¹) * r ^ 2) * ‖x0 - xStar‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hy_sq (show 0 ≤ 1 + r⁻¹ by positivity)
    linarith [show (1 + r⁻¹) * (r ^ 2 * ‖x0 - xStar‖ ^ 2) =
      ((1 + r⁻¹) * r ^ 2) * ‖x0 - xStar‖ ^ 2 by ring]
  have hid : (1 + r) + (1 + r⁻¹) * r ^ 2 = (2 + 1 / Real.sqrt (1 - cNu α ν ^ 2)) ^ 2 := by
    have h1 : (1 + r) + (1 + r⁻¹) * r ^ 2 = (1 + r) ^ 2 := by
      field_simp [hr_pos.ne']; ring
    rw [h1]; dsimp only [r]; ring
  exact hyoung.trans (hid ▸ hcomb)

/-- Ergodic $O(1/K)$ restricted-gap convergence guarantee for the Extragradient method on
monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities when $0 < \nu$ and
$C_\nu < 1$. -/
theorem eg_monotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E} {K : ℕ}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hL₁ : 0 < L₁) (hdenom : 0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (hK : 0 < K) :
    ergodicAvg (egGamma U hne hcomp hconv α L₀ L₁ ν F x0)
        (egExtrap U hne hcomp hconv α L₀ L₁ ν F x0) K ∈
      egRestrictedSet U xStar x0 (cNu α ν) ∧
    restrictedGap F (egRestrictedSet U xStar x0 (cNu α ν))
        (ergodicAvg (egGamma U hne hcomp hconv α L₀ L₁ ν F x0)
          (egExtrap U hne hcomp hconv α L₀ L₁ ν F x0) K) ≤
      (2 + 1 / Real.sqrt (1 - cNu α ν ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 /
        (2 * egLowerGamma α L₀ L₁ ν F x0 xStar * (K : ℝ)) := by
  let γ := egGamma U hne hcomp hconv α L₀ L₁ ν F x0
  let z := egExtrap U hne hcomp hconv α L₀ L₁ ν F x0
  let B := egRestrictedSet U xStar x0 (cNu α ν)
  let ugamma := egLowerGamma α L₀ L₁ ν F x0 xStar
  have hν1 : ν < 1 := nu_lt_one_of_cNu_lt_one hν hcNu
  have h1c : 0 < 1 - cNu α ν ^ 2 := one_sub_cNu_sq_pos hν hcNu
  have hbdd := eg_monotone_norm_sub_le hne hcomp hconv hF hmono hx0 hxStar hν hcNu
  have hug : 0 < ugamma :=
    egLowerGamma_pos hF.alpha_le_one hF.L0_nonneg hL₁ hν
      (hdenom.imp_right fun h ↦ h xStar hxStar.mem)
  have hγ_lb : ∀ k, ugamma ≤ γ k :=
    eg_stepsize_lower_bound hne hcomp hconv hF hx0 hxStar.mem hL₁ hdenom hν hbdd
  have hzBar : ergodicAvg γ z K ∈ B :=
    ergodicAvg_mem_of_convex (convex_egRestrictedSet hconv xStar x0 (cNu α ν))
      (fun k _ ↦ hug.le.trans (hγ_lb k)) (sum_gamma_pos_of_lower_bound hK hug hγ_lb)
      (fun k _ ↦ eg_monotone_extrap_mem_restrictedSet hne hcomp hconv hF hmono hx0 hxStar hν
        hcNu k)
  refine ⟨hzBar, ?_⟩
  let M := (2 + 1 / Real.sqrt (1 - cNu α ν ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 / 2
  have hM : ∀ y ∈ B, ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ ≤ M := by
    intro y hyB
    have hyU : y ∈ U := (mem_egRestrictedSet_iff.mp hyB).1
    have htel : ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ ≤ ‖x0 - y‖ ^ 2 / 2 := by
      have h0 :
          ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 0 - y‖ ^ 2 / 2 = ‖x0 - y‖ ^ 2 / 2 := by simp
      rw [← h0]
      refine sum_range_le_of_step
        (a := fun k ↦ ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - y‖ ^ 2 / 2)
        (fun k ↦ by positivity) (fun k ↦ ?_) K
      have hd := eg_monotone_descent hne hcomp hconv hF hmono hx0 hyU hν hν1 k
      have hhalf_nn :
          0 ≤ (1 - cNu α ν ^ 2) *
            ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - z k‖ ^ 2 := by positivity
      linarith
    have hsup := eg_monotone_norm_x0_sub_sq_le (U := U) xStar x0 hν hcNu y hyB
    dsimp only [M]
    linarith
  have hgap := restrictedGap_ergodicAvg_le hK hug (fun k _ ↦ hγ_lb k) hzBar hM
  exact hgap.trans_eq (by dsimp only [M, ugamma]; rw [div_div]; ring)

end EGMonotone

/-! ### Monotone Past Extragradient Convergence -/

section PEGMonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step Past Extragradient Lyapunov descent relative to a variational inequality solution
$x^*$: $R_{k+1}(x^*) \le R_k(x^*) - (1 - 4 C_\nu^2)(\|x_k - \hat{x}_k\|^2 +
\|x_k - \hat{x}_{k-1}\|^2)$. -/
theorem peg_monotone_lyapunov_succ_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (k + 1) ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k -
        (1 - 4 * cNu α ν ^ 2) *
          ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
            pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
        (1 - 4 * cNu α ν ^ 2) *
          ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
            pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by
  have hd := peg_monotone_descent hne hcomp hconv hF hL₁ hmono hx0 hxStar.mem hν k
  have hγ_nn :=
    pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 k
  have hin_nn : 0 ≤ ⟪F xStar, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ :=
    hxStar.inner_nonneg (pegExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k)
  have hterm_nn :
      0 ≤ 2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F xStar, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ := by positivity
  linarith

/-- Uniform Lyapunov bound $R_k(x^*) \le R_0(x^*)$ for monotone Past Extragradient iterates when
$L_1 > 0$, $\nu > 0$, and $C_\nu \le 1 / 2$. -/
theorem peg_monotone_lyapunov_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν ≤ 1 / 2) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0 := by
  have h1c : 0 ≤ 1 - 4 * cNu α ν ^ 2 := one_sub_four_cNu_sq_nonneg hν hcNu
  induction k with
  | zero => exact le_rfl
  | succ m ihm =>
    have hstep :=
      peg_monotone_lyapunov_succ_le hne hcomp hconv hF hL₁ hmono hx0 hxStar hν m
    have ht1 :
        0 ≤ (1 - 4 * cNu α ν ^ 2) *
          ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 m -
            pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 m‖ ^ 2 := by positivity
    have ht2 :
        0 ≤ (1 - 4 * cNu α ν ^ 2) *
          ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 m -
            pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 m‖ ^ 2 := by positivity
    linarith

/-- Every extrapolated Past Extragradient iterate $\hat{x}_k$ belongs to
`pegRestrictedSet U xStar x0` when $L_1 > 0$, $\nu > 0$, and $C_\nu \le 1 / 2$. -/
theorem peg_monotone_extrap_mem_restrictedSet {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hcNu : cNu α ν ≤ 1 / 2) (k : ℕ) :
    pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ pegRestrictedSet U xStar x0 := by
  rw [mem_pegRestrictedSet_iff]
  refine ⟨pegExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k, ?_⟩
  have hR := peg_monotone_lyapunov_le hne hcomp hconv hF hL₁ hmono hx0 hxStar hν hcNu
  simpa using pegPrevExtrap_norm_sub_sq_le hne hcomp hconv hR (k + 1)

/-- Diameter bound $\|x_0 - y\|^2 \le (3 + 2 \sqrt{2}) \|x_0 - x^*\|^2$ over
`pegRestrictedSet U xStar x0`. -/
theorem peg_monotone_norm_x0_sub_sq_le {U : Set E} (xStar x0 : E) :
    ∀ y ∈ pegRestrictedSet U xStar x0,
      ‖x0 - y‖ ^ 2 ≤ (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 := by
  intro y hy
  have hy_sq := (mem_pegRestrictedSet_iff.mp hy).2
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let β := 1 / Real.sqrt 2
  have hβ : 0 < β := one_div_pos.mpr hs2
  have hyoung := norm_add_sq_le_young (x0 - xStar) (xStar - y) hβ
  rw [show (x0 - xStar) + (xStar - y) = x0 - y by abel, norm_sub_rev xStar y] at hyoung
  have hcomb :
      (1 + β⁻¹) * ‖x0 - xStar‖ ^ 2 + (1 + β) * ‖y - xStar‖ ^ 2 ≤
        ((1 + β⁻¹) + 2 * (1 + β)) * ‖x0 - xStar‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hy_sq (show 0 ≤ 1 + β by positivity)
    linarith
  have hid : (1 + β⁻¹) + 2 * (1 + β) = 3 + 2 * Real.sqrt 2 := by
    dsimp only [β]
    field_simp [hs2.ne']
    nlinarith [Real.sq_sqrt zero_le_two]
  exact hyoung.trans (hid ▸ hcomb)

/-- Ergodic $O(1/K)$ restricted-gap convergence guarantee for the Past Extragradient method on
monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities when $0 < \nu$ and
$C_\nu \le 1 / 2$. -/
theorem peg_monotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E} {K : ℕ}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hL₁ : 0 < L₁) (hdenom : 0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0)
    (hν : 0 < ν) (hcNu : cNu α ν ≤ 1 / 2) (hK : 0 < K) :
    ergodicAvg (pegGamma U hne hcomp hconv α L₀ L₁ ν F x0)
        (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0) K ∈
      pegRestrictedSet U xStar x0 ∧
    restrictedGap F (pegRestrictedSet U xStar x0)
        (ergodicAvg (pegGamma U hne hcomp hconv α L₀ L₁ ν F x0)
          (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0) K) ≤
      (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 /
        (2 * pegLowerGamma α L₀ L₁ ν F x0 xStar * (K : ℝ)) := by
  let γ := pegGamma U hne hcomp hconv α L₀ L₁ ν F x0
  let z := pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0
  let B := pegRestrictedSet U xStar x0
  let ugamma := pegLowerGamma α L₀ L₁ ν F x0 xStar
  have hcNu1 : cNu α ν < 1 := by linarith
  have h1c : 0 ≤ 1 - 4 * cNu α ν ^ 2 := one_sub_four_cNu_sq_nonneg hν hcNu
  have hR := peg_monotone_lyapunov_le hne hcomp hconv hF hL₁ hmono hx0 hxStar hν hcNu
  have hug : 0 < ugamma :=
    pegLowerGamma_pos hF.alpha_le_one hF.L0_nonneg hL₁ hν hcNu1
      (hdenom.imp_right fun h ↦ h xStar hxStar.mem)
  have hγ_lb : ∀ k, ugamma ≤ γ k :=
    peg_stepsize_lower_bound hne hcomp hconv hF hL₁ hx0 hxStar.mem hdenom hν hcNu1 hR
  have hzBar : ergodicAvg γ z K ∈ B :=
    ergodicAvg_mem_of_convex (convex_pegRestrictedSet hconv xStar x0)
      (fun k _ ↦ hug.le.trans (hγ_lb k)) (sum_gamma_pos_of_lower_bound hK hug hγ_lb)
      (fun k _ ↦ peg_monotone_extrap_mem_restrictedSet hne hcomp hconv hF hL₁ hmono hx0 hxStar
        hν hcNu k)
  refine ⟨hzBar, ?_⟩
  let M := (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 / 2
  have hM : ∀ y ∈ B, ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ ≤ M := by
    intro y hyB
    have hyU : y ∈ U := (mem_pegRestrictedSet_iff.mp hyB).1
    have htel : ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ ≤ ‖x0 - y‖ ^ 2 / 2 := by
      have h0 : pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y 0 / 2 = ‖x0 - y‖ ^ 2 / 2 := by
        simp
      rw [← h0]
      refine sum_range_le_of_step
        (a := fun k ↦ pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y k / 2)
        (fun k ↦ by rw [pegLyapunov_def]; positivity) (fun k ↦ ?_) K
      have hd := peg_monotone_descent hne hcomp hconv hF hL₁ hmono hx0 hyU hν k
      have ht1 :
          0 ≤ (1 - 4 * cNu α ν ^ 2) *
            ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - z k‖ ^ 2 := by positivity
      have ht2 :
          0 ≤ (1 - 4 * cNu α ν ^ 2) *
            ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
              pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by positivity
      linarith
    have hsup := peg_monotone_norm_x0_sub_sq_le (U := U) xStar x0 y hyB
    dsimp only [M]
    linarith
  have hgap := restrictedGap_ergodicAvg_le hK hug (fun k _ ↦ hγ_lb k) hzBar hM
  exact hgap.trans_eq (by dsimp only [M, ugamma]; rw [div_div]; ring)

end PEGMonotone

/-! ### Unconstrained Monotone Past Extragradient Refinement -/

section PEGUnconstrained

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma inv_two_sqrt_two_le_half : (1 : ℝ) / (2 * Real.sqrt 2) ≤ 1 / 2 := by
  have hs : 1 < Real.sqrt 2 := one_lt_sqrt_two
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  rw [div_le_div_iff₀ hpos two_pos]
  linarith

/-- Existence and uniqueness of the stepsize parameter $\nu > 0$ satisfying
$\nu e^\nu = \frac{1}{2\sqrt{2}}$. -/
theorem existsUnique_nu_peg_monotone_unconstrained :
    ∃! ν : ℝ, 0 < ν ∧ ν * Real.exp ν = 1 / (2 * Real.sqrt 2) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.exp x
  let c : ℝ := 1 / (2 * Real.sqrt 2)
  have hsmono : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b hb hab
    dsimp only [f]
    have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    calc
      a * Real.exp a ≤ a * Real.exp b := mul_le_mul_of_nonneg_left hexp.le ha
      _ < b * Real.exp b := mul_lt_mul_of_pos_right hab (Real.exp_pos b)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le_one : c ≤ 1 := inv_two_sqrt_two_le_half.trans (by norm_num)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 1 ≤ f 1 := by
    dsimp only [f]
    simp
  have hcont : Continuous f := by fun_prop
  have hmem : c ∈ f '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hcont.continuousOn
      ⟨by rw [hf0]; exact hc_pos.le, hc_le_one.trans hf1⟩
  rcases hmem with ⟨ν, ⟨hν0, _⟩, hν_eq⟩
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν0 with rfl | hpos
    · exfalso; rw [hf0] at hν_eq; linarith
    · exact hpos
  refine ⟨ν, ⟨hν_pos, hν_eq⟩, ?_⟩
  rintro ν' ⟨hν'_pos, hν'_eq⟩
  exact hsmono.injOn hν'_pos.le hν_pos.le (hν'_eq.trans hν_eq.symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma peg_unconstrained_sum_gamma_sq_le {L₀ L₁ ν : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn Set.univ F)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hL₁ : 0 < L₁) (hν_pos : 0 < ν) (hν_eq : ν * Real.exp ν = 1 / (2 * Real.sqrt 2))
    (x0 : E) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        pegGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            1 L₀ L₁ ν F x0 k ^ 2 *
        ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k)‖ ^ 2 ≤
      2 * ‖x0 - xStar‖ ^ 2 := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hc_coeff : 1 - 4 * cNu 1 ν ^ 2 = 1 / 2 := by
    rw [cNu_of_eq_one rfl, hν_eq]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs_ne]
    nlinarith
  have h0 :
      2 * pegLyapunov Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 xStar 0 =
        2 * ‖x0 - xStar‖ ^ 2 := by simp
  rw [← h0]
  refine sum_range_le_of_step
    (a := fun k ↦ 2 * pegLyapunov Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 xStar k)
    (fun k ↦ by rw [pegLyapunov_def]; positivity) (fun k ↦ ?_) (K + 1)
  have hstep :=
    peg_monotone_lyapunov_succ_le hne hcomp hconv hF hL₁ hmono (Set.mem_univ x0) hxStar hν_pos k
  rw [hc_coeff] at hstep
  let γk := pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  let xk := pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  let xPrev := pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  have hγ_nn : 0 ≤ γk :=
    pegGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁.le hν_pos.le F x0 k
  have hhalf_eq :
      ‖xk - pegExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k‖ ^ 2 =
        γk ^ 2 * ‖F xPrev‖ ^ 2 := by
    rw [pegExtrap_def]
    have hp : hilbertProjection Set.univ hne hcomp hconv (xk - γk • F xPrev) =
        xk - γk • F xPrev := hilbertProjection_univ_eq _
    rw [hp, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγ_nn, mul_pow]
  rw [hhalf_eq] at hstep
  have hprev_nn : 0 ≤ ‖xk - xPrev‖ ^ 2 := sq_nonneg _
  linarith

/-- Best-iterate weighted squared operator-norm bound
$(K + 1) \min_{0 \le k \le K} \gamma_k^2 \|F(\hat{x}_{k-1})\|^2 \le 2 \|x_0 - x^*\|^2$ for
unconstrained $1$-symmetric monotone Past Extragradient when $\nu e^\nu = \frac{1}{2\sqrt{2}}$. -/
theorem peg_monotone_unconstrained_min_gamma_sq_le {L₀ L₁ ν : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn Set.univ F)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hL₁ : 0 < L₁) (hν_pos : 0 < ν) (hν_eq : ν * Real.exp ν = 1 / (2 * Real.sqrt 2))
    (x0 : E) (K : ℕ) :
    ((K : ℝ) + 1) *
        (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun k ↦
            pegGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
                1 L₀ L₁ ν F x0 k ^ 2 *
              ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
                1 L₀ L₁ ν F x0 k)‖ ^ 2) ≤
      2 * ‖x0 - xStar‖ ^ 2 := by
  let g : ℕ → ℝ := fun k ↦
    pegGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        1 L₀ L₁ ν F x0 k ^ 2 *
      ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        1 L₀ L₁ ν F x0 k)‖ ^ 2
  let m := (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one g
  have hle_sum : ((K : ℝ) + 1) * m ≤ ∑ k ∈ Finset.range (K + 1), g k := by
    calc
      ((K : ℝ) + 1) * m = ∑ _k ∈ Finset.range (K + 1), m := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (K + 1), g k :=
        Finset.sum_le_sum fun k hk ↦ Finset.inf'_le g hk
  exact hle_sum.trans (peg_unconstrained_sum_gamma_sq_le hF hmono hxStar hL₁ hν_pos hν_eq x0 K)

/-- Unconstrained $O(1/K)$ best-iterate squared operator-norm guarantee
$\min_{0 \le k \le K} \|F(\hat{x}_{k-1})\|^2 \le \frac{2 \|x_0 - x^*\|^2}{\underline{\gamma}^2
(K + 1)}$ for $1$-symmetric monotone Past Extragradient when $\nu e^\nu = \frac{1}{2\sqrt{2}}$. -/
theorem peg_monotone_unconstrained_min_sq_le {L₀ L₁ ν : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn Set.univ F)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hν_pos : 0 < ν)
    (hν_eq : ν * Real.exp ν = 1 / (2 * Real.sqrt 2)) (x0 : E) (K : ℕ) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦
          ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            1 L₀ L₁ ν F x0 k)‖ ^ 2) ≤
      2 * ‖x0 - xStar‖ ^ 2 / (pegLowerGamma 1 L₀ L₁ ν F x0 xStar ^ 2 * ((K : ℝ) + 1)) := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hcNu_half : cNu 1 ν ≤ 1 / 2 := by
    rw [cNu_of_eq_one rfl, hν_eq]; exact inv_two_sqrt_two_le_half
  have hcNu1 : cNu 1 ν < 1 := by linarith
  have hR :=
    peg_monotone_lyapunov_le hne hcomp hconv hF hL₁ hmono (Set.mem_univ x0) hxStar hν_pos
      hcNu_half
  let ugamma := pegLowerGamma 1 L₀ L₁ ν F x0 xStar
  have hug : 0 < ugamma := pegLowerGamma_pos le_rfl hL₀.le hL₁ hν_pos hcNu1 (Or.inl hL₀)
  have hγ_lb : ∀ k, ugamma ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k :=
    peg_stepsize_lower_bound hne hcomp hconv hF hL₁ (Set.mem_univ x0) hxStar.mem (Or.inl hL₀)
      hν_pos hcNu1 hR
  let g : ℕ → ℝ := fun k ↦
    pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k ^ 2 *
      ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k)‖ ^ 2
  rcases Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one g with ⟨k₀, hk₀_mem, hk₀_eq⟩
  have hmin_g :=
    peg_monotone_unconstrained_min_gamma_sq_le hF hmono hxStar hL₁ hν_pos hν_eq x0 K
  change ((K : ℝ) + 1) * (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one g ≤
    2 * ‖x0 - xStar‖ ^ 2 at hmin_g
  rw [hk₀_eq] at hmin_g
  have hug_sq : ugamma ^ 2 ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ ^ 2 := by
    nlinarith [hγ_lb k₀]
  let f₀_sq := ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀)‖ ^ 2
  have hprod : (ugamma ^ 2 * ((K : ℝ) + 1)) * f₀_sq ≤ 2 * ‖x0 - xStar‖ ^ 2 := by
    have h1 : ugamma ^ 2 * f₀_sq ≤ g k₀ :=
      mul_le_mul_of_nonneg_right hug_sq (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (K : ℝ) + 1 by positivity)
    linarith [show ((K : ℝ) + 1) * (ugamma ^ 2 * f₀_sq) =
      (ugamma ^ 2 * ((K : ℝ) + 1)) * f₀_sq by ring]
  have hf₀_le : f₀_sq ≤ 2 * ‖x0 - xStar‖ ^ 2 / (ugamma ^ 2 * ((K : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hprod
  exact (Finset.inf'_le _ hk₀_mem).trans hf₀_le

/-- Refined unconstrained best-iterate operator-norm guarantee without exponential dependence on
$\|x_0 - x^*\|$ for $1$-symmetric monotone Past Extragradient when $\nu e^\nu =
\frac{1}{2\sqrt{2}}$ and $K + 1 > \frac{2 L_1^2}{\nu^2} \exp\left(\frac{2 \nu^2 e^\nu}{1 -
\nu e^\nu}\right) \|x_0 - x^*\|^2$. -/
theorem peg_monotone_unconstrained_min_le_no_exp {L₀ L₁ ν : ℝ} {F : E → E} {xStar : E} {K : ℕ}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn Set.univ F)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hν_pos : 0 < ν)
    (hν_eq : ν * Real.exp ν = 1 / (2 * Real.sqrt 2)) (x0 : E)
    (hK :
      (2 * L₁ ^ 2 / ν ^ 2) * Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) *
          ‖x0 - xStar‖ ^ 2 <
        (K : ℝ) + 1) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦
          ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            1 L₀ L₁ ν F x0 k)‖) ≤
      L₀ * Real.sqrt 2 * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * ‖x0 - xStar‖ /
        (ν * Real.sqrt ((K : ℝ) + 1) -
          L₁ * Real.sqrt 2 * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) *
            ‖x0 - xStar‖) := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hcNu1 : ν * Real.exp ν < 1 := by
    rw [hν_eq]; exact inv_two_sqrt_two_le_half.trans_lt (by norm_num)
  have h1c : 0 < 1 - ν * Real.exp ν := sub_pos.mpr hcNu1
  let A := ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)
  let Eν := Real.exp A
  have hEν_pos : 0 < Eν := Real.exp_pos A
  let g : ℕ → ℝ := fun k ↦
    pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k ^ 2 *
      ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k)‖ ^ 2
  rcases Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one g with ⟨k₀, hk₀_mem, hk₀_eq⟩
  have hmin_g :=
    peg_monotone_unconstrained_min_gamma_sq_le hF hmono hxStar hL₁ hν_pos hν_eq x0 K
  change ((K : ℝ) + 1) * (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one g ≤
    2 * ‖x0 - xStar‖ ^ 2 at hmin_g
  rw [hk₀_eq] at hmin_g
  let f₀ := ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀)‖
  have hf₀_nn : 0 ≤ f₀ := norm_nonneg _
  have hd_step :=
    peg_prev_step_norm_le_one hne hcomp hconv hF hL₁ (Set.mem_univ x0) hν_pos hcNu1 k₀
  have hexp_le :
      Real.exp (L₁ * ‖pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ -
        pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀‖) ≤ Eν :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hd_step hL₁.le).trans_eq
      (by dsimp only [A]; field_simp [hL₁.ne', h1c.ne']))
  have hd0_pos : 0 < L₀ + L₁ * f₀ := by positivity
  have hγ_ge :
      ν / ((L₀ + L₁ * f₀) * Eν) ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ := by
    rw [pegGamma_def, pegStepsize_of_eq_one rfl]
    exact div_le_div_of_nonneg_left hν_pos.le (mul_pos hd0_pos (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left hexp_le hd0_pos.le)
  have hK1_pos : 0 < (K : ℝ) + 1 := by positivity
  have hsK_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr hK1_pos
  let lhs := ν * f₀ / ((L₀ + L₁ * f₀) * Eν)
  let rhs := Real.sqrt 2 * ‖x0 - xStar‖ / Real.sqrt ((K : ℝ) + 1)
  have hlhs_le_γf :
      lhs ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ * f₀ := by
    dsimp only [lhs]
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hγ_ge hf₀_nn
  have hlhs_sq : lhs ^ 2 ≤ rhs ^ 2 := by
    have h1 : lhs ^ 2 ≤ g k₀ := by
      have h := mul_self_le_mul_self (by dsimp only [lhs]; positivity) hlhs_le_γf
      dsimp only [g, f₀]
      linarith [show lhs * lhs = lhs ^ 2 by ring,
        show (pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ * f₀) *
          (pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ * f₀) =
          pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k₀ ^ 2 * f₀ ^ 2 by ring]
    have h2 : g k₀ ≤ 2 * ‖x0 - xStar‖ ^ 2 / ((K : ℝ) + 1) := by
      rw [le_div_iff₀ hK1_pos, mul_comm]; exact hmin_g
    have h3 : 2 * ‖x0 - xStar‖ ^ 2 / ((K : ℝ) + 1) = rhs ^ 2 := by
      dsimp only [rhs]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hK1_pos.le]
    exact h1.trans (h3 ▸ h2)
  have hlhs_le_rhs : lhs ≤ rhs :=
    nonneg_le_nonneg_of_sq_le_sq (by dsimp only [rhs]; positivity) (by simpa [sq] using hlhs_sq)
  have hclear :
      (ν * Real.sqrt ((K : ℝ) + 1) - L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖) * f₀ ≤
        L₀ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ := by
    have hden_lhs : 0 < (L₀ + L₁ * f₀) * Eν := mul_pos hd0_pos hEν_pos
    have hmul := (div_le_div_iff₀ hden_lhs hsK_pos).mp hlhs_le_rhs
    linarith [show ν * f₀ * Real.sqrt ((K : ℝ) + 1) = ν * Real.sqrt ((K : ℝ) + 1) * f₀ by ring,
      show Real.sqrt 2 * ‖x0 - xStar‖ * ((L₀ + L₁ * f₀) * Eν) =
        L₀ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ +
          L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ * f₀ by ring]
  have hD_pos : 0 < ν * Real.sqrt ((K : ℝ) + 1) - L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ := by
    have hEν_sq : Eν ^ 2 = Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) := by
      dsimp only [Eν]
      rw [sq, ← Real.exp_add,
        show A + A = 2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν) by dsimp only [A]; ring]
    have hsq_lt :
        (L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖) ^ 2 < (ν * Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hK (sq_pos_of_pos hν_pos)
      have hl :
          ν ^ 2 * ((2 * L₁ ^ 2 / ν ^ 2) *
              Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * ‖x0 - xStar‖ ^ 2) =
            (L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖) ^ 2 := by
        rw [← hEν_sq]
        have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [hν_pos.ne']
        nlinarith
      have hr : ν ^ 2 * ((K : ℝ) + 1) = (ν * Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK1_pos.le]
      linarith
    have hb_nn : 0 ≤ L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ := by positivity
    have ha_nn : 0 ≤ ν * Real.sqrt ((K : ℝ) + 1) := by positivity
    by_contra! hle
    have : (ν * Real.sqrt ((K : ℝ) + 1)) ^ 2 ≤ (L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖) ^ 2 := by
      nlinarith
    linarith
  have hf₀_bound :
      f₀ ≤ L₀ * Real.sqrt 2 * Eν * ‖x0 - xStar‖ /
        (ν * Real.sqrt ((K : ℝ) + 1) - L₁ * Real.sqrt 2 * Eν * ‖x0 - xStar‖) := by
    rw [le_div_iff₀ hD_pos, mul_comm]
    exact hclear
  exact (Finset.inf'_le _ hk₀_mem).trans hf₀_bound

end PEGUnconstrained

end Papers.arxiv_2610_16886
