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

public import Papers.arxiv_2603_12438.QMellinBarnesBCDShifts

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Mellin--Barnes SW Integrals and $q$-Casoratian Formulas (Types $B_n, C_n, D_n$)

This module formalizes Section 4.2 of Taro Kimura, "Determinantal formulas for Sklyanin--Whittaker
integrals" (`arXiv:2603.12438v1`), establishing genuine Cauchy contour-integral definitions and
residue expansions for the bilateral single-variable and classical type-$B_n, C_n, D_n$
$q$-Mellin--Barnes integrals, principal-branch agreement and macroscopic circle-integral
identities, the bilateral basic hypergeometric expansion (Proposition 4.4), genuine absolute
convergence of the bilateral residue series, the (skew-)symmetrized $q$-Casoratian determinant
formulas (Theorem 4.5, including unconditional positive-real specializations), and the dual
Coxeter number shift relation (Remark 4.6). The theta-product shift identities
(Eqs. (4.23a)–(4.23c)) are re-exported from `Papers.arxiv_2603_12438.QMellinBarnesBCDShifts`.

## Main declarations

* `Papers.arxiv_2603_12438.phiSingleBCDCoeff`,
  `Papers.arxiv_2603_12438.phiSingleBCDIntegrandLocal`,
  `Papers.arxiv_2603_12438.phiSingleBCDIntegrand`, `Papers.arxiv_2603_12438.phiSingleBCD`,
  `Papers.arxiv_2603_12438.phiSingleBCD_eq_tsum`,
  `Papers.arxiv_2603_12438.phiSingleBCDIntegrandLocal_eq_principal_nhds`,
  `Papers.arxiv_2603_12438.poleCircleIntegral_phiSingleBCDIntegrand_eq_local`,
  `Papers.arxiv_2603_12438.phiSingleBCD_partialSum_eq_circleIntegral`,
  `Papers.arxiv_2603_12438.phiSingleBCD_eq_basicHypergeom`,
  `Papers.arxiv_2603_12438.summable_norm_pow_mul_phiSingleBCDCoeff`: bilateral single-variable
  contour integral $\varphi^{(\kappa)\pm}_\alpha(z)$, residue series, principal-branch agreement,
  basic hypergeometric expansion (Proposition 4.4, Eqs. (4.19)–(4.20)), and absolute summability.
* `Papers.arxiv_2603_12438.phiTypeBCD`, `Papers.arxiv_2603_12438.phiTypeBCDRepaired`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCDIntegrandLocal`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCDIntegrand`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_eq_tsum`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCDIntegrandLocal_eq_principal_nhds`,
  `Papers.arxiv_2603_12438.multiPoleContourIntegral_qMellinBarnesSWBCDIntegrand_eq_local`:
  classical-type basis functions, multi-pole contour integral $\Phi^{(\kappa)}_{G,I}(z)$, residue
  series, and principal-branch agreement (Eqs. (4.3b), (4.21)).
* `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_B_eq_qCasoratian`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_C_eq_qCasoratian`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_D_eq_qCasoratian`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_B_eq_qCasoratian_of_pos`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_C_eq_qCasoratian_of_pos`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWBCD_D_eq_qCasoratian_of_pos`,
  `Papers.arxiv_2603_12438.qMellinBarnes_kappa_shift_eq_dualCoxeterNumber`: $q$-Casoratian
  formulas (Theorem 4.5, Eq. (4.22)) and dual Coxeter number remark (Remark 4.6).

## Source correspondence (`draft.v1.tex`, `arXiv:2603.12438v1`)

* Eqs. (4.19)–(4.20) (Proposition 4.4): `phiSingleBCD*`.
* Eqs. (4.3b), (4.21)–(4.23c) (Theorem 4.5) and Remark 4.6: `phiTypeBCD*`,
  `qMellinBarnesSWBCD*`, `qMellinBarnes_kappa_shift_eq_dualCoxeterNumber`.
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Finset Filter Matrix Topology
open scoped BigOperators

/-! ### Local branch, analyticity, and residue helpers -/

private lemma analyticAt_log_of_slitPlane_bcd {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log x :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane) x hx

private lemma analyticAt_localLogQ_of_slit_bcd {q a₀ : ℂ} (m : ℕ) {x : ℂ}
    (hx : x / (a₀ * q ^ m) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (localLogQ q a₀ m) x := by
  have hmul : AnalyticAt ℂ (fun w : ℂ ↦ w * (a₀ * q ^ m)⁻¹) x := by fun_prop
  have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (w / (a₀ * q ^ m))) x :=
    (analyticAt_log_of_slitPlane_bcd hx).comp (f := fun w : ℂ ↦ w / (a₀ * q ^ m))
      (by simpa only [div_eq_mul_inv] using hmul)
  exact analyticAt_const.fun_add
    (by simpa only [div_eq_mul_inv] using hcomp.fun_mul analyticAt_const)

private lemma isOpen_qPochhammerInf_mul_ne_zero {q a : ℂ} (hq : ‖q‖ < 1) :
    IsOpen {w : ℂ | TauCeti.qPochhammerInf (a * w) q ≠ 0} :=
  isOpen_compl_singleton.preimage
    ((TauCeti.differentiable_qPochhammerInf_left hq).continuous.comp
      (continuous_const.mul continuous_id))

private lemma analyticAt_phiSingleBCD_num {s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (b : Fin s → ℂ)
    {x : ℂ} (hx₀ : x ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ∏ β : Fin s,
      TauCeti.qPochhammerInf (b β / w) q * TauCeti.qPochhammerInf (b β * w) q) x :=
  Finset.analyticAt_fun_prod _ fun _ _ ↦
    (analyticAt_qPochhammerInf_div hq hx₀).mul (analyticAt_qPochhammerInf_mul hq x)

private lemma analyticAt_phiSingleBCD_den {r : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (a : Fin r → ℂ)
    (α : Fin r) {x : ℂ} (hx₀ : x ≠ 0) :
    AnalyticAt ℂ (fun w ↦ (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / w) q) *
      ∏ β : Fin r, TauCeti.qPochhammerInf (a β * w) q) x :=
  (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_qPochhammerInf_div hq hx₀).mul
    (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_qPochhammerInf_mul hq x)

private lemma qPochhammerInf_zpow_neg_ne_zero_bcd {q u v : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (h1 : TauCeti.qPochhammerInf (u * v⁻¹) q ≠ 0)
    (h2 : TauCeti.qPochhammerInf (q * v / u) q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (u / (v * q ^ m)) q ≠ 0 := by
  have huv₀ : u * v⁻¹ ≠ 0 := mul_ne_zero hu₀ (inv_ne_zero hv₀)
  have harg1 : u / (v * q ^ m) = (u * v⁻¹) * q ^ (-(m : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  rw [harg1, qPochhammerInf_zpow_neg_eq hq hq₀ huv₀ m,
    show q / (u * v⁻¹) = q * v / u by field_simp [hu₀, hv₀]]
  refine mul_ne_zero h1 (mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr huv₀))
    (zpow_ne_zero _ hq₀)) fun h0 ↦ h2 ?_)
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q * v / u) m, h0, zero_mul]

private lemma qPochhammerInf_mul_q_pow_ne_zero {q a₀ a₁ : ℂ} (hq : ‖q‖ < 1)
    (h : TauCeti.qPochhammerInf (a₀ * a₁) q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (a₀ * (a₁ * q ^ m)) q ≠ 0 := by
  rw [show a₀ * (a₁ * q ^ m) = (a₀ * a₁) * q ^ m by ring]
  intro h0; apply h; rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a₀ * a₁) m, h0, mul_zero]

private lemma cpow_half_mul_add_sq_bcd {q a₀ : ℂ} (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (ha₀ : a₀ ≠ 0) (κ : ℤ) (m : ℕ) :
    q ^ (((κ : ℂ) / 2) * (logQ q a₀ + (m : ℂ)) ^ 2) =
      q ^ (((κ : ℂ) / 2) * (logQ q a₀) ^ 2) * q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
        (a₀ * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) := by
  have ha_pow := (cpow_int_mul_logQ hq_log ha₀ ((κ : ℤ) * (m : ℤ))).symm
  have hq_half := cpow_zpow_eq q hq₀ ((1 : ℂ) / 2) ((κ : ℤ) * (m : ℤ))
  have hcho2 : (2 : ℂ) * ((m.choose 2 : ℕ) : ℂ) + (m : ℂ) = (m : ℂ) ^ 2 := by
    have h1 := two_mul_cast_choose_two m; exact_mod_cast (by linear_combination h1 :
      (2 : ℤ) * ((m.choose 2 : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) ^ 2)
  rw [mul_zpow a₀ (q ^ ((1 : ℂ) / 2)), ha_pow, hq_half,
    ← Complex.cpow_intCast q ((κ : ℤ) * (m.choose 2 : ℤ)),
    ← Complex.cpow_add _ _ hq₀, ← Complex.cpow_add _ _ hq₀, ← Complex.cpow_add _ _ hq₀]
  congr 1; push_cast; linear_combination -((κ : ℂ) / 2) * hcho2

private lemma multiPoleContourIntegral_congr_nhds_bcd {n : ℕ} {F G : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (h : F =ᶠ[𝓝 z] G) :
    multiPoleContourIntegral F z = multiPoleContourIntegral G z := by
  induction n with
  | zero => rw [Subsingleton.elim z ![]] at h ⊢; exact h.eq_of_nhds
  | succ n ih =>
    have hcont : Continuous (fun p : ℂ × (Fin n → ℂ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) := by
      rw [continuous_pi_iff]
      exact Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd)
    have hprod : (fun p : ℂ × (Fin n → ℂ) ↦ F (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) =ᶠ[
        𝓝 (z 0, Fin.tail z)] (fun p ↦ G (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) := by
      have ht := hcont.continuousAt (x := (z 0, Fin.tail z))
      rw [ContinuousAt, Fin.cons_self_tail] at ht; exact ht.eventually h
    rw [nhds_prod_eq] at hprod
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.mp hprod
    refine poleCircleIntegral_congr_nhds ?_
    filter_upwards [hp] with x₀ hx₀
    exact ih (by filter_upwards [hq] with xs hxs; exact hpq hx₀ hxs)

/-! ### Subsection 4.2: Single-variable bilateral $q$-Mellin--Barnes integral (Proposition 4.4) -/

/-- $m$-th residue coefficient in the bilateral single-variable $q$-Mellin--Barnes series
$\varphi^{(\kappa)\pm}_\alpha(z)$ at $x = a_\alpha q^m$ (Eq. 4.15). -/
noncomputable def phiSingleBCDCoeff {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (m : ℕ) : ℂ :=
  phiSingleACoeff q a b α κ m *
    ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α * q ^ m)) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β * (a α * q ^ m)) q))

/-- Definitional unfolding of `phiSingleBCDCoeff`. -/
theorem phiSingleBCDCoeff_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (m : ℕ) :
    phiSingleBCDCoeff q a b α κ m =
      phiSingleACoeff q a b α κ m *
        ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α * q ^ m)) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β * (a α * q ^ m)) q)) := by rfl

/-- Local-branch integrand of the bilateral single-variable $q$-Mellin--Barnes integral
$\varphi^{(\kappa)\pm}_\alpha(z)$ around the pole $x = a_\alpha q^m$ (Eq. 4.15), using
`localLogQ` and encoding $\frac{\mathrm{d}x}{2\pi\mathrm{i}x}$ via `x⁻¹` inside
`poleCircleIntegral`. -/
noncomputable def phiSingleBCDIntegrandLocal {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q)) *
    z ^ (localLogQ q (a α) m x) * q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2) * x⁻¹

/-- Definitional unfolding of `phiSingleBCDIntegrandLocal`. -/
theorem phiSingleBCDIntegrandLocal_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) (m : ℕ) (x : ℂ) :
    phiSingleBCDIntegrandLocal q a b α κ z m x =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) /
          (∏ β : Fin r,
            TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q)) *
        z ^ (localLogQ q (a α) m x) * q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2) *
        x⁻¹ := by rfl

/-- Principal-branch integrand of the bilateral single-variable $q$-Mellin--Barnes integral
$\varphi^{(\kappa)\pm}_\alpha(z)$ (Eq. 4.15), using `logQ`. -/
noncomputable def phiSingleBCDIntegrand {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (κ : ℤ) (z x : ℂ) : ℂ :=
  ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q)) *
    z ^ (logQ q x) * q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) * x⁻¹

/-- Definitional unfolding of `phiSingleBCDIntegrand`. -/
theorem phiSingleBCDIntegrand_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (κ : ℤ) (z x : ℂ) :
    phiSingleBCDIntegrand q a b κ z x =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) /
          (∏ β : Fin r,
            TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q)) *
        z ^ (logQ q x) * q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) * x⁻¹ := by rfl

/-- Single-variable bilateral $q$-Mellin--Barnes SW contour integral
$\varphi^{(\kappa)\pm}_\alpha(z)$ of types $B_n, C_n, D_n$, defined as the sum of small-circle
Cauchy contour integrals enclosing $x = a_\alpha q^m$ ($m \in \mathbb{N}$) (Eq. 4.15). -/
noncomputable def phiSingleBCD {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, poleCircleIntegral (phiSingleBCDIntegrandLocal q a b α κ z m) (a α * q ^ m)

/-- Definitional unfolding of `phiSingleBCD`. -/
theorem phiSingleBCD_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) :
    phiSingleBCD q a b α κ z =
      ∑' m : ℕ, poleCircleIntegral (phiSingleBCDIntegrandLocal q a b α κ z m) (a α * q ^ m) := by
  rfl

private lemma poleCircleIntegral_phiSingleBCDIntegrandLocal {r s : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (haα : a α ≠ 0) (m : ℕ)
    (hsep_div : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / (a α * q ^ m)) q ≠ 0)
    (hsep_mul : ∀ β : Fin r, TauCeti.qPochhammerInf (a β * (a α * q ^ m)) q ≠ 0) :
    poleCircleIntegral (phiSingleBCDIntegrandLocal q a b α κ z m) (a α * q ^ m) =
      z ^ (logQ q (a α) + (m : ℂ)) * q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleBCDCoeff q a b α κ m := by
  let x₀ : ℂ := a α * q ^ m
  have hx₀ : x₀ ≠ 0 := mul_ne_zero haα (pow_ne_zero m hq₀)
  let φ : ℂ → ℂ := fun x ↦
    ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) /
        ((∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / x) q) *
          ∏ β : Fin r, TauCeti.qPochhammerInf (a β * x) q)) *
      z ^ (localLogQ q (a α) m x) * q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2)
  have heq : phiSingleBCDIntegrandLocal q a b α κ z m =
      fun x ↦ (TauCeti.qPochhammerInf (a α / x) q * x)⁻¹ * φ x := by
    ext x; simp only [phiSingleBCDIntegrandLocal, φ, Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ TauCeti.qPochhammerInf (a β / x) q)
      (Finset.mem_univ α)]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hden_ne :
      (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / x₀) q) *
        (∏ β : Fin r, TauCeti.qPochhammerInf (a β * x₀) q) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr hsep_div) (Finset.prod_ne_zero_iff.mpr fun β _ ↦
      hsep_mul β)
  have hlog_an : AnalyticAt ℂ (localLogQ q (a α) m) x₀ := analyticAt_localLogQ hq₀ haα m
  have hφ : AnalyticAt ℂ φ x₀ :=
    (((analyticAt_phiSingleBCD_num hq b hx₀).div (analyticAt_phiSingleBCD_den hq a α hx₀)
        hden_ne).mul (analyticAt_cpow_const_left hz₀ hlog_an)).mul
      (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))
  rw [heq, poleCircleIntegral_mul_analyticAt hφ (meromorphicAt_inv_qPochhammerInf_mul_id hq hx₀)
      (neg_one_le_meromorphicOrderAt_inv_qPochhammerInf_mul_id hq hq₀ haα m),
    poleCircleIntegral_inv_qPochhammerInf_mul_id hq hq₀ haα m]
  dsimp only [φ, x₀]
  rw [localLogQ_at_pole hq₀ haα m, ← logQ_def, cpow_half_mul_add_sq_bcd hq₀ hq_log haα κ m]
  have hb_arg : ∀ β : Fin s, b β / (a α * q ^ m) = b β * (a α)⁻¹ * q ^ (-(m : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have ha_arg : ∀ β : Fin r, a β / (a α * q ^ m) = a β * (a α)⁻¹ * q ^ (-(m : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  simp only [Finset.prod_mul_distrib, hb_arg, ha_arg]
  rw [phiSingleBCDCoeff_def, phiSingleACoeff_def]; ring

/-- Cauchy residue series evaluation of `phiSingleBCD` under generic pole separation of the
`a`-parameters (Eq. 4.15). -/
theorem phiSingleBCD_eq_tsum {r s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    {z : ℂ} (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (ha_inf_mul : ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a α) q ≠ 0) :
    phiSingleBCD q a b α κ z =
      ∑' m : ℕ,
        z ^ (logQ q (a α) + (m : ℂ)) * q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleBCDCoeff q a b α κ m := by
  rw [phiSingleBCD_def]
  exact tsum_congr fun m ↦ poleCircleIntegral_phiSingleBCDIntegrandLocal hq hq₀ hq_log a b α κ
    hz₀ (ha₀ α) m
    (fun β hβ ↦ qPochhammerInf_zpow_neg_ne_zero_bcd hq hq₀ (ha₀ β) (ha₀ α) (ha_inf_div β hβ)
      (ha_inf_div_opp β hβ) m)
    (fun β ↦ qPochhammerInf_mul_q_pow_ne_zero hq (ha_inf_mul β) m)

/-- On a neighborhood of the pole `a α * (q_re : ℂ) ^ m`, the local-branch integrand
`phiSingleBCDIntegrandLocal` agrees with the principal-branch integrand `phiSingleBCDIntegrand`
when `0 < q_re < 1` and `a α ∈ Complex.slitPlane`. -/
theorem phiSingleBCDIntegrandLocal_eq_principal_nhds {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (haα : a α ∈ Complex.slitPlane) (κ : ℤ) (z : ℂ) (m : ℕ) :
    phiSingleBCDIntegrandLocal (q_re : ℂ) a b α κ z m =ᶠ[𝓝 (a α * (q_re : ℂ) ^ m)]
      phiSingleBCDIntegrand (q_re : ℂ) a b κ z := by
  filter_upwards [localLogQ_eq_log_div_of_pos hq0 hq1.ne haα m] with x hx
  simp only [phiSingleBCDIntegrandLocal, phiSingleBCDIntegrand, logQ_def, hx]

/-- The small-circle Cauchy integral of `phiSingleBCDIntegrand` around `a α * (q_re : ℂ) ^ m`
agrees with that of `phiSingleBCDIntegrandLocal` when `0 < q_re < 1` and
`a α ∈ Complex.slitPlane`. -/
theorem poleCircleIntegral_phiSingleBCDIntegrand_eq_local {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (haα : a α ∈ Complex.slitPlane) (κ : ℤ) (z : ℂ) (m : ℕ) :
    poleCircleIntegral (phiSingleBCDIntegrand (q_re : ℂ) a b κ z) (a α * (q_re : ℂ) ^ m) =
      poleCircleIntegral (phiSingleBCDIntegrandLocal (q_re : ℂ) a b α κ z m)
        (a α * (q_re : ℂ) ^ m) :=
  (poleCircleIntegral_congr_nhds
    (phiSingleBCDIntegrandLocal_eq_principal_nhds hq0 hq1 a b α haα κ z m)).symm

/-- Macroscopic Cauchy circle integral of `phiSingleBCDIntegrand` enclosing `{a α * q^k | k < M}`
inside `Complex.slitPlane` and separated from all other divisor poles `(a β) * q^k` and
`(a β)⁻¹ * q^(-k)` equals the `M`-th partial sum of the bilateral residue series. -/
theorem phiSingleBCD_partialSum_eq_circleIntegral {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    {z : ℂ} (hz₀ : z ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R) (M : ℕ)
    (hclosed_slit : Metric.closedBall c R ⊆ Complex.slitPlane)
    (ha_in : ∀ k < M, a α * (q_re : ℂ) ^ k ∈ Metric.ball c R)
    (ha_out : ∀ k ≥ M, a α * (q_re : ℂ) ^ k ∉ Metric.closedBall c R)
    (hother : ∀ β ≠ α, ∀ k : ℕ, a β * (q_re : ℂ) ^ k ∉ Metric.closedBall c R)
    (ha_mul_out : ∀ β : Fin r, ∀ k : ℕ,
      (a β)⁻¹ * (q_re : ℂ) ^ (-(k : ℤ)) ∉ Metric.closedBall c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(c, R), phiSingleBCDIntegrand (q_re : ℂ) a b κ z x) =
      ∑ m ∈ Finset.range M,
        z ^ (logQ (q_re : ℂ) (a α) + (m : ℂ)) *
          (q_re : ℂ) ^ (((κ : ℂ) / 2) * (logQ (q_re : ℂ) (a α)) ^ 2) *
          phiSingleBCDCoeff (q_re : ℂ) a b α κ m := by
  let q : ℂ := (q_re : ℂ)
  have hq : ‖q‖ < 1 := by dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq₀ : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_log : Complex.log q ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  let S : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ a α * q ^ k)
  have heq : phiSingleBCDIntegrand q a b κ z = fun x ↦
      (∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q * TauCeti.qPochhammerInf (b β * x) q) *
        (∏ β : Fin r,
          TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q)⁻¹ *
        (z ^ (logQ q x) * q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) * x⁻¹) := by
    ext x; simp only [phiSingleBCDIntegrand, div_eq_mul_inv]; ring
  have hpre_an : ∀ x ∈ Metric.closedBall c R, AnalyticAt ℂ
      (fun w ↦ z ^ (logQ q w) * q ^ (((κ : ℂ) / 2) * (logQ q w) ^ 2) * w⁻¹) x := fun x hx ↦ by
    have hx_slit := hclosed_slit hx
    have hlog_an : AnalyticAt ℂ (logQ q) x := by
      rw [show logQ q = fun w : ℂ ↦ Complex.log w * (Complex.log q)⁻¹ from
        funext fun w ↦ by rw [logQ_def, div_eq_mul_inv]]
      exact (analyticAt_log_of_slitPlane_bcd hx_slit).mul analyticAt_const
    exact ((analyticAt_cpow_const_left hz₀ hlog_an).mul
      (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))).mul
      (analyticAt_id.inv (Complex.slitPlane_ne_zero hx_slit))
  have hf_mero : MeromorphicOn (phiSingleBCDIntegrand q a b κ z) (Metric.closedBall c R) :=
    fun x hx ↦ by
    have hx₀ := Complex.slitPlane_ne_zero (hclosed_slit hx)
    rw [heq]
    exact (((analyticAt_phiSingleBCD_num hq b hx₀).meromorphicAt).mul
      (analyticAt_phiSingleBCD_num hq a hx₀).meromorphicAt.inv).mul (hpre_an x hx).meromorphicAt
  have hS : (S : Set ℂ) ⊆ Metric.ball c R := fun w hw ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨k, hk, rfl⟩
    exact ha_in k (Finset.mem_range.mp hk)
  have hmul_ne : ∀ x ∈ Metric.closedBall c R, ∀ β : Fin r,
      TauCeti.qPochhammerInf (a β * x) q ≠ 0 := fun x hx β ↦
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have haβ : a β ≠ 0 := fun h0 ↦ by simp [h0] at hk
      have hxk : x = (a β)⁻¹ * q ^ (-(k : ℤ)) := by
        rw [_root_.zpow_neg, zpow_natCast, ← one_mul ((a β)⁻¹ * (q ^ k)⁻¹), ← hk]
        field_simp [haβ, hq₀]
      exact ha_mul_out β k (hxk ▸ hx)
  have hsupp : ∀ x ∈ Metric.closedBall c R,
      meromorphicOrderAt (phiSingleBCDIntegrand q a b κ z) x < 0 → x ∈ S := by
    intro x hx hord; by_contra hxS
    have hx₀ := Complex.slitPlane_ne_zero (hclosed_slit hx)
    have hden_ne : (∏ β : Fin r,
        TauCeti.qPochhammerInf (a β / x) q * TauCeti.qPochhammerInf (a β * x) q) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun β _ ↦ mul_ne_zero
        (TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_) (hmul_ne x hx β)
      have hxk : x = a β * q ^ k := by rw [← one_mul x, ← hk]; field_simp [hx₀]
      by_cases hβ : β = α
      · subst hβ; by_cases hkM : k < M
        · exact hxS (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkM, hxk.symm⟩)
        · exact ha_out k (Nat.le_of_not_lt hkM) (hxk ▸ hx)
      · exact hother β hβ k (hxk ▸ hx)
    have han : AnalyticAt ℂ (phiSingleBCDIntegrand q a b κ z) x := by
      rw [heq]; exact ((analyticAt_phiSingleBCD_num hq b hx₀).mul
        ((analyticAt_phiSingleBCD_num hq a hx₀).inv hden_ne)).mul (hpre_an x hx)
    exact not_lt.mpr han.meromorphicOrderAt_nonneg hord
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp]; simp [S]
  · have ha_slit : a α ∈ Complex.slitPlane := by
      have h0 := ha_in 0 (Nat.pos_of_ne_zero hM0); rw [pow_zero, mul_one] at h0
      exact hclosed_slit (Metric.ball_subset_closedBall h0)
    have haα : a α ≠ 0 := Complex.slitPlane_ne_zero ha_slit
    rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp, Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_in := Metric.ball_subset_closedBall (ha_in m (Finset.mem_range.mp hm))
      have hx₀ : a α * q ^ m ≠ 0 := mul_ne_zero haα (pow_ne_zero m hq₀)
      have hsep_div : ∀ β ∈ Finset.univ.erase α,
          TauCeti.qPochhammerInf (a β / (a α * q ^ m)) q ≠ 0 := fun β hβ ↦
        TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
          have hxk : a α * q ^ m = a β * q ^ k := by
            rw [← one_mul (a α * q ^ m), ← hk]; field_simp [hx₀]
          exact hother β (Finset.mem_erase.mp hβ).1 k (hxk ▸ hm_in)
      rw [poleCircleIntegral_phiSingleBCDIntegrand_eq_local hq0 hq1 a b α ha_slit κ z m,
        poleCircleIntegral_phiSingleBCDIntegrandLocal hq hq₀ hq_log a b α κ hz₀ haα m
          hsep_div (hmul_ne _ hm_in)]
    · intro k₁ _ k₂ _ hk
      exact (pow_right_strictAnti₀ hq0 hq1).injective
        (Complex.ofReal_injective (by simpa using mul_left_cancel₀ haα hk))

private lemma prod_qPochhammerInf_mul_q_pow {ι : Type*} (S : Finset ι) {q x₀ : ℂ} (hq : ‖q‖ < 1)
    (f : ι → ℂ) (hf_inf : ∀ i ∈ S, TauCeti.qPochhammerInf (f i * x₀) q ≠ 0) (m : ℕ) :
    (∏ i ∈ S, TauCeti.qPochhammerInf (f i * (x₀ * q ^ m)) q) =
      (∏ i ∈ S, TauCeti.qPochhammerInf (f i * x₀) q) *
        (∏ i ∈ S, TauCeti.qPochhammer (x₀ * f i) q m)⁻¹ := by
  have hstep : ∀ i ∈ S, TauCeti.qPochhammerInf (f i * (x₀ * q ^ m)) q =
      TauCeti.qPochhammerInf (f i * x₀) q * (TauCeti.qPochhammer (x₀ * f i) q m)⁻¹ := fun i hi ↦ by
    have hcomm0 : f i * x₀ = x₀ * f i := mul_comm _ _
    rw [show f i * (x₀ * q ^ m) = (x₀ * f i) * q ^ m by ring, hcomm0,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (x₀ * f i) m]
    have hne : TauCeti.qPochhammer (x₀ * f i) q m ≠ 0 := fun h0 ↦ hf_inf i hi (by
      rw [hcomm0, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (x₀ * f i) m, h0, zero_mul])
    field_simp [hne]
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- **Proposition 4.4** (Eq. (4.20)): single-variable bilateral $q$-Mellin--Barnes integral as a
basic hypergeometric series ${}_{r+s} \phi_{\kappa + 2r - 1}$ for $\kappa = k + s - r$
($k \ge 0$). -/
theorem phiSingleBCD_eq_basicHypergeom {r s k : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) {z : ℂ}
    (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0) (hb₀ : ∀ β : Fin s, b β ≠ 0)
    (ha_inf_div : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (hb_inf_div : ∀ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹) q ≠ 0)
    (ha_inf_mul : ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a α) q ≠ 0)
    (hb_inf_mul : ∀ β : Fin s, TauCeti.qPochhammerInf (b β * a α) q ≠ 0) :
    let κ : ℤ := (k : ℤ) + s - r
    phiSingleBCD q a b α κ z =
      (((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q *
            TauCeti.qPochhammerInf (b β * a α) q)) /
          (TauCeti.qPochhammerInf q q *
            (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β * a α) q))) *
        z ^ (logQ q (a α)) * q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        QCalculus.basicHypergeom
          (Fin.append (fun β : Fin r ↦ a α * a β) (fun β : Fin s ↦ q * a α / b β))
          (Fin.append
            (Fin.append (fun j : Fin (r - 1) ↦ q * a α / a (finEraseEmbQ α j))
              (fun β : Fin s ↦ a α * b β))
            (fun _ : Fin k ↦ (0 : ℂ)))
          q
          ((-1 : ℂ) ^ κ * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            (a α) ^ (κ + (r : ℤ) - s) * q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ)) * z) := by
  intro κ
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  rw [phiSingleBCD_eq_tsum hq hq₀ hq_log a b α κ hz₀ ha₀ ha_inf_div ha_inf_div_opp ha_inf_mul,
    QCalculus.basicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hb_mul_step := prod_qPochhammerInf_mul_q_pow Finset.univ hq b (fun β _ ↦ hb_inf_mul β) m
  have ha_mul_step := prod_qPochhammerInf_mul_q_pow Finset.univ hq a (fun β _ ↦ ha_inf_mul β) m
  have ha_mul_fin_ne : (∏ β : Fin r, TauCeti.qPochhammer (a α * a β) q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β _ h0 ↦ ha_inf_mul β (by
      rw [mul_comm (a β) (a α), TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ m, h0, zero_mul])
  have ha_mul_inf_ne : (∏ β : Fin r, TauCeti.qPochhammerInf (a β * a α) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β _ ↦ ha_inf_mul β
  have ha_div_inf_ne : (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β hβ ↦ by rw [div_eq_mul_inv]; exact ha_inf_div β hβ
  have ha_div_fin_ne :
      (∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ha_inf_div_opp (finEraseEmbQ α j)
      (Finset.mem_erase.mpr ⟨finEraseEmbQ_ne α j, Finset.mem_univ _⟩)
      (by rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ m, h0, zero_mul])
  have hb_mul_fin_ne : (∏ β : Fin s, TauCeti.qPochhammer (a α * b β) q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β _ h0 ↦ hb_inf_mul β (by
      rw [mul_comm (b β) (a α), TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ m, h0, zero_mul])
  rw [phiSingleBCDCoeff_def,
    phiSingleACoeff_eq_pochhammer hq hq₀ a b α κ ha₀ hb₀ ha_inf_div ha_inf_div_opp hb_inf_div m,
    hb_mul_step, ha_mul_step, Complex.cpow_add _ _ hz₀, Complex.cpow_natCast,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  have hzero : (∏ _ : Fin k, TauCeti.qPochhammer (0 : ℂ) q m) = 1 := by simp
  have hexp : ((1 : ℤ) + ((r - 1 + s + k : ℕ) : ℤ) - ((r + s : ℕ) : ℤ)) =
      κ + (r : ℤ) - s := by dsimp [κ]; push_cast [Nat.cast_sub h1_le_r]; ring
  simp only [Fin.append_left, Fin.append_right]
  rw [hzero, mul_one, hexp, Finset.prod_mul_distrib, mul_pow]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq,
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m, ha_div_inf_ne, ha_mul_inf_ne,
    ha_div_fin_ne, ha_mul_fin_ne, hb_mul_fin_ne]
  ring

private lemma tendsto_prod_qPochhammerInf_mul_pow {ι : Type*} [Fintype ι] {q : ℂ} (hq : ‖q‖ < 1)
    (f : ι → ℂ) (x₀ : ℂ) :
    Filter.Tendsto (fun m : ℕ ↦ ∏ i : ι, TauCeti.qPochhammerInf (f i * (x₀ * q ^ m)) q)
      Filter.atTop (nhds 1) := by
  rw [show (1 : ℂ) = ∏ _ : ι, (1 : ℂ) from Finset.prod_const_one.symm]
  refine tendsto_finset_prod_nat Finset.univ _ _ fun i _ ↦
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq ?_
  have hpow := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul (f i * x₀)
  rw [mul_zero] at hpow; exact hpow.congr fun m ↦ by ring

/-- Genuine absolute summability of $v^m \varphi^{(\kappa')\pm}_{\alpha, m}$ under the
convergence condition $s - r < \kappa'$ (all $v \in \mathbb{C}$) or $\kappa' = s - r$ inside
the basic hypergeometric convergence disk. -/
theorem summable_norm_pow_mul_phiSingleBCDCoeff {r s : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ' : ℤ) (v : ℂ)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (hconv : (s : ℤ) - r < κ' ∨
      (κ' = (s : ℤ) - r ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
          q ^ (((r : ℂ) - s) / 2) * v‖ < 1)) :
    Summable fun m : ℕ ↦ ‖v ^ m * phiSingleBCDCoeff q a b α κ' m‖ := by
  have hbase := summable_norm_pow_mul_phiSingleACoeff hq hq₀ a b α κ' v ha₀ hconv
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_prod_qPochhammerInf_mul_pow hq b (a α)).norm.eventually
      (Iio_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_prod_qPochhammerInf_mul_pow hq a (a α)).norm.eventually
      (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)))
  let M : ℕ := max M₁ M₂
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_nat_add_iff M).mpr hbase).mul_left 4)
  have hb_k := hM₁ (k + M) ((le_max_left M₁ M₂).trans (Nat.le_add_left M k))
  have ha_k := hM₂ (k + M) ((le_max_right M₁ M₂).trans (Nat.le_add_left M k))
  rw [phiSingleBCDCoeff_def, ← mul_assoc, norm_mul, norm_div]
  have hquot_le :
      ‖∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α * q ^ (k + M))) q‖ /
        ‖∏ β : Fin r, TauCeti.qPochhammerInf (a β * (a α * q ^ (k + M))) q‖ ≤ 4 :=
    (div_le_div_of_nonneg_right hb_k.le (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_k).trans (by norm_num))
  rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left hquot_le (norm_nonneg _)

/-! ### Types $B_n, C_n, D_n$ $q$-Mellin--Barnes integral and $q$-Casoratian (Theorem 4.5) -/

/-- Normalized single-variable basis function $\varphi^{(\kappa)}_{G,\alpha}(z)$ of types
$B_n, C_n, D_n$ as printed in Eq. (4.21). -/
noncomputable def phiTypeBCD {r s : ℕ} :
    ClassicalRootType → ℕ → ℂ → (Fin r → ℂ) → (Fin s → ℂ) → Fin r → ℤ → ℂ → ℂ
  | .B, n, q, a, b, α, κ, z =>
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
        (a α) ^ (-(1 / 2 : ℂ)) *
        phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 1)) z
  | .C, n, q, a, b, α, κ, z =>
      phiSingleBCD q a b α (κ - (2 * (n : ℤ) + 2)) z
  | .D, n, q, a, b, α, κ, z =>
      phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 2)) z
  | .A, n, q, a, b, α, κ, z =>
      phiSingleBCD q a b α (κ - (n : ℤ)) z

/-- Definitional unfolding of `phiTypeBCD`. -/
theorem phiTypeBCD_def {r s : ℕ} (G : ClassicalRootType) (n : ℕ) (q : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) (z : ℂ) :
    phiTypeBCD G n q a b α κ z = match G with
      | .B => ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
          (a α) ^ (-(1 / 2 : ℂ)) * phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 1)) z
      | .C => phiSingleBCD q a b α (κ - (2 * (n : ℤ) + 2)) z
      | .D => phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 2)) z
      | .A => phiSingleBCD q a b α (κ - (n : ℤ)) z := by
  cases G <;> rfl

/-- Repaired single-variable basis function $\tilde{\varphi}^{(\kappa)}_{G,\alpha}(z)$ of types
$B_n, C_n, D_n$ incorporating the $q^{(\Delta\kappa / 2)\log_q^2 a_\alpha}$ Gaussian prefactor
(and for $G = B_n$, omitting the weight-$0$ $q$-Pochhammer ratio from the row entry and including
the $(-1)^m$ short-root theta-shift sign). -/
noncomputable def phiTypeBCDRepaired {r s : ℕ} :
    ClassicalRootType → ℕ → ℂ → (Fin r → ℂ) → (Fin s → ℂ) → Fin r → ℤ → ℂ → ℂ
  | .B, n, q, a, b, α, κ, z =>
      (a α) ^ (-(1 / 2 : ℂ)) * q ^ ((((2 * (n : ℤ) - 1 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        ∑' m : ℕ, (-1 : ℂ) ^ m * z ^ (logQ q (a α) + (m : ℂ)) *
          q ^ ((((κ - (2 * (n : ℤ) - 1) : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleBCDCoeff q a b α (κ - (2 * (n : ℤ) - 1)) m
  | .C, n, q, a, b, α, κ, z =>
      q ^ ((((2 * (n : ℤ) + 2 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleBCD q a b α (κ - (2 * (n : ℤ) + 2)) z
  | .D, n, q, a, b, α, κ, z =>
      q ^ ((((2 * (n : ℤ) - 2 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 2)) z
  | .A, n, q, a, b, α, κ, z => phiSingleBCD q a b α (κ - (n : ℤ)) z

/-- Definitional unfolding of `phiTypeBCDRepaired`. -/
theorem phiTypeBCDRepaired_def {r s : ℕ} (G : ClassicalRootType) (n : ℕ) (q : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) (z : ℂ) :
    phiTypeBCDRepaired G n q a b α κ z = match G with
      | .B => (a α) ^ (-(1 / 2 : ℂ)) *
          q ^ ((((2 * (n : ℤ) - 1 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          ∑' m : ℕ, (-1 : ℂ) ^ m * z ^ (logQ q (a α) + (m : ℂ)) *
            q ^ ((((κ - (2 * (n : ℤ) - 1) : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
            phiSingleBCDCoeff q a b α (κ - (2 * (n : ℤ) - 1)) m
      | .C => q ^ ((((2 * (n : ℤ) + 2 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleBCD q a b α (κ - (2 * (n : ℤ) + 2)) z
      | .D => q ^ ((((2 * (n : ℤ) - 2 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleBCD q a b α (κ - (2 * (n : ℤ) - 2)) z
      | .A => phiSingleBCD q a b α (κ - (n : ℤ)) z := by
  cases G <;> rfl

/-- Local-branch integrand of the multi-variable classical-type $q$-Mellin--Barnes SW integral
$\Phi^{(\kappa)}_{G,I}(z)$ around the multi-pole $x_i = a_{I(i)} q^{m_i}$ (Eq. 4.3b). -/
noncomputable def qMellinBarnesSWBCDIntegrandLocal (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ)
    (m : Fin n → ℕ) (x : Fin n → ℂ) : ℂ :=
  qRootProd G q x * ∏ i : Fin n, phiSingleBCDIntegrandLocal q a b (I i) κ z (m i) (x i)

/-- Definitional unfolding of `qMellinBarnesSWBCDIntegrandLocal`. -/
theorem qMellinBarnesSWBCDIntegrandLocal_def (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ)
    (m : Fin n → ℕ) (x : Fin n → ℂ) :
    qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m x =
      qRootProd G q x * ∏ i : Fin n, phiSingleBCDIntegrandLocal q a b (I i) κ z (m i) (x i) := by
  rfl

/-- Principal-branch integrand of the multi-variable classical-type $q$-Mellin--Barnes SW
integral $\Phi^{(\kappa)}_{G,I}(z)$ (Eq. 4.3b). -/
noncomputable def qMellinBarnesSWBCDIntegrand (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (κ : ℤ) (z : ℂ) (x : Fin n → ℂ) : ℂ :=
  qRootProd G q x * ∏ i : Fin n, phiSingleBCDIntegrand q a b κ z (x i)

/-- Definitional unfolding of `qMellinBarnesSWBCDIntegrand`. -/
theorem qMellinBarnesSWBCDIntegrand_def (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (κ : ℤ) (z : ℂ) (x : Fin n → ℂ) :
    qMellinBarnesSWBCDIntegrand G q a b κ z x =
      qRootProd G q x * ∏ i : Fin n, phiSingleBCDIntegrand q a b κ z (x i) := by rfl

/-- Multi-variable $q$-Mellin--Barnes SW contour integral $\Phi^{(\kappa)}_{G,I}(z)$ for
$G = B_n, C_n, D_n$ (Eq. 4.3b), defined via iterated small-circle Cauchy contour integrals
around $x_i = a_{I(i)} q^{m_i}$ ($m \in \mathbb{N}^n$). -/
noncomputable def qMellinBarnesSWBCD (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) : ℂ :=
  (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
    (if G = .B then
      (∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
        (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)
    else 1) *
    ∑' m : Fin n → ℕ,
      multiPoleContourIntegral (qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m)
        (fun i ↦ a (I i) * q ^ m i)

/-- Definitional unfolding of `qMellinBarnesSWBCD`. -/
theorem qMellinBarnesSWBCD_def (G : ClassicalRootType) {r s n : ℕ}
    (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) :
    qMellinBarnesSWBCD G q a b I κ z =
      (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
        (if G = .B then
          (∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)
        else 1) *
        ∑' m : Fin n → ℕ,
          multiPoleContourIntegral (qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m)
            (fun i ↦ a (I i) * q ^ m i) := by rfl

private lemma analyticAt_qRootProd_update (G : ClassicalRootType) {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1)
    {x : Fin n → ℂ} (hx_ne : ∀ j : Fin n, x j ≠ 0) (i : Fin n) :
    AnalyticAt ℂ (fun w ↦ qRootProd G q (Function.update x i w)) (x i) := by
  have hq_comp : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f (x i) →
      AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammerInf (f w) q) (x i) := fun hf ↦
    ((TauCeti.differentiable_qPochhammerInf_left hq).analyticAt _).comp hf
  have hupd : ∀ k : Fin n, AnalyticAt ℂ (fun w ↦ Function.update x i w k) (x i) := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hk]; exact analyticAt_const
  have hupd_ne : ∀ k : Fin n, Function.update x i (x i) k ≠ 0 := fun k ↦ by
    simpa only [Function.update_eq_self] using hx_ne k
  have hdiv : ∀ k₁ k₂ : Fin n, AnalyticAt ℂ (fun w ↦
      TauCeti.qPochhammerInf (Function.update x i w k₁ / Function.update x i w k₂) q *
        TauCeti.qPochhammerInf (Function.update x i w k₂ / Function.update x i w k₁) q) (x i) :=
    fun k₁ k₂ ↦
      (hq_comp ((hupd k₁).div (hupd k₂) (hupd_ne k₂))).mul
        (hq_comp ((hupd k₂).div (hupd k₁) (hupd_ne k₁)))
  have hD : AnalyticAt ℂ (fun w ↦ ∏ k₁ : Fin n, ∏ k₂ ∈ Finset.Ioi k₁,
      TauCeti.qPochhammerInf (Function.update x i w k₁ / Function.update x i w k₂) q *
        TauCeti.qPochhammerInf (Function.update x i w k₂ / Function.update x i w k₁) q *
        TauCeti.qPochhammerInf (Function.update x i w k₁ * Function.update x i w k₂) q *
        TauCeti.qPochhammerInf (Function.update x i w k₁ * Function.update x i w k₂)⁻¹ q) (x i) :=
    Finset.analyticAt_fun_prod _ fun k₁ _ ↦ Finset.analyticAt_fun_prod _ fun k₂ _ ↦
      (((hdiv k₁ k₂).mul (hq_comp ((hupd k₁).mul (hupd k₂)))).mul
        (hq_comp (((hupd k₁).mul (hupd k₂)).inv (mul_ne_zero (hupd_ne k₁) (hupd_ne k₂)))))
  cases G with
  | A =>
    simp only [qRootProd_def]
    exact Finset.analyticAt_fun_prod _ fun _ _ ↦ Finset.analyticAt_fun_prod _ fun _ _ ↦ hdiv _ _
  | B =>
    simp only [qRootProd_def]
    exact (Finset.analyticAt_fun_prod _ fun k _ ↦
      (hq_comp (hupd k)).mul (hq_comp ((hupd k).inv (hupd_ne k)))).mul hD
  | C =>
    simp only [qRootProd_def]
    exact (Finset.analyticAt_fun_prod _ fun k _ ↦ (hq_comp ((hupd k).pow 2)).mul
      (hq_comp (((hupd k).pow 2).inv (pow_ne_zero 2 (hupd_ne k))))).mul hD
  | D => simp only [qRootProd_def]; exact hD

private lemma multiPoleContourIntegral_qMellinBarnesSWBCDIntegrandLocal (G : ClassicalRootType)
    {r s n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0)
    (m : Fin n → ℕ) :
    multiPoleContourIntegral (qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m)
        (fun i ↦ a (I i) * q ^ m i) =
      qRootProd G q (fun i : Fin n ↦ a (I i) * q ^ m i) *
        ∏ i : Fin n,
          z ^ (logQ q (a (I i)) + (m i : ℂ)) * q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
            phiSingleBCDCoeff q a b (I i) κ (m i) := by
  let poles : Fin n → ℂ := fun i ↦ a (I i) * q ^ m i
  let p : Fin n → ℂ → ℂ := fun i w ↦ (TauCeti.qPochhammerInf (a (I i) / w) q * w)⁻¹
  let G_fn : (Fin n → ℂ) → ℂ := fun x ↦
    qRootProd G q x * ∏ i : Fin n,
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x i) q * TauCeti.qPochhammerInf (b β * x i) q) /
          ((∏ β ∈ Finset.univ.erase (I i), TauCeti.qPochhammerInf (a β / x i) q) *
            ∏ β : Fin r, TauCeti.qPochhammerInf (a β * x i) q)) *
        z ^ (localLogQ q (a (I i)) (m i) (x i)) *
        q ^ (((κ : ℂ) / 2) * (localLogQ q (a (I i)) (m i) (x i)) ^ 2)
  let U : Fin n → Set ℂ := fun i ↦
    (fun w : ℂ ↦ w / poles i) ⁻¹' Complex.slitPlane ∩
      ((⋂ β ∈ Finset.univ.erase (I i),
          {w : ℂ | w ≠ 0 ∧ TauCeti.qPochhammerInf (a β / w) q ≠ 0}) ∩
        ⋂ β : Fin r, {w : ℂ | TauCeti.qPochhammerInf (a β * w) q ≠ 0})
  have hpoles_ne : ∀ i : Fin n, poles i ≠ 0 := fun i ↦ mul_ne_zero (ha₀ (I i)) (pow_ne_zero _ hq₀)
  have hsplit : qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m =
      fun x ↦ G_fn x * ∏ i : Fin n, p i (x i) := by
    ext x; simp only [qMellinBarnesSWBCDIntegrandLocal, G_fn, p]
    rw [mul_assoc (qRootProd G q x), ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [phiSingleBCDIntegrandLocal, Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun β ↦ TauCeti.qPochhammerInf (a β / x i) q) (Finset.mem_univ (I i))]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hU_open : ∀ i : Fin n, IsOpen (U i) := fun i ↦
    (Complex.isOpen_slitPlane.preimage (continuous_id.div_const (poles i))).inter
      ((isOpen_biInter_finset fun _ _ ↦ isOpen_qPochhammerInf_div_ne_zero hq).inter
        (isOpen_iInter_of_finite fun _ ↦ isOpen_qPochhammerInf_mul_ne_zero hq))
  have hpoles_U : ∀ i : Fin n, poles i ∈ U i := fun i ↦
    ⟨by simp only [Set.mem_preimage, div_self (hpoles_ne i), Complex.one_mem_slitPlane],
     ⟨by simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact fun β hβ ↦ ⟨hpoles_ne i,
        qPochhammerInf_zpow_neg_ne_zero_bcd hq hq₀ (ha₀ β) (ha₀ (I i))
          (ha_inf_div i β hβ) (ha_inf_div_opp i β hβ) (m i)⟩,
      by simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact fun β ↦
        qPochhammerInf_mul_q_pow_ne_zero hq (ha_inf_mul i β) (m i)⟩⟩
  have hG : ∀ x ∈ Set.pi Set.univ U, ∀ i : Fin n,
      AnalyticAt ℂ (fun w ↦ G_fn (Function.update x i w)) (x i) := by
    intro x hx i
    have hU_mem : ∀ j : Fin n, x j ∈ U j := fun j ↦ hx j (Set.mem_univ j)
    have hx_ne : ∀ j : Fin n, x j ≠ 0 := fun j h ↦ Complex.slitPlane_ne_zero
      (by simpa only [Set.mem_preimage, h, zero_div] using (hU_mem j).1) rfl
    refine (analyticAt_qRootProd_update G hq hx_ne i).mul
      (Finset.analyticAt_fun_prod _ fun j _ ↦ ?_)
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      have hden_ne : (∏ β ∈ Finset.univ.erase (I j), TauCeti.qPochhammerInf (a β / x j) q) *
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β * x j) q) ≠ 0 :=
        mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ((Set.mem_iInter₂.mp (hU_mem j).2.1) β hβ).2)
          (Finset.prod_ne_zero_iff.mpr fun β _ ↦ (Set.mem_iInter.mp (hU_mem j).2.2) β)
      have hlog_an := analyticAt_localLogQ_of_slit_bcd (q := q) (a₀ := a (I j)) (m j) (hU_mem j).1
      exact (((analyticAt_phiSingleBCD_num hq b (hx_ne j)).div
          (analyticAt_phiSingleBCD_den hq a (I j) (hx_ne j)) hden_ne).mul
        (analyticAt_cpow_const_left hz₀ hlog_an)).mul
        (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  change multiPoleContourIntegral (qMellinBarnesSWBCDIntegrandLocal G q a b I κ z m) poles = _
  rw [hsplit, multiPoleContourIntegral_prod_eq G_fn p poles U hU_open hpoles_U hG
    (fun i ↦ meromorphicAt_inv_qPochhammerInf_mul_id hq (hpoles_ne i))
    (fun i ↦ neg_one_le_meromorphicOrderAt_inv_qPochhammerInf_mul_id hq hq₀ (ha₀ (I i)) (m i)),
    Finset.prod_congr rfl fun i _ ↦
      poleCircleIntegral_inv_qPochhammerInf_mul_id hq hq₀ (ha₀ (I i)) (m i)]
  dsimp only [G_fn, poles]; rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [localLogQ_at_pole hq₀ (ha₀ (I i)) (m i), ← logQ_def,
    cpow_half_mul_add_sq_bcd hq₀ hq_log (ha₀ (I i)) κ (m i)]
  have hb_arg : ∀ β : Fin s, b β / (a (I i) * q ^ m i) = b β * (a (I i))⁻¹ * q ^ (-(m i : ℤ)) :=
    fun β ↦ by rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have ha_arg : ∀ β : Fin r, a β / (a (I i) * q ^ m i) = a β * (a (I i))⁻¹ * q ^ (-(m i : ℤ)) :=
    fun β ↦ by rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  simp only [Finset.prod_mul_distrib, hb_arg, ha_arg]
  rw [phiSingleBCDCoeff_def, phiSingleACoeff_def]; ring

/-- Multi-pole Cauchy residue series evaluation of `qMellinBarnesSWBCD` under generic pole
separation of the `a`-parameters (Eq. 4.3b). -/
theorem qMellinBarnesSWBCD_eq_tsum (G : ClassicalRootType) {r s n : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0) :
    qMellinBarnesSWBCD G q a b I κ z =
      (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder G n : ℂ)) *
        (if G = .B then
          (∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)
        else 1) *
        ∑' m : Fin n → ℕ,
          qRootProd G q (fun i : Fin n ↦ a (I i) * q ^ m i) *
            ∏ i : Fin n,
              z ^ (logQ q (a (I i)) + (m i : ℂ)) *
                q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                phiSingleBCDCoeff q a b (I i) κ (m i) := by
  rw [qMellinBarnesSWBCD_def]
  exact congrArg _ (tsum_congr fun m ↦
    multiPoleContourIntegral_qMellinBarnesSWBCDIntegrandLocal G hq hq₀ hq_log a b I κ hz₀ ha₀
      ha_inf_div ha_inf_div_opp ha_inf_mul m)

/-- On a neighborhood of `fun i ↦ a (I i) * (q_re : ℂ) ^ m i`, `qMellinBarnesSWBCDIntegrandLocal`
agrees with the principal-branch integrand `qMellinBarnesSWBCDIntegrand` when `0 < q_re < 1` and
`a (I i) ∈ Complex.slitPlane`. -/
theorem qMellinBarnesSWBCDIntegrandLocal_eq_principal_nhds (G : ClassicalRootType) {r s n : ℕ}
    {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (ha_slit : ∀ i : Fin n, a (I i) ∈ Complex.slitPlane)
    (κ : ℤ) (z : ℂ) (m : Fin n → ℕ) :
    qMellinBarnesSWBCDIntegrandLocal G (q_re : ℂ) a b I κ z m =ᶠ[
        𝓝 (fun i ↦ a (I i) * (q_re : ℂ) ^ m i)]
      qMellinBarnesSWBCDIntegrand G (q_re : ℂ) a b κ z := by
  have hcomp : ∀ i : Fin n,
      (fun x : Fin n → ℂ ↦ phiSingleBCDIntegrandLocal (q_re : ℂ) a b (I i) κ z (m i) (x i)) =ᶠ[
          𝓝 (fun j ↦ a (I j) * (q_re : ℂ) ^ m j)]
        (fun x : Fin n → ℂ ↦ phiSingleBCDIntegrand (q_re : ℂ) a b κ z (x i)) := fun i ↦
    (continuousAt_apply i (fun j ↦ a (I j) * (q_re : ℂ) ^ m j)).tendsto.eventually
      (phiSingleBCDIntegrandLocal_eq_principal_nhds hq0 hq1 a b (I i) (ha_slit i) κ z (m i))
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  simp only [qMellinBarnesSWBCDIntegrandLocal, qMellinBarnesSWBCDIntegrand]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ hx i)

/-- The iterated multivariable small-circle Cauchy contour integral of `qMellinBarnesSWBCDIntegrand`
around `fun i ↦ a (I i) * (q_re : ℂ) ^ m i` agrees with that of `qMellinBarnesSWBCDIntegrandLocal`
when `0 < q_re < 1` and `a (I i) ∈ Complex.slitPlane`. -/
theorem multiPoleContourIntegral_qMellinBarnesSWBCDIntegrand_eq_local (G : ClassicalRootType)
    {r s n : ℕ} {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (ha_slit : ∀ i : Fin n, a (I i) ∈ Complex.slitPlane)
    (κ : ℤ) (z : ℂ) (m : Fin n → ℕ) :
    multiPoleContourIntegral (qMellinBarnesSWBCDIntegrand G (q_re : ℂ) a b κ z)
        (fun i ↦ a (I i) * (q_re : ℂ) ^ m i) =
      multiPoleContourIntegral (qMellinBarnesSWBCDIntegrandLocal G (q_re : ℂ) a b I κ z m)
        (fun i ↦ a (I i) * (q_re : ℂ) ^ m i) :=
  (multiPoleContourIntegral_congr_nhds_bcd
    (qMellinBarnesSWBCDIntegrandLocal_eq_principal_nhds G hq0 hq1 a b I ha_slit κ z m)).symm

private lemma phiSingleBCDCoeff_shift_kappa {r s : ℕ} {q : ℂ} (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (ha₀ : a α ≠ 0)
    (κ Δκ : ℤ) (m : ℕ) :
    phiSingleBCDCoeff q a b α (κ - Δκ) m =
      q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ))) *
        (a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ))) *
        phiSingleBCDCoeff q a b α κ m := by
  have hq_half0 : a α * q ^ ((1 : ℂ) / 2) ≠ 0 :=
    mul_ne_zero ha₀ ((Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _)
  have hq_quad : q ^ (((κ - Δκ) * ((m.choose 2 : ℕ) : ℤ))) =
      q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ))) * q ^ ((κ : ℤ) * ((m.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq₀]; congr 1; ring
  have ha_lin : (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - Δκ) * (m : ℤ))) =
      (a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ))) *
        (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) := by
    rw [← zpow_add₀ hq_half0]; congr 1; ring
  rw [phiSingleBCDCoeff_def, phiSingleACoeff_def, phiSingleBCDCoeff_def, phiSingleACoeff_def,
    hq_quad, ha_lin]
  ring

private noncomputable def bcdResidueFactor {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) (k : ℕ) : ℂ :=
  z ^ (logQ q (a α) + (k : ℂ)) * q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
    phiSingleBCDCoeff q a b α κ k

private noncomputable def cdShiftedTerm {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ Δκ : ℤ) (w : ℂ) (k : ℕ) : ℂ :=
  q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
    (w ^ (logQ q (a α) + (k : ℂ)) *
      q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
      phiSingleBCDCoeff q a b α (κ - Δκ) k)

private lemma summable_norm_cdShiftedTerm {r s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ Δκ : ℤ) {w : ℂ} (hw₀ : w ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (hcw : (s : ℤ) - r < κ - Δκ ∨
      (κ - Δκ = (s : ℤ) - r ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
          q ^ (((r : ℂ) - s) / 2) * w‖ < 1)) :
    Summable fun k : ℕ ↦ ‖cdShiftedTerm q a b α κ Δκ w k‖ := by
  let C_α : ℂ := q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) * w ^ (logQ q (a α)) *
    q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2)
  refine ((summable_norm_pow_mul_phiSingleBCDCoeff hq hq₀ a b α (κ - Δκ) w ha₀ hcw).mul_left
    ‖C_α‖).congr fun k ↦ ?_
  change ‖C_α‖ * ‖w ^ k * phiSingleBCDCoeff q a b α (κ - Δκ) k‖ = _
  rw [← norm_mul]; congr 1; dsimp only [C_α, cdShiftedTerm]
  rw [Complex.cpow_add _ _ hw₀, Complex.cpow_natCast]; ring

private lemma cd_single_term_bridge {r s : ℕ} {q : ℂ} (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (ha₀ : a α ≠ 0)
    (κ Δκ : ℤ) {z : ℂ} (hz₀ : z ≠ 0) (e : ℤ) (m : ℕ)
    (hbranch : (z * q ^ e) ^ (logQ q (a α)) = z ^ (logQ q (a α)) * (a α) ^ e) :
    cdShiftedTerm q a b α κ Δκ (z * q ^ e) m =
      ((a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ))) *
          q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ)))) *
        bcdResidueFactor q a b α κ z m * (a α * q ^ m) ^ e := by
  have harg0 : z * q ^ e ≠ 0 := mul_ne_zero hz₀ (zpow_ne_zero e hq₀)
  have hq_log : q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
      q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) =
      q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) := by
    rw [← Complex.cpow_add _ _ hq₀]; congr 1; push_cast; ring
  have hqe_m : (q ^ e) ^ m = (q ^ m) ^ e := by
    rw [← zpow_natCast (q ^ e) m, ← zpow_natCast q m, ← _root_.zpow_mul, ← _root_.zpow_mul,
      mul_comm e (m : ℤ)]
  dsimp only [cdShiftedTerm, bcdResidueFactor]
  rw [Complex.cpow_add _ _ harg0, Complex.cpow_add _ _ hz₀, Complex.cpow_natCast,
    Complex.cpow_natCast, hbranch, mul_pow, hqe_m, mul_zpow (a α) (q ^ m) e,
    phiSingleBCDCoeff_shift_kappa hq₀ a b α ha₀ κ Δκ m]
  calc _ = (q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2)) *
        ((a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ))) * q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ)))) *
        (z ^ (logQ q (a α)) * z ^ m * phiSingleBCDCoeff q a b α κ m) *
        ((a α) ^ e * (q ^ m) ^ e) := by ring
    _ = _ := by rw [hq_log]; ring

private lemma b_single_term_bridge {r s n : ℕ} {q : ℂ} (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (ha₀ : a α ≠ 0)
    (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0) (e : ℤ) (s_exp : ℂ)
    (hs_exp : s_exp = (e : ℂ) + (1 : ℂ) / 2) (m : ℕ)
    (hbranch : (z * q ^ s_exp) ^ (logQ q (a α)) = z ^ (logQ q (a α)) * (a α) ^ s_exp) :
    (a α) ^ (-(1 / 2 : ℂ)) * q ^ ((((2 * (n : ℤ) - 1 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
      ((-1 : ℂ) ^ m * (z * q ^ s_exp) ^ (logQ q (a α) + (m : ℂ)) *
        q ^ ((((κ - (2 * (n : ℤ) - 1) : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleBCDCoeff q a b α (κ - (2 * (n : ℤ) - 1)) m) =
    ((-1 : ℂ) ^ m * (a α) ^ (-(m : ℤ)) * q ^ (-(((m.choose 2 : ℕ) : ℤ))) *
        (a α * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m : ℤ))) *
        q ^ (-((2 * ((n : ℤ) - 1)) * ((m.choose 2 : ℕ) : ℤ)))) *
      bcdResidueFactor q a b α κ z m * (a α * q ^ m) ^ e := by
  let Δκ : ℤ := 2 * (n : ℤ) - 1
  have harg0 : z * q ^ s_exp ≠ 0 :=
    mul_ne_zero hz₀ ((Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _)
  have hq_log : q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
      q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) =
      q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) := by
    rw [← Complex.cpow_add _ _ hq₀]; congr 1; push_cast; ring
  have hq_quad : q ^ (-(((m.choose 2 : ℕ) : ℤ))) *
      q ^ (-((2 * ((n : ℤ) - 1)) * ((m.choose 2 : ℕ) : ℤ))) =
      q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hq₀]; congr 1; dsimp [Δκ]; ring
  have ha_e : (a α) ^ (-(1 / 2 : ℂ)) * (a α) ^ s_exp = (a α) ^ e := by
    rw [← Complex.cpow_add _ _ ha₀, hs_exp, show -(1 / 2 : ℂ) + ((e : ℂ) + (1 : ℂ) / 2) =
      (e : ℂ) by ring, Complex.cpow_intCast]
  have hqs_m : (q ^ s_exp) ^ m = (q ^ m) ^ e * (q ^ ((1 : ℂ) / 2)) ^ m := by
    rw [hs_exp, Complex.cpow_add _ _ hq₀, Complex.cpow_intCast, mul_pow,
      ← zpow_natCast (q ^ e) m, ← zpow_natCast q m, ← _root_.zpow_mul, ← _root_.zpow_mul,
      mul_comm e (m : ℤ)]
  have ha_lin : (q ^ ((1 : ℂ) / 2)) ^ m * (a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ))) =
      (a α) ^ (-(m : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m : ℤ))) := by
    rw [mul_zpow (a α) (q ^ ((1 : ℂ) / 2)), mul_zpow (a α) (q ^ ((1 : ℂ) / 2)),
      ← zpow_natCast (q ^ ((1 : ℂ) / 2)) m, cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀,
      cpow_zpow_eq q hq₀, ← mul_assoc (q ^ _), mul_comm (q ^ _) ((a α) ^ _),
      ← mul_assoc ((a α) ^ _), mul_assoc ((a α) ^ _), ← Complex.cpow_add _ _ hq₀,
      show (a α) ^ (-(Δκ * (m : ℤ))) =
        (a α) ^ (-(m : ℤ)) * (a α) ^ (-(2 * ((n : ℤ) - 1) * (m : ℤ))) by
        rw [← zpow_add₀ ha₀]; congr 1; dsimp [Δκ]; ring,
      show ((1 : ℂ) / 2) * ((m : ℤ) : ℂ) + ((1 : ℂ) / 2) * ((-(Δκ * (m : ℤ)) : ℤ) : ℂ) =
        ((1 : ℂ) / 2) * ((-(2 * ((n : ℤ) - 1) * (m : ℤ)) : ℤ) : ℂ) by dsimp [Δκ]; push_cast; ring]
  change (a α) ^ (-(1 / 2 : ℂ)) * q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
      ((-1 : ℂ) ^ m * (z * q ^ s_exp) ^ (logQ q (a α) + (m : ℂ)) *
        q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleBCDCoeff q a b α (κ - Δκ) m) = _
  dsimp only [bcdResidueFactor]
  rw [Complex.cpow_add _ _ harg0, Complex.cpow_add _ _ hz₀, Complex.cpow_natCast,
    Complex.cpow_natCast, hbranch, mul_pow, hqs_m, mul_zpow (a α) (q ^ m) e,
    phiSingleBCDCoeff_shift_kappa hq₀ a b α ha₀ κ Δκ m]
  calc _ = ((a α) ^ (-(1 / 2 : ℂ)) * (a α) ^ s_exp) *
        (q ^ (((Δκ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2)) *
        q ^ (-(Δκ * ((m.choose 2 : ℕ) : ℤ))) *
        ((q ^ ((1 : ℂ) / 2)) ^ m * (a α * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m : ℤ)))) *
        (-1 : ℂ) ^ m * (z ^ (logQ q (a α)) * z ^ m) *
        phiSingleBCDCoeff q a b α κ m * (q ^ m) ^ e := by ring
    _ = _ := by rw [ha_e, hq_log, ← hq_quad, ha_lin]; ring

/-- **Theorem 4.5 (Type $B_n$)** (repaired Eq. (4.22)): skew-symmetrized $q$-Casoratian determinant
formula for the type-$B_n$ $q$-deformed Mellin--Barnes SW integral. -/
theorem qMellinBarnesSWBCD_B_eq_qCasoratian {r s n : ℕ}
    {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0)
    (hbranch_pos : ∀ i j : Fin n,
      (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) ^ (logQ q (a (I i))) =
        z ^ (logQ q (a (I i))) * (a (I i)) ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ)))
    (hbranch_neg : ∀ i j : Fin n,
      (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ)))) ^ (logQ q (a (I i))) =
        z ^ (logQ q (a (I i))) * (a (I i)) ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))))
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) - 1) ∨
      (κ - (2 * (n : ℤ) - 1) = (s : ℤ) - r ∧
        ∀ j : Fin n,
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ)))‖ < 1 ∧
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))))‖ < 1)) :
    qMellinBarnesSWBCD .B q a b I κ z =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
        ellipticVandermondeB q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .B n q a b (I i) κ (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) -
            phiTypeBCDRepaired .B n q a b (I i) κ
              (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))))).det := by
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .B n : ℂ)) = 1 := by
    simp [weylGroupOrder_def, Nat.factorial_ne_zero]
  let Δκ : ℤ := 2 * (n : ℤ) - 1
  let term_B : Fin n → ℂ → ℕ → ℂ := fun i w k ↦
    (a (I i)) ^ (-(1 / 2 : ℂ)) * q ^ (((Δκ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
      ((-1 : ℂ) ^ k * w ^ (logQ q (a (I i)) + (k : ℂ)) *
        q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
        phiSingleBCDCoeff q a b (I i) (κ - Δκ) k)
  have hrew : qMellinBarnesSWBCD .B q a b I κ z =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
        ellipticVandermondeB q (fun i ↦ a (I i)) *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun i j : Fin n ↦
            term_B i (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) (m i) -
              term_B i (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ)))) (m i)).det := by
    rw [qMellinBarnesSWBCD_eq_tsum .B hq hq₀ hq_log a b I κ hz₀ ha₀ ha_inf_div ha_inf_div_opp
      ha_inf_mul]
    simp only [hweyl, ↓reduceIte, one_mul, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hshort : (∏ i : Fin n, thetaQ q (a (I i) * q ^ m i)) =
        (∏ i : Fin n, thetaQ q (a (I i))) * ∏ i : Fin n, ((-1 : ℂ) ^ (m i) *
          (a (I i)) ^ (-(m i : ℤ)) * q ^ (-(((m i).choose 2 : ℕ) : ℤ))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast q (m i), thetaQ_shift hq hq₀ (ha₀ (I i)) (m i : ℤ),
        ← cast_choose_two_bcd (m i), show -(a (I i)) = (-1 : ℂ) * a (I i) by ring, mul_zpow,
        show (-1 : ℂ) ^ (-(m i : ℤ)) = (-1 : ℂ) ^ (m i) by
          rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]]
      ring
    have hq_split : qRootProd .B q (fun i : Fin n ↦ a (I i) * q ^ m i) =
        ellipticVandermondeB q (fun i ↦ a (I i)) *
          (∏ i : Fin n, ((-1 : ℂ) ^ (m i) * (a (I i)) ^ (-(m i : ℤ)) *
            q ^ (-(((m i).choose 2 : ℕ) : ℤ)) *
            (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ))))) *
          (Matrix.of fun i j : Fin n ↦
            (a (I i) * q ^ m i) ^ ((n - 1 - j.1 : ℕ) : ℤ) -
              (a (I i) * q ^ m i) ^ (-((n - j.1 : ℕ) : ℤ))).det := by
      rw [qRootProd_eq_mul_thetaQ .B hq,
        prod_thetaQ_B_eq_det q (z := fun i : Fin n ↦ a (I i) * q ^ m i)
          (fun i ↦ mul_ne_zero (ha₀ (I i)) (pow_ne_zero _ hq₀)),
        ellipticVandermondeB_def, ellipticVandermondeB_def, hshort,
        thetaQ_shift_typeD_prod hq hq₀ (fun i ↦ a (I i)) (fun i ↦ ha₀ (I i)) m,
        ← ellipticVandermondeD_def]
      dsimp only
      have hcomb_B : (∏ i : Fin n, (-1 : ℂ) ^ m i * (a (I i)) ^ (-(m i : ℤ)) *
            q ^ (-(((m i).choose 2 : ℕ) : ℤ))) *
          (∏ i : Fin n, (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) =
          ∏ i : Fin n, ((-1 : ℂ) ^ m i * (a (I i)) ^ (-(m i : ℤ)) *
            q ^ (-(((m i).choose 2 : ℕ) : ℤ)) *
            (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [← hcomb_B]; ring
    have hdet_eq :
        (∏ i : Fin n, ((-1 : ℂ) ^ (m i) * (a (I i)) ^ (-(m i : ℤ)) *
            q ^ (-(((m i).choose 2 : ℕ) : ℤ)) *
            (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) *
            bcdResidueFactor q a b (I i) κ z (m i)) *
          (Matrix.of fun i j : Fin n ↦
            (a (I i) * q ^ m i) ^ ((n - 1 - j.1 : ℕ) : ℤ) -
              (a (I i) * q ^ m i) ^ (-((n - j.1 : ℕ) : ℤ))).det =
        (Matrix.of fun i j : Fin n ↦
          term_B i (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) (m i) -
            term_B i (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ)))) (m i)).det := by
      rw [← Matrix.det_mul_column]; congr 1; ext i j; simp only [Matrix.of_apply]
      have hj_lt : j.1 < n := j.2
      have hs_pos : (n : ℂ) - 1 / 2 - (j.1 : ℂ) =
          (((n - 1 - j.1 : ℕ) : ℤ) : ℂ) + (1 : ℂ) / 2 := by
        rw [Int.cast_natCast, Nat.cast_sub (by omega : j.1 ≤ n - 1),
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      have hs_neg : -((n : ℂ) - 1 / 2 - (j.1 : ℂ)) =
          (((-((n - j.1 : ℕ) : ℤ)) : ℤ) : ℂ) + (1 : ℂ) / 2 := by
        push_cast [Nat.cast_sub hj_lt.le]; ring
      have hb1 := b_single_term_bridge (n := n) hq₀ a b (I i) (ha₀ (I i)) κ hz₀
        ((n - 1 - j.1 : ℕ) : ℤ) ((n : ℂ) - 1 / 2 - (j.1 : ℂ)) hs_pos (m i) (hbranch_pos i j)
      have hb2 := b_single_term_bridge (n := n) hq₀ a b (I i) (ha₀ (I i)) κ hz₀
        (-((n - j.1 : ℕ) : ℤ)) (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))) hs_neg (m i) (hbranch_neg i j)
      dsimp only [term_B, Δκ]; rw [hb1, hb2]; ring
    change ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
            (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
          (qRootProd .B q (fun i : Fin n ↦ a (I i) * q ^ m i) *
            ∏ i : Fin n, bcdResidueFactor q a b (I i) κ z (m i)) = _
    have h_alg : ∀ A B C D E : ℂ, A * (((B * C) * D) * E) = A * B * ((C * E) * D) :=
      fun _ _ _ _ _ ↦ by ring
    rw [hq_split, h_alg, ← Finset.prod_mul_distrib, hdet_eq]
  have hsum_term : ∀ (i : Fin n) (w : ℂ), w ≠ 0 →
      ((s : ℤ) - r < κ - Δκ ∨ (κ - Δκ = (s : ℤ) - r ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * q ^ (((r : ℂ) - s) / 2) * w‖ < 1)) →
      Summable fun k : ℕ ↦ ‖term_B i w k‖ := by
    intro i w hw₀ hcw
    have hcw_neg : (s : ℤ) - r < κ - Δκ ∨ (κ - Δκ = (s : ℤ) - r ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * q ^ (((r : ℂ) - s) / 2) * (-w)‖ < 1) :=
      hcw.elim Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, by rwa [mul_neg, norm_neg]⟩
    let C_i : ℂ := (a (I i)) ^ (-(1 / 2 : ℂ)) * q ^ (((Δκ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
      w ^ (logQ q (a (I i))) * q ^ ((((κ - Δκ : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2)
    refine ((summable_norm_pow_mul_phiSingleBCDCoeff hq hq₀ a b (I i) (κ - Δκ) (-w) ha₀
      hcw_neg).mul_left ‖C_i‖).congr fun k ↦ ?_
    change ‖C_i‖ * ‖(-w) ^ k * phiSingleBCDCoeff q a b (I i) (κ - Δκ) k‖ = _
    rw [← norm_mul]; congr 1; dsimp only [C_i, term_B]
    rw [Complex.cpow_add _ _ hw₀, Complex.cpow_natCast, neg_eq_neg_one_mul w, mul_pow]; ring
  have hq_nz : ∀ s : ℂ, z * q ^ s ≠ 0 := fun _ ↦
    mul_ne_zero hz₀ ((Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _)
  have hsum_pos : ∀ i j : Fin n,
      Summable fun k : ℕ ↦ ‖term_B i (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) k‖ := fun i j ↦
    hsum_term i _ (hq_nz _) (hconv.elim Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, (hlt j).1⟩)
  have hsum_neg : ∀ i j : Fin n,
      Summable fun k : ℕ ↦ ‖term_B i (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ)))) k‖ := fun i j ↦
    hsum_term i _ (hq_nz _) (hconv.elim Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, (hlt j).2⟩)
  have hentry_sum : ∀ i j : Fin n, Summable fun k : ℕ ↦
      ‖term_B i (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) k -
        term_B i (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ)))) k‖ := fun i j ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      ((hsum_pos i j).add (hsum_neg i j))
  rw [hrew, tsum_pi_det_row_eq_det_tsum _ hentry_sum]
  refine congrArg (((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
    ellipticVandermondeB q (fun i ↦ a (I i)) * ·)
    (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp only [Matrix.of_apply]
  rw [((hsum_pos i j).of_norm).tsum_sub ((hsum_neg i j).of_norm)]
  simp only [phiTypeBCDRepaired, term_B, Δκ, ← tsum_mul_left]

private lemma qMellinBarnesSWBCD_CD_tsum_det {r s n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r)
    (κ Δκ : ℤ) {z : ℂ} (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0)
    (e : Fin n → ℤ) (sgn : ℂ)
    (hconv : (s : ℤ) - r < κ - Δκ ∨ (κ - Δκ = (s : ℤ) - r ∧
      ∀ j : Fin n,
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * q ^ (((r : ℂ) - s) / 2) *
          (z * q ^ (e j))‖ < 1 ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * q ^ (((r : ℂ) - s) / 2) *
          (z * q ^ (-(e j)))‖ < 1)) :
    (∑' m : Fin n → ℕ, (Matrix.of fun i j : Fin n ↦
        cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (e j)) (m i) +
          sgn * cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-(e j))) (m i)).det) =
      (Matrix.of fun i j : Fin n ↦
        q ^ (((Δκ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
          phiSingleBCD q a b (I i) (κ - Δκ) (z * q ^ (e j)) +
          sgn * (q ^ (((Δκ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
            phiSingleBCD q a b (I i) (κ - Δκ) (z * q ^ (-(e j))))).det := by
  have hsum_pos : ∀ i j : Fin n, Summable fun k : ℕ ↦
      ‖cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (e j)) k‖ := fun i j ↦
    summable_norm_cdShiftedTerm hq hq₀ a b (I i) κ Δκ (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))
      ha₀ (hconv.elim Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, (hlt j).1⟩)
  have hsum_neg : ∀ i j : Fin n, Summable fun k : ℕ ↦
      ‖cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-(e j))) k‖ := fun i j ↦
    summable_norm_cdShiftedTerm hq hq₀ a b (I i) κ Δκ (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))
      ha₀ (hconv.elim Or.inl fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, (hlt j).2⟩)
  have hentry_sum : ∀ i j : Fin n, Summable fun k : ℕ ↦
      ‖cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (e j)) k +
        sgn * cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-(e j))) k‖ := fun i j ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ (norm_add_le _ _).trans (by rw [norm_mul]))
      ((hsum_pos i j).add ((hsum_neg i j).mul_left ‖sgn‖))
  rw [tsum_pi_det_row_eq_det_tsum _ hentry_sum]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  rw [((hsum_pos i j).of_norm).tsum_add (((hsum_neg i j).of_norm).mul_left sgn), tsum_mul_left,
    phiSingleBCD_eq_tsum hq hq₀ hq_log a b (I i) (κ - Δκ) (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))
      ha₀ (ha_inf_div i) (ha_inf_div_opp i) (ha_inf_mul i),
    phiSingleBCD_eq_tsum hq hq₀ hq_log a b (I i) (κ - Δκ) (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))
      ha₀ (ha_inf_div i) (ha_inf_div_opp i) (ha_inf_mul i)]
  simp only [cdShiftedTerm, ← tsum_mul_left]

private lemma qMellinBarnesSWBCD_CD_det_mul {r s n : ℕ} {q : ℂ} (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ Δκ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (hbranch : ∀ i : Fin n, ∀ e : ℤ,
      (z * q ^ e) ^ (logQ q (a (I i))) = z ^ (logQ q (a (I i))) * (a (I i)) ^ e)
    (e : Fin n → ℤ) (sgn : ℂ) (m : Fin n → ℕ) :
    (∏ i : Fin n, ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m i : ℤ))) *
          q ^ (-(Δκ * ((m i).choose 2 : ℤ)))) * bcdResidueFactor q a b (I i) κ z (m i)) *
        (Matrix.of fun i j : Fin n ↦
          (a (I i) * q ^ m i) ^ (e j) + sgn * (a (I i) * q ^ m i) ^ (-(e j))).det =
      (Matrix.of fun i j : Fin n ↦
        cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (e j)) (m i) +
          sgn * cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-(e j))) (m i)).det := by
  rw [← Matrix.det_mul_column]; congr 1; ext i j; simp only [Matrix.of_apply]
  rw [cd_single_term_bridge hq₀ a b (I i) (ha₀ (I i)) κ Δκ hz₀ (e j) (m i) (hbranch i _),
    cd_single_term_bridge hq₀ a b (I i) (ha₀ (I i)) κ Δκ hz₀ (-(e j)) (m i) (hbranch i _)]
  ring

/-- **Theorem 4.5 (Type $C_n$)** (repaired Eq. (4.22)): skew-symmetrized $q$-Casoratian determinant
formula for the type-$C_n$ $q$-deformed Mellin--Barnes SW integral. -/
theorem qMellinBarnesSWBCD_C_eq_qCasoratian {r s n : ℕ}
    {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0)
    (hbranch : ∀ i : Fin n, ∀ e : ℤ,
      (z * q ^ e) ^ (logQ q (a (I i))) = z ^ (logQ q (a (I i))) * (a (I i)) ^ e)
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) + 2) ∨
      (κ - (2 * (n : ℤ) + 2) = (s : ℤ) - r ∧
        ∀ j : Fin n,
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ ((n - j.1 : ℕ) : ℤ))‖ < 1 ∧
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ (-((n - j.1 : ℕ) : ℤ)))‖ < 1)) :
    qMellinBarnesSWBCD .C q a b I κ z =
      ellipticVandermondeC q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .C n q a b (I i) κ (z * q ^ ((n - j.1 : ℕ) : ℤ)) -
            phiTypeBCDRepaired .C n q a b (I i) κ (z * q ^ (-((n - j.1 : ℕ) : ℤ)))).det := by
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .C n : ℂ)) = 1 := by
    simp [weylGroupOrder_def, Nat.factorial_ne_zero]
  let Δκ : ℤ := 2 * (n : ℤ) + 2
  have hrew : qMellinBarnesSWBCD .C q a b I κ z =
      ellipticVandermondeC q (fun i ↦ a (I i)) *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun i j : Fin n ↦
            cdShiftedTerm q a b (I i) κ Δκ (z * q ^ ((n - j.1 : ℕ) : ℤ)) (m i) -
              cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-((n - j.1 : ℕ) : ℤ))) (m i)).det := by
    rw [qMellinBarnesSWBCD_eq_tsum .C hq hq₀ hq_log a b I κ hz₀ ha₀ ha_inf_div ha_inf_div_opp
      ha_inf_mul]
    simp only [hweyl, show (ClassicalRootType.C = ClassicalRootType.B) = False by decide,
      ↓reduceIte, one_mul, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hlong_prod : (∏ i : Fin n, (a (I i) * q ^ m i)⁻¹ * thetaQ q ((a (I i) * q ^ m i) ^ 2)) =
        (∏ i : Fin n, (a (I i))⁻¹ * thetaQ q (a (I i) ^ 2)) *
          ∏ i : Fin n, ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(4 * (m i : ℤ))) *
            q ^ (-(4 * ((m i).choose 2 : ℤ)))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [thetaQ_shift_typeC_long hq hq₀ (ha₀ (I i)) (m i)]; ring
    have hq_split : qRootProd .C q (fun i : Fin n ↦ a (I i) * q ^ m i) =
        ellipticVandermondeC q (fun i ↦ a (I i)) *
          (∏ i : Fin n, ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m i : ℤ))) *
            q ^ (-(Δκ * ((m i).choose 2 : ℤ))))) *
          (Matrix.of fun i j : Fin n ↦
            (a (I i) * q ^ m i) ^ ((n - j.1 : ℕ) : ℤ) -
              (a (I i) * q ^ m i) ^ (-((n - j.1 : ℕ) : ℤ))).det := by
      rw [qRootProd_eq_mul_thetaQ .C hq,
        prod_thetaQ_C_eq_det q (z := fun i : Fin n ↦ a (I i) * q ^ m i)
          (fun i ↦ mul_ne_zero (ha₀ (I i)) (pow_ne_zero _ hq₀)),
        ellipticVandermondeC_def, ellipticVandermondeC_def, hlong_prod,
        thetaQ_shift_typeD_prod hq hq₀ (fun i ↦ a (I i)) (fun i ↦ ha₀ (I i)) m,
        ← ellipticVandermondeD_def]
      dsimp only
      have hcomb_prod : (∏ i : Fin n, (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(4 * (m i : ℤ))) *
            q ^ (-(4 * ((m i).choose 2 : ℤ)))) *
          (∏ i : Fin n, (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) =
          ∏ i : Fin n, ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m i : ℤ))) *
            q ^ (-(Δκ * ((m i).choose 2 : ℤ)))) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hqh0 : a (I i) * q ^ ((1 : ℂ) / 2) ≠ 0 := mul_ne_zero (ha₀ (I i))
          ((Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _)
        rw [show _ * _ = ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(4 * (m i : ℤ))) *
              (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ)))) *
            (q ^ (-(4 * ((m i).choose 2 : ℤ))) *
              q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) by ring,
          ← zpow_add₀ hqh0, ← zpow_add₀ hq₀]
        congr 2 <;> [congr 1; congr 1] <;> (dsimp [Δκ]; ring)
      have h_alg1 : ∀ A B C D E : ℂ, ((A * B) * (C * D)) * E = ((A * C) * (B * D)) * E :=
        fun _ _ _ _ _ ↦ by ring
      rw [h_alg1, hcomb_prod]
    have hdet := qMellinBarnesSWBCD_CD_det_mul hq₀ a b I κ Δκ hz₀ ha₀ hbranch
      (fun j ↦ ((n - j.1 : ℕ) : ℤ)) (-1) m
    simp only [neg_one_mul, ← sub_eq_add_neg] at hdet
    change qRootProd .C q (fun i : Fin n ↦ a (I i) * q ^ m i) *
        (∏ i : Fin n, bcdResidueFactor q a b (I i) κ z (m i)) = _
    have h_alg2 : ∀ A B C D : ℂ, ((A * B) * C) * D = A * ((B * D) * C) :=
      fun _ _ _ _ ↦ by ring
    rw [hq_split, h_alg2, ← Finset.prod_mul_distrib, hdet]
  rw [hrew]
  have hts := qMellinBarnesSWBCD_CD_tsum_det hq hq₀ hq_log a b I κ Δκ hz₀ ha₀
    ha_inf_div ha_inf_div_opp ha_inf_mul (fun j ↦ ((n - j.1 : ℕ) : ℤ)) (-1) hconv
  simp only [neg_one_mul, ← sub_eq_add_neg, phiTypeBCDRepaired, Δκ] at hts ⊢; rw [hts]

/-- **Theorem 4.5 (Type $D_n$)** (repaired Eq. (4.22)): symmetrized $q$-Casoratian determinant
formula for the type-$D_n$ $q$-deformed Mellin--Barnes SW integral (`1 ≤ n`). -/
theorem qMellinBarnesSWBCD_D_eq_qCasoratian {r s n : ℕ} (hn : 1 ≤ n)
    {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r, TauCeti.qPochhammerInf (a β * a (I i)) q ≠ 0)
    (hbranch : ∀ i : Fin n, ∀ e : ℤ,
      (z * q ^ e) ^ (logQ q (a (I i))) = z ^ (logQ q (a (I i))) * (a (I i)) ^ e)
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) - 2) ∨
      (κ - (2 * (n : ℤ) - 2) = (s : ℤ) - r ∧
        ∀ j : Fin n,
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ ((n - 1 - j.1 : ℕ) : ℤ))‖ < 1 ∧
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * (z * q ^ (-((n - 1 - j.1 : ℕ) : ℤ)))‖ < 1)) :
    qMellinBarnesSWBCD .D q a b I κ z =
      ellipticVandermondeD q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .D n q a b (I i) κ (z * q ^ ((n - 1 - j.1 : ℕ) : ℤ)) +
            phiTypeBCDRepaired .D n q a b (I i) κ (z * q ^ (-((n - 1 - j.1 : ℕ) : ℤ)))).det := by
  have hweyl : (((2 ^ n * n.factorial : ℕ) : ℂ) / (weylGroupOrder .D n : ℂ)) = 2 := by
    simp only [weylGroupOrder_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)),
        (pow_ne_zero m (by norm_num) : (2 : ℂ) ^ m ≠ 0)]
  let Δκ : ℤ := 2 * (n : ℤ) - 2
  have hrew : qMellinBarnesSWBCD .D q a b I κ z =
      ellipticVandermondeD q (fun i ↦ a (I i)) *
        ∑' m : Fin n → ℕ,
          (Matrix.of fun i j : Fin n ↦
            cdShiftedTerm q a b (I i) κ Δκ (z * q ^ ((n - 1 - j.1 : ℕ) : ℤ)) (m i) +
              cdShiftedTerm q a b (I i) κ Δκ (z * q ^ (-((n - 1 - j.1 : ℕ) : ℤ))) (m i)).det := by
    rw [qMellinBarnesSWBCD_eq_tsum .D hq hq₀ hq_log a b I κ hz₀ ha₀ ha_inf_div ha_inf_div_opp
      ha_inf_mul]
    simp only [hweyl, show (ClassicalRootType.D = ClassicalRootType.B) = False by decide,
      ↓reduceIte, mul_one, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hq_split : 2 * qRootProd .D q (fun i : Fin n ↦ a (I i) * q ^ m i) =
        ellipticVandermondeD q (fun i ↦ a (I i)) *
          (∏ i : Fin n, ((a (I i) * q ^ ((1 : ℂ) / 2)) ^ (-(Δκ * (m i : ℤ))) *
            q ^ (-(Δκ * ((m i).choose 2 : ℤ))))) *
          (Matrix.of fun i j : Fin n ↦
            (a (I i) * q ^ m i) ^ ((n - 1 - j.1 : ℕ) : ℤ) +
              (a (I i) * q ^ m i) ^ (-((n - 1 - j.1 : ℕ) : ℤ))).det := by
      rw [qRootProd_eq_mul_thetaQ .D hq,
        prod_thetaQ_D_eq_det hn q (z := fun i : Fin n ↦ a (I i) * q ^ m i)
          (fun i ↦ mul_ne_zero (ha₀ (I i)) (pow_ne_zero _ hq₀)),
        ellipticVandermondeD_def,
        thetaQ_shift_typeD_prod hq hq₀ (fun i ↦ a (I i)) (fun i ↦ ha₀ (I i)) m,
        show (2 * ((n : ℤ) - 1)) = Δκ by dsimp [Δκ]; ring]
      ring
    have hdet := qMellinBarnesSWBCD_CD_det_mul hq₀ a b I κ Δκ hz₀ ha₀ hbranch
      (fun j ↦ ((n - 1 - j.1 : ℕ) : ℤ)) 1 m
    simp only [one_mul] at hdet
    change 2 * (qRootProd .D q (fun i : Fin n ↦ a (I i) * q ^ m i) *
        ∏ i : Fin n, bcdResidueFactor q a b (I i) κ z (m i)) = _
    have h_alg1 : ∀ A B : ℂ, 2 * (A * B) = (2 * A) * B := fun _ _ ↦ by ring
    have h_alg2 : ∀ A B C D : ℂ, ((A * B) * C) * D = A * ((B * D) * C) :=
      fun _ _ _ _ ↦ by ring
    rw [h_alg1, hq_split, h_alg2, ← Finset.prod_mul_distrib, hdet]
  rw [hrew]
  have hts := qMellinBarnesSWBCD_CD_tsum_det hq hq₀ hq_log a b I κ Δκ hz₀ ha₀
    ha_inf_div ha_inf_div_opp ha_inf_mul (fun j ↦ ((n - 1 - j.1 : ℕ) : ℤ)) 1 hconv
  simp only [one_mul, phiTypeBCDRepaired, Δκ] at hts ⊢
  rw [hts]

/-! ### Positive-real unconditional specializations of Theorem 4.5 -/

/-- **Theorem 4.5 (Type $B_n$, positive-real specialization)**: unconditional skew-symmetrized
$q$-Casoratian determinant formula for $0 < q < 1$, $a_\beta > 0$, and $z > 0$, with zero branch
callbacks. -/
theorem qMellinBarnesSWBCD_B_eq_qCasoratian_of_pos {r s n : ℕ}
    {q_re z_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (hz0 : 0 < z_re)
    (a_re : Fin r → ℝ) (ha0 : ∀ β : Fin r, 0 < a_re β)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r,
      TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) (q_re : ℂ) ≠ 0)
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) - 1)) :
    let q : ℂ := q_re; let a : Fin r → ℂ := fun β ↦ a_re β; let z : ℂ := z_re
    qMellinBarnesSWBCD .B q a b I κ z =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β) q)) *
        ellipticVandermondeB q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .B n q a b (I i) κ (z * q ^ ((n : ℂ) - 1 / 2 - (j.1 : ℂ))) -
            phiTypeBCDRepaired .B n q a b (I i) κ
              (z * q ^ (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))))).det := by
  refine qMellinBarnesSWBCD_B_eq_qCasoratian
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1)
    (Complex.ofReal_ne_zero.mpr hq0.ne') (log_ofReal_ne_zero_of_lt_one hq0 hq1)
    _ b I κ (Complex.ofReal_ne_zero.mpr hz0.ne')
    (fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne') ha_inf_div ha_inf_div_opp ha_inf_mul
    (fun i j ↦ ?_) (fun i j ↦ ?_) (Or.inl hconv)
  · rw [show ((n : ℂ) - 1 / 2 - (j.1 : ℂ)) = (((n : ℝ) - 1 / 2 - (j.1 : ℝ) : ℝ) : ℂ) by
      push_cast; rfl]
    exact ofReal_mul_rpow_cpow_logQ hq0 hq1 (ha0 (I i)) hz0 _
  · rw [show (-((n : ℂ) - 1 / 2 - (j.1 : ℂ))) = (((-((n : ℝ) - 1 / 2 - (j.1 : ℝ))) : ℝ) : ℂ) by
      push_cast; rfl]
    exact ofReal_mul_rpow_cpow_logQ hq0 hq1 (ha0 (I i)) hz0 _

/-- **Theorem 4.5 (Type $C_n$, positive-real specialization)**: unconditional skew-symmetrized
$q$-Casoratian determinant formula for $0 < q < 1$, $a_\beta > 0$, and $z > 0$, with zero branch
callbacks. -/
theorem qMellinBarnesSWBCD_C_eq_qCasoratian_of_pos {r s n : ℕ}
    {q_re z_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (hz0 : 0 < z_re)
    (a_re : Fin r → ℝ) (ha0 : ∀ β : Fin r, 0 < a_re β)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r,
      TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) (q_re : ℂ) ≠ 0)
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) + 2)) :
    let q : ℂ := q_re; let a : Fin r → ℂ := fun β ↦ a_re β; let z : ℂ := z_re
    qMellinBarnesSWBCD .C q a b I κ z =
      ellipticVandermondeC q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .C n q a b (I i) κ (z * q ^ ((n - j.1 : ℕ) : ℤ)) -
            phiTypeBCDRepaired .C n q a b (I i) κ (z * q ^ (-((n - j.1 : ℕ) : ℤ)))).det :=
  qMellinBarnesSWBCD_C_eq_qCasoratian
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1)
    (Complex.ofReal_ne_zero.mpr hq0.ne') (log_ofReal_ne_zero_of_lt_one hq0 hq1)
    _ b I κ (Complex.ofReal_ne_zero.mpr hz0.ne')
    (fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne') ha_inf_div ha_inf_div_opp ha_inf_mul
    (fun i e ↦ ofReal_mul_zpow_cpow_logQ hq0 hq1 (ha0 (I i)) hz0 e) (Or.inl hconv)

/-- **Theorem 4.5 (Type $D_n$, positive-real specialization)**: unconditional symmetrized
$q$-Casoratian determinant formula for $1 \le n$, $0 < q < 1$, $a_\beta > 0$, and $z > 0$, with
zero branch callbacks. -/
theorem qMellinBarnesSWBCD_D_eq_qCasoratian_of_pos {r s n : ℕ} (hn : 1 ≤ n)
    {q_re z_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (hz0 : 0 < z_re)
    (a_re : Fin r → ℝ) (ha0 : ∀ β : Fin r, 0 < a_re β)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ)
    (ha_inf_div : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    (ha_inf_mul : ∀ i : Fin n, ∀ β : Fin r,
      TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) (q_re : ℂ) ≠ 0)
    (hconv : (s : ℤ) - r < κ - (2 * (n : ℤ) - 2)) :
    let q : ℂ := q_re; let a : Fin r → ℂ := fun β ↦ a_re β; let z : ℂ := z_re
    qMellinBarnesSWBCD .D q a b I κ z =
      ellipticVandermondeD q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeBCDRepaired .D n q a b (I i) κ (z * q ^ ((n - 1 - j.1 : ℕ) : ℤ)) +
            phiTypeBCDRepaired .D n q a b (I i) κ (z * q ^ (-((n - 1 - j.1 : ℕ) : ℤ)))).det :=
  qMellinBarnesSWBCD_D_eq_qCasoratian hn
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1)
    (Complex.ofReal_ne_zero.mpr hq0.ne') (log_ofReal_ne_zero_of_lt_one hq0 hq1)
    _ b I κ (Complex.ofReal_ne_zero.mpr hz0.ne')
    (fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne') ha_inf_div ha_inf_div_opp ha_inf_mul
    (fun i e ↦ ofReal_mul_zpow_cpow_logQ hq0 hq1 (ha0 (I i)) hz0 e) (Or.inl hconv)

/-- **Remark 4.6**: the $\kappa$-shifts in Eqs. (4.12) and (4.21) equal the dual Coxeter number
$h^\vee$ for types $A_{n-1}$, $B_n$, and $D_n$, and $2 h^\vee$ for type $C_n$ (`1 ≤ n`). -/
theorem qMellinBarnes_kappa_shift_eq_dualCoxeterNumber (G : ClassicalRootType) {n : ℕ}
    (hn : 1 ≤ n) :
    (match G with
      | .A => (n : ℤ)
      | .B => 2 * (n : ℤ) - 1
      | .C => 2 * (n : ℤ) + 2
      | .D => 2 * (n : ℤ) - 2) =
    if G = .C then 2 * (dualCoxeterNumber G n : ℤ) else (dualCoxeterNumber G n : ℤ) := by
  cases G <;> simp only [dualCoxeterNumber, ↓reduceIte, reduceCtorEq] <;> push_cast <;> omega

end Papers.arxiv_2603_12438
