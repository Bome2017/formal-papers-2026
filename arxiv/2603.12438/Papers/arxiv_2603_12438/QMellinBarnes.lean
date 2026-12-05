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

public import Papers.arxiv_2603_12438.ContourResidue
public import Papers.arxiv_2603_12438.QMellinBarnesBase

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Mellin--Barnes Sklyanin--Whittaker Integrals and $q$-Casoratian Formulas (Type $A_{n-1}$)

This module formalizes Section 4.1 of Taro Kimura, "Determinantal formulas for
Sklyanin--Whittaker integrals" (`arXiv:2603.12438v1`), establishing analyticity of the Jacobi
theta product `thetaQ`, genuine Cauchy contour-integral definitions and residue expansions for the
single-variable and type-$A_{n-1}$ $q$-Mellin--Barnes integrals, principal-branch agreement and
macroscopic circle-integral identities, the basic hypergeometric expansion (Proposition 4.1 and
Remark 4.2), and the $q$-Casoratian determinant formula for type $A_{n-1}$ (Theorem 4.3).

## Main declarations

* `Papers.arxiv_2603_12438.analyticAt_thetaQ`: analyticity of `thetaQ q` on $\mathbb{C}^\times$
  for $\lVert q \rVert < 1$.
* `Papers.arxiv_2603_12438.phiSingleAIntegrandLocal`,
  `Papers.arxiv_2603_12438.phiSingleAIntegrand`, `Papers.arxiv_2603_12438.phiSingleA`,
  `Papers.arxiv_2603_12438.phiSingleA_eq_tsum`,
  `Papers.arxiv_2603_12438.phiSingleAIntegrandLocal_eq_principal_nhds`,
  `Papers.arxiv_2603_12438.poleCircleIntegral_phiSingleAIntegrand_eq_local`,
  `Papers.arxiv_2603_12438.phiSingleA_partialSum_eq_circleIntegral`,
  `Papers.arxiv_2603_12438.phiSingleA_eq_basicHypergeom_nonneg`,
  `Papers.arxiv_2603_12438.phiSingleA_eq_basicHypergeom_neg`,
  `Papers.arxiv_2603_12438.phiSingleA_theta_eq`,
  `Papers.arxiv_2603_12438.phiSingleA_theta_contour_eq`: single-variable $q$-Mellin--Barnes
  contour integral $\varphi^{(\kappa)}_\alpha(z)$, residue expansion, principal-branch agreement,
  and basic hypergeometric evaluations (Proposition 4.1 & Remark 4.2).
* `Papers.arxiv_2603_12438.phiTypeA`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWAIntegrandLocal`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWAIntegrand`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWA`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWA_eq_tsum`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWAIntegrandLocal_eq_principal_nhds`,
  `Papers.arxiv_2603_12438.multiPoleContourIntegral_qMellinBarnesSWAIntegrand_eq_local`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWA_eq_qCasoratian_of_any_rank`,
  `Papers.arxiv_2603_12438.qMellinBarnesSWA_eq_qCasoratian_of_pos`: normalized single-variable
  basis, multi-variable contour integral, residue expansion, principal-branch agreement, and
  $q$-Casoratian determinant formulas for type $A_{n-1}$ (Theorem 4.3).

## Source correspondence

* `draft.v1.tex` (`arXiv:2603.12438v1`):
  * Eqs. (4.4), (4.6)–(4.11) (Proposition 4.1 & Remark 4.2): `phiSingleAIntegrandLocal`,
    `phiSingleAIntegrand`, `phiSingleA`, `phiSingleA_eq_tsum`,
    `phiSingleA_partialSum_eq_circleIntegral`, `phiSingleA_eq_basicHypergeom_nonneg`,
    `phiSingleA_eq_basicHypergeom_neg`, `phiSingleA_theta_eq`, `phiSingleA_theta_contour_eq`.
  * Eqs. (4.3a), (4.12), (4.13) (Theorem 4.3): `phiTypeA`, `qMellinBarnesSWAIntegrandLocal`,
    `qMellinBarnesSWAIntegrand`, `qMellinBarnesSWA`, `qMellinBarnesSWA_eq_tsum`,
    `qMellinBarnesSWA_eq_qCasoratian_of_any_rank`, `qMellinBarnesSWA_eq_qCasoratian_of_pos`.
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Finset Filter Matrix Topology
open scoped BigOperators

/-! ### Theta analyticity and local branch helpers -/

/-- For $\lVert q \rVert < 1$ and $x_0 \neq 0$, `thetaQ q` is analytic at $x_0$. -/
theorem analyticAt_thetaQ {q x₀ : ℂ} (hq : ‖q‖ < 1) (hx₀ : x₀ ≠ 0) :
    AnalyticAt ℂ (thetaQ q) x₀ := by
  have hdiff : DifferentiableOn ℂ (thetaQ q) {0}ᶜ := by
    simpa only [show thetaQ q = TauCeti.qTheta q from funext (thetaQ_def q)] using
      TauCeti.differentiableOn_qTheta hq
  exact (hdiff.analyticOnNhd isOpen_compl_singleton) x₀ hx₀

private lemma analyticAt_log_of_slitPlane {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log x :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane) x hx

private lemma analyticAt_localLogQ_of_slit {q a₀ : ℂ} (m : ℕ) {x : ℂ}
    (hx : x / (a₀ * q ^ m) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (localLogQ q a₀ m) x := by
  have hlog_an : AnalyticAt ℂ Complex.log (x / (a₀ * q ^ m)) :=
    analyticAt_log_of_slitPlane hx
  have hdiv_an : AnalyticAt ℂ (fun w : ℂ ↦ w / (a₀ * q ^ m)) x := by fun_prop
  have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (w / (a₀ * q ^ m))) x :=
    AnalyticAt.comp (f := fun w : ℂ ↦ w / (a₀ * q ^ m)) hlog_an hdiv_an
  have hdivq : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (w / (a₀ * q ^ m)) / Complex.log q) x := by
    simpa only [div_eq_mul_inv] using hcomp.fun_mul analyticAt_const
  exact analyticAt_const.fun_add hdivq

private lemma qPochhammerInf_zpow_neg_ne_zero {q u v : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (h1 : TauCeti.qPochhammerInf (u * v⁻¹) q ≠ 0)
    (h2 : TauCeti.qPochhammerInf (q * v / u) q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (u / (v * q ^ m)) q ≠ 0 := by
  have huv₀ : u * v⁻¹ ≠ 0 := mul_ne_zero hu₀ (inv_ne_zero hv₀)
  have harg1 : u / (v * q ^ m) = (u * v⁻¹) * q ^ (-(m : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have harg2 : q / (u * v⁻¹) = q * v / u := by field_simp [hu₀, hv₀]
  rw [harg1, qPochhammerInf_zpow_neg_eq hq hq₀ huv₀ m, harg2]
  refine mul_ne_zero h1 (mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr huv₀)) ?_) ?_)
  · exact zpow_ne_zero _ hq₀
  · intro h0
    apply h2
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q * v / u) m, h0, zero_mul]

private lemma cpow_half_mul_add_sq {q a₀ : ℂ} (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (ha₀ : a₀ ≠ 0) (κ : ℤ) (m : ℕ) :
    q ^ (((κ : ℂ) / 2) * (logQ q a₀ + (m : ℂ)) ^ 2) =
      q ^ (((κ : ℂ) / 2) * (logQ q a₀) ^ 2) *
        q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
        (a₀ * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) := by
  have ha_pow : a₀ ^ ((κ : ℤ) * (m : ℤ)) =
      q ^ ((((κ : ℤ) * (m : ℤ) : ℤ) : ℂ) * logQ q a₀) :=
    (cpow_int_mul_logQ hq_log ha₀ ((κ : ℤ) * (m : ℤ))).symm
  have hq_half : (q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) =
      q ^ (((1 : ℂ) / 2) * (((κ : ℤ) * (m : ℤ) : ℤ) : ℂ)) :=
    cpow_zpow_eq q hq₀ ((1 : ℂ) / 2) ((κ : ℤ) * (m : ℤ))
  have hcho2 : (2 : ℂ) * ((m.choose 2 : ℕ) : ℂ) + (m : ℂ) = (m : ℂ) ^ 2 := by
    have hnat : 2 * m.choose 2 + m = m ^ 2 := by
      have h1 : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel] at h1
        linarith [show (k + 1) ^ 2 = (k + 1) * k + (k + 1) by ring]
    exact_mod_cast hnat
  rw [mul_zpow a₀ (q ^ ((1 : ℂ) / 2)), ha_pow, hq_half,
    ← Complex.cpow_intCast q ((κ : ℤ) * (m.choose 2 : ℤ)),
    ← Complex.cpow_add _ _ hq₀, ← Complex.cpow_add _ _ hq₀, ← Complex.cpow_add _ _ hq₀]
  congr 1
  push_cast
  linear_combination -((κ : ℂ) / 2) * hcho2

private lemma multiPoleContourIntegral_congr_nhds {n : ℕ} {F G : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (h : F =ᶠ[𝓝 z] G) :
    multiPoleContourIntegral F z = multiPoleContourIntegral G z := by
  induction n with
  | zero =>
    have hz : z = ![] := Subsingleton.elim z ![]
    rw [hz] at h ⊢
    exact h.eq_of_nhds
  | succ n ih =>
    have hcont : Continuous (fun p : ℂ × (Fin n → ℂ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) i
    have hprod :
        (fun p : ℂ × (Fin n → ℂ) ↦ F (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) =ᶠ[
            𝓝 (z 0, Fin.tail z)]
          (fun p ↦ G (Fin.cons p.1 p.2 : Fin (n + 1) → ℂ)) := by
      have ht := hcont.continuousAt (x := (z 0, Fin.tail z))
      rw [ContinuousAt, Fin.cons_self_tail] at ht
      exact ht.eventually h
    rw [nhds_prod_eq] at hprod
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.mp hprod
    refine poleCircleIntegral_congr_nhds ?_
    filter_upwards [hp] with x₀ hx₀
    refine ih ?_
    filter_upwards [hq] with xs hxs
    exact hpq hx₀ hxs

/-! ### Subsection 4.1: Single-variable $q$-Mellin--Barnes integral (Prop. 4.1 & Rem. 4.2) -/

/-- Local-branch integrand of the single-variable $q$-Mellin--Barnes integral
$\varphi^{(\kappa)}_\alpha(z)$ around the pole $x = a_\alpha q^m$ (Eq. 4.4), using `localLogQ`
and encoding $\frac{\mathrm{d}x}{2\pi\mathrm{i} x}$ via `x⁻¹` inside `poleCircleIntegral`. -/
noncomputable def phiSingleAIntegrandLocal {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q)) *
    z ^ (localLogQ q (a α) m x) *
    q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2) *
    x⁻¹

/-- Definitional unfolding of `phiSingleAIntegrandLocal`. -/
theorem phiSingleAIntegrandLocal_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) (m : ℕ) (x : ℂ) :
    phiSingleAIntegrandLocal q a b α κ z m x =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q)) *
        z ^ (localLogQ q (a α) m x) *
        q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2) *
        x⁻¹ := by
  rfl

/-- Principal-branch integrand of the single-variable $q$-Mellin--Barnes integral
$\varphi^{(\kappa)}_\alpha(z)$ (Eq. 4.4), using `logQ`. -/
noncomputable def phiSingleAIntegrand {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (κ : ℤ) (z x : ℂ) : ℂ :=
  ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) /
      (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q)) *
    z ^ (logQ q x) *
    q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) *
    x⁻¹

/-- Definitional unfolding of `phiSingleAIntegrand`. -/
theorem phiSingleAIntegrand_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (κ : ℤ) (z x : ℂ) :
    phiSingleAIntegrand q a b κ z x =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) /
          (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q)) *
        z ^ (logQ q x) *
        q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) *
        x⁻¹ := by
  rfl

/-- Single-variable $q$-Mellin--Barnes SW contour integral $\varphi^{(\kappa)}_\alpha(z)$,
defined as the sum of small-circle Cauchy contour integrals enclosing $x = a_\alpha q^m$
($m \in \mathbb{N}$) (Eq. 4.4). -/
noncomputable def phiSingleA {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, poleCircleIntegral (phiSingleAIntegrandLocal q a b α κ z m) (a α * q ^ m)

/-- Definitional unfolding of `phiSingleA`. -/
theorem phiSingleA_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) :
    phiSingleA q a b α κ z =
      ∑' m : ℕ, poleCircleIntegral (phiSingleAIntegrandLocal q a b α κ z m) (a α * q ^ m) := by
  rfl

private lemma poleCircleIntegral_phiSingleAIntegrandLocal_mul {r s : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (haα : a α ≠ 0) (m : ℕ)
    (hsep : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / (a α * q ^ m)) q ≠ 0)
    {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ (a α * q ^ m)) :
    poleCircleIntegral (fun x ↦ phiSingleAIntegrandLocal q a b α κ z m x * ψ x)
        (a α * q ^ m) =
      ψ (a α * q ^ m) *
        (z ^ (logQ q (a α) + (m : ℂ)) *
          q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleACoeff q a b α κ m) := by
  let x₀ : ℂ := a α * q ^ m
  have hx₀ : x₀ ≠ 0 := mul_ne_zero haα (pow_ne_zero m hq₀)
  let φ : ℂ → ℂ := fun x ↦
    ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) /
        (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / x) q)) *
      z ^ (localLogQ q (a α) m x) *
      q ^ (((κ : ℂ) / 2) * (localLogQ q (a α) m x) ^ 2) *
      ψ x
  have heq : (fun x ↦ phiSingleAIntegrandLocal q a b α κ z m x * ψ x) =
      fun x ↦ (TauCeti.qPochhammerInf (a α / x) q * x)⁻¹ * φ x := by
    ext x
    simp only [phiSingleAIntegrandLocal, φ]
    rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ TauCeti.qPochhammerInf (a β / x) q)
      (Finset.mem_univ α)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hnum_an : AnalyticAt ℂ (fun x ↦ ∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_qPochhammerInf_div hq hx₀
  have hden_an : AnalyticAt ℂ
      (fun x ↦ ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / x) q) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_qPochhammerInf_div hq hx₀
  have hden_ne :
      (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / x₀) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsep
  have hlog_an : AnalyticAt ℂ (localLogQ q (a α) m) x₀ := analyticAt_localLogQ hq₀ haα m
  have hφ : AnalyticAt ℂ φ x₀ :=
    (((hnum_an.div hden_an hden_ne).mul (analyticAt_cpow_const_left hz₀ hlog_an)).mul
      (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))).mul hψ
  rw [heq, poleCircleIntegral_mul_analyticAt hφ (meromorphicAt_inv_qPochhammerInf_mul_id hq hx₀)
      (neg_one_le_meromorphicOrderAt_inv_qPochhammerInf_mul_id hq hq₀ haα m),
    poleCircleIntegral_inv_qPochhammerInf_mul_id hq hq₀ haα m]
  dsimp only [φ, x₀]
  rw [localLogQ_at_pole hq₀ haα m, ← logQ_def, cpow_half_mul_add_sq hq₀ hq_log haα κ m]
  have hb_arg : ∀ β : Fin s, b β / (a α * q ^ m) = b β * (a α)⁻¹ * q ^ (-(m : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have ha_arg : ∀ β : Fin r, a β / (a α * q ^ m) = a β * (a α)⁻¹ * q ^ (-(m : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hb_arg, ha_arg]
  rw [phiSingleACoeff_def]
  ring

/-- Cauchy residue series evaluation of `phiSingleA` under generic separation of the
`a`-parameters (Eqs. 4.4 & 4.8). -/
theorem phiSingleA_eq_tsum {r s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    {z : ℂ} (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0) :
    phiSingleA q a b α κ z =
      ∑' m : ℕ,
        z ^ (logQ q (a α) + (m : ℂ)) *
          q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleACoeff q a b α κ m := by
  rw [phiSingleA_def]
  refine tsum_congr fun m ↦ ?_
  have h1 := poleCircleIntegral_phiSingleAIntegrandLocal_mul hq hq₀ hq_log a b α κ hz₀ (ha₀ α) m
    (fun β hβ ↦ qPochhammerInf_zpow_neg_ne_zero hq hq₀ (ha₀ β) (ha₀ α) (ha_inf β hβ)
      (ha_inf_opp β hβ) m)
    (analyticAt_const (v := (1 : ℂ)))
  simpa only [mul_one, one_mul] using h1

/-- On a neighborhood of the pole `a α * (q_re : ℂ) ^ m`, the local-branch integrand
`phiSingleAIntegrandLocal` agrees with the principal-branch integrand `phiSingleAIntegrand` when
`0 < q_re < 1` and `a α ∈ Complex.slitPlane`. -/
theorem phiSingleAIntegrandLocal_eq_principal_nhds {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (haα : a α ∈ Complex.slitPlane) (κ : ℤ) (z : ℂ) (m : ℕ) :
    phiSingleAIntegrandLocal (q_re : ℂ) a b α κ z m =ᶠ[𝓝 (a α * (q_re : ℂ) ^ m)]
      phiSingleAIntegrand (q_re : ℂ) a b κ z := by
  filter_upwards [localLogQ_eq_log_div_of_pos hq0 hq1.ne haα m] with x hx
  simp only [phiSingleAIntegrandLocal, phiSingleAIntegrand, logQ_def, hx]

/-- The small-circle Cauchy integral of the principal-branch integrand `phiSingleAIntegrand` around
`a α * (q_re : ℂ) ^ m` agrees with that of `phiSingleAIntegrandLocal` when `0 < q_re < 1` and
`a α ∈ Complex.slitPlane`. -/
theorem poleCircleIntegral_phiSingleAIntegrand_eq_local {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (haα : a α ∈ Complex.slitPlane) (κ : ℤ) (z : ℂ) (m : ℕ) :
    poleCircleIntegral (phiSingleAIntegrand (q_re : ℂ) a b κ z) (a α * (q_re : ℂ) ^ m) =
      poleCircleIntegral (phiSingleAIntegrandLocal (q_re : ℂ) a b α κ z m)
        (a α * (q_re : ℂ) ^ m) :=
  (poleCircleIntegral_congr_nhds
    (phiSingleAIntegrandLocal_eq_principal_nhds hq0 hq1 a b α haα κ z m)).symm

/-- Macroscopic Cauchy circle integral of the principal-branch integrand `phiSingleAIntegrand`
enclosing `{a α * q^k | k < M}` inside `Complex.slitPlane` and separated from all other poles
equals the `M`-th partial sum of the residue series. -/
theorem phiSingleA_partialSum_eq_circleIntegral {r s : ℕ} {q_re : ℝ} (hq0 : 0 < q_re)
    (hq1 : q_re < 1) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    {z : ℂ} (hz₀ : z ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R) (M : ℕ)
    (hclosed_slit : Metric.closedBall c R ⊆ Complex.slitPlane)
    (ha_in : ∀ k < M, a α * (q_re : ℂ) ^ k ∈ Metric.ball c R)
    (ha_out : ∀ k ≥ M, a α * (q_re : ℂ) ^ k ∉ Metric.closedBall c R)
    (hother : ∀ β ≠ α, ∀ k : ℕ, a β * (q_re : ℂ) ^ k ∉ Metric.closedBall c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(c, R), phiSingleAIntegrand (q_re : ℂ) a b κ z x) =
      ∑ m ∈ Finset.range M,
        z ^ (logQ (q_re : ℂ) (a α) + (m : ℂ)) *
          (q_re : ℂ) ^ (((κ : ℂ) / 2) * (logQ (q_re : ℂ) (a α)) ^ 2) *
          phiSingleACoeff (q_re : ℂ) a b α κ m := by
  let q : ℂ := (q_re : ℂ)
  have hq : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq₀ : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_log : Complex.log q ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  let S : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ a α * q ^ k)
  have heq : phiSingleAIntegrand q a b κ z = fun x ↦
      (∏ β : Fin s, TauCeti.qPochhammerInf (b β / x) q) *
        (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q)⁻¹ *
        (z ^ (logQ q x) * q ^ (((κ : ℂ) / 2) * (logQ q x) ^ 2) * x⁻¹) := by
    ext x; simp only [phiSingleAIntegrand, div_eq_mul_inv]; ring
  have hpre_an : ∀ x ∈ Metric.closedBall c R,
      AnalyticAt ℂ (fun w ↦ z ^ (logQ q w) * q ^ (((κ : ℂ) / 2) * (logQ q w) ^ 2) * w⁻¹) x := by
    intro x hx
    have hx_slit : x ∈ Complex.slitPlane := hclosed_slit hx
    have hx₀ : x ≠ 0 := Complex.slitPlane_ne_zero hx_slit
    have hlog_an : AnalyticAt ℂ (logQ q) x := by
      have h1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log w * (Complex.log q)⁻¹) x :=
        (analyticAt_log_of_slitPlane hx_slit).mul analyticAt_const
      have hlog_eq : logQ q = fun w : ℂ ↦ Complex.log w * (Complex.log q)⁻¹ :=
        funext fun w ↦ by rw [logQ_def, div_eq_mul_inv]
      rwa [hlog_eq]
    exact ((analyticAt_cpow_const_left hz₀ hlog_an).mul
      (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))).mul
      (analyticAt_id.inv hx₀)
  have hnum_an : ∀ x : ℂ, x ≠ 0 →
      AnalyticAt ℂ (fun w ↦ ∏ β : Fin s, TauCeti.qPochhammerInf (b β / w) q) x := fun x hx₀ ↦
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_qPochhammerInf_div hq hx₀
  have hden_an : ∀ x : ℂ, x ≠ 0 →
      AnalyticAt ℂ (fun w ↦ ∏ β : Fin r, TauCeti.qPochhammerInf (a β / w) q) x := fun x hx₀ ↦
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_qPochhammerInf_div hq hx₀
  have hf_mero : MeromorphicOn (phiSingleAIntegrand q a b κ z) (Metric.closedBall c R) := by
    intro x hx
    have hx₀ : x ≠ 0 := Complex.slitPlane_ne_zero (hclosed_slit hx)
    rw [heq]
    exact ((hnum_an x hx₀).meromorphicAt.mul (hden_an x hx₀).meromorphicAt.inv).mul
      (hpre_an x hx).meromorphicAt
  have hS : (S : Set ℂ) ⊆ Metric.ball c R := fun w hw ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨k, hk, rfl⟩
    exact ha_in k (Finset.mem_range.mp hk)
  have hsupp : ∀ x ∈ Metric.closedBall c R,
      meromorphicOrderAt (phiSingleAIntegrand q a b κ z) x < 0 → x ∈ S := by
    intro x hx hord; by_contra hxS
    have hx₀ : x ≠ 0 := Complex.slitPlane_ne_zero (hclosed_slit hx)
    have hden_ne : (∏ β : Fin r, TauCeti.qPochhammerInf (a β / x) q) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun β _ ↦ TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
      have hxk : x = a β * q ^ k := by rw [← one_mul x, ← hk]; field_simp [hx₀]
      by_cases hβ : β = α
      · subst hβ
        by_cases hkM : k < M
        · exact hxS (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkM, hxk.symm⟩)
        · exact ha_out k (Nat.le_of_not_lt hkM) (hxk ▸ hx)
      · exact hother β hβ k (hxk ▸ hx)
    have han : AnalyticAt ℂ (phiSingleAIntegrand q a b κ z) x := by
      rw [heq]; exact ((hnum_an x hx₀).mul ((hden_an x hx₀).inv hden_ne)).mul (hpre_an x hx)
    exact not_lt.mpr han.meromorphicOrderAt_nonneg hord
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp]; simp [S]
  · have ha_slit : a α ∈ Complex.slitPlane := by
      have h0 := ha_in 0 (Nat.pos_of_ne_zero hM0)
      rw [pow_zero, mul_one] at h0; exact hclosed_slit (Metric.ball_subset_closedBall h0)
    have haα : a α ≠ 0 := Complex.slitPlane_ne_zero ha_slit
    rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp, Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [poleCircleIntegral_phiSingleAIntegrand_eq_local hq0 hq1 a b α ha_slit κ z m]
      have hsep : ∀ β ∈ Finset.univ.erase α,
          TauCeti.qPochhammerInf (a β / (a α * q ^ m)) q ≠ 0 := fun β hβ ↦ by
        have hm_in := Metric.ball_subset_closedBall (ha_in m (Finset.mem_range.mp hm))
        have hx₀ : a α * q ^ m ≠ 0 := mul_ne_zero haα (pow_ne_zero m hq₀)
        refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
        have hxk : a α * q ^ m = a β * q ^ k := by
          rw [← one_mul (a α * q ^ m), ← hk]; field_simp [hx₀]
        exact hother β (Finset.mem_erase.mp hβ).1 k (hxk ▸ hm_in)
      simpa only [mul_one, one_mul] using poleCircleIntegral_phiSingleAIntegrandLocal_mul
        hq hq₀ hq_log a b α κ hz₀ haα m hsep (analyticAt_const (v := (1 : ℂ)))
    · intro k₁ _ k₂ _ hk
      have hq_eq : (q_re : ℂ) ^ k₁ = (q_re : ℂ) ^ k₂ := mul_left_cancel₀ haα hk
      exact (pow_right_strictAnti₀ hq0 hq1).injective
        (Complex.ofReal_injective (by simpa using hq_eq))

/-- **Proposition 4.1** (Eq. 4.6, $\kappa \ge 0$): single-variable $q$-Mellin--Barnes integral as a
basic hypergeometric series ${}_s \phi_{\kappa + r - 1}$. -/
theorem phiSingleA_eq_basicHypergeom_nonneg {r s k : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) {z : ℂ}
    (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0) (hb₀ : ∀ β : Fin s, b β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (hb_inf : ∀ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹) q ≠ 0) :
    phiSingleA q a b α (k : ℤ) z =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
          (TauCeti.qPochhammerInf q q *
            ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)) *
        z ^ (logQ q (a α)) *
        q ^ (((k : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        QCalculus.basicHypergeom
          (fun β : Fin s ↦ q * a α / b β)
          (Fin.append
            (fun j : Fin (r - 1) ↦ q * a α / a (finEraseEmbQ α j))
            (fun _ : Fin k ↦ (0 : ℂ)))
          q
          ((-1 : ℂ) ^ (k : ℤ) * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            (a α) ^ ((k : ℤ) + (r : ℤ) - s) * q ^ ((k : ℂ) / 2 + ((r : ℤ) - s : ℤ)) * z) := by
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  rw [phiSingleA_eq_tsum hq hq₀ hq_log a b α (k : ℤ) hz₀ ha₀ ha_inf ha_inf_opp,
    QCalculus.basicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.cpow_add _ _ hz₀, Complex.cpow_natCast,
    phiSingleACoeff_eq_pochhammer hq hq₀ a b α (k : ℤ) ha₀ hb₀ ha_inf ha_inf_opp hb_inf m,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_add]
  have hzero : (∏ _ : Fin k, TauCeti.qPochhammer (0 : ℂ) q m) = 1 := by simp
  have hexp : ((1 : ℤ) + ((r - 1 + k : ℕ) : ℤ) - (s : ℤ)) = (k : ℤ) + (r : ℤ) - s := by
    rw [Nat.cast_add, Nat.cast_sub h1_le_r, Nat.cast_one]; ring
  simp only [Fin.append_left, Fin.append_right]
  rw [hzero, mul_one, hexp, mul_pow]
  push_cast; ring

/-- **Proposition 4.1** (Eq. 4.6, $s - r \le \kappa < 0$): single-variable $q$-Mellin--Barnes
integral as a basic hypergeometric series ${}_{|\kappa| + s} \phi_{r - 1}$ (the formal residue
series identity holds for all $k \in \mathbb{N}$). -/
theorem phiSingleA_eq_basicHypergeom_neg {r s k : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) {z : ℂ}
    (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0) (hb₀ : ∀ β : Fin s, b β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (hb_inf : ∀ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹) q ≠ 0) :
    phiSingleA q a b α (-(k : ℤ)) z =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
          (TauCeti.qPochhammerInf q q *
            ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)) *
        z ^ (logQ q (a α)) *
        q ^ (((-(k : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        QCalculus.basicHypergeom
          (Fin.append
            (fun β : Fin s ↦ q * a α / b β)
            (fun _ : Fin k ↦ (0 : ℂ)))
          (fun j : Fin (r - 1) ↦ q * a α / a (finEraseEmbQ α j))
          q
          ((-1 : ℂ) ^ (-(k : ℤ)) * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            (a α) ^ (-(k : ℤ) + (r : ℤ) - s) *
            q ^ ((-(k : ℤ) : ℂ) / 2 + ((r : ℤ) - s : ℤ)) * z) := by
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  rw [phiSingleA_eq_tsum hq hq₀ hq_log a b α (-(k : ℤ)) hz₀ ha₀ ha_inf ha_inf_opp,
    QCalculus.basicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.cpow_add _ _ hz₀, Complex.cpow_natCast,
    phiSingleACoeff_eq_pochhammer hq hq₀ a b α (-(k : ℤ)) ha₀ hb₀ ha_inf ha_inf_opp hb_inf m,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_add]
  have hzero : (∏ _ : Fin k, TauCeti.qPochhammer (0 : ℂ) q m) = 1 := by simp
  have hexp : ((1 : ℤ) + ((r - 1 : ℕ) : ℤ) - ((s + k : ℕ) : ℤ)) = -(k : ℤ) + (r : ℤ) - s := by
    rw [Nat.cast_add, Nat.cast_sub h1_le_r, Nat.cast_one]; ring
  simp only [Fin.append_left, Fin.append_right]
  rw [hzero, mul_one, hexp, mul_pow]
  push_cast; ring

/-- **Remark 4.2** (Eqs. 4.10–4.11): inserting $\theta(t x; q)$ into the single-variable
$q$-Mellin--Barnes residue sum pulls out $\theta(t a_\alpha; q)$ and shifts $(\kappa, z) \mapsto
(\kappa - 1, -q^{1/2} z / t)$. -/
theorem phiSingleA_theta_eq {r s : ℕ} {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (ht₀ : t ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (hbranch : (-q ^ ((1 : ℂ) / 2) * z / t) ^ (logQ q (a α)) =
      (-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α)) * z ^ (logQ q (a α))) :
    (∑' m : ℕ,
        thetaQ q (t * (a α * q ^ m)) *
          z ^ (logQ q (a α) + (m : ℂ)) *
          q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleACoeff q a b α κ m) =
      thetaQ q (t * a α) *
        (-q ^ ((1 : ℂ) / 2) / t) ^ (-(logQ q (a α))) *
        q ^ ((1 / 2 : ℂ) * (logQ q (a α)) ^ 2) *
        phiSingleA q a b α (κ - 1) (-q ^ ((1 : ℂ) / 2) * z / t) := by
  have haα : a α ≠ 0 := ha₀ α
  have htaα : t * a α ≠ 0 := mul_ne_zero ht₀ haα
  have hq_half0 : q ^ ((1 : ℂ) / 2) ≠ 0 :=
    (Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _
  have hshift_arg0 : -q ^ ((1 : ℂ) / 2) * z / t ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq_half0) hz₀) ht₀
  have hbase0 : -q ^ ((1 : ℂ) / 2) / t ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hq_half0) ht₀
  rw [phiSingleA_eq_tsum hq hq₀ hq_log a b α (κ - 1) hshift_arg0 ha₀ ha_inf ha_inf_opp,
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hth : thetaQ q (t * (a α * q ^ m)) =
      (-(t * a α)) ^ (-(m : ℤ)) * q ^ (-((m : ℤ) * ((m : ℤ) - 1) / 2)) * thetaQ q (t * a α) := by
    rw [← mul_assoc]; exact thetaQ_shift hq hq₀ htaα (m : ℤ)
  have hcho2 : ((m : ℤ) * ((m : ℤ) - 1) / 2) = ((m.choose 2 : ℕ) : ℤ) := by
    have h1 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rcases m with _ | m
    · simp
    · have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
          2 * (((m + 1).choose 2 : ℕ) : ℤ) := by
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
        exact_mod_cast h1.symm
      rw [h2, mul_comm (2 : ℤ), Int.mul_ediv_cancel _ (by decide)]
  have hq_half_m :
      (q ^ ((1 : ℂ) / 2)) ^ m * (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ))) =
        (a α) ^ (-(m : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) := by
    rw [mul_zpow (a α) (q ^ ((1 : ℂ) / 2)), mul_zpow (a α) (q ^ ((1 : ℂ) / 2)),
      ← zpow_natCast (q ^ ((1 : ℂ) / 2)),
      cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀]
    have ha_exp : (a α) ^ (((κ - 1 : ℤ) * (m : ℤ))) =
        (a α) ^ (-(m : ℤ)) * (a α) ^ ((κ : ℤ) * (m : ℤ)) := by
      rw [← zpow_add₀ haα]; congr 1; ring
    have hq_exp : q ^ (((1 : ℂ) / 2) * ((m : ℤ) : ℂ)) *
        q ^ (((1 : ℂ) / 2) * ((((κ - 1 : ℤ) * (m : ℤ)) : ℤ) : ℂ)) =
        q ^ (((1 : ℂ) / 2) * (((κ : ℤ) * (m : ℤ)) : ℂ)) := by
      rw [← Complex.cpow_add _ _ hq₀]; congr 1; push_cast; ring
    calc _ = (a α) ^ (((κ - 1 : ℤ) * (m : ℤ))) *
          (q ^ (((1 : ℂ) / 2) * ((m : ℤ) : ℂ)) *
            q ^ (((1 : ℂ) / 2) * ((((κ - 1 : ℤ) * (m : ℤ)) : ℤ) : ℂ))) := by ring
      _ = _ := by rw [ha_exp, hq_exp]; push_cast; ring
  have hq_c : q ^ ((1 / 2 : ℂ) * (logQ q (a α)) ^ 2) *
      q ^ ((((κ - 1 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2) =
      q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) := by
    rw [← Complex.cpow_add _ _ hq₀]; congr 1; push_cast; ring
  have hz_cancel : (-q ^ ((1 : ℂ) / 2) / t) ^ (-(logQ q (a α))) *
      (-q ^ ((1 : ℂ) / 2) * z / t) ^ (logQ q (a α) + (m : ℂ)) =
      z ^ (logQ q (a α) + (m : ℂ)) * (-q ^ ((1 : ℂ) / 2) / t) ^ m := by
    rw [Complex.cpow_add _ _ hshift_arg0, Complex.cpow_add _ _ hz₀,
      Complex.cpow_natCast, Complex.cpow_natCast, hbranch, Complex.cpow_neg,
      show (-q ^ ((1 : ℂ) / 2) * z / t) ^ m = z ^ m * (-q ^ ((1 : ℂ) / 2) / t) ^ m by
        rw [show -q ^ ((1 : ℂ) / 2) * z / t = z * (-q ^ ((1 : ℂ) / 2) / t) by ring, mul_pow]]
    have hinv : ((-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α)))⁻¹ *
        ((-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α))) = 1 :=
      inv_mul_cancel₀ ((Complex.cpow_def_of_ne_zero hbase0 _).symm ▸ Complex.exp_ne_zero _)
    calc _ = (((-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α)))⁻¹ *
          (-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α))) *
          (z ^ (logQ q (a α)) * z ^ m * (-q ^ ((1 : ℂ) / 2) / t) ^ m) := by ring
      _ = _ := by rw [hinv, one_mul]
  have ha_cancel : (a α) ^ (-(m : ℤ)) * ((a α) ^ (m : ℤ)) = 1 := zpow_neg_mul_zpow_self _ haα
  have hneg_ta : (-q ^ ((1 : ℂ) / 2) / t) ^ m =
      (-(t * a α)) ^ (-(m : ℤ)) * (a α) ^ (m : ℤ) * (q ^ ((1 : ℂ) / 2)) ^ m := by
    rw [show -(t * a α) = (-1 : ℂ) * t * a α by ring,
      show -q ^ ((1 : ℂ) / 2) / t = (-1 : ℂ) * q ^ ((1 : ℂ) / 2) * t⁻¹ by ring,
      mul_zpow, mul_zpow, mul_pow, mul_pow, ← zpow_natCast (-1 : ℂ) m,
      ← zpow_natCast t⁻¹ m, _root_.inv_zpow, _root_.zpow_neg t (m : ℤ),
      show (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ (m : ℤ) by
        rw [_root_.zpow_neg, ← _root_.inv_zpow]; congr 1; norm_num,
      ← mul_one ((-1 : ℂ) ^ (m : ℤ) * (q ^ ((1 : ℂ) / 2)) ^ m * (t ^ (m : ℤ))⁻¹), ← ha_cancel]
    ring
  have hq_quad : q ^ (-(((m.choose 2 : ℕ) : ℤ))) * q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) =
      q ^ (((κ - 1 : ℤ) * (m.choose 2 : ℤ))) := by
    rw [← zpow_add₀ hq₀]; congr 1; ring
  have hpow_fac : (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ))) *
      (-q ^ ((1 : ℂ) / 2) / t) ^ m =
      (-(t * a α)) ^ (-(m : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) := by
    rw [hneg_ta, show (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ))) *
          ((-(t * a α)) ^ (-(m : ℤ)) * (a α) ^ (m : ℤ) * (q ^ ((1 : ℂ) / 2)) ^ m) =
        (-(t * a α)) ^ (-(m : ℤ)) * (a α) ^ (m : ℤ) *
          ((q ^ ((1 : ℂ) / 2)) ^ m * (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ)))) by
        ring,
      hq_half_m, show (-(t * a α)) ^ (-(m : ℤ)) * (a α) ^ (m : ℤ) *
          ((a α) ^ (-(m : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ))) =
        (-(t * a α)) ^ (-(m : ℤ)) * ((a α) ^ (-(m : ℤ)) * (a α) ^ (m : ℤ)) *
          (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) by ring,
      ha_cancel, mul_one]
  let P := (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q)⁻¹ *
    ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) /
      (∏ β ∈ Finset.univ.erase α,
        TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q))
  rw [hth, hcho2, phiSingleACoeff_def, phiSingleACoeff_def]
  symm
  calc _ = thetaQ q (t * a α) *
        ((-q ^ ((1 : ℂ) / 2) / t) ^ (-(logQ q (a α))) *
          (-q ^ ((1 : ℂ) / 2) * z / t) ^ (logQ q (a α) + (m : ℂ))) *
        (q ^ ((1 / 2 : ℂ) * (logQ q (a α)) ^ 2) *
          q ^ ((((κ - 1 : ℤ) : ℂ) / 2) * (logQ q (a α)) ^ 2)) *
        q ^ (((κ - 1 : ℤ) * (m.choose 2 : ℤ))) *
        (a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ))) * P := by dsimp [P]; ring
    _ = thetaQ q (t * a α) * z ^ (logQ q (a α) + (m : ℂ)) *
        q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        (q ^ (-(((m.choose 2 : ℕ) : ℤ))) * q ^ ((κ : ℤ) * (m.choose 2 : ℤ))) *
        ((a α * q ^ ((1 : ℂ) / 2)) ^ (((κ - 1 : ℤ) * (m : ℤ))) *
          (-q ^ ((1 : ℂ) / 2) / t) ^ m) * P := by
        rw [hz_cancel, hq_c, ← hq_quad]; ring
    _ = _ := by rw [hpow_fac]; dsimp [P]; ring

/-- **Remark 4.2** (contour-integral form of Eq. 4.10): inserting $\theta(t x; q)$ inside
`poleCircleIntegral` around each pole $a_\alpha q^m$ pulls out $\theta(t a_\alpha; q)$ and shifts
$(\kappa, z) \mapsto (\kappa - 1, -q^{1/2} z / t)$. -/
theorem phiSingleA_theta_contour_eq {r s : ℕ} {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (ht₀ : t ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (hbranch : (-q ^ ((1 : ℂ) / 2) * z / t) ^ (logQ q (a α)) =
      (-q ^ ((1 : ℂ) / 2) / t) ^ (logQ q (a α)) * z ^ (logQ q (a α))) :
    (∑' m : ℕ,
        poleCircleIntegral (fun x ↦ phiSingleAIntegrandLocal q a b α κ z m x * thetaQ q (t * x))
          (a α * q ^ m)) =
      thetaQ q (t * a α) *
        (-q ^ ((1 : ℂ) / 2) / t) ^ (-(logQ q (a α))) *
        q ^ ((1 / 2 : ℂ) * (logQ q (a α)) ^ 2) *
        phiSingleA q a b α (κ - 1) (-q ^ ((1 : ℂ) / 2) * z / t) := by
  have hts : (∑' m : ℕ,
      poleCircleIntegral (fun x ↦ phiSingleAIntegrandLocal q a b α κ z m x * thetaQ q (t * x))
        (a α * q ^ m)) =
      ∑' m : ℕ,
        thetaQ q (t * (a α * q ^ m)) *
          z ^ (logQ q (a α) + (m : ℂ)) *
          q ^ (((κ : ℂ) / 2) * (logQ q (a α)) ^ 2) *
          phiSingleACoeff q a b α κ m := by
    refine tsum_congr fun m ↦ ?_
    have hx₀ : t * (a α * q ^ m) ≠ 0 := mul_ne_zero ht₀ (mul_ne_zero (ha₀ α) (pow_ne_zero m hq₀))
    have hθ : AnalyticAt ℂ (fun x ↦ thetaQ q (t * x)) (a α * q ^ m) :=
      (analyticAt_thetaQ hq hx₀).comp (analyticAt_const.mul analyticAt_id)
    have hsep : ∀ β ∈ Finset.univ.erase α,
        TauCeti.qPochhammerInf (a β / (a α * q ^ m)) q ≠ 0 := fun β hβ ↦
      qPochhammerInf_zpow_neg_ne_zero hq hq₀ (ha₀ β) (ha₀ α) (ha_inf β hβ) (ha_inf_opp β hβ) m
    rw [poleCircleIntegral_phiSingleAIntegrandLocal_mul hq hq₀ hq_log a b α κ hz₀ (ha₀ α) m
      hsep hθ]
    ring
  rw [hts]
  exact phiSingleA_theta_eq hq hq₀ hq_log ht₀ a b α κ hz₀ ha₀ ha_inf ha_inf_opp hbranch

/-! ### Type-$A_{n-1}$ $q$-Mellin--Barnes integral and $q$-Casoratian (Theorem 4.3) -/

/-- Normalized single-variable basis function $\varphi^{(\kappa)}_{A_{n-1},\alpha}(z)$
(Eq. 4.12). -/
noncomputable def phiTypeA {r s : ℕ} (n : ℕ) (q t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) : ℂ :=
  q ^ (((n : ℂ) / 2) * (logQ q (a α)) ^ 2) *
    phiSingleA q a b α (κ - (n : ℤ)) (-z / t)

/-- Definitional unfolding of `phiTypeA`. -/
theorem phiTypeA_def {r s : ℕ} (n : ℕ) (q t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (z : ℂ) :
    phiTypeA n q t a b α κ z =
      q ^ (((n : ℂ) / 2) * (logQ q (a α)) ^ 2) *
        phiSingleA q a b α (κ - (n : ℤ)) (-z / t) := by
  rfl

/-- Local-branch integrand of the multi-variable type-$A_{n-1}$ $q$-Mellin--Barnes SW integral
$\Phi^{(\kappa)}_{A_{n-1},I}(z)$ around the multi-pole $x_i = a_{I(i)} q^{m_i}$ (Eq. 4.3a),
using `phiSingleAIntegrandLocal`. -/
noncomputable def qMellinBarnesSWAIntegrandLocal {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) (m : Fin n → ℕ)
    (x : Fin n → ℂ) : ℂ :=
  thetaQ q (t * ∏ i : Fin n, x i) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, TauCeti.qPochhammerInf (x i / x j) q) *
    ∏ i : Fin n, phiSingleAIntegrandLocal q a b (I i) κ z (m i) (x i)

/-- Definitional unfolding of `qMellinBarnesSWAIntegrandLocal`. -/
theorem qMellinBarnesSWAIntegrandLocal_def {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) (m : Fin n → ℕ)
    (x : Fin n → ℂ) :
    qMellinBarnesSWAIntegrandLocal q t a b I κ z m x =
      thetaQ q (t * ∏ i : Fin n, x i) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, TauCeti.qPochhammerInf (x i / x j) q) *
        ∏ i : Fin n, phiSingleAIntegrandLocal q a b (I i) κ z (m i) (x i) := by
  rfl

/-- Principal-branch integrand of the multi-variable type-$A_{n-1}$ $q$-Mellin--Barnes SW
integral $\Phi^{(\kappa)}_{A_{n-1},I}(z)$ (Eq. 4.3a), using `phiSingleAIntegrand`. -/
noncomputable def qMellinBarnesSWAIntegrand {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (κ : ℤ) (z : ℂ) (x : Fin n → ℂ) : ℂ :=
  thetaQ q (t * ∏ i : Fin n, x i) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, TauCeti.qPochhammerInf (x i / x j) q) *
    ∏ i : Fin n, phiSingleAIntegrand q a b κ z (x i)

/-- Definitional unfolding of `qMellinBarnesSWAIntegrand`. -/
theorem qMellinBarnesSWAIntegrand_def {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ)
    (b : Fin s → ℂ) (κ : ℤ) (z : ℂ) (x : Fin n → ℂ) :
    qMellinBarnesSWAIntegrand q t a b κ z x =
      thetaQ q (t * ∏ i : Fin n, x i) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, TauCeti.qPochhammerInf (x i / x j) q) *
        ∏ i : Fin n, phiSingleAIntegrand q a b κ z (x i) := by
  rfl

/-- Multi-variable type-$A_{n-1}$ $q$-Mellin--Barnes SW contour integral
$\Phi^{(\kappa)}_{A_{n-1},I}(z)$, defined as the sum over $m \in \mathbb{N}^n$ of iterated
small-circle Cauchy contour integrals around $x_i = a_{I(i)} q^{m_i}$ (Eq. 4.3a). -/
noncomputable def qMellinBarnesSWA {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) : ℂ :=
  ∑' m : Fin n → ℕ,
    multiPoleContourIntegral (qMellinBarnesSWAIntegrandLocal q t a b I κ z m)
      (fun i ↦ a (I i) * q ^ m i)

/-- Definitional unfolding of `qMellinBarnesSWA`. -/
theorem qMellinBarnesSWA_def {r s n : ℕ} (q t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (κ : ℤ) (z : ℂ) :
    qMellinBarnesSWA q t a b I κ z =
      ∑' m : Fin n → ℕ,
        multiPoleContourIntegral (qMellinBarnesSWAIntegrandLocal q t a b I κ z m)
          (fun i ↦ a (I i) * q ^ m i) := by
  rfl

private lemma Ioi_union_Iio {n : ℕ} (i : Fin n) :
    Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
  ext j
  simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact (ne_comm.trans ne_iff_lt_or_gt).symm

private lemma disjoint_Ioi_Iio {n : ℕ} (i : Fin n) :
    Disjoint (Finset.Ioi i) (Finset.Iio i) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)

private lemma prod_Ioi_swap {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Iio i, f j i := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_Ioi_swap {n : ℕ} (f : Fin n → Fin n → ℤ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f j i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_erase_eq_prod_Ioi_q {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f i j * f j i) := by
  have hsplit : ∀ i : Fin n, (∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ j ∈ Finset.Ioi i, f i j) * ∏ j ∈ Finset.Iio i, f i j := fun i ↦ by
    rw [← Ioi_union_Iio i, Finset.prod_union (disjoint_Ioi_Iio i)]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, ← prod_Ioi_swap (fun i j ↦ f j i)]
  simp_rw [← Finset.prod_mul_distrib]

private lemma multiPoleContourIntegral_qMellinBarnesSWAIntegrandLocal {r s n : ℕ} {q t : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0) (ht₀ : t ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (m : Fin n → ℕ) :
    multiPoleContourIntegral (qMellinBarnesSWAIntegrandLocal q t a b I κ z m)
        (fun i ↦ a (I i) * q ^ m i) =
      thetaQ q (t * ∏ i : Fin n, a (I i) * q ^ m i) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf ((a (I i) * q ^ m i) / (a (I j) * q ^ m j)) q *
            TauCeti.qPochhammerInf ((a (I j) * q ^ m j) / (a (I i) * q ^ m i)) q) *
        ∏ i : Fin n,
          z ^ (logQ q (a (I i)) + (m i : ℂ)) *
            q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
            phiSingleACoeff q a b (I i) κ (m i) := by
  let poles : Fin n → ℂ := fun i ↦ a (I i) * q ^ m i
  let p : Fin n → ℂ → ℂ := fun i w ↦ (TauCeti.qPochhammerInf (a (I i) / w) q * w)⁻¹
  let G : (Fin n → ℂ) → ℂ := fun x ↦
    thetaQ q (t * ∏ i : Fin n, x i) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, TauCeti.qPochhammerInf (x i / x j) q) *
      ∏ i : Fin n,
        ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x i) q) /
            (∏ β ∈ Finset.univ.erase (I i), TauCeti.qPochhammerInf (a β / x i) q)) *
          z ^ (localLogQ q (a (I i)) (m i) (x i)) *
          q ^ (((κ : ℂ) / 2) * (localLogQ q (a (I i)) (m i) (x i)) ^ 2)
  let U : Fin n → Set ℂ := fun i ↦
    (fun w : ℂ ↦ w / poles i) ⁻¹' Complex.slitPlane ∩
      ⋂ β ∈ Finset.univ.erase (I i),
        {w : ℂ | w ≠ 0 ∧ TauCeti.qPochhammerInf (a β / w) q ≠ 0}
  have hpoles_ne : ∀ i : Fin n, poles i ≠ 0 := fun i ↦
    mul_ne_zero (ha₀ (I i)) (pow_ne_zero (m i) hq₀)
  have hsplit : qMellinBarnesSWAIntegrandLocal q t a b I κ z m =
      fun x ↦ G x * ∏ i : Fin n, p i (x i) := by
    ext x
    simp only [qMellinBarnesSWAIntegrandLocal, G, p]
    have hsingle : (∏ i : Fin n, phiSingleAIntegrandLocal q a b (I i) κ z (m i) (x i)) =
        (∏ i : Fin n,
          ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / x i) q) /
              (∏ β ∈ Finset.univ.erase (I i), TauCeti.qPochhammerInf (a β / x i) q)) *
            z ^ (localLogQ q (a (I i)) (m i) (x i)) *
            q ^ (((κ : ℂ) / 2) * (localLogQ q (a (I i)) (m i) (x i)) ^ 2)) *
          ∏ i : Fin n, (TauCeti.qPochhammerInf (a (I i) / x i) q * x i)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [phiSingleAIntegrandLocal]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun β ↦ TauCeti.qPochhammerInf (a β / x i) q) (Finset.mem_univ (I i))]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hsingle]; ring
  have hU_open : ∀ i : Fin n, IsOpen (U i) := fun i ↦
    (Complex.isOpen_slitPlane.preimage (continuous_id.div_const (poles i))).inter
      (isOpen_biInter_finset fun _ _ ↦ isOpen_qPochhammerInf_div_ne_zero hq)
  have hpoles_U : ∀ i : Fin n, poles i ∈ U i := by
    intro i
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, div_self (hpoles_ne i), Complex.one_mem_slitPlane]
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro β hβ
      exact ⟨hpoles_ne i, qPochhammerInf_zpow_neg_ne_zero hq hq₀ (ha₀ β) (ha₀ (I i))
        (ha_inf i β hβ) (ha_inf_opp i β hβ) (m i)⟩
  have hG : ∀ x ∈ Set.pi Set.univ U, ∀ i : Fin n,
      AnalyticAt ℂ (fun w ↦ G (Function.update x i w)) (x i) := by
    intro x hx i
    have hU_mem : ∀ j : Fin n, x j ∈ U j := fun j ↦ hx j (Set.mem_univ j)
    have hx_ne : ∀ j : Fin n, x j ≠ 0 := fun j ↦ by
      have hslit : x j / poles j ∈ Complex.slitPlane := (hU_mem j).1
      exact fun h ↦ Complex.slitPlane_ne_zero hslit (by rw [h, zero_div])
    have htheta : AnalyticAt ℂ (fun w ↦ thetaQ q (t * ∏ j : Fin n, Function.update x i w j))
        (x i) := by
      have heq_th : (fun w ↦ thetaQ q (t * ∏ j : Fin n, Function.update x i w j)) =
          fun w ↦ thetaQ q ((t * ∏ j ∈ Finset.univ.erase i, x j) * w) := by
        ext w
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update x i w j)
          (Finset.mem_univ i), Function.update_self]
        have hrest : (∏ j ∈ Finset.univ.erase i, Function.update x i w j) =
            ∏ j ∈ Finset.univ.erase i, x j :=
          Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 w x
        rw [hrest]; ring_nf
      rw [heq_th]
      have harg_ne : (t * ∏ j ∈ Finset.univ.erase i, x j) * x i ≠ 0 :=
        mul_ne_zero (mul_ne_zero ht₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne j)) (hx_ne i)
      exact (analyticAt_thetaQ hq harg_ne).comp (analyticAt_const.mul analyticAt_id)
    have hroot : AnalyticAt ℂ (fun w ↦ ∏ k₁ : Fin n, ∏ k₂ ∈ Finset.univ.erase k₁,
        TauCeti.qPochhammerInf (Function.update x i w k₁ / Function.update x i w k₂) q) (x i) := by
      refine Finset.analyticAt_fun_prod _ fun k₁ _ ↦
        Finset.analyticAt_fun_prod _ fun k₂ hk₂ ↦ ?_
      have hne : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂).1
      by_cases h1 : k₁ = i
      · subst h1
        simp only [Function.update_self, Function.update_of_ne hne]
        have heq_mul : (fun w : ℂ ↦ TauCeti.qPochhammerInf (w / x k₂) q) =
            fun w ↦ TauCeti.qPochhammerInf ((x k₂)⁻¹ * w) q := by
          ext w; rw [div_eq_mul_inv, mul_comm]
        rw [heq_mul]
        exact analyticAt_qPochhammerInf_mul hq (x k₁)
      · by_cases h2 : k₂ = i
        · subst h2
          simp only [Function.update_of_ne h1, Function.update_self]
          exact analyticAt_qPochhammerInf_div hq (hx_ne k₂)
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
          exact analyticAt_const
    have hprod : AnalyticAt ℂ (fun w ↦ ∏ j : Fin n,
        ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / Function.update x i w j) q) /
            (∏ β ∈ Finset.univ.erase (I j),
              TauCeti.qPochhammerInf (a β / Function.update x i w j) q)) *
          z ^ (localLogQ q (a (I j)) (m j) (Function.update x i w j)) *
          q ^ (((κ : ℂ) / 2) *
            (localLogQ q (a (I j)) (m j) (Function.update x i w j)) ^ 2)) (x i) := by
      refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hnum_an : AnalyticAt ℂ
            (fun w ↦ ∏ β : Fin s, TauCeti.qPochhammerInf (b β / w) q) (x j) :=
          Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_qPochhammerInf_div hq (hx_ne j)
        have hden_an : AnalyticAt ℂ
            (fun w ↦ ∏ β ∈ Finset.univ.erase (I j), TauCeti.qPochhammerInf (a β / w) q)
            (x j) :=
          Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_qPochhammerInf_div hq (hx_ne j)
        have hden_ne :
            (∏ β ∈ Finset.univ.erase (I j), TauCeti.qPochhammerInf (a β / x j) q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ((Set.mem_iInter₂.mp (hU_mem j).2) β hβ).2
        have hlog_an : AnalyticAt ℂ (localLogQ q (a (I j)) (m j)) (x j) :=
          analyticAt_localLogQ_of_slit (m j) (hU_mem j).1
        exact ((hnum_an.div hden_an hden_ne).mul (analyticAt_cpow_const_left hz₀ hlog_an)).mul
          (analyticAt_cpow_const_left hq₀ (analyticAt_const.mul (hlog_an.pow 2)))
      · simp only [Function.update_of_ne hj]
        exact analyticAt_const
    exact (htheta.mul hroot).mul hprod
  change multiPoleContourIntegral (qMellinBarnesSWAIntegrandLocal q t a b I κ z m) poles = _
  rw [hsplit, multiPoleContourIntegral_prod_eq G p poles U hU_open hpoles_U hG
    (fun i ↦ meromorphicAt_inv_qPochhammerInf_mul_id hq (hpoles_ne i))
    (fun i ↦ neg_one_le_meromorphicOrderAt_inv_qPochhammerInf_mul_id hq hq₀ (ha₀ (I i)) (m i))]
  have hres : (∏ i : Fin n, poleCircleIntegral (p i) (poles i)) =
      ∏ i : Fin n,
        (TauCeti.qPochhammer (q ^ (-(m i : ℤ))) q (m i) * TauCeti.qPochhammerInf q q)⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦
      poleCircleIntegral_inv_qPochhammerInf_mul_id hq hq₀ (ha₀ (I i)) (m i)
  rw [hres]
  dsimp only [G, poles]
  rw [prod_erase_eq_prod_Ioi_q, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [localLogQ_at_pole hq₀ (ha₀ (I i)) (m i), ← logQ_def,
    cpow_half_mul_add_sq hq₀ hq_log (ha₀ (I i)) κ (m i)]
  have hb_arg : ∀ β : Fin s,
      b β / (a (I i) * q ^ m i) = b β * (a (I i))⁻¹ * q ^ (-(m i : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have ha_arg : ∀ β : Fin r,
      a β / (a (I i) * q ^ m i) = a β * (a (I i))⁻¹ * q ^ (-(m i : ℤ)) := fun β ↦ by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hb_arg, ha_arg]
  rw [phiSingleACoeff_def]
  ring

/-- Multi-pole Cauchy residue series evaluation of `qMellinBarnesSWA` under generic separation
of the `a`-parameters (Eq. 4.3a). -/
theorem qMellinBarnesSWA_eq_tsum {r s n : ℕ} {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hq_log : Complex.log q ≠ 0) (ht₀ : t ≠ 0) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0) (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0) :
    qMellinBarnesSWA q t a b I κ z =
      ∑' m : Fin n → ℕ,
        thetaQ q (t * ∏ i : Fin n, a (I i) * q ^ m i) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            TauCeti.qPochhammerInf ((a (I i) * q ^ m i) / (a (I j) * q ^ m j)) q *
              TauCeti.qPochhammerInf ((a (I j) * q ^ m j) / (a (I i) * q ^ m i)) q) *
          ∏ i : Fin n,
            z ^ (logQ q (a (I i)) + (m i : ℂ)) *
              q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
              phiSingleACoeff q a b (I i) κ (m i) := by
  rw [qMellinBarnesSWA_def]
  exact tsum_congr fun m ↦
    multiPoleContourIntegral_qMellinBarnesSWAIntegrandLocal hq hq₀ hq_log ht₀ a b I κ hz₀ ha₀
      ha_inf ha_inf_opp m

/-- On a neighborhood of the multi-pole `fun i ↦ a (I i) * (q_re : ℂ) ^ m i`, the local-branch
integrand `qMellinBarnesSWAIntegrandLocal` agrees with the principal-branch integrand
`qMellinBarnesSWAIntegrand` when `0 < q_re < 1` and `a (I i) ∈ Complex.slitPlane`. -/
theorem qMellinBarnesSWAIntegrandLocal_eq_principal_nhds {r s n : ℕ} {q_re : ℝ}
    (hq0 : 0 < q_re) (hq1 : q_re < 1) (t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (ha_slit : ∀ i : Fin n, a (I i) ∈ Complex.slitPlane)
    (κ : ℤ) (z : ℂ) (m : Fin n → ℕ) :
    qMellinBarnesSWAIntegrandLocal (q_re : ℂ) t a b I κ z m =ᶠ[
        𝓝 (fun i ↦ a (I i) * (q_re : ℂ) ^ m i)]
      qMellinBarnesSWAIntegrand (q_re : ℂ) t a b κ z := by
  have hcomp : ∀ i : Fin n,
      (fun x : Fin n → ℂ ↦ phiSingleAIntegrandLocal (q_re : ℂ) a b (I i) κ z (m i) (x i)) =ᶠ[
          𝓝 (fun j ↦ a (I j) * (q_re : ℂ) ^ m j)]
        (fun x : Fin n → ℂ ↦ phiSingleAIntegrand (q_re : ℂ) a b κ z (x i)) := by
    intro i
    have hpi : Tendsto (fun x : Fin n → ℂ ↦ x i)
        (𝓝 (fun j ↦ a (I j) * (q_re : ℂ) ^ m j)) (𝓝 (a (I i) * (q_re : ℂ) ^ m i)) :=
      continuousAt_apply i _
    exact hpi.eventually
      (phiSingleAIntegrandLocal_eq_principal_nhds hq0 hq1 a b (I i) (ha_slit i) κ z (m i))
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  simp only [qMellinBarnesSWAIntegrandLocal, qMellinBarnesSWAIntegrand]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ hx i

/-- The iterated multivariable small-circle Cauchy contour integral of the principal-branch
integrand `qMellinBarnesSWAIntegrand` around `fun i ↦ a (I i) * (q_re : ℂ) ^ m i` agrees with that
of `qMellinBarnesSWAIntegrandLocal` when `0 < q_re < 1` and `a (I i) ∈ Complex.slitPlane`. -/
theorem multiPoleContourIntegral_qMellinBarnesSWAIntegrand_eq_local {r s n : ℕ} {q_re : ℝ}
    (hq0 : 0 < q_re) (hq1 : q_re < 1) (t : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (ha_slit : ∀ i : Fin n, a (I i) ∈ Complex.slitPlane)
    (κ : ℤ) (z : ℂ) (m : Fin n → ℕ) :
    multiPoleContourIntegral (qMellinBarnesSWAIntegrand (q_re : ℂ) t a b κ z)
        (fun i ↦ a (I i) * (q_re : ℂ) ^ m i) =
      multiPoleContourIntegral (qMellinBarnesSWAIntegrandLocal (q_re : ℂ) t a b I κ z m)
        (fun i ↦ a (I i) * (q_re : ℂ) ^ m i) :=
  (multiPoleContourIntegral_congr_nhds
    (qMellinBarnesSWAIntegrandLocal_eq_principal_nhds hq0 hq1 t a b I ha_slit κ z m)).symm

private lemma zpow_sum_ne_zero {ι : Type*} (s : Finset ι) {x : ℂ} (hx : x ≠ 0) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

private lemma two_mul_ediv_two_int (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have h : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by ring⟩
  exact Int.mul_ediv_cancel' h

private lemma cast_choose_two (k : ℕ) :
    ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) / 2 := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h2 := two_mul_ediv_two_int (k : ℤ)
  rcases k with _ | m
  · simp
  · have h1 : (2 : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ) =
        ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) := by
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      exact_mod_cast hnat
    linarith

private lemma choose_two_int_sub_eq (a b : ℤ) :
    (a - b) * (a - b - 1) / 2 =
      a * (a - 1) / 2 + b * (b - 1) / 2 - a * b + b := by
  have ha := two_mul_ediv_two_int a
  have hb := two_mul_ediv_two_int b
  have hab := two_mul_ediv_two_int (a - b)
  have hid : (a - b) * (a - b - 1) = a * (a - 1) + b * (b - 1) - 2 * (a * b) + 2 * b := by ring
  linarith

private lemma choose_two_nat_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  zify
  rw [cast_choose_two (a + b), cast_choose_two a, cast_choose_two b, Nat.cast_add]
  have ha := two_mul_ediv_two_int (a : ℤ)
  have hb := two_mul_ediv_two_int (b : ℤ)
  have hab := two_mul_ediv_two_int ((a : ℤ) + (b : ℤ))
  have hid : ((a : ℤ) + b) * ((a : ℤ) + b - 1) =
      (a : ℤ) * (a - 1) + (b : ℤ) * (b - 1) + 2 * ((a : ℤ) * b) := by ring
  linarith

private lemma prod_Ioi_neg_one_pow_add {n : ℕ} (m : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : ℂ) ^ (m i + m j)) =
      ∏ i : Fin n, (-1 : ℂ) ^ ((n - 1) * m i) := by
  simp_rw [pow_add, Finset.prod_mul_distrib]
  rw [prod_Ioi_swap (fun _ j ↦ (-1 : ℂ) ^ m j), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_union (disjoint_Ioi_Iio i), Ioi_union_Iio i, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm]

private lemma sum_choose_two_eq_sum_add_sum_Ioi {n : ℕ} (m : Fin n → ℕ) :
    (((∑ i : Fin n, m i).choose 2 : ℕ) : ℤ) =
      (∑ i : Fin n, ((m i).choose 2 : ℤ)) +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      choose_two_nat_add, Nat.cast_add, Nat.cast_add, ih]
    have hlast : ∑ j ∈ Finset.Ioi (Fin.last n), (m (Fin.last n) : ℤ) * (m j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (not_lt_of_ge (Fin.le_last j))
    have hsplit : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i.castSucc, (m i.castSucc : ℤ) * (m j : ℤ)) =
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i.castSucc : ℤ) * (m j.castSucc : ℤ)) +
          ∑ i : Fin n, (m i.castSucc : ℤ) * (m (Fin.last n) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hunion : Finset.Ioi i.castSucc =
          (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪ {Fin.last n} := by
        ext j; refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun k ↦ by
          simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) j
      rw [hunion, Finset.sum_union (by simp), Finset.sum_map, Finset.sum_singleton]; rfl
    rw [hlast, add_zero, hsplit, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    ring

private lemma thetaQ_shift_typeA_prod {n : ℕ} {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (ht₀ : t ≠ 0)
    (a : Fin n → ℂ) (ha₀ : ∀ i : Fin n, a i ≠ 0) (m : Fin n → ℕ) :
    thetaQ q (t * ∏ i : Fin n, a i * q ^ m i) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (a j * q ^ m j) * thetaQ q ((a i * q ^ m i) / (a j * q ^ m j))) =
      thetaQ q (t * ∏ i : Fin n, a i) * ellipticVandermondeA q a *
        ∏ i : Fin n,
          ((-1 : ℂ) ^ (n * m i) * t ^ (-(m i : ℤ)) *
            (a i) ^ (-((n : ℤ) * (m i : ℤ))) *
            q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ)))) := by
  let M : ℕ := ∑ i : Fin n, m i
  have hA₀ : (∏ i : Fin n, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha₀ i
  have htA₀ : t * ∏ i : Fin n, a i ≠ 0 := mul_ne_zero ht₀ hA₀
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hprod_split : t * ((∏ i : Fin n, a i) * ∏ i : Fin n, q ^ m i) =
      (t * ∏ i : Fin n, a i) * q ^ M := by
    rw [Finset.prod_pow_eq_pow_sum]; dsimp [M]; ring
  have hth_top : thetaQ q (t * ((∏ i : Fin n, a i) * ∏ i : Fin n, q ^ m i)) =
      (-(t * ∏ i : Fin n, a i)) ^ (-(M : ℤ)) *
        q ^ (-((M : ℤ) * ((M : ℤ) - 1) / 2)) * thetaQ q (t * ∏ i : Fin n, a i) := by
    rw [hprod_split]; exact thetaQ_shift hq hq₀ htA₀ (M : ℤ)
  have hth_pair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      (a j * q ^ m j) * thetaQ q ((a i * q ^ m i) / (a j * q ^ m j)) =
        (a j * thetaQ q (a i / a j)) *
          ((-1 : ℂ) ^ (-((m i : ℤ) - (m j : ℤ))) *
            (a i) ^ (-((m i : ℤ) - (m j : ℤ))) * (a j) ^ ((m i : ℤ) - (m j : ℤ)) *
            q ^ ((m j : ℤ) - (((m i : ℤ) - (m j : ℤ)) * ((m i : ℤ) - (m j : ℤ) - 1) / 2))) := by
    intro i j _
    have hij₀ : a i / a j ≠ 0 := div_ne_zero (ha₀ i) (ha₀ j)
    have harg : (a i * q ^ m i) / (a j * q ^ m j) =
        (a i / a j) * q ^ ((m i : ℤ) - (m j : ℤ)) := by
      rw [zpow_sub₀ hq₀, zpow_natCast, zpow_natCast]; field_simp [hq₀, ha₀ j]
    rw [harg, thetaQ_shift hq hq₀ hij₀ ((m i : ℤ) - (m j : ℤ)),
      show -(a i / a j) = (-1 : ℂ) * (a i) * (a j)⁻¹ by ring,
      mul_zpow, mul_zpow, _root_.inv_zpow, _root_.zpow_neg (a j), inv_inv,
      ← zpow_natCast q (m j), sub_eq_add_neg (m j : ℤ), zpow_add₀ hq₀]
    ring
  simp_rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (hth_pair i)),
    Finset.prod_mul_distrib]
  have hneg1_pair :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : ℂ) ^ (-((m i : ℤ) - (m j : ℤ)))) =
        ∏ i : Fin n, (-1 : ℂ) ^ (((n - 1) * m i : ℕ) : ℤ) := by
    have hpow : ∀ i j : Fin n,
        (-1 : ℂ) ^ (-((m i : ℤ) - (m j : ℤ))) = (-1 : ℂ) ^ (m i + m j) := fun i j ↦ by
      have heven : (-1 : ℂ) ^ (2 * (m i : ℤ)) = 1 := by rw [_root_.zpow_mul]; norm_num
      rw [show -((m i : ℤ) - (m j : ℤ)) = ((m i + m j : ℕ) : ℤ) + -(2 * (m i : ℤ)) by
          push_cast; ring,
        zpow_add₀ hneg1, _root_.zpow_neg, heven, inv_one, mul_one, zpow_natCast]
    simp_rw [hpow, zpow_natCast]; exact prod_Ioi_neg_one_pow_add m
  have ha_pair :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i) ^ (-((m i : ℤ) - (m j : ℤ)))) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j) ^ ((m i : ℤ) - (m j : ℤ))) =
        ∏ i : Fin n, (a i) ^ (-((n : ℤ) * (m i : ℤ)) + (M : ℤ)) := by
    rw [prod_Ioi_swap (fun i j ↦ (a j) ^ ((m i : ℤ) - (m j : ℤ))), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_sum_ne_zero _ (ha₀ i), ← zpow_sum_ne_zero _ (ha₀ i), ← zpow_add₀ (ha₀ i)]
    congr 1
    have herase : (∑ j ∈ Finset.univ.erase i, (m j : ℤ)) + (m i : ℤ) = (M : ℤ) := by
      dsimp [M]; push_cast
      exact Finset.sum_erase_add Finset.univ (fun j ↦ (m j : ℤ)) (Finset.mem_univ i)
    have hsum_eq : (∑ j ∈ Finset.Ioi i, -((m i : ℤ) - (m j : ℤ))) +
        (∑ j ∈ Finset.Iio i, ((m j : ℤ) - (m i : ℤ))) =
        ∑ j ∈ Finset.univ.erase i, ((m j : ℤ) - (m i : ℤ)) := by
      rw [← Ioi_union_Iio i, Finset.sum_union (disjoint_Ioi_Iio i)]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Fin.elim0 i
    · rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
      linear_combination herase
  have hq_pair :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          q ^ ((m j : ℤ) - (((m i : ℤ) - (m j : ℤ)) * ((m i : ℤ) - (m j : ℤ) - 1) / 2))) =
        q ^ (-(((n : ℤ) - 1) * ∑ i : Fin n, ((m i).choose 2 : ℤ)) +
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ)) := by
    have hterm : ∀ i j : Fin n,
        (m j : ℤ) - (((m i : ℤ) - (m j : ℤ)) * ((m i : ℤ) - (m j : ℤ) - 1) / 2) =
          -((m i).choose 2 : ℤ) - ((m j).choose 2 : ℤ) + (m i : ℤ) * (m j : ℤ) := fun i j ↦ by
      rw [choose_two_int_sub_eq, cast_choose_two (m i), cast_choose_two (m j)]; ring
    simp_rw [hterm, ← zpow_sum_ne_zero _ hq₀]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [sum_Ioi_swap (fun _ j ↦ ((m j).choose 2 : ℤ))]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hcomb : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((m i).choose 2 : ℤ)) +
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((m i).choose 2 : ℤ)) =
          ((n : ℤ) - 1) * ∑ i : Fin n, ((m i).choose 2 : ℤ) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_union (disjoint_Ioi_Iio i), Ioi_union_Iio i, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
      linear_combination -hcomb
  have htop_decomp : (-(t * ∏ i : Fin n, a i)) ^ (-(M : ℤ)) =
      (∏ i : Fin n, (-1 : ℂ) ^ (-(m i : ℤ)) * t ^ (-(m i : ℤ))) *
        ∏ i : Fin n, (a i) ^ (-(M : ℤ)) := by
    rw [show -(t * ∏ i : Fin n, a i) = ((-1 : ℂ) * t) * ∏ i : Fin n, a i by ring,
      mul_zpow, mul_zpow, Finset.prod_mul_distrib]
    have hM_sum : (-(M : ℤ)) = ∑ i : Fin n, -(m i : ℤ) := by
      dsimp [M]; push_cast; rw [Finset.sum_neg_distrib]
    rw [hM_sum, zpow_sum_ne_zero _ hneg1, zpow_sum_ne_zero _ ht₀, prod_zpow]
  have hchoM : -((M : ℤ) * ((M : ℤ) - 1) / 2) = -((M.choose 2 : ℕ) : ℤ) := by
    have h1 := cast_choose_two M; omega
  rw [← Finset.prod_mul_distrib,
    show t * ∏ i : Fin n, a i * q ^ m i = t * ((∏ i : Fin n, a i) * ∏ i : Fin n, q ^ m i) by
      rw [Finset.prod_mul_distrib],
    hth_top, hneg1_pair, mul_assoc (∏ i : Fin n, (-1 : ℂ) ^ (((n - 1) * m i : ℕ) : ℤ)),
    ha_pair, hq_pair, htop_decomp, hchoM, sum_choose_two_eq_sum_add_sum_Ioi]
  have hq_all : q ^ (-((∑ i : Fin n, ((m i).choose 2 : ℤ)) +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ))) *
      q ^ (-(((n : ℤ) - 1) * ∑ i : Fin n, ((m i).choose 2 : ℤ)) +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ)) =
      ∏ i : Fin n, q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ))) := by
    rw [← zpow_add₀ hq₀, ← zpow_sum_ne_zero _ hq₀]; congr 1
    rw [show -((∑ i : Fin n, ((m i).choose 2 : ℤ)) +
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ)) +
        (-(((n : ℤ) - 1) * ∑ i : Fin n, ((m i).choose 2 : ℤ)) +
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ)) =
        -((n : ℤ) * ∑ i : Fin n, ((m i).choose 2 : ℤ)) by ring,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hvand : ellipticVandermondeA q a =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a j) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, thetaQ q (a i / a j)) := by
    simp only [ellipticVandermondeA_def, Finset.prod_mul_distrib]
  rw [hvand]
  calc _ = thetaQ q (t * ∏ i : Fin n, a i) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a j) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, thetaQ q (a i / a j)) *
        ((∏ i : Fin n, (-1 : ℂ) ^ (-(m i : ℤ)) * t ^ (-(m i : ℤ))) *
          (∏ i : Fin n, (a i) ^ (-(M : ℤ))) *
          (∏ i : Fin n, (-1 : ℂ) ^ (((n - 1) * m i : ℕ) : ℤ)) *
          (∏ i : Fin n, (a i) ^ (-((n : ℤ) * (m i : ℤ)) + (M : ℤ))) *
          (q ^ (-((∑ i : Fin n, ((m i).choose 2 : ℤ)) +
              ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ))) *
            q ^ (-(((n : ℤ) - 1) * ∑ i : Fin n, ((m i).choose 2 : ℤ)) +
              ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (m i : ℤ) * (m j : ℤ)))) := by ring
    _ = _ := by
        rw [hq_all]; simp_rw [← Finset.prod_mul_distrib]
        refine congr_arg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
        have ha_m : (a i) ^ (-(M : ℤ)) * (a i) ^ (-((n : ℤ) * (m i : ℤ)) + (M : ℤ)) =
            (a i) ^ (-((n : ℤ) * (m i : ℤ))) := by rw [← zpow_add₀ (ha₀ i)]; congr 1; ring
        have hs_m : (-1 : ℂ) ^ (-(m i : ℤ)) * (-1 : ℂ) ^ (((n - 1) * m i : ℕ) : ℤ) =
            (-1 : ℂ) ^ (n * m i) := by
          rw [← zpow_add₀ hneg1, ← zpow_natCast]
          rcases eq_or_ne n 0 with rfl | hn0
          · exact Fin.elim0 i
          · have heven : (-1 : ℂ) ^ (2 * (m i : ℤ)) = 1 := by rw [_root_.zpow_mul]; norm_num
            rw [show -(m i : ℤ) + (((n - 1) * m i : ℕ) : ℤ) =
                ((n * m i : ℕ) : ℤ) + -(2 * (m i : ℤ)) by
                rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
                push_cast; ring,
              zpow_add₀ hneg1, _root_.zpow_neg, heven, inv_one, mul_one]
        calc _ = ((-1 : ℂ) ^ (-(m i : ℤ)) * (-1 : ℂ) ^ (((n - 1) * m i : ℕ) : ℤ)) *
              t ^ (-(m i : ℤ)) *
              ((a i) ^ (-(M : ℤ)) * (a i) ^ (-((n : ℤ) * (m i : ℤ)) + (M : ℤ))) *
              q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ))) := by ring
          _ = _ := by rw [hs_m, ha_m]

/-- **Theorem 4.3** (general-rank form): $q$-Casoratian determinant formula for the
type-$A_{n-1}$ $q$-deformed Mellin--Barnes SW integral, explicitly incorporating the
$(-1)^{n-1} q^{n/2}$ shift in $\varphi_{A_{n-1},\alpha}^{(\kappa)}$ and the
$((-1)^n q^{n/2}/t)^{\log_q a_{I(i)}}$ normalization factor. -/
theorem qMellinBarnesSWA_eq_qCasoratian_of_any_rank {r s n : ℕ}
    {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq_log : Complex.log q ≠ 0) (ht₀ : t ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ) {z : ℂ} (hz₀ : z ≠ 0)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (ha_inf : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (a β * (a (I i))⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * a (I i) / a β) q ≠ 0)
    (hbranch : ∀ i j : Fin n,
      ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t) ^ (logQ q (a (I i))) =
        ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i))) *
          z ^ (logQ q (a (I i))) * (a (I i)) ^ (-(j.1 : ℤ)))
    (hconv : (s : ℤ) - r < κ - (n : ℤ) ∨
      (κ - (n : ℤ) = (s : ℤ) - r ∧
        ∀ j : Fin n,
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) *
            ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t)‖ < 1)) :
    (∏ i : Fin n, ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i)))) *
      qMellinBarnesSWA q t a b I κ z =
      thetaQ q (t * ∏ i : Fin n, a (I i)) *
        ellipticVandermondeA q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeA n q t a b (I i) κ
            ((-1 : ℂ) ^ (n - 1) * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))))).det := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [qMellinBarnesSWA_eq_tsum hq hq₀ hq_log ht₀ a b I κ hz₀ ha₀ ha_inf ha_inf_opp,
      ellipticVandermondeA_def]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hq_half0 : q ^ ((n : ℂ) / 2) ≠ 0 :=
      (Complex.cpow_def_of_ne_zero hq₀ _).symm ▸ Complex.exp_ne_zero _
    have hneg1_n : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrew :
        (∏ i : Fin n, ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i)))) *
          qMellinBarnesSWA q t a b I κ z =
        thetaQ q (t * ∏ i : Fin n, a (I i)) *
          ellipticVandermondeA q (fun i ↦ a (I i)) *
          ∑' m : Fin n → ℕ,
            (Matrix.of fun i j : Fin n ↦
              q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                (((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t) ^
                  (logQ q (a (I i)) + (m i : ℂ)) *
                  q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                  phiSingleACoeff q a b (I i) (κ - (n : ℤ)) (m i))).det := by
      rw [qMellinBarnesSWA_eq_tsum hq hq₀ hq_log ht₀ a b I κ hz₀ ha₀ ha_inf ha_inf_opp,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hq_split :
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            TauCeti.qPochhammerInf ((a (I i) * q ^ m i) / (a (I j) * q ^ m j)) q *
              TauCeti.qPochhammerInf ((a (I j) * q ^ m j) / (a (I i) * q ^ m i)) q) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (a (I j) * q ^ m j) * thetaQ q ((a (I i) * q ^ m i) / (a (I j) * q ^ m j))) *
            (Matrix.of fun i j : Fin n ↦
              (a (I i)) ^ (-(j.1 : ℤ)) * q ^ (-((j.1 : ℤ) * (m i : ℤ)))).det := by
        have h1 := qRootProd_eq_mul_thetaQ .A hq (fun i : Fin n ↦ a (I i) * q ^ m i)
        have h2 := prod_thetaQ_A_eq_det q (z := fun i : Fin n ↦ a (I i) * q ^ m i)
          (fun i ↦ mul_ne_zero (ha₀ (I i)) (pow_ne_zero _ hq₀))
        simp only [qRootProd_def, ellipticVandermondeA_def] at h1 h2
        rw [h1, h2]; congr 1; congr 1; ext i j
        simp only [Matrix.of_apply, mul_zpow]
        rw [← zpow_natCast q (m i), ← _root_.zpow_mul, mul_neg, mul_comm (m i : ℤ)]
      rw [hq_split, ← mul_assoc _ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (a (I j) * q ^ m j) * thetaQ q ((a (I i) * q ^ m i) / (a (I j) * q ^ m j))),
        thetaQ_shift_typeA_prod hq hq₀ ht₀ (fun i ↦ a (I i)) (fun i ↦ ha₀ (I i)) m]
      have hdet_mul :
          (Matrix.of fun i j : Fin n ↦
              (a (I i)) ^ (-(j.1 : ℤ)) * q ^ (-((j.1 : ℤ) * (m i : ℤ)))).det *
            (∏ i : Fin n,
              (((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i))) *
                ((-1 : ℂ) ^ (n * m i) * t ^ (-(m i : ℤ)) *
                  (a (I i)) ^ (-((n : ℤ) * (m i : ℤ))) *
                  q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ)))) *
                (z ^ (logQ q (a (I i)) + (m i : ℂ)) *
                  q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                  phiSingleACoeff q a b (I i) κ (m i)))) =
          (Matrix.of fun i j : Fin n ↦
            q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
              (((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t) ^
                (logQ q (a (I i)) + (m i : ℂ)) *
                q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                phiSingleACoeff q a b (I i) (κ - (n : ℤ)) (m i))).det := by
        rw [mul_comm, ← Matrix.det_mul_column]
        congr 1; ext i j
        simp only [Matrix.of_apply]
        have hai₀ : a (I i) ≠ 0 := ha₀ (I i)
        have harg₀ : (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero hneg1_n hq_half0)
            (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))) ht₀
        rw [Complex.cpow_add _ _ harg₀, Complex.cpow_add _ _ hz₀,
          Complex.cpow_natCast, Complex.cpow_natCast, hbranch i j]
        have hpow_z : ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t) ^ m i =
            (-1 : ℂ) ^ (n * m i) * (q ^ ((n : ℂ) / 2)) ^ m i * z ^ m i *
              q ^ (-((j.1 : ℤ) * (m i : ℤ))) * t ^ (-(m i : ℤ)) := by
          rw [show (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t =
                (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * z * q ^ (-(j.1 : ℤ)) * t⁻¹ by ring,
            mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← zpow_natCast (q ^ (-(j.1 : ℤ))),
            ← _root_.zpow_mul, ← zpow_natCast t⁻¹ (m i), _root_.inv_zpow,
            neg_mul, ← _root_.zpow_neg t (m i : ℤ)]
        have hq_quad : q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ))) *
            q ^ ((κ : ℤ) * ((m i).choose 2 : ℤ)) =
            q ^ (((κ - (n : ℤ)) * ((m i).choose 2 : ℤ))) := by
          rw [← zpow_add₀ hq₀]; congr 1; ring
        have hq_exp_a : q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
            q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) =
            q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) := by
          rw [← Complex.cpow_add _ _ hq₀]; congr 1; push_cast; ring
        have hhalf_a : (q ^ ((n : ℂ) / 2)) ^ m i *
            (a (I i) * q ^ ((1 : ℂ) / 2)) ^ (((κ - (n : ℤ)) * (m i : ℤ))) =
            (a (I i)) ^ (-((n : ℤ) * (m i : ℤ))) *
              (a (I i) * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m i : ℤ)) := by
          rw [mul_zpow (a (I i)) (q ^ ((1 : ℂ) / 2)), mul_zpow (a (I i)) (q ^ ((1 : ℂ) / 2)),
            ← zpow_natCast (q ^ ((n : ℂ) / 2)),
            cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀]
          push_cast
          rw [← mul_assoc (q ^ _), mul_comm (q ^ _) ((a (I i)) ^ _),
            ← mul_assoc ((a (I i)) ^ _), ← zpow_add₀ hai₀,
            mul_assoc ((a (I i)) ^ _), ← Complex.cpow_add _ _ hq₀]
          congr 2 <;> ring
        let P := (TauCeti.qPochhammer (q ^ (-(m i : ℤ))) q (m i) * TauCeti.qPochhammerInf q q)⁻¹ *
          ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a (I i))⁻¹ * q ^ (-(m i : ℤ))) q) /
            (∏ β ∈ Finset.univ.erase (I i),
              TauCeti.qPochhammerInf (a β * (a (I i))⁻¹ * q ^ (-(m i : ℤ))) q))
        rw [hpow_z, phiSingleACoeff_def, phiSingleACoeff_def]
        calc _ = q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
              ((((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i))) *
                  z ^ (logQ q (a (I i))) * (a (I i)) ^ (-(j.1 : ℤ))) *
                ((-1 : ℂ) ^ (n * m i) * z ^ m i * q ^ (-((j.1 : ℤ) * (m i : ℤ))) *
                  t ^ (-(m i : ℤ))) *
                q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                (q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ))) * q ^ ((κ : ℤ) * ((m i).choose 2 : ℤ))) *
                ((a (I i)) ^ (-((n : ℤ) * (m i : ℤ))) *
                  (a (I i) * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m i : ℤ))) * P) := by
              rw [← hq_exp_a]; dsimp [P]; ring
          _ = _ := by rw [hq_quad, ← hhalf_a]; dsimp [P]; ring
      calc _ = thetaQ q (t * ∏ i : Fin n, a (I i)) * ellipticVandermondeA q (fun i ↦ a (I i)) *
            ((Matrix.of fun i j : Fin n ↦
                (a (I i)) ^ (-(j.1 : ℤ)) * q ^ (-((j.1 : ℤ) * (m i : ℤ)))).det *
              ((∏ i : Fin n, ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i)))) *
                (∏ i : Fin n, ((-1 : ℂ) ^ (n * m i) * t ^ (-(m i : ℤ)) *
                    (a (I i)) ^ (-((n : ℤ) * (m i : ℤ))) *
                    q ^ (-((n : ℤ) * ((m i).choose 2 : ℤ))))) *
                (∏ i : Fin n, z ^ (logQ q (a (I i)) + (m i : ℂ)) *
                    q ^ (((κ : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
                    phiSingleACoeff q a b (I i) κ (m i)))) := by ring
        _ = _ := by simp_rw [← Finset.prod_mul_distrib]; rw [hdet_mul]
    have hentry_sum : ∀ i j : Fin n, Summable fun k : ℕ ↦
        ‖q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
          (((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t) ^
            (logQ q (a (I i)) + (k : ℂ)) *
            q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2) *
            phiSingleACoeff q a b (I i) (κ - (n : ℤ)) k)‖ := by
      intro i j
      let w : ℂ := (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t
      have hw₀ : w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hneg1_n hq_half0)
        (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))) ht₀
      let C_ij : ℂ := q ^ (((n : ℂ) / 2) * (logQ q (a (I i))) ^ 2) * w ^ (logQ q (a (I i))) *
        q ^ ((((κ - (n : ℤ) : ℤ) : ℂ) / 2) * (logQ q (a (I i))) ^ 2)
      have hconv_j : (s : ℤ) - r < κ - (n : ℤ) ∨ (κ - (n : ℤ) = (s : ℤ) - r ∧
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * q ^ (((r : ℂ) - s) / 2) * w‖ < 1) :=
        hconv.elim Or.inl (fun ⟨heq, hlt⟩ ↦ Or.inr ⟨heq, hlt j⟩)
      refine ((summable_norm_pow_mul_phiSingleACoeff hq hq₀ a b (I i) (κ - (n : ℤ)) w ha₀
        hconv_j).mul_left ‖C_ij‖).congr fun k ↦ ?_
      change ‖C_ij‖ * ‖w ^ k * phiSingleACoeff q a b (I i) (κ - (n : ℤ)) k‖ = _
      rw [← norm_mul]; congr 1; dsimp only [C_ij]
      rw [Complex.cpow_add _ _ hw₀, Complex.cpow_natCast]; ring
    rw [hrew, tsum_pi_det_row_eq_det_tsum _ hentry_sum]
    congr 1; congr 1; ext i j
    have hpow_succ : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_neg_one]
    have hneg : -((-1 : ℂ) ^ (n - 1) * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ)))) / t =
        (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t := by
      rw [hpow_succ]; ring
    have hw₀ : -((-1 : ℂ) ^ (n - 1) * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ)))) / t ≠ 0 := by
      rw [hneg]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hneg1_n hq_half0)
        (mul_ne_zero hz₀ (zpow_ne_zero _ hq₀))) ht₀
    simp only [Matrix.of_apply]
    rw [phiTypeA_def, phiSingleA_eq_tsum hq hq₀ hq_log a b (I i) (κ - (n : ℤ)) hw₀ ha₀
      (ha_inf i) (ha_inf_opp i), ← tsum_mul_left]
    exact tsum_congr fun _ ↦ by rw [hneg]

/-- **Theorem 4.3** (positive-real specialization): unconditional $q$-Casoratian determinant
formula for the type-$A_{n-1}$ $q$-Mellin--Barnes SW integral for $0 < q < 1$, positive real
parameters $a_\beta > 0$, $z > 0$, and $t = (-1)^n t_0$ ($t_0 > 0$), with zero branch
callbacks. -/
theorem qMellinBarnesSWA_eq_qCasoratian_of_pos {r s n : ℕ}
    {q_re t_re z_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1) (ht0 : 0 < t_re) (hz0 : 0 < z_re)
    (a_re : Fin r → ℝ) (ha0 : ∀ β : Fin r, 0 < a_re β)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) (κ : ℤ)
    (ha_inf : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_opp : ∀ i : Fin n, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    (hconv : (s : ℤ) - r < κ - (n : ℤ)) :
    let q : ℂ := q_re
    let t : ℂ := (-1 : ℂ) ^ n * (t_re : ℂ)
    let a : Fin r → ℂ := fun β ↦ a_re β
    let z : ℂ := z_re
    (∏ i : Fin n, ((-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t) ^ (logQ q (a (I i)))) *
      qMellinBarnesSWA q t a b I κ z =
      thetaQ q (t * ∏ i : Fin n, a (I i)) *
        ellipticVandermondeA q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin n ↦
          phiTypeA n q t a b (I i) κ
            ((-1 : ℂ) ^ (n - 1) * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))))).det := by
  intro q t a z
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_log : Complex.log q ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  have hneg1_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have ht_ne : t ≠ 0 := mul_ne_zero hneg1_ne (Complex.ofReal_ne_zero.mpr ht0.ne')
  have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
  have ha_ne : ∀ β : Fin r, a β ≠ 0 := fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne'
  refine qMellinBarnesSWA_eq_qCasoratian_of_any_rank hq_norm hq_ne hq_log ht_ne a b I κ hz_ne
    ha_ne ha_inf ha_inf_opp (fun i j ↦ ?_) (Or.inl hconv)
  let u_re : ℝ := q_re ^ ((n : ℝ) / 2) / t_re
  have hu_pos : 0 < u_re := div_pos (Real.rpow_pos_of_pos hq0 _) ht0
  have hu_eq : (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) / t = (u_re : ℂ) := by
    dsimp [q, t, u_re]
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hq0.le, mul_div_mul_left _ _ hneg1_ne, Complex.ofReal_div]
  have hw_pos : 0 < z_re * q_re ^ (-(j.1 : ℤ)) :=
    mul_pos hz0 (by rw [_root_.zpow_neg, zpow_natCast]; exact inv_pos.mpr (pow_pos hq0 j.1))
  have hw_eq : (z * q ^ (-(j.1 : ℤ))) = (((z_re * q_re ^ (-(j.1 : ℤ)) : ℝ) : ℂ)) := by
    dsimp [z, q]; rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast]; push_cast; rfl
  rw [show (-1 : ℂ) ^ n * q ^ ((n : ℂ) / 2) * (z * q ^ (-(j.1 : ℤ))) / t =
        (((u_re * (z_re * q_re ^ (-(j.1 : ℤ))) : ℝ) : ℂ)) by
        rw [Complex.ofReal_mul, ← hu_eq, ← hw_eq]; ring,
    hu_eq, ofReal_mul_cpow_of_pos hu_pos hw_pos, ← hw_eq]
  dsimp [q, z, a]
  rw [ofReal_mul_zpow_cpow_logQ hq0 hq1 (ha0 (I i)) hz0 (-(j.1 : ℤ)), mul_assoc]

end Papers.arxiv_2603_12438
