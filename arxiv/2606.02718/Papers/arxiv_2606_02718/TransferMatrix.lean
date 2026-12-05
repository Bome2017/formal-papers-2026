module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02718.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cauchy-Data Transfer Matrix and Scattering States

Transfer-matrix foundation for compactly supported one-dimensional Schrödinger potentials
`-ψ''(x) + V(x) ψ(x) = E ψ(x)` on `[0, L]` (`Appendix \ref{app:low-energy}` of
`arXiv:2606.02718v1`), built directly on canonical Carathéodory Schrödinger solutions
(`TitchmarshWeyl.IsSchrodingerSolOn`) and fundamental solutions (`TitchmarshWeyl.thetaSol`,
`thetaDeriv`, `phiSol`, `phiDeriv`):

1. Global and local integrability of compactly supported potentials on `[0, L]` and a.e.
   potential congruence on order-connected domains.
2. Cauchy-data propagation `(ψ(L), ψ'(L)) = T(k) (ψ(0), ψ'(0))`, unit Wronskian
   `A(k) D(k) - B(k) C(k) = 1`, global `∃!` Carathéodory solutions on `ℝ`, and left-incidence
   scattering states with `t(k) exp(i k L) = 2 i k / Δ(k)`, `Δ(k) ≠ 0` for `k ≠ 0`, and flux
   conservation `|t(k)|² + |r(k)|² = 1`.

## Main declarations

* `Papers.arxiv_2606_02718.IsCompactPotential.integrable`,
  `Papers.arxiv_2606_02718.IsCompactPotential.locallyIntegrable`,
  `Papers.arxiv_2606_02718.isSchrodingerSolOn_congr_ae`: integrability and a.e. congruence.
* `Papers.arxiv_2606_02718.isSchrodingerSolOn_endpoint_eq`,
  `Papers.arxiv_2606_02718.transferMatrix_endpoint_eq`: `(ψ(L), ψ'(L)) = T(k) (ψ(0), ψ'(0))`.
* `Papers.arxiv_2606_02718.transferEntry_det_eq_one`,
  `Papers.arxiv_2606_02718.transfer_det_eq_one`,
  `Papers.arxiv_2606_02718.det_transferMatrix`: unit determinant `A D - B C = 1` (`eq:det-one`).
* `Papers.arxiv_2606_02718.existsUnique_isSchrodingerSol`,
  `Papers.arxiv_2606_02718.existsUnique_leftIncidenceScattSol`,
  `Papers.arxiv_2606_02718.scattDenom_ne_zero`, `Papers.arxiv_2606_02718.flux_conservation`:
  global solutions, left-incidence scattering state (`eq:scatt-ansatz-app`), transmission and
  reflection formulas (`eq:t-transfer`), nonvanishing denominator for `k ≠ 0`, and unitarity
  `|t|² + |r|² = 1`.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Appendix `\ref{app:low-energy}`, Equations `\eqref{eq:app-sch}`--`\eqref{eq:det-one}` and
  `\eqref{eq:scatt-ansatz-app}`--`\eqref{eq:t-transfer}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

public section

open Complex Filter MeasureTheory Set

/-! ### 1. Compact-Support Integrability and Carathéodory Solution Congruence -/

/-- For a compactly supported potential on `[0, L]`, `V` is integrable on `ℝ`. -/
theorem IsCompactPotential.integrable {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) : Integrable V volume := by
  have h1 : IntegrableOn V (Icc 0 L) volume := hV.integrableOn
  have h2 : IntegrableOn V (Icc 0 L)ᶜ volume :=
    (integrableOn_zero (μ := volume) (s := (Icc 0 L)ᶜ)).congr_fun
      (fun x hx ↦ (hV.eq_zero_of_notMem hx).symm) measurableSet_Icc.compl
  simpa [union_compl_self] using h1.union h2

/-- For a compactly supported potential on `[0, L]`, `V` is locally integrable on `ℝ`. -/
theorem IsCompactPotential.locallyIntegrable {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) : LocallyIntegrable V volume :=
  hV.integrable.locallyIntegrable

/-- For a compactly supported potential on `[0, L]`, `V` is interval integrable on any `[a, b]`. -/
theorem IsCompactPotential.intervalIntegrable {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (a b : ℝ) : IntervalIntegrable V volume a b :=
  hV.integrable.intervalIntegrable

/-- Congruence of `TitchmarshWeyl.IsSchrodingerSolOn` on an order-connected domain `S` when two
potentials agree almost everywhere on `S`. -/
theorem isSchrodingerSolOn_congr_ae {V₁ V₂ : ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ} {S : Set ℝ}
    (hS : S.OrdConnected) (h : TitchmarshWeyl.IsSchrodingerSolOn V₁ lam u u' S)
    (hEq : ∀ᵐ t ∂volume, t ∈ S → V₂ t = V₁ t) :
    TitchmarshWeyl.IsSchrodingerSolOn V₂ lam u u' S := by
  rw [TitchmarshWeyl.isSchrodingerSolOn_iff]
  refine ⟨h.continuousOn_deriv, fun x hx ↦ h.hasDerivWithinAt hx, fun a ha b hb hab ↦ ?_⟩
  have hsub : uIoc a b ⊆ S := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self.trans (hS.out ha hb)
  have hae : (fun t : ℝ ↦ ((V₁ t : ℂ) - lam) * u t) =ᵐ[volume.restrict (uIoc a b)]
      (fun t : ℝ ↦ ((V₂ t : ℂ) - lam) * u t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hEq] with t ht htu
    rw [ht (hsub htu)]
  refine ⟨(h.intervalIntegrable_of_le ha hb hab).congr_ae hae, ?_⟩
  rw [h.deriv_sub_eq_integral_of_le ha hb hab]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hEq] with t ht htu
  rw [ht (hsub htu)]

/-! ### 2. Transfer Matrix Propagation and Unit Determinant -/

/-- Endpoint propagation `(ψ(L), ψ'(L)) = T_ℂ(L, V, E) (ψ(0), ψ'(0))` on `[0, L]`. -/
theorem isSchrodingerSolOn_endpoint_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {E : ℂ} {ψ ψ' : ℝ → ℂ} (h : TitchmarshWeyl.IsSchrodingerSolOn V E ψ ψ' (Icc 0 L)) :
    ψ L = ψ 0 * transferEntryAC L V E + ψ' 0 * transferEntryBC L V E ∧
      ψ' L = ψ 0 * transferEntryCC L V E + ψ' 0 * transferEntryDC L V E := by
  have hsub : uIcc 0 L ⊆ Icc 0 L := by rw [uIcc_of_le hV.nonneg]
  simpa [transferEntryAC_apply, transferEntryBC_apply, transferEntryCC_apply,
    transferEntryDC_apply] using TitchmarshWeyl.eq_linear_comb_theta_phi hV.locallyIntegrable h hsub

private lemma transferEntry_real_im_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (r : ℝ) :
    (transferEntryAC L V (r : ℂ)).im = 0 ∧ (transferEntryBC L V (r : ℂ)).im = 0 ∧
      (transferEntryCC L V (r : ℂ)).im = 0 ∧ (transferEntryDC L V (r : ℂ)).im = 0 := by
  simp only [transferEntryAC_apply, transferEntryBC_apply, transferEntryCC_apply,
    transferEntryDC_apply]
  exact ⟨TitchmarshWeyl.im_thetaSol_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_phiSol_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_thetaDeriv_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_phiDeriv_ofReal hV.locallyIntegrable 0 r L⟩

/-- Real-wavenumber Cauchy-data transfer matrix propagation `(ψ(L), ψ'(L)) = T(k) (ψ(0), ψ'(0))`
(`eq:T-def`). -/
theorem transferMatrix_endpoint_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {k : ℝ} {ψ ψ' : ℝ → ℂ}
    (h : TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' (Icc 0 L)) :
    ψ L = (transferA L V k : ℂ) * ψ 0 + (transferB L V k : ℂ) * ψ' 0 ∧
      ψ' L = (transferC L V k : ℂ) * ψ 0 + (transferD L V k : ℂ) * ψ' 0 := by
  obtain ⟨hC, hS, hCQ, hSQ⟩ := transferEntry_real_im_zero hV (k ^ 2)
  rw [Complex.ofReal_pow] at hC hS hCQ hSQ
  have hAC : transferEntryAC L V ((k : ℂ) ^ 2) = (transferA L V k : ℂ) := by
    apply Complex.ext <;> simp only [transferA_apply, Complex.ofReal_re, Complex.ofReal_im, hC]
  have hBC : transferEntryBC L V ((k : ℂ) ^ 2) = (transferB L V k : ℂ) := by
    apply Complex.ext <;> simp only [transferB_apply, Complex.ofReal_re, Complex.ofReal_im, hS]
  have hCC : transferEntryCC L V ((k : ℂ) ^ 2) = (transferC L V k : ℂ) := by
    apply Complex.ext <;> simp only [transferC_apply, Complex.ofReal_re, Complex.ofReal_im, hCQ]
  have hDC : transferEntryDC L V ((k : ℂ) ^ 2) = (transferD L V k : ℂ) := by
    apply Complex.ext <;> simp only [transferD_apply, Complex.ofReal_re, Complex.ofReal_im, hSQ]
  obtain ⟨h1, h2⟩ := isSchrodingerSolOn_endpoint_eq hV h
  rw [hAC, hBC] at h1
  rw [hCC, hDC] at h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Complex Wronskian identity `A_ℂ(λ) D_ℂ(λ) - B_ℂ(λ) C_ℂ(λ) = 1`. -/
theorem transferEntry_det_eq_one {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) (lam : ℂ) :
    transferEntryAC L V lam * transferEntryDC L V lam -
      transferEntryBC L V lam * transferEntryCC L V lam = 1 := by
  simp only [transferEntryAC_apply, transferEntryBC_apply, transferEntryCC_apply,
    transferEntryDC_apply, mul_comm (TitchmarshWeyl.phiSol V 0 lam L)]
  exact TitchmarshWeyl.thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV.locallyIntegrable 0 lam L

/-- Real Wronskian determinant identity `A(k) D(k) - B(k) C(k) = 1` (`eq:det-one`). -/
theorem transfer_det_eq_one {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) (k : ℝ) :
    transferA L V k * transferD L V k - transferB L V k * transferC L V k = 1 := by
  obtain ⟨hC, hS, hCQ, hSQ⟩ := transferEntry_real_im_zero hV (k ^ 2)
  rw [Complex.ofReal_pow] at hC hS hCQ hSQ
  have h1 := congrArg Complex.re (transferEntry_det_eq_one hV ((k : ℂ) ^ 2))
  simp only [sub_re, mul_re, hC, hS, hCQ, hSQ, mul_zero, sub_zero, one_re] at h1
  rw [transferA_apply, transferB_apply, transferC_apply, transferD_apply]
  exact h1

/-- Determinant of the 2×2 transfer matrix `T(k)` is `1` (`eq:det-one`). -/
theorem det_transferMatrix {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) (k : ℝ) :
    (transferMatrix L V k).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [transferMatrix_apply]
  exact transfer_det_eq_one hV k

/-! ### 3. Global Carathéodory Solutions and Left-Incidence Scattering States -/

/-- Global Carathéodory solution on `ℝ` at energy `E = κ²` extending Cauchy data `(ψ₀, ψ₀')`
at `x = 0`. -/
theorem existsUnique_isSchrodingerSol {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (κ : ℂ) (ψ₀ ψ₀' : ℂ) :
    ∃ ψ ψ' : ℝ → ℂ, TitchmarshWeyl.IsSchrodingerSolOn V (κ ^ 2) ψ ψ' Set.univ ∧
      ψ 0 = ψ₀ ∧ ψ' 0 = ψ₀' ∧
      ∀ φ φ' : ℝ → ℂ, TitchmarshWeyl.IsSchrodingerSolOn V (κ ^ 2) φ φ' Set.univ →
        φ 0 = ψ₀ → φ' 0 = ψ₀' → ∀ x : ℝ, φ x = ψ x ∧ φ' x = ψ' x := by
  let ψ : ℝ → ℂ := fun x ↦
    ψ₀ * TitchmarshWeyl.thetaSol V 0 (κ ^ 2) x + ψ₀' * TitchmarshWeyl.phiSol V 0 (κ ^ 2) x
  let ψ' : ℝ → ℂ := fun x ↦
    ψ₀ * TitchmarshWeyl.thetaDeriv V 0 (κ ^ 2) x + ψ₀' * TitchmarshWeyl.phiDeriv V 0 (κ ^ 2) x
  have hsol : TitchmarshWeyl.IsSchrodingerSolOn V (κ ^ 2) ψ ψ' Set.univ :=
    ((TitchmarshWeyl.isSchrodingerSolOn_thetaSol hV.locallyIntegrable 0 (κ ^ 2)).const_mul ψ₀).add
      ((TitchmarshWeyl.isSchrodingerSolOn_phiSol hV.locallyIntegrable 0 (κ ^ 2)).const_mul ψ₀')
  refine ⟨ψ, ψ', hsol, ?_, ?_, fun φ φ' hφ hφ0 hφ'0 x ↦ ?_⟩
  · simp [ψ, TitchmarshWeyl.thetaSol_self, TitchmarshWeyl.phiSol_self]
  · simp [ψ', TitchmarshWeyl.thetaDeriv_self, TitchmarshWeyl.phiDeriv_self]
  · have huniq := TitchmarshWeyl.eqOn_of_isSchrodingerSolOn hV.locallyIntegrable
      Set.ordConnected_univ hφ hsol (Set.mem_univ 0)
      (by simp [ψ, hφ0, TitchmarshWeyl.thetaSol_self, TitchmarshWeyl.phiSol_self])
      (by simp [ψ', hφ'0, TitchmarshWeyl.thetaDeriv_self, TitchmarshWeyl.phiDeriv_self])
    exact ⟨huniq.1 (Set.mem_univ x), huniq.2 (Set.mem_univ x)⟩

/-- Nonvanishing of `Δ(k)` for every real `k ≠ 0` (`eq:t-transfer`). -/
theorem scattDenom_ne_zero {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {k : ℝ} (hk : k ≠ 0) : scattDenom L V k ≠ 0 := by
  intro hzero
  have hdet := transfer_det_eq_one hV k
  set A := transferA L V k
  set B := transferB L V k
  set C := transferC L V k
  set D := transferD L V k
  have hk2 : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow k 2).symm
  have hre : k ^ 2 * B - C = 0 := by
    have h := congrArg Complex.re hzero
    simp only [scattDenom_apply, hk2, sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      add_im, mul_im, zero_re] at h
    ring_nf at h ⊢
    exact h
  have him : k * (A + D) = 0 := by
    have h := congrArg Complex.im hzero
    simp only [scattDenom_apply, hk2, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      sub_im, add_im, mul_im, zero_im] at h
    ring_nf at h ⊢
    exact h
  have hAD : A + D = 0 := (mul_eq_zero.mp him).resolve_left hk
  have hC : C = k ^ 2 * B := by linarith
  have hD : D = -A := by linarith
  have hneg : -(A ^ 2 + k ^ 2 * B ^ 2) = 1 := by
    calc -(A ^ 2 + k ^ 2 * B ^ 2) = A * (-A) - B * (k ^ 2 * B) := by ring
      _ = A * D - B * C := by rw [← hD, ← hC]
      _ = 1 := hdet
  nlinarith [sq_nonneg A, sq_nonneg (k * B)]

/-- Exact flux conservation `|t(k)|² + |r(k)|² = 1` for every real `k ≠ 0`. -/
theorem flux_conservation {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {k : ℝ} (hk : k ≠ 0) :
    ‖transAmp L V k‖ ^ 2 + ‖reflAmp L V k‖ ^ 2 = 1 := by
  have hΔ : scattDenom L V k ≠ 0 := scattDenom_ne_zero hV hk
  have hdet := transfer_det_eq_one hV k
  set A := transferA L V k
  set B := transferB L V k
  set C := transferC L V k
  set D := transferD L V k
  have hk2 : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow k 2).symm
  have hΔ_sq : Complex.normSq (scattDenom L V k) =
      (k ^ 2 * B - C) ^ 2 + k ^ 2 * (A + D) ^ 2 := by
    rw [Complex.normSq_apply, scattDenom_apply, hk2]
    simp only [sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      sub_im, add_im, mul_im]
    ring
  have hnum_r : Complex.normSq
      ((k : ℂ) ^ 2 * (B : ℂ) + (C : ℂ) - I * (k : ℂ) * ((A : ℂ) - (D : ℂ))) =
      (k ^ 2 * B + C) ^ 2 + k ^ 2 * (A - D) ^ 2 := by
    rw [Complex.normSq_apply, hk2]
    simp only [sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_im, add_im, mul_im]
    ring
  have hnum_t : Complex.normSq (2 * I * (k : ℂ)) = 4 * k ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im, re_ofNat, im_ofNat]
    ring
  have hexp_norm : ‖exp (-I * (k : ℂ) * (L : ℂ))‖ = 1 := by
    rw [show -I * (k : ℂ) * (L : ℂ) = (((-k * L : ℝ) : ℂ) * I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-k * L)
  rw [transAmp_apply, norm_mul, hexp_norm, mul_one, transFactor_apply, reflAmp_apply,
    norm_div, norm_div, div_pow, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, hnum_t, hnum_r, hΔ_sq]
  have hpos : (k ^ 2 * B - C) ^ 2 + k ^ 2 * (A + D) ^ 2 ≠ 0 := by
    rw [← hΔ_sq]
    exact mt Complex.normSq_eq_zero.mp hΔ
  rw [← add_div, div_eq_one_iff_eq hpos]
  calc 4 * k ^ 2 + ((k ^ 2 * B + C) ^ 2 + k ^ 2 * (A - D) ^ 2)
      = 4 * k ^ 2 * 1 + ((k ^ 2 * B + C) ^ 2 + k ^ 2 * (A - D) ^ 2) := by ring
    _ = 4 * k ^ 2 * (A * D - B * C) + ((k ^ 2 * B + C) ^ 2 + k ^ 2 * (A - D) ^ 2) := by
        rw [hdet]
    _ = (k ^ 2 * B - C) ^ 2 + k ^ 2 * (A + D) ^ 2 := by ring

/-- Left-incidence scattering state (`eq:scatt-ansatz-app`) and uniqueness of `t(k)` and `r(k)`
(`eq:t-transfer`). -/
theorem existsUnique_leftIncidenceScattSol {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {k : ℝ} (hk : k ≠ 0) :
    ∃ ψ ψ' : ℝ → ℂ, TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' Set.univ ∧
      (∀ x < 0, ψ x = exp (I * (k : ℂ) * (x : ℂ)) +
        reflAmp L V k * exp (-I * (k : ℂ) * (x : ℂ))) ∧
      (∀ x > L, ψ x = transAmp L V k * exp (I * (k : ℂ) * (x : ℂ))) := by
  have hΔ : scattDenom L V k ≠ 0 := scattDenom_ne_zero hV hk
  let r := reflAmp L V k
  let t := transAmp L V k
  let tf := transFactor L V k
  let ψ₀ : ℂ := 1 + r
  let ψ₀' : ℂ := I * (k : ℂ) * (1 - r)
  obtain ⟨ψ, ψ', hsol, hψ0, hψ'0, _⟩ :=
    existsUnique_isSchrodingerSol hV (k : ℂ) ψ₀ ψ₀'
  have hL_end := transferMatrix_endpoint_eq hV (hsol.mono (subset_univ _))
  rw [hψ0, hψ'0] at hL_end
  set A := transferA L V k
  set B := transferB L V k
  set C := transferC L V k
  set D := transferD L V k
  have hΔ_ne : (k : ℂ) * (I * ((transferA L V k : ℂ) + (transferD L V k : ℂ)) +
      (k : ℂ) * (transferB L V k : ℂ)) - (transferC L V k : ℂ) ≠ 0 := by
    intro h0; apply hΔ; rw [scattDenom_apply]; linear_combination h0
  have hr_id : (1 + r) * (scattDenom L V k) =
      2 * (I * (k : ℂ) * (D : ℂ) + (k : ℂ) ^ 2 * (B : ℂ)) := by
    simp only [r, reflAmp_apply, scattDenom_apply, B, D]
    field_simp [hΔ_ne]; ring
  have h1r_id : (1 - r) * (scattDenom L V k) =
      2 * (I * (k : ℂ) * (A : ℂ) - (C : ℂ)) := by
    simp only [r, reflAmp_apply, scattDenom_apply, A, C]
    field_simp [hΔ_ne]; ring
  have hψL_eq : ψ L = tf := by
    apply mul_right_cancel₀ hΔ
    calc ψ L * scattDenom L V k
        = ((A : ℂ) * (1 + r) + (B : ℂ) * (I * (k : ℂ) * (1 - r))) * scattDenom L V k := by
          rw [hL_end.1]
      _ = (A : ℂ) * ((1 + r) * scattDenom L V k) +
            (B : ℂ) * I * (k : ℂ) * ((1 - r) * scattDenom L V k) := by ring
      _ = (A : ℂ) * (2 * (I * (k : ℂ) * (D : ℂ) + (k : ℂ) ^ 2 * (B : ℂ))) +
            (B : ℂ) * I * (k : ℂ) * (2 * (I * (k : ℂ) * (A : ℂ) - (C : ℂ))) := by
          rw [hr_id, h1r_id]
      _ = 2 * I * (k : ℂ) * (((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ))) := by
          have hI2 : I ^ 2 = -1 := Complex.I_sq
          linear_combination (2 * (A : ℂ) * (k : ℂ) ^ 2 * (B : ℂ)) * hI2
      _ = 2 * I * (k : ℂ) * 1 := by
          have hdet_c : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by
            exact_mod_cast transfer_det_eq_one hV k
          rw [hdet_c]
      _ = tf * scattDenom L V k := by
          simp only [tf, transFactor_apply]; field_simp [hΔ]
  have hψ'L_eq : ψ' L = I * (k : ℂ) * tf := by
    apply mul_right_cancel₀ hΔ
    calc ψ' L * scattDenom L V k
        = ((C : ℂ) * (1 + r) + (D : ℂ) * (I * (k : ℂ) * (1 - r))) * scattDenom L V k := by
          rw [hL_end.2]
      _ = (C : ℂ) * ((1 + r) * scattDenom L V k) +
            (D : ℂ) * I * (k : ℂ) * ((1 - r) * scattDenom L V k) := by ring
      _ = (C : ℂ) * (2 * (I * (k : ℂ) * (D : ℂ) + (k : ℂ) ^ 2 * (B : ℂ))) +
            (D : ℂ) * I * (k : ℂ) * (2 * (I * (k : ℂ) * (A : ℂ) - (C : ℂ))) := by
          rw [hr_id, h1r_id]
      _ = I * (k : ℂ) * (2 * I * (k : ℂ)) * (((A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ))) := by
          have hI2 : I ^ 2 = -1 := Complex.I_sq
          linear_combination (2 * (k : ℂ) ^ 2 * (B : ℂ) * (C : ℂ)) * hI2
      _ = I * (k : ℂ) * (2 * I * (k : ℂ)) * 1 := by
          have hdet_c : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by
            exact_mod_cast transfer_det_eq_one hV k
          rw [hdet_c]
      _ = I * (k : ℂ) * tf * scattDenom L V k := by
          simp only [tf, transFactor_apply]; field_simp [hΔ]
  refine ⟨ψ, ψ', hsol, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let φL (s : ℝ) : ℂ := exp (I * (k : ℂ) * (s : ℂ)) + r * exp (-I * (k : ℂ) * (s : ℂ))
    let φL' (s : ℝ) : ℂ :=
      I * (k : ℂ) * exp (I * (k : ℂ) * (s : ℂ)) - r * I * (k : ℂ) * exp (-I * (k : ℂ) * (s : ℂ))
    have hφL_d : ∀ s : ℝ, HasDerivAt φL (φL' s) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
          (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (I * (k : ℂ))).cexp
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (-I * (k : ℂ) * (u : ℂ)))
          (exp (-I * (k : ℂ) * (s : ℂ)) * (-I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-I * (k : ℂ))).cexp
      convert h1.add (h2.const_mul r) using 1
      ring
    have hφL'_d : ∀ s : ℝ, HasDerivAt φL' (-((k : ℂ) ^ 2) * φL s) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
          (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (I * (k : ℂ))).cexp
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (-I * (k : ℂ) * (u : ℂ)))
          (exp (-I * (k : ℂ) * (s : ℂ)) * (-I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-I * (k : ℂ))).cexp
      convert (h1.const_mul (I * (k : ℂ))).sub (h2.const_mul (r * I * (k : ℂ))) using 1
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      dsimp only [φL]
      calc -((k : ℂ) ^ 2) * (exp (I * (k : ℂ) * (s : ℂ)) + r * exp (-I * (k : ℂ) * (s : ℂ)))
          = (-1) * ((k : ℂ) ^ 2 * (exp (I * (k : ℂ) * (s : ℂ)) +
              r * exp (-I * (k : ℂ) * (s : ℂ)))) := by ring
        _ = I ^ 2 * ((k : ℂ) ^ 2 * (exp (I * (k : ℂ) * (s : ℂ)) +
              r * exp (-I * (k : ℂ) * (s : ℂ)))) := by rw [hI2]
        _ = (I * (k : ℂ)) * (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) -
              (r * I * (k : ℂ)) * (exp (-I * (k : ℂ) * (s : ℂ)) * (-I * (k : ℂ))) := by ring
    have hφL_univ : TitchmarshWeyl.IsSchrodingerSolOn (fun _ : ℝ ↦ 0)
        ((k : ℂ) ^ 2) φL φL' Set.univ :=
      TitchmarshWeyl.IsSchrodingerSolOn.of_hasDerivAt continuous_const hφL_d (fun s ↦ by
        simpa using hφL'_d s)
    have hφL_sol : TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) φL φL' (Iic 0) := by
      refine isSchrodingerSolOn_congr_ae Set.ordConnected_Iic (hφL_univ.mono (subset_univ _)) ?_
      have hae0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
      filter_upwards [hae0] with s hs0 hs
      exact hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.1, lt_of_le_of_ne hs hs0]
    have huniq := TitchmarshWeyl.eqOn_of_isSchrodingerSolOn hV.locallyIntegrable
      Set.ordConnected_Iic (hsol.mono (subset_univ _)) hφL_sol (Set.mem_Iic.mpr le_rfl)
      (by rw [hψ0]; simp [φL, ψ₀])
      (by rw [hψ'0]; simp [φL', ψ₀']; ring)
    exact huniq.1 hx.le
  · let φR (s : ℝ) : ℂ := t * exp (I * (k : ℂ) * (s : ℂ))
    let φR' (s : ℝ) : ℂ := I * (k : ℂ) * t * exp (I * (k : ℂ) * (s : ℂ))
    have hφR_d : ∀ s : ℝ, HasDerivAt φR (φR' s) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
          (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (I * (k : ℂ))).cexp
      convert h1.const_mul t using 1; ring
    have hφR'_d : ∀ s : ℝ, HasDerivAt φR' (-((k : ℂ) ^ 2) * φR s) s := fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
          (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (I * (k : ℂ))).cexp
      convert h1.const_mul (I * (k : ℂ) * t) using 1
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      dsimp only [φR]
      calc -((k : ℂ) ^ 2) * (t * exp (I * (k : ℂ) * (s : ℂ)))
          = (-1) * ((k : ℂ) ^ 2 * t * exp (I * (k : ℂ) * (s : ℂ))) := by ring
        _ = I ^ 2 * ((k : ℂ) ^ 2 * t * exp (I * (k : ℂ) * (s : ℂ))) := by rw [hI2]
        _ = (I * (k : ℂ) * t) * (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) := by ring
    have hφRL : φR L = tf := by
      dsimp only [φR, t]
      rw [transAmp_apply, mul_assoc, ← Complex.exp_add]
      have harg0 : -I * (k : ℂ) * (L : ℂ) + I * (k : ℂ) * (L : ℂ) = 0 := by ring
      rw [harg0, Complex.exp_zero, mul_one]
    have hφR'L : φR' L = I * (k : ℂ) * tf := by
      calc φR' L = I * (k : ℂ) * φR L := by dsimp [φR, φR']; ring
        _ = I * (k : ℂ) * tf := by rw [hφRL]
    have hφR_univ : TitchmarshWeyl.IsSchrodingerSolOn (fun _ : ℝ ↦ 0)
        ((k : ℂ) ^ 2) φR φR' Set.univ :=
      TitchmarshWeyl.IsSchrodingerSolOn.of_hasDerivAt continuous_const hφR_d (fun s ↦ by
        simpa using hφR'_d s)
    have hφR_sol : TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) φR φR' (Ici L) := by
      refine isSchrodingerSolOn_congr_ae Set.ordConnected_Ici (hφR_univ.mono (subset_univ _)) ?_
      have haeL : ∀ᵐ s ∂volume, s ≠ L := mem_ae_iff.mpr (by simp)
      filter_upwards [haeL] with s hsL hs
      exact hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.2, lt_of_le_of_ne hs hsL.symm]
    have huniq := TitchmarshWeyl.eqOn_of_isSchrodingerSolOn hV.locallyIntegrable
      Set.ordConnected_Ici (hsol.mono (subset_univ _)) hφR_sol (Set.mem_Ici.mpr le_rfl)
      (hψL_eq.trans hφRL.symm) (hψ'L_eq.trans hφR'L.symm)
    exact huniq.1 hx.le

end

end Papers.arxiv_2606_02718
