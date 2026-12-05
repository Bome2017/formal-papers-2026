module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ScatteringAsymptotics
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2609_27178.BoundStates
public import Papers.arxiv_2609_27178.ZeroMode

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Basis, Mode Fourier Transforms, and One-Loop Energy Sectors

Scattering normalization of the continuum parity Heun modes, complex continuum basis, mode
Fourier transforms and eigenvalue integration-by-parts identities, and the continuum, zero-mode,
and bound-state spectral sectors of the one-loop kink energy correction, all under standard Lean
axioms.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  Section 5.1, Section 5.3,
  and Section 5.4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Scattering Normalization and Complex Continuum Modes -/

/-- Oscillatory scattering asymptotics for `evenContinuumMode` (`E_k(x)`). -/
theorem exists_evenScattering_asymptotics {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    ∃ N > 0, ∃ δ : ℝ,
      Tendsto (fun x ↦ evenContinuumMode lam v eps k x - N * Real.cos (k * x + δ))
        atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (evenContinuumMode lam v eps k) x +
        k * N * Real.sin (k * x + δ)) atTop (𝓝 0) :=
  ODE.exists_oscillatory_asymptotics hk (contDiff_dimLocalizedWell lam v eps).continuous
    (integrableOn_dimLocalizedWell heps)
    ((contDiff_evenContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_evenContinuumMode_add hlam hv heps k)
    ⟨0, Or.inl (by rw [evenContinuumMode_zero]; exact one_ne_zero)⟩

/-- Oscillatory scattering asymptotics for `oddContinuumMode` (`O_k(x)`). -/
theorem exists_oddScattering_asymptotics {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    ∃ N > 0, ∃ δ : ℝ,
      Tendsto (fun x ↦ oddContinuumMode lam v eps k x - N * Real.sin (k * x + δ))
        atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (oddContinuumMode lam v eps k) x -
        k * N * Real.cos (k * x + δ)) atTop (𝓝 0) := by
  obtain ⟨N, hN, δ₀, h1, h2⟩ := ODE.exists_oscillatory_asymptotics hk
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    ((contDiff_oddContinuumMode lam v heps.ne' k).of_le (by simp))
    (deriv_deriv_oddContinuumMode_add hlam hv heps k)
    ⟨0, Or.inr (by rw [deriv_oddContinuumMode_zero hlam hv.ne' eps k]; exact one_ne_zero)⟩
  refine ⟨N, hN, δ₀ + Real.pi / 2, h1.congr fun x ↦ ?_, h2.congr fun x ↦ ?_⟩
  · rw [← add_assoc, Real.sin_add_pi_div_two]
  · rw [← add_assoc, Real.cos_add_pi_div_two]; ring

/-- Asymptotic scattering amplitude `N_e(k)` of `evenContinuumMode`. -/
noncomputable def evenScatAmp (lam v eps k : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k then
    Classical.choose (exists_evenScattering_asymptotics h.1 h.2.1 h.2.2.1 h.2.2.2) else 0

/-- Asymptotic scattering phase shift `δ_e(k)` of `evenContinuumMode`. -/
noncomputable def evenScatPhase (lam v eps k : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k then Classical.choose
    (Classical.choose_spec (exists_evenScattering_asymptotics h.1 h.2.1 h.2.2.1 h.2.2.2)).2
  else 0

/-- Asymptotic scattering amplitude `N_o(k)` of `oddContinuumMode`. -/
noncomputable def oddScatAmp (lam v eps k : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k then
    Classical.choose (exists_oddScattering_asymptotics h.1 h.2.1 h.2.2.1 h.2.2.2) else 0

/-- Asymptotic scattering phase shift `δ_o(k)` of `oddContinuumMode`. -/
noncomputable def oddScatPhase (lam v eps k : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k then Classical.choose
    (Classical.choose_spec (exists_oddScattering_asymptotics h.1 h.2.1 h.2.2.1 h.2.2.2)).2
  else 0

/-- Strict positivity `0 < N_e(k)` for `0 < lam, v, eps, k`. -/
theorem evenScatAmp_pos {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (hk : 0 < k) : 0 < evenScatAmp lam v eps k := by
  rw [evenScatAmp, dite_eq_left ⟨hlam, hv, heps, hk⟩]
  exact (Classical.choose_spec (exists_evenScattering_asymptotics hlam hv heps hk)).1

/-- Even continuum oscillatory asymptotics `E_k(x) - N_e(k) cos(k x + δ_e(k)) → 0` and
`E_k'(x) + k N_e(k) sin(k x + δ_e(k)) → 0`. -/
theorem tendsto_evenContinuumMode_scat {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    Tendsto (fun x ↦ evenContinuumMode lam v eps k x -
        evenScatAmp lam v eps k * Real.cos (k * x + evenScatPhase lam v eps k))
      atTop (𝓝 0) ∧
    Tendsto (fun x ↦ deriv (evenContinuumMode lam v eps k) x +
        k * evenScatAmp lam v eps k * Real.sin (k * x + evenScatPhase lam v eps k))
      atTop (𝓝 0) := by
  have h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k := ⟨hlam, hv, heps, hk⟩
  simp only [evenScatAmp, evenScatPhase, dite_eq_left h]
  exact (Classical.choose_spec (exists_evenScattering_asymptotics hlam hv heps hk)).2.choose_spec

/-- Strict positivity `0 < N_o(k)` for `0 < lam, v, eps, k`. -/
theorem oddScatAmp_pos {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (hk : 0 < k) : 0 < oddScatAmp lam v eps k := by
  rw [oddScatAmp, dite_eq_left ⟨hlam, hv, heps, hk⟩]
  exact (Classical.choose_spec (exists_oddScattering_asymptotics hlam hv heps hk)).1

/-- Odd continuum oscillatory asymptotics `O_k(x) - N_o(k) sin(k x + δ_o(k)) → 0` and
`O_k'(x) - k N_o(k) cos(k x + δ_o(k)) → 0`. -/
theorem tendsto_oddContinuumMode_scat {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    Tendsto (fun x ↦ oddContinuumMode lam v eps k x -
        oddScatAmp lam v eps k * Real.sin (k * x + oddScatPhase lam v eps k))
      atTop (𝓝 0) ∧
    Tendsto (fun x ↦ deriv (oddContinuumMode lam v eps k) x -
        k * oddScatAmp lam v eps k * Real.cos (k * x + oddScatPhase lam v eps k))
      atTop (𝓝 0) := by
  have h : 0 < lam ∧ 0 < v ∧ 0 < eps ∧ 0 < k := ⟨hlam, hv, heps, hk⟩
  simp only [oddScatAmp, oddScatPhase, dite_eq_left h]
  exact (Classical.choose_spec (exists_oddScattering_asymptotics hlam hv heps hk)).2.choose_spec

/-- Scattering-normalized even parity mode `ψ_{e,k}(x) = √2 E_k(x) / N_e(k)`. -/
noncomputable def normEvenMode (lam v eps k x : ℝ) : ℝ :=
  Real.sqrt 2 * evenContinuumMode lam v eps k x / evenScatAmp lam v eps k
theorem normEvenMode_def (lam v eps k : ℝ) : normEvenMode lam v eps k =
    fun x ↦ Real.sqrt 2 * evenContinuumMode lam v eps k x / evenScatAmp lam v eps k := by rfl
@[simp] theorem normEvenMode_apply (lam v eps k x : ℝ) : normEvenMode lam v eps k x =
    Real.sqrt 2 * evenContinuumMode lam v eps k x / evenScatAmp lam v eps k := by rfl

/-- Scattering-normalized odd parity mode `ψ_{o,k}(x) = √2 O_k(x) / N_o(k)`. -/
noncomputable def normOddMode (lam v eps k x : ℝ) : ℝ :=
  Real.sqrt 2 * oddContinuumMode lam v eps k x / oddScatAmp lam v eps k
theorem normOddMode_def (lam v eps k : ℝ) : normOddMode lam v eps k =
    fun x ↦ Real.sqrt 2 * oddContinuumMode lam v eps k x / oddScatAmp lam v eps k := by rfl
@[simp] theorem normOddMode_apply (lam v eps k x : ℝ) : normOddMode lam v eps k x =
    Real.sqrt 2 * oddContinuumMode lam v eps k x / oddScatAmp lam v eps k := by rfl

/-- Even spatial parity `ψ_{e,k}(-x) = ψ_{e,k}(x)`. -/
theorem normEvenMode_neg (lam v eps k x : ℝ) :
    normEvenMode lam v eps k (-x) = normEvenMode lam v eps k x := by
  simp only [normEvenMode_apply, evenContinuumMode_neg]

/-- Odd spatial parity `ψ_{o,k}(-x) = -ψ_{o,k}(x)`. -/
theorem normOddMode_neg (lam v eps k x : ℝ) :
    normOddMode lam v eps k (-x) = -normOddMode lam v eps k x := by
  simp only [normOddMode_apply, oddContinuumMode_neg, mul_neg, neg_div]

/-- Smoothness (`C^∞`) of `normEvenMode lam v eps k` (`eps ≠ 0`). -/
theorem contDiff_normEvenMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (normEvenMode lam v eps k) :=
  (contDiff_const.mul (contDiff_evenContinuumMode lam v heps k)).div_const _

/-- Smoothness (`C^∞`) of `normOddMode lam v eps k` (`eps ≠ 0`). -/
theorem contDiff_normOddMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (normOddMode lam v eps k) :=
  (contDiff_const.mul (contDiff_oddContinuumMode lam v heps k)).div_const _

/-- Normalized even scattering mode satisfies `ψ_{e,k}(x) - √2 cos(k x + δ_e(k)) → 0`. -/
theorem tendsto_normEvenMode_scat {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    Tendsto (fun x ↦ normEvenMode lam v eps k x -
        Real.sqrt 2 * Real.cos (k * x + evenScatPhase lam v eps k)) atTop (𝓝 0) := by
  have h := ((tendsto_evenContinuumMode_scat hlam hv heps hk).1).const_mul
    (Real.sqrt 2 / evenScatAmp lam v eps k)
  rw [mul_zero] at h; exact h.congr fun x ↦ by
    rw [normEvenMode_apply]; field_simp [(evenScatAmp_pos hlam hv heps hk).ne']

/-- Normalized odd scattering mode satisfies `ψ_{o,k}(x) - √2 sin(k x + δ_o(k)) → 0`. -/
theorem tendsto_normOddMode_scat {lam v eps k : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hk : 0 < k) :
    Tendsto (fun x ↦ normOddMode lam v eps k x -
        Real.sqrt 2 * Real.sin (k * x + oddScatPhase lam v eps k)) atTop (𝓝 0) := by
  have h := ((tendsto_oddContinuumMode_scat hlam hv heps hk).1).const_mul
    (Real.sqrt 2 / oddScatAmp lam v eps k)
  rw [mul_zero] at h; exact h.congr fun x ↦ by
    rw [normOddMode_apply]; field_simp [(oddScatAmp_pos hlam hv heps hk).ne']

private lemma fluctOp_const_mul {lam v eps c : ℝ} {g : ℝ → ℝ} (x : ℝ) :
    fluctOp lam v eps (fun y ↦ c * g y) x = c * fluctOp lam v eps g x := by
  simp only [fluctOp_apply, show deriv (fun y ↦ c * g y) = fun y ↦ c * deriv g y from
    funext fun y ↦ deriv_const_mul_field c, deriv_const_mul_field]; ring

/-- Eigenvalue equation `𝓚̂_ε ψ_{e,k}(x) = ω_k² ψ_{e,k}(x)`. -/
theorem fluctOp_normEvenMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (k x : ℝ) : fluctOp lam v eps (normEvenMode lam v eps k) x =
      vacFreq (vacuumMass lam v) k ^ 2 * normEvenMode lam v eps k x := by
  rw [show normEvenMode lam v eps k = fun y ↦ (Real.sqrt 2 / evenScatAmp lam v eps k) *
      evenContinuumMode lam v eps k y from funext fun y ↦ by rw [normEvenMode_apply]; ring,
    fluctOp_const_mul, fluctOp_evenContinuumMode hlam hv heps k x]; ring

/-- Eigenvalue equation `𝓚̂_ε ψ_{o,k}(x) = ω_k² ψ_{o,k}(x)`. -/
theorem fluctOp_normOddMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (k x : ℝ) : fluctOp lam v eps (normOddMode lam v eps k) x =
      vacFreq (vacuumMass lam v) k ^ 2 * normOddMode lam v eps k x := by
  rw [show normOddMode lam v eps k = fun y ↦ (Real.sqrt 2 / oddScatAmp lam v eps k) *
      oddContinuumMode lam v eps k y from funext fun y ↦ by rw [normOddMode_apply]; ring,
    fluctOp_const_mul, fluctOp_oddContinuumMode hlam hv heps k x]; ring

/-- Complex continuum basis `g_k(x)`: `(C_k / √2)(ψ_{e,k} + i ψ_{o,k})` for `k > 0`,
`(C_k / √2)(ψ_{e,-k} - i ψ_{o,-k})` for `k < 0`, and `0` at `k = 0`. -/
noncomputable def complexContinuumMode (C : ℝ → ℝ) (lam v eps k x : ℝ) : ℂ :=
  if 0 < k then (C k : ℂ) * ((normEvenMode lam v eps k x : ℂ) +
    Complex.I * (normOddMode lam v eps k x : ℂ)) / (Real.sqrt 2 : ℂ)
  else if k < 0 then (C k : ℂ) * ((normEvenMode lam v eps (-k) x : ℂ) -
    Complex.I * (normOddMode lam v eps (-k) x : ℂ)) / (Real.sqrt 2 : ℂ) else 0
theorem complexContinuumMode_def (C : ℝ → ℝ) (lam v eps k : ℝ) :
    complexContinuumMode C lam v eps k = fun x ↦
      if 0 < k then (C k : ℂ) * ((normEvenMode lam v eps k x : ℂ) +
        Complex.I * (normOddMode lam v eps k x : ℂ)) / (Real.sqrt 2 : ℂ)
      else if k < 0 then (C k : ℂ) * ((normEvenMode lam v eps (-k) x : ℂ) -
        Complex.I * (normOddMode lam v eps (-k) x : ℂ)) / (Real.sqrt 2 : ℂ) else 0 := by rfl
@[simp] theorem complexContinuumMode_apply (C : ℝ → ℝ) (lam v eps k x : ℝ) :
    complexContinuumMode C lam v eps k x =
      if 0 < k then (C k : ℂ) * ((normEvenMode lam v eps k x : ℂ) +
        Complex.I * (normOddMode lam v eps k x : ℂ)) / (Real.sqrt 2 : ℂ)
      else if k < 0 then (C k : ℂ) * ((normEvenMode lam v eps (-k) x : ℂ) -
        Complex.I * (normOddMode lam v eps (-k) x : ℂ)) / (Real.sqrt 2 : ℂ) else 0 := by rfl

/-- Ratio `g_k / C_k = (ψ_{e,k} + i ψ_{o,k}) / √2` for `k > 0` (`C_k ≠ 0`). -/
theorem complexContinuumMode_div_of_pos {C : ℝ → ℝ} (lam v eps : ℝ) {k : ℝ} (hk : 0 < k)
    (hCk : C k ≠ 0) (x : ℝ) :
    complexContinuumMode C lam v eps k x / (C k : ℂ) =
      ((normEvenMode lam v eps k x : ℂ) +
        Complex.I * (normOddMode lam v eps k x : ℂ)) / (Real.sqrt 2 : ℂ) := by
  rw [complexContinuumMode_apply]; split_ifs; field_simp [Complex.ofReal_ne_zero.mpr hCk]

/-- Conjugation symmetry `g_{-k} / C_{-k} = (g_k / C_k)^*` for `k > 0`. -/
theorem complexContinuumMode_div_neg_of_pos {C : ℝ → ℝ} (lam v eps : ℝ) {k : ℝ} (hk : 0 < k)
    (hCk : C k ≠ 0) (hCnk : C (-k) ≠ 0) (x : ℝ) :
    complexContinuumMode C lam v eps (-k) x / (C (-k) : ℂ) =
      starRingEnd ℂ (complexContinuumMode C lam v eps k x / (C k : ℂ)) := by
  rw [complexContinuumMode_div_of_pos lam v eps hk hCk, complexContinuumMode_apply]
  split_ifs <;> try linarith
  rw [neg_neg, mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hCnk)]
  simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Reality condition `g_k^*(x) = g_{-k}(x)`. -/
theorem star_complexContinuumMode {C : ℝ → ℝ} (hC : ∀ k, C (-k) = C k) (lam v eps k x : ℝ) :
    starRingEnd ℂ (complexContinuumMode C lam v eps k x) =
      complexContinuumMode C lam v eps (-k) x := by
  simp only [complexContinuumMode_apply]; rcases lt_trichotomy k 0 with hk | rfl | hk
  · split_ifs <;> try linarith
    simp only [hC k, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · simp only [lt_irrefl, ↓reduceIte, neg_zero, map_zero]
  · split_ifs <;> try linarith
    simp only [hC k, neg_neg, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

private lemma complexContinuumMode_eq_comb (C : ℝ → ℝ) (lam v eps : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∃ c₁ c₂ : ℂ, complexContinuumMode C lam v eps k = fun x ↦
      c₁ * (normEvenMode lam v eps |k| x : ℂ) + c₂ * (normOddMode lam v eps |k| x : ℂ) := by
  refine ⟨(C k : ℂ) / Real.sqrt 2,
    (if 0 < k then 1 else -1) * ((C k : ℂ) * Complex.I / Real.sqrt 2), funext fun x ↦ ?_⟩
  rcases hk.lt_or_gt with hk0 | hk0 <;> [rw [complexContinuumMode_apply, abs_of_neg hk0];
    rw [complexContinuumMode_apply, abs_of_pos hk0]] <;> split_ifs <;> (try linarith) <;> ring

/-- Global `C^∞` smoothness of `complexContinuumMode C lam v eps k` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_complexContinuumMode (C : ℝ → ℝ) (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0)
    (k : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (complexContinuumMode C lam v eps k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [complexContinuumMode_def, lt_irrefl, ↓reduceIte]; exact contDiff_const
  · obtain ⟨c₁, c₂, h⟩ := complexContinuumMode_eq_comb C lam v eps hk; rw [h]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_normEvenMode lam v heps |k|))).add (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_normOddMode lam v heps |k|)))

private lemma fluctOp_re_im_comb {lam v eps q : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_sol : ∀ y, fluctOp lam v eps f y = q * f y)
    (hg_sol : ∀ y, fluctOp lam v eps g y = q * g y) (c₁ c₂ : ℂ) (x : ℝ) :
    -deriv (deriv (fun y ↦ c₁ * Complex.ofReal (f y) + c₂ * Complex.ofReal (g y))) x +
      Complex.ofReal (iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x)) *
        (c₁ * Complex.ofReal (f x) + c₂ * Complex.ofReal (g x)) =
      (q : ℂ) * (c₁ * Complex.ofReal (f x) + c₂ * Complex.ofReal (g x)) := by
  have hdc {h : ℝ → ℝ} {y d : ℝ} (hh : HasDerivAt h d y) :
      HasDerivAt (fun z ↦ Complex.ofReal (h z)) (Complex.ofReal d) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hh
  have hd1 : deriv (fun y ↦ c₁ * Complex.ofReal (f y) + c₂ * Complex.ofReal (g y)) = fun y ↦
      c₁ * Complex.ofReal (deriv f y) + c₂ * Complex.ofReal (deriv g y) := funext fun y ↦
    (((hdc (hf.differentiable (by norm_num) y).hasDerivAt).const_mul c₁).add
      ((hdc (hg.differentiable (by norm_num) y).hasDerivAt).const_mul c₂)).deriv
  have hs_c (h : ℝ → ℝ) (hs : ∀ y, fluctOp lam v eps h y = q * h y) :
      -Complex.ofReal (deriv (deriv h) x) + Complex.ofReal (iteratedDeriv 2
          (shiftedPotential lam v eps) (shiftedKink lam v eps x)) * Complex.ofReal (h x) =
        (q : ℂ) * Complex.ofReal (h x) := by
    have h0 := hs x; rw [fluctOp_apply] at h0; exact_mod_cast h0
  rw [hd1, (((hdc (hf.differentiable_deriv_two x).hasDerivAt).const_mul c₁).fun_add
    ((hdc (hg.differentiable_deriv_two x).hasDerivAt).const_mul c₂)).deriv]
  linear_combination c₁ * hs_c f hf_sol + c₂ * hs_c g hg_sol

/-- Complex continuum mode `g_k` solves `-g_k''(x) + 𝒱''(f(x)) g_k(x) = ω_k² g_k(x)`. -/
theorem fluctOp_complexContinuumMode (C : ℝ → ℝ) {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (k x : ℝ) :
    -deriv (deriv (complexContinuumMode C lam v eps k)) x +
      Complex.ofReal (iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x)) *
        complexContinuumMode C lam v eps k x =
      (vacFreq (vacuumMass lam v) k ^ 2 : ℂ) * complexContinuumMode C lam v eps k x := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show complexContinuumMode C lam v eps 0 = 0 from funext fun _ ↦ by simp]; simp
  · obtain ⟨c₁, c₂, h⟩ := complexContinuumMode_eq_comb C lam v eps hk; rw [h]
    have hfl := fluctOp_re_im_comb ((contDiff_normEvenMode lam v heps.ne' |k|).of_le (by simp))
      ((contDiff_normOddMode lam v heps.ne' |k|).of_le (by simp))
      (fluctOp_normEvenMode hlam hv heps |k|) (fluctOp_normOddMode hlam hv heps |k|) c₁ c₂ x
    rwa [vacFreq_sq, sq_abs, ← vacFreq_sq, Complex.ofReal_pow] at hfl

/-! ### 2. Mode Fourier Transform and Eigenvalue Integration-by-Parts -/

/-- Spatial Fourier transform `g̃(p) = ∫ x, g(x) exp(i p x) dx`. -/
noncomputable def modeFourier (g : ℝ → ℂ) (p : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (Complex.I * p * x)
theorem modeFourier_def (g : ℝ → ℂ) :
    modeFourier g = fun p : ℝ ↦ ∫ x : ℝ, g x * Complex.exp (Complex.I * p * x) := by rfl
@[simp] theorem modeFourier_apply (g : ℝ → ℂ) (p : ℝ) :
    modeFourier g p = ∫ x : ℝ, g x * Complex.exp (Complex.I * p * x) := by rfl

/-- Identification of `modeFourier g p` with `Fourier.fourierIntegral`. -/
theorem modeFourier_eq_fourierIntegral (g : ℝ → ℂ) (p : ℝ) : modeFourier g p =
    Fourier.fourierIntegral Real.fourierChar volume g (-p / (2 * Real.pi)) := by
  rw [modeFourier_apply, Fourier.fourierIntegral_def]; congr 1; ext x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm (g x)]
  congr 2; rw [show (2 * Real.pi * -(x * (-p / (2 * Real.pi))) : ℝ) = p * x by
    field_simp [(by positivity : (2 : ℝ) * Real.pi ≠ 0)]]; push_cast; ring

/-- Conjugation symmetry `g̃(-p) = (g̃(p))^*` for real-valued modes `g : ℝ → ℝ`. -/
theorem modeFourier_neg_ofReal (g : ℝ → ℝ) (p : ℝ) : modeFourier (fun x ↦ (g x : ℂ)) (-p) =
    starRingEnd ℂ (modeFourier (fun x ↦ (g x : ℂ)) p) := by
  rw [modeFourier_apply, modeFourier_apply, ← integral_conj]; congr 1; ext x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]

private lemma norm_exp_neg_I_mul (p x : ℝ) : ‖Complex.exp (-Complex.I * p * x)‖ = 1 := by
  rw [show (-Complex.I * (p : ℂ) * (x : ℂ)) = ((-p * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_mul_complex {p : ℝ} {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * p * x) * (f x : ℂ)) :=
  hf.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_exp_neg_I_mul, one_mul, Complex.norm_real])

private lemma tendsto_exp_mul_zero {p : ℝ} {f : ℝ → ℝ} {l : Filter ℝ} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-Complex.I * p * x) * (f x : ℂ)) l (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    (by simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hf).norm)

private lemma hasDerivAt_exp_mul_ofReal (p : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * p * y) * (f y : ℂ))
      (Complex.exp (-Complex.I * p * x) * ((deriv f x : ℝ) : ℂ) -
        Complex.I * p * (Complex.exp (-Complex.I * p * x) * (f x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * p * (y : ℂ)) (-Complex.I * p) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).const_mul
        (-Complex.I * p)
  refine (((Complex.hasDerivAt_exp _).comp x h1).fun_mul
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt)).congr_deriv ?_
  simp only [Function.comp_def, Complex.ofRealCLM_apply]; ring

private lemma ibp_exp_mul (p : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : Integrable f)
    (hf1 : Integrable (deriv f)) (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * ((deriv f x : ℝ) : ℂ) =
      Complex.I * p * ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (f x : ℂ) := by
  have h1 := integrable_exp_mul_complex (p := p) hf1
  have h0 := (integrable_exp_mul_complex (p := p) hf0).const_mul (Complex.I * p)
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_exp_mul_ofReal p hf) (h1.sub h0)
    (tendsto_exp_mul_zero hbot) (tendsto_exp_mul_zero htop)
  rw [sub_self, integral_sub h1 h0, integral_const_mul] at h; exact sub_eq_zero.mp h

/-- Integration-by-parts identity `∫ dx e^{-i p x} U_ε(x) g(x) = (ω_p² - ω²) g̃(-p)` for
decaying `C^2` real eigenmodes of `𝓚̂_ε`. -/
theorem modeFourier_well_mul_of_decay {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps ω p : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hsol : ∀ x, fluctOp lam v eps g x = ω ^ 2 * g x)
    (hg_int : Integrable g) (hg'_int : Integrable (deriv g))
    (hg''_int : Integrable (deriv (deriv g)))
    (hg_top : Tendsto g atTop (𝓝 0)) (hg_bot : Tendsto g atBot (𝓝 0))
    (hg'_top : Tendsto (deriv g) atTop (𝓝 0)) (hg'_bot : Tendsto (deriv g) atBot (𝓝 0)) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (dimLocalizedWell lam v eps x : ℂ) *
      (g x : ℂ) =
      ((vacFreq (vacuumMass lam v) p ^ 2 - ω ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (g y : ℂ)) (-p) := by
  have hI2' : ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * ((deriv (deriv g) x : ℝ) : ℂ) =
      -((p : ℂ) ^ 2) * ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (g x : ℂ) := by
    have hI2 := ibp_exp_mul p hg.differentiable_deriv_two hg'_int hg''_int hg'_top hg'_bot
    rw [ibp_exp_mul p (hg.differentiable (by norm_num)) hg_int hg'_int hg_top hg_bot] at hI2
    linear_combination hI2 + (p : ℂ) ^ 2 *
      (∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (g x : ℂ)) * Complex.I_sq
  have hUg : (fun x : ℝ ↦ Complex.exp (-Complex.I * p * x) *
        (dimLocalizedWell lam v eps x : ℂ) * (g x : ℂ)) = fun x : ℝ ↦
      -(Complex.exp (-Complex.I * p * x) * ((deriv (deriv g) x : ℝ) : ℂ)) +
        ((vacuumMass lam v ^ 2 - ω ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * p * x) * (g x : ℂ)) := by
    ext x; have hs := hsol x
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam hv] at hs
    have hc := congrArg Complex.ofReal (show dimLocalizedWell lam v eps x * g x =
        -deriv (deriv g) x + (vacuumMass lam v ^ 2 - ω ^ 2) * g x by linarith)
    push_cast at hc ⊢; linear_combination Complex.exp (-Complex.I * p * x) * hc
  have hmF : modeFourier (fun y ↦ (g y : ℂ)) (-p) =
      ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (g x : ℂ) := by
    rw [modeFourier_apply]; congr 1; ext x; rw [mul_comm]; congr 2; push_cast; ring
  have hadd := integral_add (integrable_exp_mul_complex (p := p) hg''_int).neg
    ((integrable_exp_mul_complex (p := p) hg_int).const_mul
      ((vacuumMass lam v ^ 2 - ω ^ 2 : ℝ) : ℂ))
  dsimp only [Pi.neg_apply] at hadd
  rw [hUg, hadd, integral_neg, integral_const_mul, hI2', vacFreq_sq, hmF]; push_cast; ring

private lemma integrable_of_exp_decay_Ici {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hf : Continuous f)
    {L : ℝ} (hL : Tendsto (fun x ↦ Real.exp (κ * x) * f x) atTop (𝓝 L)) :
    IntegrableOn f (Ici 0) := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hL 1 one_pos; let R := max R₀ 0
  rw [show Ici (0 : ℝ) = Icc 0 R ∪ Ici R by ext x; exact ⟨fun hx ↦ (le_total x R).imp
    (fun h ↦ ⟨hx, h⟩) id, fun h ↦ h.elim And.left ((le_max_right R₀ 0).trans ·)⟩]
  refine hf.continuousOn.integrableOn_Icc.union ((((integrableOn_exp_mul_Ioi (by linarith :
    -κ < 0) R).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul (|L| + 1)).mono'
    (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : R ≤ x)
  have hd := hR₀ x ((le_max_left R₀ 0).trans hx); rw [Real.dist_eq] at hd
  have hbd : Real.exp (κ * x) * |f x| ≤ |L| + 1 := by
    rw [← abs_of_pos (Real.exp_pos (κ * x)), ← abs_mul]
    linarith [abs_sub_abs_le_abs_sub (Real.exp (κ * x) * f x) L]
  have hm := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (-κ * x)).le
  rw [← mul_assoc, ← Real.exp_add, show -κ * x + κ * x = 0 by ring, Real.exp_zero,
    one_mul, mul_comm] at hm; simpa only [Real.norm_eq_abs] using hm

private lemma decay_and_integrable_right_of_memLp {lam v eps E : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (heps : eps ≠ 0) (hE : E < vacuumMass lam v ^ 2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hmem : MemLp g 2 (volume.restrict (Ici 0)))
    (hsol : ∀ x, fluctOp lam v eps g x = E * g x) :
    Tendsto g atTop (𝓝 0) ∧ Tendsto (deriv g) atTop (𝓝 0) ∧
      IntegrableOn g (Ici 0) ∧ IntegrableOn (deriv g) (Ici 0) := by
  set κ := Real.sqrt (vacuumMass lam v ^ 2 - E)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hE)
  have hqc := (contDiff_dimLocalizedWell lam v eps).continuous
  have hqi := integrableOn_Ici_dimLocalizedWell hlam hv heps
  set φ := ODE.jostGrow κ (dimLocalizedWell lam v eps)
  set ψ := ODE.jostDecay κ (dimLocalizedWell lam v eps)
  have hode : ∀ x, deriv (deriv g) x = (κ ^ 2 - dimLocalizedWell lam v eps x) * g x := fun x ↦ by
    have h := hsol x; rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le
      hv.ne'] at h; rw [Real.sq_sqrt (sub_pos.mpr hE).le]; linarith
  have hjc := (ODE.memLp_two_iff_jostGrowCoeff_eq_zero hκ hqc hqi hg hode).mp hmem
  obtain ⟨⟨A, B⟩, hcomb, _⟩ := ODE.existsUnique_jost_comb hκ hqc hqi hg hode
  have hA0 : A = 0 := by
    have hW := ODE.jostGrowCoeff_eq_wronskian hκ hqc hqi hg hode 0
    have hWr0 := ODE.wronskian_jostGrow_jostDecay hκ hqc hqi 0
    have hg'0 : deriv g 0 = A * deriv φ 0 + B * deriv ψ 0 := by
      rw [funext hcomb]; exact ((((ODE.contDiff_jostGrow hκ hqc hqi).differentiable (by norm_num)
        0).hasDerivAt.const_mul A).add (((ODE.contDiff_jostDecay hκ hqc hqi).differentiable
        (by norm_num) 0).hasDerivAt.const_mul B)).deriv
    rw [hjc, TauCeti.scalarWronskian_apply, hcomb 0, hg'0] at hW
    rw [TauCeti.scalarWronskian_apply] at hWr0
    rw [show (A * φ 0 + B * ψ 0) * deriv ψ 0 - (A * deriv φ 0 + B * deriv ψ 0) * ψ 0 =
        A * (-2 * κ) by linear_combination A * hWr0] at hW
    field_simp [hκ.ne'] at hW; linarith
  have hg_eq : g = fun x ↦ B * ψ x := funext fun x ↦ by rw [hcomb x, hA0, zero_mul, zero_add]
  have dec {f : ℝ → ℝ} {L : ℝ} (hc : Continuous f)
      (hL : Tendsto (fun x ↦ Real.exp (κ * x) * f x) atTop (𝓝 L)) :
      Tendsto f atTop (𝓝 0) ∧ IntegrableOn f (Ici 0) :=
    ⟨by simpa [← mul_assoc, ← Real.exp_add] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))).mul hL,
      integrable_of_exp_decay_Ici hκ hc hL⟩
  have d1 := dec hg.continuous (by simpa [hg_eq, mul_left_comm] using
    (ODE.tendsto_exp_mul_jostDecay hκ hqc hqi).const_mul B)
  have d2 := dec ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.continuous (by
    simpa [hg_eq, deriv_const_mul_field, mul_left_comm] using
      (ODE.tendsto_exp_mul_deriv_jostDecay hκ hqc hqi).const_mul B)
  exact ⟨d1.1, d2.1, d1.2, d2.2⟩

/-- Every `C^2`, `L²(ℝ)` eigenmode `g` of `𝓚̂_ε` with `E < m²` satisfies `g, g', g'' ∈ L¹(ℝ)`
and `g(x), g'(x) → 0` as `x → ±∞`. -/
theorem decay_and_integrable_of_fluctOp_memLp {lam v eps E : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) (hE : E < vacuumMass lam v ^ 2) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmem : MemLp g 2 volume) (hsol : ∀ x, fluctOp lam v eps g x = E * g x) :
    Integrable g ∧ Integrable (deriv g) ∧ Integrable (deriv (deriv g)) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
      Tendsto (deriv g) atTop (𝓝 0) ∧ Tendsto (deriv g) atBot (𝓝 0) := by
  obtain ⟨hg_top, hg'_top, hg_Ici, hg'_Ici⟩ := decay_and_integrable_right_of_memLp hlam hv heps
    hE hg (hmem.mono_measure Measure.restrict_le_self) hsol
  let gr : ℝ → ℝ := fun x ↦ g (-x); have hgr_cd : ContDiff ℝ 2 gr := hg.comp contDiff_neg
  have hgr_mem : MemLp gr 2 (volume.restrict (Ici 0)) := by
    have hg_sq := (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mp hmem
    rw [memLp_two_iff_integrable_sq
      (hgr_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
    change IntegrableOn (fun x ↦ gr x ^ 2) (Ici 0)
    simpa only [neg_preimage, neg_Iic, neg_zero, Function.comp_def, gr] using
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr (hg_sq.integrableOn (s := Iic 0))
  have hgr'_eq : deriv gr = fun y ↦ -deriv g (-y) :=
    funext fun y ↦ by simpa using deriv_comp_neg g y
  have hgr_sol : ∀ x, fluctOp lam v eps gr x = E * gr x := fun x ↦ by
    have hd2 : deriv (deriv gr) x = deriv (deriv g) (-x) := by
      rw [hgr'_eq]; simpa [Function.comp_def] using
        (((hg.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).fun_neg).deriv
    have h := hsol (-x); rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink
      hlam.le hv.ne', dimLocalizedWell_neg] at h
    rwa [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne', hd2]
  obtain ⟨hgr_top, hgr'_top, hgr_Ici, hgr'_Ici⟩ :=
    decay_and_integrable_right_of_memLp hlam hv heps hE hgr_cd hgr_mem hgr_sol
  have to_int (f : ℝ → ℝ) (h1 : IntegrableOn (fun x ↦ f (-x)) (Ici 0))
      (h2 : IntegrableOn f (Ici 0)) : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; refine IntegrableOn.union ?_
      (h2.mono_set Ioi_subset_Ici_self); rw [integrableOn_Iic_iff_integrableOn_Iio]
    simpa only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def, neg_neg] using
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr (h1.mono_set Ioi_subset_Ici_self)
  have hg_int := to_int g hgr_Ici hg_Ici
  have hg''_int : Integrable (deriv (deriv g)) := by
    refine (hg_int.norm.const_mul (|vacuumMass lam v ^ 2 - E| +
      vacuumMass lam v ^ 2 * (6 * (3 + |eps| ^ 2) / |eps| ^ 2))).mono' (contDiff_one_iff_deriv.mp
      ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2).2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hU : |dimLocalizedWell lam v eps x| ≤
        vacuumMass lam v ^ 2 * (6 * (3 + |eps| ^ 2) / |eps| ^ 2) := by
      rw [dimLocalizedWell_def, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (localizedWell_nonneg _ _)), show localizedWell eps (vacuumMass lam v * x) =
        localizedWell |eps| (vacuumMass lam v * x) by simp [localizedWell_def, dimlessKink_sq]]
      exact mul_le_mul_of_nonneg_left ((localizedWell_le_exp (abs_pos.mpr heps) _).trans
        (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))) (sq_nonneg _)
    have hs := hsol x
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne'] at hs
    rw [Real.norm_eq_abs, show deriv (deriv g) x = ((vacuumMass lam v ^ 2 - E) -
      dimLocalizedWell lam v eps x) * g x by linarith, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl hU)) (abs_nonneg _)
  exact ⟨hg_int, to_int (deriv g) (by simpa [hgr'_eq] using hgr'_Ici.neg) hg'_Ici, hg''_int,
    hg_top, (hgr_top.comp tendsto_neg_atBot_atTop).congr fun x ↦ by dsimp [gr]; rw [neg_neg],
    hg'_top, by simpa [hgr'_eq, Function.comp_def] using
      (hgr'_top.neg).comp tendsto_neg_atBot_atTop⟩

/-- Bound-state / `L²` eigenmode Fourier-well identity. -/
theorem modeFourier_well_mul_of_memLp {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) {ω : ℝ} (hω : ω ^ 2 < vacuumMass lam v ^ 2) (p : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hmem : MemLp g 2 volume)
    (hsol : ∀ x, fluctOp lam v eps g x = ω ^ 2 * g x) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (dimLocalizedWell lam v eps x : ℂ) *
      (g x : ℂ) =
      ((vacFreq (vacuumMass lam v) p ^ 2 - ω ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (g y : ℂ)) (-p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    decay_and_integrable_of_fluctOp_memLp hlam hv heps hω hg hmem hsol
  exact modeFourier_well_mul_of_decay hlam.le hv.ne' eps ω p hg hsol h1 h2 h3 h4 h5 h6 h7

private lemma boundFreq_sq_lt {lam v sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hσ_pos : 0 < sigma) (hσ_le : sigma ≤ 1) :
    boundFreq (vacuumMass lam v) sigma ^ 2 < vacuumMass lam v ^ 2 := by
  have hm := vacuumMass_pos hlam hv; have hσ2 : sigma ^ 2 ≤ 1 := by nlinarith
  rw [boundFreq_sq hσ2]; nlinarith [sq_pos_of_pos hm, sq_pos_of_pos hσ_pos]

/-- Specialization of `modeFourier_well_mul_of_memLp` to even-parity bound states `E_σ`. -/
theorem modeFourier_well_mul_evenBoundMode {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ_pos : 0 < sigma) (hσ_le : sigma ≤ 1)
    (hAe : evenBoundGrowCoeff lam v eps sigma = 0) (p : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (dimLocalizedWell lam v eps x : ℂ) *
      (evenBoundMode lam v eps sigma x : ℂ) =
      ((vacFreq (vacuumMass lam v) p ^ 2 -
        boundFreq (vacuumMass lam v) sigma ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (evenBoundMode lam v eps sigma y : ℂ)) (-p) :=
  modeFourier_well_mul_of_memLp hlam hv heps.ne' (boundFreq_sq_lt hlam hv hσ_pos hσ_le) p
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    ((memLp_evenBoundMode_iff_eq_zero hlam hv heps hσ_pos).mpr hAe)
    (fluctOp_evenBoundMode hlam hv heps (by nlinarith))

/-- Specialization of `modeFourier_well_mul_of_memLp` to odd-parity bound states `O_σ`. -/
theorem modeFourier_well_mul_oddBoundMode {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ_pos : 0 < sigma) (hσ_le : sigma ≤ 1)
    (hAo : oddBoundGrowCoeff lam v eps sigma = 0) (p : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (dimLocalizedWell lam v eps x : ℂ) *
      (oddBoundMode lam v eps sigma x : ℂ) =
      ((vacFreq (vacuumMass lam v) p ^ 2 -
        boundFreq (vacuumMass lam v) sigma ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (oddBoundMode lam v eps sigma y : ℂ)) (-p) :=
  modeFourier_well_mul_of_memLp hlam hv heps.ne' (boundFreq_sq_lt hlam hv hσ_pos hσ_le) p
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    ((memLp_oddBoundMode_iff_eq_zero hlam hv heps hσ_pos).mpr hAo)
    (fluctOp_oddBoundMode hlam hv heps (by nlinarith))

/-- Specialization of `modeFourier_well_mul_of_memLp` to the translational zero mode (`ω = 0`). -/
theorem modeFourier_well_mul_zeroMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) (p : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * (dimLocalizedWell lam v eps x : ℂ) *
      (zeroMode lam v eps x : ℂ) =
      ((vacFreq (vacuumMass lam v) p ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (zeroMode lam v eps y : ℂ)) (-p) := by
  simpa only [zero_pow two_ne_zero, sub_zero] using modeFourier_well_mul_of_memLp hlam hv heps
    (ω := 0) (by simpa using sq_pos_of_pos (vacuumMass_pos hlam hv)) p
    ((contDiff_zeroMode lam v eps).of_le (by simp)) (memLp_two_zeroMode hlam hv heps)
    (fun x ↦ by rw [fluctOp_zeroMode_eq_zero hlam.le hv.ne' eps x]; ring)

/-! ### 3. Continuum, Zero-Mode, and Bound-State One-Loop Energy Sectors -/

private lemma bdd_of_parity_tendsto {f g : ℝ → ℝ} (hf : Continuous f)
    (hpar : ∀ x, |f (-x)| = |f x|) (hg : ∀ x, |g x| ≤ Real.sqrt 2)
    (hlim : Tendsto (fun x ↦ f x - g x) atTop (𝓝 0)) : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc 0 (max R₀ 0)))
  refine ⟨max M₀ (Real.sqrt 2 + 1), fun x ↦ ?_⟩
  suffices ∀ y ≥ 0, |f y| ≤ max M₀ (Real.sqrt 2 + 1) by
    rcases le_total 0 x with hx | hx; · exact this x hx
    · rw [← hpar x]; exact this (-x) (neg_nonneg.mpr hx)
  intro y hy; by_cases hle : y ≤ max R₀ 0
  · have h1 : |f y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ y ⟨hy, hle⟩
    exact h1.trans (le_max_left _ _)
  · have hd := hR₀ y ((le_max_left R₀ 0).trans (le_of_not_ge hle))
    rw [Real.dist_eq, sub_zero] at hd
    have h2 : |f y| ≤ Real.sqrt 2 + 1 := by
      linarith [abs_sub_abs_le_abs_sub (f y) (g y), hg y, hd]
    exact h2.trans (le_max_right _ _)

private lemma integrable_dimLocalizedWell {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) : Integrable (dimLocalizedWell lam v eps) := by
  have hIci := integrableOn_Ici_dimLocalizedWell hlam hv heps
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ (hIci.mono_set Ioi_subset_Ici_self)
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  simpa only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def, dimLocalizedWell_neg] using
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr (hIci.mono_set Ioi_subset_Ici_self)

/-- Genuine Bochner integrability of the potential-weighted continuum mode Fourier integrand
`x ↦ U_ε(x) g_k(x) exp(i p x)` on `ℝ` for every `0 < lam, v, eps` and `k, p : ℝ`. -/
theorem integrable_well_mul_complexContinuumMode_exp (C : ℝ → ℝ) {lam v eps : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) (k p : ℝ) :
    Integrable (fun x : ℝ ↦ ((dimLocalizedWell lam v eps x : ℂ) *
      complexContinuumMode C lam v eps k x) * Complex.exp (Complex.I * p * x)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [complexContinuumMode_apply]
  · have hk_pos : 0 < |k| := abs_pos.mpr hk
    obtain ⟨c₁, c₂, hcomb⟩ := complexContinuumMode_eq_comb C lam v eps hk
    obtain ⟨M₁, hM₁⟩ := bdd_of_parity_tendsto (contDiff_normEvenMode lam v heps.ne' |k|).continuous
      (fun x ↦ by rw [normEvenMode_neg])
      (fun x ↦ by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _))
      (tendsto_normEvenMode_scat hlam hv heps hk_pos)
    obtain ⟨M₂, hM₂⟩ := bdd_of_parity_tendsto (contDiff_normOddMode lam v heps.ne' |k|).continuous
      (fun x ↦ by rw [normOddMode_neg, abs_neg])
      (fun x ↦ by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
      (tendsto_normOddMode_scat hlam hv heps hk_pos)
    refine ((integrable_dimLocalizedWell hlam hv heps.ne').norm.const_mul
      (‖c₁‖ * M₁ + ‖c₂‖ * M₂)).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (((Complex.continuous_ofReal.comp (contDiff_dimLocalizedWell lam v eps).continuous).mul
        (contDiff_complexContinuumMode C lam v heps.ne' k).continuous).mul
        (by fun_prop)).aestronglyMeasurable
    · have hexp : ‖Complex.exp (Complex.I * (p : ℂ) * (x : ℂ))‖ = 1 := by
        simpa [neg_mul] using norm_exp_neg_I_mul (-p) x
      have hgk : ‖complexContinuumMode C lam v eps k x‖ ≤ ‖c₁‖ * M₁ + ‖c₂‖ * M₂ := by
        rw [hcomb]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_left (hM₁ x) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hM₂ x) (norm_nonneg _)
      rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right hgk (norm_nonneg _)

/-- Continuum sector contribution `Q_C(ε)`, expressed via Eq. (5.19) `(ω_p - ω_k) g̃_k(p) = (ω_p
+ ω_k)⁻¹ F[U_ε g_k](p)` so that
the spatial Fourier integral is genuinely Bochner-integrable for every continuum mode `g_k`. -/
noncomputable def oneLoopQC (C : ℝ → ℝ) (lam v eps : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∫ k : ℝ, (1 / (2 * Real.pi)) * ∫ p : ℝ, (1 / (2 * Real.pi)) *
    (1 / (vacFreq (vacuumMass lam v) p *
        (vacFreq (vacuumMass lam v) p + vacFreq (vacuumMass lam v) k) ^ 2) *
      (‖modeFourier (fun x ↦ (dimLocalizedWell lam v eps x : ℂ) *
          complexContinuumMode C lam v eps k x) p‖ ^ 2 / C k ^ 2))
theorem oneLoopQC_def (C : ℝ → ℝ) (lam v eps : ℝ) : oneLoopQC C lam v eps =
    -(1 / 4 : ℝ) * ∫ k : ℝ, (1 / (2 * Real.pi)) * ∫ p : ℝ, (1 / (2 * Real.pi)) *
      (1 / (vacFreq (vacuumMass lam v) p *
          (vacFreq (vacuumMass lam v) p + vacFreq (vacuumMass lam v) k) ^ 2) *
        (‖modeFourier (fun x ↦ (dimLocalizedWell lam v eps x : ℂ) *
            complexContinuumMode C lam v eps k x) p‖ ^ 2 / C k ^ 2)) := by rfl

/-- Single nonzero bound-state contribution `Q_B(ε)`. -/
noncomputable def oneLoopQB (lam v ωB : ℝ) (gB : ℝ → ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∫ p : ℝ, (1 / (2 * Real.pi)) *
    ((vacFreq (vacuumMass lam v) p - ωB) ^ 2 / vacFreq (vacuumMass lam v) p *
      (‖modeFourier (fun x ↦ (gB x : ℂ)) p‖ ^ 2 / ∫ x : ℝ, gB x ^ 2))
theorem oneLoopQB_def (lam v ωB : ℝ) (gB : ℝ → ℝ) : oneLoopQB lam v ωB gB =
    -(1 / 4 : ℝ) * ∫ p : ℝ, (1 / (2 * Real.pi)) *
      ((vacFreq (vacuumMass lam v) p - ωB) ^ 2 / vacFreq (vacuumMass lam v) p *
        (‖modeFourier (fun x ↦ (gB x : ℂ)) p‖ ^ 2 / ∫ x : ℝ, gB x ^ 2)) := by rfl

/-- For every `C^2`, `L²` bound-state eigenmode `g` (`0 ≤ ω`, `ω² < m²`), `oneLoopQB` agrees
identically with the potential-weighted formula via `\label{eq:Ug-bound-identity}`. -/
theorem oneLoopQB_eq_well_weighted {lam v eps ω : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) (hω0 : 0 ≤ ω) (hω : ω ^ 2 < vacuumMass lam v ^ 2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hmem : MemLp g 2 volume)
    (hsol : ∀ x, fluctOp lam v eps g x = ω ^ 2 * g x) :
    oneLoopQB lam v ω g = -(1 / 4 : ℝ) * ∫ p : ℝ, (1 / (2 * Real.pi)) *
      (1 / (vacFreq (vacuumMass lam v) p * (vacFreq (vacuumMass lam v) p + ω) ^ 2) *
        (‖modeFourier (fun x ↦ (dimLocalizedWell lam v eps x : ℂ) * (g x : ℂ)) p‖ ^ 2 /
          ∫ x : ℝ, g x ^ 2)) := by
  rw [oneLoopQB_def]; congr 2; ext p; congr 1
  have hF := modeFourier_well_mul_of_memLp hlam hv heps hω (-p) hg hmem hsol
  have hFp : modeFourier (fun x ↦ (dimLocalizedWell lam v eps x : ℂ) * (g x : ℂ)) p =
      ((vacFreq (vacuumMass lam v) p ^ 2 - ω ^ 2 : ℝ) : ℂ) *
        modeFourier (fun y ↦ (g y : ℂ)) p := by
    rw [modeFourier_apply]
    simpa only [neg_neg, vacFreq_neg, mul_comm, mul_assoc, mul_left_comm, Complex.ofReal_neg,
      neg_mul, mul_neg] using hF
  have hwp : 0 < vacFreq (vacuumMass lam v) p := vacFreq_pos (vacuumMass_pos hlam hv) p
  have hadd : vacFreq (vacuumMass lam v) p + ω ≠ 0 := by linarith
  rw [hFp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    show (vacFreq (vacuumMass lam v) p ^ 2 - ω ^ 2) ^ 2 =
      (vacFreq (vacuumMass lam v) p - ω) ^ 2 * (vacFreq (vacuumMass lam v) p + ω) ^ 2 by ring]
  field_simp [hwp.ne', hadd]

/-- Translational zero-mode contribution `Q_0(ε)`. -/
noncomputable def oneLoopQ0 (lam v eps : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∫ p : ℝ, (1 / (2 * Real.pi)) * (vacFreq (vacuumMass lam v) p *
    (‖modeFourier (fun x ↦ (zeroMode lam v eps x : ℂ)) p‖ ^ 2 / zeroModeNormSq lam v eps))
theorem oneLoopQ0_def (lam v eps : ℝ) : oneLoopQ0 lam v eps =
    -(1 / 4 : ℝ) * ∫ p : ℝ, (1 / (2 * Real.pi)) * (vacFreq (vacuumMass lam v) p *
      (‖modeFourier (fun x ↦ (zeroMode lam v eps x : ℂ)) p‖ ^ 2 /
        zeroModeNormSq lam v eps)) := by rfl

/-- `Q_0(ε)` equals the `ω_B = 0` specialization of `Q_B(ε)`. -/
theorem oneLoopQ0_eq_oneLoopQB_zero {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps : ℝ) :
    oneLoopQ0 lam v eps = oneLoopQB lam v 0 (zeroMode lam v eps) := by
  rw [oneLoopQ0_def, oneLoopQB_def, zeroModeNormSq_def]; congr 2; ext p
  rw [sub_zero]; field_simp [(vacFreq_pos (vacuumMass_pos hlam hv) p).ne']

/-- Total spectral one-loop kink energy correction `Q(ε) = Q_C + Q_0 + ∑_B Q_B`. -/
noncomputable def oneLoopQTotal {ι : Type*} [Fintype ι] (C : ℝ → ℝ) (lam v eps : ℝ)
    (ωB : ι → ℝ) (gB : ι → ℝ → ℝ) : ℝ :=
  oneLoopQC C lam v eps + oneLoopQ0 lam v eps + ∑ b : ι, oneLoopQB lam v (ωB b) (gB b)
theorem oneLoopQTotal_def {ι : Type*} [Fintype ι] (C : ℝ → ℝ) (lam v eps : ℝ)
    (ωB : ι → ℝ) (gB : ι → ℝ → ℝ) : oneLoopQTotal C lam v eps ωB gB =
      oneLoopQC C lam v eps + oneLoopQ0 lam v eps +
        ∑ b : ι, oneLoopQB lam v (ωB b) (gB b) := by rfl

end Papers.arxiv_2609_27178
