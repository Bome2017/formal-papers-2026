module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagat S. Mishra, Edmund J. Copeland, Anne
   M. Green, "Eigenvalue formulation of Stochastic Inflation and application to large
   perturbation generating inflationary features", arXiv:2606.00176 (v3),
   https://arxiv.org/abs/2606.00176. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00176.SpectralFormalism
public import PaperLib.Analysis.Fourier.TrigonometricSeries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Drift-Free Quantum Diffusion and Appendix C Trigonometric Identities

Formalizes Section 4.2 and Appendix C of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):
Appendix C odd-harmonic series (counterexample refuting `eq:Sum_sin_odd_1` at $f = 0$, sharp
convergence `tendsto_sum_sin_odd_one` on $(0, 2)$,
higher-order sums, and the hyperbolic-sine series `tendsto_sum_mul_sin_div_sq_add`), drift-free
eigenvalues and eigenfunctions, completeness, orthonormality, normalization $\mathcal{B}$,
exact/rescaled PDFs, boundary behavior, exponential tail, unit total probability integral,
first moment $\langle \mathcal{N} \rangle = 2\varepsilon f(1 - f/2)$, and shifted
$\delta\mathcal{N}$ PDF.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

/-! ### 1. Appendix C Trigonometric Series Identities (`app:sums`) -/

section AppendixCSums

/-- Counterexample refuting `eq:Sum_sin_odd_1` (`SI_EigenTech_arXiv3.tex`, Appendix C) at $f = 0$:
every finite partial sum vanishes and the infinite sum differs from $\pi / 4$. -/
theorem sum_sin_odd_one_zero_counterexample :
    (∀ N : ℕ, (∑ n ∈ Finset.range N,
      Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * 0) / ((2 * n + 1 : ℕ) : ℝ)) = 0) ∧
    (∑' n : ℕ, Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * 0) /
      ((2 * n + 1 : ℕ) : ℝ)) ≠ Real.pi / 4 := by
  refine ⟨fun N ↦ Fourier.sum_sin_odd_div_pi_half_zero N, ?_⟩
  simp only [mul_zero, Real.sin_zero, zero_div, tsum_zero]
  exact ne_of_lt (div_pos Real.pi_pos (by norm_num))

/-- Sharp convergence of `eq:Sum_sin_odd_1` on $0 < f < 2$. -/
theorem tendsto_sum_sin_odd_one {f : ℝ} (hf0 : 0 < f) (hf2 : f < 2) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ))
      atTop (nhds (Real.pi / 4)) :=
  Fourier.tendsto_sum_sin_odd_div_pi_half hf0 hf2

/-- Inverse-cube odd-harmonic sine sum `eq:Sum_sin_odd_3A` on $[0, 2]$. -/
theorem tsum_sin_odd_cube {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    ∑' n : ℕ, Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3 =
      Real.pi ^ 3 / 16 * f * (1 - f / 2) :=
  (Fourier.hasSum_sin_odd_div_cube hf0 hf2).tsum_eq

/-- Inverse-quartic odd-harmonic cosine sum `eq:Sum_cos_even_4A` on $[0, 2]$. -/
theorem tsum_cos_odd_pow_four {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    ∑' n : ℕ, Real.cos ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 4 =
      Real.pi ^ 4 / 192 * (2 - 3 * f ^ 2 + f ^ 3) :=
  (Fourier.hasSum_cos_odd_div_pow_four hf0 hf2).tsum_eq

/-- Inverse-fifth-power odd-harmonic sine sum `eq:Sum_sin_odd_5A` on $[0, 2]$. -/
theorem tsum_sin_odd_pow_five {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    ∑' n : ℕ, Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 5 =
      Real.pi ^ 5 / 384 * f * (2 - f ^ 2 + f ^ 3 / 4) :=
  (Fourier.hasSum_sin_odd_div_pow_five hf0 hf2).tsum_eq

/-- Trigonometric-hyperbolic series `eq:Sum_sinh` for $b \ne 0$, $0 < x < 2\pi$. -/
theorem tendsto_sum_mul_sin_div_sq_add {b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx0 : 0 < x)
    (hx2pi : x < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 N,
        (m : ℝ) * Real.sin ((m : ℝ) * x) / ((m : ℝ) ^ 2 + b ^ 2))
      atTop (nhds ((Real.pi / 2) * Real.sinh (b * (Real.pi - x)) / Real.sinh (Real.pi * b))) :=
  Fourier.tendsto_sum_mul_sin_div_sq_add hb hx0 hx2pi

end AppendixCSums

/-! ### 2. Drift-Free Eigenvalues, Eigenfunctions, Completeness, and Orthonormality -/

section DriftFreeEigenproblem

/-- Drift-free eigenvalues $\Lambda_n = \bigl[(2n+1)^2 \frac{\pi^2}{8}\bigr]\frac{1}{\varepsilon}$
(`eq:FPE_free_Lambda`). -/
noncomputable def driftFreeLambda (eps : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) / eps

lemma driftFreeLambda_def (eps : ℝ) :
    driftFreeLambda eps = fun n : ℕ ↦ ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) / eps := by
  ext n; rw [driftFreeLambda]

@[simp] lemma driftFreeLambda_apply (eps : ℝ) (n : ℕ) :
    driftFreeLambda eps n = ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) / eps := by
  rw [driftFreeLambda]

/-- Strict positivity of `driftFreeLambda` for $\varepsilon > 0$. -/
theorem driftFreeLambda_pos {eps : ℝ} (heps : 0 < eps) (n : ℕ) : 0 < driftFreeLambda eps n := by
  rw [driftFreeLambda_apply]; positivity

/-- Eigenfunction normalization $A_n = \sqrt{2 / (w_0 \Delta\phi_{\mathrm{well}})}$
(`eq:An_free`). -/
noncomputable def driftFreeAn (w0 deltaPhi : ℝ) : ℝ := Real.sqrt (2 / (w0 * deltaPhi))

lemma driftFreeAn_def (w0 deltaPhi : ℝ) :
    driftFreeAn w0 deltaPhi = Real.sqrt (2 / (w0 * deltaPhi)) := by rw [driftFreeAn]

@[simp] lemma driftFreeAn_apply (w0 deltaPhi : ℝ) :
    driftFreeAn w0 deltaPhi = Real.sqrt (2 / (w0 * deltaPhi)) := by rw [driftFreeAn]

/-- Drift-free eigenfunction $\Psi_n(f) = A_n \sin\bigl[(2n+1)\frac{\pi}{2}f\bigr]$
(`eq:FPE_free_eigen_f_final`). -/
noncomputable def driftFreePsi (w0 deltaPhi : ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  driftFreeAn w0 deltaPhi * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)

lemma driftFreePsi_def (w0 deltaPhi : ℝ) (n : ℕ) :
    driftFreePsi w0 deltaPhi n =
      fun f ↦ driftFreeAn w0 deltaPhi * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) := by
  ext f; rw [driftFreePsi]

@[simp] lemma driftFreePsi_apply (w0 deltaPhi : ℝ) (n : ℕ) (f : ℝ) :
    driftFreePsi w0 deltaPhi n f =
      driftFreeAn w0 deltaPhi * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) := by
  rw [driftFreePsi]

private lemma hasDerivAt_const_mul_id (c f : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x) c f := by
  simpa using (hasDerivAt_id f).const_mul c

private lemma hasDerivAt_driftFreePsi (w0 deltaPhi : ℝ) (n : ℕ) (f : ℝ) :
    HasDerivAt (driftFreePsi w0 deltaPhi n)
      (driftFreeAn w0 deltaPhi * ((2 * n + 1 : ℝ) * (Real.pi / 2)) *
        Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)) f :=
  ((((hasDerivAt_const_mul_id ((2 * n + 1 : ℝ) * (Real.pi / 2)) f).sin).const_mul
    (driftFreeAn w0 deltaPhi)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (driftFreePsi_apply w0 deltaPhi n x).symm)).congr_deriv
      (by ring)

/-- Harmonic-oscillator eigenvalue ODE $\Psi_n''(f) + 2\varepsilon\Lambda_n \Psi_n(f) = 0$
(`eq:FPE_Psi_free_f`). -/
theorem driftFreePsi_ode (w0 deltaPhi : ℝ) {eps : ℝ} (heps : eps ≠ 0) (n : ℕ) (f : ℝ) :
    deriv (deriv (driftFreePsi w0 deltaPhi n)) f +
      2 * eps * driftFreeLambda eps n * driftFreePsi w0 deltaPhi n f = 0 := by
  have hd1 : deriv (driftFreePsi w0 deltaPhi n) = fun x : ℝ ↦
      driftFreeAn w0 deltaPhi * ((2 * n + 1 : ℝ) * (Real.pi / 2)) *
        Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * x) :=
    funext fun x ↦ (hasDerivAt_driftFreePsi w0 deltaPhi n x).deriv
  rw [hd1, (((hasDerivAt_const_mul_id ((2 * n + 1 : ℝ) * (Real.pi / 2)) f).cos).const_mul
    _).deriv, driftFreeLambda_apply, driftFreePsi_apply]
  field_simp [heps]; ring

/-- Mixed boundary conditions $\Psi_n(0) = 0$, $\Psi_n'(1) = 0$ (Section 4.2). -/
theorem driftFreePsi_mixedBC (w0 deltaPhi : ℝ) (n : ℕ) :
    mixedBC 0 1 (driftFreePsi w0 deltaPhi n) := by
  rw [mixedBC_iff, driftFreePsi_apply, mul_zero, Real.sin_zero, mul_zero]
  exact ⟨rfl, by rw [(hasDerivAt_driftFreePsi w0 deltaPhi n 1).deriv,
    Real.cos_eq_zero_iff.mpr ⟨n, by push_cast; ring⟩, mul_zero]⟩

/-- Completeness of the drift-free spectrum (`SI_EigenTech_arXiv3.tex`, Section 4.2): any
nontrivial $C^2$ solution of $\psi'' + 2\varepsilon\Lambda\psi = 0$ with mixed BCs on $[0, 1]$
has $\Lambda > 0$ and $\Lambda = \Lambda_n$ for some $n$. -/
theorem driftFree_eigenvalue_unique {eps lam : ℝ} (heps : 0 < eps) {psi : ℝ → ℝ}
    (hpsi : ContDiff ℝ 2 psi)
    (hode : ∀ f, deriv (deriv psi) f + 2 * eps * lam * psi f = 0)
    (hbc : mixedBC 0 1 psi) (hnontriv : ∃ f ∈ Set.Icc (0 : ℝ) 1, psi f ≠ 0) :
    0 < lam ∧ ∃ n : ℕ, lam = driftFreeLambda eps n := by
  have heig : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      adjointFPEOp (fun _ ↦ 0) (fun _ ↦ 1 / eps) psi x = -lam * psi x := fun x _ ↦ by
    rw [adjointFPEOp_apply, zero_mul, zero_add,
      show deriv (deriv psi) x = -(2 * eps * lam * psi x) by linarith [hode x]]
    field_simp [heps.ne']
  have hlam : 0 < lam := eigenvalue_pos_of_mixedBC continuous_const continuous_const
    (fun _ ↦ div_pos one_pos heps) (zero_lt_one' ℝ) hpsi hbc hnontriv heig
  refine ⟨hlam, ?_⟩
  let k : ℝ := Real.sqrt (2 * eps * lam)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos heps) hlam)
  have hk_sq : k ^ 2 = 2 * eps * lam := Real.sq_sqrt (by positivity)
  let c : ℝ := deriv psi 0 / k
  let u : ℝ → ℝ := fun f ↦ psi f - c * Real.sin (k * f)
  let u' : ℝ → ℝ := fun f ↦ deriv psi f - deriv psi 0 * Real.cos (k * f)
  have hE_at : ∀ f, HasDerivAt (fun f ↦ u' f ^ 2 + k ^ 2 * u f ^ 2) 0 f := fun f ↦ by
    have hs : HasDerivAt (fun x : ℝ ↦ c * Real.sin (k * x))
        (deriv psi 0 * Real.cos (k * f)) f :=
      ((hasDerivAt_const_mul_id k f).sin.const_mul c).congr_deriv
        (by dsimp [c]; field_simp [hk_pos.ne'])
    have hc_at : HasDerivAt (fun x : ℝ ↦ deriv psi 0 * Real.cos (k * x))
        (-(k ^ 2 * (c * Real.sin (k * f)))) f :=
      ((hasDerivAt_const_mul_id k f).cos.const_mul (deriv psi 0)).congr_deriv
        (by dsimp [c]; field_simp [hk_pos.ne'])
    have hu : HasDerivAt u (u' f) f := (hpsi.differentiable two_ne_zero f).hasDerivAt.sub hs
    have hu' : HasDerivAt u' (deriv (deriv psi) f + k ^ 2 * (c * Real.sin (k * f))) f :=
      ((((contDiff_succ_iff_deriv.mp hpsi).2.2).differentiable one_ne_zero f).hasDerivAt.sub
        hc_at).congr_deriv (by ring)
    refine ((hu'.pow 2).add ((hu.pow 2).const_mul (k ^ 2))).congr_deriv ?_
    have hode_k : deriv (deriv psi) f + k ^ 2 * psi f = 0 := by rw [hk_sq]; exact hode f
    dsimp [u] at *; linear_combination 2 * u' f * hode_k
  have hE0 : u' 0 ^ 2 + k ^ 2 * u 0 ^ 2 = 0 := by
    have hbc0 : psi 0 = 0 := (mixedBC_iff 0 1 psi).mp hbc |>.1
    dsimp [u, u']; rw [hbc0, mul_zero, Real.sin_zero, Real.cos_zero]; ring
  have hpsi_eq : ∀ f, psi f = c * Real.sin (k * f) := fun f ↦ by
    have hEf := is_const_of_deriv_eq_zero (fun x ↦ (hE_at x).differentiableAt)
      (fun x ↦ (hE_at x).deriv) f 0
    rw [hE0] at hEf
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u' f), sq_pos_of_pos hk_pos]))
  have hd0_ne : deriv psi 0 ≠ 0 := fun hd0 ↦ by
    obtain ⟨f0, _, hf0⟩ := hnontriv; exact hf0 (by rw [hpsi_eq f0]; simp [c, hd0])
  have hcos_zero : Real.cos k = 0 := by
    have hd1 := ((hasDerivAt_const_mul_id k 1).sin.const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall hpsi_eq)
    have hbc1 : deriv psi 1 = 0 := (mixedBC_iff 0 1 psi).mp hbc |>.2
    rw [hd1.deriv, show c * (Real.cos (k * 1) * k) = deriv psi 0 * Real.cos k by
      dsimp [c]; field_simp [hk_pos.ne']] at hbc1
    exact (mul_eq_zero.mp hbc1).resolve_left hd0_ne
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos_zero
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    have hle : (2 * (m : ℝ) + 1) ≤ -1 := by exact_mod_cast (by omega : 2 * m + 1 ≤ -1)
    nlinarith [Real.pi_pos, hk_pos]
  refine ⟨m.toNat, ?_⟩
  have hm_nat : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  have hsq : 2 * eps * lam = ((2 * (m.toNat : ℝ) + 1) * Real.pi / 2) ^ 2 := by
    rw [← hk_sq, hm, hm_nat]
  rw [driftFreeLambda_apply]; field_simp [heps.ne']; linarith

private lemma integral_cos_mul_zero_one {c : ℝ} (hc : c ≠ 0) (hsin : Real.sin c = 0) :
    ∫ f in (0 : ℝ)..1, Real.cos (c * f) = 0 := by
  have hd : ∀ f ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin (c * x) / c) (Real.cos (c * f)) f := fun f _ ↦
    (((hasDerivAt_const_mul_id c f).sin).div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const_mul c)).intervalIntegrable 0 1),
    mul_one, mul_zero, Real.sin_zero, hsin, zero_div, sub_self]

/-- Dimensionless Sturm–Liouville orthonormality (`eq:Psi_n_othonormal_f`). -/
theorem driftFreePsi_orthonormal {w0 deltaPhi : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (n m : ℕ) :
    slInnerProduct (fun _ ↦ w0) (driftFreePsi w0 deltaPhi n) (driftFreePsi w0 deltaPhi m) 0 1 =
      (if n = m then (1 : ℝ) else 0) / deltaPhi := by
  let a : ℝ := (2 * n + 1 : ℝ) * (Real.pi / 2)
  let b : ℝ := (2 * m + 1 : ℝ) * (Real.pi / 2)
  have hprod : ∀ f : ℝ, driftFreePsi w0 deltaPhi n f * driftFreePsi w0 deltaPhi m f * w0 =
      (1 / deltaPhi) * (Real.cos ((a - b) * f) - Real.cos ((a + b) * f)) := fun f ↦ by
    rw [driftFreePsi_apply, driftFreePsi_apply, driftFreeAn_apply]
    have hsq := Real.sq_sqrt (div_nonneg zero_le_two (mul_pos hw0 hdelta).le)
    have hsin : Real.sin (a * f) * Real.sin (b * f) =
        (Real.cos ((a - b) * f) - Real.cos ((a + b) * f)) / 2 := by
      have := Real.two_mul_sin_mul_sin (a * f) (b * f)
      rw [show (a - b) * f = a * f - b * f by ring, show (a + b) * f = a * f + b * f by ring]
      linarith
    rw [show Real.sqrt (2 / (w0 * deltaPhi)) * Real.sin (a * f) *
        (Real.sqrt (2 / (w0 * deltaPhi)) * Real.sin (b * f)) * w0 =
      (Real.sqrt (2 / (w0 * deltaPhi)) ^ 2 * w0) * (Real.sin (a * f) * Real.sin (b * f)) by ring,
      hsq, hsin]; field_simp [hw0.ne', hdelta.ne']
  have hint : ∀ c : ℝ, IntervalIntegrable (fun f : ℝ ↦ Real.cos (c * f)) volume 0 1 := fun c ↦
    (Real.continuous_cos.comp (continuous_const_mul c)).intervalIntegrable 0 1
  rw [slInnerProduct_apply, show (∫ f in (0 : ℝ)..1,
      driftFreePsi w0 deltaPhi n f * driftFreePsi w0 deltaPhi m f * w0) =
      (1 / deltaPhi) * ((∫ f in (0 : ℝ)..1, Real.cos ((a - b) * f)) -
        ∫ f in (0 : ℝ)..1, Real.cos ((a + b) * f)) by
    rw [← intervalIntegral.integral_sub (hint _) (hint _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun f _ ↦ hprod f]
  have hab : a + b = ((n + m + 1 : ℕ) : ℝ) * Real.pi := by dsimp [a, b]; push_cast; ring
  have hsum0 : ∫ f in (0 : ℝ)..1, Real.cos ((a + b) * f) = 0 :=
    integral_cos_mul_zero_one (by rw [hab]; positivity) (by rw [hab, Real.sin_nat_mul_pi])
  rw [hsum0, sub_zero]
  by_cases hnm : n = m
  · subst hnm; dsimp [a, b]; simp [one_div]
  · have hab_diff : a - b = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi := by
      dsimp [a, b]; push_cast; ring
    have hne : a - b ≠ 0 := by
      rw [hab_diff]; exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    simp [hnm, integral_cos_mul_zero_one hne (by rw [hab_diff, Real.sin_int_mul_pi])]

end DriftFreeEigenproblem

/-! ### 3. Normalization, Exact & Rescaled PDFs, Tail, Total Integral, and Moments -/

section DriftFreePDFAndMoments

/-- Derivative-product factor $\Psi_n'(0)\Psi_n(f)$ (`eq:free_psi_der_mult`). -/
theorem driftFreePsi_deriv_mul {w0 deltaPhi : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (n : ℕ) (f : ℝ) :
    deriv (driftFreePsi w0 deltaPhi n) 0 * driftFreePsi w0 deltaPhi n f =
      (2 / (w0 * deltaPhi)) * ((2 * n + 1 : ℝ) * (Real.pi / 2)) *
        Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) := by
  rw [(hasDerivAt_driftFreePsi w0 deltaPhi n 0).deriv, driftFreePsi_apply, driftFreeAn_apply,
    mul_zero, Real.cos_zero, mul_one,
    show Real.sqrt (2 / (w0 * deltaPhi)) * ((2 * n + 1 : ℝ) * (Real.pi / 2)) *
        (Real.sqrt (2 / (w0 * deltaPhi)) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)) =
      Real.sqrt (2 / (w0 * deltaPhi)) ^ 2 * ((2 * n + 1 : ℝ) * (Real.pi / 2)) *
        Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) by ring,
    Real.sq_sqrt (div_nonneg zero_le_two (mul_pos hw0 hdelta).le)]

/-- Conditional partial-sum computation for $\mathcal{B}$ (`B-drift-free`, `eq:B_free_final`). -/
theorem driftFreeNormB_of_boundary_sum {w0 deltaPhi eps : ℝ} (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (heps : 0 < eps) {f : ℝ} (hf : f ∈ Set.Ioo (0 : ℝ) 2) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        (deriv (fun u ↦ w0 * driftFreePsi w0 deltaPhi m u) 0 / driftFreeLambda eps m) *
          driftFreePsi w0 deltaPhi m f)
      atTop (nhds (2 * eps / deltaPhi)) ∧
    (∀ B : ℝ,
      Tendsto (fun N : ℕ ↦ (B / deltaPhi) * ∑ m ∈ Finset.range N,
          (deriv (fun u ↦ w0 * driftFreePsi w0 deltaPhi m u) 0 / driftFreeLambda eps m) *
            driftFreePsi w0 deltaPhi m f)
        atTop (nhds 1) →
      B = deltaPhi ^ 2 / (2 * eps) ∧ (w0 / deltaPhi) * B = w0 * deltaPhi / (2 * eps)) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (deriv (fun u ↦ w0 * driftFreePsi w0 deltaPhi m u) 0 / driftFreeLambda eps m) *
        driftFreePsi w0 deltaPhi m f)
      atTop (nhds (2 * eps / deltaPhi)) := by
    have hlim := (tendsto_sum_sin_odd_one hf.1 hf.2).const_mul (8 * eps / (deltaPhi * Real.pi))
    rw [show (8 * eps / (deltaPhi * Real.pi)) * (Real.pi / 4) = 2 * eps / deltaPhi by
      field_simp [hdelta.ne', Real.pi_ne_zero]; ring] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [deriv_const_mul_field w0, show (w0 * deriv (driftFreePsi w0 deltaPhi m) 0 /
        driftFreeLambda eps m) * driftFreePsi w0 deltaPhi m f =
      (w0 / driftFreeLambda eps m) *
        (deriv (driftFreePsi w0 deltaPhi m) 0 * driftFreePsi w0 deltaPhi m f) by ring,
      driftFreePsi_deriv_mul hw0 hdelta m f, driftFreeLambda_apply]
    push_cast; field_simp [hw0.ne', hdelta.ne', heps.ne', Real.pi_ne_zero,
      (by positivity : (2 * (m : ℝ) + 1) ≠ 0)]
  refine ⟨hsum, fun B hnorm ↦ ?_⟩
  have huniq : (B / deltaPhi) * (2 * eps / deltaPhi) = 1 :=
    tendsto_nhds_unique (hsum.const_mul (B / deltaPhi)) hnorm
  have hB : B = deltaPhi ^ 2 / (2 * eps) := by
    field_simp [hdelta.ne', heps.ne'] at huniq ⊢; linarith
  exact ⟨hB, by rw [hB]; field_simp [hdelta.ne', heps.ne']⟩

/-- Exact drift-free first-passage PDF $P(\mathcal{N}; f)$ (`eq:FPE_free_PDF_final`). -/
noncomputable def driftFreePDF (eps N f : ℝ) : ℝ :=
  (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
    (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
      Real.exp (-driftFreeLambda eps n * N)

lemma driftFreePDF_def (eps : ℝ) :
    driftFreePDF eps = fun N f ↦ (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
      (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-driftFreeLambda eps n * N) := by ext N f; rw [driftFreePDF]

@[simp] lemma driftFreePDF_apply (eps N f : ℝ) :
    driftFreePDF eps N f = (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
      (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-driftFreeLambda eps n * N) := by rw [driftFreePDF]

/-- Rescaled drift-free PDF $\varepsilon P(\mathcal{N}; f)$ (`eq:FPE_free_PDF_rescale`). -/
noncomputable def driftFreeRescaledPDF (x f : ℝ) : ℝ :=
  (Real.pi / 2) * ∑' n : ℕ,
    (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
      Real.exp (-((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * x)

lemma driftFreeRescaledPDF_def :
    driftFreeRescaledPDF = fun x f ↦ (Real.pi / 2) * ∑' n : ℕ,
      (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * x) := by
  ext x f; rw [driftFreeRescaledPDF]

@[simp] lemma driftFreeRescaledPDF_apply (x f : ℝ) :
    driftFreeRescaledPDF x f = (Real.pi / 2) * ∑' n : ℕ,
      (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * x) := by
  rw [driftFreeRescaledPDF]

/-- Rescaling identity $\varepsilon P(\mathcal{N}; f) = P_{\mathrm{rescaled}}(\mathcal{N} /
\varepsilon; f)$ (`eq:FPE_free_PDF_rescale`). -/
theorem driftFreePDF_eq_rescaled {eps : ℝ} (heps : eps ≠ 0) (N f : ℝ) :
    eps * driftFreePDF eps N f = driftFreeRescaledPDF (N / eps) f := by
  rw [driftFreePDF_apply, driftFreeRescaledPDF_apply, ← mul_assoc,
    show eps * ((1 / eps) * (Real.pi / 2)) = Real.pi / 2 by field_simp [heps]]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [driftFreeLambda_apply]; congr 2; ring

/-- Agreement with `spectralPDF` for $\mathcal{B} = \Delta\phi_{\mathrm{well}}^2/(2\varepsilon)$
(`eq:FPE_free_PDF_final`). -/
theorem driftFreePDF_eq_spectralPDF {eps w0 deltaPhi : ℝ} (heps : 0 < eps) (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (N f : ℝ) :
    let B := deltaPhi ^ 2 / (2 * eps)
    driftFreePDF eps N f =
      spectralPDF (fun n ↦ (B / deltaPhi) * deriv (fun u ↦ w0 * driftFreePsi w0 deltaPhi n u) 0)
        (driftFreePsi w0 deltaPhi) (driftFreeLambda eps) N f := by
  intro B
  rw [driftFreePDF_apply, spectralPDF_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [deriv_const_mul_field w0,
    show (B / deltaPhi) * (w0 * deriv (driftFreePsi w0 deltaPhi n) 0) *
        driftFreePsi w0 deltaPhi n f * Real.exp (-driftFreeLambda eps n * N) =
      (B / deltaPhi * w0) *
        (deriv (driftFreePsi w0 deltaPhi n) 0 * driftFreePsi w0 deltaPhi n f) *
        Real.exp (-driftFreeLambda eps n * N) by ring,
    driftFreePsi_deriv_mul hw0 hdelta n f]
  dsimp [B]; field_simp [heps.ne', hw0.ne', hdelta.ne']

private lemma summable_odd_pow_mul_exp (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (2 * n + 1 : ℝ) ^ p * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2)) := by
  let m : ℕ := p + 1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos p)
  have hbase : Summable (fun n : ℕ ↦ (m / c) ^ m * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hbase
  let x : ℝ := c * (2 * n + 1 : ℝ) ^ 2
  have hexp_ge : (x / m) ^ m ≤ Real.exp x :=
    (pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) m).trans_eq
      (by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne'])
  have hexp_le : Real.exp (-x) ≤ (m / x) ^ m := by
    rw [Real.exp_neg, show ((m : ℝ) / x) ^ m = ((x / m) ^ m)⁻¹ by rw [← inv_pow, inv_div]]
    exact inv_anti₀ (by positivity) hexp_ge
  have hodd1 : (1 : ℝ) ≤ (2 * n + 1 : ℝ) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * n + 1 : ℝ) ^ (p + 2) :=
    (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2).trans
      (pow_le_pow_right₀ hodd1 (Nat.le_add_left 2 p))
  have hmul_le : (2 * n + 1 : ℝ) ^ p * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2) ≤
      (m / c) ^ m * (1 / (2 * n + 1 : ℝ) ^ (p + 2)) := by
    rw [show -c * (2 * n + 1 : ℝ) ^ 2 = -x by dsimp [x]; ring]
    refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
    rw [show (m : ℝ) / x = ((m : ℝ) / c) / (2 * n + 1 : ℝ) ^ 2 by dsimp [x]; rw [div_div],
      div_pow, ← pow_mul, show 2 * m = p + (p + 2) by dsimp [m]; omega]
    rw [pow_add (2 * n + 1 : ℝ) p (p + 2)]
    have hne : (2 * n + 1 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hne]
  exact hmul_le.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow_le)
    (by positivity))

private lemma summable_odd_sin_exp {c : ℝ} (hc : 0 < c) (f : ℝ) :
    Summable (fun n : ℕ ↦ (2 * n + 1 : ℝ) *
      Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-c * (2 * n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_odd_pow_mul_exp 1 hc) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1), abs_of_pos (Real.exp_pos _), pow_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_one _) (by positivity)) (Real.exp_pos _).le).trans_eq (by ring)

/-- Absorbing boundary condition at $f = 0$: $P(\mathcal{N}; 0) = 0$ (Section 4.2). -/
theorem driftFreePDF_zero_right (eps N : ℝ) : driftFreePDF eps N 0 = 0 := by
  simp [driftFreePDF_apply]

/-- Reflecting boundary condition at $f = 1$: $\partial_f P(\mathcal{N}; 1) = 0$ for
$\varepsilon > 0$ and $\mathcal{N} > 0$ (`fig:PDF_SR_fQwell`). -/
theorem driftFreePDF_deriv_one {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) :
    deriv (driftFreePDF eps N) 1 = 0 := by
  let c : ℝ := (Real.pi ^ 2 / 8) * (N / eps)
  have hc : 0 < c := by positivity
  let g : ℕ → ℝ → ℝ := fun n f ↦ (2 * n + 1 : ℝ) *
    Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) * Real.exp (-driftFreeLambda eps n * N)
  let g' : ℕ → ℝ → ℝ := fun n f ↦ (2 * n + 1 : ℝ) ^ 2 * (Real.pi / 2) *
    Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) * Real.exp (-driftFreeLambda eps n * N)
  have hexp_eq : ∀ n : ℕ, -driftFreeLambda eps n * N = -c * (2 * n + 1 : ℝ) ^ 2 := fun n ↦ by
    rw [driftFreeLambda_apply]; dsimp [c]; ring
  have hg_deriv : ∀ n : ℕ, ∀ f ∈ (Set.univ : Set ℝ), HasDerivAt (g n) (g' n f) f :=
    fun n f _ ↦
      ((((hasDerivAt_const_mul_id ((2 * n + 1 : ℝ) * (Real.pi / 2)) f).sin).const_mul
        (2 * n + 1 : ℝ)).mul_const (Real.exp (-driftFreeLambda eps n * N))).congr_deriv
        (by dsimp [g']; ring)
  have hg'_bdd : ∀ n : ℕ, ∀ f ∈ (Set.univ : Set ℝ), ‖g' n f‖ ≤
      (Real.pi / 2) * ((2 * n + 1 : ℝ) ^ 2 * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2)) :=
    fun n f _ ↦ by
      rw [Real.norm_eq_abs]; dsimp [g']
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos Real.pi_div_two_pos, abs_of_pos (Real.exp_pos _), hexp_eq n]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (by positivity)) (Real.exp_pos _).le).trans_eq (by ring)
  have hg0 : Summable (fun n ↦ g n 1) :=
    (summable_odd_sin_exp hc 1).congr fun n ↦ by dsimp [g]; rw [hexp_eq n]
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected
    ((summable_odd_pow_mul_exp 2 hc).mul_left (Real.pi / 2)) isOpen_univ isPreconnected_univ
    hg_deriv hg'_bdd (Set.mem_univ 1) hg0 (Set.mem_univ 1)
  have hpdf_deriv := (hsum_deriv.const_mul ((1 / eps) * (Real.pi / 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun f ↦ (driftFreePDF_apply eps N f).symm)
  have hg'1 : ∀ n : ℕ, g' n 1 = 0 := fun n ↦ by
    dsimp [g']; rw [Real.cos_eq_zero_iff.mpr ⟨n, by push_cast; ring⟩, mul_zero, zero_mul]
  simp_rw [hg'1, tsum_zero, mul_zero] at hpdf_deriv
  exact hpdf_deriv.deriv

/-- Exponential tail of the drift-free PDF (`eq:PDF_free_tail`). -/
noncomputable def driftFreeTailPDF (eps N f : ℝ) : ℝ :=
  (Real.pi / (2 * eps)) * Real.sin (Real.pi / 2 * f) *
    Real.exp (-(Real.pi ^ 2 / 8) * (N / eps))

lemma driftFreeTailPDF_def (eps : ℝ) :
    driftFreeTailPDF eps = fun N f ↦ (Real.pi / (2 * eps)) * Real.sin (Real.pi / 2 * f) *
      Real.exp (-(Real.pi ^ 2 / 8) * (N / eps)) := by ext N f; rw [driftFreeTailPDF]

@[simp] lemma driftFreeTailPDF_apply (eps N f : ℝ) :
    driftFreeTailPDF eps N f = (Real.pi / (2 * eps)) * Real.sin (Real.pi / 2 * f) *
      Real.exp (-(Real.pi ^ 2 / 8) * (N / eps)) := by rw [driftFreeTailPDF]

/-- Asymptotic tail dominance (`SI_EigenTech_arXiv3.tex`, Section 4.2): as $\mathcal{N} \to \infty$
(for $\varepsilon > 0$), $(P(\mathcal{N}; f) - P_{\mathrm{Tail}}(\mathcal{N}; f))
e^{\frac{\pi^2}{8}\frac{\mathcal{N}}{\varepsilon}} \to 0$. -/
theorem driftFreePDF_tail_asymptotic {eps : ℝ} (heps : 0 < eps) (f : ℝ) :
    Tendsto (fun N : ℝ ↦
        (driftFreePDF eps N f - driftFreeTailPDF eps N f) *
          Real.exp ((Real.pi ^ 2 / 8) * (N / eps)))
      atTop (nhds 0) := by
  let c0 : ℝ := Real.pi ^ 2 / (32 * eps)
  have hc0 : 0 < c0 := by positivity
  let bound : ℕ → ℝ := fun k ↦
    (2 * (k + 1 : ℕ) + 1 : ℝ) * Real.exp (-c0 * (2 * (k + 1 : ℕ) + 1 : ℝ) ^ 2)
  have hbound_sum : Summable bound :=
    ((summable_odd_pow_mul_exp 1 hc0).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [bound]
  let C : ℝ := (1 / eps) * (Real.pi / 2) * ∑' k : ℕ, bound k
  have hlim_zero : Tendsto (fun N : ℝ ↦ C * Real.exp (-(Real.pi ^ 2 / 2) * (N / eps)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      ((tendsto_id.atTop_div_const heps).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity)))).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  let cN : ℝ := (Real.pi ^ 2 / 8) * (N / eps)
  have hcN : 0 < cN := by positivity
  let term : ℕ → ℝ := fun n ↦ (2 * n + 1 : ℝ) *
    Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) * Real.exp (-driftFreeLambda eps n * N)
  have hterm_sum : Summable term := (summable_odd_sin_exp hcN f).congr fun n ↦ by
    dsimp [term, cN]; rw [driftFreeLambda_apply]; ring_nf
  have hterm0 : (1 / eps) * (Real.pi / 2) * term 0 = driftFreeTailPDF eps N f := by
    dsimp [term]; rw [driftFreeTailPDF_apply, driftFreeLambda_apply]; norm_num; ring_nf
  have hdiff_eq : (driftFreePDF eps N f - driftFreeTailPDF eps N f) *
      Real.exp ((Real.pi ^ 2 / 8) * (N / eps)) =
      (1 / eps) * (Real.pi / 2) *
        ∑' k : ℕ, term (k + 1) * Real.exp ((Real.pi ^ 2 / 8) * (N / eps)) := by
    rw [driftFreePDF_apply]
    change ((1 / eps) * (Real.pi / 2) * ∑' n : ℕ, term n - driftFreeTailPDF eps N f) * _ = _
    rw [hterm_sum.tsum_eq_zero_add, mul_add, hterm0, add_sub_cancel_left, mul_assoc,
      ← tsum_mul_right]
  have hk_le : ∀ k : ℕ,
      ‖term (k + 1) * Real.exp ((Real.pi ^ 2 / 8) * (N / eps))‖ ≤
        Real.exp (-(Real.pi ^ 2 / 2) * (N / eps)) * bound k := fun k ↦ by
    let k' : ℝ := (2 * (k + 1 : ℕ) + 1 : ℝ)
    rw [Real.norm_eq_abs]; dsimp [term, bound]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k'),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), driftFreeLambda_apply,
      mul_assoc (_ * _), ← Real.exp_add]
    have hexp_le : -((k' ^ 2 * Real.pi ^ 2 / 8) / eps) * N + (Real.pi ^ 2 / 8) * (N / eps) ≤
        -(Real.pi ^ 2 / 2) * (N / eps) + (-c0 * k' ^ 2) := by
      have hsq9 : (9 : ℝ) ≤ k' ^ 2 := by
        have : (3 : ℝ) ≤ k' := by dsimp [k']; push_cast; linarith
        nlinarith
      have hc0_le : c0 * k' ^ 2 ≤ (k' ^ 2 / 4) * ((Real.pi ^ 2 / 8) * (N / eps)) := by
        rw [show c0 * k' ^ 2 = (k' ^ 2 / 4) * ((Real.pi ^ 2 / 8) * (1 / eps)) by
          dsimp [c0]; ring]
        gcongr
      have hmain := mul_le_mul_of_nonneg_right (show (4 : ℝ) + k' ^ 2 / 4 ≤ k' ^ 2 - 1 by linarith)
        (by positivity : 0 ≤ (Real.pi ^ 2 / 8) * (N / eps))
      have hL : -((k' ^ 2 * Real.pi ^ 2 / 8) / eps) * N + (Real.pi ^ 2 / 8) * (N / eps) =
          -((k' ^ 2 - 1) * ((Real.pi ^ 2 / 8) * (N / eps))) := by ring
      have hR : -(Real.pi ^ 2 / 2) * (N / eps) + (-c0 * k' ^ 2) =
          -(4 * ((Real.pi ^ 2 / 8) * (N / eps)) + c0 * k' ^ 2) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans'
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (by positivity)) (Real.exp_pos _).le) |>.trans_eq (by rw [Real.exp_add]; ring)
  have htsum_norm : ‖∑' k : ℕ, term (k + 1) * Real.exp ((Real.pi ^ 2 / 8) * (N / eps))‖ ≤
      Real.exp (-(Real.pi ^ 2 / 2) * (N / eps)) * ∑' k : ℕ, bound k := by
    have hs := (Summable.of_norm_bounded (hbound_sum.mul_left _) hk_le).norm
    refine (norm_tsum_le_tsum_norm hs).trans ?_; rw [← tsum_mul_left]
    exact hs.tsum_le_tsum hk_le (hbound_sum.mul_left _)
  rw [hdiff_eq, norm_mul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / eps) * (Real.pi / 2))]
  exact (mul_le_mul_of_nonneg_left htsum_norm (by positivity)).trans_eq (by dsimp [C]; ring)

private lemma sqrt_odd_of_sq_odd {k : ℕ} (hmod : k % 2 = 1) (hsq : Nat.sqrt k * Nat.sqrt k = k) :
    Nat.sqrt k % 2 = 1 ∧ 2 * ((Nat.sqrt k - 1) / 2) + 1 = Nat.sqrt k := by
  have hs_odd : Nat.sqrt k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (Nat.sqrt k) with h0 | h1
    · have : k % 2 = 0 := by rw [← hsq, Nat.mul_mod, h0]
      omega
    · exact h1
  exact ⟨hs_odd, by omega⟩

/-- Unit total first-passage probability integral (`SI_EigenTech_arXiv3.tex`, Section 4.2):
for $\varepsilon > 0$ and $f \in (0, 2)$,
$\lim_{a \to 0^+} \int_a^\infty P(\mathcal{N}; f)\,\mathrm{d}\mathcal{N} = 1$. -/
theorem driftFreePDF_total_integral_tendsto {eps f : ℝ} (heps : 0 < eps) (hf0 : 0 < f)
    (hf2 : f < 2) :
    Tendsto (fun a : ℝ ↦ ∫ N in Set.Ioi a, driftFreePDF eps N f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let c : ℝ := Real.pi ^ 2 / (8 * eps)
  have hc : 0 < c := by positivity
  let term : ℕ → ℝ := fun n ↦
    Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ)
  let coeff : ℕ → ℝ := fun k ↦
    if k % 2 = 1 ∧ Nat.sqrt k * Nat.sqrt k = k then term ((Nat.sqrt k - 1) / 2) else 0
  have hsq_prop : ∀ n : ℕ, ((2 * n + 1) ^ 2) % 2 = 1 ∧ Nat.sqrt ((2 * n + 1) ^ 2) = 2 * n + 1 :=
    fun n ↦ ⟨by rw [sq, show (2 * n + 1) * (2 * n + 1) = 2 * (2 * n * n + 2 * n) + 1 by ring]
                omega, by rw [sq, Nat.sqrt_eq]⟩
  have hcoeff_sq : ∀ n : ℕ, coeff ((2 * n + 1) ^ 2) = term n := fun n ↦ by
    obtain ⟨hmod, hsqrt⟩ := hsq_prop n
    dsimp [coeff]; split_ifs with h
    · rw [hsqrt, show (2 * n + 1 - 1) / 2 = n by omega]
    · exact False.elim (h ⟨hmod, by rw [hsqrt, sq]⟩)
  have hcoeff_partial : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.range M, coeff k =
        ∑ n ∈ Finset.range ((Nat.sqrt (M - 1) + 1) / 2), term n := fun M hM ↦ by
    let P : ℕ → Prop := fun k ↦ k % 2 = 1 ∧ Nat.sqrt k * Nat.sqrt k = k
    rw [show (∑ k ∈ Finset.range M, coeff k) =
        ∑ k ∈ (Finset.range M).filter P, term ((Nat.sqrt k - 1) / 2) from
      (Finset.sum_filter P _).symm]
    refine (Finset.sum_nbij' (fun n ↦ (2 * n + 1) ^ 2) (fun k ↦ (Nat.sqrt k - 1) / 2)
      (fun n hn ↦ ?_) (fun k hk ↦ ?_) (fun n _ ↦ ?_) (fun k hk ↦ ?_) (fun n _ ↦ ?_)).symm
    · rw [Finset.mem_range] at hn
      have hsq_le : (2 * n + 1) * (2 * n + 1) ≤ M - 1 := Nat.le_sqrt.mp (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [sq]; omega),
        (hsq_prop n).1, by rw [(hsq_prop n).2, sq]⟩
    · obtain ⟨hkM, hk_mod, hk_sq⟩ := Finset.mem_filter.mp hk
      have hs_le := Nat.le_sqrt.mpr (show Nat.sqrt k * Nat.sqrt k ≤ M - 1 by
        have := Finset.mem_range.mp hkM; rw [hk_sq]; omega)
      have := (sqrt_odd_of_sq_odd hk_mod hk_sq).1
      rw [Finset.mem_range]; omega
    · rw [(hsq_prop n).2]; omega
    · obtain ⟨_, hk_mod, hk_sq⟩ := Finset.mem_filter.mp hk
      rw [(sqrt_odd_of_sq_odd hk_mod hk_sq).2, sq, hk_sq]
    · rw [(hsq_prop n).2, show (2 * n + 1 - 1) / 2 = n by omega]
  have hN_atTop : Tendsto (fun M : ℕ ↦ (Nat.sqrt (M - 1) + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨(2 * B + 1) ^ 2 + 1, fun M hM ↦ by
      have hsq : 2 * B + 1 ≤ Nat.sqrt (M - 1) := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      omega⟩
  have hpartial_tend : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, coeff k)
      atTop (nhds (Real.pi / 4)) := by
    refine ((tendsto_sum_sin_odd_one hf0 hf2).comp hN_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM; exact (hcoeff_partial M hM).symm
  have hr_tend : Tendsto (fun a : ℝ ↦ Real.exp (-c * a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ Real.exp (-c * a)) 0 := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_zero, Real.exp_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun a ha ↦ by
        rw [mem_Iio, Real.exp_lt_one_iff, neg_mul]; exact neg_neg_iff_pos.mpr (mul_pos hc ha))
  have hlim_exp := ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt hpartial_tend).comp
    hr_tend).const_mul (4 / Real.pi)
  rw [show (4 / Real.pi) * (Real.pi / 4) = 1 by field_simp [Real.pi_ne_zero]] at hlim_exp
  refine hlim_exp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mem_Ioi] at ha; dsimp only [Function.comp_def]
  have hr_eq : ∀ n : ℕ, Real.exp (-driftFreeLambda eps n * a) =
      Real.exp (-c * a) ^ ((2 * n + 1) ^ 2) := fun n ↦ by
    rw [driftFreeLambda_apply, ← Real.exp_nat_mul]; congr 1; dsimp [c]; push_cast; ring
  have hint_tsum : (∫ N in Set.Ioi a, driftFreePDF eps N f) =
      (4 / Real.pi) * ∑' n : ℕ, term n * Real.exp (-c * a) ^ ((2 * n + 1) ^ 2) := by
    let A : ℕ → ℝ := fun n ↦ (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)
    let g : ℕ → ℝ → ℝ := fun n N ↦ A n * Real.exp (-driftFreeLambda eps n * N)
    have hLHS : (∫ N in Set.Ioi a, driftFreePDF eps N f) =
        (1 / eps) * (Real.pi / 2) * ∫ N in Set.Ioi a, ∑' n : ℕ, g n N := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun N _ ↦ driftFreePDF_apply eps N f
    have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi a)) := fun n ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const_mul (-driftFreeLambda eps n)))).aestronglyMeasurable
    have hlam_eq : ∀ n : ℕ, driftFreeLambda eps n = c * (2 * n + 1 : ℝ) ^ 2 := fun n ↦ by
      rw [driftFreeLambda_apply]; dsimp [c]; ring
    have hint_exp_lam : ∀ n : ℕ, ∫ N in Set.Ioi a, Real.exp (-driftFreeLambda eps n * N) =
        Real.exp (-driftFreeLambda eps n * a) / driftFreeLambda eps n := fun n ↦ by
      have hlam_pos := driftFreeLambda_pos heps n
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) a]; field_simp [hlam_pos.ne']
    have hg_ne_top : (∑' n : ℕ, ∫⁻ N in Set.Ioi a, ‖g n N‖ₑ) ≠ ⊤ := by
      let ub : ℕ → ℝ := fun n ↦ (1 / c) * Real.exp (-(c * a) * (2 * n + 1 : ℝ) ^ 2)
      have hle : ∀ n : ℕ, ∫⁻ N in Set.Ioi a, ‖g n N‖ₑ ≤ ENNReal.ofReal (ub n) := fun n ↦ by
        have hint_n : Integrable (g n) (volume.restrict (Set.Ioi a)) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (driftFreeLambda_pos heps n))
            a).integrable.const_mul (A n)
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint_n]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : ∫ N in Set.Ioi a, ‖g n N‖ =
            |A n| * (Real.exp (-driftFreeLambda eps n * a) / driftFreeLambda eps n) := by
          rw [← hint_exp_lam n, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun N _ ↦ ?_
          rw [Real.norm_eq_abs]; dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hA : |A n| ≤ (2 * n + 1 : ℝ) := by
          dsimp [A]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        have hodd1 : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        rw [hnorm, hlam_eq n, show -(c * (2 * n + 1 : ℝ) ^ 2) * a =
          -(c * a) * (2 * n + 1 : ℝ) ^ 2 by ring]
        calc |A n| * (Real.exp (-(c * a) * (2 * n + 1 : ℝ) ^ 2) / (c * (2 * n + 1 : ℝ) ^ 2))
            ≤ (2 * n + 1 : ℝ) *
                (Real.exp (-(c * a) * (2 * n + 1 : ℝ) ^ 2) / (c * (2 * n + 1 : ℝ) ^ 2)) := by
              gcongr
          _ = (1 / (c * (2 * n + 1 : ℝ))) * Real.exp (-(c * a) * (2 * n + 1 : ℝ) ^ 2) := by
              field_simp [hc.ne', (by positivity : (2 * n + 1 : ℝ) ≠ 0)]
          _ ≤ ub n := by dsimp [ub]; gcongr; exact le_mul_of_one_le_right hc.le hodd1
      have hsumm : Summable ub := by
        simpa only [pow_zero, one_mul] using
          (summable_odd_pow_mul_exp 0 (mul_pos hc ha)).mul_left (1 / c)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    rw [hLHS, MeasureTheory.integral_tsum hg_meas hg_ne_top, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hint_n : ∫ N in Set.Ioi a, g n N =
        A n * (Real.exp (-driftFreeLambda eps n * a) / driftFreeLambda eps n) := by
      dsimp [g]; rw [integral_const_mul, hint_exp_lam n]
    rw [hint_n, hr_eq n]; dsimp [A, term]; rw [driftFreeLambda_apply]; push_cast
    field_simp [heps.ne', Real.pi_ne_zero, (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]; ring
  rw [hint_tsum]; congr 1
  have hinj : Function.Injective (fun n : ℕ ↦ (2 * n + 1) ^ 2) := fun m n h ↦ by
    have : 2 * m + 1 = 2 * n + 1 := by nlinarith
    omega
  have hsupp : Function.support (fun k : ℕ ↦ coeff k * Real.exp (-c * a) ^ k) ⊆
      Set.range (fun n : ℕ ↦ (2 * n + 1) ^ 2) := fun k hk ↦ by
    have hck : coeff k ≠ 0 := fun h0 ↦ (Function.mem_support.mp hk) (by simp [h0])
    dsimp [coeff] at hck; split_ifs at hck with hp
    · exact ⟨(Nat.sqrt k - 1) / 2, by dsimp only; rw [(sqrt_odd_of_sq_odd hp.1 hp.2).2, sq, hp.2]⟩
    · exact False.elim (hck rfl)
  simpa only [hcoeff_sq] using (hinj.tsum_eq hsupp).symm

/-- Closed-form drift-free mean e-folds $\langle \mathcal{N} \rangle = 2\varepsilon f(1 - f/2)$
(`eq:N_moment1_Free1`). -/
noncomputable def driftFreeMeanN (eps f : ℝ) : ℝ := 2 * eps * f * (1 - f / 2)

lemma driftFreeMeanN_def (eps : ℝ) :
    driftFreeMeanN eps = fun f ↦ 2 * eps * f * (1 - f / 2) := by ext f; rw [driftFreeMeanN]

@[simp] lemma driftFreeMeanN_apply (eps f : ℝ) :
    driftFreeMeanN eps f = 2 * eps * f * (1 - f / 2) := by rw [driftFreeMeanN]

/-- Series representation of the drift-free first moment (`eq:N_moment1_Free`). -/
theorem firstMomentN_driftFreePDF_series {eps : ℝ} (heps : 0 < eps) (f : ℝ) :
    firstMomentN (fun N ↦ driftFreePDF eps N f) =
      (32 * eps / Real.pi ^ 3) * ∑' n : ℕ,
        Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
  have heq_spec : (fun N ↦ driftFreePDF eps N f) =
      fun N ↦ spectralPDF (fun n ↦ (1 / (2 * eps)) * deriv (driftFreePsi 1 1 n) 0)
        (driftFreePsi 1 1) (driftFreeLambda eps) N f := by
    ext N
    simpa only [one_pow, one_div, div_one, one_mul] using
      driftFreePDF_eq_spectralPDF heps one_pos one_pos N f
  have hsumm : Summable (fun n : ℕ ↦
      |(1 / (2 * eps)) * deriv (driftFreePsi 1 1 n) 0 * driftFreePsi 1 1 n f| /
        driftFreeLambda eps n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
        Nat.succ_injective).mul_left (32 * eps / Real.pi ^ 3))
    rw [mul_assoc (1 / (2 * eps)), driftFreePsi_deriv_mul one_pos one_pos n f,
      driftFreeLambda_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * eps)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / (1 * 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * n + 1 : ℝ) * (Real.pi / 2))]
    have hodd_pos : (0 : ℝ) < 2 * n + 1 := by positivity
    have hnp : ((n + 1 : ℕ) : ℝ) ≤ (2 * n + 1 : ℝ) := by push_cast; linarith
    calc _ ≤ (1 / (2 * eps)) * (2 / (1 * 1) * ((2 * n + 1 : ℝ) * (Real.pi / 2)) * 1) /
            (((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) / eps) ^ 2 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (32 * eps / Real.pi ^ 3) * (1 / (2 * n + 1 : ℝ) ^ 3) := by
            field_simp [heps.ne', Real.pi_ne_zero, hodd_pos.ne']; ring
      _ ≤ _ := by dsimp; gcongr
  rw [heq_spec, firstMomentN_spectralPDF _ _ _ _ (driftFreeLambda_pos heps) hsumm, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [show (1 / (2 * eps) * deriv (driftFreePsi 1 1 n) 0 / driftFreeLambda eps n ^ 2) *
        driftFreePsi 1 1 n f =
      (1 / (2 * eps) / driftFreeLambda eps n ^ 2) *
        (deriv (driftFreePsi 1 1 n) 0 * driftFreePsi 1 1 n f) by ring,
    driftFreePsi_deriv_mul one_pos one_pos n f, driftFreeLambda_apply]
  push_cast
  field_simp [heps.ne', Real.pi_ne_zero, (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]; ring

/-- Closed-form drift-free first moment $\langle \mathcal{N} \rangle = 2\varepsilon f(1 - f/2)$
on $f \in [0, 2]$ (`eq:N_moment1_Free1`). -/
theorem firstMomentN_driftFreePDF_eq {eps f : ℝ} (heps : 0 < eps) (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    firstMomentN (fun N ↦ driftFreePDF eps N f) = driftFreeMeanN eps f := by
  rw [firstMomentN_driftFreePDF_series heps f, tsum_sin_odd_cube hf0 hf2, driftFreeMeanN_apply]
  field_simp [Real.pi_ne_zero]; ring

/-- Shifted curvature-perturbation PDF $P(\delta\mathcal{N}; f)$ (Section 4.2). -/
theorem deltaNPDF_driftFreePDF (eps deltaN f : ℝ) :
    deltaNPDF (fun N ↦ driftFreePDF eps N f) (driftFreeMeanN eps f) deltaN =
      (1 / eps) * driftFreeRescaledPDF ((deltaN + driftFreeMeanN eps f) / eps) f := by
  by_cases heps : eps = 0
  · simp [heps, deltaNPDF_apply, driftFreePDF_apply]
  · rw [deltaNPDF_apply, ← driftFreePDF_eq_rescaled heps]; field_simp [heps]

end DriftFreePDFAndMoments

end

end Papers.arxiv_2606_00176
