module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_14105.MomentumWannier1D
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Orthonormality and Maximal Localization of 1D Disentangled Vacuum Wannier Functions

Formalizes the proof that the 1D disentangled vacuum Wannier functions
$W_n(x) = W(x - n\Delta)$ ($\Delta = a / N$) are orthonormal and diagonalize the projected
position operator (yielding zero off-diagonal Marzari--Vanderbilt spread $\tilde{\Omega} = 0$),
from Wu and Arias (`arXiv:2603.14105v1`, End Matter):

1. **Orthonormality**: Evaluates the momentum-space overlap
   $\int_{\mathbb{R}} \overline{\widetilde{W}_m(q)} \widetilde{W}_n(q)\,dq$ explicitly in closed
   form (Eq. (17)) and proves $\langle m | n \rangle = \delta_{mn}$ (Eq. (18)).
2. **Projected position matrix elements & vanishing off-diagonal spread**:
   - Proves the boundary-free integration-by-parts identity
     $\int_{\mathbb{R}} e^{i q \delta} \bigl(i \delta \widetilde{W}(q)^2 +
     2 \widetilde{W}(q)\partial_q\widetilde{W}(q)\bigr)\,dq = 0$ across the compactly supported
     shoulder and plateau intervals (`Regularity note`), establishing why no boundary terms arise.
   - Establishes the shift identity $\langle m | \hat{x} | n \rangle =
     n\Delta\,\langle m - n | 0 \rangle + \langle m - n | \hat{x} | 0 \rangle$ (Eqs. (19)--(20)).
   - Evaluates the shift integral $\langle \delta | \hat{x} | 0 \rangle$ for arbitrary real
     displacements $\delta \in \mathbb{R}$ directly to the combined shoulder integral
     $\frac{a}{2\pi N} e^{-i k_0 \delta} \sin(Q_0 \delta)
     \int_0^{\pi/2} \sin(2\theta)\,e^{i \frac{4 k_0 \delta}{\pi}\theta}\,d\theta$, so
     specializing to $\delta = \ell\Delta$ yields Eq. (21) with the dimensionally consistent
     exponential $e^{i \frac{4 k_0 \ell \Delta}{\pi}\theta}$.
   - Deduces $\langle \ell | \hat{x} | 0 \rangle = 0$ from $\sin(\ell\pi) = 0$, proves
     $\langle m | \hat{x} | n \rangle = n\Delta\,\delta_{mn}$ (Eq. (22)), and concludes vanishing
     off-diagonal spread $\tilde{\Omega}_{\mathrm{off}} = 0$.
3. **Real-space Plancherel bridges**: Transfers momentum-space orthonormality (Eq. (18)) and
   projected position matrix elements (Eq. (22)) directly to real-space $L^2(\mathbb{R})$
   integrals on `disentangledWannier1D` via Plancherel's theorem and derivative Fourier
   inversion, without requiring $x W \in L^1(\mathbb{R})$.

## Main declarations

- `disentangledWannier1D_overlap_formula` & `disentangledWannier1D_orthonormal`: closed-form
  overlap (Eq. (17)) and orthonormality $\langle m | n \rangle = \delta_{mn}$ (Eq. (18)).
- `momentumW_ibp_zero`: boundary-free integration-by-parts identity (`Regularity note`).
- `disentangledPositionMatrixElement` & `disentangledPositionMatrixElement_shift`: projected
  position matrix elements and shift decomposition (Eqs. (19)--(20)).
- `disentangledPositionShift_real_eq_shoulder_integral` &
  `disentangledPositionShift_eq_shoulder_integral`: general-$\delta$ and lattice-shift ($\delta =
  \ell\Delta$) reduction to the shoulder integral (Eq. (21)).
- `disentangledPositionMatrixElement_eq`, `disentangledOffDiagonalSpread_eq_zero`, and
  `disentangledPositionMatrixElement_eq_momentumDerivIntegral`: diagonalization
  $\langle m | \hat{x} | n \rangle = n\Delta\,\delta_{mn}$ (Eq. (22)), vanishing off-diagonal
  spread $\tilde{\Omega}_{\mathrm{off}} = 0$, and momentum-derivative bridge.
- `disentangledWannier1D_real_orthonormal` &
  `disentangledWannier1D_real_position_matrixElement_eq`: real-space Plancherel $L^2(\mathbb{R})$
  orthonormality and projected position matrix elements directly on `disentangledWannier1D`.
- `disentangledWannier1D_joint_satisfiability`: joint non-vacuity witness.

## Source correspondence

- `submission.tex:265-303` (Eqs. (17)--(22) and `Regularity note`).
- Note on Eq. (21) (`submission.tex:291-294`): Eq. (21) holds identically ($0 = 0$) for all
  integer lattice shifts $\ell \in \mathbb{Z}$ since $\sin(\ell\pi) = 0$. The theorems
  `disentangledPositionShift_eq_shoulder_integral` and
  `disentangledPositionShift_real_eq_shoulder_integral` restore the dimensionally consistent
  factor $\ell\Delta$ / $\delta$ in the exponential.
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators FourierTransform
open MeasureTheory intervalIntegral

section Orthonormality

private lemma exp_sub_neg_mul_I' (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (((-u : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin u : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- Explicit evaluation of the plateau and shifted-shoulder overlap integral for $\delta =
\ell\Delta$ with $\ell \ne 0$ (Eq. (17)). -/
private lemma integral_cos_plateau_and_shoulders {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    (∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * ((ℓ : ℝ) * reducedSpacing1D a N : ℂ)) *
        ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)) =
      ((a / (2 * Real.pi * (N : ℝ))) *
        (2 * Real.sin (((N : ℝ) * Real.pi / a - k₀) * ((ℓ : ℝ) * reducedSpacing1D a N)) /
            ((ℓ : ℝ) * reducedSpacing1D a N) +
          2 * (-1 : ℝ) ^ ℓ * Real.sin (k₀ * ((ℓ : ℝ) * reducedSpacing1D a N)) /
            ((ℓ : ℝ) * reducedSpacing1D a N)) : ℂ) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  let Δ := reducedSpacing1D a N
  let δ := (ℓ : ℝ) * Δ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hΔ_eq : Δ = a / (N : ℝ) := reducedSpacing1D_def a N
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; exact div_pos ha hN_pos
  have hδ_ne : δ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hℓ) hΔ_pos.ne'
  have hQδ : Q₀ * δ = (ℓ : ℝ) * Real.pi := by
    dsimp only [Q₀, δ]
    rw [hΔ_eq]
    field_simp [ha.ne', hN_pos.ne']
  have hsin_Qδ : Real.sin (Q₀ * δ) = 0 := by
    rw [hQδ]
    exact Real.sin_int_mul_pi ℓ
  have hcos_Qδ : Real.cos (Q₀ * δ) = (-1 : ℝ) ^ ℓ := by
    rw [hQδ]
    simpa [mul_comm] using Real.cos_int_mul_pi ℓ
  have hamp_sq : amp ^ 2 = a / (2 * Real.pi * (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  let g : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hsupp : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → g q = 0 := by
    intro q hq
    have hq_abs : Q₀ + k₀ ≤ |q| := by
      by_contra hlt
      push Not at hlt
      exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    simp only [g, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero]
  have hint_range : ∫ q : ℝ, g q = ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g q := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
  have hint_all : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    hg_cont.intervalIntegrable u v
  have hsplit : ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g q =
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q) +
        (∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g q) +
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Q₀ - k₀) (-Q₀ + k₀)) (hint_all (-Q₀ + k₀) (Q₀ - k₀))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Q₀ - k₀) (Q₀ - k₀)) (hint_all (Q₀ - k₀) (Q₀ + k₀))).symm
    have hlim : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
    rw [hlim, h2, h1]
  have hplat : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g q =
      (amp ^ 2 : ℂ) * ((2 * Real.sin ((Q₀ - k₀) * δ) / δ : ℝ) : ℂ) := by
    have heq : Set.EqOn g (fun q : ℝ ↦ (amp ^ 2 : ℂ) *
          Complex.exp ((Complex.I * (δ : ℂ)) * (q : ℂ)))
        (Set.uIcc (-Q₀ + k₀) (Q₀ - k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      simp only [g]
      rw [momentumDisentangledWannier1D_eq_plateau (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)]
      dsimp only [amp]; push_cast; ring_nf
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ_ne))]
    have hexp_diff :
        (Complex.exp (Complex.I * (δ : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (δ : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ))) /
          (Complex.I * (δ : ℂ)) =
        ((2 * Real.sin ((Q₀ - k₀) * δ) / δ : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (δ : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) =
          Complex.exp (((((Q₀ - k₀) * δ : ℝ) : ℂ)) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * (δ : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ)) =
          Complex.exp (((-((Q₀ - k₀) * δ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_sub_neg_mul_I']
      have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_ne
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast; field_simp [hδ', hI]
    rw [hexp_diff]
  have hleft_shift : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q =
      (amp ^ 2 : ℂ) * Complex.exp (-Complex.I * (Q₀ * δ : ℂ)) *
        ∫ s in (-k₀)..k₀, Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
          ((Real.sin (Real.pi / 4 + (Real.pi / (4 * k₀)) * s) ^ 2 : ℝ) : ℂ) := by
    have heq : Set.EqOn g (fun q : ℝ ↦ (amp ^ 2 : ℂ) *
          (Complex.exp (-Complex.I * (Q₀ * δ : ℂ)) *
            (Complex.exp (Complex.I * (δ : ℂ) * ((q + Q₀ : ℝ) : ℂ)) *
              ((Real.sin (Real.pi / 4 + α * (q + Q₀)) ^ 2 : ℝ) : ℂ))))
        (Set.uIcc (-Q₀ - k₀) (-Q₀ + k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      simp only [g]
      rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hq.1 hq.2]
      have hexp : Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) =
          Complex.exp (-Complex.I * (Q₀ * δ : ℂ)) *
            Complex.exp (Complex.I * (δ : ℂ) * ((q + Q₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have harg : α * (q + Q₀ + k₀) = Real.pi / 4 + α * (q + Q₀) := by
        dsimp only [α]; field_simp [hk₀.ne']; ring
      rw [hexp, harg]
      dsimp only [amp, Q₀, α]; push_cast; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_add_right (a := -Q₀ - k₀) (b := -Q₀ + k₀)
      (fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
        ((Real.sin (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) Q₀
    have ha' : -Q₀ - k₀ + Q₀ = -k₀ := by ring
    have hb' : -Q₀ + k₀ + Q₀ = k₀ := by ring
    rw [ha', hb'] at hcomp
    rw [hcomp]
    ring
  have hright_shift : ∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q =
      (amp ^ 2 : ℂ) * Complex.exp (Complex.I * (Q₀ * δ : ℂ)) *
        ∫ s in (-k₀)..k₀, Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
          ((Real.cos (Real.pi / 4 + (Real.pi / (4 * k₀)) * s) ^ 2 : ℝ) : ℂ) := by
    have heq : Set.EqOn g (fun q : ℝ ↦ (amp ^ 2 : ℂ) *
          (Complex.exp (Complex.I * (Q₀ * δ : ℂ)) *
            (Complex.exp (Complex.I * (δ : ℂ) * ((q - Q₀ : ℝ) : ℂ)) *
              ((Real.cos (Real.pi / 4 + α * (q - Q₀)) ^ 2 : ℝ) : ℂ))))
        (Set.uIcc (Q₀ - k₀) (Q₀ + k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      simp only [g]
      rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hq.1 hq.2]
      have hexp : Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) =
          Complex.exp (Complex.I * (Q₀ * δ : ℂ)) *
            Complex.exp (Complex.I * (δ : ℂ) * ((q - Q₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have harg : α * (q - Q₀ + k₀) = Real.pi / 4 + α * (q - Q₀) := by
        dsimp only [α]; field_simp [hk₀.ne']; ring
      rw [hexp, harg]
      dsimp only [amp, Q₀, α]; push_cast; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_right (a := Q₀ - k₀) (b := Q₀ + k₀)
      (fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
        ((Real.cos (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) Q₀
    have ha' : Q₀ - k₀ - Q₀ = -k₀ := by ring
    have hb' : Q₀ + k₀ - Q₀ = k₀ := by ring
    rw [ha', hb'] at hcomp
    rw [hcomp]
    ring
  have hexp_pm : Complex.exp (-Complex.I * (Q₀ * δ : ℂ)) = ((-1 : ℝ) ^ ℓ : ℂ) ∧
      Complex.exp (Complex.I * (Q₀ * δ : ℂ)) = ((-1 : ℝ) ^ ℓ : ℂ) := by
    have hplus : Complex.exp (Complex.I * (Q₀ * δ : ℂ)) = ((-1 : ℝ) ^ ℓ : ℂ) := by
      rw [show Complex.I * (Q₀ * δ : ℂ) = ((Q₀ * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_Qδ, hsin_Qδ]
      push_cast; ring
    have hminus : Complex.exp (-Complex.I * (Q₀ * δ : ℂ)) = ((-1 : ℝ) ^ ℓ : ℂ) := by
      rw [show -Complex.I * (Q₀ * δ : ℂ) = ((-(Q₀ * δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hcos_Qδ, hsin_Qδ]
      push_cast; ring
    exact ⟨hminus, hplus⟩
  have hshoulders_comb :
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q) + (∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q) =
        (amp ^ 2 : ℂ) * ((2 * (-1 : ℝ) ^ ℓ * Real.sin (k₀ * δ) / δ : ℝ) : ℂ) := by
    rw [hleft_shift, hright_shift, hexp_pm.1, hexp_pm.2]
    have hsum_int :
        (∫ s in (-k₀)..k₀, Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
            ((Real.sin (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) +
          (∫ s in (-k₀)..k₀, Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) *
            ((Real.cos (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) =
        ∫ s in (-k₀)..k₀, Complex.exp ((Complex.I * (δ : ℂ)) * (s : ℂ)) := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) (-k₀) k₀)
        (Continuous.intervalIntegrable (by fun_prop) (-k₀) k₀)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_add, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq, Complex.ofReal_one, mul_one]
    have hbase : ∫ s in (-k₀)..k₀, Complex.exp ((Complex.I * (δ : ℂ)) * (s : ℂ)) =
        ((2 * Real.sin (k₀ * δ) / δ : ℝ) : ℂ) := by
      have hne0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ_ne)
      rw [integral_exp_mul_complex hne0]
      have h1 : Complex.exp (Complex.I * (δ : ℂ) * (k₀ : ℂ)) =
          Complex.exp (((k₀ * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * (δ : ℂ) * ((-k₀ : ℝ) : ℂ)) =
          Complex.exp (((-(k₀ * δ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_sub_neg_mul_I']
      have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_ne
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast; field_simp [hδ', hI]
    dsimp only [α] at hsum_int
    rw [← mul_add, hsum_int, hbase]; push_cast; ring
  have hmain : ∫ q : ℝ, g q =
      ((a / (2 * Real.pi * (N : ℝ))) *
        (2 * Real.sin (((N : ℝ) * Real.pi / a - k₀) * ((ℓ : ℝ) * reducedSpacing1D a N)) /
            ((ℓ : ℝ) * reducedSpacing1D a N) +
          2 * (-1 : ℝ) ^ ℓ * Real.sin (k₀ * ((ℓ : ℝ) * reducedSpacing1D a N)) /
            ((ℓ : ℝ) * reducedSpacing1D a N)) : ℂ) := by
    rw [hint_range, hsplit, add_right_comm, hshoulders_comb, hplat, ← mul_add]
    have hamp_sq_c : (amp ^ 2 : ℂ) = ((a / (2 * Real.pi * (N : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast hamp_sq
    rw [hamp_sq_c]; dsimp only [Q₀, δ, Δ]; push_cast; ring
  simpa only [g, δ, Δ, Complex.ofReal_mul, Complex.ofReal_intCast] using hmain

/-- Exact closed-form overlap formula between momentum-space Wannier functions centered at
$m\Delta$ and $n\Delta$ (Eq. (17)):
$\langle m | n \rangle = \frac{a}{2\pi N}\Bigl[\frac{2\sin((N\pi/a - k_0)\Delta(m - n))}
{\Delta(m - n)} + \frac{2(-1)^{m-n}\sin(k_0\Delta(m - n))}{\Delta(m - n)}\Bigr]$ for
$m \neq n$, and $1$ for $m = n$. -/
theorem disentangledWannier1D_overlap_formula {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    (∫ q : ℝ, star (translatedMomentumWannier1D a k₀ N m q) *
        translatedMomentumWannier1D a k₀ N n q) =
      if m = n then (1 : ℂ) else
        (((a / (2 * Real.pi * (N : ℝ))) *
          ((2 * Real.sin (((N : ℝ) * Real.pi / a - k₀) *
                (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)))) /
              (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)) +
            (2 * (-1 : ℝ) ^ (m - n) *
                Real.sin (k₀ * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)))) /
              (reducedSpacing1D a N * ((m - n : ℤ) : ℝ))) : ℝ) : ℂ) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  let Δ := reducedSpacing1D a N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hΔ_eq : Δ = a / (N : ℝ) := reducedSpacing1D_def a N
  have hamp_sq : amp ^ 2 = a / (2 * Real.pi * (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hint_prod : ∀ q : ℝ,
      star (translatedMomentumWannier1D a k₀ N m q) *
          translatedMomentumWannier1D a k₀ N n q =
        Complex.exp (Complex.I * (q : ℂ) * ((((m - n : ℤ) : ℝ) * Δ : ℝ) : ℂ)) *
          ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ) := by
    intro q
    rw [translatedMomentumWannier1D_def, translatedMomentumWannier1D_def,
      star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-Complex.I * (q : ℂ) * (m : ℂ) * (Δ : ℂ)) =
        Complex.I * (q : ℂ) * (m : ℂ) * (Δ : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    rw [show (↑(momentumDisentangledWannier1D a k₀ N q) *
          Complex.exp (Complex.I * ↑q * ↑m * ↑Δ)) *
        (Complex.exp (-Complex.I * ↑q * ↑n * ↑Δ) * ↑(momentumDisentangledWannier1D a k₀ N q)) =
        Complex.exp (Complex.I * ↑q * ↑m * ↑Δ + -Complex.I * ↑q * ↑n * ↑Δ) *
          ↑(momentumDisentangledWannier1D a k₀ N q ^ 2) by
      rw [Complex.exp_add]; push_cast; ring]
    push_cast; ring_nf
  simp_rw [hint_prod]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
      momentumDisentangledWannier1D_continuous ha hk₀ hQ
    let g0 : ℝ → ℂ := fun q ↦ ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)
    have hg0_cont : Continuous g0 := by fun_prop
    have hsupp : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → g0 q = 0 := by
      intro q hq
      have hq_abs : Q₀ + k₀ ≤ |q| := by
        by_contra hlt
        push Not at hlt
        exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
      simp only [g0, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero]
    have hint_range : ∫ q : ℝ, g0 q = ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g0 q := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
    have hint_all : ∀ u v : ℝ, IntervalIntegrable g0 volume u v := fun u v ↦
      hg0_cont.intervalIntegrable u v
    have hsplit : ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g0 q =
        (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g0 q) +
          (∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g0 q) +
          (∫ q in (Q₀ - k₀)..(Q₀ + k₀), g0 q) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-Q₀ - k₀) (-Q₀ + k₀)) (hint_all (-Q₀ + k₀) (Q₀ - k₀))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-Q₀ - k₀) (Q₀ - k₀)) (hint_all (Q₀ - k₀) (Q₀ + k₀))).symm
      have hlim : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
      rw [hlim, h2, h1]
    have hplat0 : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g0 q =
        (amp ^ 2 : ℂ) * ((2 * (Q₀ - k₀) : ℝ) : ℂ) := by
      have heq : Set.EqOn g0 (fun _ : ℝ ↦ (amp ^ 2 : ℂ)) (Set.uIcc (-Q₀ + k₀) (Q₀ - k₀)) := by
        intro q hq
        rw [Set.uIcc_of_le (by linarith)] at hq
        have hpl : |q| ≤ (N : ℝ) * Real.pi / a - k₀ := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
        simp only [g0]
        rw [momentumDisentangledWannier1D_eq_plateau hpl]
        dsimp only [amp]; push_cast; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    have hleft0 : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g0 q =
        (amp ^ 2 : ℂ) * ∫ s in (-k₀)..k₀,
          ((Real.sin (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ) := by
      have heq : Set.EqOn g0 (fun q : ℝ ↦ (amp ^ 2 : ℂ) *
            ((Real.sin (Real.pi / 4 + α * (q + Q₀)) ^ 2 : ℝ) : ℂ))
          (Set.uIcc (-Q₀ - k₀) (-Q₀ + k₀)) := by
        intro q hq
        rw [Set.uIcc_of_le (by linarith)] at hq
        simp only [g0, momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hq.1 hq.2]
        have harg : α * (q + Q₀ + k₀) = Real.pi / 4 + α * (q + Q₀) := by
          dsimp only [α]; field_simp [hk₀.ne']; ring
        rw [harg]; dsimp only [amp, Q₀, α]; push_cast; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_add_right (a := -Q₀ - k₀) (b := -Q₀ + k₀)
        (fun s : ℝ ↦ ((Real.sin (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) Q₀
      have ha' : -Q₀ - k₀ + Q₀ = -k₀ := by ring
      have hb' : -Q₀ + k₀ + Q₀ = k₀ := by ring
      rw [ha', hb'] at hcomp
      rw [hcomp]
    have hright0 : ∫ q in (Q₀ - k₀)..(Q₀ + k₀), g0 q =
        (amp ^ 2 : ℂ) * ∫ s in (-k₀)..k₀,
          ((Real.cos (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ) := by
      have heq : Set.EqOn g0 (fun q : ℝ ↦ (amp ^ 2 : ℂ) *
            ((Real.cos (Real.pi / 4 + α * (q - Q₀)) ^ 2 : ℝ) : ℂ))
          (Set.uIcc (Q₀ - k₀) (Q₀ + k₀)) := by
        intro q hq
        rw [Set.uIcc_of_le (by linarith)] at hq
        simp only [g0, momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hq.1 hq.2]
        have harg : α * (q - Q₀ + k₀) = Real.pi / 4 + α * (q - Q₀) := by
          dsimp only [α]; field_simp [hk₀.ne']; ring
        rw [harg]; dsimp only [amp, Q₀, α]; push_cast; ring
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_right (a := Q₀ - k₀) (b := Q₀ + k₀)
        (fun s : ℝ ↦ ((Real.cos (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) Q₀
      have ha' : Q₀ - k₀ - Q₀ = -k₀ := by ring
      have hb' : Q₀ + k₀ - Q₀ = k₀ := by ring
      rw [ha', hb'] at hcomp
      rw [hcomp]
    have hsh0 : (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g0 q) + (∫ q in (Q₀ - k₀)..(Q₀ + k₀), g0 q) =
        (amp ^ 2 : ℂ) * ((2 * k₀ : ℝ) : ℂ) := by
      rw [hleft0, hright0, ← mul_add, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) (-k₀) k₀)
        (Continuous.intervalIntegrable (by fun_prop) (-k₀) k₀)]
      have heq1 : (fun s : ℝ ↦ ((Real.sin (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ) +
            ((Real.cos (Real.pi / 4 + α * s) ^ 2 : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
        ext s
        have := Real.sin_sq_add_cos_sq (Real.pi / 4 + α * s)
        exact_mod_cast this
      rw [heq1, intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast; ring
    change ∫ q : ℝ, g0 q = 1
    rw [hint_range, hsplit, add_right_comm, hsh0, hplat0, ← mul_add]
    have hamp_sq_c : (amp ^ 2 : ℂ) = ((a / (2 * Real.pi * (N : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast hamp_sq
    rw [hamp_sq_c]
    have hreal1 : (a / (2 * Real.pi * (N : ℝ))) * (2 * k₀ + 2 * (Q₀ - k₀)) = 1 := by
      dsimp only [Q₀]
      field_simp [Real.pi_ne_zero, ha.ne', hN_pos.ne']
      ring
    exact_mod_cast hreal1
  · have hℓ : m - n ≠ 0 := sub_ne_zero.mpr hmn
    have hc : reducedSpacing1D a N * ((m - n : ℤ) : ℝ) =
        ((m - n : ℤ) : ℝ) * reducedSpacing1D a N := mul_comm _ _
    dsimp only [Δ]
    rw [ite_eq_right (fun h ↦ absurd h hmn), show (fun q : ℝ ↦ Complex.exp (Complex.I *
          (q : ℂ) * ((((m - n : ℤ) : ℝ) * reducedSpacing1D a N : ℝ) : ℂ)) *
          ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)) = fun q : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) *
          ((((m - n : ℤ) : ℝ) : ℂ) * (reducedSpacing1D a N : ℂ))) *
          ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ) by ext q; push_cast; rfl,
      integral_cos_plateau_and_shoulders ha hk₀ hN hQ hℓ]
    simp only [hc]; push_cast; ring

/-- Orthonormality $\langle m | n \rangle = \delta_{mn}$ (Eq. (18)) of the 1D disentangled vacuum
Wannier functions in momentum space. -/
theorem disentangledWannier1D_orthonormal {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    (∫ q : ℝ, star (translatedMomentumWannier1D a k₀ N m q) *
        translatedMomentumWannier1D a k₀ N n q) =
      if m = n then (1 : ℂ) else 0 := by
  rw [disentangledWannier1D_overlap_formula ha hk₀ hN hQ m n]
  by_cases hmn : m = n
  · simp [hmn]
  · rw [ite_eq_right (fun h ↦ absurd h hmn), ite_eq_right (fun h ↦ absurd h hmn)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hQΔ : ((N : ℝ) * Real.pi / a) * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)) =
        ((m - n : ℤ) : ℝ) * Real.pi := by
      rw [reducedSpacing1D_def]
      field_simp [ha.ne', hN_pos.ne']
    have harg : ((N : ℝ) * Real.pi / a - k₀) * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)) =
        ((m - n : ℤ) : ℝ) * Real.pi - k₀ * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)) := by
      linarith [hQΔ]
    have hsin_expand :
        Real.sin (((N : ℝ) * Real.pi / a - k₀) * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ))) =
          -((-1 : ℝ) ^ (m - n) * Real.sin (k₀ * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)))) := by
      rw [harg, Real.sin_sub, Real.sin_int_mul_pi]
      have hcos : Real.cos (((m - n : ℤ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (m - n) := by
        simpa [mul_comm] using Real.cos_int_mul_pi (m - n)
      rw [hcos]
      ring
    have hzero :
        (a / (2 * Real.pi * (N : ℝ))) *
          ((2 * Real.sin (((N : ℝ) * Real.pi / a - k₀) *
                (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)))) /
              (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)) +
            (2 * (-1 : ℝ) ^ (m - n) *
                Real.sin (k₀ * (reducedSpacing1D a N * ((m - n : ℤ) : ℝ)))) /
              (reducedSpacing1D a N * ((m - n : ℤ) : ℝ))) = 0 := by
      rw [hsin_expand]
      ring
    exact_mod_cast hzero

end Orthonormality

section PositionMatrixElements

/-- Boundary-free integration by parts (`Regularity note`) justifying why no boundary terms
arise when differentiating $e^{i q \delta} \widetilde{W}(q)^2$: for every $\delta \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{i q \delta} \bigl(i \delta\,\widetilde{W}(q)^2 +
2\,\widetilde{W}(q)\,\partial_q\widetilde{W}(q)\bigr)\,dq = 0$, evaluated by splitting at the
shoulder junctions and using exact interior derivatives (`hasDerivAt_momentumW_left_shoulder`,
`hasDerivAt_momentumW_right_shoulder`) together with continuity of $\widetilde{W}$ and vanishing
at $\pm (Q_0 + k_0)$. -/
theorem momentumW_ibp_zero {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (δ : ℝ) :
    ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
        ((Complex.I * (δ : ℂ) * ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)) +
          2 * ((momentumDisentangledWannier1D a k₀ N q *
            momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)) = 0 := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  let F : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)
  let g : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((Complex.I * (δ : ℂ) * ((momentumDisentangledWannier1D a k₀ N q ^ 2 : ℝ) : ℂ)) +
      2 * ((momentumDisentangledWannier1D a k₀ N q *
        momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ))
  have hsupp_g : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → g q = 0 := by
    intro q hq
    have hq_abs : Q₀ + k₀ ≤ |q| := by
      by_contra hlt
      push Not at hlt
      exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    simp only [g, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero, zero_mul,
      add_zero]
  have heq_I : ∫ q : ℝ, g q = ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g q := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_g,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
  have hexp_deriv : ∀ q : ℝ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)))
        (Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) * (Complex.I * (δ : ℂ))) q := by
    intro q
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (δ : ℂ))
        (Complex.I * (δ : ℂ)) q := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) : ℂ)) 1 q := (hasDerivAt_id (q : ℂ)).comp_ofReal
      simpa [mul_assoc] using (h1.const_mul Complex.I).mul_const (δ : ℂ)
    exact (Complex.hasDerivAt_exp _).comp q hlin
  let F_left : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((amp * Real.sin (α * (q + Q₀ + k₀))) ^ 2 : ℝ)
  let F_mid : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) * (amp ^ 2 : ℝ)
  let F_right : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((amp * Real.cos (α * (q - Q₀ + k₀))) ^ 2 : ℝ)
  let g_left : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    (Complex.I * (δ : ℂ) * ((amp * Real.sin (α * (q + Q₀ + k₀))) ^ 2 : ℝ) +
      2 * ((amp * Real.sin (α * (q + Q₀ + k₀)) *
        (amp * α * Real.cos (α * (q + Q₀ + k₀))) : ℝ) : ℂ))
  let g_mid : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    (Complex.I * (δ : ℂ) * (amp ^ 2 : ℝ))
  let g_right : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    (Complex.I * (δ : ℂ) * ((amp * Real.cos (α * (q - Q₀ + k₀))) ^ 2 : ℝ) +
      2 * ((amp * Real.cos (α * (q - Q₀ + k₀)) *
        (-(amp * α * Real.sin (α * (q - Q₀ + k₀)))) : ℝ) : ℂ))
  have hderiv_left : ∀ q : ℝ, HasDerivAt F_left (g_left q) q := by
    intro q
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (t + Q₀ + k₀)) α q := by
      simpa using (((hasDerivAt_id q).add_const Q₀).add_const k₀).const_mul α
    have hs : HasDerivAt (fun t : ℝ ↦ amp * Real.sin (α * (t + Q₀ + k₀)))
        (amp * (Real.cos (α * (q + Q₀ + k₀)) * α)) q :=
      ((Real.hasDerivAt_sin _).comp q hlin).const_mul amp
    have hsq : HasDerivAt (fun t : ℝ ↦ (amp * Real.sin (α * (t + Q₀ + k₀))) ^ 2)
        (2 * (amp * Real.sin (α * (q + Q₀ + k₀))) * (amp * (Real.cos (α * (q + Q₀ + k₀)) * α)))
        q :=
      (hs.pow 2).congr_deriv (by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat])
    have hprod := (hexp_deriv q).mul hsq.ofReal_comp
    refine hprod.congr_deriv ?_
    dsimp only [g_left]
    push_cast; ring
  have hderiv_mid : ∀ q : ℝ, HasDerivAt F_mid (g_mid q) q := by
    intro q
    have hprod := (hexp_deriv q).mul_const ((amp ^ 2 : ℝ) : ℂ)
    refine hprod.congr_deriv ?_
    dsimp only [g_mid]
    push_cast; ring
  have hderiv_right : ∀ q : ℝ, HasDerivAt F_right (g_right q) q := by
    intro q
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (t - Q₀ + k₀)) α q := by
      simpa using (((hasDerivAt_id q).sub_const Q₀).add_const k₀).const_mul α
    have hc : HasDerivAt (fun t : ℝ ↦ amp * Real.cos (α * (t - Q₀ + k₀)))
        (amp * (-Real.sin (α * (q - Q₀ + k₀)) * α)) q :=
      ((Real.hasDerivAt_cos _).comp q hlin).const_mul amp
    have hsq : HasDerivAt (fun t : ℝ ↦ (amp * Real.cos (α * (t - Q₀ + k₀))) ^ 2)
        (2 * (amp * Real.cos (α * (q - Q₀ + k₀))) *
          (amp * (-Real.sin (α * (q - Q₀ + k₀)) * α))) q :=
      (hc.pow 2).congr_deriv (by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat])
    have hprod := (hexp_deriv q).mul hsq.ofReal_comp
    refine hprod.congr_deriv ?_
    dsimp only [g_right]
    push_cast; ring
  have hint_left : IntervalIntegrable g volume (-Q₀ - k₀) (-Q₀ + k₀) := by
    refine (Continuous.intervalIntegrable (by fun_prop : Continuous g_left) _ _).congr_ae ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ -Q₀ - k₀ := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ q ∂volume, q ≠ -Q₀ + k₀ := ae_iff.mpr (by simp)
    have hae : ∀ᵐ q ∂volume, q ∈ Set.uIoc (-Q₀ - k₀) (-Q₀ + k₀) → g_left q = g q := by
      filter_upwards [hne1, hne2] with q h1 h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hmem : q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := ⟨hq.1, lt_of_le_of_ne hq.2 h2⟩
      have hW := momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hmem.1.le hmem.2.le
      have hd := momentumDisentangledWannier1DDeriv_eq_left hmem
      simp only [g, g_left, hW, hd]
      dsimp only [amp, Q₀, α]
    exact (ae_restrict_iff' measurableSet_uIoc).mpr hae
  have hint_mid : IntervalIntegrable g volume (-Q₀ + k₀) (Q₀ - k₀) := by
    refine (Continuous.intervalIntegrable (by fun_prop : Continuous g_mid) _ _).congr_ae ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ -Q₀ + k₀ := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ q ∂volume, q ≠ Q₀ - k₀ := ae_iff.mpr (by simp)
    have hae : ∀ᵐ q ∂volume, q ∈ Set.uIoc (-Q₀ + k₀) (Q₀ - k₀) → g_mid q = g q := by
      filter_upwards [hne1, hne2] with q h1 h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hpl : |q| ≤ Q₀ - k₀ := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun hm ↦ by linarith [hq.1, hm.2]
      have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun hm ↦ by linarith [hq.2, hm.1]
      have hd0 : momentumDisentangledWannier1DDeriv a k₀ N q = 0 :=
        momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr
      simp only [g, g_mid, momentumDisentangledWannier1D_eq_plateau hpl, hd0, mul_zero,
        Complex.ofReal_zero, add_zero]
      dsimp only [amp, Q₀]
    exact (ae_restrict_iff' measurableSet_uIoc).mpr hae
  have hint_right : IntervalIntegrable g volume (Q₀ - k₀) (Q₀ + k₀) := by
    refine (Continuous.intervalIntegrable (by fun_prop : Continuous g_right) _ _).congr_ae ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ Q₀ - k₀ := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ q ∂volume, q ≠ Q₀ + k₀ := ae_iff.mpr (by simp)
    have hae : ∀ᵐ q ∂volume, q ∈ Set.uIoc (Q₀ - k₀) (Q₀ + k₀) → g_right q = g q := by
      filter_upwards [hne1, hne2] with q h1 h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hmem : q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := ⟨hq.1, lt_of_le_of_ne hq.2 h2⟩
      have hW := momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hmem.1.le hmem.2.le
      have hd := momentumDisentangledWannier1DDeriv_eq_right hQ hmem
      simp only [g, g_right, hW, hd]
      dsimp only [amp, Q₀, α]
    exact (ae_restrict_iff' measurableSet_uIoc).mpr hae
  have hI_left : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q = F (-Q₀ + k₀) - F (-Q₀ - k₀) := by
    have hcongr : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q = ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g_left q := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ q ∂volume, q ≠ -Q₀ + k₀ := ae_iff.mpr (by simp)
      filter_upwards [hne] with q h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hmem : q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := ⟨hq.1, lt_of_le_of_ne hq.2 h2⟩
      simp only [g, g_left,
        momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hmem.1.le hmem.2.le,
        momentumDisentangledWannier1DDeriv_eq_left hmem]
      dsimp only [amp, Q₀, α]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv_left q)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hF1 : F_left (-Q₀ + k₀) = F (-Q₀ + k₀) := by
      dsimp only [F_left, F]
      rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ
        (by linarith : -Q₀ - k₀ ≤ -Q₀ + k₀) (le_refl _)]
    have hF0 : F_left (-Q₀ - k₀) = F (-Q₀ - k₀) := by
      dsimp only [F_left, F]
      rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ (le_refl _)
        (by linarith : -Q₀ - k₀ ≤ -Q₀ + k₀)]
    rw [hF1, hF0]
  have hI_mid : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g q = F (Q₀ - k₀) - F (-Q₀ + k₀) := by
    have hcongr : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g q = ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g_mid q := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ q ∂volume, q ≠ Q₀ - k₀ := ae_iff.mpr (by simp)
      filter_upwards [hne] with q h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hpl : |q| ≤ Q₀ - k₀ := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun hm ↦ by linarith [hq.1, hm.2]
      have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun hm ↦ by linarith [hq.2, hm.1]
      have hd0 : momentumDisentangledWannier1DDeriv a k₀ N q = 0 :=
        momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr
      simp only [g, g_mid, momentumDisentangledWannier1D_eq_plateau hpl, hd0, mul_zero,
        Complex.ofReal_zero, add_zero]
      dsimp only [amp, Q₀]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv_mid q)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hF1 : F_mid (Q₀ - k₀) = F (Q₀ - k₀) := by
      have hpl : |Q₀ - k₀| ≤ Q₀ - k₀ := abs_of_nonneg (by linarith) |>.le
      dsimp only [F_mid, F]
      rw [momentumDisentangledWannier1D_eq_plateau hpl]
    have hF0 : F_mid (-Q₀ + k₀) = F (-Q₀ + k₀) := by
      have hpl : |-Q₀ + k₀| ≤ Q₀ - k₀ := by rw [abs_of_nonpos (by linarith)]; linarith
      dsimp only [F_mid, F]
      rw [momentumDisentangledWannier1D_eq_plateau hpl]
    rw [hF1, hF0]
  have hI_right : ∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q = F (Q₀ + k₀) - F (Q₀ - k₀) := by
    have hcongr : ∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q = ∫ q in (Q₀ - k₀)..(Q₀ + k₀), g_right q := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ q ∂volume, q ≠ Q₀ + k₀ := ae_iff.mpr (by simp)
      filter_upwards [hne] with q h2 hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hmem : q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := ⟨hq.1, lt_of_le_of_ne hq.2 h2⟩
      simp only [g, g_right,
        momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hmem.1.le hmem.2.le,
        momentumDisentangledWannier1DDeriv_eq_right hQ hmem]
      dsimp only [amp, Q₀, α]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv_right q)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hF1 : F_right (Q₀ + k₀) = F (Q₀ + k₀) := by
      dsimp only [F_right, F]
      rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ
        (by linarith : Q₀ - k₀ ≤ Q₀ + k₀) (le_refl _)]
    have hF0 : F_right (Q₀ - k₀) = F (Q₀ - k₀) := by
      dsimp only [F_right, F]
      rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ (le_refl _)
        (by linarith : Q₀ - k₀ ≤ Q₀ + k₀)]
    rw [hF1, hF0]
  have hbd_neg : F (-Q₀ - k₀) = 0 := by
    have hnq : Q₀ + k₀ ≤ |-Q₀ - k₀| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    simp only [F, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero]
  have hbd_pos : F (Q₀ + k₀) = 0 := by
    have hnq : Q₀ + k₀ ≤ |Q₀ + k₀| := by rw [abs_of_nonneg (by positivity)]
    simp only [F, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero]
  have hsplit : ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), g q =
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), g q) +
        (∫ q in (-Q₀ + k₀)..(Q₀ - k₀), g q) +
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀), g q) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_left.trans hint_mid) hint_right).symm
    have hlim : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
    rw [hlim, h2, h1]
  change ∫ q : ℝ, g q = 0
  rw [heq_I, hsplit, hI_left, hI_mid, hI_right, hbd_neg, hbd_pos]
  ring

/-- Momentum-space matrix element $\langle m | \hat{x} | n \rangle$ via $\hat{x} = i \partial_q$
using the exact derivative of $\widetilde{W}_n(q) = e^{-i q n \Delta} \widetilde{W}(q)$:
$i \partial_q \widetilde{W}_n(q) = n \Delta \widetilde{W}_n(q) +
i e^{-i q n \Delta} \partial_q \widetilde{W}(q)$. -/
noncomputable def disentangledPositionMatrixElement (a k₀ : ℝ) (N : ℕ) (m n : ℤ) : ℂ :=
  (n : ℂ) * (reducedSpacing1D a N : ℂ) *
      (∫ q : ℝ, star (translatedMomentumWannier1D a k₀ N m q) *
        translatedMomentumWannier1D a k₀ N n q) +
    Complex.I * ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (((m - n : ℤ) : ℝ) *
        reducedSpacing1D a N : ℂ)) *
      ((momentumDisentangledWannier1D a k₀ N q *
        momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)

/-- Direct integral shift identity $\langle m | \hat{x} | n \rangle =
n \Delta \langle m - n | 0 \rangle + \langle m - n | \hat{x} | 0 \rangle$ (Eqs. (19)--(20)). -/
theorem disentangledPositionMatrixElement_shift (a k₀ : ℝ) (N : ℕ) (m n : ℤ) :
    disentangledPositionMatrixElement a k₀ N m n =
      (n : ℂ) * (reducedSpacing1D a N : ℂ) *
          (∫ q : ℝ, star (translatedMomentumWannier1D a k₀ N (m - n) q) *
            translatedMomentumWannier1D a k₀ N 0 q) +
        Complex.I * ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (((m - n : ℤ) : ℝ) *
            reducedSpacing1D a N : ℂ)) *
          ((momentumDisentangledWannier1D a k₀ N q *
            momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ) := by
  unfold disentangledPositionMatrixElement
  congr 2
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [translatedMomentumWannier1D_def]
  rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    ← Complex.exp_conj]
  have hcm : (starRingEnd ℂ) (-Complex.I * (q : ℂ) * (m : ℂ) * (reducedSpacing1D a N : ℂ)) =
      Complex.I * (q : ℂ) * (m : ℂ) * (reducedSpacing1D a N : ℂ) := by
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hcmn : (starRingEnd ℂ)
      (-Complex.I * (q : ℂ) * ((m - n : ℤ) : ℂ) * (reducedSpacing1D a N : ℂ)) =
      Complex.I * (q : ℂ) * ((m - n : ℤ) : ℂ) * (reducedSpacing1D a N : ℂ) := by
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hcm, hcmn]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [show (↑(momentumDisentangledWannier1D a k₀ N q) *
        Complex.exp (Complex.I * ↑q * ↑m * ↑(reducedSpacing1D a N))) *
      (Complex.exp (-Complex.I * ↑q * ↑n * ↑(reducedSpacing1D a N)) *
        ↑(momentumDisentangledWannier1D a k₀ N q)) =
      ↑(momentumDisentangledWannier1D a k₀ N q) *
        Complex.exp (Complex.I * ↑q * ↑m * ↑(reducedSpacing1D a N) +
          -Complex.I * ↑q * ↑n * ↑(reducedSpacing1D a N)) *
        ↑(momentumDisentangledWannier1D a k₀ N q) by rw [Complex.exp_add]; ring]
  push_cast; ring_nf

/-- General-displacement shoulder integral identity: for every real shift $\delta \in \mathbb{R}$
(not yet specialized to $\delta = \ell\Delta$ where $\sin(Q_0 \delta) = 0$),
$i \int_{\mathbb{R}} e^{i q \delta} \widetilde{W}(q)\partial_q\widetilde{W}(q)\,dq =
\frac{a}{2\pi N} e^{-i k_0 \delta} \sin(Q_0 \delta)
\int_{0}^{\pi/2} \sin(2\theta)\, e^{i \frac{4 k_0 \delta}{\pi}\theta}\,d\theta$. -/
theorem disentangledPositionShift_real_eq_shoulder_integral {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (δ : ℝ) :
    (Complex.I * ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
        ((momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)) =
      (((a / (2 * Real.pi * (N : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) *
        (Real.sin (((N : ℝ) * Real.pi / a) * δ) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin (2 * θ) : ℂ) *
            Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  let h : ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) *
    ((momentumDisentangledWannier1D a k₀ N q *
      momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)
  have h_even_odd : ∀ q : ℝ,
      momentumDisentangledWannier1D a k₀ N (-q) *
          momentumDisentangledWannier1DDeriv a k₀ N (-q) =
        -(momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q) := by
    intro q
    rw [momentumDisentangledWannier1D_even a k₀ N ha hk₀ hQ q,
      momentumDisentangledWannier1DDeriv_odd a k₀ N hk₀ hQ q]
    ring
  have hsupp : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → h q = 0 := by
    intro q hq
    have hq_abs : Q₀ + k₀ ≤ |q| := by
      by_contra hlt
      push Not at hlt
      exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    simp only [h, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, zero_mul,
      Complex.ofReal_zero, mul_zero]
  have hint_prod : Integrable h volume := by
    have hbdd : ∀ q : ℝ, ‖h q‖ ≤ amp * (amp * α) := by
      intro q
      have hexp : ‖Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ))‖ = 1 := by
        rw [show Complex.I * (q : ℂ) * (δ : ℂ) = ((q * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (momentumDisentangledWannier1D_abs_le a k₀ N q)
        (momentumDisentangledWannier1DDeriv_abs_le hk₀ N q) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hm : AEStronglyMeasurable h volume := by
      have hW_meas : Measurable (momentumDisentangledWannier1D a k₀ N) := hcontW.measurable
      have hd_meas : Measurable (momentumDisentangledWannier1DDeriv a k₀ N) :=
        momentumDisentangledWannier1DDeriv_measurable a k₀ N
      exact ((Continuous.measurable (by fun_prop)).mul
        (Complex.measurable_ofReal.comp (hW_meas.mul hd_meas))).aestronglyMeasurable
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀))
      ?_ ?_
    · refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := amp * (amp * α))).mono'
        hm.restrict ?_
      filter_upwards with q
      exact hbdd q
    · exact Filter.Eventually.of_forall fun q hq ↦ hsupp q hq
  have heq_I : ∫ q : ℝ, h q = ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), h q := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
  have hsplit : ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), h q =
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), h q) +
        (∫ q in (-Q₀ + k₀)..(Q₀ - k₀), h q) +
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀), h q) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_prod.intervalIntegrable (a := -Q₀ - k₀) (b := -Q₀ + k₀))
      (hint_prod.intervalIntegrable (a := -Q₀ + k₀) (b := Q₀ - k₀))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_prod.intervalIntegrable (a := -Q₀ - k₀) (b := Q₀ - k₀))
      (hint_prod.intervalIntegrable (a := Q₀ - k₀) (b := Q₀ + k₀))).symm
    have hlim : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
    rw [hlim, h2, h1]
  have hmid0 : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), h q = 0 := by
    have heq_ae : ∀ᵐ q ∂volume, q ∈ Set.uIoc (-Q₀ + k₀) (Q₀ - k₀) → h q = 0 := by
      refine Filter.Eventually.of_forall fun q hq ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun hm ↦ by linarith [hq.1, hm.2]
      have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun hm ↦ by linarith [hq.2, hm.1]
      have hd0 : momentumDisentangledWannier1DDeriv a k₀ N q = 0 :=
        momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr
      simp only [h, hd0, mul_zero, Complex.ofReal_zero]
    rw [intervalIntegral.integral_congr_ae heq_ae, intervalIntegral.integral_zero]
  have hsymm_sh :
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), h q) + (∫ q in (Q₀ - k₀)..(Q₀ + k₀), h q) =
      (2 * Complex.I : ℂ) * ∫ q in (Q₀ - k₀)..(Q₀ + k₀),
        (Real.sin (q * δ) : ℂ) * ((momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ) := by
    have hneg : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), h q =
        ∫ q in (Q₀ - k₀)..(Q₀ + k₀), h (-q) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := Q₀ - k₀) (b := Q₀ + k₀) h
      have hl : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
      have hr : -(Q₀ - k₀) = -Q₀ + k₀ := by ring
      rw [hl, hr] at hcomp
      exact hcomp.symm
    have hint_neg_ii : IntervalIntegrable (fun q : ℝ ↦ h (-q)) volume (Q₀ - k₀) (Q₀ + k₀) := by
      have hc := (hint_prod.intervalIntegrable
        (a := (-1 : ℝ) * (Q₀ - k₀)) (b := (-1 : ℝ) * (Q₀ + k₀))).comp_mul_left (c := -1)
      rw [show Q₀ - k₀ = ((-1 : ℝ) * (Q₀ - k₀)) / (-1) by ring,
        show Q₀ + k₀ = ((-1 : ℝ) * (Q₀ + k₀)) / (-1) by ring]
      simpa only [neg_one_mul] using hc
    rw [hneg, ← intervalIntegral.integral_add hint_neg_ii
      (hint_prod.intervalIntegrable (a := Q₀ - k₀) (b := Q₀ + k₀))]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    have hexp_diff :
        Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) -
          Complex.exp (Complex.I * -(q : ℂ) * (δ : ℂ)) =
        2 * Complex.I * (Real.sin (q * δ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (q : ℂ) * (δ : ℂ)) =
          Complex.exp (((q * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * -(q : ℂ) * (δ : ℂ)) =
          Complex.exp (((-(q * δ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_sub_neg_mul_I']
    simp only [h, h_even_odd q, Complex.ofReal_neg]
    rw [show ∀ x y z : ℂ, x * -z + y * z = (y - x) * z from fun x y z ↦ by ring, hexp_diff]
    ring
  have hθ_step :
      (2 * Complex.I : ℂ) * Complex.I * ∫ q in (Q₀ - k₀)..(Q₀ + k₀),
        (Real.sin (q * δ) : ℂ) * ((momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ) =
      (((a / (2 * Real.pi * (N : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) *
        (Real.sin (Q₀ * δ) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin (2 * θ) : ℂ) *
            Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)) := by
    have heq_ae : ∀ᵐ q ∂volume, q ∈ Set.uIoc (Q₀ - k₀) (Q₀ + k₀) →
        (Real.sin (q * δ) : ℂ) * ((momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ) =
        ((-amp ^ 2 * α / 2 : ℝ) : ℂ) *
          ((Real.sin (q * δ) * Real.sin (2 * α * (q - Q₀ + k₀)) : ℝ) : ℂ) := by
      have hne1 : ∀ᵐ q ∂volume, q ≠ Q₀ + k₀ := ae_iff.mpr (by simp)
      filter_upwards [hne1] with q hq_ne hq
      rw [Set.uIoc_of_le (by linarith)] at hq
      have hmem : q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := ⟨hq.1, lt_of_le_of_ne hq.2 hq_ne⟩
      rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hmem.1.le hmem.2.le,
        momentumDisentangledWannier1DDeriv_eq_right hQ hmem]
      have h2 := Real.sin_two_mul (α * (q - Q₀ + k₀))
      have hmul : 2 * α * (q - Q₀ + k₀) = 2 * (α * (q - Q₀ + k₀)) := by ring
      rw [hmul, h2]
      dsimp only [amp, Q₀, α]
      push_cast; ring
    rw [intervalIntegral.integral_congr_ae heq_ae, intervalIntegral.integral_const_mul]
    have hθ_change :
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀),
          ((Real.sin (q * δ) * Real.sin (2 * α * (q - Q₀ + k₀)) : ℝ) : ℂ)) =
        ((α⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin (((Q₀ - k₀) + θ / α) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) := by
      have heq_q : (fun q : ℝ ↦ ((Real.sin (q * δ) *
            Real.sin (2 * α * (q - Q₀ + k₀)) : ℝ) : ℂ)) =
          fun q : ℝ ↦ ((Real.sin (((q - (Q₀ - k₀)) + (Q₀ - k₀)) * δ) *
            Real.sin (2 * α * (q - (Q₀ - k₀))) : ℝ) : ℂ) := by
        ext q; ring_nf
      rw [heq_q]
      have hsub' := intervalIntegral.integral_comp_sub_right (a := Q₀ - k₀) (b := Q₀ + k₀)
        (fun s : ℝ ↦ ((Real.sin ((s + (Q₀ - k₀)) * δ) * Real.sin (2 * α * s) : ℝ) : ℂ))
        (Q₀ - k₀)
      have hql : Q₀ - k₀ - (Q₀ - k₀) = 0 := by ring
      have hqr : Q₀ + k₀ - (Q₀ - k₀) = 2 * k₀ := by ring
      rw [hql, hqr] at hsub'
      rw [hsub']
      have hα_ne : α ≠ 0 := by positivity
      have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * k₀)
        (fun θ : ℝ ↦ ((Real.sin ((θ / α + (Q₀ - k₀)) * δ) * Real.sin (2 * θ) : ℝ) : ℂ)) hα_ne
      have ha0 : α * 0 = 0 := by ring
      have hb0 : α * (2 * k₀) = Real.pi / 2 := by
        dsimp only [α]; field_simp [hk₀.ne']; ring
      rw [ha0, hb0] at hscale
      have hfn_scale :
          (fun s : ℝ ↦ ((Real.sin ((s + (Q₀ - k₀)) * δ) * Real.sin (2 * α * s) : ℝ) : ℂ)) =
          fun s : ℝ ↦ ((Real.sin (((α * s) / α + (Q₀ - k₀)) * δ) *
            Real.sin (2 * (α * s)) : ℝ) : ℂ) := by
        ext s
        have : (α * s) / α = s := mul_div_cancel_left₀ s hα_ne
        rw [this]
        ring_nf
      rw [hfn_scale, hscale, Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring_nf
    rw [hθ_change]
    have hodd_θ :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) = 0 := by
      have hsym := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun θ : ℝ ↦ ((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ))
        (Real.pi / 2)
      have hl : Real.pi / 2 - Real.pi / 2 = 0 := sub_self _
      have hr : Real.pi / 2 - 0 = Real.pi / 2 := sub_zero _
      rw [hl, hr] at hsym
      have heq_neg :
          (fun θ : ℝ ↦ ((Real.sin (((Real.pi / 2 - θ) / α - k₀) * δ) *
            Real.sin (2 * (Real.pi / 2 - θ)) : ℝ) : ℂ)) =
          fun θ : ℝ ↦ -((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) := by
        ext θ
        have h1 : ((Real.pi / 2 - θ) / α - k₀) * δ = -((θ / α - k₀) * δ) := by
          dsimp only [α]
          field_simp [Real.pi_ne_zero]
          ring
        have h2 : 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ := by ring
        rw [h1, h2, Real.sin_neg, Real.sin_pi_sub]
        push_cast; ring
      rw [heq_neg, intervalIntegral.integral_neg] at hsym
      have h2eq :
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ)) +
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ)) = 0 :=
        eq_neg_iff_add_eq_zero.mp hsym.symm
      exact add_self_eq_zero.mp h2eq
    have hsplit_sin :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin (((Q₀ - k₀) + θ / α) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) =
        (Real.sin (Q₀ * δ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.cos ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) := by
      have hdecomp :
          (fun θ : ℝ ↦ ((Real.sin (((Q₀ - k₀) + θ / α) * δ) * Real.sin (2 * θ) : ℝ) : ℂ)) =
          fun θ : ℝ ↦
            (Real.sin (Q₀ * δ) : ℂ) * ((Real.cos ((θ / α - k₀) * δ) *
              Real.sin (2 * θ) : ℝ) : ℂ) +
            (Real.cos (Q₀ * δ) : ℂ) * ((Real.sin ((θ / α - k₀) * δ) *
              Real.sin (2 * θ) : ℝ) : ℂ) := by
        ext θ
        have harg : ((Q₀ - k₀) + θ / α) * δ = Q₀ * δ + (θ / α - k₀) * δ := by ring
        rw [harg, Real.sin_add]
        push_cast; ring
      rw [hdecomp, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hodd_θ, mul_zero, add_zero]
    have hcos_to_exp :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.cos ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Real.sin (2 * θ) : ℂ) *
              Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)) := by
      have heq_phase :
          Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) *
            ∫ θ in (0 : ℝ)..(Real.pi / 2),
              (Real.sin (2 * θ) : ℂ) *
                Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Real.sin (2 * θ) : ℂ) *
              Complex.exp (((((θ / α - k₀) * δ : ℝ) : ℂ)) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        dsimp only [α]
        push_cast
        field_simp [Real.pi_ne_zero]
        ring
      rw [heq_phase]
      have hdecomp_exp :
          (fun θ : ℝ ↦ (Real.sin (2 * θ) : ℂ) *
              Complex.exp (((((θ / α - k₀) * δ : ℝ) : ℂ)) * Complex.I)) =
          fun θ : ℝ ↦
            ((Real.cos ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) +
            Complex.I * ((Real.sin ((θ / α - k₀) * δ) * Real.sin (2 * θ) : ℝ) : ℂ) := by
        ext θ
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hdecomp_exp, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, hodd_θ, mul_zero, add_zero]
    rw [hsplit_sin, hcos_to_exp]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hamp_sq : (amp ^ 2 : ℂ) = ((a / (2 * Real.pi * (N : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ a / (2 * Real.pi * (N : ℝ)))
    rw [show (2 * Complex.I : ℂ) * Complex.I * (((-amp ^ 2 * α / 2 : ℝ) : ℂ) *
          (((α⁻¹ : ℝ) : ℂ) * ((Real.sin (Q₀ * δ) : ℂ) *
            (Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * θ) : ℂ) *
                Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)))))) =
        (-Complex.I ^ 2 * (amp ^ 2 : ℂ) * ((α : ℂ) * (α : ℂ)⁻¹)) *
          Complex.exp (-Complex.I * (k₀ : ℂ) * (δ : ℂ)) * (Real.sin (Q₀ * δ) : ℂ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * θ) : ℂ) *
            Complex.exp (Complex.I * ((4 * k₀ * δ / Real.pi : ℝ) : ℂ) * (θ : ℂ)) by
      push_cast; ring]
    rw [Complex.I_sq, mul_inv_cancel₀ hα_ne, hamp_sq]; ring
  change Complex.I * ∫ q : ℝ, h q = _
  rw [heq_I, hsplit, hmid0, add_zero, hsymm_sh, ← mul_assoc, mul_comm Complex.I (2 * Complex.I)]
  exact hθ_step

/-- Exact reduction of the shift position integral $\langle \ell | \hat{x} | 0 \rangle$ to the
combined shoulder integral (Eq. (21), restoring the dimensionally consistent factor $\ell\Delta$ in
$e^{i \frac{4 k_0 \ell \Delta}{\pi}\theta}$; for $\ell \in \mathbb{Z}$ both forms equal $0 = 0$
since $\sin(\ell\pi) = 0$):
$\langle \ell | \hat{x} | 0 \rangle = \frac{a}{2\pi N} e^{-i k_0 \ell \Delta} \sin(\ell \pi)
\int_{0}^{\pi/2} \sin(2\theta)\, e^{i \frac{4 k_0 \ell \Delta}{\pi}\theta}\,d\theta$. -/
theorem disentangledPositionShift_eq_shoulder_integral {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) :
    (Complex.I * ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * ((ℓ : ℝ) *
          reducedSpacing1D a N : ℂ)) *
        ((momentumDisentangledWannier1D a k₀ N q *
          momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)) =
      (((a / (2 * Real.pi * (N : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k₀ : ℂ) * ((ℓ : ℝ) * reducedSpacing1D a N : ℂ)) *
        (Real.sin ((ℓ : ℝ) * Real.pi) : ℂ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin (2 * θ) : ℂ) *
            Complex.exp (Complex.I * ((4 * k₀ * ((ℓ : ℝ) * reducedSpacing1D a N) /
              Real.pi : ℝ) : ℂ) * (θ : ℂ)) := by
  have hgen := disentangledPositionShift_real_eq_shoulder_integral ha hk₀ hN hQ
    ((ℓ : ℝ) * reducedSpacing1D a N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hQδ : ((N : ℝ) * Real.pi / a) * ((ℓ : ℝ) * reducedSpacing1D a N) = (ℓ : ℝ) * Real.pi := by
    rw [reducedSpacing1D_def]
    field_simp [ha.ne', hN_pos.ne']
  simpa [hQδ] using hgen

/-- Diagonalization of the projected position operator in the 1D disentangled vacuum Wannier
basis (Eq. (22)): $\langle m | \hat{x} | n \rangle = n \Delta \delta_{mn}$. -/
theorem disentangledPositionMatrixElement_eq {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    disentangledPositionMatrixElement a k₀ N m n =
      if m = n then (n : ℂ) * (reducedSpacing1D a N : ℂ) else 0 := by
  rw [disentangledPositionMatrixElement_shift]
  have horth := disentangledWannier1D_orthonormal ha hk₀ hN hQ (m - n) 0
  have hsh := disentangledPositionShift_eq_shoulder_integral ha hk₀ hN hQ (m - n)
  have hsin_zero : Real.sin (((m - n : ℤ) : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi (m - n)
  rw [horth, hsh, hsin_zero]
  by_cases hmn : m = n
  · simp [hmn]
  · have hne : m - n ≠ 0 := sub_ne_zero.mpr hmn
    simp [hmn, hne]

/-- Vanishing of the gauge-dependent off-diagonal spread $\tilde{\Omega}_{\mathrm{off}} = 0$
for the 1D disentangled vacuum Wannier functions: every off-diagonal projected position matrix
element ($m \neq n$) vanishes identically. -/
theorem disentangledOffDiagonalSpread_eq_zero {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hN : 1 ≤ N) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a)
    {m n : ℤ} (hmn : m ≠ n) :
    ‖disentangledPositionMatrixElement a k₀ N m n‖ ^ 2 = 0 := by
  rw [disentangledPositionMatrixElement_eq ha hk₀ hN hQ m n, ite_eq_right (fun h ↦ absurd h hmn),
    norm_zero, zero_pow (by norm_num)]

/-- Equivalence between `disentangledPositionMatrixElement` and the momentum-space derivative
integral $\langle m | \hat{x} | n \rangle = i \int_{\mathbb{R}} \overline{\widetilde{W}_m(q)}\,
\partial_q \widetilde{W}_n(q)\,dq$ (Eqs. (16) and (19)--(20)). -/
theorem disentangledPositionMatrixElement_eq_momentumDerivIntegral {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    disentangledPositionMatrixElement a k₀ N m n =
      Complex.I * ∫ q : ℝ,
        star (translatedMomentumWannier1D a k₀ N m q) *
          translatedMomentumWannier1DDeriv a k₀ N n q := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  let α := Real.pi / (4 * k₀)
  let f₁ : ℝ → ℂ := fun q ↦
    star (translatedMomentumWannier1D a k₀ N m q) * translatedMomentumWannier1D a k₀ N n q
  let f₂ : ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * (q : ℂ) * (((m - n : ℤ) : ℝ) * reducedSpacing1D a N : ℂ)) *
      ((momentumDisentangledWannier1D a k₀ N q *
        momentumDisentangledWannier1DDeriv a k₀ N q : ℝ) : ℂ)
  have hcontW := momentumDisentangledWannier1D_continuous ha hk₀ hQ
  have hsuppW : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) →
      momentumDisentangledWannier1D a k₀ N q = 0 := fun q hq ↦
    momentumDisentangledWannier1D_support a k₀ N ha hk₀ (by
      by_contra hlt; push Not at hlt; exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩)
  have hT : ∀ ℓ : ℤ, translatedMomentumWannier1D a k₀ N ℓ = fun q : ℝ ↦
      Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        (momentumDisentangledWannier1D a k₀ N q : ℂ) :=
    fun ℓ ↦ funext (translatedMomentumWannier1D_def a k₀ N ℓ)
  have hint₁ : Integrable f₁ volume := by
    have hcontT : ∀ ℓ : ℤ, Continuous (translatedMomentumWannier1D a k₀ N ℓ) := fun ℓ ↦ by
      rw [hT ℓ]; exact Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp hcontW)
    exact (((hcontT m).star.mul (hcontT n)).integrableOn_Icc (a := -(Q₀ + k₀))
      (b := Q₀ + k₀)).integrable_of_ae_notMem_eq_zero
      (Filter.Eventually.of_forall fun q hq ↦ by simp [hT, hsuppW q hq])
  have hint₂ : Integrable f₂ volume := by
    have hm : AEStronglyMeasurable f₂ volume :=
      ((Continuous.measurable (by fun_prop)).mul (Complex.measurable_ofReal.comp
        (hcontW.measurable.mul
          (momentumDisentangledWannier1DDeriv_measurable a k₀ N)))).aestronglyMeasurable
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀))
      ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := amp * (amp * α))).mono'
        hm.restrict (Filter.Eventually.of_forall fun q ↦ ?_))
      (Filter.Eventually.of_forall fun q hq ↦ by simp [f₂, hsuppW q hq])
    rw [norm_mul, show Complex.I * (q : ℂ) * (((m - n : ℤ) : ℝ) * reducedSpacing1D a N : ℂ) =
        ((q * (((m - n : ℤ) : ℝ) * reducedSpacing1D a N) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (momentumDisentangledWannier1D_abs_le a k₀ N q)
      (momentumDisentangledWannier1DDeriv_abs_le hk₀ N q) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hfun : (fun q : ℝ ↦ star (translatedMomentumWannier1D a k₀ N m q) *
        translatedMomentumWannier1DDeriv a k₀ N n q) =
      fun q : ℝ ↦ (-Complex.I * (n : ℂ) * (reducedSpacing1D a N : ℂ)) * f₁ q + f₂ q := by
    ext q
    simp only [f₁, f₂, translatedMomentumWannier1D_def, translatedMomentumWannier1DDeriv_def,
      star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hcm : (starRingEnd ℂ) (-Complex.I * (q : ℂ) * (m : ℂ) * (reducedSpacing1D a N : ℂ)) =
        Complex.I * (q : ℂ) * (m : ℂ) * (reducedSpacing1D a N : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hexp_mn : Complex.exp (Complex.I * (q : ℂ) * (m : ℂ) * (reducedSpacing1D a N : ℂ)) *
        Complex.exp (-Complex.I * (q : ℂ) * (n : ℂ) * (reducedSpacing1D a N : ℂ)) =
        Complex.exp (Complex.I * (q : ℂ) * (((m - n : ℤ) : ℝ) * reducedSpacing1D a N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hexp_mn ⊢
    rw [hcm, ← hexp_mn]
    ring
  rw [hfun, MeasureTheory.integral_add (hint₁.const_mul _) hint₂,
    MeasureTheory.integral_const_mul, mul_add, ← mul_assoc,
    show Complex.I * (-Complex.I * (n : ℂ) * (reducedSpacing1D a N : ℂ)) =
        (n : ℂ) * (reducedSpacing1D a N : ℂ) by
      rw [show Complex.I * (-Complex.I * (n : ℂ) * (reducedSpacing1D a N : ℂ)) =
        -(Complex.I ^ 2) * (n : ℂ) * (reducedSpacing1D a N : ℂ) by ring, Complex.I_sq]; ring]
  rfl

/-- Plancherel $L^2(\mathbb{R})$ inner-product identity for $L^1 \cap L^2$ functions. -/
private lemma integral_star_fourier_mul_fourier {g₁ g₂ : ℝ → ℂ}
    (hg₁_int : Integrable g₁ volume) (hg₁_lp : MemLp g₁ 2 volume)
    (hg₂_int : Integrable g₂ volume) (hg₂_lp : MemLp g₂ 2 volume) :
    ∫ x : ℝ, star ((𝓕 g₁) x) * (𝓕 g₂) x = ∫ ξ : ℝ, star (g₁ ξ) * g₂ ξ := by
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg₁_lp.toLp g₁)
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg₂_lp.toLp g₂)
  have hF₁_ae : (F₁ : ℝ → ℂ) =ᵐ[volume] 𝓕 g₁ := hg₁_int.coeFn_fourier_toLp hg₁_lp
  have hF₂_ae : (F₂ : ℝ → ℂ) =ᵐ[volume] 𝓕 g₂ := hg₂_int.coeFn_fourier_toLp hg₂_lp
  have hinner_lhs : inner ℂ F₁ F₂ = ∫ x : ℝ, star ((𝓕 g₁) x) * (𝓕 g₂) x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hF₁_ae, hF₂_ae] with x hx1 hx2
    simp only [RCLike.inner_apply, Complex.star_def, hx1, hx2, mul_comm]
  have hfour_eq : inner ℂ F₁ F₂ = inner ℂ (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂) :=
    Lp.inner_fourier_eq (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂)
  have hinner_rhs : inner ℂ (hg₁_lp.toLp g₁) (hg₂_lp.toLp g₂) =
      ∫ ξ : ℝ, star (g₁ ξ) * g₂ ξ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg₁_lp.coeFn_toLp, hg₂_lp.coeFn_toLp] with ξ hξ1 hξ2
    simp only [RCLike.inner_apply, Complex.star_def, hξ1, hξ2, mul_comm]
  rw [← hinner_lhs, hfour_eq, hinner_rhs]

private lemma scaled_integrable_memLp {f : ℝ → ℂ} {Q₀ k₀ C : ℝ} (c : ℂ) (hm : Measurable f)
    (hbd : ∀ q : ℝ, ‖f q‖ ≤ C) (hsupp : ∀ q : ℝ, Q₀ + k₀ ≤ |q| → f q = 0) :
    Integrable (fun v : ℝ ↦ c * f (-2 * Real.pi * v)) volume ∧
      MemLp (fun v : ℝ ↦ c * f (-2 * Real.pi * v)) 2 volume := by
  let g : ℝ → ℂ := fun v ↦ c * f (-2 * Real.pi * v)
  let R : ℝ := (Q₀ + k₀) / (2 * Real.pi)
  have hgm : AEStronglyMeasurable g volume := (measurable_const.mul
    (hm.comp (continuous_const.mul continuous_id').measurable)).aestronglyMeasurable
  have hg_bd : ∀ v : ℝ, ‖g v‖ ≤ ‖c‖ * C := fun v ↦ by
    dsimp only [g]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg _)
  have hg_supp : ∀ v : ℝ, v ∉ Set.Icc (-R) R → g v = 0 := fun v hv ↦ by
    have hv_abs : R ≤ |v| := not_lt.mp fun hlt ↦ hv ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    have harg : Q₀ + k₀ ≤ |-2 * Real.pi * v| := by
      rw [show (-2 * Real.pi * v : ℝ) = -(2 * Real.pi) * v by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith [show (2 * Real.pi) * R = Q₀ + k₀ by dsimp only [R]; field_simp [Real.pi_ne_zero],
        mul_le_mul_of_nonneg_left hv_abs (by positivity : 0 ≤ 2 * Real.pi)]
    simp only [g, hsupp _ harg, mul_zero]
  exact ⟨IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc (-R) R)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := ‖c‖ * C)).mono' hgm.restrict
        (Filter.Eventually.of_forall hg_bd))
      (Filter.Eventually.of_forall hg_supp),
    (memLp_two_iff_integrable_sq_norm hgm).mpr
      (IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc (-R) R)
        ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (‖c‖ * C) ^ 2)).mono'
          ((continuous_pow 2).comp_aestronglyMeasurable hgm.norm).restrict
          (Filter.Eventually.of_forall fun v ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd v) 2))
        (Filter.Eventually.of_forall fun v hv ↦ by simp [hg_supp v hv]))⟩

private lemma integral_comp_neg_two_pi (h : ℝ → ℂ) :
    ∫ v : ℝ, h (-2 * Real.pi * v) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ q : ℝ, h q := by
  rw [MeasureTheory.Measure.integral_comp_mul_left h (-2 * Real.pi),
    show |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) by
      rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_inv, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div], Complex.real_smul]

private lemma fourier_scaled_neg_two_pi (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    (𝓕 (fun v : ℝ ↦ (c * Real.sqrt (2 * Real.pi)) * f (-2 * Real.pi * v))) x =
      (c / Real.sqrt (2 * Real.pi)) *
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * f q := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) := by
    exact_mod_cast (show Real.sqrt (2 * Real.pi) * (1 / (2 * Real.pi)) =
        1 / Real.sqrt (2 * Real.pi) by
      field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr h2pi_pos).ne']; exact Real.sq_sqrt h2pi_pos.le)
  rw [Real.fourier_real_eq_integral_exp_smul, show (fun v : ℝ ↦ Complex.exp
        (↑(-2 * Real.pi * v * x) * Complex.I) • ((c * Real.sqrt (2 * Real.pi)) *
          f (-2 * Real.pi * v))) = fun v : ℝ ↦ (c * Real.sqrt (2 * Real.pi)) *
        (Complex.exp (Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) *
          f (-2 * Real.pi * v)) by
      ext v; rw [smul_eq_mul, show Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) =
        Complex.exp (Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) by
          congr 1; push_cast; ring]; ring,
    MeasureTheory.integral_const_mul, integral_comp_neg_two_pi
      (fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * f q),
    ← mul_assoc, mul_assoc c, hc]; ring

private lemma inner_scaled_neg_two_pi (f g : ℝ → ℂ) (c : ℂ) :
    ∫ v : ℝ, star ((Real.sqrt (2 * Real.pi) : ℂ) * f (-2 * Real.pi * v)) *
        ((c * Real.sqrt (2 * Real.pi)) * g (-2 * Real.pi * v)) =
      c * ∫ q : ℝ, star (f q) * g q := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt h2pi_pos.le
  have h1 : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_one_div_cancel h2pi_pos.ne'
  rw [show (fun v : ℝ ↦ star ((Real.sqrt (2 * Real.pi) : ℂ) * f (-2 * Real.pi * v)) *
          ((c * Real.sqrt (2 * Real.pi)) * g (-2 * Real.pi * v))) = fun v : ℝ ↦
        (c * ((2 * Real.pi : ℝ) : ℂ)) * (star (f (-2 * Real.pi * v)) * g (-2 * Real.pi * v)) by
      ext v; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; rw [← hsq]; ring,
    MeasureTheory.integral_const_mul,
    integral_comp_neg_two_pi (fun q : ℝ ↦ star (f q) * g q), ← mul_assoc, mul_assoc c, h1,
    mul_one]

private lemma norm_exp_neg_I_phase (a : ℝ) (N : ℕ) (ℓ : ℤ) (q : ℝ) :
    ‖Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ))‖ = 1 := by
  rw [show -Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ) =
      (((-(q * (ℓ : ℝ) * reducedSpacing1D a N) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private noncomputable def scaledMomentumW (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (v : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * translatedMomentumWannier1D a k₀ N ℓ (-2 * Real.pi * v)

private noncomputable def scaledMomentumWDeriv (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (v : ℝ) : ℂ :=
  (Complex.I * Real.sqrt (2 * Real.pi)) *
    translatedMomentumWannier1DDeriv a k₀ N ℓ (-2 * Real.pi * v)

private lemma gW_spec {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) :
    Integrable (scaledMomentumW a k₀ N ℓ) volume ∧ MemLp (scaledMomentumW a k₀ N ℓ) 2 volume ∧
      ∀ x : ℝ, (𝓕 (scaledMomentumW a k₀ N ℓ)) x =
        (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ) := by
  have hil := scaled_integrable_memLp (Q₀ := (N : ℝ) * Real.pi / a) (k₀ := k₀)
    (C := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))) (Real.sqrt (2 * Real.pi) : ℂ)
    (translatedMomentumWannier1D_continuous ha hk₀ hQ ℓ).measurable
    (fun q ↦ by rw [translatedMomentumWannier1D_def, norm_mul, norm_exp_neg_I_phase, one_mul,
      Complex.norm_real, Real.norm_eq_abs]; exact momentumDisentangledWannier1D_abs_le a k₀ N q)
    (fun q hq ↦ by simp [translatedMomentumWannier1D_def,
      momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq])
  refine ⟨hil.1, hil.2, fun x ↦ ?_⟩
  have h := fourier_scaled_neg_two_pi (translatedMomentumWannier1D a k₀ N ℓ) 1 x
  rw [one_mul] at h; exact h.trans (fourier_inv_translatedMomentumWannier1D ha hk₀ hQ ℓ x)

private lemma gD_spec {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) :
    Integrable (scaledMomentumWDeriv a k₀ N ℓ) volume ∧
      MemLp (scaledMomentumWDeriv a k₀ N ℓ) 2 volume ∧
      ∀ x : ℝ, (𝓕 (scaledMomentumWDeriv a k₀ N ℓ)) x =
        (x : ℂ) * (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ) := by
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hm : Measurable (translatedMomentumWannier1DDeriv a k₀ N ℓ) := by
    rw [funext (translatedMomentumWannier1DDeriv_def a k₀ N ℓ)]
    exact (Continuous.measurable (by fun_prop)).mul
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (momentumDisentangledWannier1D_continuous ha hk₀ hQ).measurable)).add
        (Complex.continuous_ofReal.measurable.comp
          (momentumDisentangledWannier1DDeriv_measurable a k₀ N)))
  have hil := scaled_integrable_memLp (Q₀ := (N : ℝ) * Real.pi / a) (k₀ := k₀)
    (C := |(ℓ : ℝ) * reducedSpacing1D a N| * amp + amp * (Real.pi / (4 * k₀)))
    (Complex.I * Real.sqrt (2 * Real.pi)) hm
    (fun q ↦ by
      rw [translatedMomentumWannier1DDeriv_def, norm_mul, norm_exp_neg_I_phase, one_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact momentumDisentangledWannier1DDeriv_abs_le hk₀ N q))
      rw [show -Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ) =
          (-Complex.I) * (((ℓ : ℝ) * reducedSpacing1D a N : ℝ) : ℂ) by push_cast; ring,
        norm_mul, neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (momentumDisentangledWannier1D_abs_le a k₀ N q)
        (abs_nonneg _))
    (fun q hq ↦ by simp [translatedMomentumWannier1DDeriv_def,
      momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq,
      momentumDisentangledWannier1DDeriv_support a k₀ N ha hq])
  exact ⟨hil.1, hil.2, fun x ↦ (fourier_scaled_neg_two_pi
    (translatedMomentumWannier1DDeriv a k₀ N ℓ) Complex.I x).trans
    (fourier_inv_translatedMomentumWannier1DDeriv ha hk₀ hQ ℓ x)⟩

private lemma one_le_of_le_pi_div {a k₀ : ℝ} {N : ℕ}
    (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) : 1 ≤ N := by
  by_contra hlt; have hN0 : N = 0 := by omega
  rw [hN0, Nat.cast_zero, zero_mul, zero_div] at hQ; linarith

/-- Real-space $L^2(\mathbb{R})$ orthonormality of the 1D disentangled vacuum Wannier functions
$W(x - m\Delta)$ via Plancherel's theorem and momentum-space orthonormality (Eq. (18)). -/
theorem disentangledWannier1D_real_orthonormal {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    ∫ x : ℝ, disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
        disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) =
      if m = n then 1 else 0 := by
  have hN := one_le_of_le_pi_div hk₀ hQ
  obtain ⟨hm_int, hm_lp, hm_F⟩ := gW_spec ha hk₀ hQ m
  obtain ⟨hn_int, hn_lp, hn_F⟩ := gW_spec ha hk₀ hQ n
  have hplanch := integral_star_fourier_mul_fourier hm_int hm_lp hn_int hn_lp
  have hlhs : ∫ x : ℝ, star ((𝓕 (scaledMomentumW a k₀ N m)) x) *
        (𝓕 (scaledMomentumW a k₀ N n)) x =
      ((∫ x : ℝ, disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
        disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) : ℝ) : ℂ) :=
    (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      rw [hm_F x, hn_F x]; simp)).trans (_root_.integral_ofReal (𝕜 := ℂ))
  have hrhs : ∫ ξ : ℝ, star (scaledMomentumW a k₀ N m ξ) * scaledMomentumW a k₀ N n ξ =
      if m = n then (1 : ℂ) else 0 := by
    have h := inner_scaled_neg_two_pi (translatedMomentumWannier1D a k₀ N m)
      (translatedMomentumWannier1D a k₀ N n) 1
    simp only [one_mul] at h
    exact h.trans (disentangledWannier1D_orthonormal ha hk₀ hN hQ m n)
  rw [hlhs, hrhs] at hplanch
  by_cases hmn : m = n <;> simp only [hmn, ↓reduceIte] at hplanch ⊢ <;>
    exact Complex.ofReal_inj.mp hplanch

/-- Real-space projected position matrix elements $\int_{\mathbb{R}} x\,W(x - m\Delta)\,
W(x - n\Delta)\,dx = n\Delta\,\delta_{mn}$ via Plancherel's theorem and derivative Fourier
inversion, avoiding direct $x W \in L^1(\mathbb{R})$ integrability (Eq. (22)). -/
theorem disentangledWannier1D_real_position_matrixElement_eq {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (m n : ℤ) :
    ∫ x : ℝ, x * disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
        disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) =
      if m = n then (n : ℝ) * reducedSpacing1D a N else 0 := by
  have hN := one_le_of_le_pi_div hk₀ hQ
  obtain ⟨hm_int, hm_lp, hm_F⟩ := gW_spec ha hk₀ hQ m
  obtain ⟨hn_int, hn_lp, hn_F⟩ := gD_spec ha hk₀ hQ n
  have hplanch := integral_star_fourier_mul_fourier hm_int hm_lp hn_int hn_lp
  have hlhs : ∫ x : ℝ, star ((𝓕 (scaledMomentumW a k₀ N m)) x) *
        (𝓕 (scaledMomentumWDeriv a k₀ N n)) x =
      ((∫ x : ℝ, x * disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
        disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) : ℝ) : ℂ) :=
    (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      rw [hm_F x, hn_F x]; simp; ring)).trans (_root_.integral_ofReal (𝕜 := ℂ))
  have hrhs : ∫ v : ℝ, star (scaledMomentumW a k₀ N m v) * scaledMomentumWDeriv a k₀ N n v =
      disentangledPositionMatrixElement a k₀ N m n := by
    rw [disentangledPositionMatrixElement_eq_momentumDerivIntegral ha hk₀ hQ m n]
    exact inner_scaled_neg_two_pi (translatedMomentumWannier1D a k₀ N m)
      (translatedMomentumWannier1DDeriv a k₀ N n) Complex.I
  rw [hlhs, hrhs, disentangledPositionMatrixElement_eq ha hk₀ hN hQ m n] at hplanch
  by_cases hmn : m = n
  · simp only [hmn, ↓reduceIte] at hplanch ⊢
    exact Complex.ofReal_inj.mp (hplanch.trans (by push_cast; rfl))
  · simp only [hmn, ↓reduceIte] at hplanch ⊢
    exact Complex.ofReal_inj.mp hplanch

/-- Non-vacuity witness for the 1D disentangled vacuum Wannier construction at non-degenerate
parameters $a = 2$, $N = 2$, $k_0 = \pi / 2$ ($Q_0 = \pi > k_0$, $\Delta = 1$): jointly verifies
Fourier inversion, momentum- and real-space $L^2(\mathbb{R})$ orthonormality, diagonal and
off-diagonal projected position matrix elements (both momentum- and real-space),
$\tilde{\Omega}_{\mathrm{off}} = 0$, and finite second moment. -/
theorem disentangledWannier1D_joint_satisfiability :
    let a : ℝ := 2
    let N : ℕ := 2
    let k₀ : ℝ := Real.pi / 2
    0 < a ∧ 0 < k₀ ∧ 1 ≤ N ∧ k₀ ≤ (N : ℝ) * Real.pi / a ∧ reducedSpacing1D a N = 1 ∧
      (∀ (ℓ : ℤ) (x : ℝ), (1 / Real.sqrt (2 * Real.pi) : ℂ) *
          ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
            translatedMomentumWannier1D a k₀ N ℓ q =
        (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ)) ∧
      (∀ m n : ℤ, (∫ q : ℝ, star (translatedMomentumWannier1D a k₀ N m q) *
          translatedMomentumWannier1D a k₀ N n q) = if m = n then (1 : ℂ) else 0) ∧
      (∀ m n : ℤ,
        ∫ x : ℝ, disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
            disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) =
          if m = n then 1 else 0) ∧
      (∀ m n : ℤ, disentangledPositionMatrixElement a k₀ N m n =
        if m = n then (n : ℂ) * (reducedSpacing1D a N : ℂ) else 0) ∧
      (∀ m n : ℤ,
        ∫ x : ℝ, x * disentangledWannier1D a k₀ N (x - (m : ℝ) * reducedSpacing1D a N) *
            disentangledWannier1D a k₀ N (x - (n : ℝ) * reducedSpacing1D a N) =
          if m = n then (n : ℝ) * reducedSpacing1D a N else 0) ∧
      (∀ {m n : ℤ}, m ≠ n → ‖disentangledPositionMatrixElement a k₀ N m n‖ ^ 2 = 0) ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) volume := by
  intro a N k₀
  have ha : 0 < a := by norm_num
  have hk₀ : 0 < k₀ := by positivity
  have hN : 1 ≤ N := by decide
  have hQ : k₀ ≤ (N : ℝ) * Real.pi / a := by dsimp only [a, N, k₀]; linarith [Real.pi_pos]
  exact ⟨ha, hk₀, hN, hQ, by rw [reducedSpacing1D_def]; norm_num [a, N],
    fun ℓ x ↦ fourier_inv_translatedMomentumWannier1D ha hk₀ hQ ℓ x,
    fun m n ↦ disentangledWannier1D_orthonormal ha hk₀ hN hQ m n,
    fun m n ↦ disentangledWannier1D_real_orthonormal ha hk₀ hQ m n,
    fun m n ↦ disentangledPositionMatrixElement_eq ha hk₀ hN hQ m n,
    fun m n ↦ disentangledWannier1D_real_position_matrixElement_eq ha hk₀ hQ m n,
    fun {_ _} hne ↦ disentangledOffDiagonalSpread_eq_zero ha hk₀ hN hQ hne,
    disentangledWannier1D_finite_second_moment ha hk₀ hN⟩

end PositionMatrixElements

end Papers.arxiv_2603_14105
