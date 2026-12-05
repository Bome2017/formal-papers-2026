module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23857.TorusKernel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Expansion of the Torus Interaction Kernel and Geometric Coefficients

Formalizes the first derivative $\psi_\rho^{(1)}(1)$ of the $q$-digamma function, the local
Laurent/Taylor expansion of the Schottky--Klein kernel $K(e^z, \sqrt{\rho})$ and the torus
interaction kernel $F(e^{iw})$, the geometric correction coefficients $a(\rho), b(\rho)$ (and
complex equivalents $A(\rho) = i a(\rho), B(\rho) = i b(\rho)$), and sign/non-degeneracy bounds
on the intended parameter domain $\rho \in (e^{-6}, 1)$ including $\rho = e^{-\pi}$.

## Main declarations

* `qDigammaDeriv1Real`, `qDigammaDeriv1`: real and complex values of $\psi_\rho^{(1)}(1)$.
* `torusCoeffA`, `torusCoeffB`, `torusComplexCoeffA`, `torusComplexCoeffB`: real and complex
  geometric correction coefficients $a(\rho), b(\rho), A(\rho), B(\rho)$.
* `torusLocalF`, `torusLocalF_eq_complexCoeffs`, `torusLocalF_neg`: local interaction kernel
  $F_{\mathrm{loc}}(w) = -\frac{i}{2\pi w} + i a w + i b \overline{w}$ and oddness.
* `hasDerivAt_qDigamma_one`, `schottkyKleinKernel_exp_taylor`,
  `torusInteractionF_exp_asymptotics`: $\psi_\rho'(1) = \psi_\rho^{(1)}(1)$ and small-$z$ /
  small-$w$ local expansions.
* `qDigammaDeriv1Real_pos`, `torusCoeffB_pos`, `torusCoeffA_neg_of_exp_neg_six_lt`,
  `torusCoeffA_ne_torusCoeffB_of_exp_neg_six_lt`, `torusHypergeomParamC_pos_of_exp_neg_six_lt`:
  positivity and sign/non-degeneracy properties on $(e^{-6}, 1)$.
* `exp_neg_pi_mem_Ioo`, `torusCoeffA_exp_neg_pi_neg`, `torusCoeffB_exp_neg_pi_pos`:
  concrete domain witnesses at $\rho = e^{-\pi}$.

## Source correspondence

* Section 4: local kernel expansion `\label{eq:binary_local_kernel}` and
  complex coefficients $A(\rho), B(\rho)$.
* Section 5: real local expansion `\label{eq:torus_local_expansion}` and
  coefficients $a(\rho), b(\rho)$.
* Appendix B: derivation of the small-$z$ expansion of $K(e^z, \sqrt{\rho})$.
* Appendix C: benchmark torus modulus $\rho = e^{-\pi}$.

## Formalization notes

None in this module; all statements match `arXiv:2604.23857v2` under standard Lean axioms.
-/

namespace Papers.arxiv_2604_23857

public section

open Complex Filter Topology

/-- Real-valued first derivative $\psi_\rho^{(1)}(1) = (\log \rho)^2 \sum_{n=0}^{\infty}
\frac{\rho^{n+1}}{(1 - \rho^{n+1})^2}$ of the $q$-digamma function at $z = 1$. -/
noncomputable def qDigammaDeriv1Real (ρ : ℝ) : ℝ :=
  (Real.log ρ) ^ 2 * ∑' n : ℕ, ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2

theorem qDigammaDeriv1Real_def :
    qDigammaDeriv1Real = fun ρ : ℝ ↦
      (Real.log ρ) ^ 2 * ∑' n : ℕ, ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2 := by
  rfl

@[simp]
theorem qDigammaDeriv1Real_apply (ρ : ℝ) :
    qDigammaDeriv1Real ρ =
      (Real.log ρ) ^ 2 * ∑' n : ℕ, ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2 := by
  rfl

/-- Complex-valued first derivative $\psi_\rho^{(1)}(1)$ of the $q$-digamma function at $z = 1$. -/
noncomputable def qDigammaDeriv1 (ρ : ℝ) : ℂ :=
  ((qDigammaDeriv1Real ρ : ℝ) : ℂ)

theorem qDigammaDeriv1_def :
    qDigammaDeriv1 = fun ρ : ℝ ↦ ((qDigammaDeriv1Real ρ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem qDigammaDeriv1_apply (ρ : ℝ) :
    qDigammaDeriv1 ρ = ((qDigammaDeriv1Real ρ : ℝ) : ℂ) := by
  rfl

/-- Anisotropic geometric correction coefficient $a(\rho)$ in the local expansion of $F$. -/
noncomputable def torusCoeffA (ρ : ℝ) : ℝ :=
  (Real.log ρ * (6 + Real.log ρ) - 24 * qDigammaDeriv1Real ρ) / (24 * Real.pi * (Real.log ρ) ^ 2)

theorem torusCoeffA_def :
    torusCoeffA = fun ρ : ℝ ↦
      (Real.log ρ * (6 + Real.log ρ) - 24 * qDigammaDeriv1Real ρ) /
        (24 * Real.pi * (Real.log ρ) ^ 2) := by
  rfl

@[simp]
theorem torusCoeffA_apply (ρ : ℝ) :
    torusCoeffA ρ =
      (Real.log ρ * (6 + Real.log ρ) - 24 * qDigammaDeriv1Real ρ) /
        (24 * Real.pi * (Real.log ρ) ^ 2) := by
  rfl

/-- Isotropic geometric correction coefficient $b(\rho) = -\frac{1}{4\pi\log\rho}$ in the local
expansion of $F$. -/
noncomputable def torusCoeffB (ρ : ℝ) : ℝ :=
  -1 / (4 * Real.pi * Real.log ρ)

theorem torusCoeffB_def :
    torusCoeffB = fun ρ : ℝ ↦ -1 / (4 * Real.pi * Real.log ρ) := by
  rfl

@[simp]
theorem torusCoeffB_apply (ρ : ℝ) :
    torusCoeffB ρ = -1 / (4 * Real.pi * Real.log ρ) := by
  rfl

/-- Complex anisotropic geometric coefficient
$A(\rho) = \frac{i}{24\pi\log^2\rho}[\log\rho(6 + \log\rho) - 24\psi_\rho^{(1)}(1)]$. -/
noncomputable def torusComplexCoeffA (ρ : ℝ) : ℂ :=
  Complex.I / (24 * Real.pi * ((Real.log ρ : ℝ) : ℂ) ^ 2) *
    (((Real.log ρ : ℝ) : ℂ) * (6 + ((Real.log ρ : ℝ) : ℂ)) - 24 * qDigammaDeriv1 ρ)

theorem torusComplexCoeffA_def :
    torusComplexCoeffA = fun ρ : ℝ ↦
      Complex.I / (24 * Real.pi * ((Real.log ρ : ℝ) : ℂ) ^ 2) *
        (((Real.log ρ : ℝ) : ℂ) * (6 + ((Real.log ρ : ℝ) : ℂ)) - 24 * qDigammaDeriv1 ρ) := by
  rfl

@[simp]
theorem torusComplexCoeffA_apply (ρ : ℝ) :
    torusComplexCoeffA ρ =
      Complex.I / (24 * Real.pi * ((Real.log ρ : ℝ) : ℂ) ^ 2) *
        (((Real.log ρ : ℝ) : ℂ) * (6 + ((Real.log ρ : ℝ) : ℂ)) - 24 * qDigammaDeriv1 ρ) := by
  rfl

/-- Complex isotropic geometric coefficient $B(\rho) = -\frac{i}{4\pi\log\rho}$. -/
noncomputable def torusComplexCoeffB (ρ : ℝ) : ℂ :=
  -Complex.I / (4 * Real.pi * ((Real.log ρ : ℝ) : ℂ))

theorem torusComplexCoeffB_def :
    torusComplexCoeffB = fun ρ : ℝ ↦ -Complex.I / (4 * Real.pi * ((Real.log ρ : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem torusComplexCoeffB_apply (ρ : ℝ) :
    torusComplexCoeffB ρ = -Complex.I / (4 * Real.pi * ((Real.log ρ : ℝ) : ℂ)) := by
  rfl

/-- Leading local interaction kernel $F_{\mathrm{loc}}(w) = -\frac{i}{2\pi w} + i a w +
i b \overline{w}$ on the flat torus. -/
noncomputable def torusLocalF (a b : ℝ) (w : ℂ) : ℂ :=
  -Complex.I / (2 * Real.pi * w) + Complex.I * (a : ℂ) * w + Complex.I * (b : ℂ) * star w

theorem torusLocalF_def :
    torusLocalF = fun (a b : ℝ) (w : ℂ) ↦
      -Complex.I / (2 * Real.pi * w) + Complex.I * (a : ℂ) * w + Complex.I * (b : ℂ) * star w := by
  rfl

@[simp]
theorem torusLocalF_apply (a b : ℝ) (w : ℂ) :
    torusLocalF a b w =
      -Complex.I / (2 * Real.pi * w) + Complex.I * (a : ℂ) * w + Complex.I * (b : ℂ) * star w := by
  rfl

/-- Complex anisotropic coefficient equals $i a(\rho)$. -/
theorem torusComplexCoeffA_eq_I_mul_torusCoeffA (ρ : ℝ) :
    torusComplexCoeffA ρ = Complex.I * (torusCoeffA ρ : ℂ) := by
  simp only [torusComplexCoeffA_apply, torusCoeffA_apply, qDigammaDeriv1_apply]
  push_cast
  ring

/-- Complex isotropic coefficient equals $i b(\rho)$. -/
theorem torusComplexCoeffB_eq_I_mul_torusCoeffB (ρ : ℝ) :
    torusComplexCoeffB ρ = Complex.I * (torusCoeffB ρ : ℂ) := by
  simp only [torusComplexCoeffB_apply, torusCoeffB_apply]
  push_cast
  ring

/-- Local interaction kernel in terms of the complex coefficients $A(\rho)$ and $B(\rho)$:
$F_{\mathrm{loc}}(w) = -\frac{i}{2\pi w} + A(\rho) w + B(\rho) \overline{w}$. -/
theorem torusLocalF_eq_complexCoeffs (ρ : ℝ) (w : ℂ) :
    torusLocalF (torusCoeffA ρ) (torusCoeffB ρ) w =
      -Complex.I / (2 * Real.pi * w) + torusComplexCoeffA ρ * w +
        torusComplexCoeffB ρ * star w := by
  rw [torusLocalF_apply, torusComplexCoeffA_eq_I_mul_torusCoeffA,
    torusComplexCoeffB_eq_I_mul_torusCoeffB]

/-- Oddness $F_{\mathrm{loc}}(-w) = -F_{\mathrm{loc}}(w)$ of the local torus interaction
kernel. -/
theorem torusLocalF_neg (a b : ℝ) (w : ℂ) :
    torusLocalF a b (-w) = -torusLocalF a b w := by
  simp only [torusLocalF_apply, star_neg]
  ring

/-! ### Derivative of $q$-Digamma at $z = 1$ and Appendix B Expansions -/

private lemma ofReal_cpow_eq_exp {ρ : ℝ} (hρ0 : 0 < ρ) (w : ℂ) :
    (ρ : ℂ) ^ w = Complex.exp (((Real.log ρ : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne'), Complex.ofReal_log hρ0.le,
    mul_comm]

private lemma ofReal_pow_eq_exp {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    (ρ : ℂ) ^ n = Complex.exp (((Real.log ρ : ℝ) : ℂ) * (n : ℂ)) := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.ofReal_log hρ0.le,
    Complex.exp_log (Complex.ofReal_ne_zero.mpr hρ0.ne')]

private lemma norm_ofReal_cpow_le_rpow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) {w : ℂ}
    (hw : 1 / 2 ≤ w.re) :
    ‖(ρ : ℂ) ^ ((n : ℂ) + w)‖ ≤ ρ ^ (1 / 2 : ℝ) * ρ ^ n := by
  rw [ofReal_cpow_eq_exp hρ0, Complex.norm_exp, mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_re, natCast_re]
  have hle : Real.log ρ * ((n : ℝ) + w.re) ≤ Real.log ρ * ((n : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonpos_left (by linarith) (Real.log_nonpos hρ0.le hρ1.le)
  calc
    Real.exp (Real.log ρ * ((n : ℝ) + w.re)) ≤ Real.exp (Real.log ρ * ((n : ℝ) + 1 / 2)) :=
      Real.exp_le_exp.mpr hle
    _ = Real.exp (Real.log ρ * (1 / 2 : ℝ)) * Real.exp (Real.log ρ * (n : ℝ)) := by
      rw [← Real.exp_add]
      ring_nf
    _ = ρ ^ (1 / 2 : ℝ) * ρ ^ n := by
      rw [← Real.rpow_def_of_pos hρ0, ← Real.rpow_def_of_pos hρ0, Real.rpow_natCast]

private lemma hasDerivAt_qDigamma_on_ball {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (1 : ℂ) (1 / 2)) :
    HasDerivAt (qDigamma ρ)
      (((Real.log ρ : ℝ) : ℂ) ^ 2 *
        ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) ^ 2) z := by
  set r := ρ ^ (1 / 2 : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hρ0 _
  have hr1 : r < 1 := Real.rpow_lt_one hρ0.le hρ1 (by norm_num)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set L : ℂ := ((Real.log ρ : ℝ) : ℂ)
  let g : ℕ → ℂ → ℂ := fun n w ↦ (ρ : ℂ) ^ ((n : ℂ) + w) / (1 - (ρ : ℂ) ^ ((n : ℂ) + w))
  let g' : ℕ → ℂ → ℂ := fun n w ↦ L * (ρ : ℂ) ^ ((n : ℂ) + w) / (1 - (ρ : ℂ) ^ ((n : ℂ) + w)) ^ 2
  let u : ℕ → ℝ := fun n ↦ (‖L‖ * r / (1 - r) ^ 2) * ρ ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (‖L‖ * r / (1 - r) ^ 2)
  have hre : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2), 1 / 2 ≤ w.re := fun w hw ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have habs : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_lt.mp (habs.trans_lt hw)).1]
  have hpow_bound : ∀ n : ℕ, ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2),
      ‖(ρ : ℂ) ^ ((n : ℂ) + w)‖ ≤ r * ρ ^ n :=
    fun n w hw ↦ norm_ofReal_cpow_le_rpow hρ0 hρ1 n (hre w hw)
  have hden_ne : ∀ n : ℕ, ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2),
      1 - (ρ : ℂ) ^ ((n : ℂ) + w) ≠ 0 := by
    intro n w hw h
    have hb := hpow_bound n w hw
    have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hlt1 : ‖(ρ : ℂ) ^ ((n : ℂ) + w)‖ < 1 :=
      hb.trans_lt ((mul_le_of_le_one_right hr0.le hρn1).trans_lt hr1)
    have h1 : (ρ : ℂ) ^ ((n : ℂ) + w) = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  have hg : ∀ n : ℕ, ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2), HasDerivAt (g n) (g' n w) w := by
    intro n w hw
    have hp : HasDerivAt (fun y : ℂ ↦ (ρ : ℂ) ^ ((n : ℂ) + y)) (L * (ρ : ℂ) ^ ((n : ℂ) + w)) w := by
      have h1 : HasDerivAt (fun y : ℂ ↦ (ρ : ℂ) ^ ((n : ℂ) + y))
          ((ρ : ℂ) ^ ((n : ℂ) + w) * L) w := by
        simpa [L, Complex.ofReal_log hρ0.le] using
          ((hasDerivAt_id w).const_add (n : ℂ)).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hρ0.ne'))
      simpa [mul_comm] using h1
    have hq : HasDerivAt (fun y : ℂ ↦ 1 - (ρ : ℂ) ^ ((n : ℂ) + y))
        (-(L * (ρ : ℂ) ^ ((n : ℂ) + w))) w := by
      simpa using hp.const_sub (1 : ℂ)
    refine (hp.div hq (hden_ne n w hw)).congr_deriv ?_
    simp only [g']
    ring
  have hg' : ∀ n : ℕ, ∀ w ∈ Metric.ball (1 : ℂ) (1 / 2), ‖g' n w‖ ≤ u n := by
    intro n w hw
    have hb := hpow_bound n w hw
    have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hlow : 1 - r ≤ ‖1 - (ρ : ℂ) ^ ((n : ℂ) + w)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ ((n : ℂ) + w))
      rw [norm_one] at htri
      linarith [mul_le_mul_of_nonneg_left hρn1 hr0.le]
    simp only [g', u, norm_div, norm_mul, norm_pow]
    calc
      ‖L‖ * ‖(ρ : ℂ) ^ ((n : ℂ) + w)‖ / ‖1 - (ρ : ℂ) ^ ((n : ℂ) + w)‖ ^ 2
        ≤ ‖L‖ * (r * ρ ^ n) / (1 - r) ^ 2 := by gcongr
      _ = ‖L‖ * r / (1 - r) ^ 2 * ρ ^ n := by ring
  have hg1 : Summable fun n : ℕ ↦ g n 1 := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left
      (r / (1 - r))) fun n ↦ ?_
    have hb := hpow_bound n 1 (Metric.mem_ball_self (by norm_num))
    have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hlow : 1 - r ≤ ‖1 - (ρ : ℂ) ^ ((n : ℂ) + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ ((n : ℂ) + 1))
      rw [norm_one] at htri
      linarith [mul_le_mul_of_nonneg_left hρn1 hr0.le]
    dsimp [g]
    rw [norm_div]
    calc
      ‖(ρ : ℂ) ^ ((n : ℂ) + 1)‖ / ‖1 - (ρ : ℂ) ^ ((n : ℂ) + 1)‖
        ≤ (r * ρ ^ n) / (1 - r) := by gcongr
      _ = r / (1 - r) * ρ ^ n := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (1 : ℂ) (1 / 2)).isPreconnected hg hg'
    (Metric.mem_ball_self (by norm_num)) hg1 hz
  have hconst := (htsum.const_mul L).const_add (-((Real.log (1 - ρ) : ℝ) : ℂ))
  have hfn : qDigamma ρ = fun w ↦ -((Real.log (1 - ρ) : ℝ) : ℂ) + L * ∑' n : ℕ, g n w :=
    funext fun w ↦ qDigamma_apply ρ w
  rw [← hfn] at hconst
  refine hconst.congr_deriv ?_
  have hpull : (∑' n : ℕ, g' n z) =
      L * ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) ^ 2 := by
    have hcongr : (fun n : ℕ ↦ g' n z) =
        fun n : ℕ ↦ L * ((ρ : ℂ) ^ ((n : ℂ) + z) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) ^ 2) := by
      ext n; simp only [g', mul_div_assoc]
    rw [hcongr]
    exact tsum_mul_left
  rw [hpull]
  ring

/-- Derivative of the $q$-digamma function at $z = 1$: $\psi_\rho'(1) = \psi_\rho^{(1)}(1)$. -/
theorem hasDerivAt_qDigamma_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (qDigamma ρ) (qDigammaDeriv1 ρ) 1 := by
  refine (hasDerivAt_qDigamma_on_ball hρ0 hρ1 (Metric.mem_ball_self (by norm_num))).congr_deriv ?_
  simp only [qDigammaDeriv1_apply, qDigammaDeriv1Real_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, cpow_natCast]
  push_cast
  ring

private lemma exp_ne_one_of_norm_lt_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Complex.exp z ≠ 1 := by
  intro h
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp h
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hz0 (by simp)
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hnorm : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    rw [hnorm] at hz1
    nlinarith

private noncomputable def expRemainderNum (z : ℂ) : ℂ :=
  -z * Complex.exp z - (1 - Complex.exp z) * (1 + z / 2 + z ^ 2 / 12)

private lemma expRemainderNum_isBigO :
    expRemainderNum =O[nhds (0 : ℂ)] (fun z : ℂ ↦ z ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hb := Complex.exp_bound hz.le (by omega : 0 < 5)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  set p4 : ℂ := 0 + z ^ 0 / 1 + z ^ 1 / 1 + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24
  set r5 : ℂ := Complex.exp z - p4
  have halg : expRemainderNum z =
      z ^ 5 * ((z - 2) / 288) + r5 * (1 - z / 2 + z ^ 2 / 12) := by
    have hexp : Complex.exp z = p4 + r5 := (add_sub_cancel p4 _).symm
    simp only [expRemainderNum, hexp, p4]
    ring
  rw [halg]
  have hr5 : ‖r5‖ ≤ ‖z‖ ^ 5 * (6 / (120 * 5)) := by
    have hb' : ‖r5‖ ≤ ‖z‖ ^ 5 * (6 * (5⁻¹ * 120⁻¹)) := by simpa [r5, p4] using hb
    linarith [show (6 : ℝ) * (5⁻¹ * 120⁻¹) = 6 / (120 * 5) by norm_num,
      pow_nonneg (norm_nonneg z) 5]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  calc
    ‖z ^ 5 * ((z - 2) / 288) + r5 * (1 - z / 2 + z ^ 2 / 12)‖
      ≤ ‖z ^ 5 * ((z - 2) / 288)‖ + ‖r5 * (1 - z / 2 + z ^ 2 / 12)‖ := norm_add_le _ _
    _ = ‖z‖ ^ 5 * ‖(z - 2) / 288‖ + ‖r5‖ * ‖1 - z / 2 + z ^ 2 / 12‖ := by
      rw [norm_mul, norm_mul, norm_pow]
    _ ≤ ‖z‖ ^ 5 * (3 / 288) + (‖z‖ ^ 5 * (6 / (120 * 5))) * (1 + 1 / 2 + 1 / 12) := by
      gcongr
      · rw [norm_div]
        have hnum : ‖z - 2‖ ≤ 3 :=
          (norm_sub_le z 2).trans (by rw [Complex.norm_ofNat]; linarith [hz.le])
        have hden : ‖(288 : ℂ)‖ = 288 := by norm_num
        rw [hden]
        exact div_le_div_of_nonneg_right hnum (by norm_num)
      · calc
          ‖1 - z / 2 + z ^ 2 / 12‖ ≤ ‖1 - z / 2‖ + ‖z ^ 2 / 12‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ)‖ + ‖z / 2‖ + ‖z ^ 2 / 12‖ := by gcongr; exact norm_sub_le _ _
          _ = 1 + ‖z‖ / 2 + ‖z‖ ^ 2 / 12 := by simp [norm_pow]
          _ ≤ 1 + 1 / 2 + 1 / 12 := by linarith [hz.le, hz2]
    _ ≤ 2 * ‖z ^ 5‖ := by
      rw [norm_pow]
      nlinarith [pow_nonneg (norm_nonneg z) 5]

private lemma elemKernel_isBigO :
    (fun z : ℂ ↦ -(Complex.exp z / (1 - Complex.exp z)) - (1 / z + 1 / 2 + z / 12))
      =O[nhdsWithin (0 : ℂ) {0}ᶜ] (fun z : ℂ ↦ z ^ 3) := by
  have hdiv : (fun z : ℂ ↦ expRemainderNum z / (z * (1 - Complex.exp z)))
      =O[nhdsWithin (0 : ℂ) {0}ᶜ] (fun z : ℂ ↦ z ^ 3) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (expRemainderNum_isBigO.mono nhdsWithin_le_nhds)
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * max C 0, ?_⟩
    filter_upwards [hC, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz hzball
    rw [Metric.mem_ball, dist_zero_right] at hzball
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hexp_b := Complex.exp_bound (by linarith : ‖z‖ ≤ 1) (by omega : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.succ_eq_add_one, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add,
        mul_one] at hexp_b
      have h1ez : ‖1 - Complex.exp z‖ ≥ ‖z‖ / 2 := by
        have hdecomp : 1 - Complex.exp z = -z - (Complex.exp z - (1 + z)) := by ring
        have htri := norm_sub_norm_le (-z) (Complex.exp z - (1 + z))
        rw [← hdecomp, norm_neg] at htri
        have hrem : ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ / 2 :=
          hexp_b.trans (by
            calc ‖z‖ ^ 2 * (3 * (2 * 2)⁻¹) = ‖z‖ * (‖z‖ * (3 / 4)) := by ring
              _ ≤ ‖z‖ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
              _ = ‖z‖ / 2 := by ring)
        linarith
      have hCmax : ‖expRemainderNum z‖ ≤ max C 0 * ‖z ^ 5‖ :=
        hz.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
      rw [norm_div, norm_mul]
      calc
        ‖expRemainderNum z‖ / (‖z‖ * ‖1 - Complex.exp z‖)
          ≤ (max C 0 * ‖z ^ 5‖) / (‖z‖ * (‖z‖ / 2)) :=
            div_le_div₀ (mul_nonneg (le_max_right C 0) (norm_nonneg _)) hCmax
              (mul_pos (norm_pos_iff.mpr hz0) (half_pos (norm_pos_iff.mpr hz0)))
              (mul_le_mul_of_nonneg_left h1ez (norm_nonneg z))
        _ = 2 * max C 0 * ‖z ^ 3‖ := by
          simp only [norm_pow]
          field_simp [norm_ne_zero_iff.mpr hz0]
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with z hz0 hzball
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz0
  rw [Metric.mem_ball, dist_zero_right] at hzball
  have h1ez : 1 - Complex.exp z ≠ 0 := fun h ↦
    exp_ne_one_of_norm_lt_one hz0 (by linarith) (sub_eq_zero.mp h).symm
  simp only [expRemainderNum]
  field_simp [hz0, h1ez]

private lemma qDigamma_odd_isBigO {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (fun x : ℂ ↦ (qDigamma ρ (1 - x) - qDigamma ρ (1 + x)) - (-2 * qDigammaDeriv1 ρ * x)) =O[nhds 0]
      (fun x : ℂ ↦ x ^ 3) := by
  have hbig := QCalculus.isBigO_qDigamma_one_sub_sub_add hρ0 hρ1
  have hderiv : deriv (QCalculus.qDigamma ρ) 1 = qDigammaDeriv1 ρ :=
    (hasDerivAt_qDigamma_one hρ0 hρ1).deriv
  refine hbig.congr_left fun x ↦ ?_
  rw [hderiv]
  ring

/-- Local small-$z$ Laurent/Taylor expansion of $K(e^z, \sqrt{\rho})$ around $z = 0$:
$K(e^z, \sqrt{\rho}) = \frac{1}{z} + \frac{1}{2} +
\left(\frac{1}{12} - \frac{2\psi_\rho^{(1)}(1)}{\log^2 \rho}\right) z + O(z^3)$. -/
theorem schottkyKleinKernel_exp_taylor {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (fun z : ℂ ↦ schottkyKleinKernel ρ (Complex.exp z) -
      (1 / z + 1 / 2 + (1 / 12 - 2 * qDigammaDeriv1 ρ / ((Real.log ρ : ℝ) : ℂ) ^ 2) * z))
      =O[nhdsWithin (0 : ℂ) {0}ᶜ] (fun z : ℂ ↦ z ^ 3) := by
  set L : ℂ := ((Real.log ρ : ℝ) : ℂ)
  have hL_real : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_real.ne
  have hball : Metric.ball (0 : ℂ) (min (1 / 2) (|Real.log ρ| / 2)) ∈ nhdsWithin (0 : ℂ) {0}ᶜ :=
    nhdsWithin_le_nhds
      (Metric.ball_mem_nhds 0 (lt_min (by norm_num) (half_pos (abs_pos.mpr hL_real.ne))))
  have hq_comp : (fun z : ℂ ↦ (qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) / L -
      (-2 * qDigammaDeriv1 ρ / L ^ 2) * z) =O[nhdsWithin (0 : ℂ) {0}ᶜ] (fun z : ℂ ↦ z ^ 3) := by
    have htendL : Filter.Tendsto (fun z : ℂ ↦ z / L)
        (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (0 : ℂ)) :=
      ((zero_div L ▸ (continuousAt_id.div_const L).tendsto)).mono_left nhdsWithin_le_nhds
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ((qDigamma_odd_isBigO hρ0 hρ1).comp_tendsto htendL)
    rw [Asymptotics.isBigO_iff]
    refine ⟨C / ‖L‖ ^ 4, ?_⟩
    filter_upwards [hC] with z hz
    have halg : (qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) / L -
        (-2 * qDigammaDeriv1 ρ / L ^ 2) * z =
        ((qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) -
          (-2 * qDigammaDeriv1 ρ * (z / L))) / L := by
      field_simp [hL]
    rw [halg, norm_div]
    calc
      ‖(qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) - -2 * qDigammaDeriv1 ρ * (z / L)‖ / ‖L‖
        ≤ (C * ‖(z / L) ^ 3‖) / ‖L‖ := div_le_div_of_nonneg_right hz (norm_nonneg L)
      _ = (C / ‖L‖ ^ 4) * ‖z ^ 3‖ := by
        simp only [norm_pow, norm_div]
        field_simp [norm_ne_zero_iff.mpr hL]
  refine (elemKernel_isBigO.add hq_comp).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin, hball] with z hz0 hzball
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz0
  rw [Metric.mem_ball, dist_zero_right] at hzball
  have hzl : ‖z‖ < |Real.log ρ| / 2 := lt_of_lt_of_le hzball (min_le_right _ _)
  have havoid_z : ∀ k : ℤ, Complex.exp z ≠ (ρ : ℂ) ^ k := by
    intro k hk
    have hnorm := congrArg norm hk
    rw [Complex.norm_exp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_exp, Real.log_zpow] at hlog
    have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rcases eq_or_ne k 0 with rfl | hk0
    · exact exp_ne_one_of_norm_lt_one hz0 (by linarith [lt_of_lt_of_le hzball (min_le_left _ _)])
        (by simpa using hk)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hmul_ge : |Real.log ρ| ≤ |(k : ℝ) * Real.log ρ| := by
        rw [abs_mul]; nlinarith [abs_pos.mpr hL_real.ne]
      rw [← hlog] at hmul_ge
      linarith [abs_pos.mpr hL_real.ne]
  have hL' : ((Real.log ρ : ℝ) : ℂ) ≠ 0 := hL
  have hpow_pos : ∀ n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z / L) = (ρ : ℂ) ^ n * Complex.exp z := fun n ↦ by
    rw [ofReal_cpow_eq_exp hρ0, ofReal_pow_eq_exp hρ0, ← Complex.exp_add]
    congr 1; dsimp only [L]; field_simp [hL']
  have hpow_neg : ∀ n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + (-z / L)) = (ρ : ℂ) ^ n / Complex.exp z :=
    fun n ↦ by
    rw [ofReal_cpow_eq_exp hρ0, ofReal_pow_eq_exp hρ0, div_eq_mul_inv, ← Complex.exp_sub]
    congr 1; dsimp only [L]; field_simp [hL']; ring
  have havoid_pos : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + z / L) ≠ 0 := by
    intro n h
    rw [hpow_pos n] at h
    apply havoid_z (-(n : ℤ))
    rw [zpow_neg, zpow_natCast]
    have hρn : ((ρ : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ0.ne')
    calc
      Complex.exp z = ((ρ : ℂ) ^ n)⁻¹ * ((ρ : ℂ) ^ n * Complex.exp z) := by field_simp [hρn]
      _ = ((ρ : ℂ) ^ n)⁻¹ := by rw [(sub_eq_zero.mp h).symm, mul_one]
  have havoid_neg : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + (-z / L)) ≠ 0 := by
    intro n h
    rw [hpow_neg n] at h
    apply havoid_z (n : ℤ)
    rw [zpow_natCast]
    have hez : Complex.exp z ≠ 0 := Complex.exp_ne_zero _
    calc
      Complex.exp z = Complex.exp z * ((ρ : ℂ) ^ n / Complex.exp z) := by
        rw [(sub_eq_zero.mp h).symm, mul_one]
      _ = (ρ : ℂ) ^ n := by field_simp [hez]
  have hsh_pos := qDigamma_shift hρ0 hρ1 havoid_pos
  have hsh_neg := qDigamma_shift hρ0 hρ1 havoid_neg
  have hpow0_pos : (ρ : ℂ) ^ (z / L) = Complex.exp z := by simpa using hpow_pos 0
  have hpow0_neg : (ρ : ℂ) ^ (-z / L) = 1 / Complex.exp z := by simpa using hpow_neg 0
  rw [add_comm (z / L) 1, hpow0_pos] at hsh_pos
  rw [show -z / L + 1 = 1 - z / L by ring, hpow0_neg] at hsh_neg
  have h1ez : 1 - Complex.exp z ≠ 0 := sub_ne_zero.mpr (by simpa using (havoid_z 0).symm)
  have h1ez_inv : 1 - 1 / Complex.exp z ≠ 0 := fun h ↦
    h1ez (by
      have h1 : 1 / Complex.exp z = 1 := (sub_eq_zero.mp h).symm
      rw [one_div, inv_eq_one] at h1
      rw [h1, sub_self])
  have hkern := schottkyKleinKernel_exp_eq_qDigamma hρ0 hρ1 havoid_z
  have hq_rel : (qDigamma ρ (-z / L) - qDigamma ρ (z / L)) / L =
      (qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) / L +
        (1 / Complex.exp z) / (1 - 1 / Complex.exp z) - Complex.exp z / (1 - Complex.exp z) := by
    have hdiff : qDigamma ρ (-z / L) - qDigamma ρ (z / L) =
        (qDigamma ρ (1 - z / L) - qDigamma ρ (1 + z / L)) +
          L * ((1 / Complex.exp z) / (1 - 1 / Complex.exp z)) -
          L * (Complex.exp z / (1 - Complex.exp z)) := by
      linear_combination -hsh_neg + hsh_pos
    rw [hdiff]
    field_simp [hL]
  have helem_rel : 1 / (1 - Complex.exp z) +
      (1 / Complex.exp z) / (1 - 1 / Complex.exp z) - Complex.exp z / (1 - Complex.exp z) =
      -(Complex.exp z / (1 - Complex.exp z)) := by
    have hez : Complex.exp z ≠ 0 := Complex.exp_ne_zero _
    have h1 : (1 / Complex.exp z) / (1 - 1 / Complex.exp z) = -(1 / (1 - Complex.exp z)) := by
      rw [← neg_div, div_eq_div_iff h1ez_inv h1ez]
      field_simp [hez]; ring
    rw [h1]; ring
  rw [hkern, hq_rel]
  linear_combination -helem_rel

/-- Small-separation local asymptotic expansion of the torus interaction kernel:
$F(e^{iw}) = -\frac{i}{2\pi w} + i a(\rho) w + i b(\rho) \overline{w} + O(w^3)$ as $w \to 0$. -/
theorem torusInteractionF_exp_asymptotics {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (fun w : ℂ ↦ torusInteractionF ρ (Complex.exp (Complex.I * w)) -
      torusLocalF (torusCoeffA ρ) (torusCoeffB ρ) w)
      =O[nhdsWithin (0 : ℂ) {0}ᶜ] (fun w : ℂ ↦ w ^ 3) := by
  have htend : Filter.Tendsto (fun w : ℂ ↦ Complex.I * w)
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhdsWithin (0 : ℂ) {0}ᶜ) := by
    have hcont : Filter.Tendsto (fun w : ℂ ↦ Complex.I * w) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      have hc : Continuous (fun w : ℂ ↦ Complex.I * w) := continuous_const.mul continuous_id
      simpa using hc.tendsto (0 : ℂ)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.I_ne_zero] using hw
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    ((schottkyKleinKernel_exp_taylor hρ0 hρ1).comp_tendsto htend)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / (2 * Real.pi), ?_⟩
  filter_upwards [hC, eventually_mem_nhdsWithin] with w hw hw0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw0
  have hpiC : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLC : ((Real.log ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hρ0 hρ1.ne)
  have hnorm : Real.log ‖Complex.exp (Complex.I * w)‖ = -w.im := by
    rw [Complex.norm_exp, Real.log_exp, mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub]
  have him : ((-w.im : ℝ) : ℂ) = Complex.I * (w - star w) / 2 := by
    apply Complex.ext <;> simp
  have hid : torusInteractionF ρ (Complex.exp (Complex.I * w)) -
      torusLocalF (torusCoeffA ρ) (torusCoeffB ρ) w =
      (schottkyKleinKernel ρ (Complex.exp (Complex.I * w)) -
        (1 / (Complex.I * w) + 1 / 2 +
          (1 / 12 - 2 * qDigammaDeriv1 ρ / ((Real.log ρ : ℝ) : ℂ) ^ 2) * (Complex.I * w))) /
        (2 * Real.pi) := by
    simp only [torusInteractionF_apply, torusLocalF_apply, torusCoeffA_apply, torusCoeffB_apply,
      qDigammaDeriv1_apply, hnorm, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat, him]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [hpiC, hLC, hI, hw0]
    linear_combination 2304 * ((Real.log ρ : ℝ) : ℂ) ^ 2 * hI2
  rw [hid, norm_div]
  have h2pi_norm : ‖((2 : ℂ) * (Real.pi : ℝ))‖ = 2 * Real.pi := by
    have : ((2 : ℂ) * (Real.pi : ℝ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2pi_norm]
  calc
    ‖schottkyKleinKernel ρ (Complex.exp (Complex.I * w)) -
        (1 / (Complex.I * w) + 1 / 2 +
          (1 / 12 - 2 * qDigammaDeriv1 ρ / ((Real.log ρ : ℝ) : ℂ) ^ 2) * (Complex.I * w))‖ /
        (2 * Real.pi)
      ≤ (C * ‖(Complex.I * w) ^ 3‖) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hw (by positivity)
    _ = C / (2 * Real.pi) * ‖w ^ 3‖ := by
      simp only [norm_pow, norm_mul, Complex.norm_I, one_mul]
      ring

/-! ### Intended-Domain Sign, Non-Degeneracy, and Benchmark Witnesses -/

/-- Strict positivity $\psi_\rho^{(1)}(1) > 0$ for all $0 < \rho < 1$. -/
theorem qDigammaDeriv1Real_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < qDigammaDeriv1Real ρ := by
  have hlog_sq : 0 < (Real.log ρ) ^ 2 := sq_pos_of_neg (Real.log_neg hρ0 hρ1)
  have hsum : Summable fun n : ℕ ↦ ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2 := by
    have hmaj : Summable fun n : ℕ ↦ (ρ / (1 - ρ) ^ 2) * ρ ^ n :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (ρ / (1 - ρ) ^ 2)
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _))
      (fun n ↦ ?_) hmaj
    have hρn1 : ρ ^ (n + 1) ≤ ρ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hρ0.le (pow_le_one₀ hρ0.le hρ1.le)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hden : (1 - ρ) ^ 2 ≤ (1 - ρ * ρ ^ n) ^ 2 := by
      have : (1 - ρ) ^ 2 ≤ (1 - ρ ^ (n + 1)) ^ 2 := by gcongr
      simpa [pow_succ'] using this
    calc
      ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2 ≤ (ρ * ρ ^ n) / (1 - ρ) ^ 2 := by
        rw [pow_succ']
        exact div_le_div_of_nonneg_left (mul_nonneg hρ0.le (pow_nonneg hρ0.le _))
          (sq_pos_of_pos h1ρ) hden
      _ = (ρ / (1 - ρ) ^ 2) * ρ ^ n := by ring
  have hterm0 : 0 < ρ ^ (0 + 1) / (1 - ρ ^ (0 + 1)) ^ 2 := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    simp only [zero_add, pow_one]
    positivity
  have htsum_pos : 0 < ∑' n : ℕ, ρ ^ (n + 1) / (1 - ρ ^ (n + 1)) ^ 2 :=
    hsum.tsum_pos (fun n ↦ div_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _)) 0 hterm0
  rw [qDigammaDeriv1Real_apply]
  exact mul_pos hlog_sq htsum_pos

/-- Strict positivity $b(\rho) > 0$ of the isotropic correction coefficient for all
$0 < \rho < 1$. -/
theorem torusCoeffB_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < torusCoeffB ρ := by
  rw [torusCoeffB_apply]
  have hden : 4 * Real.pi * Real.log ρ < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hρ0 hρ1)
  exact div_pos_of_neg_of_neg (by norm_num) hden

/-- Strict negativity $a(\rho) < 0$ of the anisotropic correction coefficient for
$\rho \in (e^{-6}, 1)$. -/
theorem torusCoeffA_neg_of_exp_neg_six_lt {ρ : ℝ} (hρ6 : Real.exp (-6) < ρ) (hρ1 : ρ < 1) :
    torusCoeffA ρ < 0 := by
  have hρ0 : 0 < ρ := (Real.exp_pos (-6)).trans hρ6
  have hlog_gt : -6 < Real.log ρ := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-6)) hρ6
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hpoly : Real.log ρ * (6 + Real.log ρ) < 0 :=
    mul_neg_of_neg_of_pos hlog_neg (by linarith)
  have hq_pos : 0 < qDigammaDeriv1Real ρ := qDigammaDeriv1Real_pos hρ0 hρ1
  have hnum : Real.log ρ * (6 + Real.log ρ) - 24 * qDigammaDeriv1Real ρ < 0 := by linarith
  have hden : 0 < 24 * Real.pi * (Real.log ρ) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_neg hlog_neg)
  rw [torusCoeffA_apply]
  exact div_neg_of_neg_of_pos hnum hden

/-- Separation $a(\rho) \neq b(\rho)$ on the intended domain $\rho \in (e^{-6}, 1)$. -/
theorem torusCoeffA_ne_torusCoeffB_of_exp_neg_six_lt {ρ : ℝ} (hρ6 : Real.exp (-6) < ρ)
    (hρ1 : ρ < 1) : torusCoeffA ρ ≠ torusCoeffB ρ :=
  ((torusCoeffA_neg_of_exp_neg_six_lt hρ6 hρ1).trans
    (torusCoeffB_pos ((Real.exp_pos (-6)).trans hρ6) hρ1)).ne

/-- Positivity of the Gauss hypergeometric denominator parameters
$\frac{3}{2} - \frac{b(\rho)}{2 a(\rho)} + n > 0$ ($n \in \mathbb{N}$) for $\rho \in (e^{-6}, 1)$.
-/
theorem torusHypergeomParamC_pos_of_exp_neg_six_lt {ρ : ℝ} (hρ6 : Real.exp (-6) < ρ)
    (hρ1 : ρ < 1) (n : ℕ) :
    0 < 3 / 2 - torusCoeffB ρ / (2 * torusCoeffA ρ) + (n : ℝ) := by
  have hρ0 : 0 < ρ := (Real.exp_pos (-6)).trans hρ6
  have ha : torusCoeffA ρ < 0 := torusCoeffA_neg_of_exp_neg_six_lt hρ6 hρ1
  have hb : 0 < torusCoeffB ρ := torusCoeffB_pos hρ0 hρ1
  have hratio : torusCoeffB ρ / (2 * torusCoeffA ρ) < 0 :=
    div_neg_of_pos_of_neg hb (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Membership of the benchmark rectangular torus modulus $\rho = e^{-\pi}$ in $(e^{-6}, 1)$. -/
theorem exp_neg_pi_mem_Ioo :
    Real.exp (-6) < Real.exp (-Real.pi) ∧ Real.exp (-Real.pi) < 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  refine ⟨Real.exp_lt_exp.mpr (by linarith), ?_⟩
  simpa using Real.exp_lt_exp.mpr (by linarith : -Real.pi < 0)

/-- Strict negativity $a(e^{-\pi}) < 0$ for the benchmark torus modulus $\rho = e^{-\pi}$. -/
theorem torusCoeffA_exp_neg_pi_neg : torusCoeffA (Real.exp (-Real.pi)) < 0 :=
  torusCoeffA_neg_of_exp_neg_six_lt exp_neg_pi_mem_Ioo.1 exp_neg_pi_mem_Ioo.2

/-- Strict positivity $b(e^{-\pi}) > 0$ for the benchmark torus modulus $\rho = e^{-\pi}$. -/
theorem torusCoeffB_exp_neg_pi_pos : 0 < torusCoeffB (Real.exp (-Real.pi)) :=
  torusCoeffB_pos (Real.exp_pos (-Real.pi)) exp_neg_pi_mem_Ioo.2

end

end Papers.arxiv_2604_23857
