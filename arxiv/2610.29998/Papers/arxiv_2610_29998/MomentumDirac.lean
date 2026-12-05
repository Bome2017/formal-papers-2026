module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Momentum-Space Dirac Equation and Chiral Partner Combinations

Formalization of the momentum-space one-particle Dirac equations and chiral partner reductions in
Section 4.3 of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe
Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model*
(`arXiv:2610.29998v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.SatisfiesMomentumDirac`,
  `Papers.arxiv_2610_29998.momentumPlaneWave`,
  `Papers.arxiv_2610_29998.satisfiesMomentumDirac_iff_spatialDirac`: momentum-space Dirac ODE
  and equivalence with the plane-wave spatial Dirac PDE.
* `Papers.arxiv_2610_29998.chiPlus`, `Papers.arxiv_2610_29998.chiMinus`,
  `Papers.arxiv_2610_29998.RkOfChi`, `Papers.arxiv_2610_29998.LkOfChi`: chiral spinor
  combinations $\chi_\pm = R_k \mp \mathrm{i} L_k$ and inverse reconstruction formulas.
* `Papers.arxiv_2610_29998.SatisfiesChiFirst`,
  `Papers.arxiv_2610_29998.satisfiesMomentumDirac_iff_chiFirst`,
  `Papers.arxiv_2610_29998.satisfiesChiFirst_iff_momentumDirac`: equivalence with the coupled
  first-order chiral system.
* `Papers.arxiv_2610_29998.chi_secondOrder_of_chiFirst`,
  `Papers.arxiv_2610_29998.chiMinus_reconstruct_of_ne_zero`,
  `Papers.arxiv_2610_29998.satisfiesChiFirst_of_secondOrderPlus`: decoupled second-order
  partner ODEs and reconstruction of $\chi_-$ from $\chi_+$ for $k \ne 0$.
* `Papers.arxiv_2610_29998.chiZeroPlus`, `Papers.arxiv_2610_29998.chiZeroMinus`,
  `Papers.arxiv_2610_29998.chiZero_satisfiesChiFirst`,
  `Papers.arxiv_2610_29998.eq_chiZero_of_satisfiesChiFirst_zero`: elementary $k = 0$
  exponential integral solutions and uniqueness.

## Source correspondence

Formalizes lines 1166--1212 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`):
`\label{eq:modeDirac}`, and
`\label{eq:chireconstruct}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

open Filter MeasureTheory
open scoped Topology

/-- Momentum-space Dirac ODE system for Fourier mode components `(Rk, Lk)`:
$\dot R_k = -\mathrm{i} k R_k + m_b(t) L_k$ and
$\dot L_k = \mathrm{i} k L_k - m_b(t) R_k$. -/
def SatisfiesMomentumDirac (mb : ℝ → ℝ) (k : ℝ) (Rk Lk : ℝ → ℂ) : Prop :=
  Differentiable ℝ Rk ∧ Differentiable ℝ Lk ∧
    (∀ t : ℝ, deriv Rk t = -Complex.I * (k : ℂ) * Rk t + (mb t : ℂ) * Lk t) ∧
    (∀ t : ℝ, deriv Lk t = Complex.I * (k : ℂ) * Lk t - (mb t : ℂ) * Rk t)

theorem satisfiesMomentumDirac_def (mb : ℝ → ℝ) (k : ℝ) (Rk Lk : ℝ → ℂ) :
    SatisfiesMomentumDirac mb k Rk Lk ↔
      Differentiable ℝ Rk ∧ Differentiable ℝ Lk ∧
        (∀ t : ℝ, deriv Rk t = -Complex.I * (k : ℂ) * Rk t + (mb t : ℂ) * Lk t) ∧
        (∀ t : ℝ, deriv Lk t = Complex.I * (k : ℂ) * Lk t - (mb t : ℂ) * Rk t) := by rfl

theorem SatisfiesMomentumDirac.differentiable_R {mb : ℝ → ℝ} {k : ℝ} {Rk Lk : ℝ → ℂ}
    (h : SatisfiesMomentumDirac mb k Rk Lk) : Differentiable ℝ Rk :=
  (satisfiesMomentumDirac_def mb k Rk Lk).mp h |>.1

theorem SatisfiesMomentumDirac.differentiable_L {mb : ℝ → ℝ} {k : ℝ} {Rk Lk : ℝ → ℂ}
    (h : SatisfiesMomentumDirac mb k Rk Lk) : Differentiable ℝ Lk :=
  (satisfiesMomentumDirac_def mb k Rk Lk).mp h |>.2.1

theorem SatisfiesMomentumDirac.deriv_R {mb : ℝ → ℝ} {k : ℝ} {Rk Lk : ℝ → ℂ}
    (h : SatisfiesMomentumDirac mb k Rk Lk) (t : ℝ) :
    deriv Rk t = -Complex.I * (k : ℂ) * Rk t + (mb t : ℂ) * Lk t :=
  (satisfiesMomentumDirac_def mb k Rk Lk).mp h |>.2.2.1 t

theorem SatisfiesMomentumDirac.deriv_L {mb : ℝ → ℝ} {k : ℝ} {Rk Lk : ℝ → ℂ}
    (h : SatisfiesMomentumDirac mb k Rk Lk) (t : ℝ) :
    deriv Lk t = Complex.I * (k : ℂ) * Lk t - (mb t : ℂ) * Rk t :=
  (satisfiesMomentumDirac_def mb k Rk Lk).mp h |>.2.2.2 t

/-- Spatial plane-wave spinor $f^{R,L}(x, t) = e^{\mathrm{i} k x} (R_k(t), L_k(t))$. -/
noncomputable def momentumPlaneWave (k : ℝ) (Rk Lk : ℝ → ℂ) (x t : ℝ) : SpinorComp → ℂ
  | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Rk t
  | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Lk t

theorem momentumPlaneWave_def (k : ℝ) (Rk Lk : ℝ → ℂ) (x t : ℝ) (c : SpinorComp) :
    momentumPlaneWave k Rk Lk x t c = match c with
      | .R => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Rk t
      | .L => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Lk t := by
  cases c <;> rfl

@[simp]
theorem momentumPlaneWave_R (k : ℝ) (Rk Lk : ℝ → ℂ) (x t : ℝ) :
    momentumPlaneWave k Rk Lk x t .R =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Rk t := by rfl

@[simp]
theorem momentumPlaneWave_L (k : ℝ) (Rk Lk : ℝ → ℂ) (x t : ℝ) :
    momentumPlaneWave k Rk Lk x t .L =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Lk t := by rfl

private lemma hasDerivAt_exp_I_mul_ofReal (k x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ)))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun x' : ℝ ↦ Complex.I * (k : ℂ) * (x' : ℂ))
      (Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

/-- Equivalence between `SatisfiesMomentumDirac` and the spatial one-particle Dirac PDE on
`momentumPlaneWave k Rk Lk`. -/
theorem satisfiesMomentumDirac_iff_spatialDirac (mb : ℝ → ℝ) (k : ℝ) (Rk Lk : ℝ → ℂ) :
    SatisfiesMomentumDirac mb k Rk Lk ↔
      (∀ x t c, DifferentiableAt ℝ (fun x' ↦ momentumPlaneWave k Rk Lk x' t c) x) ∧
      (∀ x t c, DifferentiableAt ℝ (fun t' ↦ momentumPlaneWave k Rk Lk x t' c) t) ∧
      (∀ x t, deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .R) x +
        deriv (fun t' ↦ momentumPlaneWave k Rk Lk x t' .R) t =
          (mb t : ℂ) * momentumPlaneWave k Rk Lk x t .L) ∧
      (∀ x t, deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .L) x -
        deriv (fun t' ↦ momentumPlaneWave k Rk Lk x t' .L) t =
          (mb t : ℂ) * momentumPlaneWave k Rk Lk x t .R) := by
  constructor
  · intro h
    refine ⟨fun x t c ↦ by cases c <;>
        exact ((hasDerivAt_exp_I_mul_ofReal k x).mul_const _).differentiableAt,
      fun x t c ↦ by cases c <;>
        [exact (h.differentiable_R t).const_mul _; exact (h.differentiable_L t).const_mul _],
      fun x t ↦ ?_, fun x t ↦ ?_⟩
    · have hx : deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .R) x =
          Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Rk t := by
        simpa [momentumPlaneWave_R] using
          ((hasDerivAt_exp_I_mul_ofReal k x).mul_const (Rk t)).deriv
      have ht : deriv (fun t' ↦ momentumPlaneWave k Rk Lk x t' .R) t =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * deriv Rk t :=
        ((h.differentiable_R t).hasDerivAt.const_mul _).deriv
      rw [hx, ht, h.deriv_R t, momentumPlaneWave_L]; ring
    · have hx : deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .L) x =
          Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Lk t := by
        simpa [momentumPlaneWave_L] using
          ((hasDerivAt_exp_I_mul_ofReal k x).mul_const (Lk t)).deriv
      have ht : deriv (fun t' ↦ momentumPlaneWave k Rk Lk x t' .L) t =
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * deriv Lk t :=
        ((h.differentiable_L t).hasDerivAt.const_mul _).deriv
      rw [hx, ht, h.deriv_L t, momentumPlaneWave_R]; ring
  · rintro ⟨_, ht, hR, hL⟩
    refine ⟨fun t ↦ by simpa [momentumPlaneWave_R] using ht 0 t .R,
      fun t ↦ by simpa [momentumPlaneWave_L] using ht 0 t .L, fun t ↦ ?_, fun t ↦ ?_⟩
    · have h0 := hR 0 t
      have hx0 : deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .R) 0 =
          Complex.I * (k : ℂ) * Rk t := by
        simpa [momentumPlaneWave_R] using ((hasDerivAt_exp_I_mul_ofReal k 0).mul_const (Rk t)).deriv
      have ht0 : deriv (fun t' ↦ momentumPlaneWave k Rk Lk 0 t' .R) t = deriv Rk t := by
        rw [show (fun t' ↦ momentumPlaneWave k Rk Lk 0 t' .R) = Rk from funext fun t' ↦ by simp]
      rw [hx0, ht0, momentumPlaneWave_L] at h0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
      linear_combination h0
    · have h0 := hL 0 t
      have hx0 : deriv (fun x' ↦ momentumPlaneWave k Rk Lk x' t .L) 0 =
          Complex.I * (k : ℂ) * Lk t := by
        simpa [momentumPlaneWave_L] using ((hasDerivAt_exp_I_mul_ofReal k 0).mul_const (Lk t)).deriv
      have ht0 : deriv (fun t' ↦ momentumPlaneWave k Rk Lk 0 t' .L) t = deriv Lk t := by
        rw [show (fun t' ↦ momentumPlaneWave k Rk Lk 0 t' .L) = Lk from funext fun t' ↦ by simp]
      rw [hx0, ht0, momentumPlaneWave_R] at h0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
      linear_combination -h0

/-- First chiral spinor combination $\chi_+(t) = R_k(t) - \mathrm{i} L_k(t)$. -/
noncomputable def chiPlus (Rk Lk : ℝ → ℂ) (t : ℝ) : ℂ := Rk t - Complex.I * Lk t

theorem chiPlus_def (Rk Lk : ℝ → ℂ) (t : ℝ) : chiPlus Rk Lk t = Rk t - Complex.I * Lk t := by rfl

/-- Second chiral spinor combination $\chi_-(t) = R_k(t) + \mathrm{i} L_k(t)$. -/
noncomputable def chiMinus (Rk Lk : ℝ → ℂ) (t : ℝ) : ℂ := Rk t + Complex.I * Lk t

theorem chiMinus_def (Rk Lk : ℝ → ℂ) (t : ℝ) : chiMinus Rk Lk t = Rk t + Complex.I * Lk t := by rfl

/-- Reconstruction of right-moving mode $R_k = (\chi_+ + \chi_-) / 2$. -/
noncomputable def RkOfChi (χp χm : ℝ → ℂ) (t : ℝ) : ℂ := (χp t + χm t) / 2

theorem RkOfChi_def (χp χm : ℝ → ℂ) (t : ℝ) : RkOfChi χp χm t = (χp t + χm t) / 2 := by rfl

/-- Reconstruction of left-moving mode $L_k = (\chi_- - \chi_+) / (2\mathrm{i})$. -/
noncomputable def LkOfChi (χp χm : ℝ → ℂ) (t : ℝ) : ℂ := (χm t - χp t) / (2 * Complex.I)

theorem LkOfChi_def (χp χm : ℝ → ℂ) (t : ℝ) :
    LkOfChi χp χm t = (χm t - χp t) / (2 * Complex.I) := by rfl

@[simp]
theorem RkOfChi_chiPlus_chiMinus (Rk Lk : ℝ → ℂ) (t : ℝ) :
    RkOfChi (chiPlus Rk Lk) (chiMinus Rk Lk) t = Rk t := by
  rw [RkOfChi_def, chiPlus_def, chiMinus_def]; ring

@[simp]
theorem LkOfChi_chiPlus_chiMinus (Rk Lk : ℝ → ℂ) (t : ℝ) :
    LkOfChi (chiPlus Rk Lk) (chiMinus Rk Lk) t = Lk t := by
  rw [LkOfChi_def, chiPlus_def, chiMinus_def]; field_simp [Complex.I_ne_zero]; ring

@[simp]
theorem chiPlus_RkOfChi_LkOfChi (χp χm : ℝ → ℂ) (t : ℝ) :
    chiPlus (RkOfChi χp χm) (LkOfChi χp χm) t = χp t := by
  rw [chiPlus_def, RkOfChi_def, LkOfChi_def]; field_simp [Complex.I_ne_zero]; ring

@[simp]
theorem chiMinus_RkOfChi_LkOfChi (χp χm : ℝ → ℂ) (t : ℝ) :
    chiMinus (RkOfChi χp χm) (LkOfChi χp χm) t = χm t := by
  rw [chiMinus_def, RkOfChi_def, LkOfChi_def]; field_simp [Complex.I_ne_zero]; ring

/-- Coupled first-order chiral ODE system:
$\dot\chi_+ = \mathrm{i} m_b(t) \chi_+ - \mathrm{i} k \chi_-$ and
$\dot\chi_- = -\mathrm{i} k \chi_+ - \mathrm{i} m_b(t) \chi_-$. -/
def SatisfiesChiFirst (mb : ℝ → ℝ) (k : ℝ) (χp χm : ℝ → ℂ) : Prop :=
  Differentiable ℝ χp ∧ Differentiable ℝ χm ∧
    (∀ t : ℝ, deriv χp t = Complex.I * (mb t : ℂ) * χp t - Complex.I * (k : ℂ) * χm t) ∧
    (∀ t : ℝ, deriv χm t = -Complex.I * (k : ℂ) * χp t - Complex.I * (mb t : ℂ) * χm t)

theorem satisfiesChiFirst_def (mb : ℝ → ℝ) (k : ℝ) (χp χm : ℝ → ℂ) :
    SatisfiesChiFirst mb k χp χm ↔
      Differentiable ℝ χp ∧ Differentiable ℝ χm ∧
        (∀ t : ℝ, deriv χp t = Complex.I * (mb t : ℂ) * χp t - Complex.I * (k : ℂ) * χm t) ∧
        (∀ t : ℝ, deriv χm t = -Complex.I * (k : ℂ) * χp t - Complex.I * (mb t : ℂ) * χm t) := by
  rfl

theorem SatisfiesChiFirst.differentiable_plus {mb : ℝ → ℝ} {k : ℝ} {χp χm : ℝ → ℂ}
    (h : SatisfiesChiFirst mb k χp χm) : Differentiable ℝ χp :=
  (satisfiesChiFirst_def mb k χp χm).mp h |>.1

theorem SatisfiesChiFirst.differentiable_minus {mb : ℝ → ℝ} {k : ℝ} {χp χm : ℝ → ℂ}
    (h : SatisfiesChiFirst mb k χp χm) : Differentiable ℝ χm :=
  (satisfiesChiFirst_def mb k χp χm).mp h |>.2.1

theorem SatisfiesChiFirst.deriv_plus {mb : ℝ → ℝ} {k : ℝ} {χp χm : ℝ → ℂ}
    (h : SatisfiesChiFirst mb k χp χm) (t : ℝ) :
    deriv χp t = Complex.I * (mb t : ℂ) * χp t - Complex.I * (k : ℂ) * χm t :=
  (satisfiesChiFirst_def mb k χp χm).mp h |>.2.2.1 t

theorem SatisfiesChiFirst.deriv_minus {mb : ℝ → ℝ} {k : ℝ} {χp χm : ℝ → ℂ}
    (h : SatisfiesChiFirst mb k χp χm) (t : ℝ) :
    deriv χm t = -Complex.I * (k : ℂ) * χp t - Complex.I * (mb t : ℂ) * χm t :=
  (satisfiesChiFirst_def mb k χp χm).mp h |>.2.2.2 t

/-- Equivalence between `SatisfiesMomentumDirac` for `(Rk, Lk)` and `SatisfiesChiFirst` for
`(chiPlus Rk Lk, chiMinus Rk Lk)`. -/
theorem satisfiesMomentumDirac_iff_chiFirst (mb : ℝ → ℝ) (k : ℝ) (Rk Lk : ℝ → ℂ) :
    SatisfiesMomentumDirac mb k Rk Lk ↔
      SatisfiesChiFirst mb k (chiPlus Rk Lk) (chiMinus Rk Lk) := by
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  constructor
  · intro h
    have hdp : ∀ t : ℝ, HasDerivAt (chiPlus Rk Lk) (deriv Rk t - Complex.I * deriv Lk t) t :=
      fun t ↦ ((h.differentiable_R t).hasDerivAt.sub
        ((h.differentiable_L t).hasDerivAt.const_mul Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ chiPlus_def Rk Lk s)
    have hdm : ∀ t : ℝ, HasDerivAt (chiMinus Rk Lk) (deriv Rk t + Complex.I * deriv Lk t) t :=
      fun t ↦ ((h.differentiable_R t).hasDerivAt.add
        ((h.differentiable_L t).hasDerivAt.const_mul Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ chiMinus_def Rk Lk s)
    refine ⟨fun t ↦ (hdp t).differentiableAt, fun t ↦ (hdm t).differentiableAt,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [(hdp t).deriv, h.deriv_R t, h.deriv_L t, chiPlus_def, chiMinus_def]
      linear_combination (mb t : ℂ) * Lk t * hI
    · rw [(hdm t).deriv, h.deriv_R t, h.deriv_L t, chiPlus_def, chiMinus_def]
      linear_combination (mb t : ℂ) * Lk t * hI
  · intro h
    have hdR : ∀ t : ℝ,
        HasDerivAt Rk ((deriv (chiPlus Rk Lk) t + deriv (chiMinus Rk Lk) t) / 2) t := fun t ↦
      (((h.differentiable_plus t).hasDerivAt.add
        (h.differentiable_minus t).hasDerivAt).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.add_apply]; rw [chiPlus_def, chiMinus_def]; ring)
    have hdL : ∀ t : ℝ,
        HasDerivAt Lk ((deriv (chiMinus Rk Lk) t - deriv (chiPlus Rk Lk) t) /
          (2 * Complex.I)) t := fun t ↦
      (((h.differentiable_minus t).hasDerivAt.sub
        (h.differentiable_plus t).hasDerivAt).div_const (2 * Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.sub_apply]; rw [chiPlus_def, chiMinus_def]
          field_simp [Complex.I_ne_zero]; ring)
    refine ⟨fun t ↦ (hdR t).differentiableAt, fun t ↦ (hdL t).differentiableAt,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [(hdR t).deriv, h.deriv_plus t, h.deriv_minus t, chiPlus_def, chiMinus_def]
      linear_combination -(mb t : ℂ) * Lk t * hI
    · rw [(hdL t).deriv, h.deriv_plus t, h.deriv_minus t, chiPlus_def, chiMinus_def]
      field_simp [Complex.I_ne_zero]; ring

/-- Equivalence between `SatisfiesChiFirst` for `(χp, χm)` and `SatisfiesMomentumDirac` for
`(RkOfChi χp χm, LkOfChi χp χm)`. -/
theorem satisfiesChiFirst_iff_momentumDirac (mb : ℝ → ℝ) (k : ℝ) (χp χm : ℝ → ℂ) :
    SatisfiesChiFirst mb k χp χm ↔
      SatisfiesMomentumDirac mb k (RkOfChi χp χm) (LkOfChi χp χm) := by
  have hp : chiPlus (RkOfChi χp χm) (LkOfChi χp χm) = χp :=
    funext (chiPlus_RkOfChi_LkOfChi χp χm)
  have hm : chiMinus (RkOfChi χp χm) (LkOfChi χp χm) = χm :=
    funext (chiMinus_RkOfChi_LkOfChi χp χm)
  rw [satisfiesMomentumDirac_iff_chiFirst, hp, hm]

/-- Decoupled second-order chiral partner ODEs derived from `SatisfiesChiFirst` when `mb` is
differentiable:
$\ddot\chi_\pm + [k^2 + m_b(t)^2 \mp \mathrm{i}\dot m_b(t)]\chi_\pm = 0$. -/
theorem chi_secondOrder_of_chiFirst {mb : ℝ → ℝ} (hmb : Differentiable ℝ mb) {k : ℝ}
    {χp χm : ℝ → ℂ} (h : SatisfiesChiFirst mb k χp χm) :
    Differentiable ℝ (deriv χp) ∧ Differentiable ℝ (deriv χm) ∧
      (∀ t : ℝ, deriv (deriv χp) t +
        ((k : ℂ) ^ 2 + (mb t : ℂ) ^ 2 - Complex.I * ((deriv mb t : ℝ) : ℂ)) * χp t = 0) ∧
      (∀ t : ℝ, deriv (deriv χm) t +
        ((k : ℂ) ^ 2 + (mb t : ℂ) ^ 2 + Complex.I * ((deriv mb t : ℝ) : ℂ)) * χm t = 0) := by
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hmbC : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (mb s : ℂ)) ((deriv mb t : ℝ) : ℂ) t :=
    fun t ↦ (hmb t).hasDerivAt.ofReal_comp
  have hp_has : ∀ t : ℝ, HasDerivAt (deriv χp)
      ((Complex.I * ((deriv mb t : ℝ) : ℂ) * χp t + Complex.I * (mb t : ℂ) * deriv χp t) -
        Complex.I * (k : ℂ) * deriv χm t) t := fun t ↦
    ((((hmbC t).const_mul Complex.I).mul (h.differentiable_plus t).hasDerivAt).sub
      ((h.differentiable_minus t).hasDerivAt.const_mul (Complex.I * (k : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ h.deriv_plus s)
  have hm_has : ∀ t : ℝ, HasDerivAt (deriv χm)
      ((-Complex.I * (k : ℂ) * deriv χp t) -
        (Complex.I * ((deriv mb t : ℝ) : ℂ) * χm t + Complex.I * (mb t : ℂ) * deriv χm t)) t :=
    fun t ↦ (((h.differentiable_plus t).hasDerivAt.const_mul (-Complex.I * (k : ℂ))).sub
      (((hmbC t).const_mul Complex.I).mul
        (h.differentiable_minus t).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ h.deriv_minus s)
  refine ⟨fun t ↦ (hp_has t).differentiableAt, fun t ↦ (hm_has t).differentiableAt,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [(hp_has t).deriv, h.deriv_plus t, h.deriv_minus t]
    linear_combination ((k : ℂ) ^ 2 + (mb t : ℂ) ^ 2) * χp t * hI
  · rw [(hm_has t).deriv, h.deriv_plus t, h.deriv_minus t]
    linear_combination ((k : ℂ) ^ 2 + (mb t : ℂ) ^ 2) * χm t * hI

/-- Reconstruction of $\chi_-$ from $\chi_+$ for nonzero momentum $k \ne 0$:
$\chi_-(t) = (m_b(t)\chi_+(t) + \mathrm{i}\dot\chi_+(t)) / k$. -/
theorem chiMinus_reconstruct_of_ne_zero {mb : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0) {χp χm : ℝ → ℂ}
    (h : SatisfiesChiFirst mb k χp χm) (t : ℝ) :
    χm t = ((mb t : ℂ) * χp t + Complex.I * deriv χp t) / (k : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  field_simp [hkC]
  linear_combination -Complex.I * h.deriv_plus t + ((k : ℂ) * χm t - (mb t : ℂ) * χp t) * hI

/-- Converse to `chi_secondOrder_of_chiFirst` for $k \ne 0$: any $C^2$ solution $\chi_+$ of the
second-order equation together with $\chi_- = (m_b \chi_+ + \mathrm{i}\dot\chi_+) / k$ satisfies
`SatisfiesChiFirst`. -/
theorem satisfiesChiFirst_of_secondOrderPlus {mb : ℝ → ℝ} (hmb : Differentiable ℝ mb)
    {k : ℝ} (hk : k ≠ 0) {χp : ℝ → ℂ} (hp1 : Differentiable ℝ χp)
    (hp2 : Differentiable ℝ (deriv χp))
    (hode : ∀ t : ℝ, deriv (deriv χp) t +
      ((k : ℂ) ^ 2 + (mb t : ℂ) ^ 2 - Complex.I * ((deriv mb t : ℝ) : ℂ)) * χp t = 0) :
    SatisfiesChiFirst mb k χp
      (fun t ↦ ((mb t : ℂ) * χp t + Complex.I * deriv χp t) / (k : ℂ)) := by
  set χm : ℝ → ℂ := fun t ↦ ((mb t : ℂ) * χp t + Complex.I * deriv χp t) / (k : ℂ)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hm_has : ∀ t : ℝ, HasDerivAt χm
      ((((deriv mb t : ℝ) : ℂ) * χp t + (mb t : ℂ) * deriv χp t +
        Complex.I * deriv (deriv χp) t) / (k : ℂ)) t := fun t ↦
    ((((hmb t).hasDerivAt.ofReal_comp).mul (hp1 t).hasDerivAt).add
      ((hp2 t).hasDerivAt.const_mul Complex.I)).div_const (k : ℂ)
  refine ⟨hp1, fun t ↦ (hm_has t).differentiableAt, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [χm]; field_simp [hkC]; linear_combination (deriv χp t) * hI
  · rw [(hm_has t).deriv]; dsimp only [χm]; field_simp [hkC]
    linear_combination Complex.I * hode t +
      (((deriv mb t : ℝ) : ℂ) * χp t + (mb t : ℂ) * deriv χp t) * hI

/-- Elementary $k = 0$ solution for $\chi_+$:
$\chi_+(t) = C_+ \exp(\mathrm{i}\int_{t_0}^t m_b(s)\,\mathrm{d}s)$. -/
noncomputable def chiZeroPlus (mb : ℝ → ℝ) (t₀ : ℝ) (Cp : ℂ) (t : ℝ) : ℂ :=
  Cp * Complex.exp (Complex.I * ((∫ s in t₀..t, mb s : ℝ) : ℂ))

theorem chiZeroPlus_def (mb : ℝ → ℝ) (t₀ : ℝ) (Cp : ℂ) (t : ℝ) :
    chiZeroPlus mb t₀ Cp t =
      Cp * Complex.exp (Complex.I * ((∫ s in t₀..t, mb s : ℝ) : ℂ)) := by rfl

/-- Elementary $k = 0$ solution for $\chi_-$:
$\chi_-(t) = C_- \exp(-\mathrm{i}\int_{t_0}^t m_b(s)\,\mathrm{d}s)$. -/
noncomputable def chiZeroMinus (mb : ℝ → ℝ) (t₀ : ℝ) (Cm : ℂ) (t : ℝ) : ℂ :=
  Cm * Complex.exp (-Complex.I * ((∫ s in t₀..t, mb s : ℝ) : ℂ))

theorem chiZeroMinus_def (mb : ℝ → ℝ) (t₀ : ℝ) (Cm : ℂ) (t : ℝ) :
    chiZeroMinus mb t₀ Cm t =
      Cm * Complex.exp (-Complex.I * ((∫ s in t₀..t, mb s : ℝ) : ℂ)) := by rfl

@[simp]
theorem chiZeroPlus_at_base (mb : ℝ → ℝ) (t₀ : ℝ) (Cp : ℂ) : chiZeroPlus mb t₀ Cp t₀ = Cp := by
  simp [chiZeroPlus_def]

@[simp]
theorem chiZeroMinus_at_base (mb : ℝ → ℝ) (t₀ : ℝ) (Cm : ℂ) : chiZeroMinus mb t₀ Cm t₀ = Cm := by
  simp [chiZeroMinus_def]

private lemma hasDerivAt_chiZero {mb : ℝ → ℝ} (hmb : Continuous mb) (t₀ : ℝ) (σ C : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ C * Complex.exp (σ * ((∫ u in t₀..s, mb u : ℝ) : ℂ)))
      (σ * (mb t : ℂ) * (C * Complex.exp (σ * ((∫ u in t₀..t, mb u : ℝ) : ℂ)))) t := by
  have hi : HasDerivAt (fun s : ℝ ↦ ∫ u in t₀..s, mb u) (mb t) t :=
    intervalIntegral.integral_hasDerivAt_right (hmb.intervalIntegrable t₀ t)
      (hmb.stronglyMeasurableAtFilter volume (𝓝 t)) hmb.continuousAt
  exact ((hi.ofReal_comp.const_mul σ).cexp.const_mul C).congr_deriv (by ring)

/-- Verification that `(chiZeroPlus, chiZeroMinus)` solves `SatisfiesChiFirst mb 0` for any
continuous mass `mb`. -/
theorem chiZero_satisfiesChiFirst {mb : ℝ → ℝ} (hmb : Continuous mb) (t₀ : ℝ) (Cp Cm : ℂ) :
    SatisfiesChiFirst mb 0 (chiZeroPlus mb t₀ Cp) (chiZeroMinus mb t₀ Cm) := by
  have hp : ∀ t : ℝ, HasDerivAt (chiZeroPlus mb t₀ Cp)
      (Complex.I * (mb t : ℂ) * chiZeroPlus mb t₀ Cp t) t := fun t ↦
    (hasDerivAt_chiZero hmb t₀ Complex.I Cp t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ chiZeroPlus_def mb t₀ Cp s)
  have hm : ∀ t : ℝ, HasDerivAt (chiZeroMinus mb t₀ Cm)
      (-Complex.I * (mb t : ℂ) * chiZeroMinus mb t₀ Cm t) t := fun t ↦
    (hasDerivAt_chiZero hmb t₀ (-Complex.I) Cm t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ chiZeroMinus_def mb t₀ Cm s)
  refine ⟨fun t ↦ (hp t).differentiableAt, fun t ↦ (hm t).differentiableAt,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [(hp t).deriv]; simp
  · rw [(hm t).deriv]; simp

/-- Uniqueness of the elementary $k = 0$ solution for continuous `mb`. -/
theorem eq_chiZero_of_satisfiesChiFirst_zero {mb : ℝ → ℝ} (hmb : Continuous mb) (t₀ : ℝ)
    {χp χm : ℝ → ℂ} (h : SatisfiesChiFirst mb 0 χp χm) (t : ℝ) :
    χp t = chiZeroPlus mb t₀ (χp t₀) t ∧ χm t = chiZeroMinus mb t₀ (χm t₀) t := by
  have hp_c : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ χp r * (1 * Complex.exp (-Complex.I * ((∫ u in t₀..r, mb u : ℝ) : ℂ)))) 0 s :=
    fun s ↦ ((h.differentiable_plus s).hasDerivAt.mul
      (hasDerivAt_chiZero hmb t₀ (-Complex.I) 1 s)).congr_deriv (by
        have hp0 : deriv χp s = Complex.I * (mb s : ℂ) * χp s := by simpa using h.deriv_plus s
        rw [hp0]; ring)
  have hm_c : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ χm r * (1 * Complex.exp (Complex.I * ((∫ u in t₀..r, mb u : ℝ) : ℂ)))) 0 s :=
    fun s ↦ ((h.differentiable_minus s).hasDerivAt.mul
      (hasDerivAt_chiZero hmb t₀ Complex.I 1 s)).congr_deriv (by
        have hm0 : deriv χm s = -Complex.I * (mb s : ℂ) * χm s := by simpa using h.deriv_minus s
        rw [hm0]; ring)
  have hp_eq := is_const_of_deriv_eq_zero (fun s ↦ (hp_c s).differentiableAt)
    (fun s ↦ (hp_c s).deriv) t t₀
  have hm_eq := is_const_of_deriv_eq_zero (fun s ↦ (hm_c s).differentiableAt)
    (fun s ↦ (hm_c s).deriv) t t₀
  simp only [intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mul_one] at hp_eq hm_eq
  exact ⟨by rw [chiZeroPlus_def, ← hp_eq, mul_assoc, ← Complex.exp_add]; simp,
    by rw [chiZeroMinus_def, ← hm_eq, mul_assoc, ← Complex.exp_add]; simp⟩

end Papers.arxiv_2610_29998
