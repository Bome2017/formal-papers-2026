module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gjerrit Meinsma, "Planar Pendulums in
   Complex Coordinates", arXiv:2609.15448, https://arxiv.org/abs/2609.15448. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_15448.ComplexMassMatrix

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Complex and Real Equations of Motion for Planar Pendulum Trees

This module formalizes the kinematics and Newtonian force balance in `ℂ` for arbitrary planar
pendulum trees (`\eqref{eq:cm}`, `\eqref{fizzz}`, `\eqref{xyzzz}`), the single-arm pendulum
derivation (Example 3.1), the general complex and real equations of motion and compression-force
formula (Theorem 3.3, `\eqref{ooo}`, `\eqref{ODEn}`, `\eqref{aaa}`, `\eqref{bbb}`), the
standard-angle formulation `\theta = \phi + \frac{\pi}{2} \mathbf{1}` (Section 4,
`\eqref{ODEtheta}`), and the double-pendulum reduction (Example 4.1) together with a counterexample
to the swapped velocity-squared indices in Example 4.1 of the source preprint.

## Main declarations

* `tipPositions` / `tipVelocities` / `tipAccelerations`: complex tip positions
  `z = S (ℓ ⊙ e^{iφ})` and their first and second time derivatives.
* `hasDerivAt_tipPositions` / `hasDerivAt_tipVelocities`: time differentiation of `z(t)`.
* `totalForce` / `newtonSecondLaw`: Newtonian force balance `m ⊙ z̈ = -i g m + B (λ ⊙ e^{iφ})`.
* `singleArm_newton_iff`: Example 3.1 for the single-arm pendulum.
* `newtonSecondLaw_iff_complexEOM` / `newtonSecondLaw_iff_realEOM_and_compression`:
  Theorem 3.3 deriving `\eqref{ooo}`, `\eqref{aaa}`, and `\eqref{bbb}`.
* `standardAngle` / `complexEOM_standardAngle` / `realEOM_standardAngle`: Section 4
  (`\label{sec4}`, `\eqref{ODEtheta}`) in standard hanging angle `θ = φ + (π/2) 1`.
* `doublePendulum_realEOM_iff`: repaired real double-pendulum equations (Example 4.1).
* `erratum_example41_swapped_velocities`: counterexample to the swapped `θ̇₁²` / `θ̇₂²` terms
  in Example 4.1 (lines 625–626 of `pendulumsincc.tex`).

## Source correspondence

* Section 2 (`\label{sec2}`, `\eqref{ODE}`): overview equation of motion.
* Section 3 (`\label{sec3}`, Example 3.1 `\label{SP}`, Theorem 3.3 `\label{CNFP}`): force balances,
  complex equation of motion `\eqref{ooo}`, real equation of motion `\eqref{aaa}`, and
  compression force formula `\eqref{bbb}`.
* Section 4 (`\label{sec4}`, `\eqref{ODEtheta}`, Example 4.1): standard angle and double pendulum.
-/

@[expose] public section

namespace Papers.arxiv_2609_15448

open Complex Matrix

section Kinematics

variable {n : ℕ}

/-- Complex tip positions `z = S [ℓ ⊙ e^{iφ}] ∈ ℂⁿ` (`\eqref{eq:cm}`). -/
noncomputable def tipPositions (S : Matrix (Fin n) (Fin n) ℝ)
    (ℓ φ : Fin n → ℝ) : Fin n → ℂ :=
  ofRealMat S *ᵥ (ofRealVec ℓ * expIVec φ)

/-- Complex tip velocities `ż = S [ℓ ⊙ e^{iφ} ⊙ (i φ̇)] ∈ ℂⁿ` (line 384). -/
noncomputable def tipVelocities (S : Matrix (Fin n) (Fin n) ℝ)
    (ℓ φ φ' : Fin n → ℝ) : Fin n → ℂ :=
  ofRealMat S *ᵥ (ofRealVec ℓ * expIVec φ * (Complex.I • ofRealVec φ'))

/-- Complex tip accelerations `z̈ = S [ℓ ⊙ e^{iφ} ⊙ (i φ̈ - φ̇^2)] ∈ ℂⁿ` (line 386). -/
noncomputable def tipAccelerations (S : Matrix (Fin n) (Fin n) ℝ)
    (ℓ φ φ' φ'' : Fin n → ℝ) : Fin n → ℂ :=
  ofRealMat S *ᵥ (ofRealVec ℓ * expIVec φ * (Complex.I • ofRealVec φ'' - ofRealVec (sqVec φ')))

/-- For a pendulum tree `T`, the tip position of the pivot-attached arm `k` is `ℓ_k e^{iφ_k}`. -/
theorem tipPositions_apply_of_parent_eq_none (T : PendulumTree n) (ℓ φ : Fin n → ℝ)
    {k : Fin n} (hk : T.parent k = none) :
    tipPositions T.connectivityMatrix ℓ φ k =
      (ℓ k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)) := by
  classical
  simp only [tipPositions, Matrix.mulVec, dotProduct, ofRealMat_apply, Pi.mul_apply,
    ofRealVec_apply, expIVec_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [T.connectivityMatrix_apply, T.isAncestorOrSelf_iff_of_parent_eq_none hk]
    simp [hjk]
  · intro hk'
    exact (hk' (Finset.mem_univ k)).elim

/-- For a pendulum tree `T`, if arm `k` attaches to parent arm `p`, then
`z_k = z_p + ℓ_k e^{iφ_k}`. -/
theorem tipPositions_apply_of_parent_eq_some (T : PendulumTree n) (ℓ φ : Fin n → ℝ)
    {k p : Fin n} (hk : T.parent k = some p) :
    tipPositions T.connectivityMatrix ℓ φ k =
      tipPositions T.connectivityMatrix ℓ φ p +
        (ℓ k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)) := by
  classical
  have hnot : ¬ T.IsAncestorOrSelf k p := T.not_isAncestorOrSelf_of_parent hk
  simp only [tipPositions, Matrix.mulVec, dotProduct, ofRealMat_apply, Pi.mul_apply,
    ofRealVec_apply, expIVec_apply]
  have hrow : ∀ j : Fin n,
      (T.connectivityMatrix k j : ℂ) =
        (T.connectivityMatrix p j : ℂ) + if j = k then 1 else 0 := by
    intro j
    rw [T.connectivityMatrix_apply, T.connectivityMatrix_apply,
      T.isAncestorOrSelf_iff_of_parent_eq_some hk]
    by_cases hjk : j = k
    · subst hjk
      simp [hnot]
    · simp [hjk]
  simp_rw [hrow, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Time derivative of `z(t) = S [ℓ ⊙ e^{iφ(t)}]` is `ż(t) = S [ℓ ⊙ e^{iφ(t)} ⊙ (i φ̇(t))]`. -/
theorem hasDerivAt_tipPositions (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ)
    {φ φ' : ℝ → Fin n → ℝ} {t : ℝ}
    (hφ : ∀ j : Fin n, HasDerivAt (fun s ↦ φ s j) (φ' t j) t) :
    ∀ k : Fin n,
      HasDerivAt (fun s ↦ tipPositions S ℓ (φ s) k) (tipVelocities S ℓ (φ t) (φ' t) k) t := by
  intro k
  simp only [tipPositions, tipVelocities, Matrix.mulVec, dotProduct, ofRealMat_apply,
    Pi.mul_apply, ofRealVec_apply, expIVec_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s ↦ (S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ s j : ℂ))))
        ((S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ t j : ℂ)) *
          (Complex.I * (φ' t j : ℂ)))) t := by
    intro j _
    exact ((((hφ j).ofReal_comp.const_mul Complex.I).cexp.const_mul (ℓ j : ℂ)).const_mul
      (S k j : ℂ)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum hterm

/-- Second time derivative of `z(t)` is `z̈(t) = S [ℓ ⊙ e^{iφ(t)} ⊙ (i φ̈(t) - φ̇(t)^2)]`. -/
theorem hasDerivAt_tipVelocities (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ)
    {φ φ' φ'' : ℝ → Fin n → ℝ} {t : ℝ}
    (hφ : ∀ j : Fin n, HasDerivAt (fun s ↦ φ s j) (φ' t j) t)
    (hφ' : ∀ j : Fin n, HasDerivAt (fun s ↦ φ' s j) (φ'' t j) t) :
    ∀ k : Fin n,
      HasDerivAt (fun s ↦ tipVelocities S ℓ (φ s) (φ' s) k)
        (tipAccelerations S ℓ (φ t) (φ' t) (φ'' t) k) t := by
  intro k
  simp only [tipVelocities, tipAccelerations, Matrix.mulVec, dotProduct, ofRealMat_apply,
    Pi.mul_apply, ofRealVec_apply, expIVec_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    sqVec_apply, Complex.ofReal_pow]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s ↦ (S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ s j : ℂ)) *
          (Complex.I * (φ' s j : ℂ))))
        ((S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ t j : ℂ)) *
          (Complex.I * (φ'' t j : ℂ) - (φ' t j : ℂ) ^ 2))) t := by
    intro j _
    have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (φ s j : ℂ)))
        (Complex.exp (Complex.I * (φ t j : ℂ)) * (Complex.I * (φ' t j : ℂ))) t :=
      ((hφ j).ofReal_comp.const_mul Complex.I).cexp
    have hvel : HasDerivAt (fun s ↦ Complex.I * (φ' s j : ℂ)) (Complex.I * (φ'' t j : ℂ)) t :=
      (hφ' j).ofReal_comp.const_mul Complex.I
    have hprod :
        HasDerivAt
          (fun s ↦ (S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ s j : ℂ)) *
            (Complex.I * (φ' s j : ℂ))))
          ((S k j : ℂ) * ((ℓ j : ℂ) *
            (Complex.exp (Complex.I * (φ t j : ℂ)) * (Complex.I * (φ' t j : ℂ)) *
                (Complex.I * (φ' t j : ℂ)) +
              Complex.exp (Complex.I * (φ t j : ℂ)) * (Complex.I * (φ'' t j : ℂ))))) t := by
      simpa only [mul_assoc] using ((hexp.fun_mul hvel).const_mul (ℓ j : ℂ)).const_mul (S k j : ℂ)
    exact hprod.congr_deriv (by
      calc
        (S k j : ℂ) * ((ℓ j : ℂ) *
            (Complex.exp (Complex.I * (φ t j : ℂ)) * (Complex.I * (φ' t j : ℂ)) *
                (Complex.I * (φ' t j : ℂ)) +
              Complex.exp (Complex.I * (φ t j : ℂ)) * (Complex.I * (φ'' t j : ℂ))))
          = (S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ t j : ℂ)) *
              (Complex.I * (φ'' t j : ℂ) + (Complex.I * Complex.I) * (φ' t j : ℂ) ^ 2)) := by
            ring
        _ = (S k j : ℂ) * ((ℓ j : ℂ) * Complex.exp (Complex.I * (φ t j : ℂ)) *
              (Complex.I * (φ'' t j : ℂ) - (φ' t j : ℂ) ^ 2)) := by
          rw [Complex.I_mul_I]
          ring)
  exact HasDerivAt.fun_sum hterm

end Kinematics

section ForceBalance

variable {n : ℕ}

/-- Total complex force `F = -i g m + B [λ ⊙ e^{iφ}] ∈ ℂⁿ` acting on the `n` joints
(`\eqref{fizzz}`). -/
noncomputable def totalForce (B : Matrix (Fin n) (Fin n) ℝ)
    (m φ lam : Fin n → ℝ) (g : ℝ) : Fin n → ℂ :=
  -(Complex.I * (g : ℂ)) • ofRealVec m + ofRealMat B *ᵥ (ofRealVec lam * expIVec φ)

/-- Newton's second law `m ⊙ z̈ = F` for a planar pendulum tree (`\eqref{xyzzz}`). -/
def NewtonSecondLaw (S B : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ φ' φ'' lam : Fin n → ℝ) (g : ℝ) : Prop :=
  ofRealVec m * tipAccelerations S ℓ φ φ' φ'' = totalForce B m φ lam g

/-- **Example 3.1 (`\label{SP}`, Single-arm pendulum)**: for `n = 1` with `S = B = 1`, `m₀ > 0`,
`ℓ₀ > 0`, Newton's second law `m₀ z̈ = -i g m₀ + λ e^{iφ}` holds if and only if
`φ̈ = -(g / ℓ₀) cos(φ)` and `λ = -m₀ ℓ₀ φ̇^2 + g m₀ sin(φ)`. -/
theorem singleArm_newton_iff {m₀ ℓ₀ : ℝ} (hm₀ : 0 < m₀) (hℓ₀ : 0 < ℓ₀)
    (φ₀ φ'₀ φ''₀ lam₀ g : ℝ) :
    NewtonSecondLaw (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ m₀) (fun _ ↦ ℓ₀) (fun _ ↦ φ₀) (fun _ ↦ φ'₀) (fun _ ↦ φ''₀)
        (fun _ ↦ lam₀) g ↔
      φ''₀ = -(g / ℓ₀) * Real.cos φ₀ ∧
        lam₀ = -m₀ * ℓ₀ * φ'₀ ^ 2 + g * m₀ * Real.sin φ₀ := by
  have hmne : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀.ne'
  have hℓne : (ℓ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ₀.ne'
  have hexpne : Complex.exp (Complex.I * (φ₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hunit : (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) ≠ 0 :=
    mul_ne_zero hmne (mul_ne_zero hℓne hexpne)
  simp only [NewtonSecondLaw, tipAccelerations, totalForce, funext_iff, Fin.forall_fin_one,
    Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, ofRealMat_apply, Matrix.one_apply, ite_true, Complex.ofReal_one,
    one_mul, Pi.mul_apply, ofRealVec_apply, expIVec_apply, Pi.smul_apply, smul_eq_mul,
    neg_mul, Pi.sub_apply, sqVec_apply, Complex.ofReal_pow, Pi.add_apply]
  have hmul_iff :
      (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
          (Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2)) =
        -(Complex.I * (g : ℂ) * (m₀ : ℂ)) + (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) ↔
      Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2 =
        -Complex.I * ((g : ℂ) / (ℓ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) +
          (lam₀ : ℂ) / ((m₀ : ℂ) * (ℓ₀ : ℂ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · apply mul_left_cancel₀ hunit
      calc
        (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
            (Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2)
          = (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
              (Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2)) := by ring
        _ = -(Complex.I * (g : ℂ) * (m₀ : ℂ)) +
              (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := h
        _ = (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
              (-Complex.I * ((g : ℂ) / (ℓ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) +
                (lam₀ : ℂ) / ((m₀ : ℂ) * (ℓ₀ : ℂ))) := by
            have h1 :
                Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) = 1 := by
              rw [← Complex.exp_add]
              simp
            calc
              -(Complex.I * (g : ℂ) * (m₀ : ℂ)) + (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))
                = -(Complex.I * (g : ℂ) * (m₀ : ℂ)) * 1 +
                    (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by ring
              _ = -(Complex.I * (g : ℂ) * (m₀ : ℂ)) *
                    (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ))) +
                    (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by rw [h1]
              _ = (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
                    (-Complex.I * ((g : ℂ) / (ℓ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) +
                      (lam₀ : ℂ) / ((m₀ : ℂ) * (ℓ₀ : ℂ))) := by
                  field_simp [hmne, hℓne]
    · calc
        (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
            (Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2))
          = (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
              (Complex.I * (φ''₀ : ℂ) - (φ'₀ : ℂ) ^ 2) := by ring
        _ = (m₀ : ℂ) * ((ℓ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
              (-Complex.I * ((g : ℂ) / (ℓ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) +
                (lam₀ : ℂ) / ((m₀ : ℂ) * (ℓ₀ : ℂ))) := by rw [h]
        _ = -(Complex.I * (g : ℂ) * (m₀ : ℂ)) *
              (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ))) +
              (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
            field_simp [hmne, hℓne]
        _ = -(Complex.I * (g : ℂ) * (m₀ : ℂ)) +
              (lam₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
            have h1 :
                Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ)) = 1 := by
              rw [← Complex.exp_add]
              simp
            rw [h1]
            ring
  rw [hmul_iff, Complex.ext_iff]
  have hexp_neg : Complex.exp (-Complex.I * (φ₀ : ℂ)) =
      (Real.cos φ₀ : ℂ) - Complex.I * (Real.sin φ₀ : ℂ) := by
    have : -Complex.I * (φ₀ : ℂ) = ((-φ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_neg]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul,
    zero_sub, sub_self, sq, Complex.add_re, Complex.neg_re, Complex.sub_im, Complex.mul_im,
    add_zero, zero_add, sub_zero, neg_zero, Complex.add_im, Complex.neg_im]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · calc
        φ''₀ = -(-1 * 0) * -Real.sin φ₀ + -1 * (g / ℓ₀) * Real.cos φ₀ := him
        _ = -(g / ℓ₀ * Real.cos φ₀) := by ring
    · have h1 : -(φ'₀ * φ'₀) = -(g / ℓ₀) * Real.sin φ₀ + lam₀ / (m₀ * ℓ₀) := by
        calc
          -(φ'₀ * φ'₀) =
              -(-1 * 0) * Real.cos φ₀ - -1 * (g / ℓ₀) * -Real.sin φ₀ + lam₀ / (m₀ * ℓ₀) := hre
          _ = -(g / ℓ₀) * Real.sin φ₀ + lam₀ / (m₀ * ℓ₀) := by ring
      have hmℓ : m₀ * ℓ₀ ≠ 0 := mul_ne_zero hm₀.ne' hℓ₀.ne'
      calc
        lam₀ = (m₀ * ℓ₀) * (lam₀ / (m₀ * ℓ₀)) := by field_simp [hmℓ]
        _ = (m₀ * ℓ₀) * (-(φ'₀ * φ'₀) + (g / ℓ₀) * Real.sin φ₀) := by rw [h1]; ring
        _ = -(m₀ * ℓ₀ * (φ'₀ * φ'₀)) + g * m₀ * Real.sin φ₀ := by
            field_simp [hℓ₀.ne']
  · rintro ⟨hφ'', hlam⟩
    refine ⟨?_, ?_⟩
    · rw [hlam]
      have hmℓ : m₀ * ℓ₀ ≠ 0 := mul_ne_zero hm₀.ne' hℓ₀.ne'
      field_simp [hmℓ, hℓ₀.ne']
      ring
    · linarith

/-- **Theorem 3.3 (Complex equation of motion `\eqref{ooo}`)**: assuming `S` is invertible,
`Sᵀ * B = 1`, and `ℓ > 0`, Newton's second law `\eqref{xyzzz}` is equivalent to
`ℳ(φ) (i φ̈ - φ̇^2) = -i g e^{-iφ} ⊙ ℓ ⊙ (Sᵀ m) + ℓ ⊙ λ`. -/
theorem newtonSecondLaw_iff_complexEOM
    {S B : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hSB : Sᵀ * B = 1)
    {m ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (φ φ' φ'' lam : Fin n → ℝ) (g : ℝ) :
    NewtonSecondLaw S B m ℓ φ φ' φ'' lam g ↔
      complexMassMatrix S m ℓ φ *ᵥ (Complex.I • ofRealVec φ'' - ofRealVec (sqVec φ')) =
        -(Complex.I * (g : ℂ)) • (negExpIVec φ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) +
          ofRealVec ℓ * ofRealVec lam := by
  let P : Matrix (Fin n) (Fin n) ℂ := diagonal (negExpIVec φ * ofRealVec ℓ) * (ofRealMat S)ᵀ
  have hP_unit : IsUnit P := by
    have hdiag : IsUnit (diagonal (negExpIVec φ * ofRealVec ℓ)) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      simp [(hℓ i).ne', Complex.exp_ne_zero]
    have hSt : IsUnit (ofRealMat S)ᵀ := by
      rcases hS with ⟨u, rfl⟩
      refine ⟨⟨(ofRealMat u.val)ᵀ, (ofRealMat u.inv)ᵀ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.transpose_mul, ← ofRealMat_mul, u.inv_val]
        ext i j
        by_cases hij : i = j
        · simp [hij, Matrix.one_apply]
        · simp [hij, Ne.symm hij]
      · rw [← Matrix.transpose_mul, ← ofRealMat_mul, u.val_inv]
        ext i j
        by_cases hij : i = j
        · simp [hij, Matrix.one_apply]
        · simp [hij, Ne.symm hij]
    exact hdiag.mul hSt
  have hmulVec_iff :
      ofRealVec m * tipAccelerations S ℓ φ φ' φ'' = totalForce B m φ lam g ↔
        P *ᵥ (ofRealVec m * tipAccelerations S ℓ φ φ' φ'') = P *ᵥ totalForce B m φ lam g :=
    (Matrix.mulVec_injective_of_isUnit hP_unit).eq_iff.symm
  rw [NewtonSecondLaw, hmulVec_iff]
  have hlhs :
      P *ᵥ (ofRealVec m * tipAccelerations S ℓ φ φ' φ'') =
        complexMassMatrix S m ℓ φ *ᵥ (Complex.I • ofRealVec φ'' - ofRealVec (sqVec φ')) := by
    have hm_diag :
        ofRealVec m * tipAccelerations S ℓ φ φ' φ'' =
          diagonal (ofRealVec m) *ᵥ tipAccelerations S ℓ φ φ' φ'' := by
      rw [diagonal_mulVec_eq_mul]
    rw [hm_diag, complexMassMatrix_def]
    simp only [P, tipAccelerations, ← Matrix.mulVec_mulVec,
      diagonal_mulVec_eq_mul, Matrix.mul_assoc]
  have hrhs :
      P *ᵥ totalForce B m φ lam g =
        -(Complex.I * (g : ℂ)) • (negExpIVec φ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) +
          ofRealVec ℓ * ofRealVec lam := by
    have hSBc : (ofRealMat S)ᵀ * ofRealMat B = 1 := by
      rw [ofRealMat_transpose, ← ofRealMat_mul, hSB]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    simp only [P, totalForce, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ofRealMat_transpose, ofRealMat_mulVec, diagonal_mulVec_eq_mul]
    have hBterm :
        (ofRealMat Sᵀ) *ᵥ (ofRealMat B *ᵥ (ofRealVec lam * expIVec φ)) =
          ofRealVec lam * expIVec φ := by
      rw [Matrix.mulVec_mulVec, ← ofRealMat_transpose, hSBc, Matrix.one_mulVec]
    rw [hBterm]
    congr 1
    ext i
    have hexp :
        Complex.exp (-Complex.I * (φ i : ℂ)) * Complex.exp (Complex.I * (φ i : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    simp only [Pi.mul_apply, negExpIVec_apply, ofRealVec_apply, expIVec_apply]
    calc
      Complex.exp (-Complex.I * (φ i : ℂ)) * (ℓ i : ℂ) *
          ((lam i : ℂ) * Complex.exp (Complex.I * (φ i : ℂ)))
        = (Complex.exp (-Complex.I * (φ i : ℂ)) * Complex.exp (Complex.I * (φ i : ℂ))) *
            ((ℓ i : ℂ) * (lam i : ℂ)) := by ring
      _ = (ℓ i : ℂ) * (lam i : ℂ) := by rw [hexp, one_mul]
  rw [hlhs, hrhs]

/-- The real equation of motion `\eqref{ODEn}` / `\eqref{aaa}` for angle `φ`. -/
noncomputable def RealEOM (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ φ' φ'' : Fin n → ℝ) (g : ℝ) : Prop :=
  realMassMatrix S m ℓ φ *ᵥ φ'' - imagMassMatrix S m ℓ φ *ᵥ sqVec φ' =
    -(g • (cosVec φ * ℓ * (Sᵀ *ᵥ m)))

/-- Solved form `\eqref{aaa}` of the real equation of motion:
`φ̈ = ℳ_re(φ)⁻¹ [ℳ_im(φ) φ̇^2 - g cos(φ) ⊙ ℓ ⊙ (Sᵀ m)]`. -/
theorem realEOM_iff_solved {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (φ φ' φ'' : Fin n → ℝ) (g : ℝ) :
    RealEOM S m ℓ φ φ' φ'' g ↔
      φ'' = (realMassMatrix S m ℓ φ)⁻¹ *ᵥ
        (imagMassMatrix S m ℓ φ *ᵥ sqVec φ' - g • (cosVec φ * ℓ * (Sᵀ *ᵥ m))) := by
  have hunit := isUnit_realMassMatrix hS hm hℓ φ
  let : Invertible (realMassMatrix S m ℓ φ) := hunit.invertible
  rw [RealEOM, sub_eq_iff_eq_add, sub_eq_add_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((realMassMatrix S m ℓ φ)⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, add_comm] using hmul
  · have hmul := congrArg (realMassMatrix S m ℓ φ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, add_comm] using hmul

/-- The compression-force formula `\eqref{bbb}`:
`λ = g sin(φ) ⊙ (Sᵀ m) - ℓ⁻¹ ⊙ [ℳ_im(φ) φ̈ + ℳ_re(φ) φ̇^2]`. -/
noncomputable def CompressionFormula (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ φ' φ'' lam : Fin n → ℝ) (g : ℝ) : Prop :=
  lam = g • (sinVec φ * (Sᵀ *ᵥ m)) -
    (fun i ↦ (ℓ i)⁻¹) * (imagMassMatrix S m ℓ φ *ᵥ φ'' + realMassMatrix S m ℓ φ *ᵥ sqVec φ')

/-- **Theorem 3.3 (Real equation of motion `\eqref{aaa}` and compression forces `\eqref{bbb}`)**:
splitting the complex equation of motion `\eqref{ooo}` into imaginary and real parts shows that
Newton's second law holds if and only if both `RealEOM` (`\eqref{ODEn}`/`\eqref{aaa}`) and
`CompressionFormula` (`\eqref{bbb}`) hold. -/
theorem newtonSecondLaw_iff_realEOM_and_compression
    {S B : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hSB : Sᵀ * B = 1)
    {m ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (φ φ' φ'' lam : Fin n → ℝ) (g : ℝ) :
    NewtonSecondLaw S B m ℓ φ φ' φ'' lam g ↔
      RealEOM S m ℓ φ φ' φ'' g ∧ CompressionFormula S m ℓ φ φ' φ'' lam g := by
  rw [newtonSecondLaw_iff_complexEOM hS hSB hℓ, complexMassMatrix_eq_re_add_im]
  have hlhs_decomp :
      (ofRealMat (realMassMatrix S m ℓ φ) + Complex.I • ofRealMat (imagMassMatrix S m ℓ φ)) *ᵥ
        (Complex.I • ofRealVec φ'' - ofRealVec (sqVec φ')) =
      ofRealVec (-(realMassMatrix S m ℓ φ *ᵥ sqVec φ') - imagMassMatrix S m ℓ φ *ᵥ φ'') +
        Complex.I •
          ofRealVec (realMassMatrix S m ℓ φ *ᵥ φ'' - imagMassMatrix S m ℓ φ *ᵥ sqVec φ') := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, ofRealMat_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
    have hsum :
        (∑ x, ((realMassMatrix S m ℓ φ i x : ℂ) + Complex.I * (imagMassMatrix S m ℓ φ i x : ℂ)) *
          (Complex.I * (φ'' x : ℂ) - (sqVec φ' x : ℂ))) =
        ∑ x, (-((realMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ)) -
          (imagMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ) +
          (Complex.I * ((realMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ)) -
            Complex.I * ((imagMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ)))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc
        ((realMassMatrix S m ℓ φ i x : ℂ) + Complex.I * (imagMassMatrix S m ℓ φ i x : ℂ)) *
            (Complex.I * (φ'' x : ℂ) - (sqVec φ' x : ℂ))
          = -((realMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ)) +
              (Complex.I * Complex.I) * ((imagMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ)) +
              (Complex.I * ((realMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ)) -
                Complex.I * ((imagMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ))) := by ring
        _ = -((realMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ)) -
              (imagMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ) +
              (Complex.I * ((realMassMatrix S m ℓ φ i x : ℂ) * (φ'' x : ℂ)) -
                Complex.I * ((imagMassMatrix S m ℓ φ i x : ℂ) * (sqVec φ' x : ℂ))) := by
            rw [Complex.I_mul_I]
            ring
    rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring
  have hrhs_decomp :
      -(Complex.I * (g : ℂ)) • (negExpIVec φ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) +
        ofRealVec ℓ * ofRealVec lam =
      ofRealVec (-(g • (sinVec φ * ℓ * (Sᵀ *ᵥ m))) + ℓ * lam) +
        Complex.I • ofRealVec (-(g • (cosVec φ * ℓ * (Sᵀ *ᵥ m)))) := by
    ext i
    have hexp_neg : Complex.exp (-Complex.I * (φ i : ℂ)) =
        (Real.cos (φ i) : ℂ) - Complex.I * (Real.sin (φ i) : ℂ) := by
      have : -Complex.I * (φ i : ℂ) = (-((φ i : ℂ))) * Complex.I := by ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      negExpIVec_apply, ofRealVec_apply, sinVec_apply, cosVec_apply, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_mul]
    rw [hexp_neg]
    calc
      -(Complex.I * (g : ℂ)) *
          (((Real.cos (φ i) : ℂ) - Complex.I * (Real.sin (φ i) : ℂ)) *
            (ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ)) +
        (ℓ i : ℂ) * (lam i : ℂ)
        = (Complex.I * Complex.I) * ((g : ℂ) * ((Real.sin (φ i) : ℂ) *
            ((ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ)))) + (ℓ i : ℂ) * (lam i : ℂ) +
          Complex.I * (-((g : ℂ) * ((Real.cos (φ i) : ℂ) *
            ((ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ))))) := by ring
      _ = -((g : ℂ) * ((Real.sin (φ i) : ℂ) * ((ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ)))) +
            (ℓ i : ℂ) * (lam i : ℂ) +
          Complex.I * (-((g : ℂ) * ((Real.cos (φ i) : ℂ) *
            ((ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ))))) := by
          rw [Complex.I_mul_I]
          ring
      _ = -((g : ℂ) * ((Real.sin (φ i) : ℂ) * (ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ))) +
            (ℓ i : ℂ) * (lam i : ℂ) +
          Complex.I * (-((g : ℂ) * ((Real.cos (φ i) : ℂ) * (ℓ i : ℂ) * ((Sᵀ *ᵥ m) i : ℂ)))) := by
          ring
  rw [hlhs_decomp, hrhs_decomp]
  have hvec_iff :
      ∀ a b c d : Fin n → ℝ,
        ofRealVec a + Complex.I • ofRealVec b = ofRealVec c + Complex.I • ofRealVec d ↔
          b = d ∧ a = c := by
    intro a b c d
    simp only [funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply,
      Complex.ext_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩, fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩⟩
  rw [hvec_iff]
  refine and_congr Iff.rfl ?_
  rw [CompressionFormula, funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hℓne : ℓ i ≠ 0 := (hℓ i).ne'
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    sinVec_apply]
  constructor
  · intro h
    have hmul : ℓ i * lam i =
        ℓ i * (g * (Real.sin (φ i) * (Sᵀ *ᵥ m) i) -
          (ℓ i)⁻¹ * ((imagMassMatrix S m ℓ φ *ᵥ φ'') i +
            (realMassMatrix S m ℓ φ *ᵥ sqVec φ') i)) := by
      calc
        ℓ i * lam i = -(realMassMatrix S m ℓ φ *ᵥ sqVec φ') i -
            (imagMassMatrix S m ℓ φ *ᵥ φ'') i + g * (Real.sin (φ i) * (ℓ i * (Sᵀ *ᵥ m) i)) := by
          linarith
        _ = ℓ i * (g * (Real.sin (φ i) * (Sᵀ *ᵥ m) i) -
              (ℓ i)⁻¹ * ((imagMassMatrix S m ℓ φ *ᵥ φ'') i +
                (realMassMatrix S m ℓ φ *ᵥ sqVec φ') i)) := by
          field_simp [hℓne]
          ring
    exact mul_left_cancel₀ hℓne hmul
  · intro h
    rw [h]
    field_simp [hℓne]
    ring

end ForceBalance

section StandardAngle

variable {n : ℕ}

/-- Standard angle `θ := φ + (π/2) 1` measured from the downward vertical hanging position
(Section 4, line 576). -/
noncomputable def standardAngle (φ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ φ i + Real.pi / 2

@[simp]
theorem standardAngle_apply (φ : Fin n → ℝ) (i : Fin n) :
    standardAngle φ i = φ i + Real.pi / 2 :=
  rfl

@[simp]
theorem complexMassMatrix_standardAngle (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    complexMassMatrix S m ℓ (standardAngle φ) = complexMassMatrix S m ℓ φ :=
  complexMassMatrix_add_const S m ℓ φ (Real.pi / 2)

@[simp]
theorem realMassMatrix_standardAngle (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    realMassMatrix S m ℓ (standardAngle φ) = realMassMatrix S m ℓ φ :=
  realMassMatrix_add_const S m ℓ φ (Real.pi / 2)

@[simp]
theorem imagMassMatrix_standardAngle (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    imagMassMatrix S m ℓ (standardAngle φ) = imagMassMatrix S m ℓ φ :=
  imagMassMatrix_add_const S m ℓ φ (Real.pi / 2)

@[simp]
theorem sinVec_standardAngle (φ : Fin n → ℝ) :
    sinVec (standardAngle φ) = cosVec φ := by
  ext i
  simp [Real.sin_add_pi_div_two]

@[simp]
theorem negExpIVec_standardAngle (φ : Fin n → ℝ) :
    negExpIVec (standardAngle φ) = -(Complex.I • negExpIVec φ) := by
  ext i
  simp only [negExpIVec_apply, standardAngle_apply, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have harg :
      -Complex.I * ((φ i : ℂ) + (Real.pi : ℂ) / 2) =
        -Complex.I * (φ i : ℂ) + (-((Real.pi : ℂ) / 2)) * Complex.I := by ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  simp only [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- **Section 4 (Complex equation of motion in standard angle `θ`, line 583)**:
`ℳ(θ) [i θ̈ - θ̇^2] - g e^{-iθ} ⊙ ℓ ⊙ (Sᵀ m) - ℓ ⊙ λ = 0`. -/
theorem complexEOM_standardAngle (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ θ' θ'' lam : Fin n → ℝ) (g : ℝ) :
    let θ := standardAngle φ
    complexMassMatrix S m ℓ φ *ᵥ (Complex.I • ofRealVec θ'' - ofRealVec (sqVec θ')) =
      -(Complex.I * (g : ℂ)) • (negExpIVec φ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) +
        ofRealVec ℓ * ofRealVec lam ↔
    complexMassMatrix S m ℓ θ *ᵥ (Complex.I • ofRealVec θ'' - ofRealVec (sqVec θ')) -
      (g : ℂ) • (negExpIVec θ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) -
      ofRealVec ℓ * ofRealVec lam = 0 := by
  intro θ
  have hθ : θ = standardAngle φ := rfl
  rw [hθ, complexMassMatrix_standardAngle, negExpIVec_standardAngle]
  have hterm :
      -(Complex.I * (g : ℂ)) • (negExpIVec φ * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) =
        (g : ℂ) • (-(Complex.I • negExpIVec φ) * ofRealVec ℓ * ofRealVec (Sᵀ *ᵥ m)) := by
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hterm, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- **Section 4 (Real equation of motion `\eqref{ODEtheta}`, line 588)**:
`ℳ_re(θ) θ̈ - ℳ_im(θ) θ̇^2 + g ℓ ⊙ (Sᵀ m) ⊙ sin(θ) = 0`. -/
theorem realEOM_standardAngle (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ θ' θ'' : Fin n → ℝ) (g : ℝ) :
    let θ := standardAngle φ
    RealEOM S m ℓ φ θ' θ'' g ↔
      realMassMatrix S m ℓ θ *ᵥ θ'' - imagMassMatrix S m ℓ θ *ᵥ sqVec θ' +
        g • (ℓ * (Sᵀ *ᵥ m) * sinVec θ) = 0 := by
  intro θ
  have hθ : θ = standardAngle φ := rfl
  rw [RealEOM, hθ, realMassMatrix_standardAngle, imagMassMatrix_standardAngle,
    sinVec_standardAngle, add_eq_zero_iff_eq_neg]
  have hcomm : ℓ * (Sᵀ *ᵥ m) * cosVec φ = cosVec φ * ℓ * (Sᵀ *ᵥ m) := by
    ext i
    simp only [Pi.mul_apply]
    ring
  rw [hcomm]

/-- **Example 4.1 (Double pendulum — complex, real, and imaginary mass matrices, lines 605–618)**:
explicit entries of `ℳ(θ)`, `ℳ_re(θ)`, and `ℳ_im(θ)` for `S = [1 0; 1 1]`. -/
theorem doublePendulum_massMatrix_entries (m ℓ θ : Fin 2 → ℝ) :
    let S := PendulumTree.doublePendulum.connectivityMatrix
    complexMassMatrix S m ℓ θ =
      Matrix.of ![
        ![((ℓ 0) ^ 2 * (m 0 + m 1) : ℂ),
          (ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
            Complex.exp (-Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)))],
        ![(ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
            Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))),
          ((ℓ 1) ^ 2 * m 1 : ℂ)]] ∧
    realMassMatrix S m ℓ θ =
      Matrix.of ![
        ![(ℓ 0) ^ 2 * (m 0 + m 1), ℓ 0 * ℓ 1 * m 1 * Real.cos (θ 0 - θ 1)],
        ![ℓ 0 * ℓ 1 * m 1 * Real.cos (θ 0 - θ 1), (ℓ 1) ^ 2 * m 1]] ∧
    imagMassMatrix S m ℓ θ =
      Matrix.of ![
        ![0, -(ℓ 0 * ℓ 1 * m 1 * Real.sin (θ 0 - θ 1))],
        ![ℓ 0 * ℓ 1 * m 1 * Real.sin (θ 0 - θ 1), 0]] := by
  intro S
  have hS : S = Matrix.of ![![1, 0], ![1, 1]] :=
    PendulumTree.doublePendulum_connectivityMatrix
  have hcm :
      complexMassMatrix S m ℓ θ =
        Matrix.of ![
          ![((ℓ 0) ^ 2 * (m 0 + m 1) : ℂ),
            (ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
              Complex.exp (-Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)))],
          ![(ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
              Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))),
            ((ℓ 1) ^ 2 * m 1 : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [complexMassMatrix_apply, hS, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
        Fin.isValue]
    · have hexp :
          Complex.exp (-Complex.I * (θ 0 : ℂ)) * Complex.exp (Complex.I * (θ 0 : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc
        Complex.exp (-Complex.I * (θ 0 : ℂ)) * (ℓ 0 : ℂ) *
            ((1 : ℝ) * (m 0 : ℂ) * (1 : ℝ) + (1 : ℝ) * (m 1 : ℂ) * (1 : ℝ)) * (ℓ 0 : ℂ) *
            Complex.exp (Complex.I * (θ 0 : ℂ))
          = (Complex.exp (-Complex.I * (θ 0 : ℂ)) * Complex.exp (Complex.I * (θ 0 : ℂ))) *
              ((ℓ 0 : ℂ) ^ 2 * ((m 0 : ℂ) + (m 1 : ℂ))) := by push_cast; ring
        _ = (ℓ 0 : ℂ) ^ 2 * ((m 0 : ℂ) + (m 1 : ℂ)) := by rw [hexp, one_mul]
    · have hexp :
          Complex.exp (-Complex.I * (θ 0 : ℂ)) * Complex.exp (Complex.I * (θ 1 : ℂ)) =
            Complex.exp (-Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc
        Complex.exp (-Complex.I * (θ 0 : ℂ)) * (ℓ 0 : ℂ) *
            ((1 : ℝ) * (m 0 : ℂ) * (0 : ℝ) + (1 : ℝ) * (m 1 : ℂ) * (1 : ℝ)) * (ℓ 1 : ℂ) *
            Complex.exp (Complex.I * (θ 1 : ℂ))
          = ((ℓ 0 * ℓ 1 * m 1 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (θ 0 : ℂ)) * Complex.exp (Complex.I * (θ 1 : ℂ))) := by
            push_cast; ring
        _ = ((ℓ 0 * ℓ 1 * m 1 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by rw [hexp]
        _ = (ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
              Complex.exp (-Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by push_cast; ring
    · have hexp :
          Complex.exp (-Complex.I * (θ 1 : ℂ)) * Complex.exp (Complex.I * (θ 0 : ℂ)) =
            Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc
        Complex.exp (-Complex.I * (θ 1 : ℂ)) * (ℓ 1 : ℂ) *
            ((0 : ℝ) * (m 0 : ℂ) * (1 : ℝ) + (1 : ℝ) * (m 1 : ℂ) * (1 : ℝ)) * (ℓ 0 : ℂ) *
            Complex.exp (Complex.I * (θ 0 : ℂ))
          = ((ℓ 0 * ℓ 1 * m 1 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (θ 1 : ℂ)) * Complex.exp (Complex.I * (θ 0 : ℂ))) := by
            push_cast; ring
        _ = ((ℓ 0 * ℓ 1 * m 1 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by rw [hexp]
        _ = (ℓ 0 : ℂ) * (ℓ 1 : ℂ) * (m 1 : ℂ) *
              Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ))) := by push_cast; ring
    · have hexp :
          Complex.exp (-Complex.I * (θ 1 : ℂ)) * Complex.exp (Complex.I * (θ 1 : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc
        Complex.exp (-Complex.I * (θ 1 : ℂ)) * (ℓ 1 : ℂ) *
            ((0 : ℝ) * (m 0 : ℂ) * (0 : ℝ) + (1 : ℝ) * (m 1 : ℂ) * (1 : ℝ)) * (ℓ 1 : ℂ) *
            Complex.exp (Complex.I * (θ 1 : ℂ))
          = (Complex.exp (-Complex.I * (θ 1 : ℂ)) * Complex.exp (Complex.I * (θ 1 : ℂ))) *
              ((ℓ 1 : ℂ) ^ 2 * (m 1 : ℂ)) := by push_cast; ring
        _ = (ℓ 1 : ℂ) ^ 2 * (m 1 : ℂ) := by rw [hexp, one_mul]
  refine ⟨hcm, ?_, ?_⟩
  · ext i j
    rw [realMassMatrix_def, hcm]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.map_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    · norm_cast
    · have harg :
          -Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)) = ((-(θ 0 - θ 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      ring
    · have harg :
          Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)) = ((θ 0 - θ 1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      ring
    · norm_cast
  · ext i j
    rw [imagMassMatrix_def, hcm]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.map_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    · norm_cast
    · have harg :
          -Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)) = ((-(θ 0 - θ 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [← Complex.ofReal_mul, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        mul_neg]
      ring
    · have harg :
          Complex.I * ((θ 0 : ℂ) - (θ 1 : ℂ)) = ((θ 0 - θ 1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [← Complex.ofReal_mul, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      ring
    · norm_cast

/-- **Example 4.1 (Double pendulum — repaired componentwise real ODEs, lines 620–629)**:
for `S = [1 0; 1 1]`, the real equation of motion `\eqref{ODEtheta}` expands to the two coupled
equations with `θ̇₂^2` in the first row and `θ̇₁^2` in the second row. -/
theorem doublePendulum_realEOM_iff (m ℓ θ θ' θ'' : Fin 2 → ℝ) (g : ℝ) :
    let S := PendulumTree.doublePendulum.connectivityMatrix
    realMassMatrix S m ℓ θ *ᵥ θ'' - imagMassMatrix S m ℓ θ *ᵥ sqVec θ' +
        g • (ℓ * (Sᵀ *ᵥ m) * sinVec θ) = 0 ↔
      ((ℓ 0) ^ 2 * (m 0 + m 1) * θ'' 0 + ℓ 0 * ℓ 1 * m 1 * Real.cos (θ 0 - θ 1) * θ'' 1 -
          (-(ℓ 0 * ℓ 1 * m 1 * Real.sin (θ 0 - θ 1) * (θ' 1) ^ 2)) +
          g * (Real.sin (θ 0) * ℓ 0 * (m 0 + m 1)) = 0) ∧
      (ℓ 0 * ℓ 1 * m 1 * Real.cos (θ 0 - θ 1) * θ'' 0 + (ℓ 1) ^ 2 * m 1 * θ'' 1 -
          (ℓ 0 * ℓ 1 * m 1 * Real.sin (θ 0 - θ 1) * (θ' 0) ^ 2) +
          g * (Real.sin (θ 1) * ℓ 1 * m 1) = 0) := by
  intro S
  obtain ⟨_, hre, him⟩ := doublePendulum_massMatrix_entries m ℓ θ
  have hS : S = Matrix.of ![![1, 0], ![1, 1]] :=
    PendulumTree.doublePendulum_connectivityMatrix
  rw [hre, him, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, sqVec_apply,
    sinVec_apply, Pi.zero_apply, Matrix.transpose_apply, hS]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- **Counterexample for Source Erratum (Example 4.1, lines 625–626 of `pendulumsincc.tex`)**:
for the double pendulum with unit lengths `ℓ = [1, 1]`, unit masses `m = [1, 1]`, angles
`θ = [π/2, 0]`, angular velocities `θ' = [0, 1]`, angular accelerations `θ'' = [-1/2, 0]`,
and `g = 0`, the true equation of motion `\eqref{ODEtheta}` holds (`LHS = 0`), whereas replacing
`[θ̇₂^2, θ̇₁^2]` by `[θ̇₁^2, θ̇₂^2]` as printed in lines 625–626 yields `[-1, 0] ≠ 0`. -/
theorem erratum_example41_swapped_velocities :
    let S := PendulumTree.doublePendulum.connectivityMatrix
    let m : Fin 2 → ℝ := ![1, 1]
    let ℓ : Fin 2 → ℝ := ![1, 1]
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let θ' : Fin 2 → ℝ := ![0, 1]
    let θ'' : Fin 2 → ℝ := ![-1 / 2, 0]
    let g : ℝ := 0
    realMassMatrix S m ℓ θ *ᵥ θ'' - imagMassMatrix S m ℓ θ *ᵥ sqVec θ' +
        g • (ℓ * (Sᵀ *ᵥ m) * sinVec θ) = 0 ∧
      ((ℓ 0) ^ 2 * (m 0 + m 1) * θ'' 0 + ℓ 0 * ℓ 1 * m 1 * Real.cos (θ 0 - θ 1) * θ'' 1 -
          (-(ℓ 0 * ℓ 1 * m 1 * Real.sin (θ 0 - θ 1) * (θ' 0) ^ 2)) +
          g * (Real.sin (θ 0) * ℓ 0 * (m 0 + m 1)) ≠ 0) := by
  intro S m ℓ θ θ' θ'' g
  refine ⟨?_, ?_⟩
  · have hiff :
        realMassMatrix S m ℓ θ *ᵥ θ'' - imagMassMatrix S m ℓ θ *ᵥ sqVec θ' +
            g • (ℓ * (Sᵀ *ᵥ m) * sinVec θ) = 0 ↔ _ :=
      doublePendulum_realEOM_iff m ℓ θ θ' θ'' g
    rw [hiff]
    norm_num [m, ℓ, θ, θ', θ'', g]
  · norm_num [m, ℓ, θ, θ', θ'', g]

end StandardAngle

end Papers.arxiv_2609_15448
