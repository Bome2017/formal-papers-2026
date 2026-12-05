module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.PeriodicBanded
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredOperator
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic-Velocity Advection-Diffusion-Reaction Discretization and LCU (Section 4.3)

Formalizes Section 4.3 (`eq:matrixdiscperc`, Equation (35), `main.tex` lines 486–512) of Zecchi
et al., *Block encoding of sparse matrices with a periodic diagonal structure*
(`arXiv:2602.10589v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `advection_varVel_hasDerivAt`: product-rule derivative $\partial_x(\sin(\omega x)\psi(x))$.
2. Semi-discrete (`adrVelocityMat`, `adrVelocityWrittenMat`) and forward-Euler
   (`adrVelocityExactEulerMat`, `adrVelocityEulerMat`) matrices and complex lifts.
3. 6-term left-multiplied LCU decompositions (`adrVelocityMatC_eq_leftMult_lcu`,
   `adrVelocityWrittenMatC_eq_leftMult_lcu`, `adrVelocityExactEulerMatC_eq_leftMult_lcu`,
   `adrVelocityEulerMatC_eq_leftMult_lcu`).
4. General $\omega \in \mathbb{R}$ signed-branch 4-ancilla LCU circuit (`adrVelocitySignedCircuit`),
   constructive `PREP` existence theorems, and legacy `adrVelocityEulerCircuit` API.
5. `centeredFunDiffOp` and `forwardEulerStep` discretization bridges and CFL $L^\infty$
   contractions.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker

/-! ### 1. Effective reaction derivative identity (`main.tex` line 490) -/

/-- Product-rule expansion of the variable-velocity advection derivative (`main.tex` line 490):
for $c(y) = \sin(\omega y)$, $\frac{\partial(c\psi)}{\partial x} =
\omega \cos(\omega x)\,\psi(x) + \sin(\omega x)\,\psi'(x)$. -/
theorem advection_varVel_hasDerivAt (ω : ℝ) {ψ : ℝ → ℝ} {ψ' x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun y ↦ Real.sin (ω * y) * ψ y)
      (ω * Real.cos (ω * x) * ψ x + Real.sin (ω * x) * ψ') x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x hlin
  convert hsin.mul hψ using 1
  ring

/-! ### 2. Semi-discrete and forward-Euler matrices (`eq:matrixdiscperc`) -/

/-- PDE-consistent centered finite-difference semi-discretization matrix
$M \in \mathbb{R}^{2^n \times 2^n}$ for the 1D periodic ADR problem with velocity
$c(x) = \sin(\omega x)$ and effective reaction $a + \omega \cos(\omega x)$ (`main.tex` line 490).
-/
noncomputable def adrVelocityMat (n : ℕ) (L D a ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let dx := domainGridStep n L
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i = j then -(2 * D / dx ^ 2) - a - ω * Real.cos ((i.val : ℝ) * (ω * dx))
    else if j = i + 1 then D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
    else if i = j + 1 then D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
    else 0

/-- Definitional expansion of `adrVelocityMat`. -/
theorem adrVelocityMat_def (n : ℕ) (L D a ω : ℝ) :
    adrVelocityMat n L D a ω =
      let dx := domainGridStep n L
      Matrix.of fun i j : Fin (2 ^ n) ↦
        if i = j then -(2 * D / dx ^ 2) - a - ω * Real.cos ((i.val : ℝ) * (ω * dx))
        else if j = i + 1 then D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
        else if i = j + 1 then D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
        else 0 := rfl

/-- Complex-lifted PDE-consistent semi-discretization matrix $M \in \mathbb{C}^{2^n \times 2^n}$.
-/
noncomputable def adrVelocityMatC (n : ℕ) (L D a ω : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (adrVelocityMat n L D a ω).map Complex.ofReal

/-- Definitional expansion of `adrVelocityMatC`. -/
theorem adrVelocityMatC_def (n : ℕ) (L D a ω : ℝ) :
    adrVelocityMatC n L D a ω = (adrVelocityMat n L D a ω).map Complex.ofReal := rfl

/-- Written semi-discrete matrix $M_{\mathrm{written}} \in \mathbb{R}^{2^n \times 2^n}$ matching
the $+ \omega \cos(\omega x_i)$ diagonal sign printed in `eq:matrixdiscperc`. -/
noncomputable def adrVelocityWrittenMat (n : ℕ) (L D a ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let dx := domainGridStep n L
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i = j then -(2 * D / dx ^ 2) - a + ω * Real.cos ((i.val : ℝ) * (ω * dx))
    else if j = i + 1 then D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
    else if i = j + 1 then D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
    else 0

/-- Definitional expansion of `adrVelocityWrittenMat`. -/
theorem adrVelocityWrittenMat_def (n : ℕ) (L D a ω : ℝ) :
    adrVelocityWrittenMat n L D a ω =
      let dx := domainGridStep n L
      Matrix.of fun i j : Fin (2 ^ n) ↦
        if i = j then -(2 * D / dx ^ 2) - a + ω * Real.cos ((i.val : ℝ) * (ω * dx))
        else if j = i + 1 then D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
        else if i = j + 1 then D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx)
        else 0 := rfl

/-- Complex-lifted written semi-discrete matrix $M_{\mathrm{written}} \in
\mathbb{C}^{2^n \times 2^n}$ (`eq:matrixdiscperc`). -/
noncomputable def adrVelocityWrittenMatC (n : ℕ) (L D a ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (adrVelocityWrittenMat n L D a ω).map Complex.ofReal

/-- Definitional expansion of `adrVelocityWrittenMatC`. -/
theorem adrVelocityWrittenMatC_def (n : ℕ) (L D a ω : ℝ) :
    adrVelocityWrittenMatC n L D a ω = (adrVelocityWrittenMat n L D a ω).map Complex.ofReal := rfl

/-- PDE-consistent forward-Euler matrix $I + \Delta t \, M \in \mathbb{R}^{2^n \times 2^n}$ for the
periodic-velocity ADR system. -/
noncomputable def adrVelocityExactEulerMat (n : ℕ) (L D a ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := 1 + dt • adrVelocityMat n L D a ω

/-- Definitional expansion of `adrVelocityExactEulerMat`. -/
theorem adrVelocityExactEulerMat_def (n : ℕ) (L D a ω dt : ℝ) :
    adrVelocityExactEulerMat n L D a ω dt = 1 + dt • adrVelocityMat n L D a ω := rfl

/-- Complex-lifted PDE-consistent forward-Euler matrix $I + \Delta t \, M \in
\mathbb{C}^{2^n \times 2^n}$. -/
noncomputable def adrVelocityExactEulerMatC (n : ℕ) (L D a ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (adrVelocityExactEulerMat n L D a ω dt).map Complex.ofReal

/-- Definitional expansion of `adrVelocityExactEulerMatC`. -/
theorem adrVelocityExactEulerMatC_def (n : ℕ) (L D a ω dt : ℝ) :
    adrVelocityExactEulerMatC n L D a ω dt =
      (adrVelocityExactEulerMat n L D a ω dt).map Complex.ofReal := rfl

/-- Forward Euler matrix $A \in \mathbb{R}^{2^n \times 2^n}$ for the 1D periodic ADR system with
periodically varying velocity $c(x) = \sin(\omega x)$ and constant $D, a$ (`eq:matrixdiscperc`). -/
noncomputable def adrVelocityEulerMat (n : ℕ) (L D a ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let dx := domainGridStep n L
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i = j then 1 + dt * (-(2 * D / dx ^ 2) - a + ω * Real.cos ((i.val : ℝ) * (ω * dx)))
    else if j = i + 1 then dt * (D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx))
    else if i = j + 1 then dt * (D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx))
    else 0

/-- Definitional expansion of `adrVelocityEulerMat`. -/
theorem adrVelocityEulerMat_def (n : ℕ) (L D a ω dt : ℝ) :
    adrVelocityEulerMat n L D a ω dt =
      let dx := domainGridStep n L
      Matrix.of fun i j : Fin (2 ^ n) ↦
        if i = j then 1 + dt * (-(2 * D / dx ^ 2) - a + ω * Real.cos ((i.val : ℝ) * (ω * dx)))
        else if j = i + 1 then dt * (D / dx ^ 2 - Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx))
        else if i = j + 1 then dt * (D / dx ^ 2 + Real.sin ((i.val : ℝ) * (ω * dx)) / (2 * dx))
        else 0 := rfl

/-- Complex-lifted forward Euler matrix $A \in \mathbb{C}^{2^n \times 2^n}$ for the
periodic-velocity ADR system (`eq:matrixdiscperc`). -/
noncomputable def adrVelocityEulerMatC (n : ℕ) (L D a ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (adrVelocityEulerMat n L D a ω dt).map Complex.ofReal

/-- Definitional expansion of `adrVelocityEulerMatC`. -/
theorem adrVelocityEulerMatC_def (n : ℕ) (L D a ω dt : ℝ) :
    adrVelocityEulerMatC n L D a ω dt = (adrVelocityEulerMat n L D a ω dt).map Complex.ofReal := rfl

/-- Forward-Euler relation $A = I + \Delta t \, M_{\mathrm{written}}$ between `adrVelocityEulerMat`
and `adrVelocityWrittenMat`. -/
theorem adrVelocityEulerMat_eq_one_add_smul (n : ℕ) (L D a ω dt : ℝ) :
    adrVelocityEulerMat n L D a ω dt = 1 + dt • adrVelocityWrittenMat n L D a ω := by
  ext i j
  simp only [adrVelocityEulerMat, adrVelocityWrittenMat, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### 3. Repaired 6-term left-multiplied LCU decompositions (Equation (35), `n ≥ 2`) -/

private theorem fin_pow_two_succ_ne_pred {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 ^ n)) :
    i + 1 ≠ i - 1 := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  intro h
  have h2 : i + 1 + 1 = i := by rw [h, sub_add_cancel]
  have hv2 := congr_arg Fin.val h2
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv2
  have hi := i.isLt
  by_cases hw1 : i.val + 1 = 2 ^ n
  · rw [hw1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1lt] at hv2; omega
  · have hmod1 : (i.val + 1) % 2 ^ n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1] at hv2
    by_cases hw2 : i.val + 1 + 1 = 2 ^ n
    · rw [hw2, Nat.mod_self] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega

private theorem sinDiagMatC_mul_apply (n : ℕ) (θ : ℝ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    (sinDiagMatC n θ 0 * M) i j = (Real.sin ((i.val : ℝ) * θ) : ℂ) * M i j := by
  simp only [Matrix.mul_apply, sinDiagMatC_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp

private theorem adrVelocity_leftMult_lcu_aux (n : ℕ) (ω dx c₀ c₁ c₂ c₃ : ℝ) (hn : 2 ≤ n)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hM : ∀ i j : Fin (2 ^ n), M i j =
      if i = j then c₁ + c₀ * Real.cos ((i.val : ℝ) * (ω * dx))
      else if j = i + 1 then c₂ - c₃ * Real.sin ((i.val : ℝ) * (ω * dx))
      else if i = j + 1 then c₂ + c₃ * Real.sin ((i.val : ℝ) * (ω * dx))
      else 0) :
    M.map Complex.ofReal =
      (c₀ : ℂ) • cosDiagMatC n (ω * dx) 0 +
      (c₂ : ℂ) • leftShiftMatC n +
      (c₃ : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      (c₂ : ℂ) • rightShiftMatC n +
      (-c₃ : ℂ) • (sinDiagMatC n (ω * dx) 0 * rightShiftMatC n) +
      (c₁ : ℂ) • 1 := by
  have hne_succ : ∀ i : Fin (2 ^ n), i ≠ i + 1 := fin_pow_two_ne_add_one (by omega)
  have hdisj : ∀ i j : Fin (2 ^ n), ¬(i = j + 1 ∧ j = i + 1) := fun i j ⟨h1, h2⟩ ↦
    fin_pow_two_succ_ne_pred hn i (h2.symm.trans (eq_sub_of_add_eq h1.symm))
  ext i j
  simp only [Matrix.map_apply, hM i j, Matrix.add_apply, Matrix.smul_apply,
    sinDiagMatC_mul_apply, cosDiagMatC_apply, leftShiftMatC_apply, rightShiftMatC_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, add_zero, hne_succ i, mul_zero, mul_one]; push_cast; ring
  · by_cases h1 : j = i + 1
    · have h3 : i ≠ i + 1 + 1 := fun h ↦ hdisj i (i + 1) ⟨h, rfl⟩
      simp only [↓reduceIte, h1, h3, hne_succ i, mul_zero, add_zero, mul_one]; push_cast; ring
    · by_cases h2 : i = j + 1
      · have h4' : j ≠ j + 1 + 1 := fun h ↦ hdisj (j + 1) j ⟨rfl, h⟩
        simp only [↓reduceIte, h2, (hne_succ j).symm, h4', mul_zero, add_zero, mul_one]
        push_cast; ring
      · simp [hij, h1, h2]

/-- **Section 4.3 Semi-Discrete 6-Term Left-Multiplied LCU Decomposition** (repaired Equation
(35), explicitly displaying $-I$) for $n \ge 2$:
$M = (-\omega) C(\omega \Delta x) + \frac{D}{\Delta x^2} L +
  \frac{1}{2\Delta x} S(\omega \Delta x) L + \frac{D}{\Delta x^2} R -
  \frac{1}{2\Delta x} S(\omega \Delta x) R + \left(\frac{2D}{\Delta x^2} + a\right)(-I)$. -/
theorem adrVelocityMatC_eq_leftMult_lcu (n : ℕ) (L D a ω : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrVelocityMatC n L D a ω =
      (-ω : ℂ) • cosDiagMatC n (ω * dx) 0 +
      (D / dx ^ 2 : ℂ) • leftShiftMatC n +
      (1 / (2 * dx) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      (D / dx ^ 2 : ℂ) • rightShiftMatC n +
      (-(1 / (2 * dx)) : ℂ) • (sinDiagMatC n (ω * dx) 0 * rightShiftMatC n) +
      (2 * D / dx ^ 2 + a : ℂ) • (-1) := by
  intro dx
  rw [adrVelocityMatC_def, adrVelocity_leftMult_lcu_aux n ω dx (-ω) (-(2 * D / dx ^ 2 + a))
    (D / dx ^ 2) (1 / (2 * dx)) hn (adrVelocityMat n L D a ω)
    (fun i j ↦ by simp only [adrVelocityMat, Matrix.of_apply, dx]; split_ifs <;> ring)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, smul_neg, neg_smul]

/-- **Section 4.3 Written Semi-Discrete 6-Term Left-Multiplied LCU Decomposition** (Equation
(35), explicitly displaying $-I$) for $n \ge 2$:
$M_{\mathrm{written}} = \omega C(\omega \Delta x) + \frac{D}{\Delta x^2} L +
  \frac{1}{2\Delta x} S(\omega \Delta x) L + \frac{D}{\Delta x^2} R -
  \frac{1}{2\Delta x} S(\omega \Delta x) R + \left(\frac{2D}{\Delta x^2} + a\right)(-I)$. -/
theorem adrVelocityWrittenMatC_eq_leftMult_lcu (n : ℕ) (L D a ω : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrVelocityWrittenMatC n L D a ω =
      (ω : ℂ) • cosDiagMatC n (ω * dx) 0 +
      (D / dx ^ 2 : ℂ) • leftShiftMatC n +
      (1 / (2 * dx) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      (D / dx ^ 2 : ℂ) • rightShiftMatC n +
      (-(1 / (2 * dx)) : ℂ) • (sinDiagMatC n (ω * dx) 0 * rightShiftMatC n) +
      (2 * D / dx ^ 2 + a : ℂ) • (-1) := by
  intro dx
  rw [adrVelocityWrittenMatC_def, adrVelocity_leftMult_lcu_aux n ω dx ω (-(2 * D / dx ^ 2 + a))
    (D / dx ^ 2) (1 / (2 * dx)) hn (adrVelocityWrittenMat n L D a ω)
    (fun i j ↦ by simp only [adrVelocityWrittenMat, Matrix.of_apply, dx]; split_ifs <;> ring)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, smul_neg, neg_smul]

/-- **Section 4.3 PDE-Consistent Forward-Euler 6-Term Left-Multiplied LCU Decomposition**
for $n \ge 2$:
$I + \Delta t M = (-\Delta t\,\omega) C(\omega \Delta x) + \frac{\Delta t\,D}{\Delta x^2} L +
  \frac{\Delta t}{2\Delta x} S(\omega \Delta x) L + \frac{\Delta t\,D}{\Delta x^2} R -
  \frac{\Delta t}{2\Delta x} S(\omega \Delta x) R +
  \left(1 - \Delta t\left(\frac{2D}{\Delta x^2} + a\right)\right) I$. -/
theorem adrVelocityExactEulerMatC_eq_leftMult_lcu (n : ℕ) (L D a ω dt : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrVelocityExactEulerMatC n L D a ω dt =
      ((-(dt * ω) : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
      ((-(dt / (2 * dx)) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * rightShiftMatC n) +
      ((1 - dt * (2 * D / dx ^ 2 + a) : ℝ) : ℂ) • 1 := by
  intro dx
  rw [adrVelocityExactEulerMatC_def, adrVelocity_leftMult_lcu_aux n ω dx (-(dt * ω))
    (1 - dt * (2 * D / dx ^ 2 + a)) (dt * D / dx ^ 2) (dt / (2 * dx)) hn
    (adrVelocityExactEulerMat n L D a ω dt)
    (fun i j ↦ by
      simp only [adrVelocityExactEulerMat, adrVelocityMat, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dx]
      split_ifs <;> ring)]
  simp only [Complex.ofReal_neg, neg_smul]

/-- **Section 4.3 6-Term LCU Decomposition** (repaired form of Equation (35)) for $n \ge 2$:
$A = (dt\,\omega) C(\omega \Delta x) + \frac{dt\,D}{\Delta x^2} L +
  \frac{dt}{2\Delta x} S(\omega \Delta x) L + \frac{dt\,D}{\Delta x^2} R +
  \left(-\frac{dt}{2\Delta x}\right) S(\omega \Delta x) R +
  \left(1 - dt\left(\frac{2D}{\Delta x^2} + a\right)\right) I$. -/
theorem adrVelocityEulerMatC_eq_leftMult_lcu (n : ℕ) (L D a ω dt : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrVelocityEulerMatC n L D a ω dt =
      ((dt * ω : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
      ((-(dt / (2 * dx)) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * rightShiftMatC n) +
      ((1 - dt * (2 * D / dx ^ 2 + a) : ℝ) : ℂ) • 1 := by
  intro dx
  rw [adrVelocityEulerMatC_def, adrVelocity_leftMult_lcu_aux n ω dx (dt * ω)
    (1 - dt * (2 * D / dx ^ 2 + a)) (dt * D / dx ^ 2) (dt / (2 * dx)) hn
    (adrVelocityEulerMat n L D a ω dt)
    (fun i j ↦ by simp only [adrVelocityEulerMat, Matrix.of_apply, dx]; split_ifs <;> ring)]
  simp only [Complex.ofReal_neg, neg_smul]

/-! ### 4. Signed-branch 4-ancilla LCU circuit, existence, and legacy API -/

/-- The 8 LCU branch unitaries on `1 + n` qubits encoding the 6 terms of
`adrVelocityEulerMatC` (with 2 unused branches set to `1`):
- `0`: $U_{C(\omega \Delta x)}$ (block-encodes $C(\omega \Delta x)$)
- `1`: $I \otimes L$ (block-encodes $L$)
- `2`: $U_{S(\omega \Delta x)} (I \otimes L)$ (block-encodes $S(\omega \Delta x) L$)
- `3`: $I \otimes R$ (block-encodes $R$)
- `4`: $-U_{S(\omega \Delta x)} (I \otimes R)$ (block-encodes $-S(\omega \Delta x) R$)
- `5`: $I \otimes I$ (block-encodes $I$)
- `6, 7`: $I \otimes I$ (zero-weighted padding branches). -/
noncomputable def adrVelocityBranches (n : ℕ) (ω dx : ℝ) :
    Fin (2 ^ 3) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => cosBlockEncodingCircuit n (ω * dx) 0
  | ⟨1, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨2, _⟩ =>
      sinBlockEncodingCircuit n (ω * dx) 0 *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨3, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
  | ⟨4, _⟩ =>
      -(sinBlockEncodingCircuit n (ω * dx) 0 *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n))
  | _ => 1

theorem adrVelocityBranches_mem_unitaryGroup (n : ℕ) (ω dx : ℝ) (k : Fin (2 ^ 3)) :
    adrVelocityBranches n ω dx k ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact cosBlockEncodingCircuit_mem_unitaryGroup n (ω * dx) 0
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (leftShiftMatC_mem_unitaryGroup n)
  · exact Submonoid.mul_mem _
      (sinBlockEncodingCircuit_mem_unitaryGroup n (ω * dx) 0)
      (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (leftShiftMatC_mem_unitaryGroup n))
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (rightShiftMatC_mem_unitaryGroup n)
  · have hprod := Submonoid.mul_mem _
      (sinBlockEncodingCircuit_mem_unitaryGroup n (ω * dx) 0)
      (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (rightShiftMatC_mem_unitaryGroup n))
    rw [Matrix.mem_unitaryGroup_iff] at hprod ⊢
    simp only [adrVelocityBranches, star_neg, neg_mul, mul_neg, neg_neg]
    exact hprod
  · exact Submonoid.one_mem _

private noncomputable def adrVelocityBranchTarget (n : ℕ) (ω dx : ℝ) :
    Fin (2 ^ 3) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | ⟨0, _⟩ => cosDiagMatC n (ω * dx) 0
  | ⟨1, _⟩ => leftShiftMatC n
  | ⟨2, _⟩ => sinDiagMatC n (ω * dx) 0 * leftShiftMatC n
  | ⟨3, _⟩ => rightShiftMatC n
  | ⟨4, _⟩ => -(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)
  | _ => 1

private theorem isBlockEncoding_one_of_topLeft {n : ℕ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ)
    (htop : topLeftBlock 1 n U = A) :
    IsBlockEncoding 1 n 1 A U := by
  rw [isBlockEncoding_iff]
  exact ⟨zero_lt_one, hU, by simp [htop]⟩

private theorem isBlockEncoding_kron_left_one {n : ℕ}
    {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    IsBlockEncoding 1 n 1 S
      (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) S) := by
  refine isBlockEncoding_one_of_topLeft (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) hS) ?_
  ext i j
  simp only [topLeftBlock_apply]
  rw [qubitKron_apply_symm]
  simp

private theorem isBlockEncoding_sin_mul_kron {n : ℕ} (θ : ℝ)
    {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    IsBlockEncoding 1 n 1 (sinDiagMatC n θ 0 * S)
      (sinBlockEncodingCircuit n θ 0 *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) S) := by
  refine isBlockEncoding_one_of_topLeft (Submonoid.mul_mem _
    (sinBlockEncodingCircuit_mem_unitaryGroup n θ 0)
    (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) hS)) ?_
  have hsin := sinBlockEncodingCircuit_isBlockEncoding n θ 0
  rw [isBlockEncoding_iff] at hsin
  rcases hsin with ⟨_, _, hsin⟩
  simp only [one_div, inv_one, Complex.ofReal_one, one_smul] at hsin
  rw [topLeftBlock_mul_kron_right, hsin]

private theorem isBlockEncoding_neg {n : ℕ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ}
    (h : IsBlockEncoding 1 n 1 A U) :
    IsBlockEncoding 1 n 1 (-A) (-U) := by
  rw [isBlockEncoding_iff] at h ⊢
  rcases h with ⟨hpos, hU, htop⟩
  refine ⟨hpos, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    simpa [star_neg] using hU
  · ext i j
    have hij := congr_fun (congr_fun htop i) j
    simpa [topLeftBlock_apply] using congr_arg Neg.neg hij

private theorem adrVelocityBranches_isBlockEncoding (n : ℕ) (ω dx : ℝ) (k : Fin (2 ^ 3)) :
    IsBlockEncoding 1 n 1 (adrVelocityBranchTarget n ω dx k)
      (adrVelocityBranches n ω dx k) := by
  rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact cosBlockEncodingCircuit_isBlockEncoding_phase n (ω * dx) 0
  · exact isBlockEncoding_kron_left_one (leftShiftMatC_mem_unitaryGroup n)
  · exact isBlockEncoding_sin_mul_kron (ω * dx) (leftShiftMatC_mem_unitaryGroup n)
  · exact isBlockEncoding_kron_left_one (rightShiftMatC_mem_unitaryGroup n)
  · exact isBlockEncoding_neg
      (isBlockEncoding_sin_mul_kron (ω * dx) (rightShiftMatC_mem_unitaryGroup n))
  · refine isBlockEncoding_one_of_topLeft (Submonoid.one_mem _) ?_
    ext i j
    simp [adrVelocityBranchTarget, adrVelocityBranches, topLeftBlock_apply, Matrix.one_apply]

private theorem fin_eight_vec_sum {M : Type*} [AddCommMonoid M]
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) (g : Fin (2 ^ 3) → ℝ → M) :
    (∑ k : Fin (2 ^ 3), g k (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] k)) =
      g ⟨0, by decide⟩ a₀ + g ⟨1, by decide⟩ a₁ + g ⟨2, by decide⟩ a₂ +
        g ⟨3, by decide⟩ a₃ + g ⟨4, by decide⟩ a₄ + g ⟨5, by decide⟩ a₅ +
        g ⟨6, by decide⟩ a₆ + g ⟨7, by decide⟩ a₇ := by
  let e8 : Fin 8 ≃ Fin (2 ^ 3) := finCongr (by decide)
  rw [← Fintype.sum_equiv e8 (fun i ↦ g (e8 i) (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] (e8 i)))
    (fun k ↦ g k (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] k)) (fun _ ↦ rfl), Fin.sum_univ_eight]
  rfl

/-- Full 4-ancilla LCU circuit block-encoding `adrVelocityEulerMatC` (Section 4.3). -/
noncomputable def adrVelocityEulerCircuit (n : ℕ) (L ω : ℝ)
    (PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ) :
    Matrix (Fin (2 ^ ((3 + 1) + n))) (Fin (2 ^ ((3 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 3 (1 + n) PREP (adrVelocityBranches n ω (domainGridStep n L)))

/-- **Section 4.3 Periodic-Velocity ADR Block-Encoding Theorem**: For $n \ge 2$ and
non-negative LCU weights $\alpha_0, \dots, \alpha_5 \ge 0$ matching
`adrVelocityEulerMatC_eq_leftMult_lcu` with $\alpha = \sum_{j=0}^5 \alpha_j > 0$,
`adrVelocityEulerCircuit` is an exact $(\alpha, 4)$-block encoding of `adrVelocityEulerMatC`. -/
theorem adrVelocityEulerCircuit_isBlockEncoding (n : ℕ) (L D a ω dt : ℝ) (hn : 2 ≤ n)
    (α₀ α₁ α₂ α₃ α₄ α₅ α : ℝ)
    (hα₀ : α₀ = dt * ω)
    (hα₁ : α₁ = dt * D / (domainGridStep n L) ^ 2)
    (hα₂ : α₂ = dt / (2 * domainGridStep n L))
    (hα₃ : α₃ = dt * D / (domainGridStep n L) ^ 2)
    (hα₄ : α₄ = dt / (2 * domainGridStep n L))
    (hα₅ : α₅ = 1 - dt * (2 * D / (domainGridStep n L) ^ 2 + a))
    (PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ)
    (hPREP : IsLcuPrep 3 ![α₀, α₁, α₂, α₃, α₄, α₅, 0, 0] α PREP) :
    IsBlockEncoding (3 + 1) n α
      (adrVelocityEulerMatC n L D a ω dt)
      (adrVelocityEulerCircuit n L ω PREP) := by
  let dx := domainGridStep n L
  have hW : ∀ k : Fin (2 ^ 3),
      IsBlockEncoding 1 n 1 (adrVelocityBranchTarget n ω dx k)
        (adrVelocityBranches n ω dx k) :=
    adrVelocityBranches_isBlockEncoding n ω dx
  have hsum :
      (∑ k : Fin (2 ^ 3),
        ((![α₀, α₁, α₂, α₃, α₄, α₅, 0, 0] k : ℝ) : ℂ) •
          adrVelocityBranchTarget n ω dx k) =
        adrVelocityEulerMatC n L D a ω dt := by
    rw [fin_eight_vec_sum α₀ α₁ α₂ α₃ α₄ α₅ 0 0
      (fun k r ↦ (r : ℂ) • adrVelocityBranchTarget n ω dx k),
      adrVelocityEulerMatC_eq_leftMult_lcu n L D a ω dt hn]
    simp only [adrVelocityBranchTarget, hα₀, hα₁, hα₂, hα₃, hα₄, hα₅,
      Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_neg, neg_smul, dx]
    rw [smul_neg]
  rw [← hsum]
  exact isBlockEncoding_lcuBlockEncodings 3 1 n hPREP hW

/-- Signed LCU branch unitaries on `1 + n` qubits for arbitrary real weights `w : Fin 6 → ℝ`,
absorbing `(if 0 ≤ w j then (1 : ℂ) else -1)` into branches `0..5` and padding branches `6..7`
with `1`. -/
noncomputable def adrVelocitySignedBranches (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ) :
    Fin (2 ^ 3) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => (if 0 ≤ w 0 then (1 : ℂ) else -1) • cosBlockEncodingCircuit n (ω * dx) 0
  | ⟨1, _⟩ => (if 0 ≤ w 1 then (1 : ℂ) else -1) •
      qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨2, _⟩ => (if 0 ≤ w 2 then (1 : ℂ) else -1) •
      (sinBlockEncodingCircuit n (ω * dx) 0 *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n))
  | ⟨3, _⟩ => (if 0 ≤ w 3 then (1 : ℂ) else -1) •
      qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
  | ⟨4, _⟩ => (if 0 ≤ w 4 then (1 : ℂ) else -1) •
      (-(sinBlockEncodingCircuit n (ω * dx) 0 *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)))
  | ⟨5, _⟩ => (if 0 ≤ w 5 then (1 : ℂ) else -1) • 1
  | _ => 1

private theorem signed_nonneg_smul_mem_unitaryGroup {m : ℕ} (r : ℝ)
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) :
    (if 0 ≤ r then (1 : ℂ) else -1) • U ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  split_ifs
  · simpa using hU
  · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    simpa [neg_one_smul, star_neg] using hU

private theorem adrVelocitySignedBranches_eq (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ) :
    ∀ k : Fin (2 ^ 3),
      adrVelocitySignedBranches n ω dx w k =
        (if h : k.val < 6 then if 0 ≤ w ⟨k.val, h⟩ then (1 : ℂ) else -1 else 1) •
          adrVelocityBranches n ω dx k := by
  rintro ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [adrVelocitySignedBranches, adrVelocityBranches,
      Nat.not_lt_of_le (by omega : 6 ≤ k + 6), ↓reduceDIte, one_smul]

theorem adrVelocitySignedBranches_mem_unitaryGroup (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ)
    (k : Fin (2 ^ 3)) :
    adrVelocitySignedBranches n ω dx w k ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rw [adrVelocitySignedBranches_eq]
  by_cases hk : k.val < 6
  · simp only [hk, ↓reduceDIte]
    exact signed_nonneg_smul_mem_unitaryGroup _ (adrVelocityBranches_mem_unitaryGroup n ω dx k)
  · simp only [hk, ↓reduceDIte, one_smul]
    exact adrVelocityBranches_mem_unitaryGroup n ω dx k

/-- Signed 4-ancilla LCU circuit for the 6-term periodic-velocity ADR operator with arbitrary real
branch weights `w : Fin 6 → ℝ`. -/
noncomputable def adrVelocitySignedCircuit (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ)
    (PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ) :
    Matrix (Fin (2 ^ ((3 + 1) + n))) (Fin (2 ^ ((3 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 3 (1 + n) PREP (adrVelocitySignedBranches n ω dx w))

private theorem isBlockEncoding_signed_nonneg_smul {n : ℕ} (r : ℝ)
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ}
    (h : IsBlockEncoding 1 n 1 A U) :
    IsBlockEncoding 1 n 1 ((if 0 ≤ r then (1 : ℂ) else -1) • A)
      ((if 0 ≤ r then (1 : ℂ) else -1) • U) := by
  split_ifs
  · simpa using h
  · simpa [neg_one_smul] using isBlockEncoding_neg h

private theorem abs_mul_sign_nonneg_ofReal (r : ℝ) :
    ((|r| : ℝ) : ℂ) * (if 0 ≤ r then (1 : ℂ) else -1) = (r : ℂ) := by
  split_ifs with hr
  · rw [abs_of_nonneg hr, mul_one]
  · rw [abs_of_neg (not_le.mp hr), Complex.ofReal_neg]; ring

private noncomputable def adrVelocitySixTermC (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (w 0 : ℂ) • cosDiagMatC n (ω * dx) 0 + (w 1 : ℂ) • leftShiftMatC n +
    (w 2 : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
    (w 3 : ℂ) • rightShiftMatC n +
    (w 4 : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) + (w 5 : ℂ) • 1

private theorem adrVelocitySignedCircuit_isBlockEncoding_aux (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ)
    (α : ℝ) (PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ)
    (hPREP : IsLcuPrep 3 ![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0] α PREP) :
    IsBlockEncoding (3 + 1) n α (adrVelocitySixTermC n ω dx w)
      (adrVelocitySignedCircuit n ω dx w PREP) := by
  let sgn : Fin (2 ^ 3) → ℂ := fun k ↦
    if h : k.val < 6 then if 0 ≤ w ⟨k.val, h⟩ then (1 : ℂ) else -1 else 1
  have hW : ∀ k : Fin (2 ^ 3),
      IsBlockEncoding 1 n 1 (sgn k • adrVelocityBranchTarget n ω dx k)
        (adrVelocitySignedBranches n ω dx w k) := by
    intro k
    rw [adrVelocitySignedBranches_eq]
    by_cases hk : k.val < 6
    · simp only [sgn, hk, ↓reduceDIte]
      exact isBlockEncoding_signed_nonneg_smul _ (adrVelocityBranches_isBlockEncoding n ω dx k)
    · simp only [sgn, hk, ↓reduceDIte]
      simpa using adrVelocityBranches_isBlockEncoding n ω dx k
  have hlcu := isBlockEncoding_lcuBlockEncodings 3 1 n hPREP hW
  have hs0 :
      ((|w 0| : ℝ) : ℂ) • (sgn ⟨0, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨0, by decide⟩) =
        (w 0 : ℂ) • cosDiagMatC n (ω * dx) 0 := by
    change ((|w 0| : ℝ) : ℂ) • ((if 0 ≤ w 0 then (1 : ℂ) else -1) • cosDiagMatC n (ω * dx) 0) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hs1 :
      ((|w 1| : ℝ) : ℂ) • (sgn ⟨1, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨1, by decide⟩) =
        (w 1 : ℂ) • leftShiftMatC n := by
    change ((|w 1| : ℝ) : ℂ) • ((if 0 ≤ w 1 then (1 : ℂ) else -1) • leftShiftMatC n) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hs2 :
      ((|w 2| : ℝ) : ℂ) • (sgn ⟨2, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨2, by decide⟩) =
        (w 2 : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) := by
    change ((|w 2| : ℝ) : ℂ) •
      ((if 0 ≤ w 2 then (1 : ℂ) else -1) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n)) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hs3 :
      ((|w 3| : ℝ) : ℂ) • (sgn ⟨3, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨3, by decide⟩) =
        (w 3 : ℂ) • rightShiftMatC n := by
    change ((|w 3| : ℝ) : ℂ) • ((if 0 ≤ w 3 then (1 : ℂ) else -1) • rightShiftMatC n) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hs4 :
      ((|w 4| : ℝ) : ℂ) • (sgn ⟨4, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨4, by decide⟩) =
        (w 4 : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) := by
    change ((|w 4| : ℝ) : ℂ) •
      ((if 0 ≤ w 4 then (1 : ℂ) else -1) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n))) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hs5 :
      ((|w 5| : ℝ) : ℂ) • (sgn ⟨5, by decide⟩ • adrVelocityBranchTarget n ω dx ⟨5, by decide⟩) =
        (w 5 : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    change ((|w 5| : ℝ) : ℂ) •
      ((if 0 ≤ w 5 then (1 : ℂ) else -1) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = _
    rw [smul_smul, abs_mul_sign_nonneg_ofReal]
  have hsum :
      (∑ k : Fin (2 ^ 3),
        ((![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0] k : ℝ) : ℂ) •
          (sgn k • adrVelocityBranchTarget n ω dx k)) =
        adrVelocitySixTermC n ω dx w := by
    rw [fin_eight_vec_sum |w 0| |w 1| |w 2| |w 3| |w 4| |w 5| 0 0
      (fun k r ↦ (r : ℂ) • (sgn k • adrVelocityBranchTarget n ω dx k)),
      hs0, hs1, hs2, hs3, hs4, hs5]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, adrVelocitySixTermC]
  rwa [hsum] at hlcu

/-- Exact $(\alpha, 4)$-block encoding of any signed 6-term periodic-velocity ADR linear
combination with arbitrary real weights `w : Fin 6 → ℝ` (`sec:app`, Equation (35) at
`main.tex:508-510`). -/
theorem adrVelocitySignedCircuit_isBlockEncoding (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ) (α : ℝ)
    (PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ)
    (hPREP : IsLcuPrep 3 ![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0] α PREP) :
    IsBlockEncoding (3 + 1) n α
      ((w 0 : ℂ) • cosDiagMatC n (ω * dx) 0 +
        (w 1 : ℂ) • leftShiftMatC n +
        (w 2 : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
        (w 3 : ℂ) • rightShiftMatC n +
        (w 4 : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) +
        (w 5 : ℂ) • 1)
      (adrVelocitySignedCircuit n ω dx w PREP) :=
  adrVelocitySignedCircuit_isBlockEncoding_aux n ω dx w α PREP hPREP

/-- Constructive existence of a 3-qubit unitary `PREP` realizing `adrVelocitySignedCircuit` for any
real weight vector `w : Fin 6 → ℝ` with strictly positive $\ell^1$ norm. -/
theorem exists_adrVelocitySignedCircuit_isBlockEncoding (n : ℕ) (ω dx : ℝ) (w : Fin 6 → ℝ)
    (hpos : 0 < |w 0| + |w 1| + |w 2| + |w 3| + |w 4| + |w 5|) :
    let α : ℝ := |w 0| + |w 1| + |w 2| + |w 3| + |w 4| + |w 5|
    ∃ PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ,
      IsLcuPrep 3 ![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0] α PREP ∧
        IsBlockEncoding (3 + 1) n α
          ((w 0 : ℂ) • cosDiagMatC n (ω * dx) 0 +
            (w 1 : ℂ) • leftShiftMatC n +
            (w 2 : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
            (w 3 : ℂ) • rightShiftMatC n +
            (w 4 : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) +
            (w 5 : ℂ) • 1)
          (adrVelocitySignedCircuit n ω dx w PREP) := by
  intro α
  let u : Fin (2 ^ 3) → ℝ := ![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0]
  have hw : ∀ j : Fin (2 ^ 3), 0 ≤ u j := fun j ↦ by fin_cases j <;> simp [u, abs_nonneg]
  have hsum : (∑ j : Fin (2 ^ 3), u j) = α := by
    rw [fin_eight_vec_sum |w 0| |w 1| |w 2| |w 3| |w 4| |w 5| 0 0 (fun _ r ↦ r),
      add_zero, add_zero]
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 3 hpos hw hsum
  exact ⟨PREP, hPREP, adrVelocitySignedCircuit_isBlockEncoding n ω dx w α PREP hPREP⟩

private theorem exists_adrVelocityTarget_isBlockEncoding (n : ℕ) (ω dx : ℝ)
    (w u : Fin 6 → ℝ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hpos : 0 < u 0 + u 1 + u 2 + u 3 + u 4 + u 5) (habs : ∀ j : Fin 6, |w j| = u j)
    (hmat : M = adrVelocitySixTermC n ω dx w) :
    let α : ℝ := u 0 + u 1 + u 2 + u 3 + u 4 + u 5
    ∃ PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ,
      IsLcuPrep 3 ![u 0, u 1, u 2, u 3, u 4, u 5, 0, 0] α PREP ∧
        IsBlockEncoding (3 + 1) n α M (adrVelocitySignedCircuit n ω dx w PREP) := by
  intro α
  obtain ⟨PREP, hPREP, hbe⟩ := exists_adrVelocitySignedCircuit_isBlockEncoding n ω dx w
    (by simpa [habs] using hpos)
  have hα : |w 0| + |w 1| + |w 2| + |w 3| + |w 4| + |w 5| = α := by simp [habs, α]
  have hvec : (![|w 0|, |w 1|, |w 2|, |w 3|, |w 4|, |w 5|, 0, 0] : Fin (2 ^ 3) → ℝ) =
      ![u 0, u 1, u 2, u 3, u 4, u 5, 0, 0] := by ext j; fin_cases j <;> simp [habs]
  change IsBlockEncoding (3 + 1) n _ (adrVelocitySixTermC n ω dx w) _ at hbe
  exact ⟨PREP, hα ▸ hvec ▸ hPREP, hα ▸ hmat ▸ hbe⟩

/-- Constructive existence of a 3-qubit unitary `PREP` realizing a 4-ancilla block encoding of the
semi-discrete periodic-velocity ADR matrix `adrVelocityMatC` (Equation (35) at
`main.tex:508-510`, with $-I$). -/
theorem exists_adrVelocityCircuit_isBlockEncoding (n : ℕ) (L D a ω : ℝ) (hn : 2 ≤ n)
    (hpos : 0 < |ω| + |D / (domainGridStep n L) ^ 2| + |1 / (2 * domainGridStep n L)| +
      |D / (domainGridStep n L) ^ 2| + |1 / (2 * domainGridStep n L)| +
      |2 * D / (domainGridStep n L) ^ 2 + a|) :
    let dx := domainGridStep n L
    let w : Fin 6 → ℝ :=
      ![-ω, D / dx ^ 2, 1 / (2 * dx), D / dx ^ 2, 1 / (2 * dx), -(2 * D / dx ^ 2 + a)]
    let α : ℝ :=
      |ω| + |D / dx ^ 2| + |1 / (2 * dx)| + |D / dx ^ 2| + |1 / (2 * dx)| +
        |2 * D / dx ^ 2 + a|
    ∃ PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ,
      IsLcuPrep 3
        ![|ω|, |D / dx ^ 2|, |1 / (2 * dx)|, |D / dx ^ 2|, |1 / (2 * dx)|,
          |2 * D / dx ^ 2 + a|, 0, 0] α PREP ∧
        IsBlockEncoding (3 + 1) n α
          (adrVelocityMatC n L D a ω)
          (adrVelocitySignedCircuit n ω dx w PREP) := by
  intro dx w α
  refine exists_adrVelocityTarget_isBlockEncoding n ω dx w
    ![|ω|, |D / dx ^ 2|, |1 / (2 * dx)|, |D / dx ^ 2|, |1 / (2 * dx)|, |2 * D / dx ^ 2 + a|]
    (adrVelocityMatC n L D a ω) hpos
    (fun j ↦ by fin_cases j <;> dsimp [w] <;> simp only [abs_neg]) ?_
  rw [adrVelocityMatC_eq_leftMult_lcu n L D a ω hn, adrVelocitySixTermC]
  change _ = ((-ω : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
      ((D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
      ((1 / (2 * dx) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      ((D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
      ((1 / (2 * dx) : ℝ) : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) +
      ((-(2 * D / dx ^ 2 + a) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one, smul_neg, neg_smul, dx]

/-- Constructive existence of a 3-qubit unitary `PREP` realizing a 4-ancilla block encoding of the
PDE-consistent forward-Euler matrix `adrVelocityExactEulerMatC` for arbitrary real parameters
$L, D, a, \omega, \Delta t$ whenever the $\ell^1$ LCU weight sum is positive. -/
theorem exists_adrVelocityExactEulerCircuit_isBlockEncoding (n : ℕ) (L D a ω dt : ℝ)
    (hn : 2 ≤ n)
    (hpos : 0 < |dt * ω| + |dt * D / (domainGridStep n L) ^ 2| +
      |dt / (2 * domainGridStep n L)| + |dt * D / (domainGridStep n L) ^ 2| +
      |dt / (2 * domainGridStep n L)| + |1 - dt * (2 * D / (domainGridStep n L) ^ 2 + a)|) :
    let dx := domainGridStep n L
    let w : Fin 6 → ℝ :=
      ![-(dt * ω), dt * D / dx ^ 2, dt / (2 * dx), dt * D / dx ^ 2, dt / (2 * dx),
        1 - dt * (2 * D / dx ^ 2 + a)]
    let α : ℝ :=
      |dt * ω| + |dt * D / dx ^ 2| + |dt / (2 * dx)| + |dt * D / dx ^ 2| +
        |dt / (2 * dx)| + |1 - dt * (2 * D / dx ^ 2 + a)|
    ∃ PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ,
      IsLcuPrep 3
        ![|dt * ω|, |dt * D / dx ^ 2|, |dt / (2 * dx)|, |dt * D / dx ^ 2|,
          |dt / (2 * dx)|, |1 - dt * (2 * D / dx ^ 2 + a)|, 0, 0] α PREP ∧
        IsBlockEncoding (3 + 1) n α
          (adrVelocityExactEulerMatC n L D a ω dt)
          (adrVelocitySignedCircuit n ω dx w PREP) := by
  intro dx w α
  refine exists_adrVelocityTarget_isBlockEncoding n ω dx w
    ![|dt * ω|, |dt * D / dx ^ 2|, |dt / (2 * dx)|, |dt * D / dx ^ 2|, |dt / (2 * dx)|,
      |1 - dt * (2 * D / dx ^ 2 + a)|]
    (adrVelocityExactEulerMatC n L D a ω dt) hpos
    (fun j ↦ by fin_cases j <;> dsimp [w]; simp only [abs_neg]) ?_
  rw [adrVelocityExactEulerMatC_eq_leftMult_lcu n L D a ω dt hn, adrVelocitySixTermC]
  change _ = ((-(dt * ω) : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) +
      ((1 - dt * (2 * D / dx ^ 2 + a) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  simp only [Complex.ofReal_neg, smul_neg, neg_smul, dx]

/-- Constructive existence of a 3-qubit unitary `PREP` realizing a 4-ancilla block encoding of the
written forward-Euler matrix `adrVelocityEulerMatC` (`eq:matrixdiscperc`) for arbitrary real
parameters $L, D, a, \omega, \Delta t$ whenever the $\ell^1$ LCU weight sum is positive. -/
theorem exists_adrVelocityEulerCircuit_isBlockEncoding (n : ℕ) (L D a ω dt : ℝ)
    (hn : 2 ≤ n)
    (hpos : 0 < |dt * ω| + |dt * D / (domainGridStep n L) ^ 2| +
      |dt / (2 * domainGridStep n L)| + |dt * D / (domainGridStep n L) ^ 2| +
      |dt / (2 * domainGridStep n L)| + |1 - dt * (2 * D / (domainGridStep n L) ^ 2 + a)|) :
    let dx := domainGridStep n L
    let w : Fin 6 → ℝ :=
      ![dt * ω, dt * D / dx ^ 2, dt / (2 * dx), dt * D / dx ^ 2, dt / (2 * dx),
        1 - dt * (2 * D / dx ^ 2 + a)]
    let α : ℝ :=
      |dt * ω| + |dt * D / dx ^ 2| + |dt / (2 * dx)| + |dt * D / dx ^ 2| +
        |dt / (2 * dx)| + |1 - dt * (2 * D / dx ^ 2 + a)|
    ∃ PREP : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ,
      IsLcuPrep 3
        ![|dt * ω|, |dt * D / dx ^ 2|, |dt / (2 * dx)|, |dt * D / dx ^ 2|,
          |dt / (2 * dx)|, |1 - dt * (2 * D / dx ^ 2 + a)|, 0, 0] α PREP ∧
        IsBlockEncoding (3 + 1) n α
          (adrVelocityEulerMatC n L D a ω dt)
          (adrVelocitySignedCircuit n ω dx w PREP) := by
  intro dx w α
  refine exists_adrVelocityTarget_isBlockEncoding n ω dx w
    ![|dt * ω|, |dt * D / dx ^ 2|, |dt / (2 * dx)|, |dt * D / dx ^ 2|, |dt / (2 * dx)|,
      |1 - dt * (2 * D / dx ^ 2 + a)|]
    (adrVelocityEulerMatC n L D a ω dt) hpos (fun j ↦ by fin_cases j <;> rfl) ?_
  rw [adrVelocityEulerMatC_eq_leftMult_lcu n L D a ω dt hn, adrVelocitySixTermC]
  change _ = ((dt * ω : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (sinDiagMatC n (ω * dx) 0 * leftShiftMatC n) +
      ((dt * D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
      ((dt / (2 * dx) : ℝ) : ℂ) • (-(sinDiagMatC n (ω * dx) 0 * rightShiftMatC n)) +
      ((1 - dt * (2 * D / dx ^ 2 + a) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  simp only [Complex.ofReal_neg, smul_neg, neg_smul, dx]

/-! ### 5. Canonical `centeredFunDiffOp` and `forwardEulerStep` bridges -/

private theorem tridiag_row_sum_eq {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (i : Fin (2 ^ n))
    (hzero : ∀ j : Fin (2 ^ n), j ≠ i → j ≠ i + 1 → j ≠ i - 1 → M i j = 0) :
    (∑ j : Fin (2 ^ n), M i j) = M i i + M i (i + 1) + M i (i - 1) := by
  have hne_succ : i ≠ i + 1 := fin_pow_two_ne_add_one (by omega) i
  have hne_pred : i ≠ i - 1 := fun h ↦
    fin_pow_two_ne_add_one (by omega) (i - 1) (by rw [sub_add_cancel]; exact h.symm)
  have hdisj : i + 1 ≠ i - 1 := fin_pow_two_succ_ne_pred hn i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_succ.symm, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hdisj.symm, Finset.mem_erase.mpr ⟨hne_pred.symm, Finset.mem_univ _⟩⟩)]
  have hrest :
      (∑ j ∈ ((Finset.univ.erase i).erase (i + 1)).erase (i - 1), M i j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨h1, hj⟩
    rcases Finset.mem_erase.mp hj with ⟨h2, hj⟩
    exact hzero j (Finset.mem_erase.mp hj).1 h2 h1
  rw [hrest, add_zero, add_assoc]

private theorem periodic_grid_wrap {n : ℕ} (L : ℝ) (k : ℕ) (hk : k + 1 = 2 ^ n) :
    (k : ℝ) * domainGridStep n L + domainGridStep n L = L := by
  have h2pow_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hcast : (k : ℝ) + 1 = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hk
  rw [domainGridStep_def]
  calc
    (k : ℝ) * (L / ((2 ^ n : ℕ) : ℝ)) + L / ((2 ^ n : ℕ) : ℝ)
      = ((k : ℝ) + 1) * (L / ((2 ^ n : ℕ) : ℝ)) := by ring
    _ = L := by rw [hcast]; field_simp

private theorem periodic_grid_succ {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (u : ℝ → ℝ)
    (hper : ∀ x, u (x + L) = u x) (i : Fin (2 ^ n)) :
    u (((i + 1 : Fin (2 ^ n)).val : ℝ) * domainGridStep n L) =
      u ((i.val : ℝ) * domainGridStep n L + domainGridStep n L) := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
  have hi := i.isLt
  by_cases hwrap : i.val + 1 = 2 ^ n
  · rw [hwrap, Nat.mod_self, Nat.cast_zero, zero_mul,
      periodic_grid_wrap L i.val hwrap, ← zero_add L, hper 0]
  · have hlt : i.val + 1 < 2 ^ n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]; ring_nf

private theorem periodic_grid_pred {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (u : ℝ → ℝ)
    (hper : ∀ x, u (x + L) = u x) (i : Fin (2 ^ n)) :
    u (((i - 1 : Fin (2 ^ n)).val : ℝ) * domainGridStep n L) =
      u ((i.val : ℝ) * domainGridStep n L - domainGridStep n L) := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  set j : Fin (2 ^ n) := i - 1
  have hival : i.val = (j.val + 1) % 2 ^ n := by
    rw [show i = j + 1 from (sub_add_cancel i 1).symm, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt h1lt]
  have hj := j.isLt
  by_cases hwrap : j.val + 1 = 2 ^ n
  · have hi0 : i.val = 0 := by rw [hival, hwrap, Nat.mod_self]
    rw [hi0, Nat.cast_zero, zero_mul, zero_sub, ← hper (-domainGridStep n L),
      show -domainGridStep n L + L = (j.val : ℝ) * domainGridStep n L by
        linarith [periodic_grid_wrap L j.val hwrap]]
  · have hlt : j.val + 1 < 2 ^ n := by omega
    rw [show i.val = j.val + 1 from by rw [hival, Nat.mod_eq_of_lt hlt],
      Nat.cast_add, Nat.cast_one]; ring_nf

/-- **Section 4.3 Spatial Finite-Difference Consistency Bridge**:
for $n \ge 2$, $L > 0$, and any $L$-periodic function $u : \mathbb{R} \to \mathbb{R}$,
multiplying `adrVelocityMat n L D a ω` by the grid-sampled vector $(u(j\Delta x))_j$ reproduces
the canonical `NumericalAnalysis.centeredFunDiffOp` discretization of
$D u''(x_i) - \sin(\omega x_i) u'(x_i) - (a + \omega \cos(\omega x_i)) u(x_i)$. -/
theorem adrVelocityMat_mulVec_eq_centeredFunDiffOp (n : ℕ) (L D a ω : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (u : ℝ → ℝ) (hper : ∀ x, u (x + L) = u x)
    (i : Fin (2 ^ n)) :
    let dx := domainGridStep n L
    (adrVelocityMat n L D a ω *ᵥ (fun j : Fin (2 ^ n) ↦ u ((j.val : ℝ) * dx))) i =
      D * NumericalAnalysis.centeredFunDiffOp 2 1 dx u ((i.val : ℝ) * dx) -
        Real.sin ((i.val : ℝ) * (ω * dx)) *
          NumericalAnalysis.centeredFunDiffOp 1 1 dx u ((i.val : ℝ) * dx) -
        (a + ω * Real.cos ((i.val : ℝ) * (ω * dx))) * u ((i.val : ℝ) * dx) := by
  intro dx
  have hdx_ne : dx ≠ 0 := (domainGridStep_pos n hL).ne'
  have hne_succ : i ≠ i + 1 := fin_pow_two_ne_add_one (by omega) i
  have hne_pred : i ≠ i - 1 := fun h ↦
    fin_pow_two_ne_add_one (by omega) (i - 1) (by rw [sub_add_cancel]; exact h.symm)
  have hdisj : i + 1 ≠ i - 1 := fin_pow_two_succ_ne_pred hn i
  let v : Fin (2 ^ n) → ℝ := fun j ↦ u ((j.val : ℝ) * dx)
  have hrow :
      (adrVelocityMat n L D a ω *ᵥ v) i =
        adrVelocityMat n L D a ω i i * v i +
          adrVelocityMat n L D a ω i (i + 1) * v (i + 1) +
          adrVelocityMat n L D a ω i (i - 1) * v (i - 1) := by
    simp only [Matrix.mulVec, dotProduct]
    refine tridiag_row_sum_eq hn (fun r c ↦ adrVelocityMat n L D a ω r c * v c) i ?_
    intro j hj1 hj2 hj3
    simp [adrVelocityMat, Ne.symm hj1, hj2,
      show i ≠ j + 1 from fun h ↦ hj3 (by rw [h, add_sub_cancel_right])]
  rw [hrow]
  simp only [adrVelocityMat, Matrix.of_apply, ↓reduceIte, hne_succ, hne_pred, hdisj.symm, dx]
  rw [← show i = i - 1 + 1 from (sub_add_cancel i 1).symm]
  simp only [↓reduceIte, v, dx]
  rw [periodic_grid_succ hn L u hper i, periodic_grid_pred hn L u hper i,
    NumericalAnalysis.centeredFunDiffOp_two_one, NumericalAnalysis.centeredFunDiffOp_one_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, zpow_neg, zpow_two]
  field_simp; ring

/-- **Section 4.3 Time-Stepping Bridge (`forwardEulerStep`)**:
the PDE-consistent matrix `adrVelocityExactEulerMat` acts on any state vector `v : Fin (2 ^ n) → ℝ`
as one forward-Euler step `forwardEulerStep (adrVelocityMat n L D a ω *ᵥ ·) dt v`. -/
theorem adrVelocityExactEulerMat_mulVec_eq_forwardEulerStep (n : ℕ) (L D a ω dt : ℝ)
    (v : Fin (2 ^ n) → ℝ) :
    adrVelocityExactEulerMat n L D a ω dt *ᵥ v =
      forwardEulerStep (adrVelocityMat n L D a ω *ᵥ ·) dt v := by
  rw [adrVelocityExactEulerMat, forwardEulerStep_apply, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]

/-- **Section 4.3 Written Forward-Euler Time-Stepping Bridge (`forwardEulerStep`)**:
the written matrix `adrVelocityEulerMat` (`eq:matrixdiscperc`) acts on any state vector
`v : Fin (2 ^ n) → ℝ` as `forwardEulerStep (adrVelocityWrittenMat n L D a ω *ᵥ ·) dt v`. -/
theorem adrVelocityEulerMat_mulVec_eq_forwardEulerStep (n : ℕ) (L D a ω dt : ℝ)
    (v : Fin (2 ^ n) → ℝ) :
    adrVelocityEulerMat n L D a ω dt *ᵥ v =
      forwardEulerStep (adrVelocityWrittenMat n L D a ω *ᵥ ·) dt v := by
  rw [adrVelocityEulerMat_eq_one_add_smul, forwardEulerStep_apply, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]

/-! ### 6. CFL $L^\infty$ contraction theorems -/

private theorem tridiag_cfl_linfty_contraction {n : ℕ}
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hnonneg : ∀ i j : Fin (2 ^ n), 0 ≤ A i j)
    (hrow : ∀ i : Fin (2 ^ n), (∑ j : Fin (2 ^ n), A i j) ≤ 1)
    (v : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    |(A *ᵥ v) i| ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ n) ↦ |v j|
  have hM : ∀ j : Fin (2 ^ n), |v j| ≤ M := fun j ↦
    Finset.le_sup' (fun j : Fin (2 ^ n) ↦ |v j|) (Finset.mem_univ j)
  calc
    |(A *ᵥ v) i| = |∑ j : Fin (2 ^ n), A i j * v j| := rfl
    _ ≤ ∑ j : Fin (2 ^ n), |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (2 ^ n), A i j * |v j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hnonneg i j)]
    _ ≤ ∑ j : Fin (2 ^ n), A i j * M :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM j) (hnonneg i j)
    _ = (∑ j : Fin (2 ^ n), A i j) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hrow i) (le_trans (abs_nonneg _) (hM i))
    _ = M := one_mul M

private theorem offDiag_advection_diffusion_nonneg {dx D dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hpeclet : dx ≤ 2 * D) (θ : ℝ) :
    0 ≤ dt * (D / dx ^ 2 - Real.sin θ / (2 * dx)) ∧
      0 ≤ dt * (D / dx ^ 2 + Real.sin θ / (2 * dx)) := by
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hneg_le_sin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  refine ⟨mul_nonneg hdt ?_, mul_nonneg hdt ?_⟩
  · rw [div_sub_div _ _ (sq_pos_of_pos hdx).ne' (by positivity)]
    exact div_nonneg (by nlinarith [sq_pos_of_pos hdx]) (by positivity)
  · rw [div_add_div _ _ (sq_pos_of_pos hdx).ne' (by positivity)]
    exact div_nonneg (by nlinarith [sq_pos_of_pos hdx]) (by positivity)

private theorem adrVelocity_cfl_aux (n : ℕ) (L D a ω dt s : ℝ) (hs : |s| ≤ 1)
    (hn : 2 ≤ n) (hL : 0 < L) (ha : |ω| ≤ a) (hdt : 0 ≤ dt)
    (hpeclet : domainGridStep n L ≤ 2 * D)
    (hcfl : dt * (2 * D / (domainGridStep n L) ^ 2 + a + |ω|) ≤ 1)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hA : ∀ r c : Fin (2 ^ n), A r c =
      if r = c then
        1 + dt * (-(2 * D / (domainGridStep n L) ^ 2) - a +
          s * (ω * Real.cos ((r.val : ℝ) * (ω * domainGridStep n L))))
      else if c = r + 1 then
        dt * (D / (domainGridStep n L) ^ 2 -
          Real.sin ((r.val : ℝ) * (ω * domainGridStep n L)) / (2 * domainGridStep n L))
      else if r = c + 1 then
        dt * (D / (domainGridStep n L) ^ 2 +
          Real.sin ((r.val : ℝ) * (ω * domainGridStep n L)) / (2 * domainGridStep n L))
      else 0)
    (v : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    |(A *ᵥ v) i| ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  let dx := domainGridStep n L
  have hdx : 0 < dx := domainGridStep_pos n hL
  have hne_succ : ∀ r : Fin (2 ^ n), r ≠ r + 1 := fin_pow_two_ne_add_one (by omega)
  have hne_pred : ∀ r : Fin (2 ^ n), r ≠ r - 1 := fun r h ↦
    hne_succ (r - 1) (by rw [sub_add_cancel]; exact h.symm)
  have hdisj : ∀ r : Fin (2 ^ n), r + 1 ≠ r - 1 := fin_pow_two_succ_ne_pred hn
  have hcos_abs : ∀ θ : ℝ, |s * (ω * Real.cos θ)| ≤ |ω| := fun θ ↦ by
    rw [abs_mul, abs_mul]
    calc
      |s| * (|ω| * |Real.cos θ|) ≤ 1 * (|ω| * 1) :=
        mul_le_mul hs (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ω))
          (by positivity) zero_le_one
      _ = |ω| := by ring
  have hentry_nonneg : ∀ r c : Fin (2 ^ n), 0 ≤ A r c := by
    intro r c
    rw [hA r c]
    by_cases hrc : r = c
    · subst hrc
      have hωc : -|ω| ≤ s * (ω * Real.cos ((r.val : ℝ) * (ω * dx))) := (abs_le.mp (hcos_abs _)).1
      have hle :
          dt * (2 * D / dx ^ 2 + a - s * (ω * Real.cos ((r.val : ℝ) * (ω * dx)))) ≤
            dt * (2 * D / dx ^ 2 + a + |ω|) :=
        mul_le_mul_of_nonneg_left (by linarith) hdt
      simp only [↓reduceIte]; linarith
    · have hoff := offDiag_advection_diffusion_nonneg hdx hdt hpeclet ((r.val : ℝ) * (ω * dx))
      simp only [hrc, ↓reduceIte]
      split_ifs <;> [exact hoff.1; exact hoff.2; exact le_refl 0]
  have hrow_le_one : ∀ r : Fin (2 ^ n), (∑ c : Fin (2 ^ n), A r c) ≤ 1 := by
    intro r
    have hsum : (∑ c : Fin (2 ^ n), A r c) = A r r + A r (r + 1) + A r (r - 1) := by
      refine tridiag_row_sum_eq hn A r fun c hc1 hc2 hc3 ↦ ?_
      rw [hA r c]
      simp [Ne.symm hc1, hc2, show r ≠ c + 1 from fun h ↦ hc3 (by rw [h, add_sub_cancel_right])]
    rw [hsum, hA r r, hA r (r + 1), hA r (r - 1)]
    simp only [↓reduceIte, hne_succ r, hne_pred r, (hdisj r).symm]
    rw [← show r = r - 1 + 1 from (sub_add_cancel r 1).symm]
    simp only [↓reduceIte]
    have hrow_eq :
        1 + dt * (-(2 * D / dx ^ 2) - a + s * (ω * Real.cos ((r.val : ℝ) * (ω * dx)))) +
            dt * (D / dx ^ 2 - Real.sin ((r.val : ℝ) * (ω * dx)) / (2 * dx)) +
            dt * (D / dx ^ 2 + Real.sin ((r.val : ℝ) * (ω * dx)) / (2 * dx)) =
          1 - dt * (a - s * (ω * Real.cos ((r.val : ℝ) * (ω * dx)))) := by
      ring
    rw [hrow_eq]
    have hωc : s * (ω * Real.cos ((r.val : ℝ) * (ω * dx))) ≤ |ω| :=
      (le_abs_self _).trans (hcos_abs _)
    have hreact : 0 ≤ dt * (a - s * (ω * Real.cos ((r.val : ℝ) * (ω * dx)))) :=
      mul_nonneg hdt (by linarith)
    linarith
  exact tridiag_cfl_linfty_contraction A hentry_nonneg hrow_le_one v i

/-- **Section 4.3 PDE-Consistent Forward-Euler $L^\infty$ CFL Stability**:
under $n \ge 2$, $L > 0$, $|\omega| \le a$, $0 \le \Delta t$, cell Péclet condition
$\Delta x \le 2D$ (since $|\sin(\omega x)| \le 1$), and CFL bound
$\Delta t (2D / \Delta x^2 + a + |\omega|) \le 1$, the PDE-consistent forward-Euler operator
$I + \Delta t M$ is an $L^\infty$ contraction. -/
theorem adrVelocityExactEuler_cfl_linfty_contraction (n : ℕ) (L D a ω dt : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (ha : |ω| ≤ a) (hdt : 0 ≤ dt)
    (hpeclet : domainGridStep n L ≤ 2 * D)
    (hcfl : dt * (2 * D / (domainGridStep n L) ^ 2 + a + |ω|) ≤ 1)
    (v : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    |(adrVelocityExactEulerMat n L D a ω dt *ᵥ v) i| ≤
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  refine adrVelocity_cfl_aux n L D a ω dt (-1) (by norm_num) hn hL ha hdt hpeclet hcfl _
    (fun r c ↦ ?_) v i
  simp only [adrVelocityExactEulerMat, adrVelocityMat, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Section 4.3 Written Forward-Euler $L^\infty$ CFL Stability**:
under $n \ge 2$, $L > 0$, $|\omega| \le a$, $0 \le \Delta t$, cell Péclet condition
$\Delta x \le 2D$, and CFL bound $\Delta t (2D / \Delta x^2 + a + |\omega|) \le 1$, the written
forward-Euler matrix `adrVelocityEulerMat` (`eq:matrixdiscperc`) is an $L^\infty$ contraction. -/
theorem adrVelocityEuler_cfl_linfty_contraction (n : ℕ) (L D a ω dt : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (ha : |ω| ≤ a) (hdt : 0 ≤ dt)
    (hpeclet : domainGridStep n L ≤ 2 * D)
    (hcfl : dt * (2 * D / (domainGridStep n L) ^ 2 + a + |ω|) ≤ 1)
    (v : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    |(adrVelocityEulerMat n L D a ω dt *ᵥ v) i| ≤
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  refine adrVelocity_cfl_aux n L D a ω dt 1 (by norm_num) hn hL ha hdt hpeclet hcfl _
    (fun r c ↦ ?_) v i
  simp only [adrVelocityEulerMat, Matrix.of_apply]
  split_ifs <;> ring

end Papers.arxiv_2602_10589
