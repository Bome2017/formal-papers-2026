module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29687.MainTheorems

import Mathlib.Tactic.LinearCombination

/-!
# Compiling Errata Counterexamples and Sharp Repairs for `arXiv:2606.29687v1`

This module formalizes compiling counterexamples under all standing conventions of
`FGGring.tex` (`arXiv:2606.29687v1`), together with their sharp
repairs:

1. **Relative $\gamma$ sign (`\label{eq:decomp}`, `\label{eq:Uk}`, `\label{eq:mvec}` vs
   `\label{eq:per-mode-ham}`)**: exponentiating $H_C^{(k)} = -2\,\hat{b}_k \cdot \tau_k$ yields
   $e^{+2i\gamma_\ell \hat{b}_k \cdot \tau_k}$, opposite in $\gamma$-sign to
   $e^{-2i\gamma_\ell \hat{b}_k \cdot \tau_k}$ and $R_{\hat{b}_k}(4\gamma_\ell)$. At
   $(N, p) = (4, 1)$ and $\gamma_0 = \beta_0 = \pi/8$, `ringResidualEnergy` equals $3/4$, while
   the printed unnegated formula evaluates to $1/4$.
2. **Equatorial dressing angle sign (`\label{eq:letter}` vs `\label{eq:equatorial}`)**: with
   $P_\varphi = \frac{1}{2}(I + \cos\varphi\,\sigma^x + \sin\varphi\,\sigma^y)$, the printed
   $t_\varphi = \varphi/2 + \pi/4$ fails at $\varphi = 0, k = \pi/2$ ($+i\sin(\pi/4) \ne
   -i\sin(\pi/4)$ in the $(0, 1)$ entry), whereas $t_\varphi = -\varphi/2 - \pi/4$ holds
   universally.
3. **Product ordering and angle extraction (`\label{eq:haah}` and `\label{eq:angles}` vs
   `\label{eq:qsp}`)**: pairing a left-to-right Haah product $\prod_{j=1}^L$ directly with
   `\label{eq:angles}` reverses and conjugates the internal QSP phases relative to `\label{eq:qsp}`,
   refuted at $p = 1$, $\varphi = (-3\pi/4, -\pi/4, -\pi/2)$, $k = \pi/2$ even up to any left
   diagonal phase matrix $E_0 = D(\alpha)$.

## Main declarations

- `Papers.«arxiv-2606.29687».erratum_decomp_sign_counterexample`: refutes printed unnegated
  `\label{eq:decomp}` at $(N = 4, p = 1, \gamma_0 = \beta_0 = \pi/8)$.
- `Papers.«arxiv-2606.29687».paperEquatorialLetter_eq_torusExp`,
  `Papers.«arxiv-2606.29687».erratum_equatorial_letter_counterexample`: refutes printed
  `\label{eq:letter}` at $(\varphi = 0, k = \pi/2)$ and establishes the sharp repair
  $t_\varphi = -\varphi/2 - \pi/4$.
- `Papers.«arxiv-2606.29687».erratum_angles_matrix_order_counterexample`: refutes the left-to-right
  matrix equality `\label{eq:haah}` under `\label{eq:angles}` up to any diagonal left matrix.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{eq:per-mode-ham}`, `\label{eq:decomp}`, `\label{eq:Uk}`, `\label{eq:mvec}`:
    `erratum_decomp_sign_counterexample`.
  - `\label{eq:equatorial}`, `\label{eq:letter}`: `paperEquatorialLetter_eq_torusExp`,
    `erratum_equatorial_letter_counterexample`.
  - `\label{eq:haah}`, `\label{eq:angles}`, `\label{eq:qsp}`:
    `erratum_angles_matrix_order_counterexample`.

## Formalization notes

All statements in this module directly formalize the intermediate-equation discrepancies and
repairs documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_29687

open Matrix Complex
open scoped BigOperators

section ErrataDefinitions

/-- Printed equatorial rank-one projector (`\label{eq:equatorial}`):
$P_\varphi^{\mathrm{paper}} = \frac{1}{2}(I + \cos\varphi\,\sigma^x + \sin\varphi\,\sigma^y)$. -/
noncomputable def paperEquatorialProj (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) •
    (1 + (Real.cos φ : ℂ) • TauCeti.pauli xHat + (Real.sin φ : ℂ) • TauCeti.pauli yHat)

lemma paperEquatorialProj_eq_equatorialProj_neg (φ : ℝ) :
    paperEquatorialProj φ = equatorialProj (-φ) := by
  rw [paperEquatorialProj]
  ext i j; fin_cases i <;> fin_cases j
  · simp [equatorialProj_def, TauCeti.pauli_apply]
  · rw [equatorialProj_def,
      show Complex.I * ((-φ : ℝ) : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [TauCeti.pauli_apply, Complex.ofReal_neg]
  · rw [equatorialProj_def,
      show -Complex.I * ((-φ : ℝ) : ℂ) = (φ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [TauCeti.pauli_apply]
  · simp [equatorialProj_def, TauCeti.pauli_apply]

/-- Complementary printed equatorial projector
$Q_\varphi^{\mathrm{paper}} = I - P_\varphi^{\mathrm{paper}}$. -/
noncomputable def paperEquatorialProjComp (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - paperEquatorialProj φ

lemma paperEquatorialProjComp_eq_equatorialProjComp_neg (φ : ℝ) :
    paperEquatorialProjComp φ = equatorialProjComp (-φ) := by
  rw [paperEquatorialProjComp, paperEquatorialProj_eq_equatorialProj_neg,
    ← equatorialProj_add_comp (-φ), add_sub_cancel_left]

/-- Printed equatorial Laurent factor
$z P_\varphi^{\mathrm{paper}} + z^{-1} Q_\varphi^{\mathrm{paper}}$. -/
noncomputable def paperEquatorialLetter (φ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  z • paperEquatorialProj φ + z⁻¹ • paperEquatorialProjComp φ

lemma paperEquatorialLetter_eq_equatorialLetter_neg (φ : ℝ) (z : ℂ) :
    paperEquatorialLetter φ z = equatorialLetter (-φ) z := by
  rw [paperEquatorialLetter, equatorialLetter_def, paperEquatorialProj_eq_equatorialProj_neg,
    paperEquatorialProjComp_eq_equatorialProjComp_neg]

/-- Left-to-right Haah product
$\prod_{j=1}^L (z P_{\varphi_j}^{\mathrm{paper}} + z^{-1} Q_{\varphi_j}^{\mathrm{paper}})$
(`\label{eq:haah}`). -/
noncomputable def paperEquatorialProd (z : ℂ) : List ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | φ :: rest => paperEquatorialLetter φ z * paperEquatorialProd z rest

lemma paperEquatorialProd_eq_equatorialProd_neg (z : ℂ) (φ : List ℝ) :
    paperEquatorialProd z φ = equatorialProd z (φ.map (-·)) := by
  induction φ with
  | nil => simp [paperEquatorialProd, equatorialProd_nil]
  | cons a rest ih =>
      simp [paperEquatorialProd, equatorialProd_cons, paperEquatorialLetter_eq_equatorialLetter_neg,
        ih]

end ErrataDefinitions

section CompilingCounterexamples

/-- **Erratum 1 Counterexample (`\label{eq:decomp}` / `\label{eq:mvec}` sign of $\gamma$)**:
at $N = 4, p = 1$ and $\gamma_0 = \beta_0 = \pi/8$, the true Ring of Disagrees residual energy is
$3/4$, whereas evaluating the printed unnegated mode-decomposition formula gives $1/4 \ne 3/4$. -/
theorem erratum_decomp_sign_counterexample :
    let γ : Fin 1 → ℝ := fun _ ↦ Real.pi / 8
    let β : Fin 1 → ℝ := fun _ ↦ Real.pi / 8
    ringResidualEnergy 4 γ β = 3 / 4 ∧
      1 / (2 * (1 : ℝ) + 2) + (1 / (2 * (1 : ℝ) + 2)) *
        ∑ ℓ : Fin 1, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (1 + 1 : ℝ)) γ β = 1 / 4 ∧
      ringResidualEnergy 4 γ β ≠
        1 / (2 * (1 : ℝ) + 2) + (1 / (2 * (1 : ℝ) + 2)) *
          ∑ ℓ : Fin 1, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (1 + 1 : ℝ)) γ β := by
  let γ : Fin 1 → ℝ := fun _ ↦ Real.pi / 8
  let β : Fin 1 → ℝ := fun _ ↦ Real.pi / 8
  have hpi2 : (((0 : Fin 1) : ℝ) + 1) * Real.pi / (1 + 1 : ℝ) = Real.pi / 2 := by norm_num
  have hpi2' : (((0 : Fin 1) : ℝ) + 1) * Real.pi / (((1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
    norm_num
  have htrue : modeResidual (Real.pi / 2) (-γ) β = 2 := by
    rw [modeResidual_pi_div_two]
    have h4 : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
    dsimp [γ, β]
    rw [h4, Real.sin_pi_div_two]
    norm_num
  have hprinted : modeResidual (Real.pi / 2) γ β = 0 := by
    have hneg := modeResidual_pi_div_two (γ := -γ) (β := β)
    have hnn : -(-γ) = γ := neg_neg γ
    rw [hnn] at hneg
    have h4 : 4 * ((-γ) 0) = -(Real.pi / 2) := by
      change 4 * (-γ 0) = -(Real.pi / 2); dsimp [γ]; ring
    have h4b : 4 * β 0 = Real.pi / 2 := by dsimp [β]; ring
    rw [hneg, h4, h4b, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hres1 : ringResidualEnergy 4 γ β = 3 / 4 := by
    rw [ringResidualEnergy_eq_decomp (by decide : 2 * 1 + 2 ≤ 4) γ β, Fin.sum_univ_one, hpi2',
      htrue]
    norm_num
  have hres2 :
      1 / (2 * (1 : ℝ) + 2) + (1 / (2 * (1 : ℝ) + 2)) *
        ∑ ℓ : Fin 1, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (1 + 1 : ℝ)) γ β = 1 / 4 := by
    rw [Fin.sum_univ_one, hpi2, hprinted]
    norm_num
  refine ⟨hres1, hres2, ?_⟩
  rw [hres1, hres2]
  norm_num

/-- **Sharp Repair for `\label{eq:letter}`**: with the printed projector
$P_\varphi^{\mathrm{paper}} = \frac{1}{2}(I + \cos\varphi\,\sigma^x + \sin\varphi\,\sigma^y)$,
$z P_\varphi^{\mathrm{paper}} + z^{-1} Q_\varphi^{\mathrm{paper}} =
D(t_\varphi) W_k D(-t_\varphi)$ holds identically for $t_\varphi = -\varphi/2 - \pi/4$. -/
theorem paperEquatorialLetter_eq_torusExp (φ k : ℝ) :
    paperEquatorialLetter φ (Complex.exp (Complex.I * (k / 2))) =
      (TauCeti.SU2.torusExp (-φ / 2 - Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-(-φ / 2 - Real.pi / 4)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [paperEquatorialLetter_eq_equatorialLetter_neg, equatorialLetter_eq_torusExp_mul_frameRot]

/-- **Erratum 2 Counterexample (`\label{eq:letter}` angle sign)**: at $\varphi = 0, k = \pi/2$,
the printed dressing angle $t_\varphi = \varphi/2 + \pi/4$ fails: the $(0, 1)$ entries differ by
sign ($+i\sin(\pi/4) \ne -i\sin(\pi/4)$). -/
theorem erratum_equatorial_letter_counterexample :
    paperEquatorialLetter 0 (Complex.exp (Complex.I * ((Real.pi / 2) / 2))) ≠
      (TauCeti.SU2.torusExp (0 / 2 + Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-(0 / 2 + Real.pi / 4)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro heq
  have hpi : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 / 2)) =
      Complex.exp (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2)) := by push_cast; rfl
  rw [hpi, paperEquatorialLetter_eq_torusExp] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  have hcalc : ∀ t : ℝ,
      ((TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-t) : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
      -(Real.sin (Real.pi / 4) : ℂ) * Complex.exp (2 * Complex.I * t) := fun t ↦ by
    have hp : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((-t : ℂ) * Complex.I)) =
        Complex.exp (2 * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [TauCeti.SU2.coe_torusExp, coe_frameRot, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mat2_00, mat2_01, zero_ne_one, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add]
    have hpi4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    rw [hpi4, ← hp]
    simp only [Complex.ofReal_neg, mul_neg]
    ring
  rw [hcalc (-0 / 2 - Real.pi / 4), hcalc (0 / 2 + Real.pi / 4)] at h01
  have hm : Complex.exp (2 * Complex.I * ((-0 / 2 - Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    rw [show 2 * Complex.I * ((-0 / 2 - Real.pi / 4 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hp : Complex.exp (2 * Complex.I * ((0 / 2 + Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [show 2 * Complex.I * ((0 / 2 + Real.pi / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [hm, hp] at h01
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
    have hpos : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact hpos.ne'
  have hI : Complex.I = -Complex.I := by
    have hsc : (-(Real.sin (Real.pi / 4) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsin)
    exact (mul_left_cancel₀ hsc h01).symm.trans (by ring : -Complex.I = -Complex.I)
  have him := congrArg Complex.im hI
  simp only [Complex.I_im, Complex.neg_im] at him
  norm_num at him

private lemma qspWord_pi_div_two_pair_prod (a b : ℝ) :
    let Q := qspWord (frameRot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) [a, b]
    Q 0 0 * Q 1 0 =
      (1 / 2 : ℂ) *
        (-((Real.cos (2 * a) : ℝ) : ℂ) +
          Complex.I * (Real.sin (2 * a) : ℝ) * (Real.cos (2 * b) : ℝ)) := by
  intro Q
  have hcs_eq : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hcs_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : (Real.cos (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hcs_sq]; push_cast; rfl
  have hpi4 : (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  let W₀ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 (-1) 1 1
  have hW : (frameRot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (Real.pi / 4) : ℂ) • W₀ := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [coe_frameRot, hpi4, W₀]
    · simp [coe_frameRot, hpi4, ← hcs_eq, W₀]
    · simp [coe_frameRot, hpi4, ← hcs_eq, W₀]
    · simp [coe_frameRot, hpi4, W₀]
  have hQ_smul : Q = ((Real.cos (Real.pi / 4) : ℂ) ^ 3) • qspWord W₀ [a, b] := by
    dsimp only [Q]
    rw [hW, qspWord_cons, qspWord_cons, qspWord_nil]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hpow6 : ((Real.cos (Real.pi / 4) : ℂ) ^ 3) * ((Real.cos (Real.pi / 4) : ℂ) ^ 3) =
      1 / 8 := by
    rw [show (Real.cos (Real.pi / 4) : ℂ) ^ 3 * (Real.cos (Real.pi / 4) : ℂ) ^ 3 =
        ((Real.cos (Real.pi / 4) : ℂ) ^ 2) ^ 3 by ring, hsq2]
    norm_num
  let ea := Complex.exp (Complex.I * (a : ℂ))
  have hcos_2 : ∀ θ : ℝ, Complex.cos (2 * (θ : ℂ)) =
      (Complex.exp (Complex.I * θ) ^ 2 + (Complex.exp (Complex.I * θ))⁻¹ ^ 2) / 2 := fun θ ↦ by
    have hp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.I * Complex.sin θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]; ring
    have hn : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        Complex.cos θ - Complex.I * Complex.sin θ := by
      rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hsq : ((Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ)) ^ 2 +
        (Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ)) ^ 2) / 2 =
        Complex.cos (θ : ℂ) ^ 2 - Complex.sin (θ : ℂ) ^ 2 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        ((Complex.cos ↑θ + Complex.I * Complex.sin ↑θ) ^ 2 +
            (Complex.cos ↑θ - Complex.I * Complex.sin ↑θ) ^ 2) / 2
            = Complex.cos ↑θ ^ 2 + Complex.I ^ 2 * Complex.sin ↑θ ^ 2 := by ring
        _ = Complex.cos ↑θ ^ 2 - Complex.sin ↑θ ^ 2 := by rw [hI2]; ring
    have h1 : (1 : ℂ) = Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 :=
      (Complex.cos_sq_add_sin_sq (θ : ℂ)).symm
    rw [hn, hp, hsq, Complex.cos_two_mul]
    rw [h1]
    ring
  have hsin_2a : Complex.I * Complex.sin (2 * (a : ℂ)) = (ea ^ 2 - ea⁻¹ ^ 2) / 2 := by
    have hp : ea = Complex.cos a + Complex.I * Complex.sin a := by
      dsimp [ea]; rw [mul_comm Complex.I, Complex.exp_mul_I]; ring
    have hn : ea⁻¹ = Complex.cos a - Complex.I * Complex.sin a := by
      dsimp [ea]; rw [← Complex.exp_neg, show -(Complex.I * (a : ℂ)) = (-(a : ℂ)) * Complex.I by
        ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hn, hp, Complex.sin_two_mul]
    ring
  rw [hQ_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    ((Real.cos (Real.pi / 4) : ℂ) ^ 3 * qspWord W₀ [a, b] 0 0) *
        ((Real.cos (Real.pi / 4) : ℂ) ^ 3 * qspWord W₀ [a, b] 1 0)
        = (((Real.cos (Real.pi / 4) : ℂ) ^ 3) * ((Real.cos (Real.pi / 4) : ℂ) ^ 3)) *
            (qspWord W₀ [a, b] 0 0 * qspWord W₀ [a, b] 1 0) := by ring
    _ = (1 / 8 : ℂ) * (qspWord W₀ [a, b] 0 0 * qspWord W₀ [a, b] 1 0) := by rw [hpow6]
    _ = (1 / 2 : ℂ) *
          (-((Real.cos (2 * a) : ℝ) : ℂ) +
            Complex.I * (Real.sin (2 * a) : ℝ) * (Real.cos (2 * b) : ℝ)) := by
        let eb := Complex.exp (Complex.I * (b : ℂ))
        have hQ00 : qspWord W₀ [a, b] 0 0 =
            (ea - ea⁻¹) * eb - (ea + ea⁻¹) * eb⁻¹ := by
          dsimp [ea, eb]
          simp only [W₀, TauCeti.SU2.coe_torusExp, mul_comm (a : ℂ) Complex.I,
            mul_comm (b : ℂ) Complex.I, Complex.exp_neg, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, ↓reduceIte, mat2_00, mat2_01,
            mat2_10, mat2_11]
          ring
        have hQ10 : qspWord W₀ [a, b] 1 0 =
            (ea + ea⁻¹) * eb - (ea - ea⁻¹) * eb⁻¹ := by
          dsimp [ea, eb]
          simp only [W₀, TauCeti.SU2.coe_torusExp, mul_comm (a : ℂ) Complex.I,
            mul_comm (b : ℂ) Complex.I, Complex.exp_neg, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, ↓reduceIte, mat2_00, mat2_01,
            mat2_10, mat2_11]
          ring
        rw [hQ00, hQ10]
        simp only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
        rw [hcos_2 a, hcos_2 b, hsin_2a]
        dsimp [ea, eb]
        field_simp [Complex.exp_ne_zero]
        ring

/-- **Erratum 3 Counterexample (`\label{eq:haah}` and `\label{eq:angles}` vs `\label{eq:qsp}`)**:
evaluating `\label{eq:angles}` on $\varphi = (-3\pi/4, -\pi/4, -\pi/2)$ ($p = 1$, where
$t_{\varphi_3} = 0$) and plugging $(\gamma, \beta)$ into the QSP propagator
`liftedPropagator (π/2) γ β` does not match the left-to-right product
$E_0 \prod_{j=1}^3 (z P_{\varphi_j}^{\mathrm{paper}} + z^{-1} Q_{\varphi_j}^{\mathrm{paper}})$
for any diagonal phase matrix $E_0 = D(\alpha)$: the diagonal-invariant product $M_{00} M_{10}$
has imaginary part $0$ on the left and $-\sqrt{2}/4 \ne 0$ on the right. -/
theorem erratum_angles_matrix_order_counterexample :
    let φ : List ℝ := [-3 * Real.pi / 4, -Real.pi / 4, -Real.pi / 2]
    let γ : Fin 1 → ℝ := fun _ ↦ -(1 / 4 : ℝ) * ((-Real.pi / 4) - (-3 * Real.pi / 4)) -
      Real.pi / 4
    let β : Fin 1 → ℝ := fun _ ↦ -(1 / 4 : ℝ) * ((-Real.pi / 2) - (-Real.pi / 4)) - Real.pi / 4
    ∀ α : ℝ,
      (liftedPropagator (Real.pi / 2) γ β : Matrix (Fin 2) (Fin 2) ℂ) ≠
        (TauCeti.SU2.torusExp α : Matrix (Fin 2) (Fin 2) ℂ) *
          paperEquatorialProd (Complex.exp (Complex.I * ((Real.pi / 2) / 2))) φ := by
  intro φ γ β α heq
  have hprod := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0 * M 1 0) heq
  have hdiag_mul : ∀ t₁ t₂ : ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ((TauCeti.SU2.torusExp t₁ : Matrix (Fin 2) (Fin 2) ℂ) * M *
          (TauCeti.SU2.torusExp t₂ : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 *
        ((TauCeti.SU2.torusExp t₁ : Matrix (Fin 2) (Fin 2) ℂ) * M *
          (TauCeti.SU2.torusExp t₂ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 =
      Complex.exp (2 * Complex.I * t₂) * (M 0 0 * M 1 0) := fun t₁ t₂ M ↦ by
    have he1 : Complex.exp ((t₁ : ℂ) * Complex.I) * Complex.exp (-((t₁ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have he2 : Complex.exp ((t₂ : ℂ) * Complex.I) * Complex.exp ((t₂ : ℂ) * Complex.I) =
        Complex.exp (2 * Complex.I * (t₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [TauCeti.SU2.coe_torusExp, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    calc
      (Complex.exp (↑t₁ * Complex.I) * M 0 0 * Complex.exp (↑t₂ * Complex.I)) *
          (Complex.exp (-(↑t₁ * Complex.I)) * M 1 0 * Complex.exp (↑t₂ * Complex.I))
          = (Complex.exp (↑t₁ * Complex.I) * Complex.exp (-(↑t₁ * Complex.I))) *
              (Complex.exp (↑t₂ * Complex.I) * Complex.exp (↑t₂ * Complex.I)) *
              (M 0 0 * M 1 0) := by ring
      _ = Complex.exp (2 * Complex.I * ↑t₂) * (M 0 0 * M 1 0) := by rw [he1, he2, one_mul]
  have hdiag_left : ∀ t : ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ((TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 0 *
        ((TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ) * M) 1 0 = M 0 0 * M 1 0 :=
    fun t M ↦ by
      have h0 : (TauCeti.SU2.torusExp 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [TauCeti.SU2.torusExp_zero, OneMemClass.coe_one]
      simpa [h0, Matrix.mul_one] using hdiag_mul t 0 M
  have hphase : qspPhaseList γ β = [-Real.pi / 8, Real.pi / 4] := by
    have h1 : -(2 * β (Fin.last 0) + Real.pi / 2) = -Real.pi / 8 := by dsimp [β]; ring
    have h2 : -(2 * γ (Fin.last 0) + Real.pi / 2) = Real.pi / 4 := by dsimp [γ]; ring
    have h0 : qspPhaseList (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) = [] := rfl
    have hq : qspPhaseList γ β =
        -(2 * β (Fin.last 0) + Real.pi / 2) ::
          -(2 * γ (Fin.last 0) + Real.pi / 2) ::
          qspPhaseList (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := rfl
    rw [hq, h1, h2, h0]
  have hLHS :
      (liftedPropagator (Real.pi / 2) γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        (liftedPropagator (Real.pi / 2) γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (1 / 2 : ℂ) *
        (-((Real.cos (-Real.pi / 4) : ℝ) : ℂ) +
          Complex.I * (Real.sin (-Real.pi / 4) : ℝ) * (Real.cos (Real.pi / 2) : ℝ)) := by
    rw [liftedPropagator_eq_qspWord, hphase, pow_one]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hneg1 : ∀ x y : ℂ, ((-1 : ℂ) * x) * ((-1 : ℂ) * y) = x * y := fun _ _ ↦ by ring
    rw [hneg1]
    have h := qspWord_pi_div_two_pair_prod (-Real.pi / 8) (Real.pi / 4)
    rwa [show 2 * (-Real.pi / 8) = -Real.pi / 4 by ring,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
  have hRHS_eq :
      paperEquatorialProd (Complex.exp (Complex.I * ((Real.pi / 2) / 2))) φ =
        (TauCeti.SU2.torusExp (equatorialPhase (3 * Real.pi / 4)) : Matrix (Fin 2) (Fin 2) ℂ) *
          qspWord (frameRot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
            [-Real.pi / 4, Real.pi / 8] *
          (TauCeti.SU2.torusExp 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [paperEquatorialProd_eq_equatorialProd_neg]
    have hpi : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 / 2)) =
        Complex.exp (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2)) := by push_cast; rfl
    have hmap : φ.map (-·) = [3 * Real.pi / 4, Real.pi / 4, Real.pi / 2] := by
      dsimp [φ]; simp; ring_nf; norm_num
    rw [hpi, hmap, equatorialProd_cons_eq_qspWord]
    have heq_ph : ∀ x : ℝ, equatorialPhase x = x / 2 - Real.pi / 4 := fun _ ↦ rfl
    have hzip :
        List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x)
          [3 * Real.pi / 4, Real.pi / 4, Real.pi / 2] [Real.pi / 4, Real.pi / 2] =
          [-Real.pi / 4, Real.pi / 8] := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, heq_ph]
      rw [List.cons.injEq, List.cons.injEq]
      refine ⟨by ring, by ring, rfl⟩
    have hlast : ([3 * Real.pi / 4, Real.pi / 4, Real.pi / 2] : List ℝ).getLast
        (List.cons_ne_nil _ _) = Real.pi / 2 := rfl
    have ht0 : -equatorialPhase (Real.pi / 2) = 0 := by rw [heq_ph]; ring
    rw [hzip, hlast, ht0]
  have hRHS :
      ((TauCeti.SU2.torusExp α : Matrix (Fin 2) (Fin 2) ℂ) *
          paperEquatorialProd (Complex.exp (Complex.I * ((Real.pi / 2) / 2))) φ) 0 0 *
        ((TauCeti.SU2.torusExp α : Matrix (Fin 2) (Fin 2) ℂ) *
          paperEquatorialProd (Complex.exp (Complex.I * ((Real.pi / 2) / 2))) φ) 1 0 =
      (1 / 2 : ℂ) *
        (-((Real.cos (-Real.pi / 2) : ℝ) : ℂ) +
          Complex.I * (Real.sin (-Real.pi / 2) : ℝ) * (Real.cos (Real.pi / 4) : ℝ)) := by
    rw [hdiag_left α, hRHS_eq]
    have h0 : (TauCeti.SU2.torusExp 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [TauCeti.SU2.torusExp_zero, OneMemClass.coe_one]
    rw [h0, Matrix.mul_one, hdiag_left]
    have h := qspWord_pi_div_two_pair_prod (-Real.pi / 4) (Real.pi / 8)
    rwa [show 2 * (-Real.pi / 4) = -Real.pi / 2 by ring,
      show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
  rw [hLHS, hRHS] at hprod
  have him := congrArg Complex.im hprod
  simp only [Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_pi_div_two, Real.cos_pi_div_four] at him
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at him
  norm_num at him

end CompilingCounterexamples

end Papers.arxiv_2606_29687
