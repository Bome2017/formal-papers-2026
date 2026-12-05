module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailun Jian, Xun Li, Weigang Sun, Gaohang
   Yu, "Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex
   Optimization", arXiv:2606.07340 (v1), https://arxiv.org/abs/2606.07340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07340.SystemRelaxation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Open-Loop Transfer Function and Frequency-Domain Polynomial Equivalence

Formalization of Section 4.1 ("Frequency-Domain Inequality Transformation",
`\label{subsec:fdi_derivation}`) and Appendix A.6–A.7 of `arXiv:2606.07340v1`:

1. **Open-Loop Transfer Function (Lemma 6, `\label{lem:transfer_function}`,
   `\eqref{eq:transfer_func_explicit}`, `\eqref{eq:sys_scalars}`)**: `sysA11`, `sysA12`, `sysB1`,
   `transferH`, and `lemma6_transfer_function`.
2. **Frequency-Domain Inequality Polynomial Equivalence (Theorem 2, `\label{thm:fdi_polynomial}`,
   `\eqref{eq:polynomial_P_x}`, `\eqref{eq:gamma_coeffs}`)**: `gamma2`, `gamma1`, `gamma0`,
   `fdiPoly`, and `theorem2_fdi_polynomial`, reducing strict KYP LMI feasibility to negativity of
   $P(x) = \Gamma_2 x^2 + \Gamma_1 x + \Gamma_0 < 0$ on $[-1, 1]$ with automatic cancellation of
   the relaxation parameter $\delta$.

## Source correspondence

Anchored to `autosam.tex` (`arXiv:2606.07340v1`):
- `\label{lem:transfer_function}`, `\eqref{eq:transfer_func_explicit}`, `\eqref{eq:sys_scalars}`:
  `sysA11`, `sysA12`, `sysB1`, `transferH`, `lemma6_transfer_function`.
- `\label{thm:fdi_polynomial}`, `\eqref{eq:polynomial_P_x}`, `\eqref{eq:gamma_coeffs}`:
  `gamma2`, `gamma1`, `gamma0`, `fdiPoly`, `theorem2_fdi_polynomial`.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2606_07340

section DefsBridge

private lemma relaxedA_eq (α β γ δ : ℝ) :
    relaxedA α β γ δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 + β + ((α + γ) * δ) / γ
        | 0, 1 => -(β + δ)
        | 0, 2 => -1
        | 1, 0 => 1
        | 2, _ => 0
        | 1, 1 | 1, 2 => 0 := rfl

private lemma relaxedB_eq (α γ : ℝ) :
    relaxedB α γ =
      Matrix.of fun i _ ↦
        match i with
        | 0 => (α + γ) / γ
        | 1 => 0
        | 2 => 1 := rfl

private lemma relaxedC_eq :
    relaxedC =
      Matrix.of fun _ j ↦
        match j with
        | 0 => 1
        | 1 | 2 => 0 := rfl

private lemma relaxedD_eq : relaxedD = 0 := rfl

private lemma relaxedR1_eq (μ lam γ δ : ℝ) :
    relaxedR1 μ lam γ δ = -(γ ^ 2 * lam + 2 * γ * δ + μ * δ ^ 2) := rfl

private lemma relaxedR2_eq (μ γ δ : ℝ) :
    relaxedR2 μ γ δ = -(γ + μ * δ) := rfl

private lemma relaxedQCMult_eq (μ lam γ δ : ℝ) :
    relaxedQCMult μ lam γ δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => relaxedR1 μ lam γ δ
        | 0, 1 => relaxedR2 μ γ δ
        | 1, 0 => relaxedR2 μ γ δ
        | 1, 1 => -μ := rfl

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

end DefsBridge

section TransferFunction

/-- Intermediate scalar $A_{11} = 1 + \beta + \frac{(\alpha + \gamma)\delta}{\gamma}$ in the
relaxed state matrix $\mathbf{\hat{A}}$ (`\eqref{eq:sys_scalars}`). -/
noncomputable def sysA11 (α β γ δ : ℝ) : ℝ := 1 + β + ((α + γ) * δ) / γ

/-- Definitional unfolding of `sysA11`. -/
theorem sysA11_def (α β γ δ : ℝ) : sysA11 α β γ δ = 1 + β + ((α + γ) * δ) / γ := rfl

/-- Intermediate scalar $A_{12} = -(\beta + \delta)$ in the relaxed state matrix
$\mathbf{\hat{A}}$ (`\eqref{eq:sys_scalars}`). -/
def sysA12 (β δ : ℝ) : ℝ := -(β + δ)

/-- Definitional unfolding of `sysA12`. -/
theorem sysA12_def (β δ : ℝ) : sysA12 β δ = -(β + δ) := rfl

/-- Intermediate scalar $B_1 = \frac{\alpha + \gamma}{\gamma}$ in the relaxed input matrix
$\mathbf{\hat{B}}$ (`\eqref{eq:sys_scalars}`). -/
noncomputable def sysB1 (α γ : ℝ) : ℝ := (α + γ) / γ

/-- Definitional unfolding of `sysB1`. -/
theorem sysB1_def (α γ : ℝ) : sysB1 α γ = (α + γ) / γ := rfl

/-- Open-loop scalar transfer function $H(z) = \frac{B_1 z - 1}{z^2 - A_{11} z - A_{12}}$ of the
relaxed LTI system (`\eqref{eq:transfer_func_explicit}`). -/
noncomputable def transferH (α β γ δ : ℝ) (z : ℂ) : ℂ :=
  ((sysB1 α γ : ℂ) * z - 1) / (z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ))

/-- Definitional unfolding of `transferH`. -/
theorem transferH_def (α β γ δ : ℝ) (z : ℂ) :
    transferH α β γ δ z =
      ((sysB1 α γ : ℂ) * z - 1) / (z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ)) := rfl

private lemma resolvent_mulVec_witness (α β γ δ : ℝ) {z : ℂ} (hz0 : z ≠ 0) :
    let Ac : Matrix (Fin 3) (Fin 3) ℂ := (relaxedA α β γ δ).map Complex.ofRealHom
    let A11 : ℂ := (sysA11 α β γ δ : ℂ)
    let A12 : ℂ := (sysA12 β δ : ℂ)
    let B1 : ℂ := (sysB1 α γ : ℂ)
    let D : ℂ := z ^ 2 - A11 * z - A12
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Ac) *ᵥ ![B1 * z - 1, B1 - z⁻¹, D * z⁻¹] =
      D • (fun i : Fin 3 ↦ ((relaxedB α γ).map Complex.ofRealHom) i 0) := by
  dsimp only
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  ext i
  revert i
  refine fin3_forall ?_ ?_ ?_
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, relaxedA_eq, relaxedB_eq, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)]
    dsimp only [sysA11, sysA12, sysB1]
    push_cast
    linear_combination (z - (1 + (β : ℂ) + ((α : ℂ) + γ) * δ * (γ : ℂ)⁻¹)) * hzz
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, relaxedA_eq, relaxedB_eq, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)]
    dsimp only [sysB1]
    push_cast
    linear_combination -hzz
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, relaxedA_eq, relaxedB_eq, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
    dsimp only [sysA11, sysA12]
    push_cast
    linear_combination
      (z ^ 2 - (1 + (β : ℂ) + ((α : ℂ) + γ) * δ / γ) * z - -((β : ℂ) + δ)) * hzz

private lemma det_z_sub_relaxedA (α β γ δ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (relaxedA α β γ δ).map Complex.ofRealHom).det =
      z * (z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    Matrix.map_apply, relaxedA_eq, Matrix.of_apply, Complex.ofRealHom_eq_coe, sysA11, sysA12,
    smul_eq_mul]
  push_cast
  ring

/-- **Lemma 6 (Open-Loop Transfer Function, `\label{lem:transfer_function}`,
`\eqref{eq:transfer_func_explicit}`)**: for $z \neq 0$ with $z^2 - A_{11} z - A_{12} \neq 0$,
$\mathbf{\hat{C}}(z\mathbf{I} - \mathbf{\hat{A}})^{-1}\mathbf{\hat{B}} + \mathbf{\hat{D}} =
\frac{B_1 z - 1}{z^2 - A_{11} z - A_{12}}$. -/
theorem lemma6_transfer_function (α β γ δ : ℝ) {z : ℂ} (hz0 : z ≠ 0)
    (hden : z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ) ≠ 0) :
    ((relaxedC.map Complex.ofRealHom) *
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (relaxedA α β γ δ).map Complex.ofRealHom)⁻¹ *
        (relaxedB α γ).map Complex.ofRealHom + relaxedD.map Complex.ofRealHom) 0 0 =
      transferH α β γ δ z := by
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (relaxedA α β γ δ).map Complex.ofRealHom
  set Bc : Matrix (Fin 3) (Fin 1) ℂ := (relaxedB α γ).map Complex.ofRealHom
  set Cc : Matrix (Fin 1) (Fin 3) ℂ := relaxedC.map Complex.ofRealHom
  set D : ℂ := z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ)
  set v : Fin 3 → ℂ := ![(sysB1 α γ : ℂ) * z - 1, (sysB1 α γ : ℂ) - z⁻¹, D * z⁻¹]
  have hdet : M.det ≠ 0 := by rw [det_z_sub_relaxedA]; exact mul_ne_zero hz0 hden
  have hMv : M *ᵥ v = D • (fun i : Fin 3 ↦ Bc i 0) := resolvent_mulVec_witness α β γ δ hz0
  have hinv_col : ∀ i : Fin 3, (M⁻¹ * Bc) i 0 = D⁻¹ * v i := by
    have h1 : M⁻¹ *ᵥ (M *ᵥ v) = M⁻¹ *ᵥ (D • (fun i : Fin 3 ↦ Bc i 0)) := congrArg (M⁻¹ *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (Ne.isUnit hdet), Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    have h2 : D⁻¹ • v = D⁻¹ • (D • (M⁻¹ *ᵥ (fun i : Fin 3 ↦ Bc i 0))) := congrArg (D⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul] at h2
    intro i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using congrFun h2.symm i
  rw [Matrix.mul_assoc]
  have hC : (Cc * (M⁻¹ * Bc) + relaxedD.map Complex.ofRealHom) 0 0 = (M⁻¹ * Bc) 0 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Cc, relaxedC_eq,
      relaxedD_eq, Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe, Matrix.zero_apply,
      Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_mul, add_zero]
  rw [hC, hinv_col 0]
  simp only [v, Matrix.cons_val_zero, transferH, D, div_eq_inv_mul]

end TransferFunction

section FDIPolynomial

/-- Quadratic coefficient $\Gamma_2 = 4(\gamma - \mu\beta)$ of the frequency-domain polynomial
$P(x)$ (`\eqref{eq:gamma_coeffs}`). -/
def gamma2 (μ β γ : ℝ) : ℝ := 4 * (γ - μ * β)

/-- Definitional unfolding of `gamma2`. -/
theorem gamma2_def (μ β γ : ℝ) : gamma2 μ β γ = 4 * (γ - μ * β) := rfl

/-- Linear coefficient $\Gamma_1 = 2\lambda\gamma(\alpha+\gamma) - 2(1+\beta)(\alpha+2\gamma) +
2\mu(1+\beta)^2$ of the frequency-domain polynomial $P(x)$ (`\eqref{eq:gamma_coeffs}`). -/
def gamma1 (μ lam α β γ : ℝ) : ℝ :=
  2 * lam * γ * (α + γ) - 2 * (1 + β) * (α + 2 * γ) + 2 * μ * (1 + β) ^ 2

/-- Definitional unfolding of `gamma1`. -/
theorem gamma1_def (μ lam α β γ : ℝ) :
    gamma1 μ lam α β γ =
      2 * lam * γ * (α + γ) - 2 * (1 + β) * (α + 2 * γ) + 2 * μ * (1 + β) ^ 2 := rfl

/-- Constant coefficient $\Gamma_0 = -\lambda(\alpha^2 + 2\alpha\gamma + 2\gamma^2) +
2\alpha(1+\beta) + 4\gamma\beta - 2\mu(1+\beta^2)$ of the frequency-domain polynomial $P(x)$
(`\eqref{eq:gamma_coeffs}`). -/
def gamma0 (μ lam α β γ : ℝ) : ℝ :=
  -lam * (α ^ 2 + 2 * α * γ + 2 * γ ^ 2) + 2 * α * (1 + β) + 4 * γ * β - 2 * μ * (1 + β ^ 2)

/-- Definitional unfolding of `gamma0`. -/
theorem gamma0_def (μ lam α β γ : ℝ) :
    gamma0 μ lam α β γ =
      -lam * (α ^ 2 + 2 * α * γ + 2 * γ ^ 2) + 2 * α * (1 + β) + 4 * γ * β -
        2 * μ * (1 + β ^ 2) := rfl

/-- Scalar frequency-domain quadratic polynomial $P(x) = \Gamma_2 x^2 + \Gamma_1 x + \Gamma_0$ for
$x = \cos\omega \in [-1, 1]$ (`\eqref{eq:polynomial_P_x}`). -/
def fdiPoly (μ lam α β γ x : ℝ) : ℝ :=
  gamma2 μ β γ * x ^ 2 + gamma1 μ lam α β γ * x + gamma0 μ lam α β γ

/-- Definitional unfolding of `fdiPoly`. -/
theorem fdiPoly_def (μ lam α β γ x : ℝ) :
    fdiPoly μ lam α β γ x =
      gamma2 μ β γ * x ^ 2 + gamma1 μ lam α β γ * x + gamma0 μ lam α β γ := rfl

private lemma cleared_fdi_complex_identity {α β γ δ μ lam : ℝ} (hγ : γ ≠ 0) {z : ℂ}
    (hz0 : z ≠ 0) :
    let B1 : ℂ := (sysB1 α γ : ℂ)
    let A11 : ℂ := (sysA11 α β γ δ : ℂ)
    let A12 : ℂ := (sysA12 β δ : ℂ)
    let N1 : ℂ := B1 * z - 1
    let N2 : ℂ := B1 * z⁻¹ - 1
    let D1 : ℂ := z ^ 2 - A11 * z - A12
    let D2 : ℂ := z⁻¹ ^ 2 - A11 * z⁻¹ - A12
    let xc : ℂ := (z + z⁻¹) / 2
    (relaxedR1 μ lam γ δ : ℂ) * (N1 * N2) +
        (relaxedR2 μ γ δ : ℂ) * (N1 * D2 + N2 * D1) -
        (μ : ℂ) * (D1 * D2) =
      (gamma2 μ β γ : ℂ) * xc ^ 2 + (gamma1 μ lam α β γ : ℂ) * xc +
        (gamma0 μ lam α β γ : ℂ) := by
  dsimp only [sysB1, sysA11, sysA12, gamma2, gamma1, gamma0]
  rw [relaxedR1_eq, relaxedR2_eq]
  push_cast
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [inv_eq_one_div]
  field_simp [hγc, hz0]
  ring

private lemma lmiSupplyMat_relaxed_entry (μ lam γ δ : ℝ) (a b : Fin 3 ⊕ Fin 1) :
    lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ) a b =
      match a, b with
      | Sum.inl 0, Sum.inl 0 => relaxedR1 μ lam γ δ
      | Sum.inl 0, Sum.inr 0 => relaxedR2 μ γ δ
      | Sum.inr 0, Sum.inl 0 => relaxedR2 μ γ δ
      | Sum.inr 0, Sum.inr 0 => -μ
      | _, _ => 0 := by
  rw [lmiSupplyMat_def]
  dsimp only
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    relaxedC_eq, relaxedD_eq, relaxedQCMult_eq]
  revert a b
  refine Sum.forall.mpr ⟨fun i ↦ Sum.forall.mpr ⟨?_, ?_⟩, fun i ↦ Sum.forall.mpr ⟨?_, ?_⟩⟩
  · revert i
    refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
      (fin3_forall ?_ ?_ ?_) <;> simp [Matrix.fromBlocks]
  · revert i
    refine fin3_forall (Fin.forall_fin_one.mpr ?_) (Fin.forall_fin_one.mpr ?_)
      (Fin.forall_fin_one.mpr ?_) <;> simp [Matrix.fromBlocks]
  · revert i
    refine Fin.forall_fin_one.mpr (fin3_forall ?_ ?_ ?_) <;> simp [Matrix.fromBlocks]
  · revert i
    refine Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr ?_)
    simp [Matrix.fromBlocks]

private lemma discreteKYPFreqMat_re_eq (α β γ δ μ lam ω : ℝ)
    (hdet : (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (relaxedA α β γ δ).map Complex.ofRealHom).det ≠ 0) :
    let H := transferH α β γ δ (Complex.exp (Complex.I * ω))
    ((Matrix.discreteKYPFreqMat (relaxedA α β γ δ) (relaxedB α γ)
      (lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)) ω) 0 0).re =
      relaxedR1 μ lam γ δ * Complex.normSq H + 2 * relaxedR2 μ γ δ * H.re - μ := by
  dsimp only
  set z : ℂ := Complex.exp (Complex.I * ω)
  set Ac : Matrix (Fin 3) (Fin 3) ℂ := (relaxedA α β γ δ).map Complex.ofRealHom
  set Bc : Matrix (Fin 3) (Fin 1) ℂ := (relaxedB α γ).map Complex.ofRealHom
  set Cc : Matrix (Fin 1) (Fin 3) ℂ := relaxedC.map Complex.ofRealHom
  set Dc : Matrix (Fin 1) (Fin 1) ℂ := relaxedD.map Complex.ofRealHom
  set X : Matrix (Fin 3) (Fin 1) ℂ := (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Ac)⁻¹ * Bc
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hden : z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ) ≠ 0 := fun h0 ↦
    hdet (by rw [det_z_sub_relaxedA]; exact mul_eq_zero.mpr (Or.inr h0))
  have hH : (Cc * X + Dc) 0 0 = transferH α β γ δ z := by
    simpa [Cc, X, Dc, Ac, Bc, Matrix.mul_assoc] using lemma6_transfer_function α β γ δ hz0 hden
  have hX0 : X 0 0 = transferH α β γ δ z := by
    have h1 : (Cc * X + Dc) 0 0 = X 0 0 := by
      simp [Cc, Dc, relaxedC_eq, relaxedD_eq, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_three]
    rw [← h1]
    exact hH
  rw [Matrix.discreteKYPFreqMat_def]
  dsimp only
  set Pic : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
    lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)
  have hPi_entry : ∀ a b : Fin 3 ⊕ Fin 1,
      (Pic.map Complex.ofRealHom) a b =
        match a, b with
        | Sum.inl 0, Sum.inl 0 => (relaxedR1 μ lam γ δ : ℂ)
        | Sum.inl 0, Sum.inr 0 => (relaxedR2 μ γ δ : ℂ)
        | Sum.inr 0, Sum.inl 0 => (relaxedR2 μ γ δ : ℂ)
        | Sum.inr 0, Sum.inr 0 => (-μ : ℂ)
        | _, _ => 0 := by
    intro a b
    simp only [Pic, Matrix.map_apply, lmiSupplyMat_relaxed_entry, Complex.ofRealHom_eq_coe]
    revert a b
    refine Sum.forall.mpr ⟨fun i ↦ Sum.forall.mpr ⟨?_, ?_⟩, fun i ↦ Sum.forall.mpr ⟨?_, ?_⟩⟩
    · revert i
      refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
        (fin3_forall ?_ ?_ ?_) <;> simp
    · revert i
      refine fin3_forall (Fin.forall_fin_one.mpr ?_) (Fin.forall_fin_one.mpr ?_)
        (Fin.forall_fin_one.mpr ?_) <;> simp
    · revert i
      refine Fin.forall_fin_one.mpr (fin3_forall ?_ ?_ ?_) <;> simp
    · revert i
      refine Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr ?_)
      simp
  have hGmul :
      ((Matrix.fromRows X (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ * Pic.map Complex.ofRealHom *
        Matrix.fromRows X (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 =
        star (X 0 0) * (relaxedR1 μ lam γ δ : ℂ) * X 0 0 +
          star (X 0 0) * (relaxedR2 μ γ δ : ℂ) +
          (relaxedR2 μ γ δ : ℂ) * X 0 0 - (μ : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.one_apply_eq, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, hPi_entry, star_one, one_mul, mul_zero, zero_mul, add_zero]
    ring
  change (((Matrix.fromRows X (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ * Pic.map Complex.ofRealHom *
      Matrix.fromRows X (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re = _
  rw [hGmul, hX0]
  set H : ℂ := transferH α β γ δ z
  have hnsq : (star H * H).re = Complex.normSq H := by
    change ((starRingEnd ℂ) H * H).re = Complex.normSq H
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hstar_mul : star H * (relaxedR1 μ lam γ δ : ℂ) * H =
      (relaxedR1 μ lam γ δ : ℂ) * (star H * H) := by ring
  have hstar_r2 : (star H * (relaxedR2 μ γ δ : ℂ)).re = relaxedR2 μ γ δ * H.re := by
    rw [mul_comm, Complex.re_ofReal_mul]; simp [Complex.conj_re]
  rw [hstar_mul]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hnsq,
    hstar_r2]
  ring

private lemma fdi_freq_posDef_iff_fdiPoly_neg {α β γ δ μ lam : ℝ} (hγ : γ ≠ 0)
    (hdet : ∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (relaxedA α β γ δ).map Complex.ofRealHom).det ≠ 0) :
    (∀ ω : ℝ, (-(Matrix.discreteKYPFreqMat (relaxedA α β γ δ) (relaxedB α γ)
      (lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)) ω)).PosDef) ↔
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 → fdiPoly μ lam α β γ x < 0 := by
  set Ac := relaxedA α β γ δ
  set Bc := relaxedB α γ
  set Pic := lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)
  have hPi : Pic.IsSymm := isSymm_lmiSupplyMat relaxedC relaxedD (isSymm_relaxedQCMult μ lam γ δ)
  have hω_iff : ∀ ω : ℝ,
      (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)).PosDef ↔
        fdiPoly μ lam α β γ (Real.cos ω) < 0 := by
    intro ω
    have hHerm : (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)).IsHermitian :=
      (Matrix.isHermitian_discreteKYPFreqMat hPi ω).neg
    have hposDef_re :
        (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)).PosDef ↔
          0 < (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω) 0 0).re := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun hre ↦ ⟨hHerm, fun v hv ↦ ?_⟩⟩
      · have hne : (![(1 : ℂ)] : Fin 1 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
        have hlt := hquad hne
        have hdot : dotProduct (star (![(1 : ℂ)] : Fin 1 → ℂ))
            ((-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)) *ᵥ ![1]) =
            (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω) 0 0) := by
          simp [dotProduct, Matrix.mulVec]
        rw [hdot] at hlt
        exact (Complex.pos_iff.mp hlt).1
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
        set a00 : ℂ := (-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)) 0 0
        have him : a00.im = 0 :=
          Complex.conj_eq_iff_im.mp (congrFun (congrFun hHerm.eq 0) 0)
        have ha00 : a00 = (a00.re : ℂ) := Complex.ext rfl him
        have hdot : dotProduct (star v) ((-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)) *ᵥ v) =
            ((Complex.normSq (v 0) * a00.re : ℝ) : ℂ) := by
          have hs : dotProduct (star v) ((-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)) *ᵥ v) =
              star (v 0) * (a00 * v 0) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, a00]
          have h1 : dotProduct (star v) ((-(Matrix.discreteKYPFreqMat Ac Bc Pic ω)) *ᵥ v) =
              (star (v 0) * v 0) * a00 := by rw [hs]; ring
          rw [h1, ha00]
          change ((starRingEnd ℂ) (v 0) * v 0) * (a00.re : ℂ) = _
          rw [mul_comm ((starRingEnd ℂ) (v 0)) (v 0), Complex.mul_conj]
          push_cast; rfl
        rw [hdot, Complex.pos_iff]
        exact ⟨mul_pos (Complex.normSq_pos.mpr hv0) hre, rfl⟩
    rw [hposDef_re]
    simp only [Complex.neg_re, neg_pos]
    rw [discreteKYPFreqMat_re_eq α β γ δ μ lam ω (hdet ω)]
    set z : ℂ := Complex.exp (Complex.I * ω)
    set N : ℂ := (sysB1 α γ : ℂ) * z - 1
    set D : ℂ := z ^ 2 - (sysA11 α β γ δ : ℂ) * z - (sysA12 β δ : ℂ)
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hden : D ≠ 0 := fun h0 ↦
      hdet ω (by rw [det_z_sub_relaxedA]; exact mul_eq_zero.mpr (Or.inr h0))
    have hD_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hden
    have hstar_z : star z = z⁻¹ := by
      rw [eq_comm]
      apply inv_eq_of_mul_eq_one_right
      have hz1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [z]
      change z * (starRingEnd ℂ) z = 1
      rw [Complex.mul_conj, hz1, Complex.ofReal_one]
    have hstar_N : star N = (sysB1 α γ : ℂ) * z⁻¹ - 1 := by simp [N, hstar_z]
    have hstar_D : star D = z⁻¹ ^ 2 - (sysA11 α β γ δ : ℂ) * z⁻¹ - (sysA12 β δ : ℂ) := by
      simp [D, hstar_z]
    have hxc : (z + z⁻¹) / 2 = (Real.cos ω : ℂ) := by
      have hre_z : z.re = Real.cos ω := by simp [z, mul_comm Complex.I]
      have hadd : z + star z = (2 * z.re : ℝ) := by
        change z + (starRingEnd ℂ) z = ↑(2 * z.re)
        rw [Complex.add_conj]
      rw [← hstar_z, hadd, hre_z]; push_cast; ring
    have halg_re :
        Complex.normSq D *
            (relaxedR1 μ lam γ δ * Complex.normSq (N / D) +
              2 * relaxedR2 μ γ δ * (N / D).re - μ) =
          fdiPoly μ lam α β γ (Real.cos ω) := by
      have hH_nsq : Complex.normSq D * Complex.normSq (N / D) = Complex.normSq N := by
        rw [map_div₀]; field_simp [hD_pos.ne']
      have hH_re : Complex.normSq D * (N / D).re = (N * star D).re := by
        have hdiv_eq : N / D = ((Complex.normSq D : ℂ)⁻¹) * (N * star D) := by
          rw [div_eq_mul_inv, Complex.inv_def]; push_cast
          change N * ((starRingEnd ℂ) D * (↑(Complex.normSq D))⁻¹) =
            (↑(Complex.normSq D))⁻¹ * (N * (starRingEnd ℂ) D)
          ring
        rw [hdiv_eq, ← Complex.ofReal_inv]
        simp only [Complex.re_ofReal_mul]
        field_simp [hD_pos.ne']
      have hLHS :
          Complex.normSq D *
              (relaxedR1 μ lam γ δ * Complex.normSq (N / D) +
                2 * relaxedR2 μ γ δ * (N / D).re - μ) =
            ((relaxedR1 μ lam γ δ : ℂ) * (N * star N) +
              (relaxedR2 μ γ δ : ℂ) * (N * star D + star N * D) -
              (μ : ℂ) * (D * star D)).re := by
        have hNN : (N * star N).re = Complex.normSq N := by
          change (N * (starRingEnd ℂ) N).re = Complex.normSq N
          rw [Complex.mul_conj, Complex.ofReal_re]
        have hDD : (D * star D).re = Complex.normSq D := by
          change (D * (starRingEnd ℂ) D).re = Complex.normSq D
          rw [Complex.mul_conj, Complex.ofReal_re]
        have hND : (N * star D + star N * D).re = 2 * (N * star D).re := by
          have hconj : star N * D = star (N * star D) := by simp
          rw [hconj, Complex.add_re]
          change (N * star D).re + ((starRingEnd ℂ) (N * star D)).re = 2 * (N * star D).re
          rw [Complex.conj_re]; ring
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, hNN, hDD, hND]
        linear_combination relaxedR1 μ lam γ δ * hH_nsq + 2 * relaxedR2 μ γ δ * hH_re
      rw [hLHS, hstar_N, hstar_D, cleared_fdi_complex_identity hγ hz0, hxc]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re, fdiPoly]
    have hTD : transferH α β γ δ z = N / D := rfl
    rw [hTD]
    constructor
    · intro hneg; rw [← halg_re]; exact mul_neg_of_pos_of_neg hD_pos hneg
    · intro hneg; rw [← halg_re] at hneg
      exact (mul_neg_iff.mp hneg).resolve_right (fun ⟨h1, _⟩ ↦ not_lt.mpr h1.le hD_pos) |>.2
  constructor
  · intro hω x hx1 hx2; rw [← Real.cos_arccos hx1 hx2]; exact (hω_iff _).mp (hω _)
  · intro hx ω; exact (hω_iff ω).mpr (hx _ (Real.neg_one_le_cos ω) (Real.cos_le_one ω))

private lemma rayleigh_fin3_minEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (z : Fin 3 → ℝ) :
    minEig P hP * (∑ i : Fin 3, z i ^ 2) ≤ dotProduct z (P *ᵥ z) := by
  have h1 := minEig_mul_norm_sq_le_lyapVal P hP
    (fun i : Fin 3 ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ z i)))
  rw [lyapVal_def] at h1
  have hsum1 :
      (∑ i : Fin 3, ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ z i) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) =
        ∑ i : Fin 3, z i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hinner1 :
      (∑ i : Fin 3, ∑ j : Fin 3, P i j *
          ⟪(WithLp.toLp 2 (fun _ : Fin 1 ↦ z i) : EuclideanSpace ℝ (Fin 1)),
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ z j) : EuclideanSpace ℝ (Fin 1))⟫) =
        dotProduct z (P *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rwa [hsum1, hinner1] at h1

private lemma strict_discreteKYP_generic
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
    (PiMat : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ) (hPi : PiMat.IsSymm)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hB22 : 1 ≤ (Bᵀ * B) 0 0)
    (hLMI : ∀ w : Fin 3 ⊕ Fin 1 → ℝ,
      dotProduct w ((PiMat + Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P)
        (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)) *ᵥ w) ≤ 0) :
    ∃ P' : Matrix (Fin 3) (Fin 3) ℝ, P'.PosDef ∧
      (-(Matrix.discreteKYPMatrix A B PiMat P')).PosDef := by
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.1
  let c : ℝ := (1 - ρ ^ 2) * minEig P hP
  have hc_pos : 0 < c := mul_pos (by nlinarith) (pos_minEig P hP)
  let M11 : Matrix (Fin 3) (Fin 3) ℝ := Aᵀ * A - 1
  let M12 : Matrix (Fin 3) (Fin 1) ℝ := Aᵀ * B
  let B11 : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |M11 i j|
  let B12 : ℝ := ∑ i : Fin 3, |M12 i 0|
  have hB11_nn : 0 ≤ B11 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB12_nn : 0 ≤ B12 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let denom : ℝ := 1 + 2 / minEig P hP + 2 * B11 / c + 4 * B12 ^ 2 / c
  have hdenom_gt1 : 1 < denom := by
    have : 0 < 2 / minEig P hP := div_pos zero_lt_two (pos_minEig P hP)
    have : 0 ≤ 2 * B11 / c := by positivity
    have : 0 ≤ 4 * B12 ^ 2 / c := by positivity
    dsimp only [denom]; linarith
  let eps : ℝ := 1 / denom
  have heps_pos : 0 < eps := div_pos zero_lt_one (by linarith)
  have heps_minEig : eps < minEig P hP := by
    rw [show eps = 1 / denom from rfl, div_lt_iff₀ (by linarith)]
    have h1 : 2 / minEig P hP < denom := by
      have : 0 ≤ 2 * B11 / c + 4 * B12 ^ 2 / c := by positivity
      dsimp only [denom]; linarith
    have h2 : 2 = (2 / minEig P hP) * minEig P hP := by field_simp [(pos_minEig P hP).ne']
    nlinarith [pos_minEig P hP]
  have heps_B11 : eps * B11 ≤ c / 2 := by
    rw [show eps = 1 / denom from rfl, one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    have h1 : 2 * B11 / c ≤ denom := by
      have : 0 < 2 / minEig P hP := div_pos zero_lt_two (pos_minEig P hP)
      have : 0 ≤ 4 * B12 ^ 2 / c := by positivity
      dsimp only [denom]; linarith
    have h2 : 2 * B11 = (2 * B11 / c) * c := by field_simp [hc_pos.ne']
    nlinarith
  have heps_B12 : eps * B12 ^ 2 ≤ c / 4 := by
    rw [show eps = 1 / denom from rfl, one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    have h1 : 4 * B12 ^ 2 / c ≤ denom := by
      have : 0 < 2 / minEig P hP := div_pos zero_lt_two (pos_minEig P hP)
      have : 0 ≤ 2 * B11 / c := by positivity
      dsimp only [denom]; linarith
    have h2 : 4 * B12 ^ 2 = (4 * B12 ^ 2 / c) * c := by field_simp [hc_pos.ne']
    nlinarith
  let P' : Matrix (Fin 3) (Fin 3) ℝ := P - eps • 1
  have hP'_symm : P'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      hP_symm.eq]
  have hP'_posDef : P'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hP'_symm, fun v hv ↦ ?_⟩
    simp only [star_trivial]
    have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ?_
      have hne : ∃ i : Fin 3, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i0, hi0⟩ := hne
      exact ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
    have hray := rayleigh_fin3_minEig P hP v
    have hdot1 : dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = ∑ i : Fin 3, v i ^ 2 := by
      simp [dotProduct, sq]
    rw [show P' = P - eps • 1 from rfl, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hdot1]
    nlinarith
  refine ⟨P', hP'_posDef, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hKYP_symm : (-(Matrix.discreteKYPMatrix A B PiMat P')).IsSymm :=
    (Matrix.isSymm_discreteKYPMatrix hPi hP'_symm).neg
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hKYP_symm, fun w hw ↦ ?_⟩
  simp only [star_trivial]
  let w1 : Fin 3 → ℝ := fun i ↦ w (Sum.inl i)
  let u : ℝ := w (Sum.inr 0)
  let s1 : ℝ := ∑ i : Fin 3, w1 i ^ 2
  have hw_decomp :
      dotProduct w (Matrix.discreteKYPMatrix A B PiMat P' *ᵥ w) =
        dotProduct w ((PiMat + Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P)
          (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)) *ᵥ w) -
          ((1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1) +
            eps * (dotProduct w1 (M11 *ᵥ w1) + 2 * u * dotProduct w1 (M12 *ᵥ ![1]) +
              u ^ 2 * ((Bᵀ * B) 0 0))) := by
    have hsymm_12 :
        (∑ i : Fin 3, w1 i * ((Aᵀ * B) i 0 * u)) = u * dotProduct w1 (M12 *ᵥ ![1]) := by
      simp only [M12, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_one,
        Matrix.cons_val_zero, mul_one]; ring
    have hsymm_21 :
        (u * ∑ j : Fin 3, (Bᵀ * A) 0 j * w1 j) = u * dotProduct w1 (M12 *ᵥ ![1]) := by
      simp only [M12, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one]; ring
    have hsplit_lhs :
        dotProduct w (Matrix.discreteKYPMatrix A B PiMat P' *ᵥ w) =
          dotProduct w (PiMat *ᵥ w) + dotProduct w1 ((Aᵀ * P' * A - P') *ᵥ w1) +
            (∑ i : Fin 3, w1 i * ((Aᵀ * P' * B) i 0 * u)) +
            (u * ∑ j : Fin 3, (Bᵀ * P' * A) 0 j * w1 j) +
            u ^ 2 * ((Bᵀ * P' * B) 0 0) := by
      rw [Matrix.discreteKYPMatrix_def, Matrix.add_mulVec, dotProduct_add]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, w1, u]; ring
    have hsplit_rhs :
        dotProduct w ((PiMat + Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P)
          (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)) *ᵥ w) =
          dotProduct w (PiMat *ᵥ w) + dotProduct w1 ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ w1) +
            (∑ i : Fin 3, w1 i * ((Aᵀ * P * B) i 0 * u)) +
            (u * ∑ j : Fin 3, (Bᵀ * P * A) 0 j * w1 j) +
            u ^ 2 * ((Bᵀ * P * B) 0 0) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, w1, u]; ring
    have h11_diff :
        dotProduct w1 ((Aᵀ * P' * A - P') *ᵥ w1) =
          dotProduct w1 ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ w1) -
            ((1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1) + eps * dotProduct w1 (M11 *ᵥ w1)) := by
      simp only [P', M11, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]; ring
    have h12_mat : Aᵀ * P' * B = Aᵀ * P * B - eps • (Aᵀ * B) := by
      simp only [P', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    have h12_diff :
        (∑ i : Fin 3, w1 i * ((Aᵀ * P' * B) i 0 * u)) =
          (∑ i : Fin 3, w1 i * ((Aᵀ * P * B) i 0 * u)) -
            eps * (u * dotProduct w1 (M12 *ᵥ ![1])) := by
      rw [← hsymm_12, h12_mat]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h21_mat : Bᵀ * P' * A = Bᵀ * P * A - eps • (Bᵀ * A) := by
      simp only [P', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    have h21_diff :
        (u * ∑ j : Fin 3, (Bᵀ * P' * A) 0 j * w1 j) =
          (u * ∑ j : Fin 3, (Bᵀ * P * A) 0 j * w1 j) -
            eps * (u * dotProduct w1 (M12 *ᵥ ![1])) := by
      rw [← hsymm_21, h21_mat]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h22_diff :
        ((Bᵀ * P' * B) 0 0) = ((Bᵀ * P * B) 0 0) - eps * ((Bᵀ * B) 0 0) := by
      rw [show Bᵀ * P' * B = Bᵀ * P * B - eps • (Bᵀ * B) by
        simp only [P', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]]
      rfl
    rw [hsplit_lhs, hsplit_rhs, h11_diff, h12_diff, h21_diff, h22_diff]; ring
  have hP_ray : minEig P hP * s1 ≤ dotProduct w1 (P *ᵥ w1) := rayleigh_fin3_minEig P hP w1
  have hwi_sq_le : ∀ i : Fin 3, |w1 i| ^ 2 ≤ s1 := fun i ↦ by
    simpa [sq_abs] using Finset.single_le_sum (f := fun k : Fin 3 ↦ w1 k ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hM11_bound : |dotProduct w1 (M11 *ᵥ w1)| ≤ B11 * s1 := by
    have htri : |dotProduct w1 (M11 *ᵥ w1)| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, |M11 i j| * (|w1 i| * |w1 j|) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]; exact le_of_eq (by ring)
    have hsq_le : ∀ i j : Fin 3, |w1 i| * |w1 j| ≤ s1 := fun i j ↦ by
      have hi := hwi_sq_le i; have hj := hwi_sq_le j
      nlinarith [abs_nonneg (w1 i), abs_nonneg (w1 j), sq_nonneg (|w1 i| - |w1 j|)]
    calc |dotProduct w1 (M11 *ᵥ w1)|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M11 i j| * (|w1 i| * |w1 j|) := htri
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M11 i j| * s1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hsq_le i j) (abs_nonneg _)
      _ = B11 * s1 := by simp only [B11, Finset.sum_mul]
  have hM12_bound : |dotProduct w1 (M12 *ᵥ ![1])| ≤ B12 * Real.sqrt s1 := by
    have htri : |dotProduct w1 (M12 *ᵥ ![1])| ≤ ∑ i : Fin 3, |M12 i 0| * |w1 i| := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, mul_comm]
    calc |dotProduct w1 (M12 *ᵥ ![1])|
        ≤ ∑ i : Fin 3, |M12 i 0| * |w1 i| := htri
      _ ≤ ∑ i : Fin 3, |M12 i 0| * Real.sqrt s1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hwi_sq_le i)) (abs_nonneg _)
      _ = B12 * Real.sqrt s1 := by simp only [B12, Finset.sum_mul]
  have hLMI_w :
      dotProduct w ((PiMat + Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P)
        (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)) *ᵥ w) ≤ 0 := hLMI w
  have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross_eps : 2 * eps * |u| * (B12 * Real.sqrt s1) ≤
      (c / 4) * s1 + eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (c / 4) * Real.sqrt s1 - (2 * eps * B12 / Real.sqrt c) * |u|) ^ 2 :=
      sq_nonneg _
    have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hsc4 : Real.sqrt (c / 4) ^ 2 = c / 4 := Real.sq_sqrt (by positivity)
    have hprod_sqrt : Real.sqrt (c / 4) * (2 * eps * B12 / Real.sqrt c) = eps * B12 := by
      have hc4 : Real.sqrt (c / 4) = Real.sqrt c / 2 := by
        rw [Real.sqrt_div hc_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hc4]; field_simp [(Real.sqrt_pos.mpr hc_pos).ne']
    have hexp :
        (Real.sqrt (c / 4) * Real.sqrt s1 - (2 * eps * B12 / Real.sqrt c) * |u|) ^ 2 =
          (c / 4) * s1 - 2 * eps * |u| * (B12 * Real.sqrt s1) +
            eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2 := by
      calc (Real.sqrt (c / 4) * Real.sqrt s1 - (2 * eps * B12 / Real.sqrt c) * |u|) ^ 2
          = Real.sqrt (c / 4) ^ 2 * Real.sqrt s1 ^ 2 -
              2 * |u| * (Real.sqrt (c / 4) * (2 * eps * B12 / Real.sqrt c) * Real.sqrt s1) +
              (4 * eps ^ 2 * B12 ^ 2 / Real.sqrt c ^ 2) * |u| ^ 2 := by ring
        _ = (c / 4) * s1 - 2 * eps * |u| * (B12 * Real.sqrt s1) +
              eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2 := by
            rw [hsc4, Real.sq_sqrt hs1_nn, hprod_sqrt, hsc, sq_abs]; ring
    linarith
  have heps_quad : eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2 ≤ eps * u ^ 2 := by
    have hle1 : eps * (4 * B12 ^ 2 / c) ≤ 1 := by
      rw [show eps * (4 * B12 ^ 2 / c) = (4 * (eps * B12 ^ 2)) / c by ring, div_le_one hc_pos]
      linarith
    calc eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2
        = (eps * (4 * B12 ^ 2 / c)) * (eps * u ^ 2) := by ring
      _ ≤ 1 * (eps * u ^ 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = eps * u ^ 2 := one_mul _
  have hpert_pos :
      0 < (1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1) +
        eps * (dotProduct w1 (M11 *ᵥ w1) + 2 * u * dotProduct w1 (M12 *ᵥ ![1]) +
          u ^ 2 * ((Bᵀ * B) 0 0)) := by
    have h1 : c * s1 ≤ (1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1) := by
      have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
      change (1 - ρ ^ 2) * minEig P hP * s1 ≤ (1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hP_ray h1m.le
    have h2 : -(B11 * s1) ≤ dotProduct w1 (M11 *ᵥ w1) := (abs_le.mp hM11_bound).1
    have h3 : -(|u| * (B12 * Real.sqrt s1)) ≤ u * dotProduct w1 (M12 *ᵥ ![1]) := by
      have habs : |u * dotProduct w1 (M12 *ᵥ ![1])| ≤ |u| * (B12 * Real.sqrt s1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hM12_bound (abs_nonneg u)
      exact (abs_le.mp habs).1
    have h4 : u ^ 2 ≤ u ^ 2 * ((Bᵀ * B) 0 0) := le_mul_of_one_le_right (sq_nonneg u) hB22
    have h2e : -(eps * B11 * s1) ≤ eps * dotProduct w1 (M11 *ᵥ w1) := by
      have := mul_le_mul_of_nonneg_left h2 heps_pos.le; linarith
    have h3e : -(eps * |u| * (B12 * Real.sqrt s1)) ≤ eps * (u * dotProduct w1 (M12 *ᵥ ![1])) := by
      have := mul_le_mul_of_nonneg_left h3 heps_pos.le; linarith
    have h4e : eps * u ^ 2 ≤ eps * (u ^ 2 * ((Bᵀ * B) 0 0)) :=
      mul_le_mul_of_nonneg_left h4 heps_pos.le
    by_cases hs0 : s1 = 0
    · have hw1_zero : ∀ i : Fin 3, w1 i = 0 := fun i ↦ by
        have hi := hwi_sq_le i; rw [sq_abs, hs0] at hi
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      have hu_ne : u ≠ 0 := fun hu0 ↦ hw (by
        ext x; rcases x with i | j; · exact hw1_zero i
        · fin_cases j; exact hu0)
      have h0P : dotProduct w1 (P *ᵥ w1) = 0 := by simp [dotProduct, hw1_zero]
      have h01 : dotProduct w1 (M11 *ᵥ w1) = 0 := by simp [dotProduct, hw1_zero]
      have h02 : dotProduct w1 (M12 *ᵥ ![1]) = 0 := by simp [dotProduct, hw1_zero]
      simp only [h0P, h01, h02, mul_zero, zero_add, add_zero]
      exact lt_of_lt_of_le (mul_pos heps_pos (sq_pos_of_ne_zero hu_ne)) h4e
    · have hs_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs0)
      have hterm1 : 0 < (3 / 4 * c - eps * B11) * s1 := mul_pos (by linarith) hs_pos
      have hterm2 : 0 ≤ eps * u ^ 2 - eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2 :=
        sub_nonneg.mpr heps_quad
      have hsum_pos : 0 < (3 / 4 * c - eps * B11) * s1 +
          (eps * u ^ 2 - eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2) :=
        add_pos_of_pos_of_nonneg hterm1 hterm2
      have hmid : (3 / 4 * c - eps * B11) * s1 +
            (eps * u ^ 2 - eps ^ 2 * (4 * B12 ^ 2 / c) * u ^ 2) ≤
          c * s1 - eps * B11 * s1 - 2 * eps * |u| * (B12 * Real.sqrt s1) + eps * u ^ 2 := by
        linarith [hcross_eps]
      have htop : c * s1 - eps * B11 * s1 - 2 * eps * |u| * (B12 * Real.sqrt s1) + eps * u ^ 2 ≤
          (1 - ρ ^ 2) * dotProduct w1 (P *ᵥ w1) +
            eps * (dotProduct w1 (M11 *ᵥ w1) + 2 * u * dotProduct w1 (M12 *ᵥ ![1]) +
              u ^ 2 * ((Bᵀ * B) 0 0)) := by
        have hsum3 := add_le_add (add_le_add h1 h2e)
          (add_le_add (mul_le_mul_of_nonneg_left h3e zero_le_two) h4e)
        linarith
      exact lt_of_lt_of_le hsum_pos (le_trans hmid htop)
  have hneg_w : w ⬝ᵥ ((-A.discreteKYPMatrix B PiMat P') *ᵥ w) =
      -(dotProduct w (Matrix.discreteKYPMatrix A B PiMat P' *ᵥ w)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hneg_w, neg_pos, hw_decomp]; linarith

/-- **Theorem 2 (FDI Polynomial Equivalence, `\label{thm:fdi_polynomial}`,
`\eqref{eq:polynomial_P_x}`, `\eqref{eq:gamma_coeffs}`)**: under $\mu, \lambda > 0$,
$\mu\lambda \le 1$, $\alpha, \gamma > 0$, and $\mathrm{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$,
there exist $\mathbf{P} \succ 0$ and $\rho \in (0, 1)$ solving the relaxed LMI (`\eqref{eq:LMI}`)
if and only if the quadratic polynomial $P(x) = \Gamma_2 x^2 + \Gamma_1 x + \Gamma_0 < 0$ holds
for all $x \in [-1, 1]$. -/
theorem theorem2_fdi_polynomial {α β γ δ μ lam : ℝ}
    (_hμ : 0 < μ) (_hlam : 0 < lam) (_hμlam : μ * lam ≤ 1)
    (_hα : 0 < α) (hγ : 0 < γ)
    (hkypc : SatisfiesRelaxedKYPC α β γ δ μ lam) :
    (∃ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ RelaxedLMIHolds α β γ δ μ lam P ρ) ↔
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 → fdiPoly μ lam α β γ x < 0 := by
  set Ac := relaxedA α β γ δ
  set Bc := relaxedB α γ
  set Pic := lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)
  have hPi : Pic.IsSymm := isSymm_lmiSupplyMat relaxedC relaxedD (isSymm_relaxedQCMult μ lam γ δ)
  have hPi11 : (Pic.toBlocks₁₁).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsymm : (Pic.toBlocks₁₁).IsSymm :=
      funext fun i ↦ funext fun j ↦ hPi.apply (Sum.inl i) (Sum.inl j)
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
    simp only [star_trivial]
    have hquad : dotProduct v (Pic.toBlocks₁₁ *ᵥ v) = relaxedR1 μ lam γ δ * (v 0) ^ 2 := by
      simp only [Pic, Matrix.toBlocks₁₁, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        lmiSupplyMat_relaxed_entry]
      change v 0 * (relaxedR1 μ lam γ δ * v 0 + 0 * v 1 + 0 * v 2) +
          v 1 * (0 * v 0 + 0 * v 1 + 0 * v 2) + v 2 * (0 * v 0 + 0 * v 1 + 0 * v 2) =
        relaxedR1 μ lam γ δ * v 0 ^ 2
      ring
    rw [hquad]
    exact mul_nonneg hkypc.2.2 (sq_nonneg _)
  have hkypc_gen : SatisfiesKYPC Ac Pic :=
    (satisfiesKYPC_iff Ac Pic).mpr ⟨hkypc.1, hkypc.2.1, hPi11⟩
  rw [← fdi_freq_posDef_iff_fdiPoly_neg hγ.ne' hkypc.1, coro1_kypc hPi hkypc_gen]
  refine ⟨fun ⟨P, hP, ρ, hρ0, hρ1, hLMI⟩ ↦ ?_, fun hStrict ↦ ?_⟩
  · have hB22 : 1 ≤ (Bcᵀ * Bc) 0 0 := by
      simp only [Bc, relaxedB_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three]
      nlinarith [sq_nonneg ((α + γ) / γ)]
    exact strict_discreteKYP_generic Ac Bc Pic hPi hP hρ0 hρ1 hB22
      fun w ↦ by simpa [decayLMI_def, Pic] using (relaxedLMIHolds_iff α β γ δ μ lam P ρ).mp hLMI w
  · obtain ⟨P, ρ, hP, hρ0, hρ1, hLMI⟩ := exists_rho_lt_one_of_strict_LMI α β γ δ μ lam hStrict
    exact ⟨P, hP, ρ, hρ0, hρ1, hLMI⟩

end FDIPolynomial

end Papers.arxiv_2606_07340
