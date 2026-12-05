module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07152.SymplecticStructure
public import Papers.arxiv_2605_07152.H2NormAndKrylov

/-!
# Physical Realizability, Parameterizations, and Symplectic Projection Preservation

This module formalizes the physical realizability (PR) algebraic identities, PR residuals,
structural defects, feedthrough invertibility, $(J_m, J_m)$-unitarity on the imaginary axis,
Hamiltonian-dissipative drift parameterization, and Lemma 3.1 (preservation of physical
realizability under symplectic Petrov–Galerkin projection) from Sections 2.2, 3.1, and 4 of Alfio
Borzì and Guofeng Zhang, *Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear
Quantum Systems* (`arXiv:2605.07152v1`).

## Main declarations

- **PR residuals & predicate**: `prResidual1`, `prResidual2`, `prResidual3`,
  `IsPhysicallyRealizable`, `isPhysicallyRealizable_iff_residuals`.
- **Structural diagnostics**: `sympDefect`, `leftInvDefect`, `prDefect1`, `prDefect2`,
  `prDefect3`, and their exact-arithmetic vanishing theorems.
- **Feedthrough & $(J_m, J_m)$-allpass properties**:
  `IsPhysicallyRealizable.isUnit_feedthrough`, `IsPhysicallyRealizable.feedthrough_ne_zero`,
  `IsPhysicallyRealizable.transpose_mul_sympJ_mul_feedthrough`,
  `IsPhysicallyRealizable.quantumTransfer_symp_allpass`.
- **PR parameterization & quadrature template**: `pr_first_iff_exists_symm`,
  `pr_second_of_feedthrough_one`, `prTemplate`, `isPhysicallyRealizable_prTemplate`.
- **Lemma 3.1 (PR preservation under symplectic projection)**:
  `IsPhysicallyRealizable.symplecticProject`, `prTemplate_symplecticProject`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2605_07152

/-! ### 1. Physical Realizability Identities, Residuals, and Structural Diagnostics -/

section PRDefinitions

variable {n m r : ℕ}

/-- First physical realizability residual
$\mathcal{R}_1(A, B) := A J_n + J_n A^\top + B J_m B^\top$ (canonical commutation preservation). -/
def prResidual1
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  A * sympJ n + sympJ n * Aᵀ + B * sympJ m * Bᵀ

/-- Definitional expansion of `prResidual1`. -/
theorem prResidual1_def
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    prResidual1 A B = A * sympJ n + sympJ n * Aᵀ + B * sympJ m * Bᵀ :=
  rfl

/-- Second physical realizability residual
$\mathcal{R}_2(B, C, D) := J_n C^\top + B J_m D^\top$ (quantum non-demolition / causality). -/
def prResidual2
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) :
    Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ :=
  sympJ n * Cᵀ + B * sympJ m * Dᵀ

/-- Definitional expansion of `prResidual2`. -/
theorem prResidual2_def
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) :
    prResidual2 B C D = sympJ n * Cᵀ + B * sympJ m * Dᵀ :=
  rfl

/-- Third physical realizability residual
$\mathcal{R}_3(D) := D J_m D^\top - J_m$ (bosonic field CCR preservation). -/
def prResidual3
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  D * sympJ m * Dᵀ - sympJ m

/-- Definitional expansion of `prResidual3`. -/
theorem prResidual3_def
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) :
    prResidual3 D = D * sympJ m * Dᵀ - sympJ m :=
  rfl

/-- A linear quantum system $(A, B, C, D)$ is **physically realizable** (PR) if and only if
$A J_n + J_n A^\top + B J_m B^\top = 0$, $J_n C^\top + B J_m D^\top = 0$, and
$D J_m D^\top = J_m$. -/
structure IsPhysicallyRealizable
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) : Prop where
  ccr : A * sympJ n + sympJ n * Aᵀ + B * sympJ m * Bᵀ = 0
  nondemolition : sympJ n * Cᵀ + B * sympJ m * Dᵀ = 0
  feedthrough : D * sympJ m * Dᵀ = sympJ m

/-- Equivalence between `IsPhysicallyRealizable A B C D` and the vanishing of all three PR
residuals $\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3$. -/
theorem isPhysicallyRealizable_iff_residuals
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ} :
    IsPhysicallyRealizable A B C D ↔
      prResidual1 A B = 0 ∧ prResidual2 B C D = 0 ∧ prResidual3 D = 0 := by
  constructor
  · intro h
    exact ⟨h.ccr, h.nondemolition, sub_eq_zero.mpr h.feedthrough⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, sub_eq_zero.mp h3⟩

open scoped Matrix.Norms.Frobenius in
/-- Symplecticity structural defect $\Delta_{\mathrm{symp}} := \|V^\top J_n V - J_r\|_F$. -/
noncomputable def sympDefect
    (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) : ℝ :=
  ‖Vᵀ * sympJ n * V - sympJ r‖

open scoped Matrix.Norms.Frobenius in
/-- Left-inverse structural defect $\Delta_{\mathrm{left}} := \|U V - I_{2r}\|_F$ for
$U = \mathrm{sympTestBasis}\ V$. -/
noncomputable def leftInvDefect
    (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) : ℝ :=
  ‖sympTestBasis V * V - 1‖

open scoped Matrix.Norms.Frobenius in
/-- First PR residual Frobenius defect $\Delta_{\mathrm{PR},1} := \|\mathcal{R}_1(A_r, B_r)\|_F$. -/
noncomputable def prDefect1
    (A_r : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ)
    (B_r : Matrix (Fin r × Fin 2) (Fin m × Fin 2) ℝ) : ℝ :=
  ‖prResidual1 A_r B_r‖

open scoped Matrix.Norms.Frobenius in
/-- Second PR residual Frobenius defect
$\Delta_{\mathrm{PR},2} := \|\mathcal{R}_2(B_r, C_r, D_r)\|_F$. -/
noncomputable def prDefect2
    (B_r : Matrix (Fin r × Fin 2) (Fin m × Fin 2) ℝ)
    (C_r : Matrix (Fin m × Fin 2) (Fin r × Fin 2) ℝ)
    (D_r : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) : ℝ :=
  ‖prResidual2 B_r C_r D_r‖

open scoped Matrix.Norms.Frobenius in
/-- Third PR residual Frobenius defect $\Delta_{\mathrm{PR},3} := \|\mathcal{R}_3(D_r)\|_F$. -/
noncomputable def prDefect3
    (D_r : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ) : ℝ :=
  ‖prResidual3 D_r‖

/-- For any symplectic basis $V$, the symplecticity defect vanishes:
$\Delta_{\mathrm{symp}} = 0$. -/
theorem IsSymplecticBasis.sympDefect_eq_zero
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    sympDefect V = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [sympDefect, hV, sub_self, norm_zero]

/-- For any symplectic basis $V$, the left-inverse defect vanishes: $\Delta_{\mathrm{left}} = 0$. -/
theorem IsSymplecticBasis.leftInvDefect_eq_zero
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    leftInvDefect V = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [leftInvDefect, hV.sympTestBasis_mul_self]

/-- Vanishing of $\Delta_{\mathrm{PR},1}, \Delta_{\mathrm{PR},2}, \Delta_{\mathrm{PR},3}$ for any
physically realizable system. -/
theorem IsPhysicallyRealizable.prDefects_eq_zero
    {A_r : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ}
    {B_r : Matrix (Fin r × Fin 2) (Fin m × Fin 2) ℝ}
    {C_r : Matrix (Fin m × Fin 2) (Fin r × Fin 2) ℝ}
    {D_r : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A_r B_r C_r D_r) :
    prDefect1 A_r B_r = 0 ∧ prDefect2 B_r C_r D_r = 0 ∧ prDefect3 D_r = 0 := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨h1, h2, h3⟩ := isPhysicallyRealizable_iff_residuals.mp hPR
  simp [prDefect1, prDefect2, prDefect3, h1, h2, h3]

end PRDefinitions

/-! ### 2. Feedthrough Invertibility and $(J_m, J_m)$-Allpass Unitarity -/

section FeedthroughAndAllpass

variable {n m : ℕ}

/-- In every physically realizable linear quantum system, the feedthrough matrix $D$ satisfies
$D J_m D^\top = J_m$ and is therefore invertible (`IsUnit D`). -/
theorem IsPhysicallyRealizable.isUnit_feedthrough
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D) :
    IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have h := congrArg Matrix.det hPR.feedthrough
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, zero_mul, zero_mul,
    det_sympJ] at h
  exact zero_ne_one h

/-- For $m \ge 1$ bosonic channels, the feedthrough matrix $D$ of a physically realizable system
never vanishes ($D \ne 0$). -/
theorem IsPhysicallyRealizable.feedthrough_ne_zero
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D) (hm : 0 < m) :
    D ≠ 0 := by
  intro h0
  have h := congrFun (congrFun hPR.feedthrough (⟨0, hm⟩, 0)) (⟨0, hm⟩, 1)
  simp [h0, sympJ_apply, jTwo_apply] at h

/-- Transpose symplectic identity $D^\top J_m D = J_m$ for the feedthrough matrix of a physically
realizable system. -/
theorem IsPhysicallyRealizable.transpose_mul_sympJ_mul_feedthrough
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D) :
    Dᵀ * sympJ m * D = sympJ m := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hPR.isUnit_feedthrough
  have h1 : sympJ m * Dᵀ = D⁻¹ * sympJ m := by
    calc sympJ m * Dᵀ
        = (D⁻¹ * D) * (sympJ m * Dᵀ) := by rw [Matrix.nonsing_inv_mul D hdet, Matrix.one_mul]
      _ = D⁻¹ * (D * sympJ m * Dᵀ) := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * sympJ m := by rw [hPR.feedthrough]
  have hDt : Dᵀ = -(sympJ m * D⁻¹ * sympJ m) := by
    calc Dᵀ
        = -(sympJ m * (sympJ m * Dᵀ)) := by
            rw [← Matrix.mul_assoc, sympJ_mul_sympJ, Matrix.neg_mul, Matrix.one_mul, neg_neg]
      _ = -(sympJ m * (D⁻¹ * sympJ m)) := by rw [h1]
      _ = -(sympJ m * D⁻¹ * sympJ m) := by simp only [Matrix.mul_assoc]
  calc Dᵀ * sympJ m * D
      = -(sympJ m * D⁻¹ * (sympJ m * sympJ m) * D) := by
          rw [hDt]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = sympJ m * (D⁻¹ * D) := by
          rw [sympJ_mul_sympJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
            neg_neg, Matrix.mul_assoc]
    _ = sympJ m := by rw [Matrix.nonsing_inv_mul D hdet, Matrix.mul_one]

private lemma conjTranspose_map_ofReal {p q : Type*} (X : Matrix p q ℝ) :
    (X.map Complex.ofReal)ᴴ = (X.map Complex.ofReal)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- **$(J_m, J_m)$-unitarity (symplectic all-pass property) of physically realizable transfer
matrices**: for any physically realizable $(A, B, C, D)$ and any frequency $\omega \in \mathbb{R}$
where $i\omega I - A$ is invertible,
$$\Xi_G(i\omega) J_m \Xi_G(i\omega)^* = J_m.$$ -/
theorem IsPhysicallyRealizable.quantumTransfer_symp_allpass
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D) (ω : ℝ)
    (hω : IsUnit (((ω : ℂ) * Complex.I) • 1 - A.map Complex.ofReal)) :
    let Aℂ := A.map Complex.ofReal
    let Bℂ := B.map Complex.ofReal
    let Cℂ := C.map Complex.ofReal
    let Dℂ := D.map Complex.ofReal
    let Jmℂ := (sympJ m).map Complex.ofReal
    quantumTransfer Aℂ Bℂ Cℂ Dℂ ((ω : ℂ) * Complex.I) * Jmℂ *
      (quantumTransfer Aℂ Bℂ Cℂ Dℂ ((ω : ℂ) * Complex.I))ᴴ = Jmℂ := by
  intro Aℂ Bℂ Cℂ Dℂ Jmℂ
  set s : ℂ := (ω : ℂ) * Complex.I
  set Jnℂ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ := (sympJ n).map Complex.ofReal
  set R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ := (s • 1 - Aℂ)⁻¹
  have hPR1ℂ : Aℂ * Jnℂ + Jnℂ * Aℂᵀ + Bℂ * Jmℂ * Bℂᵀ = 0 := by
    ext i j
    have hij := congrFun (congrFun hPR.ccr i) j
    have hijℂ := congrArg Complex.ofReal hij
    simpa [Aℂ, Bℂ, Jnℂ, Jmℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_add, apply_ite Complex.ofReal] using hijℂ
  have hPR2ℂ : Jnℂ * Cℂᵀ + Bℂ * Jmℂ * Dℂᵀ = 0 := by
    ext i j
    have hij := congrFun (congrFun hPR.nondemolition i) j
    have hijℂ := congrArg Complex.ofReal hij
    simpa [Bℂ, Cℂ, Dℂ, Jnℂ, Jmℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_add, apply_ite Complex.ofReal] using hijℂ
  have hPR3ℂ : Dℂ * Jmℂ * Dℂᵀ = Jmℂ := by
    ext i j
    have hij := congrFun (congrFun hPR.feedthrough i) j
    have hijℂ := congrArg Complex.ofReal hij
    simpa [Dℂ, Jmℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      apply_ite Complex.ofReal] using hijℂ
  have hR_left : (s • 1 - Aℂ) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hω)
  have hR_right : R * (s • 1 - Aℂ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hω)
  have hs_conj : star s = -s := by simp [s]
  have hsub_conj : (s • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) - Aℂ)ᴴ =
      (-s) • 1 - Aℂᵀ := by
    ext i j
    by_cases hij : i = j <;>
      simp [Aℂ, s, Matrix.conjTranspose_apply, Matrix.transpose_apply, hij, eq_comm]
  have hRh : Rᴴ = ((-s) • 1 - Aℂᵀ)⁻¹ := by
    rw [← hsub_conj, Matrix.conjTranspose_nonsing_inv]
  have hRh_left : ((-s) • 1 - Aℂᵀ) * Rᴴ = 1 := by
    rw [← hsub_conj, ← Matrix.conjTranspose_mul, hR_right, Matrix.conjTranspose_one]
  have hlyap_s : (s • 1 - Aℂ) * Jnℂ + Jnℂ * ((-s) • 1 - Aℂᵀ) = Bℂ * Jmℂ * Bℂᵀ := by
    ext i j
    have h1ij := congrFun (congrFun hPR1ℂ i) j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h1ij ⊢
    linear_combination -h1ij
  have hres_id : Jnℂ * Rᴴ + R * Jnℂ = R * Bℂ * Jmℂ * Bℂᵀ * Rᴴ := by
    calc Jnℂ * Rᴴ + R * Jnℂ
        = (R * (s • 1 - Aℂ)) * (Jnℂ * Rᴴ) + (R * Jnℂ) * (((-s) • 1 - Aℂᵀ) * Rᴴ) := by
            rw [hR_right, hRh_left, Matrix.one_mul, Matrix.mul_one]
      _ = R * ((s • 1 - Aℂ) * Jnℂ + Jnℂ * ((-s) • 1 - Aℂᵀ)) * Rᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = R * Bℂ * Jmℂ * Bℂᵀ * Rᴴ := by
            rw [hlyap_s]
            simp only [Matrix.mul_assoc]
  have hC_right : Bℂ * Jmℂ * Dℂᵀ = -(Jnℂ * Cℂᵀ) := eq_neg_of_add_eq_zero_right hPR2ℂ
  have hC_left : Dℂ * Jmℂ * Bℂᵀ = -(Cℂ * Jnℂ) := by
    have hT := congrArg Matrix.transpose hC_right
    have hJmT : Jmℂᵀ = -Jmℂ := by
      ext i j
      have hij := congrArg Complex.ofReal (congrFun (congrFun (sympJ_transpose m) i) j)
      simpa [Jmℂ] using hij
    have hJnT : Jnℂᵀ = -Jnℂ := by
      ext i j
      have hij := congrArg Complex.ofReal (congrFun (congrFun (sympJ_transpose n) i) j)
      simpa [Jnℂ] using hij
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg, hJmT,
      hJnT, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc] at hT
    rw [← Matrix.mul_assoc] at hT
    exact neg_eq_iff_eq_neg.mp hT
  have hXi_val : quantumTransfer Aℂ Bℂ Cℂ Dℂ s = Cℂ * R * Bℂ + Dℂ := rfl
  have hXi_conj : (quantumTransfer Aℂ Bℂ Cℂ Dℂ s)ᴴ = Bℂᵀ * Rᴴ * Cℂᵀ + Dℂᵀ := by
    ext i j
    suffices ∑ x, ∑ x_1, ↑(B x i) * (↑(C j x_1) * star (R x_1 x)) =
        ∑ j_1, ∑ x, ↑(B x i) * (↑(C j j_1) * star (R j_1 x)) by
      simpa [hXi_val, Bℂ, Cℂ, Dℂ, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, Finset.mul_sum, mul_left_comm, mul_comm] using this
    exact Finset.sum_comm
  rw [hXi_val] at hXi_conj
  rw [hXi_val, hXi_conj]
  calc (Cℂ * R * Bℂ + Dℂ) * Jmℂ * (Bℂᵀ * Rᴴ * Cℂᵀ + Dℂᵀ)
      = (Cℂ * (R * Bℂ * Jmℂ * Bℂᵀ * Rᴴ) * Cℂᵀ) +
          (Cℂ * R * (Bℂ * Jmℂ * Dℂᵀ)) +
          ((Dℂ * Jmℂ * Bℂᵀ) * Rᴴ * Cℂᵀ) +
          (Dℂ * Jmℂ * Dℂᵀ) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
    _ = (Cℂ * (Jnℂ * Rᴴ + R * Jnℂ) * Cℂᵀ) +
          (Cℂ * R * (-(Jnℂ * Cℂᵀ))) +
          ((-(Cℂ * Jnℂ)) * Rᴴ * Cℂᵀ) + Jmℂ := by
            rw [hres_id, hC_right, hC_left, hPR3ℂ]
    _ = Jmℂ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
          abel

end FeedthroughAndAllpass

/-! ### 3. PR Drift Parametrization and Quadruple Template -/

section PRTemplate

variable {n m : ℕ}

/-- **Hamiltonian-dissipative drift characterization (`eq:PR_param_standard`)**: the first PR
identity $A J_n + J_n A^\top + B J_m B^\top = 0$ holds if and only if there exists a real
symmetric Hamiltonian matrix $R = R^\top \in \mathbb{R}^{2n \times 2n}$ such that
$A = J_n R + \frac{1}{2} B J_m B^\top J_n$. -/
theorem pr_first_iff_exists_symm
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    A * sympJ n + sympJ n * Aᵀ + B * sympJ m * Bᵀ = 0 ↔
      ∃ R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ,
        Rᵀ = R ∧ A = sympJ n * R + (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n) := by
  constructor
  · intro hccr
    set M := B * sympJ m * Bᵀ
    have hM_skew : Mᵀ = -M := by
      simp [M, Matrix.transpose_mul, sympJ_transpose, Matrix.mul_assoc]
    refine ⟨-sympJ n * (A - (1 / 2 : ℝ) • (M * sympJ n)), ?_, ?_⟩
    · have hR_expand : -sympJ n * (A - (1 / 2 : ℝ) • (M * sympJ n)) =
          -sympJ n * A + (1 / 2 : ℝ) • (sympJ n * M * sympJ n) := by
        simp only [M, Matrix.mul_sub, Matrix.mul_smul, Matrix.neg_mul, Matrix.neg_mul,
          smul_neg, sub_neg_eq_add, Matrix.mul_assoc]
      rw [hR_expand, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
        sympJ_transpose, neg_neg, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, sympJ_transpose, hM_skew]
      have hterm1 : Aᵀ * sympJ n = -(sympJ n * A) + sympJ n * M * sympJ n := by
        have h1 : sympJ n * (A * sympJ n + sympJ n * Aᵀ + M) * sympJ n = 0 := by
          rw [hccr, Matrix.mul_zero, Matrix.zero_mul]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at h1
        have hJ2 : sympJ n * (sympJ n * (Aᵀ * sympJ n)) = -(Aᵀ * sympJ n) := by
          rw [← Matrix.mul_assoc, sympJ_mul_sympJ, Matrix.neg_mul, Matrix.one_mul]
        have hJ2' : sympJ n * (A * (sympJ n * sympJ n)) = -(sympJ n * A) := by
          rw [sympJ_mul_sympJ, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg]
        rw [hJ2, hJ2'] at h1
        ext i j
        have h1ij := congrFun (congrFun h1 i) j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.mul_assoc] at h1ij ⊢
        linarith
      have hterm2 : (1 / 2 : ℝ) • (-sympJ n * (-M * -sympJ n)) =
          -((1 / 2 : ℝ) • (sympJ n * M * sympJ n)) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg, Matrix.mul_assoc]
      rw [hterm1, hterm2, Matrix.neg_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · dsimp only [M]
      symm
      calc sympJ n * (-sympJ n * (A - (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n))) +
            (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n)
          = (sympJ n * -sympJ n) * (A - (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n)) +
              (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n) := by simp only [Matrix.mul_assoc]
        _ = 1 * (A - (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n)) +
              (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n) := by
              rw [Matrix.mul_neg, sympJ_mul_sympJ, neg_neg]
        _ = A := by rw [Matrix.one_mul, sub_add_cancel]
  · rintro ⟨R, hR, rfl⟩
    set M := B * sympJ m * Bᵀ
    have hM_skew : Mᵀ = -M := by
      simp [M, Matrix.transpose_mul, sympJ_transpose, Matrix.mul_assoc]
    have h1 : (sympJ n * R + (1 / 2 : ℝ) • (M * sympJ n)) * sympJ n =
        sympJ n * R * sympJ n - (1 / 2 : ℝ) • M := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        sympJ_mul_sympJ, Matrix.mul_neg, Matrix.mul_one, smul_neg, sub_eq_add_neg]
    have h2 : sympJ n * (sympJ n * R + (1 / 2 : ℝ) • (M * sympJ n))ᵀ =
        -(sympJ n * R * sympJ n) - (1 / 2 : ℝ) • M := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, sympJ_transpose, hR,
        Matrix.transpose_smul, hM_skew, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
        sympJ_mul_sympJ, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, smul_neg,
        sub_eq_add_neg]
    rw [h1, h2]
    change (sympJ n * R * sympJ n - (1 / 2 : ℝ) • M) +
      (-(sympJ n * R * sympJ n) - (1 / 2 : ℝ) • M) + M = 0
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring

/-- When $D = I_{2m}$, the second PR identity $J_n C^\top + B J_m D^\top = 0$ is equivalent to
$C = J_m B^\top J_n$. -/
theorem pr_second_of_feedthrough_one
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ) :
    sympJ n * Cᵀ + B * sympJ m * (1 : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ)ᵀ = 0 ↔
      C = sympJ m * Bᵀ * sympJ n := by
  rw [Matrix.transpose_one, Matrix.mul_one]
  constructor
  · intro h
    have h1 : sympJ n * (sympJ n * Cᵀ + B * sympJ m) = 0 := by rw [h, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, sympJ_mul_sympJ, Matrix.neg_mul,
      Matrix.one_mul] at h1
    have hCt : Cᵀ = sympJ n * B * sympJ m := by
      have h2 := neg_inj.mp (eq_neg_of_add_eq_zero_left h1)
      simpa only [Matrix.mul_assoc] using h2
    calc C = Cᵀᵀ := (Matrix.transpose_transpose C).symm
      _ = (sympJ n * B * sympJ m)ᵀ := by rw [hCt]
      _ = sympJ m * Bᵀ * sympJ n := by
            simp only [Matrix.transpose_mul, sympJ_transpose, Matrix.mul_neg, Matrix.neg_mul,
              neg_neg, Matrix.mul_assoc]
  · rintro rfl
    have hCt : (sympJ m * Bᵀ * sympJ n)ᵀ = sympJ n * B * sympJ m := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, sympJ_transpose,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [hCt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sympJ_mul_sympJ, Matrix.neg_mul,
      Matrix.one_mul, Matrix.neg_mul, neg_add_cancel]

/-- Standard quadrature PR-by-construction quadruple (`eq:PR_template`):
$$A = J_n R + \tfrac{1}{2} B J_m B^\top J_n, \qquad
  B = B, \qquad
  C = J_m B^\top J_n, \qquad
  D = I_{2m}.$$ -/
noncomputable def prTemplate
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ ×
      Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ ×
      Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ ×
      Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  (sympJ n * R + (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n),
   B,
   sympJ m * Bᵀ * sympJ n,
   1)

/-- Definitional expansion of `prTemplate`. -/
theorem prTemplate_def
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    prTemplate R B =
      (sympJ n * R + (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n),
       B,
       sympJ m * Bᵀ * sympJ n,
       1) :=
  rfl

/-- For every symmetric Hamiltonian matrix $R = R^\top$ and coupling matrix $B$, the quadruple
`prTemplate R B` is physically realizable. -/
theorem isPhysicallyRealizable_prTemplate
    {R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hR : Rᵀ = R)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ) :
    let sys := prTemplate R B
    IsPhysicallyRealizable sys.1 sys.2.1 sys.2.2.1 sys.2.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (pr_first_iff_exists_symm _ B).mpr ⟨R, hR, rfl⟩
  · exact (pr_second_of_feedthrough_one B _).mpr rfl
  · simp [prTemplate]

end PRTemplate

/-! ### 4. Lemma 3.1: Preservation of Physical Realizability under Symplectic Projection -/

section SymplecticProjection

variable {n m r : ℕ}

/-- **Lemma 3.1 (`eq:PR_reduced`, line 546)**: if $(A, B, C, D)$ is physically realizable and
$V \in \mathbb{R}^{2n \times 2r}$ with Petrov–Galerkin test basis $U = J_r^{-1} V^\top J_n$, then
the reduced model $(U A V, U B, C V, D)$ is physically realizable (strictly generalizing Lemma 3.1
without requiring $V^\top J_n V = J_r$). -/
theorem IsPhysicallyRealizable.symplecticProject
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D)
    (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    IsPhysicallyRealizable
      (sympTestBasis V * A * V) (sympTestBasis V * B) (C * V) D := by
  set U := sympTestBasis V
  have hVJ : V * sympJ r = sympJ n * Uᵀ := self_mul_sympJ_eq V
  have hJVt : sympJ r * Vᵀ = U * sympJ n := sympJ_mul_transpose_eq V
  refine ⟨?_, ?_, hPR.feedthrough⟩
  · calc (U * A * V) * sympJ r + sympJ r * (U * A * V)ᵀ + (U * B) * sympJ m * (U * B)ᵀ
        = U * A * (V * sympJ r) + (sympJ r * Vᵀ) * Aᵀ * Uᵀ + U * (B * sympJ m * Bᵀ) * Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * A * (sympJ n * Uᵀ) + (U * sympJ n) * Aᵀ * Uᵀ + U * (B * sympJ m * Bᵀ) * Uᵀ := by
            rw [hVJ, hJVt]
      _ = U * (A * sympJ n + sympJ n * Aᵀ + B * sympJ m * Bᵀ) * Uᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hPR.ccr, Matrix.mul_zero, Matrix.zero_mul]
  · calc sympJ r * (C * V)ᵀ + (U * B) * sympJ m * Dᵀ
        = (sympJ r * Vᵀ) * Cᵀ + U * (B * sympJ m * Dᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U * sympJ n) * Cᵀ + U * (B * sympJ m * Dᵀ) := by rw [hJVt]
      _ = U * (sympJ n * Cᵀ + B * sympJ m * Dᵀ) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [hPR.nondemolition, Matrix.mul_zero]

/-- Symplectic Petrov–Galerkin projection of a standard PR template `prTemplate R B` yields the
reduced PR template `prTemplate (Vᵀ * R * V) (sympTestBasis V * B)` for any $V$ with
$U = J_r^{-1} V^\top J_n$. -/
theorem prTemplate_symplecticProject
    (R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    let sys := prTemplate R B
    let U := sympTestBasis V
    (U * sys.1 * V, U * sys.2.1, sys.2.2.1 * V, sys.2.2.2) =
      prTemplate (Vᵀ * R * V) (U * B) := by
  dsimp only [prTemplate]
  set U := sympTestBasis V
  have hJVt : sympJ r * Vᵀ = U * sympJ n := sympJ_mul_transpose_eq V
  have hVJ : V * sympJ r = sympJ n * Uᵀ := self_mul_sympJ_eq V
  have hJnV : sympJ n * V = Uᵀ * sympJ r := by
    calc sympJ n * V
        = -(sympJ n * (V * (sympJ r * sympJ r))) := by
            rw [sympJ_mul_sympJ, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg, neg_neg]
      _ = -((sympJ n * (V * sympJ r)) * sympJ r) := by simp only [Matrix.mul_assoc]
      _ = -((sympJ n * (sympJ n * Uᵀ)) * sympJ r) := by rw [hVJ]
      _ = Uᵀ * sympJ r := by
            rw [← Matrix.mul_assoc (sympJ n), sympJ_mul_sympJ,
              Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg]
  have hAr : U * (sympJ n * R + (1 / 2 : ℝ) • (B * sympJ m * Bᵀ * sympJ n)) * V =
      sympJ r * (Vᵀ * R * V) + (1 / 2 : ℝ) • ((U * B) * sympJ m * (U * B)ᵀ * sympJ r) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · calc U * (sympJ n * R) * V
          = (U * sympJ n) * R * V := by simp only [Matrix.mul_assoc]
        _ = (sympJ r * Vᵀ) * R * V := by rw [hJVt]
        _ = sympJ r * (Vᵀ * R * V) := by simp only [Matrix.mul_assoc]
    · congr 1
      calc U * (B * sympJ m * Bᵀ * sympJ n) * V
          = U * B * sympJ m * Bᵀ * (sympJ n * V) := by simp only [Matrix.mul_assoc]
        _ = U * B * sympJ m * Bᵀ * (Uᵀ * sympJ r) := by rw [hJnV]
        _ = (U * B) * sympJ m * (U * B)ᵀ * sympJ r := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hCr : sympJ m * Bᵀ * sympJ n * V = sympJ m * (U * B)ᵀ * sympJ r := by
    calc sympJ m * Bᵀ * sympJ n * V
        = sympJ m * Bᵀ * (sympJ n * V) := by simp only [Matrix.mul_assoc]
      _ = sympJ m * Bᵀ * (Uᵀ * sympJ r) := by rw [hJnV]
      _ = sympJ m * (U * B)ᵀ * sympJ r := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  exact Prod.ext hAr (Prod.ext rfl (Prod.ext hCr rfl))

end SymplecticProjection

end Papers.arxiv_2605_07152
