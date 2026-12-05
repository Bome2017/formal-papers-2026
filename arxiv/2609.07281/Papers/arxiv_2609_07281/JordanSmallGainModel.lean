module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.JordanNestedPLE

import Mathlib.Topology.Instances.Matrix

/-!
# Small-Gain Scaled Matrices and Limiting Block-Diagonal Targets

This module defines the small-$\gamma$ scaled complex Jordan matrices $\mathscr{X}(\gamma)$,
$\mathscr{Y}(\gamma)$, and $\mathscr{P}(\gamma)$, the limiting positive-definite block-diagonal
matrices $\Xi$, $\Theta$, and $\Phi$ of Lemma 5 (Appendix B) of Xie–Zhou (`arXiv:2609.07281v1`),
and the algebraic Lyapunov/Riccati identities satisfied by the scaled matrices:

1. **Scaled matrix families**: `jordanScaledX`, `jordanScaledY`, and `jordanScaledP`, together with
   positive definiteness and inverse scaling formulas.
2. **Limiting block-diagonal targets**: `jordanSmallXi` ($\Xi$), `jordanSmallTheta` ($\Theta$),
   and `jordanSmallPhi` ($\Phi$), proving positive definiteness, $\Theta_{00} = \Xi_{00}$, and
   $\Theta_{ii} > \Xi_{ii}$ for $i = 1, \dots, s$.
3. **Small-gain algebraic identities**: block-shifted Jordan conjugation, imaginary-eigenvalue
   cancellation, `jordanNestedD_lyapunov`, and `jordanScaledP_riccati_scaled`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Appendix B, Lemma 5, `\label{eqmLx}`, `\label{eqmLy}`, `\label{eqmLp}` (lines 1060–1160):
  `jordanSmallXi`, `jordanSmallTheta`, `jordanSmallPhi`, `posDef_jordanSmallXi`,
  `posDef_jordanSmallTheta`, `posDef_jordanSmallPhi`, `jordanSmallTheta_inl_eq`,
  `posDef_jordanSmallTheta_sub_xi_inr`.
-/

public section

open Filter Polynomial Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Small-$\gamma$ Scaled Families and Limiting Block-Diagonal Matrices -/
section ScaledAndLimitingMatrices

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}

/-- Scaled first nested PLE solution $\mathscr{X}(\gamma) = \gamma^{-1} \mathcal{L}(\gamma)^{-1}
X_J(\gamma) \mathcal{L}(\gamma)^{-1}$. -/
noncomputable def jordanScaledX (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  (γ⁻¹ : ℂ) •
    ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹ * jordanNestedX R γ * (jordanScaleCal R.p₀ R.q R.p γ)⁻¹)

/-- Definitional expansion of `jordanScaledX`. -/
theorem jordanScaledX_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanScaledX R γ = (γ⁻¹ : ℂ) •
      ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹ * jordanNestedX R γ *
        (jordanScaleCal R.p₀ R.q R.p γ)⁻¹) := by rfl

/-- Scaled second nested PLE solution $\mathscr{Y}(\gamma) = \gamma^{-1} \mathcal{L}(\gamma)^{-1}
Y_J(\gamma) \mathcal{L}(\gamma)^{-1}$. -/
noncomputable def jordanScaledY (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  (γ⁻¹ : ℂ) •
    ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹ * jordanNestedY R γ * (jordanScaleCal R.p₀ R.q R.p γ)⁻¹)

/-- Definitional expansion of `jordanScaledY`. -/
theorem jordanScaledY_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanScaledY R γ = (γ⁻¹ : ℂ) •
      ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹ * jordanNestedY R γ *
        (jordanScaleCal R.p₀ R.q R.p γ)⁻¹) := by rfl

/-- Scaled difference Riccati solution $\mathscr{P}(\gamma) = \gamma^{-1} \mathscr{L}(\gamma)^{-1}
P_J(\gamma) \mathscr{L}(\gamma)^{-1}$. -/
noncomputable def jordanScaledP (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  (γ⁻¹ : ℂ) •
    ((jordanScaleScr R.p₀ R.q R.p γ)⁻¹ * jordanNestedP R γ * (jordanScaleScr R.p₀ R.q R.p γ)⁻¹)

/-- Definitional expansion of `jordanScaledP`. -/
theorem jordanScaledP_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanScaledP R γ = (γ⁻¹ : ℂ) •
      ((jordanScaleScr R.p₀ R.q R.p γ)⁻¹ * jordanNestedP R γ *
        (jordanScaleScr R.p₀ R.q R.p γ)⁻¹) := by rfl

/-- When the open-LHP block has size `0`, $\mathcal{L}(\gamma) = \mathscr{L}(\gamma)$. -/
theorem jordanScaleCal_eq_jordanScaleScr_of_p₀_eq_zero {p₀ s : ℕ} (q : Fin s → ℕ)
    (p : ∀ i, Fin (q i) → ℕ) (hp₀ : p₀ = 0) (γ : ℝ) :
    jordanScaleCal p₀ q p γ = jordanScaleScr p₀ q p γ := by
  subst hp₀
  ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
  · exact Fin.elim0 a
  · exact Fin.elim0 a
  · exact Fin.elim0 b
  · simp [jordanScaleCal_def, jordanScaleScr_def]

/-- Hurwitz-block rows $B_0$ of the complex Jordan input matrix $B_J = T^{-1} B$. -/
noncomputable def jordanB0 (R : ClosedLHPJordanReduction A B) : Matrix (Fin R.p₀) m ℂ :=
  (R.Tinv * B.map (algebraMap ℝ ℂ)).submatrix Sum.inl id

/-- Imaginary-cluster rows $B_i$ of the complex Jordan input matrix $B_J = T^{-1} B$. -/
noncomputable def jordanBi (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) m ℂ :=
  (R.Tinv * B.map (algebraMap ℝ ℂ)).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) id

/-- Limiting scaled imaginary input block $\widetilde{B}_i = L_i(0) B_i$. -/
noncomputable def jordanBTilde (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) m ℂ := imagJordanScaleZero R.q R.p i * jordanBi R i

/-- Shifting a nilpotent Jordan cluster by `-c • 1` (`c > 0`) yields a Hurwitz matrix. -/
theorem hurwitz_nilpotent_sub (R : ClosedLHPJordanReduction A B) (i : Fin R.s) {c : ℝ}
    (hc : 0 < c) :
    ∀ z ∈ spectrum ℂ (jordanNilpotentBlock R.q R.p i - (c : ℂ) • 1), z.re < 0 :=
  fun _ hz ↦ re_lt_zero_of_mem_spectrum_jordanNilpotentBlock_sub R.q R.p i hc hz

/-- Unique solution $\Xi_{00}^{-1}$ of $J_0 W_0 + W_0 J_0^{\mathrm H} = -B_0 B_0^{\mathrm H}$. -/
noncomputable def smallXiInvHurwitz (R : ClosedLHPJordanReduction A B) :
    Matrix (Fin R.p₀) (Fin R.p₀) ℂ :=
  (existsUnique_mul_add_mul_conjTranspose_eq R.spectrum_J₀ (jordanB0 R * (jordanB0 R)ᴴ)).choose

/-- Defining Lyapunov equation for `smallXiInvHurwitz R`. -/
theorem smallXiInvHurwitz_spec (R : ClosedLHPJordanReduction A B) :
    R.J₀ * smallXiInvHurwitz R + smallXiInvHurwitz R * R.J₀ᴴ = -(jordanB0 R * (jordanB0 R)ᴴ) :=
  (existsUnique_mul_add_mul_conjTranspose_eq R.spectrum_J₀
    (jordanB0 R * (jordanB0 R)ᴴ)).choose_spec.1

/-- Positive definiteness of `smallXiInvHurwitz R`. -/
theorem posDef_smallXiInvHurwitz (R : ClosedLHPJordanReduction A B) :
    (smallXiInvHurwitz R).PosDef :=
  posDef_of_mul_add_mul_conjTranspose_eq_neg_mul_conjTranspose R.spectrum_J₀
    (isControllable_hurwitzBlock_of_closedLHPJordanMatrix R.isControllable)
    (smallXiInvHurwitz_spec R)

/-- Hurwitz-block limit $\Xi_{00} = (\Xi_{00}^{-1})^{-1}$. -/
noncomputable def smallXiHurwitz (R : ClosedLHPJordanReduction A B) :
    Matrix (Fin R.p₀) (Fin R.p₀) ℂ := (smallXiInvHurwitz R)⁻¹

/-- Positive definiteness of `smallXiHurwitz R`. -/
theorem posDef_smallXiHurwitz (R : ClosedLHPJordanReduction A B) :
    (smallXiHurwitz R).PosDef := (posDef_smallXiInvHurwitz R).inv

/-- Unique solution $\Xi_{ii}^{-1}$ on imaginary cluster `i`. -/
noncomputable def smallXiInvImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
  (existsUnique_mul_add_mul_conjTranspose_eq
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 1 / 2))
    (jordanBTilde R i * (jordanBTilde R i)ᴴ)).choose

/-- Defining Lyapunov equation for `smallXiInvImag R i`. -/
theorem smallXiInvImag_spec (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (jordanNilpotentBlock R.q R.p i - ((1 / 2 : ℝ) : ℂ) • 1) * smallXiInvImag R i +
      smallXiInvImag R i * (jordanNilpotentBlock R.q R.p i - ((1 / 2 : ℝ) : ℂ) • 1)ᴴ =
      -(jordanBTilde R i * (jordanBTilde R i)ᴴ) :=
  (existsUnique_mul_add_mul_conjTranspose_eq
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 1 / 2))
    (jordanBTilde R i * (jordanBTilde R i)ᴴ)).choose_spec.1

/-- Positive definiteness of `smallXiInvImag R i`. -/
theorem posDef_smallXiInvImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallXiInvImag R i).PosDef :=
  posDef_of_mul_add_mul_conjTranspose_eq_neg_mul_conjTranspose
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 1 / 2))
    (by rw [show jordanNilpotentBlock R.q R.p i - ((1 / 2 : ℝ) : ℂ) • 1 =
          jordanNilpotentBlock R.q R.p i + (-((1 / 2 : ℝ) : ℂ)) • 1 by simp [sub_eq_add_neg],
          isControllable_complex_add_smul_one_iff]
        exact isControllable_jordanNilpotentBlock_of_closedLHPJordanMatrix R.isControllable i)
    (smallXiInvImag_spec R i)

/-- Imaginary-cluster limit $\Xi_{ii} = (\Xi_{ii}^{-1})^{-1}$. -/
noncomputable def smallXiImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ := (smallXiInvImag R i)⁻¹

/-- Positive definiteness of `smallXiImag R i`. -/
theorem posDef_smallXiImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallXiImag R i).PosDef := (posDef_smallXiInvImag R i).inv

/-- Unique positive-definite solution $D_i$ of the shifted Lyapunov equation for $\Theta_{ii}$. -/
noncomputable def smallDImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
  (existsUnique_conjTranspose_mul_add_mul_eq
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 3 / 2))
    (((2 : ℝ) : ℂ) • smallXiImag R i)).choose

/-- Defining Lyapunov equation for `smallDImag R i`. -/
theorem smallDImag_spec (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (jordanNilpotentBlock R.q R.p i - ((3 / 2 : ℝ) : ℂ) • 1)ᴴ * smallDImag R i +
      smallDImag R i * (jordanNilpotentBlock R.q R.p i - ((3 / 2 : ℝ) : ℂ) • 1) =
      -(((2 : ℝ) : ℂ) • smallXiImag R i) :=
  (existsUnique_conjTranspose_mul_add_mul_eq
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 3 / 2))
    (((2 : ℝ) : ℂ) • smallXiImag R i)).choose_spec.1

/-- Positive definiteness of `smallDImag R i`. -/
theorem posDef_smallDImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallDImag R i).PosDef :=
  posDef_of_conjTranspose_mul_add_mul_eq_of_posDef
    (hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 3 / 2))
    (posDef_real_smul_complex (posDef_smallXiImag R i) two_pos) (smallDImag_spec R i)

/-- Difference matrix $Z_i = \Xi_{ii} - D_i$ on imaginary cluster `i`. -/
noncomputable def smallZImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
  smallXiImag R i - smallDImag R i

/-- Positive definiteness of `smallZImag R i`. -/
theorem posDef_smallZImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallZImag R i).PosDef := by
  set M₁ := jordanNilpotentBlock R.q R.p i - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
  set M₃ := jordanNilpotentBlock R.q R.p i - ((3 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
  set Ξ := smallXiImag R i; set W := smallXiInvImag R i; set C := Ξ * jordanBTilde R i
  have hΞ_ct : Ξᴴ = Ξ := (posDef_smallXiImag R i).isHermitian.eq
  have hWΞ : W * Ξ = 1 := posDef_mul_inv (posDef_smallXiInvImag R i)
  have hΞW : Ξ * W = 1 := posDef_inv_mul (posDef_smallXiInvImag R i)
  have hΞ_lyap : M₁ᴴ * Ξ + Ξ * M₁ = -(C * Cᴴ) := by
    have hmul := congrArg (fun M ↦ Ξ * M * Ξ) (smallXiInvImag_spec R i)
    have h1 : Ξ * (M₁ * W + W * M₁ᴴ) * Ξ = Ξ * M₁ + M₁ᴴ * Ξ := by
      rw [Matrix.mul_add, Matrix.add_mul]
      calc Ξ * (M₁ * W) * Ξ + Ξ * (W * M₁ᴴ) * Ξ
          = Ξ * M₁ * (W * Ξ) + (Ξ * W) * M₁ᴴ * Ξ := by simp only [Matrix.mul_assoc]
        _ = Ξ * M₁ + M₁ᴴ * Ξ := by rw [hWΞ, hΞW, Matrix.mul_one, Matrix.one_mul]
    rw [h1, show Ξ * -(jordanBTilde R i * (jordanBTilde R i)ᴴ) * Ξ = -(C * Cᴴ) by
      simp only [Matrix.mul_neg, Matrix.neg_mul, C, Matrix.conjTranspose_mul, hΞ_ct,
        Matrix.mul_assoc], add_comm] at hmul; exact hmul
  have hM₃_ct : ∀ z ∈ spectrum ℂ M₃ᴴ, z.re < 0 := fun _ hz ↦
    re_lt_zero_of_mem_spectrum_conjTranspose (hurwitz_nilpotent_sub R i (by norm_num)) hz
  have hdiff : M₃ = M₁ + (-1 : ℂ) • 1 := by
    dsimp only [M₃, M₁]; ext a b; by_cases hab : a = b
    · simp [hab]; norm_num
    · simp [hab]
  have hM₃_eq : M₃ᴴ = M₁ᴴ + (-1 : ℂ) • 1 := by
    rw [hdiff, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  have hctrl₃ : Matrix.IsControllable M₃ᴴ C := by
    rw [hM₃_eq, isControllable_complex_add_smul_one_iff]
    exact isControllable_of_posDef_of_mul_add_mul_conjTranspose_eq
      (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose
        (hurwitz_nilpotent_sub R i (by norm_num)) hz)
      (posDef_smallXiImag R i) (by simpa [Matrix.conjTranspose_conjTranspose] using hΞ_lyap)
  have hZ_lyap : M₃ᴴ * smallZImag R i + smallZImag R i * M₃ᴴᴴ = -(C * Cᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, smallZImag]
    have hshift : M₃ᴴ * Ξ + Ξ * M₃ = M₁ᴴ * Ξ + Ξ * M₁ - ((2 : ℝ) : ℂ) • Ξ := by
      rw [hM₃_eq, hdiff, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]; ext a b; simp; ring
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hshift, smallDImag_spec R i, hΞ_lyap]
    abel
  exact posDef_of_mul_add_mul_conjTranspose_eq_neg_mul_conjTranspose hM₃_ct hctrl₃ hZ_lyap

/-- Limiting second-solution block $\Theta_{ii} = \Xi_{ii} Z_i^{-1} \Xi_{ii}$ on cluster `i`. -/
noncomputable def smallThetaImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
  smallXiImag R i * (smallZImag R i)⁻¹ * smallXiImag R i

private lemma posDef_smallThetaImag_sub_xi (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallThetaImag R i - smallXiImag R i).PosDef := by
  set Z := smallZImag R i; set D := smallDImag R i
  have hsub : smallThetaImag R i - smallXiImag R i = D + D * Z⁻¹ * D := by
    rw [smallThetaImag, show smallXiImag R i = Z + D by simp [Z, D, smallZImag]]
    calc (Z + D) * Z⁻¹ * (Z + D) - (Z + D)
        = (1 + D * Z⁻¹) * (Z + D) - (Z + D) := by
            rw [Matrix.add_mul, posDef_mul_inv (posDef_smallZImag R i)]
      _ = (Z + D) + (D * (Z⁻¹ * Z) + D * Z⁻¹ * D) - (Z + D) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc D Z⁻¹ Z]
      _ = D + D * Z⁻¹ * D := by
            rw [posDef_inv_mul (posDef_smallZImag R i), Matrix.mul_one]; abel
  rw [hsub]
  have hq := posDef_conjTranspose_mul_mul (posDef_smallZImag R i).inv
    (posDef_inv_mul (posDef_smallDImag R i))
  rw [(posDef_smallDImag R i).isHermitian.eq] at hq
  exact (posDef_smallDImag R i).add hq

private lemma posDef_smallThetaImag (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (smallThetaImag R i).PosDef := by
  rw [show smallThetaImag R i = smallXiImag R i + (smallThetaImag R i - smallXiImag R i) by abel]
  exact (posDef_smallXiImag R i).add (posDef_smallThetaImag_sub_xi R i)

/-- Hurwitz-block limit $\Phi_{00}$ solving
$J_0^{\mathrm H} \Phi_{00} + \Phi_{00} J_0 = -2 \Xi_{00}$. -/
noncomputable def smallPhiHurwitz (R : ClosedLHPJordanReduction A B) :
    Matrix (Fin R.p₀) (Fin R.p₀) ℂ :=
  (existsUnique_conjTranspose_mul_add_mul_eq R.spectrum_J₀
    (((2 : ℝ) : ℂ) • smallXiHurwitz R)).choose

/-- Defining Lyapunov equation for `smallPhiHurwitz R`. -/
theorem smallPhiHurwitz_spec (R : ClosedLHPJordanReduction A B) :
    R.J₀ᴴ * smallPhiHurwitz R + smallPhiHurwitz R * R.J₀ = -(((2 : ℝ) : ℂ) • smallXiHurwitz R) :=
  (existsUnique_conjTranspose_mul_add_mul_eq R.spectrum_J₀
    (((2 : ℝ) : ℂ) • smallXiHurwitz R)).choose_spec.1

/-- Positive definiteness of `smallPhiHurwitz R`. -/
theorem posDef_smallPhiHurwitz (R : ClosedLHPJordanReduction A B) :
    (smallPhiHurwitz R).PosDef :=
  posDef_of_conjTranspose_mul_add_mul_eq_of_posDef R.spectrum_J₀
    (posDef_real_smul_complex (posDef_smallXiHurwitz R) two_pos) (smallPhiHurwitz_spec R)

/-- Small-$\gamma$ limiting matrix $\Xi = \bigoplus_{i=0}^s \Xi_{ii}$ of `jordanScaledX R γ`. -/
noncomputable def jordanSmallXi (R : ClosedLHPJordanReduction A B) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  Matrix.fromBlocks (smallXiHurwitz R) 0 0 (Matrix.blockDiagonal' (smallXiImag R))

/-- Small-$\gamma$ limiting matrix $\Theta = \bigoplus_{i=0}^s \Theta_{ii}$ of
`jordanScaledY R γ`. -/
noncomputable def jordanSmallTheta (R : ClosedLHPJordanReduction A B) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  Matrix.fromBlocks (smallXiHurwitz R) 0 0 (Matrix.blockDiagonal' (smallThetaImag R))

/-- Small-$\gamma$ limiting matrix $\Phi = \bigoplus_{i=0}^s \Phi_{ii}$ of
`jordanScaledP R γ`. -/
noncomputable def jordanSmallPhi (R : ClosedLHPJordanReduction A B) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  Matrix.fromBlocks (smallPhiHurwitz R) 0 0
    (Matrix.blockDiagonal' fun i ↦ smallThetaImag R i - smallXiImag R i)

/-- Positive definiteness of $\Xi = \mathrm{jordanSmallXi}\, R$. -/
theorem posDef_jordanSmallXi (R : ClosedLHPJordanReduction A B) : (jordanSmallXi R).PosDef :=
  posDef_fromBlocks_blockDiagonal' (posDef_smallXiHurwitz R) (posDef_smallXiImag R)

/-- Positive definiteness of $\Theta = \mathrm{jordanSmallTheta}\, R$. -/
theorem posDef_jordanSmallTheta (R : ClosedLHPJordanReduction A B) : (jordanSmallTheta R).PosDef :=
  posDef_fromBlocks_blockDiagonal' (posDef_smallXiHurwitz R) (posDef_smallThetaImag R)

/-- Positive definiteness of $\Phi = \mathrm{jordanSmallPhi}\, R$. -/
theorem posDef_jordanSmallPhi (R : ClosedLHPJordanReduction A B) : (jordanSmallPhi R).PosDef :=
  posDef_fromBlocks_blockDiagonal' (posDef_smallPhiHurwitz R) (posDef_smallThetaImag_sub_xi R)

/-- Equality $\Theta_{00} = \Xi_{00}$ on the Hurwitz block. -/
theorem jordanSmallTheta_inl_eq (R : ClosedLHPJordanReduction A B) :
    (jordanSmallTheta R).submatrix Sum.inl Sum.inl =
      (jordanSmallXi R).submatrix Sum.inl Sum.inl := by
  ext a b; simp [jordanSmallTheta, jordanSmallXi]

/-- Strict Loewner dominance $\Theta_{ii} > \Xi_{ii}$ on each imaginary-axis Jordan cluster. -/
theorem posDef_jordanSmallTheta_sub_xi_inr (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    ((jordanSmallTheta R).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) -
      (jordanSmallXi R).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)).PosDef := by
  have heq : (jordanSmallTheta R).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) -
      (jordanSmallXi R).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) =
      smallThetaImag R i - smallXiImag R i := by ext a b; simp [jordanSmallTheta, jordanSmallXi]
  rw [heq]; exact posDef_smallThetaImag_sub_xi R i

/-- Definitional expansion of `jordanB0`. -/
theorem jordanB0_def (R : ClosedLHPJordanReduction A B) :
    jordanB0 R = (R.Tinv * B.map (algebraMap ℝ ℂ)).submatrix Sum.inl id := by rfl

/-- Definitional expansion of `jordanBi`. -/
theorem jordanBi_def (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    jordanBi R i =
      (R.Tinv * B.map (algebraMap ℝ ℂ)).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) id := by rfl

/-- Definitional expansion of `jordanBTilde`. -/
theorem jordanBTilde_def (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    jordanBTilde R i = imagJordanScaleZero R.q R.p i * jordanBi R i := by rfl

/-- Definitional expansion of `smallXiHurwitz`. -/
theorem smallXiHurwitz_def (R : ClosedLHPJordanReduction A B) :
    smallXiHurwitz R = (smallXiInvHurwitz R)⁻¹ := by rfl

/-- Definitional expansion of `smallXiImag`. -/
theorem smallXiImag_def (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    smallXiImag R i = (smallXiInvImag R i)⁻¹ := by rfl

/-- Definitional expansion of `smallZImag`. -/
theorem smallZImag_def (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    smallZImag R i = smallXiImag R i - smallDImag R i := by rfl

/-- Definitional expansion of `smallThetaImag`. -/
theorem smallThetaImag_def (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    smallThetaImag R i = smallXiImag R i * (smallZImag R i)⁻¹ * smallXiImag R i := by rfl

/-- Definitional expansion of `jordanSmallXi`. -/
theorem jordanSmallXi_def (R : ClosedLHPJordanReduction A B) :
    jordanSmallXi R =
      Matrix.fromBlocks (smallXiHurwitz R) 0 0 (Matrix.blockDiagonal' (smallXiImag R)) := by
  rfl

/-- Definitional expansion of `jordanSmallTheta`. -/
theorem jordanSmallTheta_def (R : ClosedLHPJordanReduction A B) :
    jordanSmallTheta R =
      Matrix.fromBlocks (smallXiHurwitz R) 0 0 (Matrix.blockDiagonal' (smallThetaImag R)) := by
  rfl

/-- Definitional expansion of `jordanSmallPhi`. -/
theorem jordanSmallPhi_def (R : ClosedLHPJordanReduction A B) :
    jordanSmallPhi R = Matrix.fromBlocks (smallPhiHurwitz R) 0 0
      (Matrix.blockDiagonal' fun i ↦ smallThetaImag R i - smallXiImag R i) := by rfl

end ScaledAndLimitingMatrices

/-! ### 2. Small-$\gamma$ Spectral Separation and Scaled Identities -/
section SmallGainIdentities

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}

private lemma lam_smul_conjTranspose (R : ClosedLHPJordanReduction A B) (i : Fin R.s) :
    (R.lam i • (1 : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ))ᴴ =
      (-R.lam i) • (1 : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1; apply Complex.ext <;> simp [R.lam_re i]

/-- Distinct imaginary-axis eigenvalues have disjoint spectra from conjugate negations. -/
theorem disjoint_spectrum_imag_diff (R : ClosedLHPJordanReduction A B) {i j : Fin R.s}
    (hij : i ≠ j) :
    Disjoint
      (spectrum ℂ (R.lam i • (1 : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ)))
      (spectrum ℂ
        (-((R.lam j • (1 : Matrix (ImagBlockIdx R.q R.p j) (ImagBlockIdx R.q R.p j) ℂ))ᴴ))) := by
  rw [lam_smul_conjTranspose, ← neg_smul, neg_neg]
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ hij (R.lam_injective ?_)
  exact (eq_of_mem_spectrum_smul_one _ hz1).symm.trans (eq_of_mem_spectrum_smul_one _ hz2)

/-- Conjugate imaginary-axis eigenvalues of distinct clusters have disjoint spectra. -/
theorem disjoint_spectrum_conj_imag_diff (R : ClosedLHPJordanReduction A B) {i j : Fin R.s}
    (hij : i ≠ j) :
    Disjoint
      (spectrum ℂ
        ((R.lam i • (1 : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ))ᴴ))
      (spectrum ℂ
        (-(R.lam j • (1 : Matrix (ImagBlockIdx R.q R.p j) (ImagBlockIdx R.q R.p j) ℂ)))) := by
  rw [lam_smul_conjTranspose, ← neg_smul]
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ hij (R.lam_injective (neg_inj.mp ?_))
  exact (eq_of_mem_spectrum_smul_one _ hz1).symm.trans (eq_of_mem_spectrum_smul_one _ hz2)

/-- Open-LHP block `R.J₀` has spectrum disjoint from `-(λ_j I)ᴴ`. -/
theorem disjoint_spectrum_J₀_conj_imag (R : ClosedLHPJordanReduction A B) (j : Fin R.s) :
    Disjoint (spectrum ℂ R.J₀)
      (spectrum ℂ
        (-((R.lam j • (1 : Matrix (ImagBlockIdx R.q R.p j) (ImagBlockIdx R.q R.p j) ℂ))ᴴ))) :=
  disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos R.spectrum_J₀ fun z hz ↦ by
    rw [lam_smul_conjTranspose] at hz; simp [eq_of_mem_spectrum_smul_one _ hz, R.lam_re j]

/-- Conjugate open-LHP block `R.J₀ᴴ` has spectrum disjoint from `-(λ_j I)`. -/
theorem disjoint_spectrum_J₀_ct_imag (R : ClosedLHPJordanReduction A B) (j : Fin R.s) :
    Disjoint (spectrum ℂ R.J₀ᴴ)
      (spectrum ℂ
        (-(R.lam j • (1 : Matrix (ImagBlockIdx R.q R.p j) (ImagBlockIdx R.q R.p j) ℂ)))) :=
  disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos
    (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose R.spectrum_J₀ hz)
    fun z hz ↦ by rw [eq_of_mem_spectrum_smul_one (R.lam j) hz, R.lam_re j]

/-- Purely imaginary scalar cancellation in `(λ_i I + γ M) W + W (λ_i I + γ M)ᴴ`. -/
theorem lam_cancel_right (R : ClosedLHPJordanReduction A B) (i : Fin R.s) (γ : ℝ)
    (M W : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ) :
    (R.lam i • 1 + (γ : ℂ) • M) * W + W * (R.lam i • 1 + (γ : ℂ) • M)ᴴ =
      (γ : ℂ) • (M * W + W * Mᴴ) := by
  have h0 : R.lam i + star (R.lam i) = 0 := by apply Complex.ext <;> simp [R.lam_re i]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add]
  have hc : R.lam i • W + star (R.lam i) • W = 0 := by rw [← add_smul, h0, zero_smul]
  calc _ = (R.lam i • W + star (R.lam i) • W) + ((γ : ℂ) • (M * W) + (γ : ℂ) • (W * Mᴴ)) := by
        simp only [Complex.star_def]; abel
    _ = _ := by rw [hc, zero_add]

/-- Purely imaginary scalar cancellation in `(λ_i I + γ M)ᴴ W + W (λ_i I + γ M)`. -/
theorem lam_cancel_left (R : ClosedLHPJordanReduction A B) (i : Fin R.s) (γ : ℝ)
    (M W : Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ) :
    (R.lam i • 1 + (γ : ℂ) • M)ᴴ * W + W * (R.lam i • 1 + (γ : ℂ) • M) =
      (γ : ℂ) • (Mᴴ * W + W * M) := by
  have h0 : star (R.lam i) + R.lam i = 0 := by apply Complex.ext <;> simp [R.lam_re i]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add]
  have hc : star (R.lam i) • W + R.lam i • W = 0 := by rw [← add_smul, h0, zero_smul]
  calc _ = (star (R.lam i) • W + R.lam i • W) + ((γ : ℂ) • (Mᴴ * W) + (γ : ℂ) • (W * M)) := by
        simp only [Complex.star_def]; abel
    _ = _ := by rw [hc, zero_add]

/-- Similarity conjugation of `J - c γ I` by `jordanScaleCal`. -/
theorem jordanScaleCal_mul_sub_smul_mul_inv (R : ClosedLHPJordanReduction A B) (c : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    jordanScaleCal R.p₀ R.q R.p γ *
        (closedLHPJordanMatrix R.J₀ R.lam R.q R.p - ((c * γ : ℝ) : ℂ) • 1) *
        (jordanScaleCal R.p₀ R.q R.p γ)⁻¹ =
      Matrix.fromBlocks (R.J₀ - ((c * γ : ℝ) : ℂ) • 1) 0 0
        (Matrix.blockDiagonal' fun i ↦
          R.lam i • 1 + (γ : ℂ) • (jordanNilpotentBlock R.q R.p i - (c : ℂ) • 1)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    jordanScaleCal_mul_inv R.q R.p hγ,
    jordanScaleCal_mul_closedLHPJordanMatrix_mul_inv R.q R.p R.J₀ R.lam hγ]
  ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
  · by_cases hab : a = b <;> simp [hab]
  · simp
  · simp
  · by_cases h : i = j
    · subst h; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_mul]
      by_cases hab : a = b
      · simp [hab]; ring
      · simp [hab]
    · simp [Matrix.blockDiagonal'_apply, h]

/-- Hurwitz rows of `jordanScaleCal * B_J`. -/
theorem jordanScaleCal_mul_B_inl (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    (jordanScaleCal R.p₀ R.q R.p γ * (R.Tinv * B.map (algebraMap ℝ ℂ))).submatrix Sum.inl id =
      (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) • jordanB0 R := by
  rw [jordanScaleCal_def]; ext a b
  simp [jordanB0, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Imaginary-cluster rows of `jordanScaleCal * B_J`. -/
theorem jordanScaleCal_mul_B_inr (R : ClosedLHPJordanReduction A B) (γ : ℝ) (i : Fin R.s) :
    (jordanScaleCal R.p₀ R.q R.p γ * (R.Tinv * B.map (algebraMap ℝ ℂ))).submatrix
        (fun a ↦ Sum.inr ⟨i, a⟩) id = imagJordanScale R.q R.p i γ * jordanBi R i := by
  rw [jordanScaleCal_def]; ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, id_eq, jordanBi]
  exact sum_sigma_blockDiagonal'_mul (fun k ↦ imagJordanScale R.q R.p k γ)
    (fun x ↦ (R.Tinv * B.map (algebraMap ℝ ℂ)) (Sum.inr x) b) i a

/-- Positive definiteness of congruence-scaled matrix `γ⁻¹ • (L⁻¹ * M * L⁻¹)`. -/
theorem posDef_scaled_aux {α : Type*} [Fintype α] [DecidableEq α]
    {L M : Matrix α α ℂ} {γ : ℝ} (hL_pd : L.PosDef) (hM_pd : M.PosDef) (hγ : 0 < γ) :
    ((γ⁻¹ : ℂ) • (L⁻¹ * M * L⁻¹)).PosDef := by
  have hL_inv_ct : (L⁻¹)ᴴ = L⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hL_pd.isHermitian.eq]
  have hpd := posDef_conjTranspose_mul_mul hM_pd (posDef_mul_inv hL_pd); rw [hL_inv_ct] at hpd
  simpa only [Complex.ofReal_inv] using posDef_real_smul_complex hpd (inv_pos.mpr hγ)

/-- Inversion formula `(γ⁻¹ • (L⁻¹ * M * L⁻¹))⁻¹ = γ • (L * M⁻¹ * L)`. -/
theorem inv_scaled_aux {α : Type*} [Fintype α] [DecidableEq α]
    {L M : Matrix α α ℂ} {γ : ℝ} (hL_pd : L.PosDef) (hM_pd : M.PosDef) (hγ : 0 < γ) :
    ((γ⁻¹ : ℂ) • (L⁻¹ * M * L⁻¹))⁻¹ = (γ : ℂ) • (L * M⁻¹ * L) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hγ.ne'), one_smul]
  calc L⁻¹ * M * L⁻¹ * (L * M⁻¹ * L) = L⁻¹ * (M * (L⁻¹ * L) * M⁻¹) * L := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDef_inv_mul hL_pd, Matrix.mul_one, posDef_mul_inv hM_pd, Matrix.mul_one,
          posDef_inv_mul hL_pd]

section NonemptySmallGain
variable [Nonempty n]

/-- Positive definiteness of `jordanScaledX R γ` for `γ > 0`. -/
theorem posDef_jordanScaledX (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) : (jordanScaledX R γ).PosDef :=
  posDef_scaled_aux (posDef_jordanScaleCal R.q R.p hγ) (posDef_jordanNestedX R hAB hγ) hγ

/-- Positive definiteness of `jordanScaledY R γ` for `γ > 0`. -/
theorem posDef_jordanScaledY (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) : (jordanScaledY R γ).PosDef :=
  posDef_scaled_aux (posDef_jordanScaleCal R.q R.p hγ) (posDef_jordanNestedY R hAB hγ) hγ

/-- Positive definiteness of `jordanScaledP R γ` for `γ > 0`. -/
theorem posDef_jordanScaledP (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) : (jordanScaledP R γ).PosDef :=
  posDef_scaled_aux (posDef_jordanScaleScr R.q R.p hγ) (posDef_jordanNestedP R hAB hγ) hγ

/-- Lyapunov equation for $D_J(\gamma) = X_J(\gamma) - X_J(\gamma) Y_J(\gamma)^{-1} X_J(\gamma)$
in complex Jordan coordinates. -/
theorem jordanNestedD_lyapunov (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let D := jordanNestedX R γ - jordanNestedX R γ * (jordanNestedY R γ)⁻¹ * jordanNestedX R γ
    (J - (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1)ᴴ * D +
        D * (J - (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1) =
      -((2 * γ : ℝ) : ℂ) • jordanNestedX R γ := by
  dsimp only; set J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
  set B_J := R.Tinv * B.map (algebraMap ℝ ℂ); set X := jordanNestedX R γ
  set Yinv := (jordanNestedY R γ)⁻¹; set Z := X * Yinv * X
  have hX_ct : Xᴴ = X := (isHermitian_jordanNestedX R γ).eq
  have hXinv_ct : (X⁻¹)ᴴ = X⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hX_ct]
  have hY_lyap : (J + B_J * B_Jᴴ * X + ((γ / 2 : ℝ) : ℂ) • 1) * Yinv +
      Yinv * (J + B_J * B_Jᴴ * X + ((γ / 2 : ℝ) : ℂ) • 1)ᴴ = B_J * B_Jᴴ :=
    inv_jordanNestedY_lyapunov R hAB hγ
  have hF_eq : J + B_J * B_Jᴴ * X + ((γ / 2 : ℝ) : ℂ) • 1 =
      (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1 - X⁻¹ * Jᴴ * X := by
    rw [jordan_add_mul_jordanNestedX_eq R hAB hγ]
    ext a b; simp [Complex.ofReal_div, Complex.ofReal_mul]; ring
  have hF_ct : ((((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1 - X⁻¹ * Jᴴ * X)ᴴ =
      (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1 - X * J * X⁻¹ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX_ct, hXinv_ct]; simp [Matrix.mul_assoc]
  rw [hF_eq, hF_ct] at hY_lyap
  have hZ_eq : Jᴴ * Z + Z * J - ((3 * γ : ℝ) : ℂ) • Z = -(X * B_J * B_Jᴴ * X) := by
    have hmul := congrArg (fun M ↦ X * M * X) hY_lyap
    have h1 : X * (((((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1 - X⁻¹ * Jᴴ * X) * Yinv) * X =
        (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • Z - Jᴴ * Z := by
      rw [← Matrix.mul_assoc X, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]; congr 1
      calc X * (X⁻¹ * Jᴴ * X) * Yinv * X = (X * X⁻¹) * Jᴴ * Z := by simp only [Z, Matrix.mul_assoc]
        _ = Jᴴ * Z := by rw [posDef_mul_inv (posDef_jordanNestedX R hAB hγ), Matrix.one_mul]
    have h2 : X * (Yinv * ((((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1 - X * J * X⁻¹)) * X =
        (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • Z - Z * J := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc X * (Yinv * (X * J * X⁻¹)) * X = Z * J * (X⁻¹ * X) := by simp only [Z, Matrix.mul_assoc]
        _ = Z * J := by rw [posDef_inv_mul (posDef_jordanNestedX R hAB hγ), Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2] at hmul
    have hneg := congrArg Neg.neg hmul
    rw [show -((((3 / 2 : ℝ) * γ : ℝ) : ℂ) • Z - Jᴴ * Z +
        ((((3 / 2 : ℝ) * γ : ℝ) : ℂ) • Z - Z * J)) = Jᴴ * Z + Z * J - ((3 * γ : ℝ) : ℂ) • Z by
      ext a b; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; push_cast; ring] at hneg
    simpa only [Matrix.mul_assoc] using hneg
  have hX_rearr : Jᴴ * X + X * J - (γ : ℂ) • X = -(X * B_J * B_Jᴴ * X) := by
    have hv := jordanNestedX_ple R hAB hγ
    ext a b; have h := congrFun (congrFun hv a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢; linear_combination h
  have hsub : Jᴴ * (X - Z) + (X - Z) * J - ((3 * γ : ℝ) : ℂ) • (X - Z) =
      -((2 * γ : ℝ) : ℂ) • X := by
    have hd := congrArg₂ (· - ·) hX_rearr hZ_eq; rw [sub_self] at hd
    ext a b; have hv := congrFun (congrFun hd a) b
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hv ⊢
    push_cast at hv ⊢; linear_combination hv
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub (X - Z),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← hsub]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Coupled Riccati identity in scaled coordinates for `jordanScaledP R γ`. -/
theorem jordanScaledP_riccati_scaled (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let Jt := Matrix.fromBlocks R.J₀ 0 0
      (Matrix.blockDiagonal' fun i ↦ R.lam i • 1 + (γ : ℂ) • jordanNilpotentBlock R.q R.p i)
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    let S := (Real.sqrt γ : ℂ) •
      (jordanScaleCal R.p₀ R.q R.p γ * (jordanScaleScr R.p₀ R.q R.p γ)⁻¹)
    Jtᴴ * jordanScaledP R γ + jordanScaledP R γ * Jt -
      (γ : ℂ) • (jordanScaledP R γ * (jordanScaleScr R.p₀ R.q R.p γ * B_J) *
        (jordanScaleScr R.p₀ R.q R.p γ * B_J)ᴴ * jordanScaledP R γ) =
      -(Sᴴ * (jordanScaledX R γ + jordanScaledY R γ) * S) := by
  dsimp only; set Ls := jordanScaleScr R.p₀ R.q R.p γ; set Lc := jordanScaleCal R.p₀ R.q R.p γ
  set J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p; set B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hLs_ct : Lsᴴ = Ls := conjTranspose_jordanScaleScr R.q R.p γ
  have hLs_inv_ct : (Ls⁻¹)ᴴ = Ls⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hLs_ct]
  have hLs_inv : Ls⁻¹ * Ls = 1 := posDef_inv_mul (posDef_jordanScaleScr R.q R.p hγ)
  have hLs_mul : Ls * Ls⁻¹ = 1 := jordanScaleScr_mul_inv (p₀ := R.p₀) R.q R.p hγ
  have hLc_ct : Lcᴴ = Lc := conjTranspose_jordanScaleCal R.q R.p γ
  have hLc_inv : Lc⁻¹ * Lc = 1 := posDef_inv_mul (posDef_jordanScaleCal R.q R.p hγ)
  have hJ_scr : Ls * J * Ls⁻¹ = Matrix.fromBlocks R.J₀ 0 0
      (Matrix.blockDiagonal' fun i ↦ R.lam i • 1 + (γ : ℂ) • jordanNilpotentBlock R.q R.p i) := by
    dsimp only [Ls, J]
    rw [inv_jordanScaleScr_eq_fromBlocks R.q R.p hγ, jordanScaleScr_def, closedLHPJordanMatrix_def]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one]
    congr 1; rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal'
      (funext fun i ↦ imagJordanScale_mul_imagJordanBlock_mul_inv R.q R.p R.lam i hγ)
  have hconj := congrArg (fun M ↦ (γ⁻¹ : ℂ) • (Ls⁻¹ * M * Ls⁻¹)) (jordanNestedP_riccati R hAB hγ)
  rw [← hJ_scr, jordanScaledP_def]
  have h12 : (Ls * J * Ls⁻¹)ᴴ * ((γ⁻¹ : ℂ) • (Ls⁻¹ * jordanNestedP R γ * Ls⁻¹)) +
      ((γ⁻¹ : ℂ) • (Ls⁻¹ * jordanNestedP R γ * Ls⁻¹)) * (Ls * J * Ls⁻¹) =
      (γ⁻¹ : ℂ) • (Ls⁻¹ * (Jᴴ * jordanNestedP R γ + jordanNestedP R γ * J) * Ls⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      jordan_sylvester_conj_left hLs_ct hLs_inv hLs_mul]
  have h3 : (γ : ℂ) • (((γ⁻¹ : ℂ) • (Ls⁻¹ * jordanNestedP R γ * Ls⁻¹)) * (Ls * B_J) *
        (Ls * B_J)ᴴ * ((γ⁻¹ : ℂ) • (Ls⁻¹ * jordanNestedP R γ * Ls⁻¹))) =
      (γ⁻¹ : ℂ) • (Ls⁻¹ * (jordanNestedP R γ * B_J * B_Jᴴ * jordanNestedP R γ) * Ls⁻¹) := by
    rw [Matrix.conjTranspose_mul, hLs_ct]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_assoc (γ : ℂ), mul_inv_cancel₀ hγ0, one_mul]; congr 1
    calc _ = Ls⁻¹ * jordanNestedP R γ * (Ls⁻¹ * Ls) * B_J * B_Jᴴ * (Ls * Ls⁻¹) *
            jordanNestedP R γ * Ls⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLs_inv, hLs_mul, Matrix.mul_one, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
  have h4 : (γ⁻¹ : ℂ) • (Ls⁻¹ * -((γ : ℂ) • (jordanNestedX R γ + jordanNestedY R γ)) * Ls⁻¹) =
      -(((Real.sqrt γ : ℂ) • (Lc * Ls⁻¹))ᴴ * (jordanScaledX R γ + jordanScaledY R γ) *
        ((Real.sqrt γ : ℂ) • (Lc * Ls⁻¹))) := by
    have hXY : jordanScaledX R γ + jordanScaledY R γ =
        (γ⁻¹ : ℂ) • (Lc⁻¹ * (jordanNestedX R γ + jordanNestedY R γ) * Lc⁻¹) := by
      simp only [jordanScaledX_def, jordanScaledY_def, Lc, Matrix.mul_add, Matrix.add_mul, smul_add]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hLc_ct, hLs_inv_ct, hXY]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      smul_smul, Complex.star_def, Complex.conj_ofReal]
    have hsq2 : (Real.sqrt γ : ℂ) * ((γ⁻¹ : ℂ) * (Real.sqrt γ : ℂ)) = 1 := by
      rw [mul_comm (γ⁻¹ : ℂ), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ.le,
        mul_inv_cancel₀ hγ0]
    rw [inv_mul_cancel₀ hγ0, one_smul, hsq2, one_smul]; congr 1
    calc Ls⁻¹ * (jordanNestedX R γ + jordanNestedY R γ) * Ls⁻¹
        = Ls⁻¹ * (Lc * Lc⁻¹) * (jordanNestedX R γ + jordanNestedY R γ) * (Lc⁻¹ * Lc) * Ls⁻¹ := by
          rw [jordanScaleCal_mul_inv R.q R.p hγ, hLc_inv, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h12, h3, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, hconj, h4]

end NonemptySmallGain
end SmallGainIdentities
end Papers.arxiv_2609_07281
