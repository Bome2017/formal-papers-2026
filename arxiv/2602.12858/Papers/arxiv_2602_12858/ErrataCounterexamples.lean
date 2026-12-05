module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Felski, Andreas Fring, "Conformal
   bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator",
   arXiv:2602.12858 (v1), https://arxiv.org/abs/2602.12858. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12858.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2602.12858v1`

Provides concrete, compiling counterexamples on genuine phase-space vectors and trajectories
demonstrating the four printed formula discrepancies in
`ConformalbiH.tex` (`arXiv:2602.12858v1`), accompanying
`README.md#formalization-notes`.

## Main declarations

- `counterexample_eq16_conformal_flow_and_invariance`: disproves Eq. (16) (`hamiltonianPU2Printed`)
  both for the conformal Hamiltonian flow `f(q⃗) J₂ · ∇ℋ₂ = v⃗` and for invariance `X₁(ℋ₂) = 0`.
- `counterexample_eq24_fordy_reduction`: disproves Eq. (24) (`hhFourthOrderResidualPrinted`)
  on a constant equilibrium solution of the generalised Hénon-Heiles system with `β̃ ≠ 0`.
- `counterexample_eq31_second_integral_ode`: disproves Eq. (31) (the fourth-order ODE from
  `ℋ₂ = K` omitting the `-8 ẋ (x⃛ + α̃ ẋ - 12 x ẋ)` term) on a genuine trajectory jet.
- `counterexample_eq28_hh_symmetry_commutator`: disproves Eq. (28) (`hhSymmetryX2Printed`)
  by showing `[X₁, X₂Printed] ≠ 0` and `X₂Printed(ℋ₁) ≠ 0`.

## Source correspondence

- `ConformalbiH.tex`: Eq. (16) (lines 262–263), Eq. (24)
  (line 390), Eq. (31) (lines 453–456), and Eq. (28) (line 472).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_12858

/-- Explicit gradient of the as-printed second PU Hamiltonian `hamiltonianPU2Printed` on
`Fin 4 → ℝ`. -/
def gradHamiltonianPU2Printed (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.β * x 2 + p.g * (2 * x 0 ^ 2 * p.β + 2 * x 0 * p.α * x 2 + (2 / 3) * x 2 ^ 2 +
      2 * x 1 * x 3) + p.g ^ 2 * ((4 / 3) * p.E * x 0 + 2 * x 0 ^ 3 * p.α +
      (10 / 3) * x 0 * x 1 ^ 2 + (10 / 3) * x 0 ^ 2 * x 2) + p.g ^ 3 * (20 / 9) * x 0 ^ 4,
    p.β * x 1 + p.g * (-(2 / 3) * x 1 * x 2 + 2 * x 0 * x 3) + (10 / 3) * p.g ^ 2 * x 0 ^ 2 * x 1,
    -p.α * x 2 - x 0 * p.β + p.g * ((2 / 3) * p.E + x 0 ^ 2 * p.α - (1 / 3) * x 1 ^ 2 +
      (4 / 3) * x 0 * x 2) + (10 / 9) * p.g ^ 2 * x 0 ^ 3,
    -x 3 + 2 * p.g * x 0 * x 1]

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private lemma hasFDerivAt_coord (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_hamiltonianPU2Printed (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (hamiltonianPU2Printed p)
      (∑ i : Fin 4, gradHamiltonianPU2Printed p x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) x := by
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have h2 := hasFDerivAt_coord 2 x
  have h3 := hasFDerivAt_coord 3 x
  have hraw :=
    (((((((((h1.pow 2).const_mul p.β).const_mul (1 / 2)).sub
      (((h2.pow 2).const_mul p.α).const_mul (1 / 2))).sub ((h3.pow 2).const_mul (1 / 2))).sub
      ((h0.const_mul p.β).mul h2)).add
      ((((((((((h0.pow 3).const_mul 2).const_mul p.β).const_mul (1 / 3)).add
        (h2.const_mul (2 * p.E / 3))).add (((h0.pow 2).const_mul p.α).mul h2)).sub
        (((h1.pow 2).mul h2).const_mul (1 / 3))).add
        ((((h0.const_mul 2).mul (h2.pow 2)).const_mul (1 / 3)).add
          (((h0.const_mul 2).mul h1).mul h3))).const_mul p.g))).add
      ((((((h0.pow 2).const_mul (2 * p.E / 3)).add
        (((h0.pow 4).const_mul p.α).const_mul (1 / 2))).add
        (((h0.pow 2).const_mul (5 / 3)).mul (h1.pow 2))).add
        ((((h0.pow 3).const_mul 10).mul h2).const_mul (1 / 9))).const_mul (p.g ^ 2))).add
      ((h0.pow 5).const_mul (p.g ^ 3 * (4 / 9))))
  refine (hraw.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hamiltonianPU2Printed_def]
    ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      gradHamiltonianPU2Printed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_four, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : ((fun y : Fin 4 → ℝ ↦ 2 * y 0) * fun y : Fin 4 → ℝ ↦ y 1) x = 2 * x 0 * x 1 := rfl
    rw [hmul]
    ring

/-- **Counterexample to Eq. (16) (`arXiv:2602.12858v1`, lines 262–263)**:
At `p = ⟨1, 1, 1, 0⟩` (`α = 1, β = 1, g = 1, E = 0`) and `x = ![1, 1, 0, 0]`, the as-printed
second Hamiltonian `hamiltonianPU2Printed` (which carries `+` instead of `-` on the `g²` block)
fails both the conformal Hamiltonian flow equation `f(x) J₂(x) · ∇ℋ₂Printed(x) = v⃗(x)` and
conservation along the flow `X₁(ℋ₂Printed)(x) = 0`. -/
theorem counterexample_eq16_conformal_flow_and_invariance :
    let p₁ : PUParams := ⟨1, 1, 1, 0⟩
    let x₁ : Fin 4 → ℝ := ![1, 1, 0, 0]
    puConformalFactor p₁ x₁ •
      ((puPoissonJ2 p₁ x₁).mulVec
        (fun i ↦ fderiv ℝ (hamiltonianPU2Printed p₁) x₁ (Pi.single i 1))) ≠
      puVectorField p₁ x₁ ∧
    fderiv ℝ (hamiltonianPU2Printed p₁) x₁ (puSymmetryX1 p₁ x₁) ≠ 0 := by
  dsimp only
  have hf : ∀ i : Fin 4,
      fderiv ℝ (hamiltonianPU2Printed ⟨1, 1, 1, 0⟩) ![1, 1, 0, 0] (Pi.single i 1) =
        gradHamiltonianPU2Printed ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0] i := by
    intro i
    rw [(hasFDerivAt_hamiltonianPU2Printed ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0]).fderiv]
    fin_cases i <;> simp [Fin.sum_univ_four]
  have hf1 :
      fderiv ℝ (hamiltonianPU2Printed ⟨1, 1, 1, 0⟩) ![1, 1, 0, 0]
          (puSymmetryX1 ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0]) =
        ∑ i : Fin 4, gradHamiltonianPU2Printed ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0] i *
          puSymmetryX1 ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0] i := by
    rw [(hasFDerivAt_hamiltonianPU2Printed ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0]).fderiv]
    simp [Fin.sum_univ_four]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hf] at h0
    rw [puConformalFactor_def, puPoissonJ2_def] at h0
    simp only [gradHamiltonianPU2Printed, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, puVectorField_zero, smul_eq_mul] at h0
    norm_num at h0
  · rw [hf1]
    simp only [Fin.sum_univ_four, gradHamiltonianPU2Printed, puSymmetryX1_def,
      puVectorField_zero, puVectorField_one, puVectorField_two, puVectorField_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- **Counterexample to Eq. (24) (`arXiv:2602.12858v1`, line 390)**:
For `p = ⟨6, 1, -1, 6⟩` (`α̃ = 6, β̃ = 1, g₁ = -1, g₂ = 6`) and the constant equilibrium solution
`x(t) = 1, y(t) = 0` of Eq. (23) with energy `E = hamiltonianHH p 1 0 0 0 = 1`,
`(x, y)` solves `ẍ + α̃ x - g₂ x² + g₁ y² = 0` and `ÿ + β̃ y + 2 g₁ x y = 0` identically,
yet the as-printed residual `hhFourthOrderResidualPrinted p E 1 0 0 0 = -23 ≠ 0`
(whereas the corrected `hhFourthOrderResidual p E 1 0 0 0 = 0`). -/
theorem counterexample_eq24_fordy_reduction :
    let p : HHParams := ⟨6, 1, -1, 6⟩
    let E : ℝ := hamiltonianHH p 1 0 0 0
    (0 : ℝ) + p.αTilde * 1 - p.g₂ * 1 ^ 2 + p.g₁ * 0 ^ 2 = 0 ∧
    (0 : ℝ) + p.βTilde * 0 + 2 * p.g₁ * 1 * 0 = 0 ∧
    hhFourthOrderResidualPrinted p E 1 0 0 0 ≠ 0 ∧
    hhFourthOrderResidual p E 1 0 0 0 = 0 := by
  dsimp only
  rw [hamiltonianHH_def, hhFourthOrderResidualPrinted_def, hhFourthOrderResidual_def]
  norm_num

/-- **Counterexample to Eq. (31) (`arXiv:2602.12858v1`, lines 453–456)**:
At `α̃ = 0, β̃ = 0` and `(x, y, ẋ, ẏ) = (0, 1, 1, 1)` on an integrable Hénon-Heiles trajectory
(`g₁ = -1, g₂ = 6`), we have `ẍ = 6 x² + y² - α̃ x = 1`, `ÿ = 2 x y - β̃ y = 0`,
`x⁽⁴⁾ = 12 ẋ² + 12 x ẍ + 2 ẏ² + 2 y ÿ - α̃ ẍ = 14`, and `K = ℋ₂(0, 1, 1, 1) = -3`, yet the
printed left-hand side of Eq. (31) evaluates to `-16 ≠ 0`. -/
theorem counterexample_eq31_second_integral_ode :
    let αTilde : ℝ := 0
    let βTilde : ℝ := 0
    let z : Fin 4 → ℝ := ![0, 1, 1, 1]
    let ddx : ℝ := 6 * z 0 ^ 2 + z 1 ^ 2 - αTilde * z 0
    let ddy : ℝ := 2 * z 0 * z 1 - βTilde * z 1
    let ddddx : ℝ := 12 * z 2 ^ 2 + 12 * z 0 * ddx + 2 * z 3 ^ 2 + 2 * z 1 * ddy - αTilde * ddx
    let K : ℝ := hh2Hamiltonian αTilde βTilde z
    ddddx * (αTilde - 4 * βTilde) + 2 * (K - 6 * z 2 ^ 2 * (αTilde - 4 * βTilde)) +
      z 0 ^ 3 * (56 * αTilde - 96 * βTilde) +
      z 0 ^ 2 * (96 * βTilde ^ 2 - 6 * αTilde ^ 2 - 8 * αTilde * βTilde) +
      80 * z 0 ^ 2 * ddx + (αTilde ^ 2 - 16 * βTilde ^ 2) * ddx +
      z 0 * (64 * βTilde - 28 * αTilde) * ddx +
      4 * αTilde * βTilde * z 0 * (αTilde - 4 * βTilde) - 10 * ddx ^ 2 - 120 * z 0 ^ 4 ≠ 0 := by
  dsimp only
  rw [hh2Hamiltonian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- **Counterexample to Eq. (28) (`arXiv:2602.12858v1`, line 472)**:
At `α̃ = 0, β̃ = 0` and `z = ![1, 1, 0, 2]`, the as-printed second symmetry generator
`hhSymmetryX2Printed` (carrying a spurious extra factor `ẏ` in its `∂_y`-component) fails both
`[X₁, X₂Printed](z) = 0` and `X₂Printed(ℋ₁)(z) = 0`. -/
theorem counterexample_eq28_hh_symmetry_commutator :
    let z : Fin 4 → ℝ := ![1, 1, 0, 2]
    VectorField.lieBracket ℝ (hhSymmetryX1 0 0) (hhSymmetryX2Printed 0 0) z ≠ 0 ∧
    fderiv ℝ (hh1Hamiltonian 0 0) z (hhSymmetryX2Printed 0 0 z) ≠ 0 := by
  dsimp only
  have hH1 : HasFDerivAt (hh1Hamiltonian 0 0)
      (∑ i : Fin 4,
        (![(-6 : ℝ) * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2, -2 * (1 : ℝ) * 1, 0, 2] : Fin 4 → ℝ) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) ![1, 1, 0, 2] := by
    have h0 := hasFDerivAt_coord 0 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h1 := hasFDerivAt_coord 1 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h2 := hasFDerivAt_coord 2 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h3 := hasFDerivAt_coord 3 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have hraw :=
      ((((((h2.pow 2).const_mul (1 / 2)).add ((h3.pow 2).const_mul (1 / 2))).add
        ((h0.pow 2).const_mul (0 / 2))).add ((h1.pow 2).const_mul (0 / 2))).sub
        ((h0.pow 3).const_mul 2)).sub (h0.mul (h1.pow 2))
    refine (hraw.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hh1Hamiltonian_def]
      ring
    · ext v
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_four, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
  have hX1 : HasFDerivAt (hhSymmetryX1 0 0)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        (![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![12, 2, 0, 0], ![2, 2, 0, 0]] i) 0 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![12, 2, 0, 0], ![2, 2, 0, 0]] i) 1 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
        (![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![12, 2, 0, 0], ![2, 2, 0, 0]] i) 2 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 +
        (![(![0, 0, 1, 0] : Fin 4 → ℝ), ![0, 0, 0, 1], ![12, 2, 0, 0], ![2, 2, 0, 0]] i) 3 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3) ![1, 1, 0, 2] := by
    have h0 := hasFDerivAt_coord 0 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h1 := hasFDerivAt_coord 1 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h2 := hasFDerivAt_coord 2 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h3 := hasFDerivAt_coord 3 (![1, 1, 0, 2] : Fin 4 → ℝ)
    rw [hasFDerivAt_pi]
    refine forall_fin4 ?_ ?_ ?_ ?_
    · refine (h2.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX1_def]
      · ext v; simp
    · refine (h3.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX1_def]
      · ext v; simp
    · have hraw := (((h0.pow 2).const_mul 6).add (h1.pow 2)).sub (h0.const_mul 0)
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX1_def]
      · ext v; simp [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hraw := ((h0.mul h1).const_mul 2).sub (h1.const_mul 0)
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX1_def]; ring
      · ext v; simp [smul_eq_mul]; ring
  have hX2 : HasFDerivAt (hhSymmetryX2Printed 0 0)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        (![(![0, 4, 0, 2] : Fin 4 → ℝ), ![-16, 0, 4, -16], ![4, 8, 0, 8], ![8, 10, -4, 0]] i)
            0 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (![(![0, 4, 0, 2] : Fin 4 → ℝ), ![-16, 0, 4, -16], ![4, 8, 0, 8], ![8, 10, -4, 0]] i)
            1 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
        (![(![0, 4, 0, 2] : Fin 4 → ℝ), ![-16, 0, 4, -16], ![4, 8, 0, 8], ![8, 10, -4, 0]] i)
            2 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 +
        (![(![0, 4, 0, 2] : Fin 4 → ℝ), ![-16, 0, 4, -16], ![4, 8, 0, 8], ![8, 10, -4, 0]] i)
            3 •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3) ![1, 1, 0, 2] := by
    have h0 := hasFDerivAt_coord 0 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h1 := hasFDerivAt_coord 1 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h2 := hasFDerivAt_coord 2 (![1, 1, 0, 2] : Fin 4 → ℝ)
    have h3 := hasFDerivAt_coord 3 (![1, 1, 0, 2] : Fin 4 → ℝ)
    rw [hasFDerivAt_pi]
    refine forall_fin4 ?_ ?_ ?_ ?_
    · have hraw := ((h2.const_mul 0).add (h1.mul h3)).const_mul 2
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX2Printed_def]
      · ext v; simp [smul_eq_mul]; ring
    · have hraw := (((h1.mul h2).const_mul 2).add
        ((((hasFDerivAt_const (0 : ℝ) (![1, 1, 0, 2] : Fin 4 → ℝ)).sub
          (hasFDerivAt_const (0 : ℝ) (![1, 1, 0, 2] : Fin 4 → ℝ))).sub
          (h0.const_mul 4)).mul h3)).mul h3
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, hhSymmetryX2Printed_def,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · ext v
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          smul_eq_mul, zero_apply]
        ring
    · have hraw := ((h0.mul ((((h1.pow 2).const_mul 2).add
        ((h0.const_mul 6).const_mul 0)).sub
          (hasFDerivAt_const (0 : ℝ) (![1, 1, 0, 2] : Fin 4 → ℝ)))).add
        (h3.pow 2)).const_mul 2
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp [hhSymmetryX2Printed_def]
      · ext v
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, zero_apply]
        ring
    · have hraw := ((((((h0.pow 2).const_mul 4).add ((h1.pow 2).const_mul 2)).sub
        (hasFDerivAt_const (0 : ℝ) (![1, 1, 0, 2] : Fin 4 → ℝ))).add
        (hasFDerivAt_const (0 : ℝ) (![1, 1, 0, 2] : Fin 4 → ℝ))).mul h1).sub
        ((h2.mul h3).const_mul 2)
      refine (hraw.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
      · simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, hhSymmetryX2Printed_def,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        ring
      · ext v
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, zero_apply]
        ring
  refine ⟨?_, ?_⟩
  · intro h
    have h1c := congr_fun h 1
    rw [VectorField.lieBracket_eq] at h1c
    dsimp only at h1c
    rw [hX1.fderiv, hX2.fderiv] at h1c
    simp only [Pi.sub_apply, Pi.zero_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hhSymmetryX1_def, hhSymmetryX2Printed_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hhVectorField_zero, hhVectorField_one,
      hhVectorField_two, hhVectorField_three, smul_eq_mul] at h1c
    norm_num at h1c
  · rw [hH1.fderiv]
    simp only [Fin.sum_univ_four, hhSymmetryX2Printed_def, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    norm_num

end Papers.arxiv_2602_12858
end
