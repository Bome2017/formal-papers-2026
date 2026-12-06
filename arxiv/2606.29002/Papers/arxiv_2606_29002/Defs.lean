module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelo, Yingda Cheng,
   "Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
   Equation", arXiv:2606.29002, https://arxiv.org/abs/2606.29002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.CompanionStability
public import PaperLib.NumericalAnalysis.Quadrature.Gregory

/-!
# Core Definitions for Gregory Nested Picard Iteration Schemes (`arXiv:2606.29002`)

Core definitions and definitional/simp API for the Gregory nested Picard iteration (NPI) time
integrators, Gaussian vs. Gregory evaluation-count recurrences, and single-qubit stability model
introduced in Jiuhua Hu, Daniel Appelö, and Yingda Cheng, *Gregory Nested Picard Iteration Schemes
for Open Quantum Systems Governed by the Lindblad Equation* (`arXiv:2606.29002`).

## Main declarations

- **Time grid & Gregory quadrature**: `gregorySteps`, `gregoryNodes`, `gridTime`,
  `gregoryWeightedSum`.
- **Gregory NPI schemes (Section 4)**: `gregoryNpiPicardStep`, `gregoryNpiCompactPicardStep`,
  `gregoryNpiOfflineBase`, `gregoryNpiIterateGeneral`, `gregoryNpiIterateCompact`,
  `gregoryNpiStep`, `gregoryNpiRenormalizedStep`.
- **Complexity recurrences (Section 3.1)**: `gaussianNpiNodesWith`, `gaussianNpiFlowEvalsWith`,
  `gregoryNpiFlowEvals`.
- **Single-qubit stability model (Section 5 & Appendices A–B)**: `qubitTestHamiltonian`,
  `qubitJumpRelax`, `qubitJumpDephase`, `qubitTestJ`, `qubitTestA`, `flowFactorOrder2`,
  `magnusParamD`, `flowFactorOrder4`, `qubitFlowApprox`, `vec2`, `matP`, `matQUL`, `matQL`,
  `gregoryStabilityB`, `gregoryStabilityPoly`.

## Source correspondence

`main.tex` (`arXiv:2606.29002`):
- Section 2.2: `gridTime`,
  `gregorySteps`, `gregoryNodes`, `gregoryWeightedSum`.
- Section 3.1: `gaussianNpiNodesWith`, `gaussianNpiFlowEvalsWith`.
- Section 4:
  `gregoryNpiPicardStep`, `gregoryNpiCompactPicardStep`, `gregoryNpiOfflineBase`,
  `gregoryNpiIterateGeneral`, `gregoryNpiIterateCompact`, `gregoryNpiStep`,
  `gregoryNpiRenormalizedStep`, `gregoryNpiFlowEvals`.
- Section 5: `qubitTestHamiltonian`, `qubitJumpRelax`,
  `qubitJumpDephase`, `qubitTestJ`, `qubitTestA`, `flowFactorOrder2`, `magnusParamD`,
  `flowFactorOrder4`, `qubitFlowApprox`, `vec2`, `matP`, `matQUL`, `matQL`.
- Theorems 5.1 and 5.2 (`main.tex:767-816`): `gregoryStabilityB`, `gregoryStabilityPoly`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Matrix Polynomial

namespace Papers.arxiv_2606_29002

/-! ### 1. Time Grid and Classical Gregory Quadrature Summation -/

/-- Number of substeps `N_q^{(p)} = 2p - 3` in a Gregory macro-step of order `p ≥ 2`. -/
@[expose, nolint defsWithUnderscore]
def gregorySteps (p : ℕ) : ℕ := 2 * p - 3

theorem gregorySteps_def (p : ℕ) : gregorySteps p = 2 * p - 3 := rfl

/-- Number of Gregory quadrature nodes `N_q^{(p)} + 1 = 2p - 2` for order `p ≥ 2`. -/
@[expose, nolint defsWithUnderscore]
def gregoryNodes (p : ℕ) : ℕ := 2 * p - 2

theorem gregoryNodes_def (p : ℕ) : gregoryNodes p = 2 * p - 2 := rfl

lemma gregoryNodes_eq_steps_add_one {p : ℕ} (hp : 2 ≤ p) :
    gregoryNodes p = gregorySteps p + 1 := by
  rw [gregoryNodes_def, gregorySteps_def]; omega

/-- Equispaced grid point `t^n = n Δt`. -/
@[expose, nolint defsWithUnderscore]
def gridTime (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt

theorem gridTime_def (dt : ℝ) (n : ℕ) : gridTime dt n = (n : ℝ) * dt := rfl

@[simp, grind =] theorem gridTime_zero (dt : ℝ) : gridTime dt 0 = 0 := by
  simp [gridTime]

/-- Weighted Gregory quadrature sum `Δt ∑_{j=0}^{2p-3} ω_j^{(p)} g(j)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryWeightedSum (p : ℕ) (dt : ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑ j : Fin (gregoryNodes p), ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) * g j.1

theorem gregoryWeightedSum_def (p : ℕ) (dt : ℝ) (g : ℕ → ℂ) :
    gregoryWeightedSum p dt g =
      ∑ j : Fin (gregoryNodes p), ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) * g j.1 := rfl

/-! ### 2. Gregory Nested Picard Iteration (NPI) Schemes -/

section GregoryNPI

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Single inner Picard update with explicit terminal flow matrix `U_end`:
`X ↦ ρ_tilde + ω_end * Δt • (U_end * ℒ_L(X) * U_end†)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiPicardStep (L : α → Matrix ι ι ℂ) (U_end : Matrix ι ι ℂ)
    (dt ω_end : ℝ) (ρ_tilde X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρ_tilde + ((ω_end * dt : ℝ) : ℂ) • (U_end * QuantumInformation.lindbladJumpOp L X * U_endᴴ)

theorem gregoryNpiPicardStep_def (L : α → Matrix ι ι ℂ) (U_end : Matrix ι ι ℂ)
    (dt ω_end : ℝ) (ρ_tilde X : Matrix ι ι ℂ) :
    gregoryNpiPicardStep L U_end dt ω_end ρ_tilde X =
      ρ_tilde + ((ω_end * dt : ℝ) : ℂ) • (U_end * QuantumInformation.lindbladJumpOp L X * U_endᴴ) :=
  rfl

/-- Compact inner Picard update (Algorithm 1, line 4, `main.tex:533-569`):
`X ↦ ρ_tilde + ω_end * Δt • ℒ_L(X)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiCompactPicardStep (L : α → Matrix ι ι ℂ)
    (dt ω_end : ℝ) (ρ_tilde X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρ_tilde + ((ω_end * dt : ℝ) : ℂ) • QuantumInformation.lindbladJumpOp L X

theorem gregoryNpiCompactPicardStep_def (L : α → Matrix ι ι ℂ)
    (dt ω_end : ℝ) (ρ_tilde X : Matrix ι ι ℂ) :
    gregoryNpiCompactPicardStep L dt ω_end ρ_tilde X =
      ρ_tilde + ((ω_end * dt : ℝ) : ℂ) • QuantumInformation.lindbladJumpOp L X := rfl

/-- Offline history accumulation term `\tilde{\rho}^{n+N_q^{(p)}}`:
`U_0 ρ^n U_0† + Δt ∑_{j=0}^{N_q^{(p)}-1} ω_j^{(p)} U_j ℒ_L(ρ^{n+j}) U_j†`,
where `U j` approximates `U^{(p)}(t^{n+N_q^{(p)}}, t^{n+j})`. Returns `0` when `p < 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiOfflineBase (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if hp : 2 ≤ p then
    let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
    U 0 * ρ_hist i₀ * (U 0)ᴴ +
      ∑ j : Fin (gregorySteps p),
        ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
          (U j.1 * QuantumInformation.lindbladJumpOp L (ρ_hist j) * (U j.1)ᴴ)
  else 0

theorem gregoryNpiOfflineBase_def (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiOfflineBase L U p dt ρ_hist =
      if hp : 2 ≤ p then
        let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
        U 0 * ρ_hist i₀ * (U 0)ᴴ +
          ∑ j : Fin (gregorySteps p),
            ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
              (U j.1 * QuantumInformation.lindbladJumpOp L (ρ_hist j) * (U j.1)ᴴ)
      else 0 := rfl

/-- `k`-th inner Picard iterate `\rho^{n+N_q^{(p)}, k}` with general terminal flow `U (N_q^{(p)})`.
Returns `0` when `p < 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiIterateGeneral (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 =>
      if hp : 2 ≤ p then
        ρ_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩
      else 0
  | k + 1 =>
      gregoryNpiPicardStep L (U (gregorySteps p)) dt
        (Quadrature.gregoryWeight p (gregorySteps p))
        (gregoryNpiOfflineBase L U p dt ρ_hist)
        (gregoryNpiIterateGeneral L U p dt ρ_hist k)

@[simp, grind =] theorem gregoryNpiIterateGeneral_zero (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiIterateGeneral L U p dt ρ_hist 0 =
      if hp : 2 ≤ p then
        ρ_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩
      else 0 := rfl

@[simp, grind =] theorem gregoryNpiIterateGeneral_succ (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ)
    (k : ℕ) :
    gregoryNpiIterateGeneral L U p dt ρ_hist (k + 1) =
      gregoryNpiPicardStep L (U (gregorySteps p)) dt
        (Quadrature.gregoryWeight p (gregorySteps p))
        (gregoryNpiOfflineBase L U p dt ρ_hist)
        (gregoryNpiIterateGeneral L U p dt ρ_hist k) := rfl

/-- `k`-th compact inner Picard iterate (Algorithm 1, `main.tex:533-569`).
Returns `0` when `p < 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiIterateCompact (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 =>
      if hp : 2 ≤ p then
        ρ_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩
      else 0
  | k + 1 =>
      gregoryNpiCompactPicardStep L dt
        (Quadrature.gregoryWeight p (gregorySteps p))
        (gregoryNpiOfflineBase L U p dt ρ_hist)
        (gregoryNpiIterateCompact L U p dt ρ_hist k)

@[simp, grind =] theorem gregoryNpiIterateCompact_zero (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiIterateCompact L U p dt ρ_hist 0 =
      if hp : 2 ≤ p then
        ρ_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩
      else 0 := rfl

@[simp, grind =] theorem gregoryNpiIterateCompact_succ (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ)
    (k : ℕ) :
    gregoryNpiIterateCompact L U p dt ρ_hist (k + 1) =
      gregoryNpiCompactPicardStep L dt
        (Quadrature.gregoryWeight p (gregorySteps p))
        (gregoryNpiOfflineBase L U p dt ρ_hist)
        (gregoryNpiIterateCompact L U p dt ρ_hist k) := rfl

/-- Single macro-step output `\rho^{n+N_q^{(p)}, p}` of the Gregory NPI scheme
(Algorithm 1, `main.tex:533-569`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiStep (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  gregoryNpiIterateCompact L U p dt ρ_hist p

theorem gregoryNpiStep_def (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiStep L U p dt ρ_hist = gregoryNpiIterateCompact L U p dt ρ_hist p := rfl

/-- Trace-renormalized Gregory NPI update `\rho^{n+N_q^{(p)}} / \mathrm{Tr}(\rho^{n+N_q^{(p)}})`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiRenormalizedStep (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  QuantumInformation.renormalizeTrace (gregoryNpiStep L U p dt ρ_hist)

theorem gregoryNpiRenormalizedStep_def (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiRenormalizedStep L U p dt ρ_hist =
      QuantumInformation.renormalizeTrace (gregoryNpiStep L U p dt ρ_hist) := rfl

end GregoryNPI

/-! ### 3. Gaussian vs. Gregory NPI Evaluation-Count Recurrences (Section 3.1) -/

/-- Recursive count `M(p)` of quadrature nodes in Gaussian-quadrature NPI given per-order
quadrature node counts `nodesPerOrder : ℕ → ℕ`, satisfying
`M(p + 1) = (M(p) + 1) * nodesPerOrder (p + 1)`. -/
@[expose, nolint defsWithUnderscore]
def gaussianNpiNodesWith (nodesPerOrder : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => (gaussianNpiNodesWith nodesPerOrder p + 1) * nodesPerOrder (p + 1)

@[simp, grind =] theorem gaussianNpiNodesWith_zero (nodesPerOrder : ℕ → ℕ) :
    gaussianNpiNodesWith nodesPerOrder 0 = 0 := rfl

@[simp, grind =] theorem gaussianNpiNodesWith_succ (nodesPerOrder : ℕ → ℕ) (p : ℕ) :
    gaussianNpiNodesWith nodesPerOrder (p + 1) =
      (gaussianNpiNodesWith nodesPerOrder p + 1) * nodesPerOrder (p + 1) := rfl

/-- Recursive count `F(p)` of flow-operator evaluations in Gaussian-quadrature NPI given per-order
quadrature node counts `nodesPerOrder : ℕ → ℕ` (where `nodesPerOrder k = N_q^{(k)} + 1`),
satisfying `F(p + 1) = F(p) * nodesPerOrder (p + 1) + nodesPerOrder (p + 1) + 1`. -/
@[expose, nolint defsWithUnderscore]
def gaussianNpiFlowEvalsWith (nodesPerOrder : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
      gaussianNpiFlowEvalsWith nodesPerOrder p * nodesPerOrder (p + 1) +
        nodesPerOrder (p + 1) + 1

@[simp, grind =] theorem gaussianNpiFlowEvalsWith_zero (nodesPerOrder : ℕ → ℕ) :
    gaussianNpiFlowEvalsWith nodesPerOrder 0 = 0 := rfl

@[simp, grind =] theorem gaussianNpiFlowEvalsWith_succ (nodesPerOrder : ℕ → ℕ) (p : ℕ) :
    gaussianNpiFlowEvalsWith nodesPerOrder (p + 1) =
      gaussianNpiFlowEvalsWith nodesPerOrder p * nodesPerOrder (p + 1) +
        nodesPerOrder (p + 1) + 1 := rfl

/-- Flow-operator evaluation count `N_q^{(p)} + 1 = 2p - 2` per step in Gregory NPI. -/
@[expose, nolint defsWithUnderscore]
def gregoryNpiFlowEvals (p : ℕ) : ℕ := gregoryNodes p

theorem gregoryNpiFlowEvals_def (p : ℕ) : gregoryNpiFlowEvals p = gregoryNodes p := rfl

/-! ### 4. Single-Qubit Test Model and Stability Polynomials (Section 5) -/

/-- Single-qubit model Hamiltonian `H = \mathrm{diag}(0, \Omega)` (Section 5). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qubitTestHamiltonian (Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (Ω : ℂ) else 0

theorem qubitTestHamiltonian_def (Ω : ℝ) :
    qubitTestHamiltonian Ω =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (Ω : ℂ) else 0 := rfl

@[simp, grind =] theorem qubitTestHamiltonian_apply (Ω : ℝ) (i j : Fin 2) :
    qubitTestHamiltonian Ω i j = if i = 1 ∧ j = 1 then (Ω : ℂ) else 0 := rfl

/-- Single-qubit energy-relaxation jump operator `\mathcal{L}_1 = T_1^{-1/2} |0\rangle\langle 1|`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def qubitJumpRelax (T₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then ((Real.sqrt T₁)⁻¹ : ℂ) else 0

theorem qubitJumpRelax_def (T₁ : ℝ) :
    qubitJumpRelax T₁ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then ((Real.sqrt T₁)⁻¹ : ℂ) else 0 := rfl

@[simp, grind =] theorem qubitJumpRelax_apply (T₁ : ℝ) (i j : Fin 2) :
    qubitJumpRelax T₁ i j = if i = 0 ∧ j = 1 then ((Real.sqrt T₁)⁻¹ : ℂ) else 0 := rfl

/-- Single-qubit pure-dephasing jump operator `\mathcal{L}_2 = T_2^{-1/2} |1\rangle\langle 1|`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def qubitJumpDephase (T₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then ((Real.sqrt T₂)⁻¹ : ℂ) else 0

theorem qubitJumpDephase_def (T₂ : ℝ) :
    qubitJumpDephase T₂ =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then ((Real.sqrt T₂)⁻¹ : ℂ) else 0 := rfl

@[simp, grind =] theorem qubitJumpDephase_apply (T₂ : ℝ) (i j : Fin 2) :
    qubitJumpDephase T₂ i j = if i = 1 ∧ j = 1 then ((Real.sqrt T₂)⁻¹ : ℂ) else 0 := rfl

/-- Effective non-Hermitian drift matrix `J = \mathrm{diag}(0, -i\Omega - 1/(2T_1) - 1/(2T_2))`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def qubitTestJ (Ω T₁ T₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then
      -Complex.I * (Ω : ℂ) - ((2 * T₁ : ℝ)⁻¹ : ℂ) - ((2 * T₂ : ℝ)⁻¹ : ℂ)
    else 0

theorem qubitTestJ_def (Ω T₁ T₂ : ℝ) :
    qubitTestJ Ω T₁ T₂ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 1 ∧ j = 1 then
          -Complex.I * (Ω : ℂ) - ((2 * T₁ : ℝ)⁻¹ : ℂ) - ((2 * T₂ : ℝ)⁻¹ : ℂ)
        else 0 := rfl

@[simp, grind =] theorem qubitTestJ_apply (Ω T₁ T₂ : ℝ) (i j : Fin 2) :
    qubitTestJ Ω T₁ T₂ i j =
      if i = 1 ∧ j = 1 then
        -Complex.I * (Ω : ℂ) - ((2 * T₁ : ℝ)⁻¹ : ℂ) - ((2 * T₂ : ℝ)⁻¹ : ℂ)
      else 0 := rfl

/-- Dimensionless exponent `A(k) = -\frac{k}{2}\frac{\Delta t}{T_1}
- \frac{k}{2}\frac{\Delta t}{T_2} - i k \Omega \Delta t` in Section 5. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qubitTestA (Ω T₁ T₂ dt : ℝ) (k : ℕ) : ℂ :=
  -(k : ℂ) / 2 * ((dt / T₁ : ℝ) : ℂ) - (k : ℂ) / 2 * ((dt / T₂ : ℝ) : ℂ) -
    Complex.I * (k : ℂ) * ((dt * Ω : ℝ) : ℂ)

theorem qubitTestA_def (Ω T₁ T₂ dt : ℝ) (k : ℕ) :
    qubitTestA Ω T₁ T₂ dt k =
      -(k : ℂ) / 2 * ((dt / T₁ : ℝ) : ℂ) - (k : ℂ) / 2 * ((dt / T₂ : ℝ) : ℂ) -
        Complex.I * (k : ℂ) * ((dt * Ω : ℝ) : ℂ) := rfl

/-- Second-order flow stability function `\varsigma^{(2,j)}` (`explicit = true` for `j = 0`
explicit midpoint, `explicit = false` for `j = 1` implicit trapezoidal rule). -/
@[expose, nolint defsWithUnderscore]
noncomputable def flowFactorOrder2 (explicit : Bool) (z : ℂ) : ℂ :=
  if explicit then 1 + z + z ^ 2 / 2 else (1 + z / 2) / (1 - z / 2)

theorem flowFactorOrder2_def (explicit : Bool) (z : ℂ) :
    flowFactorOrder2 explicit z =
      if explicit then 1 + z + z ^ 2 / 2 else (1 + z / 2) / (1 - z / 2) := rfl

@[simp, grind =] theorem flowFactorOrder2_true (z : ℂ) :
    flowFactorOrder2 true z = 1 + z + z ^ 2 / 2 := rfl

@[simp, grind =] theorem flowFactorOrder2_false (z : ℂ) :
    flowFactorOrder2 false z = (1 + z / 2) / (1 - z / 2) := rfl

/-- Fourth-order Magnus parameter `d = 1/\sqrt{3} - i` (Section 5.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def magnusParamD : ℂ := ((Real.sqrt 3)⁻¹ : ℂ) - Complex.I

theorem magnusParamD_def : magnusParamD = ((Real.sqrt 3)⁻¹ : ℂ) - Complex.I := rfl

/-- Fourth-order flow stability function `\varsigma^{(4,j)}` (`explicit = true` for `j = 0`
classical RK4, `explicit = false` for `j = 1` fourth-order Magnus integrator). -/
@[expose, nolint defsWithUnderscore]
noncomputable def flowFactorOrder4 (explicit : Bool) (z : ℂ) : ℂ :=
  if explicit then
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24
  else
    ((1 + Complex.I * (magnusParamD / 4) * z) *
        (1 - Complex.I * (star magnusParamD / 4) * z)) /
      ((1 + Complex.I * (star magnusParamD / 4) * z) *
        (1 - Complex.I * (magnusParamD / 4) * z))

theorem flowFactorOrder4_def (explicit : Bool) (z : ℂ) :
    flowFactorOrder4 explicit z =
      if explicit then
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24
      else
        ((1 + Complex.I * (magnusParamD / 4) * z) *
            (1 - Complex.I * (star magnusParamD / 4) * z)) /
          ((1 + Complex.I * (star magnusParamD / 4) * z) *
            (1 - Complex.I * (magnusParamD / 4) * z)) := rfl

@[simp, grind =] theorem flowFactorOrder4_true (z : ℂ) :
    flowFactorOrder4 true z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := rfl

@[simp, grind =] theorem flowFactorOrder4_false (z : ℂ) :
    flowFactorOrder4 false z =
      ((1 + Complex.I * (magnusParamD / 4) * z) *
          (1 - Complex.I * (star magnusParamD / 4) * z)) /
        ((1 + Complex.I * (star magnusParamD / 4) * z) *
          (1 - Complex.I * (magnusParamD / 4) * z)) := rfl

/-- Diagonal single-qubit flow approximation `\mathrm{diag}(1, \varsigma)`. -/
@[expose, nolint defsWithUnderscore]
def qubitFlowApprox (ς : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then ς else 0

theorem qubitFlowApprox_def (ς : ℂ) :
    qubitFlowApprox ς =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then ς else 0 := rfl

@[simp, grind =] theorem qubitFlowApprox_apply (ς : ℂ) (i j : Fin 2) :
    qubitFlowApprox ς i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then ς else 0 := rfl

/-- Columnwise vectorization `\mathrm{vec}(\rho) = (\rho_{00}, \rho_{10}, \rho_{01}, \rho_{11})^T`
of a `2 × 2` complex matrix (Section 5). -/
@[expose, nolint defsWithUnderscore]
def vec2 (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![ρ 0 0, ρ 1 0, ρ 0 1, ρ 1 1]

theorem vec2_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vec2 ρ = ![ρ 0 0, ρ 1 0, ρ 0 1, ρ 1 1] := rfl

@[simp, grind =] theorem vec2_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) : vec2 ρ 0 = ρ 0 0 := rfl
@[simp, grind =] theorem vec2_one (ρ : Matrix (Fin 2) (Fin 2) ℂ) : vec2 ρ 1 = ρ 1 0 := rfl
@[simp, grind =] theorem vec2_two (ρ : Matrix (Fin 2) (Fin 2) ℂ) : vec2 ρ 2 = ρ 0 1 := rfl
@[simp, grind =] theorem vec2_three (ρ : Matrix (Fin 2) (Fin 2) ℂ) : vec2 ρ 3 = ρ 1 1 := rfl

/-- Vectorized flow conjugation matrix `P_k^{(p)} = \mathrm{diag}(1, \bar{\varsigma}, \varsigma,
|\varsigma|^2)` (Section 5). -/
@[expose, nolint defsWithUnderscore]
def matP (ς : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then
      match i.1 with
      | 0 => 1
      | 1 => star ς
      | 2 => ς
      | _ => ((Complex.normSq ς : ℝ) : ℂ)
    else 0

theorem matP_def (ς : ℂ) :
    matP ς =
      Matrix.of fun i j : Fin 4 ↦
        if i = j then
          match i.1 with
          | 0 => 1
          | 1 => star ς
          | 2 => ς
          | _ => ((Complex.normSq ς : ℝ) : ℂ)
        else 0 := rfl

@[simp, grind =] theorem matP_apply (ς : ℂ) (i j : Fin 4) :
    matP ς i j =
      if i = j then
        match i.1 with
        | 0 => 1
        | 1 => star ς
        | 2 => ς
        | _ => ((Complex.normSq ς : ℝ) : ℂ)
      else 0 := rfl

/-- Vectorized composed jump-flow matrix `Q_{U^{(p)}L, k}` with `(0,3)` entry `1/T_1` and `(3,3)`
entry `|\varsigma|^2 / T_2` (Section 5). -/
@[expose, nolint defsWithUnderscore]
noncomputable def matQUL (T₁ T₂ : ℝ) (ς : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
    else if i = 3 ∧ j = 3 then ((Complex.normSq ς / T₂ : ℝ) : ℂ)
    else 0

theorem matQUL_def (T₁ T₂ : ℝ) (ς : ℂ) :
    matQUL T₁ T₂ ς =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
        else if i = 3 ∧ j = 3 then ((Complex.normSq ς / T₂ : ℝ) : ℂ)
        else 0 := rfl

@[simp, grind =] theorem matQUL_apply (T₁ T₂ : ℝ) (ς : ℂ) (i j : Fin 4) :
    matQUL T₁ T₂ ς i j =
      if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
      else if i = 3 ∧ j = 3 then ((Complex.normSq ς / T₂ : ℝ) : ℂ)
      else 0 := rfl

/-- Vectorized jump superoperator matrix `Q_L` with `(0,3)` entry `1/T_1` and `(3,3)` entry
`1/T_2` (Section 5). -/
@[expose, nolint defsWithUnderscore]
noncomputable def matQL (T₁ T₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
    else if i = 3 ∧ j = 3 then ((T₂⁻¹ : ℝ) : ℂ)
    else 0

theorem matQL_def (T₁ T₂ : ℝ) :
    matQL T₁ T₂ =
      Matrix.of fun i j : Fin 4 ↦
        if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
        else if i = 3 ∧ j = 3 then ((T₂⁻¹ : ℝ) : ℂ)
        else 0 := rfl

@[simp, grind =] theorem matQL_apply (T₁ T₂ : ℝ) (i j : Fin 4) :
    matQL T₁ T₂ i j =
      if i = 0 ∧ j = 3 then ((T₁⁻¹ : ℝ) : ℂ)
      else if i = 3 ∧ j = 3 then ((T₂⁻¹ : ℝ) : ℂ)
      else 0 := rfl

/-- Truncated geometric sum `B^{(p)} = \sum_{k=0}^{p-1} (\omega_{2p-3}^{(p)} \Delta t / T_2)^k`
appearing in Theorems 5.1 and 5.2 (`main.tex:767-816`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryStabilityB (p : ℕ) (dt T₂ : ℝ) : ℝ :=
  ∑ k : Fin p, (Quadrature.gregoryWeight p (gregorySteps p) * (dt / T₂)) ^ k.1

theorem gregoryStabilityB_def (p : ℕ) (dt T₂ : ℝ) :
    gregoryStabilityB p dt T₂ =
      ∑ k : Fin p, (Quadrature.gregoryWeight p (gregorySteps p) * (dt / T₂)) ^ k.1 := rfl

/-- Stability characteristic polynomial of degree `2p - 3` in Theorem 5.1 (`p = 4`,
`main.tex:767-781`) and Theorem 5.2 (`main.tex:801-816`):
`\lambda^{2p-3} - \sum_{k=1}^{2p-3} \lambda^{2p-3-k} \omega_{2p-3-k}^{(p)} B^{(p)}
(\Delta t / T_2) |\varsigma(k)|^2 - \lambda^{2p-4} (\omega_{2p-3}^{(p)} \Delta t / T_2)^p
- B^{(p)} |\varsigma(2p-3)|^2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryStabilityPoly (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ) : ℂ[X] :=
  let m := gregorySteps p
  let B := gregoryStabilityB p dt T₂
  Polynomial.X ^ m -
    (∑ k ∈ Finset.Icc 1 m,
      Polynomial.C
        (((Quadrature.gregoryWeight p (m - k) * B * (dt / T₂) * Complex.normSq (ς k) : ℝ) : ℂ)) *
        Polynomial.X ^ (m - k)) -
    Polynomial.C
      (((Quadrature.gregoryWeight p m) ^ p * (dt / T₂) ^ p : ℝ) : ℂ) * Polynomial.X ^ (m - 1) -
    Polynomial.C (((B * Complex.normSq (ς m) : ℝ) : ℂ))

theorem gregoryStabilityPoly_def (p : ℕ) (dt T₂ : ℝ) (ς : ℕ → ℂ) :
    gregoryStabilityPoly p dt T₂ ς =
      let m := gregorySteps p
      let B := gregoryStabilityB p dt T₂
      Polynomial.X ^ m -
        (∑ k ∈ Finset.Icc 1 m,
          Polynomial.C
            (((Quadrature.gregoryWeight p (m - k) * B * (dt / T₂) * Complex.normSq (ς k) : ℝ) :
              ℂ)) * Polynomial.X ^ (m - k)) -
        Polynomial.C
          (((Quadrature.gregoryWeight p m) ^ p * (dt / T₂) ^ p : ℝ) : ℂ) * Polynomial.X ^ (m - 1) -
        Polynomial.C (((B * Complex.normSq (ς m) : ℝ) : ℂ)) := rfl

end Papers.arxiv_2606_29002
