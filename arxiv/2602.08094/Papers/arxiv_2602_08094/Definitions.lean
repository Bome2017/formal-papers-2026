module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.PartitionedRungeKutta
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions and Structural Properties for Energy-Controllable Time Integration

Core definitions and structural theorems from Sections 3–4, Section 5.3, and Appendix B of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):

1. Separable Lagrangian and Hamiltonian mechanics, Legendre transform conjugacy for general
   Runge–Kutta schemes, and inner/outer $\theta$-method, BDF2, and symplectic Euler
   characterizations.
2. Blending energy bounds for convex potentials (explicit Euler gain, implicit Euler loss) and
   non-convex positional admissibility contrast.
3. The decoupled $\alpha$-method $\Xi_\alpha$ and decoupled symplectic method $\Xi_1$, realization
   of $\Xi_1$ as a $2s$-stage `PartitionedButcherTableau (s + s)` (non-symplectic in general),
   A-search and A-1 velocity formulations (eqs. (6)–(10)), linear momentum conservation, and
   positional constraint preservation.
4. Closed-form quadratic energy polynomial $H_{n+1}(\alpha)$, clipped quadratic $\alpha$-search,
   exponential energy decay recurrence, explicit-damping instability counterexample, semi-implicit
   friction optimization formulation, Algorithm 1 step, and deadbeat energy-control decomposition.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 3 (Background, L480–580): `separableLagrangian`, `separableHamiltonian`,
    `lagrangianVecField`, `hamiltonianVecField`, `legendreTransformMap`,
    `separableHamiltonian_eq_legendre`, `legendreTransformMap_lagrangianVecField`,
    `isStageSolution_lagrangian_iff_hamiltonian`, `stageOut_lagrangian_eq_hamiltonian`,
    `innerTheta_stageOut_eq`, `outerTheta_stageOut_eq`, `bdf2_step_eq_recurrence`,
    `symplecticEulerPRK_hamiltonian_iff`, `not_paperRKSymplectic_eq_isSymplecticTableau`.
  - Section 3.4 (Blending, L624–653): `explicitEuler_energy_ge_of_convex`,
    `implicitEuler_energy_le_of_convex`, `blendedStep`, `blending_violates_nonconvex_witness`.
  - Section 4.1 (Decoupled Method, L656–699): `decoupledStep`, `decoupledSymplecticStep`,
    `decoupledSymplecticPRK`, `decoupledSymplecticPRK_stage_iff`,
    `not_isSymplectic_decoupledSymplecticPRK_backwardEuler`, `aSearchVelStep`,
    `aSearchVelStep_eq_weighted_force`, `aSearchVelStep_eq_correction`,
    `aSearchVelStep_eq_decoupledStep`, `a1VelStep`, `decoupledStep_linearMomentum`,
    `aSearchVelStep_linearMomentum`, `decoupledStep_mem_admissible`.
  - Section 4.4 (A-search, L799–855) & Section 5.3 (L1408–1423): `decoupledEnergyPoly`,
    `decoupledEnergyPoly_eq_separableHamiltonian`, `aSearchAlpha`, `aSearchAlpha_mem_Icc`,
    `aSearchAlpha_eq_of_root_mem`, `expDecayTarget`, `expDecayTarget_succ`,
    `expDecayTarget_antitone`, `energyError`, `energyControl`.
  - Section 4.5 (Friction & Algorithm 1, L856–928): `dampedOscillatorExplicit_unstable`,
    `frictionPotential`, `hasFDerivAt_frictionPotential`, `frictionOptObjective`,
    `fderiv_frictionOptObjective_eq_zero_iff`, `frictionDissipationEst`,
    `frictionDecayTarget`, `alg1Step`, `alg1_energy_control_decomp`.

## Formalization Notes

- `main.tex:560, 570` writes $b^\top A + A^\top b = b b^\top$ and $b^\top C + A^\top d = b d^\top$
  instead of $B A + A^\top B = b b^\top$ and $B C + A^\top D = b d^\top$ (`B = diag(b)`), which
  we record via `not_paperRKSymplectic_eq_isSymplecticTableau`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08094

open scoped InnerProductSpace
open ButcherTableau NumericalAnalysis LinearMultistep

/-! ### 1. Separable Lagrangian and Hamiltonian Mechanics -/

section Mechanics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Separable Lagrangian $L(x, v) = \frac{1}{2} \langle v, M v \rangle - P(x)$. -/
def separableLagrangian (M : E →L[ℝ] E) (P : E → ℝ) (z : E × E) : ℝ :=
  (1 / 2 : ℝ) * ⟪z.2, M z.2⟫_ℝ - P z.1

lemma separableLagrangian_def (M : E →L[ℝ] E) (P : E → ℝ) (z : E × E) :
    separableLagrangian M P z = (1 / 2 : ℝ) * ⟪z.2, M z.2⟫_ℝ - P z.1 := rfl

@[simp, grind =] lemma separableLagrangian_apply (M : E →L[ℝ] E) (P : E → ℝ) (x v : E) :
    separableLagrangian M P (x, v) = (1 / 2 : ℝ) * ⟪v, M v⟫_ℝ - P x := rfl

/-- Separable Hamiltonian $H(x, p) = \frac{1}{2} \langle p, M^{-1} p \rangle + P(x)$. -/
def separableHamiltonian (Minv : E →L[ℝ] E) (P : E → ℝ) (z : E × E) : ℝ :=
  (1 / 2 : ℝ) * ⟪z.2, Minv z.2⟫_ℝ + P z.1

lemma separableHamiltonian_def (Minv : E →L[ℝ] E) (P : E → ℝ) (z : E × E) :
    separableHamiltonian Minv P z = (1 / 2 : ℝ) * ⟪z.2, Minv z.2⟫_ℝ + P z.1 := rfl

@[simp, grind =] lemma separableHamiltonian_apply (Minv : E →L[ℝ] E) (P : E → ℝ) (x p : E) :
    separableHamiltonian Minv P (x, p) = (1 / 2 : ℝ) * ⟪p, Minv p⟫_ℝ + P x := rfl

/-- First-order Lagrangian vector field $(x, v) \mapsto (v, -M^{-1} \nabla P(x))$. -/
def lagrangianVecField (Minv : E →L[ℝ] E) (gradP : E → E) (z : E × E) : E × E :=
  (z.2, -Minv (gradP z.1))

lemma lagrangianVecField_def (Minv : E →L[ℝ] E) (gradP : E → E) (z : E × E) :
    lagrangianVecField Minv gradP z = (z.2, -Minv (gradP z.1)) := rfl

@[simp, grind =] lemma lagrangianVecField_apply (Minv : E →L[ℝ] E) (gradP : E → E) (x v : E) :
    lagrangianVecField Minv gradP (x, v) = (v, -Minv (gradP x)) := rfl

/-- First-order Hamiltonian vector field $(x, p) \mapsto (M^{-1} p, -\nabla P(x))$. -/
def hamiltonianVecField (Minv : E →L[ℝ] E) (gradP : E → E) (z : E × E) : E × E :=
  (Minv z.2, -gradP z.1)

lemma hamiltonianVecField_def (Minv : E →L[ℝ] E) (gradP : E → E) (z : E × E) :
    hamiltonianVecField Minv gradP z = (Minv z.2, -gradP z.1) := rfl

@[simp, grind =] lemma hamiltonianVecField_apply (Minv : E →L[ℝ] E) (gradP : E → E) (x p : E) :
    hamiltonianVecField Minv gradP (x, p) = (Minv p, -gradP x) := rfl

/-- Legendre transformation $(x, v) \mapsto (x, M v)$ from velocity to momentum coordinates. -/
def legendreTransformMap (M : E →L[ℝ] E) (z : E × E) : E × E := (z.1, M z.2)

lemma legendreTransformMap_def (M : E →L[ℝ] E) (z : E × E) :
    legendreTransformMap M z = (z.1, M z.2) := rfl

@[simp, grind =] lemma legendreTransformMap_apply (M : E →L[ℝ] E) (x v : E) :
    legendreTransformMap M (x, v) = (x, M v) := rfl

/-- Inverse Legendre transformation $(x, p) \mapsto (x, M^{-1} p)$. -/
def invLegendreTransformMap (Minv : E →L[ℝ] E) (z : E × E) : E × E := (z.1, Minv z.2)

lemma invLegendreTransformMap_def (Minv : E →L[ℝ] E) (z : E × E) :
    invLegendreTransformMap Minv z = (z.1, Minv z.2) := rfl

@[simp, grind =] lemma invLegendreTransformMap_apply (Minv : E →L[ℝ] E) (x p : E) :
    invLegendreTransformMap Minv (x, p) = (x, Minv p) := rfl

/-- Exact Fenchel–Legendre duality for the separable quadratic kinetic energy: for symmetric
positive-semidefinite mass `M` with inverse `Minv`, `⟪M v, v'⟫ - L(x, v') ≤ H(x, M v)` for all
`v'` with equality at `v' = v`, and `H(x, M v) = ½ ⟪v, M v⟫ + P(x)`. -/
theorem separableHamiltonian_eq_legendre (M Minv : E →L[ℝ] E) (P : E → ℝ)
    (hMinvM : ∀ u : E, Minv (M u) = u)
    (hMsym : ∀ u w : E, ⟪u, M w⟫_ℝ = ⟪M u, w⟫_ℝ)
    (hMpsd : ∀ u : E, 0 ≤ ⟪u, M u⟫_ℝ) (x v : E) :
    separableHamiltonian Minv P (legendreTransformMap M (x, v)) =
        (1 / 2 : ℝ) * ⟪v, M v⟫_ℝ + P x ∧
      (∀ v' : E, ⟪M v, v'⟫_ℝ - separableLagrangian M P (x, v') ≤
          separableHamiltonian Minv P (legendreTransformMap M (x, v))) ∧
      ⟪M v, v⟫_ℝ - separableLagrangian M P (x, v) =
        separableHamiltonian Minv P (legendreTransformMap M (x, v)) := by
  have hH : separableHamiltonian Minv P (legendreTransformMap M (x, v)) =
      (1 / 2 : ℝ) * ⟪v, M v⟫_ℝ + P x := by
    simp only [legendreTransformMap_apply, separableHamiltonian_apply, hMinvM v, hMsym v v]
  refine ⟨hH, fun v' ↦ ?_, ?_⟩
  · rw [hH, separableLagrangian_apply]
    have hquad : 0 ≤ ⟪v - v', M (v - v')⟫_ℝ := hMpsd (v - v')
    have hexp : ⟪v - v', M (v - v')⟫_ℝ =
        ⟪v, M v⟫_ℝ + ⟪v', M v'⟫_ℝ - 2 * ⟪M v, v'⟫_ℝ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [real_inner_comm (M v) v', hMsym v v']
      ring
    linarith
  · rw [hH, separableLagrangian_apply, hMsym v v]
    ring

/-- The Legendre transform intertwines the Lagrangian and Hamiltonian vector fields. -/
theorem legendreTransformMap_lagrangianVecField (M Minv : E →L[ℝ] E) (gradP : E → E)
    (hMinvM : ∀ u : E, Minv (M u) = u) (hMMinv : ∀ u : E, M (Minv u) = u) (z : E × E) :
    legendreTransformMap M (lagrangianVecField Minv gradP z) =
      hamiltonianVecField Minv gradP (legendreTransformMap M z) := by
  rcases z with ⟨x, v⟩
  simp only [legendreTransformMap_apply, lagrangianVecField_apply, hamiltonianVecField_apply,
    hMinvM, map_neg, hMMinv]

/-- Stage solutions of any `s`-stage Runge–Kutta tableau `T` are equivalent under the Legendre
transformation between Lagrangian and Hamiltonian coordinates. -/
theorem isStageSolution_lagrangian_iff_hamiltonian {s : ℕ} (T : ButcherTableau s)
    (M Minv : E →L[ℝ] E) (gradP : E → E)
    (hMinvM : ∀ u : E, Minv (M u) = u) (hMMinv : ∀ u : E, M (Minv u) = u)
    (h : ℝ) (z₀ : E × E) (Y : Fin s → E × E) :
    T.IsStageSolution (lagrangianVecField Minv gradP) h z₀ Y ↔
      T.IsStageSolution (hamiltonianVecField Minv gradP) h
        (legendreTransformMap M z₀) (fun i ↦ legendreTransformMap M (Y i)) := by
  rw [isStageSolution_iff_forall, isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  simp only [legendreTransformMap_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, lagrangianVecField_def, hamiltonianVecField_def,
    hMinvM]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hi2
    have hM := congrArg M hi2
    simp only [map_add, map_smul, map_sum, map_neg, hMMinv] at hM
    exact hM
  · intro hi2
    have hMinv := congrArg Minv hi2
    simp only [map_add, map_smul, map_sum, map_neg, hMinvM] at hMinv
    exact hMinv

/-- Output equivalence of any Runge–Kutta tableau `T` under the Legendre transformation. -/
theorem stageOut_lagrangian_eq_hamiltonian {s : ℕ} (T : ButcherTableau s)
    (M Minv : E →L[ℝ] E) (gradP : E → E)
    (hMinvM : ∀ u : E, Minv (M u) = u) (hMMinv : ∀ u : E, M (Minv u) = u)
    (h : ℝ) (z₀ : E × E) (Y : Fin s → E × E) :
    legendreTransformMap M (T.stageOut (lagrangianVecField Minv gradP) h z₀ Y) =
      T.stageOut (hamiltonianVecField Minv gradP) h
        (legendreTransformMap M z₀) (fun i ↦ legendreTransformMap M (Y i)) := by
  simp only [stageOut_apply]
  ext
  · simp [legendreTransformMap_def, Prod.fst_sum, lagrangianVecField_def,
      hamiltonianVecField_def, hMinvM]
  · simp [legendreTransformMap_def, Prod.snd_sum, map_add, map_smul, map_sum,
      lagrangianVecField_def, hamiltonianVecField_def, hMMinv]

end Mechanics

/-! ### 2. Background Integrator Characterizations and Matrix Erratum Note -/

section BackgroundMethods

/-- The inner $\theta$-method step equation matches `z₁ = z₀ + h • f ((1 - θ) • z₀ + θ • z₁)`. -/
theorem innerTheta_stageOut_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin 1 → E)
    (hY : (innerThetaTableau θ).IsStageSolution f h z₀ Y) :
    let z₁ := (innerThetaTableau θ).stageOut f h z₀ Y
    z₁ = z₀ + h • f ((1 - θ) • z₀ + θ • z₁) := by
  have hst := (isStageSolution_iff_forall.mp hY) 0
  simp only [Fin.sum_univ_one, innerThetaTableau_matrix_apply] at hst
  have hout : (innerThetaTableau θ).stageOut f h z₀ Y = z₀ + h • f (Y 0) := by
    simp [stageOut_apply]
  have hy0 : Y 0 = (1 - θ) • z₀ + θ • (z₀ + h • f (Y 0)) := by
    conv_lhs => rw [← hst]
    simp only [smul_add, sub_smul, one_smul, smul_smul, mul_comm θ h]
    abel
  dsimp only
  rw [hout, ← hy0]

/-- The outer $\theta$-method step equation matches
`z₁ = z₀ + h • ((1 - θ) • f z₀ + θ • f z₁)`. -/
theorem outerTheta_stageOut_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin 2 → E)
    (hY : (outerThetaTableau θ).IsStageSolution f h z₀ Y) :
    let z₁ := (outerThetaTableau θ).stageOut f h z₀ Y
    z₁ = z₀ + h • ((1 - θ) • f z₀ + θ • f z₁) := by
  have h0 := (isStageSolution_iff_forall.mp hY) 0
  have h1 := (isStageSolution_iff_forall.mp hY) 1
  simp only [Fin.sum_univ_two, Fin.isValue, outerThetaTableau_matrix_zero_zero,
    outerThetaTableau_matrix_zero_one, zero_smul, add_zero, smul_zero] at h0
  simp only [Fin.sum_univ_two, Fin.isValue, outerThetaTableau_matrix_one_zero,
    outerThetaTableau_matrix_one_one] at h1
  have hout : (outerThetaTableau θ).stageOut f h z₀ Y = Y 1 :=
    stageOut_eq_last_of_isStageSolution (outerThetaTableau_isStifflyAccurate θ) hY
  dsimp only
  rw [hout]
  rw [← h0] at h1
  exact h1.symm

/-- The `LinearMultistep.bdf2` relation matches eq. (3):
`z₂ = z₁ + (2 / 3) h f(z₂) + (1 / 3) (z₁ - z₀)`. -/
theorem bdf2_step_eq_recurrence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z : Fin 3 → E) :
    (∑ j : Fin 3, bdf2.alpha j • z j = h • ∑ j : Fin 3, bdf2.beta j • f (z j)) ↔
      z 2 = z 1 + ((2 / 3 : ℝ) * h) • f (z 2) + (1 / 3 : ℝ) • (z 1 - z 0) := by
  have hα0 : bdf2.alpha 0 = 1 / 3 := rfl
  have hα1 : bdf2.alpha 1 = -(4 / 3) := by
    change (-4 / 3 : ℝ) = -(4 / 3)
    norm_num
  have hα2 : bdf2.alpha 2 = 1 := rfl
  have hβ0 : bdf2.beta 0 = 0 := rfl
  have hβ1 : bdf2.beta 1 = 0 := rfl
  have hβ2 : bdf2.beta 2 = 2 / 3 := rfl
  simp only [Fin.sum_univ_three, Fin.isValue, hα0, hα1, hα2, hβ0, hβ1, hβ2,
    zero_smul, add_zero, zero_add]
  constructor
  · intro heq
    have hsub := congrArg (fun u ↦ z 2 - ((1 / 3 : ℝ) • z 0 + -(4 / 3 : ℝ) • z 1 + z 2) + u)
      heq
    rw [one_smul, sub_add_cancel] at hsub
    conv_lhs => rw [hsub]
    simp only [smul_sub, neg_smul, smul_smul, mul_comm h (2 / 3)]
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, add_smul, one_smul]
    abel
  · intro heq
    conv_lhs => rw [heq]
    simp only [smul_add, smul_sub, neg_smul, one_smul, smul_smul, one_mul,
      mul_comm (2 / 3 : ℝ) h]
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, add_smul, one_smul]
    abel

/-- Symplectic Euler PRK step equations (eqs. (4)–(5)): `x₁ = x₀ + h M⁻¹ p₁` and
`p₁ = p₀ - h ∇P(x₀)` via `symplecticEulerAdjointPRK`. -/
theorem symplecticEulerPRK_hamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Minv : E →L[ℝ] E) (gradP : E → E) (h : ℝ) (x₀ p₀ : E)
    (Y : Fin 1 → E × E) :
    (symplecticEulerAdjointPRK.IsStageSolution (hamiltonianVecField Minv gradP) h (x₀, p₀) Y ∧
      let z₁ := symplecticEulerAdjointPRK.stageOut (hamiltonianVecField Minv gradP) h (x₀, p₀) Y
      (z₁.1 = x₀ + h • Minv z₁.2 ∧ z₁.2 = p₀ - h • gradP x₀)) ↔
    Y 0 = (x₀, p₀ - h • gradP x₀) := by
  have hs0 : (symplecticEulerAdjointPRK.stageMap
      (hamiltonianVecField Minv gradP) h (x₀, p₀) Y 0) =
      (x₀, p₀ - h • gradP (Y 0).1) := by
    ext <;> simp [PartitionedButcherTableau.stageMap_fst,
      PartitionedButcherTableau.stageMap_snd, hamiltonianVecField_def, sub_eq_add_neg]
  have ho : symplecticEulerAdjointPRK.stageOut (hamiltonianVecField Minv gradP) h (x₀, p₀) Y =
      (x₀ + h • Minv (Y 0).2, p₀ - h • gradP (Y 0).1) := by
    ext <;> simp [PartitionedButcherTableau.stageOut_fst,
      PartitionedButcherTableau.stageOut_snd, hamiltonianVecField_def, sub_eq_add_neg]
  simp only [PartitionedButcherTableau.isStageSolution_iff, Fin.forall_fin_one, hs0, ho]
  constructor
  · intro hAll
    rcases hAll with ⟨hy, _, _⟩
    have hy1 : (Y 0).1 = x₀ := by simpa using congrArg Prod.fst hy
    have hy2 : (Y 0).2 = p₀ - h • gradP (Y 0).1 := by simpa using congrArg Prod.snd hy
    rw [hy1] at hy2
    exact Prod.ext hy1 hy2
  · intro hy0
    have hy1 : (Y 0).1 = x₀ := congrArg Prod.fst hy0
    have hy2 : (Y 0).2 = p₀ - h • gradP x₀ := congrArg Prod.snd hy0
    refine ⟨?_, ?_, ?_⟩
    · rw [Prod.ext_iff]
      simp [hy1, hy2]
    · simp [hy1, hy2, map_sub, map_smul]
    · simp [hy1]

/-- Erratum witness for `main.tex:560`: for `s ≥ 2`, the row-sum condition `bᵀ A + Aᵀ b = b bᵀ`
misstated in the paper (interpreted with `B = diag(b)` as `B A + Aᵀ B = b bᵀ` vs
inner-vector form `∑ i, b_i a_{ij} + ∑ i, a_{ji} b_i = b_j ∑ i, b_i`) does not imply
symplecticity `IsSymplecticTableau`: the 2-stage diagonal midpoint tableau
`A = diag(1/2, 1/2), b = (1/2, 1/2)` satisfies
`∑ i, b_i a_{ij} + ∑ i, a_{ji} b_i = b_j ∑ i, b_i` for all `j`, yet is not symplectic. -/
theorem not_paperRKSymplectic_eq_isSymplecticTableau :
    let T : ButcherTableau 2 :=
      { nodes := ![1 / 2, 1 / 2], matrix := !![1 / 2, 0; 0, 1 / 2], weights := ![1 / 2, 1 / 2] }
    (∀ j : Fin 2, (∑ i : Fin 2, T.weights i * T.matrix i j) +
        (∑ i : Fin 2, T.matrix j i * T.weights i) =
      T.weights j * ∑ i : Fin 2, T.weights i) ∧ ¬ T.IsSymplecticTableau := by
  change (∀ j : Fin 2, (∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i *
      (!![1 / 2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) i j) +
      (∑ i : Fin 2, (!![1 / 2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) j i *
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) =
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) j * ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
    ¬ ButcherTableau.IsSymplecticTableau
      { nodes := ![1 / 2, 1 / 2], matrix := !![1 / 2, 0; 0, 1 / 2], weights := ![1 / 2, 1 / 2] }
  refine ⟨fun j ↦ ?_, fun hsym ↦ ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · have h01 := congrFun (congrFun hsym 0) 1
    simp [burrageButcherMatrix_apply] at h01

end BackgroundMethods

/-! ### 3. Blending Energy Bounds and Non-Convex Constraint Contrast -/

section Blending
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_grad_le_sub {P : E → ℝ} {gradP : E → E}
    (hconv : ConvexOn ℝ Set.univ P) (x y : E)
    (hgrad : HasFDerivAt P (innerSL ℝ (gradP x)) x) :
    ⟪gradP x, y - x⟫_ℝ ≤ P y - P x := by
  let g : ℝ → ℝ := fun t ↦ P (x + t • (y - x))
  have hgconv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : x + (a * t₁ + b * t₂) • (y - x) =
        a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
      have h1 : (a + b) • x = x := by rw [hab, one_smul]
      calc
        x + (a * t₁ + b * t₂) • (y - x)
            = (a + b) • x + ((a * t₁) • (y - x) + (b * t₂) • (y - x)) := by
              rw [h1, add_smul]
        _ = (a • x + (a * t₁) • (y - x)) + (b • x + (b * t₂) • (y - x)) := by
              rw [add_smul]; abel
        _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
              simp only [smul_add, smul_smul]
    change P (x + (a * t₁ + b * t₂) • (y - x)) ≤ _
    rw [hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hg0 : HasDerivAt g ⟪gradP x, y - x⟫_ℝ 0 := by
    have hx0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hgrad' : HasFDerivAt P (innerSL ℝ (gradP x)) (x + (0 : ℝ) • (y - x)) := by
      rwa [hx0]
    have hcomp : HasFDerivAt g
        ((innerSL ℝ (gradP x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (y - x))) 0 :=
      hgrad'.comp 0 hline.hasFDerivAt
    have hval : ((innerSL ℝ (gradP x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (y - x))) 1 =
        ⟪gradP x, y - x⟫_ℝ := by
      simp [innerSL_apply_apply]
    rw [← hval]
    exact hcomp.hasDerivAt
  have hsl := hgconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hg0
  rw [slope_def_field] at hsl
  simpa [g] using hsl

/-- For any convex differentiable potential `P`, an explicit Euler step gains (or preserves)
total mechanical energy. -/
theorem explicitEuler_energy_ge_of_convex (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (hconv : ConvexOn ℝ Set.univ P)
    (hMsym : ∀ u w : E, ⟪u, M w⟫_ℝ = ⟪M u, w⟫_ℝ)
    (hMpsd : ∀ u : E, 0 ≤ ⟪u, M u⟫_ℝ)
    (hMMinv : ∀ u : E, M (Minv u) = u)
    (hMinvM : ∀ u : E, Minv (M u) = u)
    (h : ℝ) (x₀ v₀ : E)
    (hgrad : HasFDerivAt P (innerSL ℝ (gradP x₀)) x₀) :
    let x₁ := x₀ + h • v₀
    let v₁ := v₀ - h • Minv (gradP x₀)
    separableHamiltonian Minv P (legendreTransformMap M (x₀, v₀)) ≤
      separableHamiltonian Minv P (legendreTransformMap M (x₁, v₁)) := by
  intro x₁ v₁
  have hPx : ⟪gradP x₀, x₁ - x₀⟫_ℝ ≤ P x₁ - P x₀ := convex_grad_le_sub hconv x₀ x₁ hgrad
  have hdx : x₁ - x₀ = h • v₀ := by simp [x₁]
  rw [hdx, real_inner_smul_right] at hPx
  simp only [legendreTransformMap_apply, separableHamiltonian_apply, hMinvM]
  have hv_norm : ⟪v₁, M v₁⟫_ℝ - ⟪v₀, M v₀⟫_ℝ =
      -2 * h * ⟪gradP x₀, v₀⟫_ℝ + h ^ 2 * ⟪Minv (gradP x₀), gradP x₀⟫_ℝ := by
    have h1 : ⟪v₁, M v₁⟫_ℝ =
        ⟪v₀, M v₀⟫_ℝ - 2 * h * ⟪M v₀, Minv (gradP x₀)⟫_ℝ +
          h ^ 2 * ⟪Minv (gradP x₀), M (Minv (gradP x₀))⟫_ℝ := by
      simp only [v₁, map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (M v₀) (Minv (gradP x₀)), hMsym v₀ (Minv (gradP x₀))]
      ring
    have h2 : ⟪M v₀, Minv (gradP x₀)⟫_ℝ = ⟪gradP x₀, v₀⟫_ℝ := by
      rw [← hMsym, hMMinv, real_inner_comm]
    rw [h1, h2, hMMinv]
    ring
  have hdiff_nonneg : 0 ≤ ⟪Minv (gradP x₀), gradP x₀⟫_ℝ := by
    have h3 : ⟪Minv (gradP x₀), gradP x₀⟫_ℝ = ⟪Minv (gradP x₀), M (Minv (gradP x₀))⟫_ℝ := by
      rw [hMMinv]
    rw [h3]
    exact hMpsd _
  have hsym0 : ⟪M v₀, v₀⟫_ℝ = ⟪v₀, M v₀⟫_ℝ := (hMsym _ _).symm
  have hsym1 : ⟪M v₁, v₁⟫_ℝ = ⟪v₁, M v₁⟫_ℝ := (hMsym _ _).symm
  rw [hsym0, hsym1]
  nlinarith [sq_nonneg h]

/-- For any convex differentiable potential `P`, an implicit Euler step loses (or preserves)
total mechanical energy. -/
theorem implicitEuler_energy_le_of_convex (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (hconv : ConvexOn ℝ Set.univ P)
    (hMsym : ∀ u w : E, ⟪u, M w⟫_ℝ = ⟪M u, w⟫_ℝ)
    (hMpsd : ∀ u : E, 0 ≤ ⟪u, M u⟫_ℝ)
    (hMMinv : ∀ u : E, M (Minv u) = u)
    (hMinvM : ∀ u : E, Minv (M u) = u)
    (h : ℝ) (x₀ v₀ x₁ v₁ : E)
    (hx₁ : x₁ = x₀ + h • v₁) (hv₁ : v₁ = v₀ - h • Minv (gradP x₁))
    (hgrad : HasFDerivAt P (innerSL ℝ (gradP x₁)) x₁) :
    separableHamiltonian Minv P (legendreTransformMap M (x₁, v₁)) ≤
      separableHamiltonian Minv P (legendreTransformMap M (x₀, v₀)) := by
  have hPx : ⟪gradP x₁, x₀ - x₁⟫_ℝ ≤ P x₀ - P x₁ := convex_grad_le_sub hconv x₁ x₀ hgrad
  have hdx : x₀ - x₁ = (-h) • v₁ := by rw [hx₁, neg_smul]; abel
  rw [hdx, real_inner_smul_right] at hPx
  simp only [legendreTransformMap_apply, separableHamiltonian_apply, hMinvM]
  have hv0 : v₀ = v₁ + h • Minv (gradP x₁) := by rw [hv₁]; abel
  have hv_norm : ⟪v₀, M v₀⟫_ℝ - ⟪v₁, M v₁⟫_ℝ =
      2 * h * ⟪gradP x₁, v₁⟫_ℝ + h ^ 2 * ⟪Minv (gradP x₁), gradP x₁⟫_ℝ := by
    have h1 : ⟪v₀, M v₀⟫_ℝ =
        ⟪v₁, M v₁⟫_ℝ + 2 * h * ⟪M v₁, Minv (gradP x₁)⟫_ℝ +
          h ^ 2 * ⟪Minv (gradP x₁), M (Minv (gradP x₁))⟫_ℝ := by
      rw [hv0]
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (M v₁) (Minv (gradP x₁)), hMsym v₁ (Minv (gradP x₁))]
      ring
    have h2 : ⟪M v₁, Minv (gradP x₁)⟫_ℝ = ⟪gradP x₁, v₁⟫_ℝ := by
      rw [← hMsym, hMMinv, real_inner_comm]
    rw [h1, h2, hMMinv]
    ring
  have hdiff_nonneg : 0 ≤ ⟪Minv (gradP x₁), gradP x₁⟫_ℝ := by
    have h3 : ⟪Minv (gradP x₁), gradP x₁⟫_ℝ = ⟪Minv (gradP x₁), M (Minv (gradP x₁))⟫_ℝ := by
      rw [hMMinv]
    rw [h3]
    exact hMpsd _
  have hsym0 : ⟪M v₀, v₀⟫_ℝ = ⟪v₀, M v₀⟫_ℝ := (hMsym _ _).symm
  have hsym1 : ⟪M v₁, v₁⟫_ℝ = ⟪v₁, M v₁⟫_ℝ := (hMsym _ _).symm
  rw [hsym0, hsym1]
  nlinarith [sq_nonneg h]

/-- Post-processing state blending `α • zMid + (1 - α) • zImp` (Dinev et al. 2018). -/
def blendedStep (α : ℝ) (zMid zImp : E × E) : E × E := α • zMid + (1 - α) • zImp

lemma blendedStep_def (α : ℝ) (zMid zImp : E × E) :
    blendedStep α zMid zImp = α • zMid + (1 - α) • zImp := rfl

@[simp, grind =] lemma blendedStep_fst (α : ℝ) (zMid zImp : E × E) :
    (blendedStep α zMid zImp).1 = α • zMid.1 + (1 - α) • zImp.1 := rfl

@[simp, grind =] lemma blendedStep_snd (α : ℝ) (zMid zImp : E × E) :
    (blendedStep α zMid zImp).2 = α • zMid.2 + (1 - α) • zImp.2 := rfl

/-- Non-convex positional admissibility contrast (L652): even when both `zMid` and `zImp` satisfy a
non-convex positional obstacle constraint `1 ≤ ‖x‖` in `EuclideanSpace ℝ (Fin 2)`, their midpoint
`blendedStep (1 / 2)` can violate it (`‖(1 / 2, 1 / 2)‖ = 1 / √2 < 1`). -/
theorem blending_violates_nonconvex_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let admissible : Set V := {x | 1 ≤ ‖x‖}
    let e₀ : V := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    let e₁ : V := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
    let zMid : V × V := (e₀, 0)
    let zImp : V × V := (e₁, 0)
    zMid.1 ∈ admissible ∧ zImp.1 ∈ admissible ∧
      (blendedStep (1 / 2) zMid zImp).1 ∉ admissible := by
  intro V admissible e₀ e₁ zMid zImp
  have he₀ : ‖e₀‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀, Fin.sum_univ_two]
  have he₁ : ‖e₁‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₁, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ ‖e₀‖; nlinarith [norm_nonneg e₀]
  · change 1 ≤ ‖e₁‖; nlinarith [norm_nonneg e₁]
  · simp only [admissible, Set.mem_ofPred_eq, not_le, blendedStep_fst]
    have hmid : ‖(1 / 2 : ℝ) • zMid.1 + (1 - 1 / 2 : ℝ) • zImp.1‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(1 / 2 : ℝ) * 1 + (1 - 1 / 2 : ℝ) * 0‖ ^ 2 +
        ‖(1 / 2 : ℝ) * 0 + (1 - 1 / 2 : ℝ) * 1‖ ^ 2 < 1 ^ 2
      norm_num
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • zMid.1 + (1 - 1 / 2 : ℝ) • zImp.1)]

end Blending

/-! ### 4. Decoupled Method, PRK Realization, A-search / A-1, and Invariants -/

section DecoupledMethod

/-- The decoupled $\alpha$-method step $\Xi_\alpha$ (eq. (5)): keeps the position of $\Phi$ and
affinely interpolates the momentum between $\Phi$ and $\Phi^*$:
`x₁ = zTilde.1`, `p₁ = α • zStar.2 + (1 - α) • zTilde.2`. -/
def decoupledStep {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (α : ℝ) (zTilde zStar : P × Q) : P × Q :=
  (zTilde.1, α • zStar.2 + (1 - α) • zTilde.2)

lemma decoupledStep_def {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (α : ℝ) (zTilde zStar : P × Q) :
    decoupledStep α zTilde zStar = (zTilde.1, α • zStar.2 + (1 - α) • zTilde.2) := rfl

@[simp, grind =] lemma decoupledStep_fst {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (α : ℝ) (zTilde zStar : P × Q) : (decoupledStep α zTilde zStar).1 = zTilde.1 := rfl

@[simp, grind =] lemma decoupledStep_snd {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (α : ℝ) (zTilde zStar : P × Q) :
    (decoupledStep α zTilde zStar).2 = α • zStar.2 + (1 - α) • zTilde.2 := rfl

/-- The decoupled symplectic method $\Xi_1$: position from $\Phi$ and momentum from $\Phi^*$. -/
def decoupledSymplecticStep {P Q : Type*} (zTilde zStar : P × Q) : P × Q :=
  (zTilde.1, zStar.2)

lemma decoupledSymplecticStep_def {P Q : Type*} (zTilde zStar : P × Q) :
    decoupledSymplecticStep zTilde zStar = (zTilde.1, zStar.2) := rfl

@[simp, grind =] lemma decoupledSymplecticStep_fst {P Q : Type*} (zTilde zStar : P × Q) :
    (decoupledSymplecticStep zTilde zStar).1 = zTilde.1 := rfl

@[simp, grind =] lemma decoupledSymplecticStep_snd {P Q : Type*} (zTilde zStar : P × Q) :
    (decoupledSymplecticStep zTilde zStar).2 = zStar.2 := rfl

@[simp] theorem decoupledStep_one {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (zTilde zStar : P × Q) :
    decoupledStep 1 zTilde zStar = decoupledSymplecticStep zTilde zStar := by
  simp [decoupledStep_def, decoupledSymplecticStep_def]

@[simp] theorem decoupledStep_zero {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (zTilde zStar : P × Q) :
    decoupledStep 0 zTilde zStar = zTilde := by
  ext <;> simp [decoupledStep_def]

/-- Decoupled $\alpha$-method always preserves arbitrary positional admissibility constraints
satisfied by the implicit branch `zTilde.1`. -/
theorem decoupledStep_mem_admissible {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    {C : Set P} (α : ℝ) {zTilde zStar : P × Q} (hz : zTilde.1 ∈ C) :
    (decoupledStep α zTilde zStar).1 ∈ C := hz

/-- Block-diagonal `(s + s) × (s + s)` matrix `diag(A, B)` used by `decoupledSymplecticPRK`. -/
def blockDiagMatrix {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin (s + s)) (Fin (s + s)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < s then
      if hj : j.1 < s then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < s then 0 else B ⟨i.1 - s, by omega⟩ ⟨j.1 - s, by omega⟩

lemma blockDiagMatrix_def {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    blockDiagMatrix A B =
      Matrix.of fun i j ↦
        if hi : i.1 < s then
          if hj : j.1 < s then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else
          if hj : j.1 < s then 0 else B ⟨i.1 - s, by omega⟩ ⟨j.1 - s, by omega⟩ := rfl

@[simp, grind =] lemma blockDiagMatrix_castAdd_castAdd {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) : blockDiagMatrix A B (Fin.castAdd s i) (Fin.castAdd s j) = A i j := by
  simp [blockDiagMatrix, i.isLt, j.isLt]

@[simp, grind =] lemma blockDiagMatrix_castAdd_addNat {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) : blockDiagMatrix A B (Fin.castAdd s i) (j.addNat s) = 0 := by
  simp [blockDiagMatrix, Fin.addNat, i.isLt]

@[simp, grind =] lemma blockDiagMatrix_addNat_castAdd {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) : blockDiagMatrix A B (i.addNat s) (Fin.castAdd s j) = 0 := by
  simp [blockDiagMatrix, Fin.addNat, j.isLt]

@[simp, grind =] lemma blockDiagMatrix_addNat_addNat {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) : blockDiagMatrix A B (i.addNat s) (j.addNat s) = B i j := by
  simp [blockDiagMatrix, Fin.addNat]

/-- Realization of the decoupled symplectic method $\Xi_1$ on `T` as a `2s`-stage partitioned
Runge–Kutta tableau `PartitionedButcherTableau (s + s)` with block-diagonal coefficient matrix
`diag(A, A†)` and decoupled weights `[b, 0]` / `[0, b]`. -/
def decoupledSymplecticPRK {s : ℕ} (T : ButcherTableau s) :
    PartitionedButcherTableau (s + s) where
  pos :=
    { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
      weights := fun i ↦ if hi : i.1 < s then T.weights ⟨i.1, hi⟩ else 0
      nodes := fun i ↦
        if hi : i.1 < s then T.nodes ⟨i.1, hi⟩ else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }
  mom :=
    { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
      weights := fun i ↦ if hi : i.1 < s then 0 else T.symmAdjoint.weights ⟨i.1 - s, by omega⟩
      nodes := fun i ↦
        if hi : i.1 < s then T.nodes ⟨i.1, hi⟩ else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }

lemma decoupledSymplecticPRK_def {s : ℕ} (T : ButcherTableau s) :
    decoupledSymplecticPRK T =
      { pos :=
          { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
            weights := fun i ↦ if hi : i.1 < s then T.weights ⟨i.1, hi⟩ else 0
            nodes := fun i ↦
              if hi : i.1 < s then T.nodes ⟨i.1, hi⟩
              else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }
        mom :=
          { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
            weights := fun i ↦
              if hi : i.1 < s then 0 else T.symmAdjoint.weights ⟨i.1 - s, by omega⟩
            nodes := fun i ↦
              if hi : i.1 < s then T.nodes ⟨i.1, hi⟩
              else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ } } := rfl

@[simp, grind =] lemma decoupledSymplecticPRK_pos_matrix {s : ℕ} (T : ButcherTableau s) :
    (decoupledSymplecticPRK T).pos.matrix = blockDiagMatrix T.matrix T.symmAdjoint.matrix := rfl

@[simp, grind =] lemma decoupledSymplecticPRK_mom_matrix {s : ℕ} (T : ButcherTableau s) :
    (decoupledSymplecticPRK T).mom.matrix = blockDiagMatrix T.matrix T.symmAdjoint.matrix := rfl

@[simp] lemma decoupledSymplecticPRK_pos_weights_castAdd {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) : (decoupledSymplecticPRK T).pos.weights (Fin.castAdd s i) = T.weights i := by
  simp [decoupledSymplecticPRK, Fin.castAdd]

@[simp] lemma decoupledSymplecticPRK_pos_weights_addNat {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) : (decoupledSymplecticPRK T).pos.weights (i.addNat s) = 0 := by
  simp [decoupledSymplecticPRK, Fin.addNat]

@[simp] lemma decoupledSymplecticPRK_mom_weights_castAdd {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) : (decoupledSymplecticPRK T).mom.weights (Fin.castAdd s i) = 0 := by
  simp [decoupledSymplecticPRK, Fin.castAdd]

@[simp] lemma decoupledSymplecticPRK_mom_weights_addNat {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) :
    (decoupledSymplecticPRK T).mom.weights (i.addNat s) = T.symmAdjoint.weights i := by
  simp [decoupledSymplecticPRK, Fin.addNat]

@[simp, grind =] lemma decoupledSymplecticPRK_pos_nodes_castAdd {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) : (decoupledSymplecticPRK T).pos.nodes (Fin.castAdd s i) = T.nodes i := by
  simp [decoupledSymplecticPRK, Fin.castAdd]

@[simp, grind =] lemma decoupledSymplecticPRK_pos_nodes_addNat {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) :
    (decoupledSymplecticPRK T).pos.nodes (i.addNat s) = T.symmAdjoint.nodes i := by
  simp [decoupledSymplecticPRK, Fin.addNat]

@[simp, grind =] lemma decoupledSymplecticPRK_mom_nodes_castAdd {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) : (decoupledSymplecticPRK T).mom.nodes (Fin.castAdd s i) = T.nodes i := by
  simp [decoupledSymplecticPRK, Fin.castAdd]

@[simp, grind =] lemma decoupledSymplecticPRK_mom_nodes_addNat {s : ℕ} (T : ButcherTableau s)
    (i : Fin s) :
    (decoupledSymplecticPRK T).mom.nodes (i.addNat s) = T.symmAdjoint.nodes i := by
  simp [decoupledSymplecticPRK, Fin.addNat]

/-- Stage fixed-point equivalence and exact output agreement between `decoupledSymplecticPRK T`
and running `T` and `T.symmAdjoint` independently on `Fin s`. -/
theorem decoupledSymplecticPRK_stage_iff {s : ℕ} {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (T : ButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin (s + s) → P × Q) :
    ((decoupledSymplecticPRK T).IsStageSolution F h z₀ Y ↔
        T.IsStageSolution F h z₀ (fun i ↦ Y (Fin.castAdd s i)) ∧
        T.symmAdjoint.IsStageSolution F h z₀ (fun i ↦ Y (Fin.natAdd s i))) ∧
      (decoupledSymplecticPRK T).stageOut F h z₀ Y =
        decoupledSymplecticStep (T.stageOut F h z₀ (fun i ↦ Y (Fin.castAdd s i)))
          (T.symmAdjoint.stageOut F h z₀ (fun i ↦ Y (Fin.natAdd s i))) := by
  have hblk_cc : ∀ i j : Fin s,
      blockDiagMatrix T.matrix T.symmAdjoint.matrix (Fin.castAdd s i) (Fin.castAdd s j) =
        T.matrix i j := fun i j ↦ by simp [blockDiagMatrix, i.isLt, j.isLt]
  have hblk_cn : ∀ i j : Fin s,
      blockDiagMatrix T.matrix T.symmAdjoint.matrix (Fin.castAdd s i) (Fin.natAdd s j) = 0 :=
    fun i j ↦ by simp [blockDiagMatrix, i.isLt]
  have hblk_nc : ∀ i j : Fin s,
      blockDiagMatrix T.matrix T.symmAdjoint.matrix (Fin.natAdd s i) (Fin.castAdd s j) = 0 :=
    fun i j ↦ by simp [blockDiagMatrix, j.isLt]
  have hblk_nn : ∀ i j : Fin s,
      blockDiagMatrix T.matrix T.symmAdjoint.matrix (Fin.natAdd s i) (Fin.natAdd s j) =
        T.symmAdjoint.matrix i j := fun i j ↦ by simp [blockDiagMatrix]
  have hpos_m : (decoupledSymplecticPRK T).pos.matrix =
      blockDiagMatrix T.matrix T.symmAdjoint.matrix := rfl
  have hmom_m : (decoupledSymplecticPRK T).mom.matrix =
      blockDiagMatrix T.matrix T.symmAdjoint.matrix := rfl
  constructor
  · rw [PartitionedButcherTableau.isStageSolution_iff, Fin.forall_fin_add,
      isStageSolution_iff_forall, isStageSolution_iff_forall]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
    · rw [Prod.ext_iff, Prod.ext_iff]
      simp only [PartitionedButcherTableau.stageMap_fst, PartitionedButcherTableau.stageMap_snd,
        hpos_m, hmom_m, Fin.sum_univ_add, hblk_cc, hblk_cn, zero_smul, Finset.sum_const_zero,
        add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum,
        Prod.snd_sum, eq_comm]
    · rw [Prod.ext_iff, Prod.ext_iff]
      simp only [PartitionedButcherTableau.stageMap_fst, PartitionedButcherTableau.stageMap_snd,
        hpos_m, hmom_m, Fin.sum_univ_add, hblk_nc, hblk_nn, zero_smul, Finset.sum_const_zero,
        zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum,
        Prod.snd_sum, symmAdjoint_matrix_apply, eq_comm]
  · ext
    · simp only [PartitionedButcherTableau.stageOut_fst, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
        decoupledSymplecticPRK_pos_weights_castAdd, decoupledSymplecticPRK_pos_weights_addNat,
        zero_smul, Finset.sum_const_zero, add_zero, decoupledSymplecticStep_fst, stageOut_apply,
        Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    · simp only [PartitionedButcherTableau.stageOut_snd, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
        decoupledSymplecticPRK_mom_weights_castAdd, decoupledSymplecticPRK_mom_weights_addNat,
        zero_smul, Finset.sum_const_zero, zero_add, decoupledSymplecticStep_snd, stageOut_apply,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sum, symmAdjoint_weights_apply]

/-- Non-symplecticity separation (L682, L711): `decoupledSymplecticPRK backwardEulerTableau`
does not satisfy the Cooper–Sanz-Serna PRK symplecticity criterion
(`pos.weights 0 ≠ mom.weights 0`), even though $\Xi_1$ is linearly symplectic. -/
theorem not_isSymplectic_decoupledSymplecticPRK_backwardEuler :
    ¬ (decoupledSymplecticPRK backwardEulerTableau).IsSymplectic := by
  intro ⟨hw, _⟩
  have h0 := hw 0
  simp [decoupledSymplecticPRK] at h0

section ASearchVelocity
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Velocity-form decoupled $\alpha$-method specialized to implicit Euler (A-search, eqs. (6)–(8)):
given implicit Euler position `x₁`, sets `w₁ = v₀ - h M⁻¹ ∇P(x₁)`, `vExp = v₀ - h M⁻¹ ∇P(x₀)`, and
`v₁ = (1 - α) w₁ + α vExp`. -/
def aSearchVelStep (Minv : E →L[ℝ] E) (gradP : E → E) (h α : ℝ) (x₀ v₀ x₁ : E) : E × E :=
  let w₁ := v₀ - h • Minv (gradP x₁)
  let vExp := v₀ - h • Minv (gradP x₀)
  (x₁, (1 - α) • w₁ + α • vExp)

lemma aSearchVelStep_def (Minv : E →L[ℝ] E) (gradP : E → E) (h α : ℝ) (x₀ v₀ x₁ : E) :
    aSearchVelStep Minv gradP h α x₀ v₀ x₁ =
      (x₁, (1 - α) • (v₀ - h • Minv (gradP x₁)) + α • (v₀ - h • Minv (gradP x₀))) := rfl

@[simp, grind =] lemma aSearchVelStep_fst (Minv : E →L[ℝ] E) (gradP : E → E)
    (h α : ℝ) (x₀ v₀ x₁ : E) : (aSearchVelStep Minv gradP h α x₀ v₀ x₁).1 = x₁ := rfl

@[simp, grind =] lemma aSearchVelStep_snd (Minv : E →L[ℝ] E) (gradP : E → E)
    (h α : ℝ) (x₀ v₀ x₁ : E) :
    (aSearchVelStep Minv gradP h α x₀ v₀ x₁).2 =
      (1 - α) • (v₀ - h • Minv (gradP x₁)) + α • (v₀ - h • Minv (gradP x₀)) := rfl

/-- Equivalent weighted-force formulation of A-search (eq. (9)):
`v₁ = v₀ - h M⁻¹ ((1 - α) ∇P(x₁) + α ∇P(x₀))`. -/
theorem aSearchVelStep_eq_weighted_force (Minv : E →L[ℝ] E) (gradP : E → E)
    (h α : ℝ) (x₀ v₀ x₁ : E) :
    (aSearchVelStep Minv gradP h α x₀ v₀ x₁).2 =
      v₀ - h • Minv ((1 - α) • gradP x₁ + α • gradP x₀) := by
  simp only [aSearchVelStep_snd, map_add, map_sub, map_smul, smul_add, smul_sub, sub_smul,
    one_smul, smul_smul]
  rw [show (1 - α) * h = h - h * α by ring, show α * h = h * α by ring, sub_smul]
  abel

/-- Equivalent force-difference correction formulation of A-search (eq. (10)):
`v₁ = w₁ - α h M⁻¹ (∇P(x₀) - ∇P(x₁))`. -/
theorem aSearchVelStep_eq_correction (Minv : E →L[ℝ] E) (gradP : E → E)
    (h α : ℝ) (x₀ v₀ x₁ : E) :
    (aSearchVelStep Minv gradP h α x₀ v₀ x₁).2 =
      (v₀ - h • Minv (gradP x₁)) - (α * h) • Minv (gradP x₀ - gradP x₁) := by
  simp only [aSearchVelStep_snd, map_sub, smul_sub, sub_smul, one_smul, smul_smul]
  rw [show (1 - α) * h = h - α * h by ring, sub_smul]
  abel

end ASearchVelocity

/-- Equivalence between `aSearchVelStep` and `decoupledStep α` on the backward Euler and forward
Euler stage solutions of `hamiltonianVecField`. -/
theorem aSearchVelStep_eq_decoupledStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M Minv : E →L[ℝ] E) (gradP : E → E)
    (hMinvM : ∀ u : E, Minv (M u) = u) (hMMinv : ∀ u : E, M (Minv u) = u)
    (h α : ℝ) (x₀ v₀ x₁ : E)
    (hx₁ : x₁ = x₀ + h • (v₀ - h • Minv (gradP x₁))) :
    legendreTransformMap M (aSearchVelStep Minv gradP h α x₀ v₀ x₁) =
      decoupledStep α
        (backwardEulerTableau.stageOut (hamiltonianVecField Minv gradP) h
          (legendreTransformMap M (x₀, v₀))
          (fun _ ↦ legendreTransformMap M (x₁, v₀ - h • Minv (gradP x₁))))
        (forwardEulerTableau.stageOut (hamiltonianVecField Minv gradP) h
          (legendreTransformMap M (x₀, v₀))
          (fun _ ↦ legendreTransformMap M (x₀, v₀))) := by
  ext
  · simp only [legendreTransformMap_apply, decoupledStep_fst, stageOut_apply,
      Fin.sum_univ_one, backwardEulerTableau_weights_apply, one_smul, hamiltonianVecField_apply,
      hMinvM, Prod.fst_add, Prod.smul_fst]
    exact hx₁
  · simp only [aSearchVelStep_def, legendreTransformMap_apply, decoupledStep_snd,
      stageOut_apply, Fin.sum_univ_one, backwardEulerTableau_weights_apply,
      forwardEulerTableau_weights_apply, one_smul, hamiltonianVecField_apply, hMinvM,
      Prod.snd_add, Prod.smul_snd, map_add, map_sub, map_smul, hMMinv, smul_add, smul_sub,
      sub_smul, one_smul, smul_smul]
    rw [show (1 - α) * h = h - α * h by ring, sub_smul]
    abel_nf
    simp only [add_smul, neg_smul, smul_neg]
    abel_nf

section ASearchVelocity
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The A-1 integrator, i.e. `aSearchVelStep` with fixed `α = 1`. -/
def a1VelStep (Minv : E →L[ℝ] E) (gradP : E → E) (h : ℝ) (x₀ v₀ x₁ : E) : E × E :=
  aSearchVelStep Minv gradP h 1 x₀ v₀ x₁

lemma a1VelStep_def (Minv : E →L[ℝ] E) (gradP : E → E) (h : ℝ) (x₀ v₀ x₁ : E) :
    a1VelStep Minv gradP h x₀ v₀ x₁ = aSearchVelStep Minv gradP h 1 x₀ v₀ x₁ := rfl

@[simp, grind =] lemma a1VelStep_fst (Minv : E →L[ℝ] E) (gradP : E → E)
    (h : ℝ) (x₀ v₀ x₁ : E) : (a1VelStep Minv gradP h x₀ v₀ x₁).1 = x₁ := rfl

@[simp, grind =] lemma a1VelStep_snd (Minv : E →L[ℝ] E) (gradP : E → E)
    (h : ℝ) (x₀ v₀ x₁ : E) :
    (a1VelStep Minv gradP h x₀ v₀ x₁).2 = v₀ - h • Minv (gradP x₀) := by
  simp [a1VelStep_def, aSearchVelStep_snd]

end ASearchVelocity

/-- **Linear Momentum Conservation for `decoupledStep`**: if a total linear momentum functional
`momSum : Q → R` is conserved by both the base update `zTilde` and the adjoint update `zStar`,
then `decoupledStep α zTilde zStar` conserves `momSum` for every `α : ℝ`. -/
theorem decoupledStep_linearMomentum {P Q R : Type*} [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup R] [Module ℝ R] (momSum : Q →ₗ[ℝ] R) (α : ℝ)
    {z₀ zTilde zStar : P × Q}
    (hTilde : momSum zTilde.2 = momSum z₀.2)
    (hStar : momSum zStar.2 = momSum z₀.2) :
    momSum (decoupledStep α zTilde zStar).2 = momSum z₀.2 := by
  simp only [decoupledStep_snd, map_add, map_smul, hStar, hTilde, ← add_smul]
  norm_num

/-- **Linear Momentum Conservation for A-search** on a multi-particle system `Fin N → E` with
masses `m : Fin N → ℝ`: whenever internal forces satisfy Newton's third law `∑ k, gradP x k = 0`,
total linear momentum `∑ k, m k • v k` is exactly conserved for all `α : ℝ`. -/
theorem aSearchVelStep_linearMomentum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (m : Fin N → ℝ) (hm_ne : ∀ k : Fin N, m k ≠ 0)
    (gradP : (Fin N → E) → (Fin N → E))
    (hzero : ∀ x : Fin N → E, ∑ k : Fin N, gradP x k = 0)
    (h α : ℝ) (x₀ v₀ x₁ : Fin N → E) :
    let Minv : (Fin N → E) →L[ℝ] (Fin N → E) :=
      ContinuousLinearMap.pi fun k ↦ (m k)⁻¹ • ContinuousLinearMap.proj k
    ∑ k : Fin N, m k • (aSearchVelStep Minv gradP h α x₀ v₀ x₁).2 k =
      ∑ k : Fin N, m k • v₀ k := by
  intro Minv
  rw [aSearchVelStep_eq_weighted_force]
  have hcomp : ∀ k : Fin N,
      m k • (v₀ - h • Minv ((1 - α) • gradP x₁ + α • gradP x₀)) k =
      m k • v₀ k - h • ((1 - α) • gradP x₁ k + α • gradP x₀ k) := fun k ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Minv, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_sub, smul_smul]
    rw [mul_left_comm, mul_inv_cancel₀ (hm_ne k), mul_one]
  simp only [hcomp, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    hzero x₁, hzero x₀, smul_zero, add_zero, sub_zero]

end DecoupledMethod

/-! ### 5. A-search Energy Formula, Exponential Decay, Friction, and Algorithm 1 -/

section EnergyControlAndFriction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form quadratic energy polynomial $H_{n+1}(\alpha)$ (eqs. (11)–(12)). -/
def decoupledEnergyPoly (Minv : E →L[ℝ] E) (P : E → ℝ) (x₁ pTilde pStar : E) (α : ℝ) : ℝ :=
  P x₁ + (1 / 2 : ℝ) * ⟪pTilde, Minv pTilde⟫_ℝ + α * ⟪pTilde, Minv (pStar - pTilde)⟫_ℝ +
    α ^ 2 * ((1 / 2 : ℝ) * ⟪pStar - pTilde, Minv (pStar - pTilde)⟫_ℝ)

lemma decoupledEnergyPoly_def (Minv : E →L[ℝ] E) (P : E → ℝ) (x₁ pTilde pStar : E)
    (α : ℝ) :
    decoupledEnergyPoly Minv P x₁ pTilde pStar α =
      P x₁ + (1 / 2 : ℝ) * ⟪pTilde, Minv pTilde⟫_ℝ + α * ⟪pTilde, Minv (pStar - pTilde)⟫_ℝ +
        α ^ 2 * ((1 / 2 : ℝ) * ⟪pStar - pTilde, Minv (pStar - pTilde)⟫_ℝ) := rfl

@[simp, grind =] lemma decoupledEnergyPoly_apply (Minv : E →L[ℝ] E) (P : E → ℝ)
    (x₁ pTilde pStar : E) (α : ℝ) :
    decoupledEnergyPoly Minv P x₁ pTilde pStar α =
      P x₁ + (1 / 2 : ℝ) * ⟪pTilde, Minv pTilde⟫_ℝ + α * ⟪pTilde, Minv (pStar - pTilde)⟫_ℝ +
        α ^ 2 * ((1 / 2 : ℝ) * ⟪pStar - pTilde, Minv (pStar - pTilde)⟫_ℝ) := rfl

/-- Exact agreement between `separableHamiltonian` of `decoupledStep α` and the quadratic
polynomial `decoupledEnergyPoly`. -/
theorem decoupledEnergyPoly_eq_separableHamiltonian (Minv : E →L[ℝ] E) (P : E → ℝ)
    (hSym : ∀ u w : E, ⟪u, Minv w⟫_ℝ = ⟪Minv u, w⟫_ℝ)
    (α : ℝ) (zTilde zStar : E × E) :
    separableHamiltonian Minv P (decoupledStep α zTilde zStar) =
      decoupledEnergyPoly Minv P zTilde.1 zTilde.2 zStar.2 α := by
  have hp : α • zStar.2 + (1 - α) • zTilde.2 = zTilde.2 + α • (zStar.2 - zTilde.2) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  simp only [separableHamiltonian_def, decoupledStep_fst, decoupledStep_snd, hp,
    decoupledEnergyPoly_apply, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have h1 : ⟪zStar.2 - zTilde.2, Minv zTilde.2⟫_ℝ = ⟪zTilde.2, Minv (zStar.2 - zTilde.2)⟫_ℝ := by
    rw [real_inner_comm, ← hSym]
  rw [h1]
  ring

/-- Clipped quadratic solver choosing the root of `a + b α + c α^2 = E_target` closer to `1`
when `c > 0` and discriminant `b^2 - 4 c (a - E_target) ≥ 0`, clamped to `[α_min, α_max]`. -/
def aSearchAlpha (a b c E_target α_min α_max : ℝ) : ℝ :=
  let disc := b ^ 2 - 4 * c * (a - E_target)
  let raw :=
    if 0 < c then
      if 0 ≤ disc then
        let r₁ := (-b + Real.sqrt disc) / (2 * c)
        let r₂ := (-b - Real.sqrt disc) / (2 * c)
        if |r₁ - 1| ≤ |r₂ - 1| then r₁ else r₂
      else -b / (2 * c)
    else if b = 0 then 1 else (E_target - a) / b
  max α_min (min α_max raw)

lemma aSearchAlpha_def (a b c E_target α_min α_max : ℝ) :
    aSearchAlpha a b c E_target α_min α_max =
      let disc := b ^ 2 - 4 * c * (a - E_target)
      let raw :=
        if 0 < c then
          if 0 ≤ disc then
            let r₁ := (-b + Real.sqrt disc) / (2 * c)
            let r₂ := (-b - Real.sqrt disc) / (2 * c)
            if |r₁ - 1| ≤ |r₂ - 1| then r₁ else r₂
          else -b / (2 * c)
        else if b = 0 then 1 else (E_target - a) / b
      max α_min (min α_max raw) := rfl

/-- `aSearchAlpha` always returns a value in `[α_min, α_max]` whenever `α_min ≤ α_max`. -/
theorem aSearchAlpha_mem_Icc (a b c E_target : ℝ) {α_min α_max : ℝ} (hα : α_min ≤ α_max) :
    aSearchAlpha a b c E_target α_min α_max ∈ Set.Icc α_min α_max := by
  rw [aSearchAlpha_def]
  exact ⟨le_max_left _ _, max_le hα (min_le_left _ _)⟩

/-- When `c > 0`, the discriminant is nonnegative, and the root closer to `1` lies in
`[α_min, α_max]`, `aSearchAlpha` exactly attains the energy target `E_target`. -/
theorem aSearchAlpha_eq_of_root_mem {a b c E_target α_min α_max : ℝ}
    (hc : 0 < c) (hdisc : 0 ≤ b ^ 2 - 4 * c * (a - E_target))
    (hmem : (let r₁ := (-b + Real.sqrt (b ^ 2 - 4 * c * (a - E_target))) / (2 * c)
      let r₂ := (-b - Real.sqrt (b ^ 2 - 4 * c * (a - E_target))) / (2 * c)
      (if |r₁ - 1| ≤ |r₂ - 1| then r₁ else r₂) ∈ Set.Icc α_min α_max)) :
    let α := aSearchAlpha a b c E_target α_min α_max
    a + b * α + c * α ^ 2 = E_target := by
  set d := Real.sqrt (b ^ 2 - 4 * c * (a - E_target))
  have hd2 : d ^ 2 = b ^ 2 - 4 * c * (a - E_target) := Real.sq_sqrt hdisc
  have hcne : c ≠ 0 := hc.ne'
  set r₁ := (-b + d) / (2 * c)
  set r₂ := (-b - d) / (2 * c)
  set r := if |r₁ - 1| ≤ |r₂ - 1| then r₁ else r₂
  have hα : aSearchAlpha a b c E_target α_min α_max = r := by
    rw [aSearchAlpha_def]
    dsimp only
    simp only [hc, hdisc, ↓reduceIte]
    change max α_min (min α_max r) = r
    rw [min_eq_right hmem.2, max_eq_right hmem.1]
  rw [hα]
  by_cases hle : |r₁ - 1| ≤ |r₂ - 1|
  · simp only [r, hle, ↓reduceIte, r₁]
    field_simp [hcne]
    nlinarith [hd2]
  · simp only [r, hle, ↓reduceIte, r₂]
    field_simp [hcne]
    nlinarith [hd2]

/-- Exponential energy-decay target relative to ground energy $E_g$ with time constant $\tau$:
$E_n = E_g + e^{-n h / \tau}(E_0 - E_g)$ (L844). -/
def expDecayTarget (E₀ E_g h τ : ℝ) (n : ℕ) : ℝ :=
  E_g + Real.exp (-((n : ℝ) * h / τ)) * (E₀ - E_g)

lemma expDecayTarget_def (E₀ E_g h τ : ℝ) (n : ℕ) :
    expDecayTarget E₀ E_g h τ n = E_g + Real.exp (-((n : ℝ) * h / τ)) * (E₀ - E_g) := rfl

@[simp] lemma expDecayTarget_zero (E₀ E_g h τ : ℝ) : expDecayTarget E₀ E_g h τ 0 = E₀ := by
  simp [expDecayTarget_def]

/-- Step-by-step exponential decay recurrence `E_{n+1} - E_g = e^{-h/τ} (E_n - E_g)`. -/
theorem expDecayTarget_succ (E₀ E_g h τ : ℝ) (n : ℕ) :
    expDecayTarget E₀ E_g h τ (n + 1) - E_g =
      Real.exp (-(h / τ)) * (expDecayTarget E₀ E_g h τ n - E_g) := by
  simp only [expDecayTarget_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Monotone decay of `expDecayTarget` for `E_g ≤ E₀`, `0 ≤ h`, `0 < τ`. -/
theorem expDecayTarget_antitone {E₀ E_g h τ : ℝ}
    (hE : E_g ≤ E₀) (hh : 0 ≤ h) (hτ : 0 < τ) :
    Antitone (expDecayTarget E₀ E_g h τ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hle : Real.exp (-(((n + 1 : ℕ) : ℝ) * h / τ)) ≤ Real.exp (-((n : ℝ) * h / τ)) := by
    rw [Real.exp_le_exp]
    have hdiv : 0 ≤ h / τ := div_nonneg hh hτ.le
    push_cast
    linarith [show ((n : ℝ) + 1) * h / τ - (n : ℝ) * h / τ = h / τ by ring]
  simpa [expDecayTarget_def] using mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hE)

/-- Instability of explicit friction velocity update `v_{n+1} = v_n - h (c / m) v_n`
on the damped oscillator when `2 * m < h * c` (L868–871): iterates grow unboundedly. -/
theorem dampedOscillatorExplicit_unstable {m c h v₀ : ℝ}
    (hm : 0 < m) (hcond : 2 * m < h * c) (hv₀ : v₀ ≠ 0) :
    let factor : ℝ := 1 - h * c / m
    1 < |factor| ∧
      Filter.Tendsto (fun n : ℕ ↦ |factor ^ n * v₀|) Filter.atTop Filter.atTop := by
  intro factor
  have hlt : factor < -1 := by
    dsimp only [factor]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
    norm_num
    rw [lt_div_iff₀ hm]
    linarith
  have hgt : 1 < |factor| := by rw [abs_of_neg (by linarith)]; linarith
  refine ⟨hgt, ?_⟩
  simp_rw [abs_mul, abs_pow]
  exact Filter.Tendsto.atTop_mul_const (abs_pos.mpr hv₀)
    (tendsto_pow_atTop_atTop_of_one_lt hgt)

/-- Semi-implicit quadratic friction/damping potential $P_n(x) = \frac{\mu h}{2}
\langle (x - x_n)/h, \Lambda_n (x - x_n)/h \rangle$ (eq. (14)), guarded at `h = 0`. -/
def frictionPotential (Λ : E →L[ℝ] E) (μ h : ℝ) (x₀ x : E) : ℝ :=
  if h = 0 then 0 else (μ * h / 2) * ⟪(1 / h) • (x - x₀), Λ ((1 / h) • (x - x₀))⟫_ℝ

lemma frictionPotential_def (Λ : E →L[ℝ] E) (μ h : ℝ) (x₀ x : E) :
    frictionPotential Λ μ h x₀ x =
      if h = 0 then 0 else (μ * h / 2) * ⟪(1 / h) • (x - x₀), Λ ((1 / h) • (x - x₀))⟫_ℝ := rfl

@[simp] lemma frictionPotential_zero_h (Λ : E →L[ℝ] E) (μ : ℝ) (x₀ x : E) :
    frictionPotential Λ μ 0 x₀ x = 0 := by simp [frictionPotential_def]

@[simp] lemma frictionPotential_of_ne_zero (Λ : E →L[ℝ] E) (μ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (x₀ x : E) :
    frictionPotential Λ μ h x₀ x =
      (μ * h / 2) * ⟪(1 / h) • (x - x₀), Λ ((1 / h) • (x - x₀))⟫_ℝ := by
  simp [frictionPotential_def, hh]

private lemma hasFDerivAt_quadForm (A : E →L[ℝ] E) (hA : ∀ u w : E, ⟪u, A w⟫_ℝ = ⟪A u, w⟫_ℝ)
    (x : E) :
    HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ) (innerSL ℝ (A x)) x := by
  have hpair : HasFDerivAt (fun u : E ↦ ⟪u, A u⟫_ℝ)
      ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ E).prod A)) x :=
    HasFDerivAt.inner ℝ (hasFDerivAt_id x) A.hasFDerivAt
  have hder : ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, A x)).comp
      ((ContinuousLinearMap.id ℝ E).prod A))) = innerSL ℝ (A x) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      smul_eq_mul, hA x v]
    rw [real_inner_comm v (A x)]
    ring
  rw [← hder]
  exact hpair.const_smul (1 / 2 : ℝ)

/-- Fréchet gradient of `frictionPotential`: `∇P_n(x) = μ Λ ((x - x₀) / h) = -g_{n+1}`
for symmetric `Λ` and `h ≠ 0`. -/
theorem hasFDerivAt_frictionPotential (Λ : E →L[ℝ] E)
    (hSym : ∀ u w : E, ⟪u, Λ w⟫_ℝ = ⟪Λ u, w⟫_ℝ) (μ : ℝ) {h : ℝ} (hh : h ≠ 0) (x₀ x : E) :
    HasFDerivAt (frictionPotential Λ μ h x₀) (innerSL ℝ (μ • Λ ((1 / h) • (x - x₀)))) x := by
  have hfun : frictionPotential Λ μ h x₀ =
      fun u ↦ (μ * h) * ((1 / 2 : ℝ) * ⟪(1 / h) • (u - x₀), Λ ((1 / h) • (u - x₀))⟫_ℝ) := by
    ext u
    rw [frictionPotential_of_ne_zero Λ μ hh]
    ring
  rw [hfun]
  have hlin : HasFDerivAt (fun u : E ↦ (1 / h) • (u - x₀))
      ((1 / h) • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul (1 / h)
  have hq := (hasFDerivAt_quadForm Λ hSym ((1 / h) • (x - x₀))).comp x hlin
  have hscaled := hq.const_smul (μ * h)
  have hder : (μ * h) • (innerSL ℝ (Λ ((1 / h) • (x - x₀)))).comp
      ((1 / h) • ContinuousLinearMap.id ℝ E) =
      innerSL ℝ (μ • Λ ((1 / h) • (x - x₀))) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hh]
  rw [← hder]
  exact hscaled

/-- Implicit Euler optimization objective with friction potential `P_n` (Algorithm 1 line 2):
`½ ‖x - x₀ - h v₀‖_M^2 + h^2 P(x) + h^2 P_n(x)`. -/
def frictionOptObjective (M : E →L[ℝ] E) (P Pn : E → ℝ) (h : ℝ) (x₀ v₀ x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - x₀ - h • v₀, M (x - x₀ - h • v₀)⟫_ℝ + h ^ 2 * P x + h ^ 2 * Pn x

lemma frictionOptObjective_def (M : E →L[ℝ] E) (P Pn : E → ℝ) (h : ℝ) (x₀ v₀ x : E) :
    frictionOptObjective M P Pn h x₀ v₀ x =
      (1 / 2 : ℝ) * ⟪x - x₀ - h • v₀, M (x - x₀ - h • v₀)⟫_ℝ + h ^ 2 * P x + h ^ 2 * Pn x :=
  rfl

/-- First-order optimality condition for `frictionOptObjective`: for `h ≠ 0`, `x₁` is a
critical point iff `w₁ = (1 / h) • (x₁ - x₀)` solves `M (w₁ - v₀) = -h • (gradP + gradPn)`. -/
theorem fderiv_frictionOptObjective_eq_zero_iff (M : E →L[ℝ] E)
    (hMsym : ∀ u w : E, ⟪u, M w⟫_ℝ = ⟪M u, w⟫_ℝ)
    (P Pn : E → ℝ) {h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ gP gPn : E)
    (hP : HasFDerivAt P (innerSL ℝ gP) x₁) (hPn : HasFDerivAt Pn (innerSL ℝ gPn) x₁) :
    fderiv ℝ (frictionOptObjective M P Pn h x₀ v₀) x₁ = 0 ↔
      M ((1 / h) • (x₁ - x₀) - v₀) = -h • (gP + gPn) := by
  have hshift : HasFDerivAt (fun x : E ↦ x - x₀ - h • v₀) (ContinuousLinearMap.id ℝ E) x₁ := by
    simpa [sub_sub] using (hasFDerivAt_id (𝕜 := ℝ) x₁).sub_const (x₀ + h • v₀)
  have hkin := (hasFDerivAt_quadForm M hMsym (x₁ - x₀ - h • v₀)).comp x₁ hshift
  have htot : HasFDerivAt (frictionOptObjective M P Pn h x₀ v₀)
      (innerSL ℝ (M (x₁ - x₀ - h • v₀) + h ^ 2 • gP + h ^ 2 • gPn)) x₁ := by
    have hsum := (hkin.add (hP.const_mul (h ^ 2))).add (hPn.const_mul (h ^ 2))
    have hfun : frictionOptObjective M P Pn h x₀ v₀ =
        fun x ↦ (1 / 2 : ℝ) * ⟪x - x₀ - h • v₀, M (x - x₀ - h • v₀)⟫_ℝ +
          h ^ 2 * P x + h ^ 2 * Pn x := rfl
    have hclm : (innerSL ℝ (M (x₁ - x₀ - h • v₀))).comp (ContinuousLinearMap.id ℝ E) +
        h ^ 2 • innerSL ℝ gP + h ^ 2 • innerSL ℝ gPn =
        innerSL ℝ (M (x₁ - x₀ - h • v₀) + h ^ 2 • gP + h ^ 2 • gPn) := by
      ext v; simp [innerSL_apply_apply]
    rw [hfun, ← hclm]
    exact hsum
  rw [htot.fderiv]
  have hinner0 : ∀ w : E, innerSL ℝ w = (0 : E →L[ℝ] ℝ) ↔ w = 0 := fun w ↦ by
    constructor
    · intro hw
      have hw' : ⟪w, w⟫_ℝ = 0 := by
        simpa [innerSL_apply_apply] using DFunLike.congr_fun hw w
      exact inner_self_eq_zero.mp hw'
    · intro hw; rw [hw, map_zero]
  rw [hinner0]
  have hid : M (x₁ - x₀ - h • v₀) + h ^ 2 • gP + h ^ 2 • gPn =
      h • (M ((1 / h) • (x₁ - x₀) - v₀) + h • (gP + gPn)) := by
    simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul, sq]
    rw [mul_one_div_cancel hh, one_smul]
    module
  rw [hid, smul_eq_zero, or_iff_right hh, add_eq_zero_iff_eq_neg, neg_smul]

/-- Frictional dissipation estimate $\mathcal{E}_{n+1} = 2 P_n(x_{n+1})$ (L907, L918). -/
def frictionDissipationEst (Λ : E →L[ℝ] E) (μ h : ℝ) (x₀ x₁ : E) : ℝ :=
  2 * frictionPotential Λ μ h x₀ x₁

lemma frictionDissipationEst_def (Λ : E →L[ℝ] E) (μ h : ℝ) (x₀ x₁ : E) :
    frictionDissipationEst Λ μ h x₀ x₁ = 2 * frictionPotential Λ μ h x₀ x₁ := rfl

/-- When `μ ≥ 0`, `0 < h`, and `Λ` is positive semidefinite, `frictionDissipationEst ≥ 0` and
equals `⟪μ • Λ ((1 / h) • (x₁ - x₀)), x₁ - x₀⟫_ℝ`. -/
theorem frictionDissipationEst_eq_and_nonneg (Λ : E →L[ℝ] E)
    (hPSD : ∀ u : E, 0 ≤ ⟪u, Λ u⟫_ℝ)
    {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h) (x₀ x₁ : E) :
    frictionDissipationEst Λ μ h x₀ x₁ = ⟪μ • Λ ((1 / h) • (x₁ - x₀)), x₁ - x₀⟫_ℝ ∧
      0 ≤ frictionDissipationEst Λ μ h x₀ x₁ := by
  rw [frictionDissipationEst_def, frictionPotential_of_ne_zero Λ μ hh.ne']
  have h1 : 2 * ((μ * h / 2) * ⟪(1 / h) • (x₁ - x₀), Λ ((1 / h) • (x₁ - x₀))⟫_ℝ) =
      ⟪μ • Λ ((1 / h) • (x₁ - x₀)), x₁ - x₀⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_left, map_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (x₁ - x₀)]
    have hhne := hh.ne'
    field_simp [hhne]
  have hpos : 0 ≤ μ * h / 2 := div_nonneg (mul_nonneg hμ hh.le) (by norm_num)
  exact ⟨h1, mul_nonneg (by norm_num) (mul_nonneg hpos (hPSD _))⟩

/-- Frictional exponential energy-decay recurrence `E_{n+1} - E_g = e^{-h/τ}(E_n - E_g - ℰ_n)`
(L922). -/
def frictionDecayTarget (E_g h τ E_n dissipation_n : ℝ) : ℝ :=
  E_g + Real.exp (-(h / τ)) * (E_n - E_g - dissipation_n)

lemma frictionDecayTarget_def (E_g h τ E_n dissipation_n : ℝ) :
    frictionDecayTarget E_g h τ E_n dissipation_n =
      E_g + Real.exp (-(h / τ)) * (E_n - E_g - dissipation_n) := rfl

/-- One step of Algorithm 1 (A-search with optional friction/energy target `E_target`):
given implicit solution `x₁`, sets `w₁ = (1 / h) • (x₁ - x₀)`,
`dv = h • Minv (gradP x₀ - gradP x₁)`, picks `α = aSearchAlpha (...)` in `[α_min, α_max]`, and
returns `(x₁, w₁ - α • dv, α)`. -/
def alg1Step (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (h E_target α_min α_max : ℝ) (x₀ x₁ : E) : E × E × ℝ :=
  let w₁ := (1 / h) • (x₁ - x₀)
  let dv := h • Minv (gradP x₀ - gradP x₁)
  let a := P x₁ + (1 / 2 : ℝ) * ⟪w₁, M w₁⟫_ℝ
  let b := -⟪w₁, M dv⟫_ℝ
  let c := (1 / 2 : ℝ) * ⟪dv, M dv⟫_ℝ
  let α := aSearchAlpha a b c E_target α_min α_max
  (x₁, w₁ - α • dv, α)

lemma alg1Step_def (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (h E_target α_min α_max : ℝ) (x₀ x₁ : E) :
    alg1Step M Minv P gradP h E_target α_min α_max x₀ x₁ =
      let w₁ := (1 / h) • (x₁ - x₀)
      let dv := h • Minv (gradP x₀ - gradP x₁)
      let α := aSearchAlpha (P x₁ + (1 / 2 : ℝ) * ⟪w₁, M w₁⟫_ℝ) (-⟪w₁, M dv⟫_ℝ)
        ((1 / 2 : ℝ) * ⟪dv, M dv⟫_ℝ) E_target α_min α_max
      (x₁, w₁ - α • dv, α) := rfl

@[simp, grind =] lemma alg1Step_fst (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (h E_target α_min α_max : ℝ) (x₀ x₁ : E) :
    (alg1Step M Minv P gradP h E_target α_min α_max x₀ x₁).1 = x₁ := rfl

/-- In the conservative case `x₁ = x₀ + h • w₁` with `h ≠ 0`, `alg1Step` matches
`aSearchVelStep` at its returned parameter `α`, and its total Hamiltonian equals the quadratic
energy polynomial evaluated at `α`. -/
theorem alg1Step_energy_eq (M Minv : E →L[ℝ] E) (P : E → ℝ) (gradP : E → E)
    (hMsym : ∀ u w : E, ⟪u, M w⟫_ℝ = ⟪M u, w⟫_ℝ)
    (hMinvM : ∀ u : E, Minv (M u) = u) {h : ℝ} (hh : h ≠ 0)
    (E_target α_min α_max : ℝ) (x₀ v₀ x₁ : E)
    (hx₁ : x₁ = x₀ + h • (v₀ - h • Minv (gradP x₁))) :
    let res := alg1Step M Minv P gradP h E_target α_min α_max x₀ x₁
    let w₁ := v₀ - h • Minv (gradP x₁)
    let dv := h • Minv (gradP x₀ - gradP x₁)
    (res.1, res.2.1) = aSearchVelStep Minv gradP h res.2.2 x₀ v₀ x₁ ∧
      separableHamiltonian Minv P (legendreTransformMap M (res.1, res.2.1)) =
        (P x₁ + (1 / 2 : ℝ) * ⟪w₁, M w₁⟫_ℝ) + (-⟪w₁, M dv⟫_ℝ) * res.2.2 +
          ((1 / 2 : ℝ) * ⟪dv, M dv⟫_ℝ) * res.2.2 ^ 2 := by
  have hw₁ : (1 / h) • (x₁ - x₀) = v₀ - h • Minv (gradP x₁) := by
    conv_lhs => rw [hx₁]
    simp only [add_sub_cancel_left, smul_smul]
    rw [one_div_mul_cancel hh, one_smul]
  intro res w₁ dv
  have hres : res = (x₁, w₁ - res.2.2 • dv, res.2.2) := by
    simp only [res, alg1Step_def, hw₁, w₁, dv]
  refine ⟨?_, ?_⟩
  · rw [hres]
    ext
    · rfl
    · rw [aSearchVelStep_eq_correction]
      simp only [dv, smul_smul, mul_comm res.2.2 h, w₁]
  · have hv : res.2.1 = w₁ - res.2.2 • dv := congrArg (fun t ↦ t.2.1) hres
    have hx : res.1 = x₁ := congrArg Prod.fst hres
    rw [hx, hv]
    simp only [legendreTransformMap_apply, separableHamiltonian_apply, hMinvM, map_sub, map_smul,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (M dv) dv]
    have h1 : ⟪M w₁, dv⟫_ℝ = ⟪M dv, w₁⟫_ℝ := by
      rw [← hMsym w₁ dv, real_inner_comm]
    rw [h1, real_inner_comm (M w₁) w₁, real_inner_comm (M dv) w₁]
    ring

/-- Energy-error and control-input decomposition (Section 5.3, L1408–1413):
`H_{n+1}(α) = H_n + ε_{n+1} + u_{n+1}(α)` where `ε_{n+1} = H_{n+1}(1) - H_n` and
`u_{n+1}(α) = H_{n+1}(α) - H_{n+1}(1)`. -/
def energyError (Minv : E →L[ℝ] E) (P : E → ℝ) (x₀ p₀ x₁ pTilde pStar : E) : ℝ :=
  decoupledEnergyPoly Minv P x₁ pTilde pStar 1 - separableHamiltonian Minv P (x₀, p₀)

/-- Control input `u_{n+1}(α) = H_{n+1}(α) - H_{n+1}(1)` (L1410). -/
def energyControl (Minv : E →L[ℝ] E) (P : E → ℝ) (x₁ pTilde pStar : E) (α : ℝ) : ℝ :=
  decoupledEnergyPoly Minv P x₁ pTilde pStar α - decoupledEnergyPoly Minv P x₁ pTilde pStar 1

/-- Exact deadbeat control decomposition `H_{n+1}(α) = H_n + ε_{n+1} + u_{n+1}(α)`. -/
theorem alg1_energy_control_decomp (Minv : E →L[ℝ] E) (P : E → ℝ)
    (x₀ p₀ x₁ pTilde pStar : E) (α : ℝ) :
    decoupledEnergyPoly Minv P x₁ pTilde pStar α =
      separableHamiltonian Minv P (x₀, p₀) +
        energyError Minv P x₀ p₀ x₁ pTilde pStar +
        energyControl Minv P x₁ pTilde pStar α := by
  simp [energyError, energyControl]

end EnergyControlAndFriction

end Papers.arxiv_2602_08094
