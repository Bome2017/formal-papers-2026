module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Papers.arxiv_2606_30674.Electroelasticity
public import Papers.arxiv_2606_30674.ShellKinematics

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Total Stress Decomposition, Plane Stress Condensation, and Material Tangent Moduli

Formalizes the three-dimensional total stress decomposition, Mooney–Rivlin mechanical stress,
Maxwell electrostatic stress and Fréchet derivatives, thin-shell normal electric field pull-back,
plane-stress hydrostatic pressure elimination, active in-plane stress with variational consistency,
pressure derivatives, 3D material tangent modulus partitions, and statically condensed consistent
tangent moduli from `arXiv:2606.30674v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_30674.frobInnerCLM`,
  `Papers.arxiv_2606_30674.totalSecondPiolaStress`,
  `Papers.arxiv_2606_30674.stressFromEnergy`,
  `Papers.arxiv_2606_30674.stressMatrixFromEnergy`,
  `Papers.arxiv_2606_30674.mooneyRivlinEnergy`, `Papers.arxiv_2606_30674.neoHookeanEnergy`,
  `Papers.arxiv_2606_30674.mooneyRivlinStress`,
  `Papers.arxiv_2606_30674.hasFDerivAt_mooneyRivlinEnergy`,
  `Papers.arxiv_2606_30674.maxwellStress`,
  `Papers.arxiv_2606_30674.hasFDerivAt_electricEnergyDensity_of_isSymm`.
- `Papers.arxiv_2606_30674.spatialShellElectricField`,
  `Papers.arxiv_2606_30674.refShellNormalElectricField`,
  `Papers.arxiv_2606_30674.pullbackElectricField_spatialShellElectricField`,
  `Papers.arxiv_2606_30674.erratum_electric_field_shell_counterexample`,
  `Papers.arxiv_2606_30674.maxwellStress_shellBlock`,
  `Papers.arxiv_2606_30674.maxwellStress_shellBlock_two_two`,
  `Papers.arxiv_2606_30674.maxwellStress_shellBlock_inPlane_eq_zero`.
- `Papers.arxiv_2606_30674.planeStressPressure`,
  `Papers.arxiv_2606_30674.planeStressCondition_iff`,
  `Papers.arxiv_2606_30674.activeInPlaneStress`,
  `Papers.arxiv_2606_30674.totalSecondPiolaStress_submatrix_eq_activeInPlaneStress`,
  `Papers.arxiv_2606_30674.reducedShellCauchyGreen`,
  `Papers.arxiv_2606_30674.hasFDerivAt_reducedShellEnergy`.
- `Papers.arxiv_2606_30674.hasFDerivAt_planeStressPressure_inPlane`,
  `Papers.arxiv_2606_30674.hasDerivAt_planeStressPressure_c33`,
  `Papers.arxiv_2606_30674.printedInPlaneModuli`,
  `Papers.arxiv_2606_30674.printedThicknessCouplingModuli`,
  `Papers.arxiv_2606_30674.printedThicknessModuli`,
  `Papers.arxiv_2606_30674.staticCondensation`,
  `Papers.arxiv_2606_30674.printedReducedTangent`,
  `Papers.arxiv_2606_30674.consistentReducedTangent`,
  `Papers.arxiv_2606_30674.staticCondensation_printed_eq_consistentReducedTangent`,
  `Papers.arxiv_2606_30674.erratum_reduced_tangent_neohookean_counterexample`,
  `Papers.arxiv_2606_30674.hasFDerivAt_activeInPlaneStress_mooneyRivlin`,
  `Papers.arxiv_2606_30674.two_smul_fderiv_activeInPlaneStress_mooneyRivlin`.

## Source correspondence

Corresponds to `dielectric_shells.tex`:
- Sections 2.4.1–2.4.3 (`\label{subsec:stress}`,
  lines 648–754) and Section 2.6 (`\label{sec:material_tangent_moduli}`, lines 785–835).

## Formalization Notes

1. Section 2.4.2, Eq. (`\label{eq:electric_field_shell}`, line 688): prints
   $\bar{\mathbf{E}} = \mathbf{F}^{-\mathrm{T}}\mathbf{E} = -(\Delta\Phi/\bar{h})\bar{\mathbf{a}}_3$
   for $\mathbf{E} = -(\Delta\Phi/(\lambda_3\bar{h}))\mathbf{a}_3$. By the covariant pull-back
   law, $\bar{\mathbf{E}} = \mathbf{F}^{\mathrm{T}}\mathbf{E}$;
   using $\mathbf{F}^{-\mathrm{T}}$ produces $-(\Delta\Phi/(\lambda_3^2 \bar{h}))\bar{\mathbf{a}}_3$
   when $\lambda_3 \neq \pm 1$ (`erratum_electric_field_shell_counterexample`).
2. Section 2.6.3, Eq. (`\label{eq:reduced_tangent}`, lines 830–834): substituting Eqs.– into
static condensation drops $\tilde{p}_0(C^{\alpha\gamma}C^{\beta\delta} +
   C^{\alpha\delta}C^{\beta\gamma})$ and writes $6[\lambda_3]^2
   \partial\widetilde{W}_{\mathrm{mech}}/\partial C_{33} - [\lambda_3]^{-2}\epsilon
   (\Delta\Phi/\bar{h})^2$ in the $C^{\alpha\beta}C^{\gamma\delta}$ coefficient instead of
   $4[\lambda_3]^2 \partial\widetilde{W}_{\mathrm{mech}}/\partial C_{33} - 2[\lambda_3]^{-2}\epsilon
   (\Delta\Phi/\bar{h})^2$ (`8 ≠ 6` at the neo-Hookean reference state,
   `erratum_reduced_tangent_neohookean_counterexample`).
-/

public section

namespace Papers.arxiv_2606_30674

open Filter Matrix
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section

/-! ### Total stress decomposition, Mooney–Rivlin stress, and Maxwell stress -/

/-- Continuous linear functional `H ↦ Matrix.frobInner A H` on square real matrices. -/
def frobInnerCLM {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  let f : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ Matrix.frobInner A H
      map_add' := fun H₁ H₂ ↦ Matrix.frobInner_add_right A H₁ H₂
      map_smul' := fun c H ↦ Matrix.frobInner_smul_right c A H }
  ⟨f, f.continuous_of_finiteDimensional⟩
theorem frobInnerCLM_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (frobInnerCLM A : Matrix n n ℝ → ℝ) = fun H ↦ Matrix.frobInner A H := by rfl
@[simp, grind =] theorem frobInnerCLM_apply {n : Type*} [Fintype n]
    (A H : Matrix n n ℝ) : frobInnerCLM A H = Matrix.frobInner A H := by rfl

/-- Total second Piola–Kirchhoff stress tensor
$\mathbf{S} = \mathbf{S}_{\mathrm{mech}} + \mathbf{S}_{\mathrm{elec}} -
\tilde{p}_0 \mathbf{C}^{-1}$. -/
def totalSecondPiolaStress (Smech Selec : Matrix (Fin 3) (Fin 3) ℝ) (p0 : ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Smech + Selec - p0 • C⁻¹
theorem totalSecondPiolaStress_def (Smech Selec : Matrix (Fin 3) (Fin 3) ℝ) (p0 : ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) :
    totalSecondPiolaStress Smech Selec p0 C = Smech + Selec - p0 • C⁻¹ := by rfl
@[simp, grind =] theorem totalSecondPiolaStress_apply
    (Smech Selec : Matrix (Fin 3) (Fin 3) ℝ) (p0 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    totalSecondPiolaStress Smech Selec p0 C i j = Smech i j + Selec i j - p0 * C⁻¹ i j := by rfl

theorem isSymm_totalSecondPiolaStress {Smech Selec C : Matrix (Fin 3) (Fin 3) ℝ}
    (hm : Smech.IsSymm) (he : Selec.IsSymm) (hC : C.IsSymm) (p0 : ℝ) :
    (totalSecondPiolaStress Smech Selec p0 C).IsSymm := by
  have hCi : (C⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC.eq]
  rw [totalSecondPiolaStress_def]; exact (hm.add he).sub (hCi.smul p0)

/-- Directional stress power `2 * fderiv ℝ W C H` generated by a referential energy `W`. -/
def stressFromEnergy (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (C H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := 2 * fderiv ℝ W C H
theorem stressFromEnergy_def (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    stressFromEnergy W = fun C H ↦ 2 * fderiv ℝ W C H := by rfl
@[simp, grind =] theorem stressFromEnergy_apply (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (C H : Matrix (Fin 3) (Fin 3) ℝ) : stressFromEnergy W C H = 2 * fderiv ℝ W C H := by rfl

/-- Matrix representation `2 ∂W/∂C` of the Fréchet stress conjugate to `C`. -/
def stressMatrixFromEnergy (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ 2 * fderiv ℝ W C (Matrix.single i j 1)
theorem stressMatrixFromEnergy_def (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) :
    stressMatrixFromEnergy W C = Matrix.of fun i j ↦ 2 * fderiv ℝ W C (Matrix.single i j 1) := by
  rfl
@[simp, grind =] theorem stressMatrixFromEnergy_apply (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    stressMatrixFromEnergy W C i j = 2 * fderiv ℝ W C (Matrix.single i j 1) := by rfl

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n ℝ) :
    H = ∑ i : m, ∑ j : n, H i j • Matrix.single i j (1 : ℝ) := by
  ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

theorem frobInner_stressMatrixFromEnergy {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ} (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.frobInner (stressMatrixFromEnergy W C) H = stressFromEnergy W C H := by
  rw [stressFromEnergy_apply]; conv_rhs => rw [matrix_eq_sum_single H]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Matrix.frobInner_eq_sum,
    stressMatrixFromEnergy_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem stressFromEnergy_totalEnergyDensity {Wmech : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {Welec : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ} {Ebar : EuclideanSpace ℝ (Fin 3)}
    (hm : DifferentiableAt ℝ Wmech C) (he : DifferentiableAt ℝ (fun M ↦ Welec M Ebar) C)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    stressFromEnergy (fun M ↦ totalEnergyDensity Wmech Welec M Ebar) C H =
      stressFromEnergy Wmech C H + stressFromEnergy (fun M ↦ Welec M Ebar) C H := by
  have hfun : (fun M ↦ totalEnergyDensity Wmech Welec M Ebar) = fun M ↦ Wmech M + Welec M Ebar := by
    ext M; exact totalEnergyDensity_apply Wmech Welec M Ebar
  rw [stressFromEnergy_apply, hfun,
    show fderiv ℝ (fun M ↦ Wmech M + Welec M Ebar) C =
      fderiv ℝ Wmech C + fderiv ℝ (fun M ↦ Welec M Ebar) C from fderiv_fun_add hm he,
    add_apply, stressFromEnergy_apply, stressFromEnergy_apply]
  ring

/-- Mooney–Rivlin mechanical strain energy density
$\widetilde{W}_{\mathrm{mech}}(\mathbf{C}) = c_1 (I_1 - 3) + c_2 (I_2 - 3)$. -/
def mooneyRivlinEnergy (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  c1 * (mechInvariant1 C - 3) + c2 * (mechInvariant2 C - 3)
theorem mooneyRivlinEnergy_def (c1 c2 : ℝ) :
    mooneyRivlinEnergy c1 c2 = fun C ↦ c1 * (mechInvariant1 C - 3) + c2 * (mechInvariant2 C - 3) :=
  by rfl
@[simp, grind =] theorem mooneyRivlinEnergy_apply (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mooneyRivlinEnergy c1 c2 C = c1 * (mechInvariant1 C - 3) + c2 * (mechInvariant2 C - 3) := by
  rfl
theorem mooneyRivlinEnergy_one (c1 c2 : ℝ) : mooneyRivlinEnergy c1 c2 1 = 0 := by
  simp [mooneyRivlinEnergy_apply]

/-- Neo-Hookean specialization (`c₂ = 0`) of the Mooney–Rivlin strain energy density. -/
def neoHookeanEnergy (c1 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  mooneyRivlinEnergy c1 0 C
theorem neoHookeanEnergy_def (c1 : ℝ) :
    neoHookeanEnergy c1 = fun C ↦ mooneyRivlinEnergy c1 0 C := by rfl
@[simp, grind =] theorem neoHookeanEnergy_apply (c1 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeanEnergy c1 C = c1 * (mechInvariant1 C - 3) := by
  simp [neoHookeanEnergy, mooneyRivlinEnergy_apply]

/-- Mooney–Rivlin second Piola–Kirchhoff mechanical stress
$\mathbf{S}_{\mathrm{mech}} = 2 c_1 \mathbf{I} + 2 c_2 (I_1 \mathbf{I} - \mathbf{C})$. -/
def mooneyRivlinStress (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * c1) • 1 + (2 * c2) • (mechInvariant1 C • 1 - C)
theorem mooneyRivlinStress_def (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mooneyRivlinStress c1 c2 C = (2 * c1) • 1 + (2 * c2) • (mechInvariant1 C • 1 - C) := by rfl
@[simp, grind =] theorem mooneyRivlinStress_apply (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    mooneyRivlinStress c1 c2 C i j =
      (2 * c1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (2 * c2) * (mechInvariant1 C * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - C i j) := by
  simp [mooneyRivlinStress_def]

theorem isSymm_mooneyRivlinStress {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (c1 c2 : ℝ) :
    (mooneyRivlinStress c1 c2 C).IsSymm := by
  rw [mooneyRivlinStress_def]
  exact ((Matrix.isSymm_one).smul _).add (((Matrix.isSymm_one.smul _).sub hC).smul _)

@[simp] theorem mooneyRivlinStress_neoHookean (c1 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mooneyRivlinStress c1 0 C = (2 * c1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [mooneyRivlinStress_def]

private lemma frobInner_one_eq_trace {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    Matrix.frobInner (1 : Matrix n n ℝ) H = H.trace := by
  rw [Matrix.frobInner_def, Matrix.one_mul, Matrix.trace_transpose]

private lemma frobInner_transpose_eq_trace_mul {n : Type*} [Fintype n]
    (C H : Matrix n n ℝ) : Matrix.frobInner Cᵀ H = (C * H).trace := by
  rw [Matrix.frobInner_def, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

theorem hasFDerivAt_mechInvariant1 {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) :
    HasFDerivAt (fun M : Matrix n n ℝ ↦ M.trace) (frobInnerCLM (1 : Matrix n n ℝ)) C := by
  have htr : (fun M : Matrix n n ℝ ↦ M.trace) = frobInnerCLM (1 : Matrix n n ℝ) := by
    ext M; simp [frobInner_one_eq_trace]
  rw [htr]; exact (frobInnerCLM (1 : Matrix n n ℝ)).hasFDerivAt

theorem hasFDerivAt_mechInvariant1_fin3 (C : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt mechInvariant1 (frobInnerCLM (1 : Matrix (Fin 3) (Fin 3) ℝ)) C := by
  have hfun : mechInvariant1 = fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.trace := by
    ext M; exact mechInvariant1_def M
  rw [hfun]; exact hasFDerivAt_mechInvariant1 C

private lemma hasFDerivAt_trace_mul_self {n : Type*} [Fintype n]
    (C : Matrix n n ℝ) :
    HasFDerivAt (fun M : Matrix n n ℝ ↦ (M * M).trace) ((2 : ℝ) • frobInnerCLM Cᵀ) C := by
  classical
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := ⟨traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩
  have hmul := (hasFDerivAt_id (𝕜 := ℝ) C).mul' (hasFDerivAt_id (𝕜 := ℝ) C)
  refine (trCLM.hasFDerivAt.comp C hmul).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (C * H + H * C).trace = 2 * Matrix.frobInner Cᵀ H
  rw [frobInner_transpose_eq_trace_mul, Matrix.trace_add, Matrix.trace_mul_comm H C]; ring

theorem hasFDerivAt_mechInvariant2 (C : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt mechInvariant2 (frobInnerCLM (mechInvariant1 C • 1 - Cᵀ)) C := by
  have hfun : mechInvariant2 =
      fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace) := by
    ext M; exact mechInvariant2_def M
  have hsq : HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.trace ^ 2)
      ((2 * C.trace) • frobInnerCLM (1 : Matrix (Fin 3) (Fin 3) ℝ)) C := by
    refine ((hasFDerivAt_mechInvariant1 C).pow 2).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change ((2 : ℕ) • C.trace ^ (2 - 1)) * Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ) H =
      (2 * C.trace) * Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ) H
    simp [nsmul_eq_mul]
  rw [hfun]
  refine ((hsq.sub (hasFDerivAt_trace_mul_self C)).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change (1 / 2 : ℝ) * ((2 * C.trace) * Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ) H -
      2 * Matrix.frobInner Cᵀ H) =
    Matrix.frobInner (mechInvariant1 C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Cᵀ) H
  rw [Matrix.frobInner_sub_left, Matrix.frobInner_smul_left, mechInvariant1_def]; ring

theorem hasFDerivAt_mooneyRivlinEnergy (c1 c2 : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (mooneyRivlinEnergy c1 c2)
      (frobInnerCLM (c1 • 1 + c2 • (mechInvariant1 C • 1 - Cᵀ))) C := by
  have hfun : mooneyRivlinEnergy c1 c2 =
      fun M ↦ c1 * (mechInvariant1 M - 3) + c2 * (mechInvariant2 M - 3) := by
    ext M; exact mooneyRivlinEnergy_apply c1 c2 M
  have h1 := ((hasFDerivAt_mechInvariant1_fin3 C).sub_const 3).const_mul c1
  have h2 := ((hasFDerivAt_mechInvariant2 C).sub_const 3).const_mul c2
  rw [hfun]
  refine (h1.add h2).congr_fderiv ?_; ext H
  change c1 * Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ) H +
      c2 * Matrix.frobInner (mechInvariant1 C • 1 - Cᵀ) H =
    Matrix.frobInner (c1 • 1 + c2 • (mechInvariant1 C • 1 - Cᵀ)) H
  rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_left, Matrix.frobInner_smul_left]

theorem stressFromEnergy_mooneyRivlinEnergy {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm)
    (c1 c2 : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    stressFromEnergy (mooneyRivlinEnergy c1 c2) C H =
      Matrix.frobInner (mooneyRivlinStress c1 c2 C) H := by
  rw [stressFromEnergy_apply, (hasFDerivAt_mooneyRivlinEnergy c1 c2 C).fderiv, frobInnerCLM_apply,
    hC.eq, ← Matrix.frobInner_smul_left, mooneyRivlinStress_def, smul_add, smul_smul, smul_smul]

theorem stressMatrixFromEnergy_mooneyRivlinEnergy {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm)
    (c1 c2 : ℝ) :
    stressMatrixFromEnergy (mooneyRivlinEnergy c1 c2) C = mooneyRivlinStress c1 c2 C := by
  ext i j
  rw [stressMatrixFromEnergy_apply, ← stressFromEnergy_apply,
    stressFromEnergy_mooneyRivlinEnergy hC c1 c2, Matrix.frobInner_eq_sum]
  simp [Matrix.single_apply, ite_and]

/-- Referential Maxwell second Piola–Kirchhoff stress tensor
$\mathbf{S}_{\mathrm{elec}} = \varepsilon \mathbf{C}^{-1}
(\bar{\mathbf{E}} \otimes \bar{\mathbf{E}}) \mathbf{C}^{-1}$. -/
def maxwellStress (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ε • (C⁻¹ * EuclideanGeometry.outerProd Ebar Ebar * C⁻¹)
theorem maxwellStress_def (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress ε C Ebar = ε • (C⁻¹ * EuclideanGeometry.outerProd Ebar Ebar * C⁻¹) := by rfl
@[simp, grind =] theorem maxwellStress_apply (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    maxwellStress ε C Ebar i j =
      ε * (C⁻¹ * EuclideanGeometry.outerProd Ebar Ebar * C⁻¹) i j := by rfl

theorem isSymm_maxwellStress (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm)
    (Ebar : EuclideanSpace ℝ (Fin 3)) : (maxwellStress ε C Ebar).IsSymm := by
  have hCi : C⁻¹ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC.eq]
  rw [maxwellStress_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, hCi, EuclideanGeometry.outerProd_transpose, Matrix.mul_assoc]

private lemma frobInner_sandwich_eq (U A B H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.frobInner U (A * H * B) = Matrix.frobInner (Aᵀ * U * Bᵀ) H := by
  rw [Matrix.frobInner_comm U, Matrix.frobInner_def, Matrix.frobInner_def]
  calc (A * H * B * Uᵀ).trace
      = (A * (H * (B * Uᵀ))).trace := by simp only [Matrix.mul_assoc]
    _ = ((H * (B * Uᵀ)) * A).trace := Matrix.trace_mul_comm A _
    _ = (H * (B * Uᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((H * (B * Uᵀ * A))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Aᵀ * U * Bᵀ * Hᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem hasFDerivAt_electricEnergyDensity (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : C.det ≠ 0) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun M ↦ electricEnergyDensity ε M Ebar)
      (frobInnerCLM ((1 / 2 : ℝ) •
        (ε • (C⁻¹ᵀ * EuclideanGeometry.outerProd Ebar Ebar * C⁻¹ᵀ)))) C := by
  have hfun : (fun M ↦ electricEnergyDensity ε M Ebar) =
      fun M ↦ -(1 / 2 : ℝ) * ε *
        Matrix.frobInner (EuclideanGeometry.outerProd Ebar Ebar) M⁻¹ := by
    ext M; exact electricEnergyDensity_def ε M Ebar
  have hinv := Matrix.hasFDerivAt_inv_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hC))
  have hd := ((frobInnerCLM (EuclideanGeometry.outerProd Ebar Ebar)).hasFDerivAt.comp C hinv
    ).const_mul (-(1 / 2 : ℝ) * ε)
  rw [hfun]; refine hd.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (-(1 / 2 : ℝ) * ε) *
      Matrix.frobInner (EuclideanGeometry.outerProd Ebar Ebar) (-(C⁻¹ * H * C⁻¹)) =
    Matrix.frobInner ((1 / 2 : ℝ) •
      (ε • (C⁻¹ᵀ * EuclideanGeometry.outerProd Ebar Ebar * C⁻¹ᵀ))) H
  rw [Matrix.frobInner_neg_right, frobInner_sandwich_eq, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left]
  ring

theorem hasFDerivAt_electricEnergyDensity_of_isSymm (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hCsymm : C.IsSymm) (hC : C.det ≠ 0) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun M ↦ electricEnergyDensity ε M Ebar)
      (frobInnerCLM ((1 / 2 : ℝ) • maxwellStress ε C Ebar)) C := by
  have hCi : C⁻¹ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCsymm.eq]
  simpa [hCi, maxwellStress_def] using hasFDerivAt_electricEnergyDensity ε hC Ebar

theorem stressFromEnergy_electricEnergyDensity (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hCsymm : C.IsSymm) (hC : C.det ≠ 0) (Ebar : EuclideanSpace ℝ (Fin 3))
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    stressFromEnergy (fun M ↦ electricEnergyDensity ε M Ebar) C H =
      Matrix.frobInner (maxwellStress ε C Ebar) H := by
  rw [stressFromEnergy_apply, (hasFDerivAt_electricEnergyDensity_of_isSymm ε hCsymm hC Ebar).fderiv,
    frobInnerCLM_apply, Matrix.frobInner_smul_left]
  ring

theorem stressMatrixFromEnergy_electricEnergyDensity (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hCsymm : C.IsSymm) (hC : C.det ≠ 0) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    stressMatrixFromEnergy (fun M ↦ electricEnergyDensity ε M Ebar) C =
      maxwellStress ε C Ebar := by
  ext i j
  rw [stressMatrixFromEnergy_apply, ← stressFromEnergy_apply,
    stressFromEnergy_electricEnergyDensity ε hCsymm hC Ebar, Matrix.frobInner_eq_sum]
  simp [Matrix.single_apply, ite_and]

/-! ### Thin-shell normal electric field pull-back and block-diagonal Maxwell stress -/

/-- Spatial normal electric field $\mathbf{E} = -(\Delta\Phi / (\lambda_3 \bar{h})) \mathbf{a}_3$.
-/
def spatialShellElectricField (ΔΦ lam3 hbar : ℝ)
    (a3 : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(ΔΦ / (lam3 * hbar)) • a3
theorem spatialShellElectricField_def (ΔΦ lam3 hbar : ℝ) :
    spatialShellElectricField ΔΦ lam3 hbar = fun a3 ↦ -(ΔΦ / (lam3 * hbar)) • a3 := by rfl
@[simp, grind =] theorem spatialShellElectricField_apply (ΔΦ lam3 hbar : ℝ)
    (a3 : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialShellElectricField ΔΦ lam3 hbar a3 i = -(ΔΦ / (lam3 * hbar)) * a3 i := by rfl

/-- Referential normal electric field
$\bar{\mathbf{E}} = -(\Delta\Phi / \bar{h}) \bar{\mathbf{a}}_3$. -/
def refShellNormalElectricField (ΔΦ hbar : ℝ)
    (abar3 : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(ΔΦ / hbar) • abar3
theorem refShellNormalElectricField_def (ΔΦ hbar : ℝ) :
    refShellNormalElectricField ΔΦ hbar = fun abar3 ↦ -(ΔΦ / hbar) • abar3 := by rfl
@[simp, grind =] theorem refShellNormalElectricField_apply (ΔΦ hbar : ℝ)
    (abar3 : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    refShellNormalElectricField ΔΦ hbar abar3 i = -(ΔΦ / hbar) * abar3 i := by rfl

private lemma inner_fin3_eq'' (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem dualBasis_two_eq_of_orth {gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gbar).det ≠ 0)
    (horth : ∀ α : Fin 2, inner ℝ (gbar (Fin.castSucc α)) (gbar 2) = 0)
    (hnorm : inner ℝ (gbar 2) (gbar 2) = 1) : dualBasis gbar 2 = gbar 2 := by
  have hcol : shellBasisGram gbar *ᵥ ![0, 0, (1 : ℝ)] = ![0, 0, 1] := by
    have h0 := horth 0; have h1 := horth 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, shellBasisGram_apply] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, shellBasisGram_apply] using h1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, shellBasisGram_apply] using hnorm
  have hinv_col : (shellBasisGram gbar)⁻¹ *ᵥ ![0, 0, (1 : ℝ)] = ![0, 0, 1] := by
    conv_lhs => rw [← hcol]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hsymm : ((shellBasisGram gbar)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_shellBasisGram gbar).eq]
  have h20 : (shellBasisGram gbar)⁻¹ 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsymm.apply 0 2] using
      congr_fun hinv_col 0
  have h21 : (shellBasisGram gbar)⁻¹ 2 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsymm.apply 1 2] using
      congr_fun hinv_col 1
  have h22 : (shellBasisGram gbar)⁻¹ 2 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hinv_col 2
  rw [dualBasis_def, Fin.sum_univ_three, h20, h21, h22]; simp

theorem pullbackElectricField_shellDeformGrad_normal
    {g gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)} {a3 : EuclideanSpace ℝ (Fin 3)} {lam3 : ℝ}
    (hdet : (shellBasisGram gbar).det ≠ 0)
    (hg_orth : ∀ α : Fin 2, inner ℝ (g (Fin.castSucc α)) a3 = 0)
    (hg_normal : g 2 = lam3 • a3) (ha3_norm : inner ℝ a3 a3 = 1)
    (hgbar_orth : ∀ α : Fin 2, inner ℝ (gbar (Fin.castSucc α)) (gbar 2) = 0)
    (hgbar_norm : inner ℝ (gbar 2) (gbar 2) = 1) :
    pullbackElectricField (shellDeformGrad g (dualBasis gbar)) a3 = lam3 • gbar 2 := by
  have h0 := hg_orth 0; have h1 := hg_orth 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  have h2 : inner ℝ (g 2) a3 = lam3 := by
    rw [hg_normal, inner_smul_left, RCLike.conj_to_real, ha3_norm, mul_one]
  ext p
  rw [pullbackElectricField_apply]
  have hsum : ∑ i : Fin 3, shellDeformGrad g (dualBasis gbar) i p * a3 i =
      inner ℝ (g 0) a3 * dualBasis gbar 0 p + inner ℝ (g 1) a3 * dualBasis gbar 1 p +
        inner ℝ (g 2) a3 * dualBasis gbar 2 p := by
    simp only [shellDeformGrad_apply, Fin.sum_univ_three, inner_fin3_eq'']; ring
  rw [hsum, h0, h1, h2, dualBasis_two_eq_of_orth hdet hgbar_orth hgbar_norm]; simp

theorem pullbackElectricField_spatialShellElectricField
    {g gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)} {a3 : EuclideanSpace ℝ (Fin 3)}
    {ΔΦ lam3 hbar : ℝ} (hlam : lam3 ≠ 0) (hdet : (shellBasisGram gbar).det ≠ 0)
    (hg_orth : ∀ α : Fin 2, inner ℝ (g (Fin.castSucc α)) a3 = 0)
    (hg_normal : g 2 = lam3 • a3) (ha3_norm : inner ℝ a3 a3 = 1)
    (hgbar_orth : ∀ α : Fin 2, inner ℝ (gbar (Fin.castSucc α)) (gbar 2) = 0)
    (hgbar_norm : inner ℝ (gbar 2) (gbar 2) = 1) :
    pullbackElectricField (shellDeformGrad g (dualBasis gbar))
        (spatialShellElectricField ΔΦ lam3 hbar a3) =
      refShellNormalElectricField ΔΦ hbar (gbar 2) := by
  rw [spatialShellElectricField_def, pullbackElectricField_smul,
    pullbackElectricField_shellDeformGrad_normal hdet hg_orth hg_normal ha3_norm hgbar_orth
      hgbar_norm,
    smul_smul, refShellNormalElectricField_def]
  congr 1; field_simp [hlam]

theorem pullbackElectricField_shellGeometry_midSurface
    {xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {lam3 : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hxbar : 0 < midSurfaceJacobian xbar θ) (hx : 0 < midSurfaceJacobian x θ)
    (hlam : lam3 θ ≠ 0) (ΔΦ hbar : ℝ) :
    pullbackElectricField
        (shellDeformGrad (fun i ↦ defShellBasis x lam3 i θ 0)
          (dualBasis (fun i ↦ refShellBasis xbar i θ 0)))
        (spatialShellElectricField ΔΦ (lam3 θ) hbar (midSurfaceNormal x θ)) =
      refShellNormalElectricField ΔΦ hbar (midSurfaceNormal xbar θ) := by
  have hgram : shellBasisGram (fun i ↦ refShellBasis xbar i θ 0) = midSurfaceMetric xbar θ := by
    ext i j; simp [shellBasisGram_apply, midSurfaceMetric_apply]
  have hdet : (shellBasisGram fun i ↦ refShellBasis xbar i θ 0).det ≠ 0 := by
    rw [hgram, det_midSurfaceMetric (ne_of_gt hxbar)]; exact pow_ne_zero 2 (ne_of_gt hxbar)
  simpa [refShellBasis_two] using pullbackElectricField_spatialShellElectricField
    (g := fun i ↦ defShellBasis x lam3 i θ 0) (gbar := fun i ↦ refShellBasis xbar i θ 0)
    (a3 := midSurfaceNormal x θ) hlam hdet
    (fun α ↦ by simp [defShellBasis_castSucc]) (by simp [defShellBasis_two, shellDirector_apply])
    (inner_midSurfaceNormal_self (ne_of_gt hx))
    (fun α ↦ by simp)
    (by simpa [refShellBasis_two] using inner_midSurfaceNormal_self (ne_of_gt hxbar))

theorem printedInverseTransposePullback_diagonal_eq
    (a b lam3 ΔΦ hbar : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hlam : lam3 ≠ 0) :
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, lam3]
    let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    EuclideanGeometry.matVecMul (F⁻¹)ᵀ (spatialShellElectricField ΔΦ lam3 hbar e3) =
      -(ΔΦ / (lam3 ^ 2 * hbar)) • e3 := by
  intro F e3
  have hFinv : F⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹, lam3⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, ha, hb, hlam]
  ext i; fin_cases i
  · simp [EuclideanGeometry.matVecMul_apply, hFinv, e3, PiLp.single_apply]
  · simp [EuclideanGeometry.matVecMul_apply, hFinv, e3, PiLp.single_apply]
  · simp [EuclideanGeometry.matVecMul_apply, hFinv, e3, PiLp.single_apply,
      spatialShellElectricField_apply]
    field_simp [hlam]

/-- Source Erratum #1 counterexample (`eq:electric_field_shell`, line 688): for
`F = diag(1/√2, 1/√2, 2)`, `Fᵀ E = -e₃` while printed `F⁻ᵀ E = -(1/4) e₃ ≠ -e₃`. -/
theorem erratum_electric_field_shell_counterexample :
    let F : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![1 / Real.sqrt 2, 1 / Real.sqrt 2, (2 : ℝ)]
    let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let E := spatialShellElectricField 1 2 1 e3
    F.det = 1 ∧ pullbackElectricField F E = refShellNormalElectricField 1 1 e3 ∧
      EuclideanGeometry.matVecMul (F⁻¹)ᵀ E = -(1 / 4 : ℝ) • e3 ∧
      EuclideanGeometry.matVecMul (F⁻¹)ᵀ E ≠ refShellNormalElectricField 1 1 e3 := by
  intro F e3 E
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ha : (1 / Real.sqrt 2 : ℝ) ≠ 0 := one_div_ne_zero hsq2
  have hdet : F.det = 1 := by
    simp only [F, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2]; linarith
  have htrue : pullbackElectricField F E = refShellNormalElectricField 1 1 e3 := by
    ext i; fin_cases i <;> simp [F, e3, E, pullbackElectricField_apply, PiLp.single_apply,
      spatialShellElectricField_apply, refShellNormalElectricField_apply]
  have hprinted : EuclideanGeometry.matVecMul (F⁻¹)ᵀ E = -(1 / 4 : ℝ) • e3 := by
    have hpr := printedInverseTransposePullback_diagonal_eq
      (1 / Real.sqrt 2) (1 / Real.sqrt 2) 2 1 1 ha ha (by norm_num)
    simpa [E, F, e3] using hpr.trans (by norm_num)
  have hne : EuclideanGeometry.matVecMul (F⁻¹)ᵀ E ≠ refShellNormalElectricField 1 1 e3 := by
    rw [hprinted]; intro heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp [e3, refShellNormalElectricField_apply] at h2
  exact ⟨hdet, htrue, hprinted, hne⟩

theorem inv_shellBlockCauchyGreen_mulVec_single_two {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    EuclideanGeometry.matVecMul (shellBlockCauchyGreen g2D lam3)⁻¹ (EuclideanSpace.single 2 1) =
      (lam3 ^ 2)⁻¹ • EuclideanSpace.single 2 1 := by
  rw [inv_shellBlockCauchyGreen hg hlam]
  ext i; fin_cases i <;>
    simp [EuclideanGeometry.matVecMul_apply, shellBlockCauchyGreen_def, PiLp.single_apply,
      inv_pow]

theorem inv_shellBlockCauchyGreen_mul_outerProd_single_two_mul_inv
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    let C := shellBlockCauchyGreen g2D lam3
    let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    C⁻¹ * EuclideanGeometry.outerProd e3 e3 * C⁻¹ =
      lam3 ^ (-4 : ℤ) • EuclideanGeometry.outerProd e3 e3 := by
  intro C e3
  rw [inv_shellBlockCauchyGreen hg hlam]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [EuclideanGeometry.outerProd_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, e3,
      PiLp.single_apply, shellBlockCauchyGreen_def, _root_.zpow_neg]
  field_simp [hlam]

theorem maxwellStress_shellBlock (ε ΔΦ hbar : ℝ) {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    maxwellStress ε (shellBlockCauchyGreen g2D lam3)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)) =
      (ε * (ΔΦ / hbar) ^ 2 * lam3 ^ (-4 : ℤ)) •
        EuclideanGeometry.outerProd (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
  have houter : EuclideanGeometry.outerProd
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)) =
      ((ΔΦ / hbar) ^ 2) •
        EuclideanGeometry.outerProd (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
    ext i j
    simp only [EuclideanGeometry.outerProd_apply, refShellNormalElectricField_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [maxwellStress_def, houter, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_shellBlockCauchyGreen_mul_outerProd_single_two_mul_inv hg hlam, smul_smul]

theorem maxwellStress_shellBlock_two_two (ε ΔΦ hbar : ℝ) {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    maxwellStress ε (shellBlockCauchyGreen g2D lam3)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1)) 2 2 =
      ε * lam3 ^ (-4 : ℤ) * (ΔΦ / hbar) ^ 2 := by
  rw [maxwellStress_shellBlock ε ΔΦ hbar hg hlam]
  simp [EuclideanGeometry.outerProd_apply]; ring

theorem maxwellStress_shellBlock_inPlane_eq_zero (ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0)
    (α β : Fin 2) :
    maxwellStress ε (shellBlockCauchyGreen g2D lam3)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
        (Fin.castSucc α) (Fin.castSucc β) = 0 := by
  rw [maxwellStress_shellBlock ε ΔΦ hbar hg hlam]
  fin_cases α <;> simp [EuclideanGeometry.outerProd_apply, PiLp.single_apply]

theorem maxwellStress_shellBlock_shear_eq_zero (ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0)
    (α : Fin 2) :
    maxwellStress ε (shellBlockCauchyGreen g2D lam3)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
        (Fin.castSucc α) 2 = 0 ∧
      maxwellStress ε (shellBlockCauchyGreen g2D lam3)
        (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
        2 (Fin.castSucc α) = 0 := by
  rw [maxwellStress_shellBlock ε ΔΦ hbar hg hlam]
  fin_cases α <;> simp [EuclideanGeometry.outerProd_apply]

/-! ### Plane-stress Lagrange multiplier, active in-plane stress, and variational consistency -/

/-- Analytical hydrostatic Lagrange multiplier $\tilde{p}_0$ enforcing $S^{33} = 0$. -/
def planeStressPressure (dW33 ε ΔΦ hbar lam3 : ℝ) : ℝ :=
  2 * lam3 ^ 2 * dW33 + lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2
theorem planeStressPressure_def (dW33 ε ΔΦ hbar : ℝ) :
    planeStressPressure dW33 ε ΔΦ hbar =
      fun lam3 ↦ 2 * lam3 ^ 2 * dW33 + lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by rfl
@[simp, grind =] theorem planeStressPressure_apply (dW33 ε ΔΦ hbar lam3 : ℝ) :
    planeStressPressure dW33 ε ΔΦ hbar lam3 =
      2 * lam3 ^ 2 * dW33 + lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by rfl

theorem planeStressCondition_iff {dW33 ε ΔΦ hbar lam3 p0 : ℝ} (hlam : lam3 ≠ 0) :
    2 * dW33 + ε * lam3 ^ (-4 : ℤ) * (ΔΦ / hbar) ^ 2 - p0 * (lam3 ^ 2)⁻¹ = 0 ↔
      p0 = planeStressPressure dW33 ε ΔΦ hbar lam3 := by
  have hsq : lam3 ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have h2 : lam3 ^ (-2 : ℤ) = (lam3 ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
  have h4 : lam3 ^ (-4 : ℤ) = (lam3 ^ 2)⁻¹ * (lam3 ^ 2)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast,
      show lam3 ^ 4 = lam3 ^ 2 * lam3 ^ 2 from by ring, mul_inv]
  rw [planeStressPressure_apply, h2, h4]; constructor
  · intro h
    have hp : p0 * (lam3 ^ 2)⁻¹ = 2 * dW33 + ε * ((lam3 ^ 2)⁻¹ * (lam3 ^ 2)⁻¹) * (ΔΦ / hbar) ^ 2 :=
      by linarith
    calc p0 = (p0 * (lam3 ^ 2)⁻¹) * lam3 ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ hsq, mul_one]
      _ = (2 * dW33 + ε * ((lam3 ^ 2)⁻¹ * (lam3 ^ 2)⁻¹) * (ΔΦ / hbar) ^ 2) * lam3 ^ 2 := by
          rw [hp]
      _ = 2 * lam3 ^ 2 * dW33 + (lam3 ^ 2)⁻¹ * ε * (ΔΦ / hbar) ^ 2 := by
          have hinv : (lam3 ^ 2)⁻¹ * lam3 ^ 2 = 1 := inv_mul_cancel₀ hsq
          calc _ = 2 * lam3 ^ 2 * dW33 +
              ε * (lam3 ^ 2)⁻¹ * ((lam3 ^ 2)⁻¹ * lam3 ^ 2) * (ΔΦ / hbar) ^ 2 := by ring
            _ = _ := by rw [hinv]; ring
  · intro hp; rw [hp]
    calc _ = 2 * dW33 * (1 - lam3 ^ 2 * (lam3 ^ 2)⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hsq, sub_self, mul_zero]

/-- Active in-plane second Piola–Kirchhoff stress tensor $\tilde{S}^{\alpha\beta}$ after
eliminating $\tilde{p}_0$. -/
def activeInPlaneStress (dW_inPlane : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (dW_inPlane - (lam3 ^ 2 * dW33) • C2i) -
    (lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) • C2i
theorem activeInPlaneStress_def (dW_inPlane : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) :
    activeInPlaneStress dW_inPlane dW33 ε ΔΦ hbar lam3 C2i =
      (2 : ℝ) • (dW_inPlane - (lam3 ^ 2 * dW33) • C2i) -
        (lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) • C2i := by rfl
@[simp, grind =] theorem activeInPlaneStress_apply (dW_inPlane : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    activeInPlaneStress dW_inPlane dW33 ε ΔΦ hbar lam3 C2i α β =
      2 * (dW_inPlane α β - lam3 ^ 2 * dW33 * C2i α β) -
        lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 * C2i α β := by simp [activeInPlaneStress_def]

theorem isSymm_activeInPlaneStress {dW_inPlane C2i : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : dW_inPlane.IsSymm) (hC : C2i.IsSymm) (dW33 ε ΔΦ hbar lam3 : ℝ) :
    (activeInPlaneStress dW_inPlane dW33 ε ΔΦ hbar lam3 C2i).IsSymm := by
  rw [activeInPlaneStress_def]; exact ((hd.sub (hC.smul _)).smul 2).sub (hC.smul _)

theorem totalSecondPiolaStress_submatrix_eq_activeInPlaneStress
    (Smech : Matrix (Fin 3) (Fin 3) ℝ) (ε ΔΦ hbar : ℝ) {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    let C := shellBlockCauchyGreen g2D lam3
    let Selec := maxwellStress ε C
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
    let p0 := planeStressPressure (Smech 2 2 / 2) ε ΔΦ hbar lam3
    (totalSecondPiolaStress Smech Selec p0 C).submatrix Fin.castSucc Fin.castSucc =
      activeInPlaneStress ((1 / 2 : ℝ) • Smech.submatrix Fin.castSucc Fin.castSucc)
        (Smech 2 2 / 2) ε ΔΦ hbar lam3 g2D⁻¹ := by
  intro C Selec p0; ext α β
  have hSe : Selec (Fin.castSucc α) (Fin.castSucc β) = 0 :=
    maxwellStress_shellBlock_inPlane_eq_zero ε ΔΦ hbar hg hlam α β
  have hCi : C⁻¹ (Fin.castSucc α) (Fin.castSucc β) = g2D⁻¹ α β := by
    dsimp [C]; rw [inv_shellBlockCauchyGreen hg hlam, shellBlockCauchyGreen_castSucc_castSucc]
  simp only [Matrix.submatrix_apply, totalSecondPiolaStress_apply, hSe, hCi,
    activeInPlaneStress_apply, Matrix.smul_apply, smul_eq_mul, planeStressPressure_apply, p0]
  ring

theorem totalSecondPiolaStress_two_two_eq_zero
    (Smech : Matrix (Fin 3) (Fin 3) ℝ) (ε ΔΦ hbar : ℝ) {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    let C := shellBlockCauchyGreen g2D lam3
    let Selec := maxwellStress ε C
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
    let p0 := planeStressPressure (Smech 2 2 / 2) ε ΔΦ hbar lam3
    totalSecondPiolaStress Smech Selec p0 C 2 2 = 0 := by
  intro C Selec p0; dsimp only [C, Selec]
  rw [totalSecondPiolaStress_apply, maxwellStress_shellBlock_two_two ε ΔΦ hbar hg hlam,
    inv_shellBlockCauchyGreen_two_two hg hlam]
  have hcond := (planeStressCondition_iff (dW33 := Smech 2 2 / 2) (ε := ε) (ΔΦ := ΔΦ)
    (hbar := hbar) (p0 := p0) hlam).mpr rfl
  linarith

theorem totalSecondPiolaStress_plane_stress_frobInner
    (Smech δE : Matrix (Fin 3) (Fin 3) ℝ) (ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0)
    (hshear : ∀ α : Fin 2, Smech (Fin.castSucc α) 2 = 0 ∧ Smech 2 (Fin.castSucc α) = 0) :
    let C := shellBlockCauchyGreen g2D lam3
    let Selec := maxwellStress ε C
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
    let p0 := planeStressPressure (Smech 2 2 / 2) ε ΔΦ hbar lam3
    Matrix.frobInner (totalSecondPiolaStress Smech Selec p0 C) δE =
      Matrix.frobInner
        (activeInPlaneStress ((1 / 2 : ℝ) • Smech.submatrix Fin.castSucc Fin.castSucc)
          (Smech 2 2 / 2) ε ΔΦ hbar lam3 g2D⁻¹)
        (δE.submatrix Fin.castSucc Fin.castSucc) := by
  intro C Selec p0
  have hS33 := totalSecondPiolaStress_two_two_eq_zero Smech ε ΔΦ hbar hg hlam
  have hSsh : ∀ α : Fin 2, totalSecondPiolaStress Smech Selec p0 C (Fin.castSucc α) 2 = 0 ∧
      totalSecondPiolaStress Smech Selec p0 C 2 (Fin.castSucc α) = 0 := fun α ↦ by
    have hsm := hshear α
    have hse := maxwellStress_shellBlock_shear_eq_zero ε ΔΦ hbar hg hlam α
    have hCi := inv_shellBlockCauchyGreen hg hlam
    dsimp only [C, Selec]
    rw [totalSecondPiolaStress_apply, totalSecondPiolaStress_apply, hsm.1, hsm.2, hse.1, hse.2, hCi]
    simp
  rw [frobInner_plane_stress_reduction _ δE hS33 hSsh,
    totalSecondPiolaStress_submatrix_eq_activeInPlaneStress Smech ε ΔΦ hbar hg hlam]

theorem planeStressPressure_mooneyRivlin (c1 c2 ε ΔΦ hbar lam3 : ℝ)
    (g2D : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressPressure (mooneyRivlinStress c1 c2 (shellBlockCauchyGreen g2D lam3) 2 2 / 2)
        ε ΔΦ hbar lam3 =
      2 * lam3 ^ 2 * (c1 + c2 * g2D.trace) + lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by
  have htr : mechInvariant1 (shellBlockCauchyGreen g2D lam3) = g2D.trace + lam3 ^ 2 := by
    rw [mechInvariant1_def, Matrix.trace, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [shellBlockCauchyGreen_def]
  have h22 : mooneyRivlinStress c1 c2 (shellBlockCauchyGreen g2D lam3) 2 2 / 2 =
      c1 + c2 * g2D.trace := by simp [mooneyRivlinStress_apply, htr]; ring
  rw [h22, planeStressPressure_apply]

theorem activeInPlaneStress_mooneyRivlin (c1 c2 ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ} (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    let C := shellBlockCauchyGreen g2D lam3
    let Selec := maxwellStress ε C
      (refShellNormalElectricField ΔΦ hbar (EuclideanSpace.single 2 1))
    let Smech := mooneyRivlinStress c1 c2 C
    let p0 := planeStressPressure (Smech 2 2 / 2) ε ΔΦ hbar lam3
    (totalSecondPiolaStress Smech Selec p0 C).submatrix Fin.castSucc Fin.castSucc =
      activeInPlaneStress (c1 • 1 + c2 • ((g2D.trace + lam3 ^ 2) • 1 - g2D))
        (c1 + c2 * g2D.trace) ε ΔΦ hbar lam3 g2D⁻¹ := by
  intro C Selec Smech p0
  rw [totalSecondPiolaStress_submatrix_eq_activeInPlaneStress Smech ε ΔΦ hbar hg hlam]
  have htr : mechInvariant1 (shellBlockCauchyGreen g2D lam3) = g2D.trace + lam3 ^ 2 := by
    rw [mechInvariant1_def, Matrix.trace, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [shellBlockCauchyGreen_def]
  have h22 : Smech 2 2 / 2 = c1 + c2 * g2D.trace := by
    dsimp only [Smech, C]; simp [mooneyRivlinStress_apply, htr]; ring
  have hsub : (1 / 2 : ℝ) • Smech.submatrix Fin.castSucc Fin.castSucc =
      c1 • 1 + c2 • ((g2D.trace + lam3 ^ 2) • 1 - g2D) := by
    ext α β; dsimp only [Smech, C]
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sub_apply, mooneyRivlinStress_apply, htr, shellBlockCauchyGreen_castSucc_castSucc]
    fin_cases α <;> fin_cases β <;> simp <;> ring
  rw [h22, hsub]

/-- Incompressible block-diagonal right Cauchy–Green tensor with
$\lambda_3 = \sqrt{\det(g_{2D})^{-1}}$ so that $I_3(\mathbf{C}) = 1$. -/
def reducedShellCauchyGreen (g2D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  shellBlockCauchyGreen g2D (Real.sqrt g2D.det⁻¹)
theorem reducedShellCauchyGreen_def :
    reducedShellCauchyGreen = fun g2D ↦ shellBlockCauchyGreen g2D (Real.sqrt g2D.det⁻¹) := by rfl
@[simp, grind =] theorem reducedShellCauchyGreen_apply (g2D : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 3) :
    reducedShellCauchyGreen g2D i j = shellBlockCauchyGreen g2D (Real.sqrt g2D.det⁻¹) i j := by rfl

private noncomputable def embed2DTo3DCLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun M ↦ Matrix.of ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, 0]]
      map_add' := fun A B ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c A ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  ⟨f, f.continuous_of_finiteDimensional⟩

private lemma hasFDerivAt_detInv_fin2 {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg_symm : g2D.IsSymm) (hg : g2D.det ≠ 0) :
    HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det⁻¹)
      ((-g2D.det⁻¹) • frobInnerCLM g2D⁻¹) g2D := by
  have h1 := (hasFDerivAt_inv hg).comp g2D (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hg))
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hGi : g2D⁻¹ᵀ = g2D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg_symm.eq]
  have htr : (g2D⁻¹ * H).trace = Matrix.frobInner g2D⁻¹ H := by
    conv_rhs => rw [← hGi, frobInner_transpose_eq_trace_mul]
  change (g2D.det * (g2D⁻¹ * H).trace) * -(g2D.det ^ 2)⁻¹ = -g2D.det⁻¹ * Matrix.frobInner g2D⁻¹ H
  rw [htr]; field_simp [hg]

private lemma hasFDerivAt_reducedShellCauchyGreen {g2D : Matrix (Fin 2) (Fin 2) ℝ}
    (hg_symm : g2D.IsSymm) (hg_pos : 0 < g2D.det) :
    HasFDerivAt reducedShellCauchyGreen
      (embed2DTo3DCLM + ContinuousLinearMap.smulRight ((-g2D.det⁻¹) • frobInnerCLM g2D⁻¹)
        (Matrix.single 2 2 (1 : ℝ))) g2D := by
  have hev : reducedShellCauchyGreen =ᶠ[𝓝 g2D]
      fun M ↦ embed2DTo3DCLM M + M.det⁻¹ • Matrix.single 2 2 (1 : ℝ) := by
    have hopen : ∀ᶠ M in 𝓝 g2D, 0 < M.det :=
      (Matrix.differentiable_det g2D).continuousAt.eventually (isOpen_Ioi.mem_nhds hg_pos)
    filter_upwards [hopen] with M hM
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reducedShellCauchyGreen, shellBlockCauchyGreen_def, embed2DTo3DCLM,
        Real.sq_sqrt hM.le]
  exact (embed2DTo3DCLM.hasFDerivAt.add
    ((hasFDerivAt_detInv_fin2 hg_symm hg_pos.ne').smul_const
      (Matrix.single 2 2 1))).congr_of_eventuallyEq hev

theorem hasFDerivAt_reducedShellEnergy {Wmech : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {dW : Matrix (Fin 3) (Fin 3) ℝ} (ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} (hg_symm : g2D.IsSymm) (hg_pos : 0 < g2D.det)
    (hW : HasFDerivAt Wmech (frobInnerCLM dW) (reducedShellCauchyGreen g2D)) :
    let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let lam3 : ℝ := Real.sqrt g2D.det⁻¹
    HasFDerivAt
      (fun M ↦ totalEnergyDensity Wmech (fun C' E' ↦ electricEnergyDensity ε C' E')
        (reducedShellCauchyGreen M) (refShellNormalElectricField ΔΦ hbar e3))
      (frobInnerCLM ((1 / 2 : ℝ) •
        activeInPlaneStress (dW.submatrix Fin.castSucc Fin.castSucc) (dW 2 2)
          ε ΔΦ hbar lam3 g2D⁻¹)) g2D := by
  intro e3 lam3
  have hm := hW.comp g2D (hasFDerivAt_reducedShellCauchyGreen hg_symm hg_pos)
  have he_ev : (fun M ↦ electricEnergyDensity ε (reducedShellCauchyGreen M)
      (refShellNormalElectricField ΔΦ hbar e3)) =ᶠ[𝓝 g2D]
      fun M ↦ -(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * M.det := by
    have hopen : ∀ᶠ M in 𝓝 g2D, 0 < M.det :=
      (Matrix.differentiable_det g2D).continuousAt.eventually (isOpen_Ioi.mem_nhds hg_pos)
    filter_upwards [hopen] with M hM
    have hlamM : Real.sqrt M.det⁻¹ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr hM))
    have hlamSq : (Real.sqrt M.det⁻¹) ^ 2 = M.det⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hM.le)
    rw [reducedShellCauchyGreen, electricEnergyDensity_def,
      inv_shellBlockCauchyGreen hM.ne' hlamM, Matrix.frobInner_eq_sum]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
        EuclideanGeometry.outerProd (refShellNormalElectricField ΔΦ hbar e3)
          (refShellNormalElectricField ΔΦ hbar e3) i j *
          shellBlockCauchyGreen M⁻¹ (Real.sqrt M.det⁻¹)⁻¹ i j = (ΔΦ / hbar) ^ 2 * M.det := by
      simp only [Fin.sum_univ_three, EuclideanGeometry.outerProd_apply,
        refShellNormalElectricField_apply, e3, PiLp.single_apply, shellBlockCauchyGreen_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      rw [inv_pow, hlamSq, inv_inv]; ring
    rw [hsum]; ring
  have he_det : HasFDerivAt
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ -(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * M.det)
      ((-(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * g2D.det) • frobInnerCLM g2D⁻¹) g2D := by
    refine ((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hg_pos.ne')).const_mul
      (-(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    have hGi : g2D⁻¹ᵀ = g2D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg_symm.eq]
    have htr : (g2D⁻¹ * H).trace = Matrix.frobInner g2D⁻¹ H := by
      conv_rhs => rw [← hGi, frobInner_transpose_eq_trace_mul]
    change (-(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2) * (g2D.det * (g2D⁻¹ * H).trace) =
      (-(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * g2D.det) * Matrix.frobInner g2D⁻¹ H
    rw [htr]; ring
  have htot : (fun M ↦ totalEnergyDensity Wmech (fun C' E' ↦ electricEnergyDensity ε C' E')
      (reducedShellCauchyGreen M) (refShellNormalElectricField ΔΦ hbar e3)) =
      fun M ↦ Wmech (reducedShellCauchyGreen M) +
        electricEnergyDensity ε (reducedShellCauchyGreen M)
          (refShellNormalElectricField ΔΦ hbar e3) := by
    ext M; exact totalEnergyDensity_apply _ _ _ _
  rw [htot]
  refine (hm.add (he_det.congr_of_eventuallyEq he_ev)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hlam2 : lam3 ^ 2 = g2D.det⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hg_pos.le)
  have hlamNeg2 : lam3 ^ (-2 : ℤ) = g2D.det := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast, hlam2, inv_inv]
  have hL : Matrix.frobInner dW (embed2DTo3DCLM H + (-g2D.det⁻¹ * Matrix.frobInner g2D⁻¹ H) •
      Matrix.single 2 2 1) =
      Matrix.frobInner (dW.submatrix Fin.castSucc Fin.castSucc) H -
        dW 2 2 * lam3 ^ 2 * Matrix.frobInner g2D⁻¹ H := by
    rw [Matrix.frobInner_add_right, Matrix.frobInner_smul_right, hlam2]
    simp only [Matrix.frobInner_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, embed2DTo3DCLM,
      Matrix.single_apply]
    simp; ring
  change Matrix.frobInner dW (embed2DTo3DCLM H + (-g2D.det⁻¹ * Matrix.frobInner g2D⁻¹ H) •
      Matrix.single 2 2 1) +
      (-(1 / 2 : ℝ) * ε * (ΔΦ / hbar) ^ 2 * g2D.det) * Matrix.frobInner g2D⁻¹ H =
    Matrix.frobInner ((1 / 2 : ℝ) • activeInPlaneStress (dW.submatrix Fin.castSucc Fin.castSucc)
      (dW 2 2) ε ΔΦ hbar lam3 g2D⁻¹) H
  rw [hL, Matrix.frobInner_smul_left, activeInPlaneStress_def, Matrix.frobInner_sub_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_sub_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left, hlamNeg2]
  ring

theorem stressMatrix_reducedShellEnergy_mooneyRivlin (c1 c2 ε ΔΦ hbar : ℝ)
    {g2D : Matrix (Fin 2) (Fin 2) ℝ} (hg_symm : g2D.IsSymm) (hg_pos : 0 < g2D.det)
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let lam3 : ℝ := Real.sqrt g2D.det⁻¹
    2 * fderiv ℝ
        (fun M ↦ totalEnergyDensity (mooneyRivlinEnergy c1 c2)
          (fun C' E' ↦ electricEnergyDensity ε C' E')
          (reducedShellCauchyGreen M) (refShellNormalElectricField ΔΦ hbar e3)) g2D H =
      Matrix.frobInner
        (activeInPlaneStress (c1 • 1 + c2 • ((g2D.trace + g2D.det⁻¹) • 1 - g2D))
          (c1 + c2 * g2D.trace) ε ΔΦ hbar lam3 g2D⁻¹) H := by
  intro e3 lam3
  have hCsymm : (reducedShellCauchyGreen g2D).IsSymm :=
    isSymm_shellBlockCauchyGreen hg_symm lam3
  have hW : HasFDerivAt (mooneyRivlinEnergy c1 c2)
      (frobInnerCLM ((1 / 2 : ℝ) • mooneyRivlinStress c1 c2 (reducedShellCauchyGreen g2D)))
      (reducedShellCauchyGreen g2D) := by
    simpa [hCsymm.eq, mooneyRivlinStress_def, smul_add, smul_smul] using
      hasFDerivAt_mooneyRivlinEnergy c1 c2 (reducedShellCauchyGreen g2D)
  have hd := hasFDerivAt_reducedShellEnergy ε ΔΦ hbar hg_symm hg_pos hW
  have hsq : (Real.sqrt g2D.det⁻¹) ^ 2 = g2D.det⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hg_pos.le)
  have htr : mechInvariant1 (reducedShellCauchyGreen g2D) = g2D.trace + g2D.det⁻¹ := by
    rw [mechInvariant1_def, reducedShellCauchyGreen, Matrix.trace, Matrix.trace,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [shellBlockCauchyGreen_def, Matrix.diag_apply, Real.sq_sqrt hg_pos.le]
  have h22 : ((1 / 2 : ℝ) • mooneyRivlinStress c1 c2 (reducedShellCauchyGreen g2D)) 2 2 =
      c1 + c2 * g2D.trace := by
    simp only [Matrix.smul_apply, smul_eq_mul, mooneyRivlinStress_apply, htr,
      reducedShellCauchyGreen_apply, shellBlockCauchyGreen_two_two, hsq]
    norm_num; ring
  have hsub : ((1 / 2 : ℝ) • mooneyRivlinStress c1 c2
      (reducedShellCauchyGreen g2D)).submatrix Fin.castSucc Fin.castSucc =
      c1 • 1 + c2 • ((g2D.trace + g2D.det⁻¹) • 1 - g2D) := by
    ext α β
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, mooneyRivlinStress_apply,
      htr, reducedShellCauchyGreen_apply, shellBlockCauchyGreen_castSucc_castSucc,
      Matrix.add_apply, Matrix.sub_apply]
    fin_cases α <;> fin_cases β <;> simp <;> ring
  rw [hd.fderiv, frobInnerCLM_apply, Matrix.frobInner_smul_left, h22, hsub]; ring

/-! ### Pressure derivatives, material tangent moduli, static condensation, and exact tangent -/

theorem hasFDerivAt_planeStressPressure_inPlane
    {dW33 : Matrix (Fin 2) (Fin 2) ℝ → ℝ} {d2W2 C2D : Matrix (Fin 2) (Fin 2) ℝ}
    (ε ΔΦ hbar lam3 : ℝ) (hd : HasFDerivAt dW33 (frobInnerCLM d2W2) C2D) :
    HasFDerivAt (fun M ↦ planeStressPressure (dW33 M) ε ΔΦ hbar lam3)
      (frobInnerCLM ((2 * lam3 ^ 2) • d2W2)) C2D := by
  have hfun : (fun M ↦ planeStressPressure (dW33 M) ε ΔΦ hbar lam3) =
      fun M ↦ (2 * lam3 ^ 2) * dW33 M + lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by
    ext M; exact planeStressPressure_apply _ _ _ _ _
  rw [hfun]
  refine ((hd.const_mul (2 * lam3 ^ 2)).add_const _).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change (2 * lam3 ^ 2) * Matrix.frobInner d2W2 H = Matrix.frobInner ((2 * lam3 ^ 2) • d2W2) H
  rw [Matrix.frobInner_smul_left]

theorem hasDerivAt_planeStressPressure_c33
    {dW33 : ℝ → ℝ} {d2W33 : ℝ} (ε ΔΦ hbar : ℝ) {lam3 : ℝ} (hlam : lam3 ≠ 0)
    (hd : HasDerivAt dW33 d2W33 (lam3 ^ 2)) :
    HasDerivAt (fun c33 ↦ 2 * c33 * dW33 c33 + c33⁻¹ * ε * (ΔΦ / hbar) ^ 2)
      (2 * lam3 ^ 2 * d2W33 + 2 * dW33 (lam3 ^ 2) - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2)
      (lam3 ^ 2) := by
  have hsq : lam3 ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have h1 : HasDerivAt (fun c33 : ℝ ↦ 2 * c33 * dW33 c33)
      (2 * dW33 (lam3 ^ 2) + 2 * lam3 ^ 2 * d2W33) (lam3 ^ 2) := by
    refine (((hasDerivAt_id (lam3 ^ 2)).const_mul 2).fun_mul hd).congr_deriv ?_
    simp only [id_eq]; ring
  have h2 : HasDerivAt (fun c33 : ℝ ↦ c33⁻¹ * ε * (ΔΦ / hbar) ^ 2)
      (-lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) (lam3 ^ 2) := by
    refine (((hasDerivAt_inv hsq).mul_const ε).mul_const ((ΔΦ / hbar) ^ 2)).congr_deriv ?_
    have h4 : ((lam3 ^ 2) ^ 2)⁻¹ = lam3 ^ (-4 : ℤ) := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast,
        show (lam3 ^ 2) ^ 2 = lam3 ^ 4 from by ring]
    rw [h4]
  exact (h1.add h2).congr_deriv (by ring)

/-- Printed 3D material tangent in-plane partition $\mathbb{C}^{\alpha\beta\gamma\delta}$
(`eq:C_alpha_beta_gamma_delta`). -/
def printedInPlaneModuli (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ 4 * d2W4 α β γ δ -
    4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) -
    planeStressPressure dW33 ε ΔΦ hbar lam3 *
      (C2i α β * C2i γ δ - C2i α γ * C2i β δ - C2i α δ * C2i β γ)
theorem printedInPlaneModuli_def (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) :
    printedInPlaneModuli d2W4 d2W2 dW33 ε ΔΦ hbar lam3 C2i = fun α β γ δ ↦
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) -
      planeStressPressure dW33 ε ΔΦ hbar lam3 *
        (C2i α β * C2i γ δ - C2i α γ * C2i β δ - C2i α δ * C2i β γ) := by rfl
@[simp, grind =] theorem printedInPlaneModuli_apply (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) (α β γ δ : Fin 2) :
    printedInPlaneModuli d2W4 d2W2 dW33 ε ΔΦ hbar lam3 C2i α β γ δ =
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) -
      planeStressPressure dW33 ε ΔΦ hbar lam3 *
        (C2i α β * C2i γ δ - C2i α γ * C2i β δ - C2i α δ * C2i β γ) := by rfl

/-- Printed 3D material tangent thickness-coupling partition $\mathbb{C}^{\alpha\beta 33}$
(`eq:C_alpha_beta_33`). -/
def printedThicknessCouplingModuli (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) • C2i
theorem printedThicknessCouplingModuli_def (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) :
    printedThicknessCouplingModuli dW33 d2W33 ε ΔΦ hbar lam3 C2i =
      -(6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) • C2i := by rfl
@[simp, grind =] theorem printedThicknessCouplingModuli_apply
    (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    printedThicknessCouplingModuli dW33 d2W33 ε ΔΦ hbar lam3 C2i α β =
      -(6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) *
        C2i α β := by rfl

/-- Printed 3D material tangent through-thickness modulus $\mathbb{C}^{3333}$ (`eq:C_3333`). -/
def printedThicknessModuli (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) : ℝ :=
  -lam3 ^ (-2 : ℤ) * (6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2)
theorem printedThicknessModuli_def (dW33 d2W33 ε ΔΦ hbar : ℝ) :
    printedThicknessModuli dW33 d2W33 ε ΔΦ hbar = fun lam3 ↦
      -lam3 ^ (-2 : ℤ) *
        (6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) := by rfl
@[simp, grind =] theorem printedThicknessModuli_apply (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) :
    printedThicknessModuli dW33 d2W33 ε ΔΦ hbar lam3 =
      -lam3 ^ (-2 : ℤ) *
        (6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) := by rfl

/-- Static condensation operator
$\hat{\mathbb{C}}^{\alpha\beta\gamma\delta} = \mathbb{C}^{\alpha\beta\gamma\delta} -
\mathbb{C}^{\alpha\beta 33}\mathbb{C}^{33\gamma\delta} / \mathbb{C}^{3333}$ (`eq:condensation`). -/
def staticCondensation (C_inPlane : Elasticity.FourthOrderTensor (Fin 2))
    (C_coup : Matrix (Fin 2) (Fin 2) ℝ) (C_3333 : ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ C_inPlane α β γ δ - (C_coup α β * C_coup γ δ) / C_3333
theorem staticCondensation_def (C_inPlane : Elasticity.FourthOrderTensor (Fin 2))
    (C_coup : Matrix (Fin 2) (Fin 2) ℝ) (C_3333 : ℝ) :
    staticCondensation C_inPlane C_coup C_3333 =
      fun α β γ δ ↦ C_inPlane α β γ δ - (C_coup α β * C_coup γ δ) / C_3333 := by rfl
@[simp, grind =] theorem staticCondensation_apply
    (C_inPlane : Elasticity.FourthOrderTensor (Fin 2)) (C_coup : Matrix (Fin 2) (Fin 2) ℝ)
    (C_3333 : ℝ) (α β γ δ : Fin 2) :
    staticCondensation C_inPlane C_coup C_3333 α β γ δ =
      C_inPlane α β γ δ - (C_coup α β * C_coup γ δ) / C_3333 := by rfl

/-- Printed reduced tangent modulus expression (`eq:reduced_tangent`, lines 830–834). -/
def printedReducedTangent (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ 4 * d2W4 α β γ δ -
    4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
    C2i α β * C2i γ δ *
      (6 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2)
theorem printedReducedTangent_def (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) :
    printedReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i = fun α β γ δ ↦
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
      C2i α β * C2i γ δ *
        (6 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) :=
  by rfl
@[simp, grind =] theorem printedReducedTangent_apply
    (d2W4 : Elasticity.FourthOrderTensor (Fin 2)) (d2W2 : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) (α β γ δ : Fin 2) :
    printedReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i α β γ δ =
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
      C2i α β * C2i γ δ *
        (6 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) :=
  by rfl

/-- Consistent statically condensed plane-stress tangent modulus obtained both from static
condensation of Eqs. (802)–(817) and from direct differentiation of `activeInPlaneStress`. -/
def consistentReducedTangent (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ 4 * d2W4 α β γ δ -
    4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
    C2i α β * C2i γ δ *
      (4 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - 2 * lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) +
    planeStressPressure dW33 ε ΔΦ hbar lam3 * (C2i α γ * C2i β δ + C2i α δ * C2i β γ)
theorem consistentReducedTangent_def (d2W4 : Elasticity.FourthOrderTensor (Fin 2))
    (d2W2 : Matrix (Fin 2) (Fin 2) ℝ) (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ)
    (C2i : Matrix (Fin 2) (Fin 2) ℝ) :
    consistentReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i = fun α β γ δ ↦
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
      C2i α β * C2i γ δ *
        (4 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - 2 * lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) +
      planeStressPressure dW33 ε ΔΦ hbar lam3 * (C2i α γ * C2i β δ + C2i α δ * C2i β γ) := by rfl
@[simp, grind =] theorem consistentReducedTangent_apply
    (d2W4 : Elasticity.FourthOrderTensor (Fin 2)) (d2W2 : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) (C2i : Matrix (Fin 2) (Fin 2) ℝ) (α β γ δ : Fin 2) :
    consistentReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i α β γ δ =
      4 * d2W4 α β γ δ - 4 * lam3 ^ 2 * (d2W2 γ δ * C2i α β + d2W2 α β * C2i γ δ) +
      C2i α β * C2i γ δ *
        (4 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - 2 * lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2) +
      planeStressPressure dW33 ε ΔΦ hbar lam3 * (C2i α γ * C2i β δ + C2i α δ * C2i β γ) := by rfl

theorem staticCondensation_printed_eq_consistentReducedTangent
    (d2W4 : Elasticity.FourthOrderTensor (Fin 2)) (d2W2 : Matrix (Fin 2) (Fin 2) ℝ)
    (dW33 d2W33 ε ΔΦ hbar : ℝ) {lam3 : ℝ} (hlam : lam3 ≠ 0) (C2i : Matrix (Fin 2) (Fin 2) ℝ)
    (h3333 : printedThicknessModuli dW33 d2W33 ε ΔΦ hbar lam3 ≠ 0) :
    staticCondensation (printedInPlaneModuli d2W4 d2W2 dW33 ε ΔΦ hbar lam3 C2i)
        (printedThicknessCouplingModuli dW33 d2W33 ε ΔΦ hbar lam3 C2i)
        (printedThicknessModuli dW33 d2W33 ε ΔΦ hbar lam3) =
      consistentReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i := by
  ext α β γ δ
  set K : ℝ := 6 * dW33 + 4 * lam3 ^ 2 * d2W33 - lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2
  have hK : K ≠ 0 := fun h0 ↦
    h3333 (by rw [printedThicknessModuli_apply]; change -lam3 ^ (-2 : ℤ) * K = 0; rw [h0, mul_zero])
  have hm2 : lam3 ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) hlam
  have hm4 : lam3 ^ 2 * lam3 ^ (-4 : ℤ) = lam3 ^ (-2 : ℤ) := by
    rw [← zpow_natCast lam3 2, ← zpow_add₀ hlam]; norm_num
  simp only [staticCondensation_apply, printedInPlaneModuli_apply,
    printedThicknessCouplingModuli_apply, printedThicknessModuli_apply,
    consistentReducedTangent_apply, planeStressPressure_apply]
  change _ - ((-K * C2i α β) * (-K * C2i γ δ)) / (-lam3 ^ (-2 : ℤ) * K) = _
  have hdiv : ((-K * C2i α β) * (-K * C2i γ δ)) / (-lam3 ^ (-2 : ℤ) * K) =
      -(C2i α β * C2i γ δ * (lam3 ^ 2 * K)) := by
    field_simp [hK, hm2]
  have hlamK : lam3 ^ 2 * K =
      6 * lam3 ^ 2 * dW33 + 4 * lam3 ^ 4 * d2W33 - lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by
    dsimp [K]; rw [mul_sub, mul_add]
    have h4 : lam3 ^ 2 * (4 * lam3 ^ 2) * d2W33 = 4 * lam3 ^ 4 * d2W33 := by ring
    have hm4' : lam3 ^ 2 * (lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2) =
        lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by
      calc lam3 ^ 2 * (lam3 ^ (-4 : ℤ) * ε * (ΔΦ / hbar) ^ 2)
          = (lam3 ^ 2 * lam3 ^ (-4 : ℤ)) * ε * (ΔΦ / hbar) ^ 2 := by ring
        _ = lam3 ^ (-2 : ℤ) * ε * (ΔΦ / hbar) ^ 2 := by rw [hm4]
    rw [show lam3 ^ 2 * (4 * lam3 ^ 2 * d2W33) = 4 * lam3 ^ 4 * d2W33 by ring, hm4']; ring
  rw [hdiv, hlamK]; ring

theorem hasMinorSymm_consistentReducedTangent
    {d2W4 : Elasticity.FourthOrderTensor (Fin 2)} {d2W2 C2i : Matrix (Fin 2) (Fin 2) ℝ}
    (h4 : Elasticity.HasMinorSymm d2W4) (h2 : d2W2.IsSymm) (hC : C2i.IsSymm)
    (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) :
    Elasticity.HasMinorSymm
      (consistentReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i) := by
  rw [Elasticity.hasMinorSymm_iff] at h4 ⊢
  intro α β γ δ; refine ⟨?_, ?_⟩
  · simp only [consistentReducedTangent_apply, (h4 α β γ δ).1, h2.apply β α, hC.apply β α]; ring
  · simp only [consistentReducedTangent_apply, (h4 α β γ δ).2, h2.apply δ γ, hC.apply δ γ]; ring

theorem hasMajorSymm_consistentReducedTangent
    {d2W4 : Elasticity.FourthOrderTensor (Fin 2)} (d2W2 : Matrix (Fin 2) (Fin 2) ℝ)
    {C2i : Matrix (Fin 2) (Fin 2) ℝ} (h4 : Elasticity.HasMajorSymm d2W4) (hC : C2i.IsSymm)
    (dW33 d2W33 ε ΔΦ hbar lam3 : ℝ) :
    Elasticity.HasMajorSymm
      (consistentReducedTangent d2W4 d2W2 dW33 d2W33 ε ΔΦ hbar lam3 C2i) := by
  rw [Elasticity.hasMajorSymm_iff] at h4 ⊢
  intro α β γ δ
  simp only [consistentReducedTangent_apply, h4 α β γ δ, hC.apply γ α, hC.apply δ β,
    hC.apply γ β, hC.apply δ α]; ring

theorem hasMajorSymm_printedInPlaneModuli
    {d2W4 : Elasticity.FourthOrderTensor (Fin 2)} (d2W2 : Matrix (Fin 2) (Fin 2) ℝ)
    {C2i : Matrix (Fin 2) (Fin 2) ℝ} (h4 : Elasticity.HasMajorSymm d2W4) (hC : C2i.IsSymm)
    (dW33 ε ΔΦ hbar lam3 : ℝ) :
    Elasticity.HasMajorSymm (printedInPlaneModuli d2W4 d2W2 dW33 ε ΔΦ hbar lam3 C2i) := by
  rw [Elasticity.hasMajorSymm_iff] at h4 ⊢
  intro α β γ δ
  simp only [printedInPlaneModuli_apply, h4 α β γ δ, hC.apply γ α, hC.apply δ β,
    hC.apply γ β, hC.apply δ α]; ring

/-- Source Erratum #2 counterexample (`eq:reduced_tangent`, lines 830–834): at the undeformed
neo-Hookean state (`c₁ = 1, c₂ = 0, ΔΦ = 0, C = I`), both static condensation and consistent
differentiation give `8` at `(0,0,0,0)`, whereas printed `eq:reduced_tangent` yields `6`. -/
theorem erratum_reduced_tangent_neohookean_counterexample :
    let d2W4 : Elasticity.FourthOrderTensor (Fin 2) := 0
    let d2W2 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C3D := printedInPlaneModuli d2W4 d2W2 1 1 0 1 1 1
    let Ccp := printedThicknessCouplingModuli 1 0 1 0 1 1 1
    let C3333 := printedThicknessModuli 1 0 1 0 1 1
    let Chat_exact := consistentReducedTangent d2W4 d2W2 1 0 1 0 1 1 1
    let Chat_printed := printedReducedTangent d2W4 d2W2 1 0 1 0 1 1 1
    C3333 ≠ 0 ∧ staticCondensation C3D Ccp C3333 0 0 0 0 = 8 ∧
      Chat_exact 0 0 0 0 = 8 ∧ Chat_printed 0 0 0 0 = 6 ∧
      Chat_printed 0 0 0 0 ≠ staticCondensation C3D Ccp C3333 0 0 0 0 ∧
      Chat_printed 0 0 0 0 ≠ Chat_exact 0 0 0 0 := by
  intro d2W4 d2W2 C3D Ccp C3333 Chat_exact Chat_printed
  have hC3333 : C3333 = -6 := by simp [C3333, printedThicknessModuli_apply]
  have hcond : staticCondensation C3D Ccp C3333 0 0 0 0 = 8 := by
    simp [C3D, Ccp, C3333, d2W4, d2W2]; norm_num
  have hexact : Chat_exact 0 0 0 0 = 8 := by simp [Chat_exact, d2W4, d2W2]; norm_num
  have hprint : Chat_printed 0 0 0 0 = 6 := by simp [Chat_printed, d2W4, d2W2]
  exact ⟨by rw [hC3333]; norm_num, hcond, hexact, hprint,
    by rw [hprint, hcond]; norm_num, by rw [hprint, hexact]; norm_num⟩

/-- Source Erratum #2 electric-term counterexample (`eq:reduced_tangent`, lines 830–834): for
purely electrostatic loading (`c₁ = c₂ = 0, ε = 1, ΔΦ = 1, h̄ = 1, C = I`),
`consistentReducedTangent` gives `0` at `(0,0,0,0)` and `-2` at `(0,0,1,1)`, whereas
`printedReducedTangent` gives `-1`. -/
theorem erratum_reduced_tangent_electric_counterexample :
    let d2W4 : Elasticity.FourthOrderTensor (Fin 2) := 0
    let d2W2 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Chat_exact := consistentReducedTangent d2W4 d2W2 0 0 1 1 1 1 1
    let Chat_printed := printedReducedTangent d2W4 d2W2 0 0 1 1 1 1 1
    Chat_exact 0 0 0 0 = 0 ∧ Chat_printed 0 0 0 0 = -1 ∧
      Chat_exact 0 0 1 1 = -2 ∧ Chat_printed 0 0 1 1 = -1 := by
  intro d2W4 d2W2 Chat_exact Chat_printed
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Chat_exact, consistentReducedTangent_apply, planeStressPressure_apply,
      Matrix.one_apply, d2W4, d2W2]
    norm_num
  · simp [Chat_printed, d2W4, d2W2]
  · simp only [Chat_exact, consistentReducedTangent_apply, planeStressPressure_apply,
      Matrix.one_apply, d2W4, d2W2]
    norm_num
  · simp [Chat_printed, d2W4, d2W2]

/-- Second in-plane derivative tensor of Mooney–Rivlin mechanical energy on symmetric tensors. -/
def mooneyRivlinSecondDeriv2D (c2 : ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦
    c2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α β * (1 : Matrix (Fin 2) (Fin 2) ℝ) γ δ -
      (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α γ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β δ +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) α δ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β γ))
theorem mooneyRivlinSecondDeriv2D_def (c2 : ℝ) :
    mooneyRivlinSecondDeriv2D c2 = fun α β γ δ ↦
      c2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α β * (1 : Matrix (Fin 2) (Fin 2) ℝ) γ δ -
        (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α γ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β δ +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) α δ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β γ)) := by rfl
@[simp, grind =] theorem mooneyRivlinSecondDeriv2D_apply (c2 : ℝ) (α β γ δ : Fin 2) :
    mooneyRivlinSecondDeriv2D c2 α β γ δ =
      c2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α β * (1 : Matrix (Fin 2) (Fin 2) ℝ) γ δ -
        (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) α γ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β δ +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) α δ * (1 : Matrix (Fin 2) (Fin 2) ℝ) β γ)) := by rfl

theorem hasMinorSymm_mooneyRivlinSecondDeriv2D (c2 : ℝ) :
    Elasticity.HasMinorSymm (mooneyRivlinSecondDeriv2D c2) := by
  have h1 : ∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j i =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := Matrix.isSymm_one.apply
  rw [Elasticity.hasMinorSymm_iff]
  intro α β γ δ; refine ⟨?_, ?_⟩
  · simp only [mooneyRivlinSecondDeriv2D_apply, h1 α β]; ring
  · simp only [mooneyRivlinSecondDeriv2D_apply, h1 γ δ]; ring

theorem hasMajorSymm_mooneyRivlinSecondDeriv2D (c2 : ℝ) :
    Elasticity.HasMajorSymm (mooneyRivlinSecondDeriv2D c2) := by
  have h1 : ∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j i =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := Matrix.isSymm_one.apply
  rw [Elasticity.hasMajorSymm_iff]
  intro α β γ δ
  simp only [mooneyRivlinSecondDeriv2D_apply, h1 α γ, h1 β δ, h1 β γ, h1 α δ]; ring

/-- Incompressible Mooney–Rivlin active in-plane stress as an explicit function of `g_{2D}`. -/
def mooneyRivlinActiveInPlaneStress (c1 c2 ε ΔΦ hbar : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (c1 • 1 + c2 • ((M.trace + M.det⁻¹) • 1 - M) -
      (M.det⁻¹ * (c1 + c2 * M.trace)) • M⁻¹) - (M.det * ε * (ΔΦ / hbar) ^ 2) • M⁻¹
theorem mooneyRivlinActiveInPlaneStress_def (c1 c2 ε ΔΦ hbar : ℝ) :
    mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar = fun M ↦
      (2 : ℝ) • (c1 • 1 + c2 • ((M.trace + M.det⁻¹) • 1 - M) -
          (M.det⁻¹ * (c1 + c2 * M.trace)) • M⁻¹) - (M.det * ε * (ΔΦ / hbar) ^ 2) • M⁻¹ := by rfl
@[simp, grind =] theorem mooneyRivlinActiveInPlaneStress_apply
    (c1 c2 ε ΔΦ hbar : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar M α β =
      2 * (c1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) α β +
          c2 * ((M.trace + M.det⁻¹) * (1 : Matrix (Fin 2) (Fin 2) ℝ) α β - M α β) -
          M.det⁻¹ * (c1 + c2 * M.trace) * M⁻¹ α β) -
        M.det * ε * (ΔΦ / hbar) ^ 2 * M⁻¹ α β := by simp [mooneyRivlinActiveInPlaneStress_def]

theorem mooneyRivlinActiveInPlaneStress_eq_activeInPlaneStress
    (c1 c2 ε ΔΦ hbar : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ}
    (hM : M.det ≠ 0) (hlam2 : lam3 ^ 2 = M.det⁻¹) :
    mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar M =
      activeInPlaneStress (c1 • 1 + c2 • ((M.trace + lam3 ^ 2) • 1 - M))
        (c1 + c2 * M.trace) ε ΔΦ hbar lam3 M⁻¹ := by
  have hlamSqNe : lam3 ^ 2 ≠ 0 := by rw [hlam2]; exact inv_ne_zero hM
  have hlam : lam3 ≠ 0 := fun h ↦ hlamSqNe (by simp [h])
  have hlamNeg2 : lam3 ^ (-2 : ℤ) = M.det := by
    refine mul_right_cancel₀ hlamSqNe ?_
    calc lam3 ^ (-2 : ℤ) * lam3 ^ 2
        = lam3 ^ (-2 : ℤ) * lam3 ^ (2 : ℤ) := by norm_cast
      _ = lam3 ^ ((-2 : ℤ) + 2) := (zpow_add₀ hlam (-2) 2).symm
      _ = 1 := by simp
      _ = M.det * M.det⁻¹ := (mul_inv_cancel₀ hM).symm
      _ = M.det * lam3 ^ 2 := by rw [hlam2]
  ext α β
  simp only [mooneyRivlinActiveInPlaneStress_apply, activeInPlaneStress_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hlam2, hlamNeg2]

/-- Continuous linear tangent map `D(mooneyRivlinActiveInPlaneStress)(C2D)` at an invertible
symmetric matrix `C2D`. -/
def mooneyRivlinActiveTangentCLM (c1 c2 ε ΔΦ hbar : ℝ) (C2D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let dW33 := c1 + c2 * C2D.trace
  let lam3sq := C2D.det⁻¹
  let p0 := 2 * lam3sq * dW33 + C2D.det * ε * (ΔΦ / hbar) ^ 2
  let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun H ↦
        (2 * c2) • ((H.trace - lam3sq * Matrix.frobInner C2D⁻¹ H) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) - H) -
          (2 * lam3sq * c2 * H.trace) • C2D⁻¹ +
          ((2 * lam3sq * dW33 - C2D.det * ε * (ΔΦ / hbar) ^ 2) *
            Matrix.frobInner C2D⁻¹ H) • C2D⁻¹ +
          p0 • (C2D⁻¹ * H * C2D⁻¹)
      map_add' := fun H₁ H₂ ↦ by
        ext α β
        simp only [Matrix.trace_add, Matrix.frobInner_add_right, Matrix.mul_add, Matrix.add_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r H ↦ by
        ext α β
        simp only [Matrix.trace_smul, Matrix.frobInner_smul_right, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  ⟨f, f.continuous_of_finiteDimensional⟩
theorem mooneyRivlinActiveTangentCLM_def (c1 c2 ε ΔΦ hbar : ℝ)
    (C2D : Matrix (Fin 2) (Fin 2) ℝ) :
    (mooneyRivlinActiveTangentCLM c1 c2 ε ΔΦ hbar C2D :
        Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) = fun H ↦
      let dW33 := c1 + c2 * C2D.trace; let lam3sq := C2D.det⁻¹
      let p0 := 2 * lam3sq * dW33 + C2D.det * ε * (ΔΦ / hbar) ^ 2
      (2 * c2) • ((H.trace - lam3sq * Matrix.frobInner C2D⁻¹ H) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          H) - (2 * lam3sq * c2 * H.trace) • C2D⁻¹ +
        ((2 * lam3sq * dW33 - C2D.det * ε * (ΔΦ / hbar) ^ 2) * Matrix.frobInner C2D⁻¹ H) • C2D⁻¹ +
        p0 • (C2D⁻¹ * H * C2D⁻¹) := by rfl
@[simp, grind =] theorem mooneyRivlinActiveTangentCLM_apply (c1 c2 ε ΔΦ hbar : ℝ)
    (C2D H : Matrix (Fin 2) (Fin 2) ℝ) :
    mooneyRivlinActiveTangentCLM c1 c2 ε ΔΦ hbar C2D H =
      let dW33 := c1 + c2 * C2D.trace; let lam3sq := C2D.det⁻¹
      let p0 := 2 * lam3sq * dW33 + C2D.det * ε * (ΔΦ / hbar) ^ 2
      (2 * c2) • ((H.trace - lam3sq * Matrix.frobInner C2D⁻¹ H) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          H) - (2 * lam3sq * c2 * H.trace) • C2D⁻¹ +
        ((2 * lam3sq * dW33 - C2D.det * ε * (ΔΦ / hbar) ^ 2) * Matrix.frobInner C2D⁻¹ H) • C2D⁻¹ +
        p0 • (C2D⁻¹ * H * C2D⁻¹) := by rfl

theorem hasFDerivAt_mooneyRivlinActiveInPlaneStress (c1 c2 ε ΔΦ hbar : ℝ)
    {C2D : Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : C2D.IsSymm) (hC : C2D.det ≠ 0) :
    HasFDerivAt (mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar)
      (mooneyRivlinActiveTangentCLM c1 c2 ε ΔΦ hbar C2D) C2D := by
  have hGi : C2D⁻¹ᵀ = C2D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCsymm.eq]
  have htr : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace)
      (frobInnerCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)) C2D := hasFDerivAt_mechInvariant1 C2D
  have hdet : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (C2D.det • frobInnerCLM C2D⁻¹) C2D := by
    refine (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hC)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
    have htr_frob : (C2D⁻¹ * H).trace = Matrix.frobInner C2D⁻¹ H := by
      conv_rhs => rw [← hGi, frobInner_transpose_eq_trace_mul]
    change C2D.det * (C2D⁻¹ * H).trace = C2D.det * Matrix.frobInner C2D⁻¹ H; rw [htr_frob]
  have hdetInv := hasFDerivAt_detInv_fin2 hCsymm hC
  have hinv : HasFDerivAt (Inv.inv : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin 2) (Fin 2) ℝ) C2D⁻¹ C2D⁻¹) C2D :=
    Matrix.hasFDerivAt_inv_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det C2D).mpr (isUnit_iff_ne_zero.mpr hC))
  have hpart1 :=
    (((((((htr.add hdetInv).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).sub
      (hasFDerivAt_id (𝕜 := ℝ) C2D)).const_smul c2).const_add
        (c1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).sub
      ((hdetInv.mul ((htr.const_mul c2).const_add c1)).smul hinv)).const_smul
      (2 : ℝ)).sub (((hdet.mul_const ε).mul_const ((ΔΦ / hbar) ^ 2)).smul hinv)
  refine hpart1.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (2 : ℝ) • (c2 • ((frobInnerCLM 1 H + -C2D.det⁻¹ * frobInnerCLM C2D⁻¹ H) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) - H) -
      ((C2D.det⁻¹ * (c1 + c2 * C2D.trace)) • -(C2D⁻¹ * H * C2D⁻¹) +
        (C2D.det⁻¹ * (c2 * frobInnerCLM 1 H) +
          (c1 + c2 * C2D.trace) * (-C2D.det⁻¹ * frobInnerCLM C2D⁻¹ H)) • C2D⁻¹)) -
      ((C2D.det * ε * (ΔΦ / hbar) ^ 2) • -(C2D⁻¹ * H * C2D⁻¹) +
        ((ΔΦ / hbar) ^ 2 * (ε * (C2D.det * frobInnerCLM C2D⁻¹ H))) • C2D⁻¹) =
    mooneyRivlinActiveTangentCLM c1 c2 ε ΔΦ hbar C2D H
  simp only [mooneyRivlinActiveTangentCLM_apply, frobInnerCLM_apply, frobInner_one_eq_trace]
  ext α β
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_activeInPlaneStress_mooneyRivlin (c1 c2 ε ΔΦ hbar : ℝ)
    {C2D : Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : C2D.IsSymm) (hCpos : 0 < C2D.det) :
    HasFDerivAt
      (fun M ↦ activeInPlaneStress
        (c1 • 1 + c2 • ((M.trace + (Real.sqrt M.det⁻¹) ^ 2) • 1 - M))
        (c1 + c2 * M.trace) ε ΔΦ hbar (Real.sqrt M.det⁻¹) M⁻¹)
      (mooneyRivlinActiveTangentCLM c1 c2 ε ΔΦ hbar C2D) C2D := by
  have hev : (fun M ↦ activeInPlaneStress
      (c1 • 1 + c2 • ((M.trace + (Real.sqrt M.det⁻¹) ^ 2) • 1 - M))
      (c1 + c2 * M.trace) ε ΔΦ hbar (Real.sqrt M.det⁻¹) M⁻¹) =ᶠ[𝓝 C2D]
      mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar := by
    have hopen : ∀ᶠ M in 𝓝 C2D, 0 < M.det :=
      (Matrix.differentiable_det C2D).continuousAt.eventually (isOpen_Ioi.mem_nhds hCpos)
    filter_upwards [hopen] with M hM
    exact (mooneyRivlinActiveInPlaneStress_eq_activeInPlaneStress c1 c2 ε ΔΦ hbar
      hM.ne' (Real.sq_sqrt (inv_nonneg.mpr hM.le))).symm
  exact (hasFDerivAt_mooneyRivlinActiveInPlaneStress c1 c2 ε ΔΦ hbar hCsymm
    hCpos.ne').congr_of_eventuallyEq hev

theorem two_smul_fderiv_activeInPlaneStress_mooneyRivlin (c1 c2 ε ΔΦ hbar : ℝ)
    {C2D H : Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : C2D.IsSymm) (hCpos : 0 < C2D.det)
    (hH : H.IsSymm) :
    let lam3 := Real.sqrt C2D.det⁻¹
    (2 : ℝ) • fderiv ℝ
        (fun M ↦ activeInPlaneStress
          (c1 • 1 + c2 • ((M.trace + (Real.sqrt M.det⁻¹) ^ 2) • 1 - M))
          (c1 + c2 * M.trace) ε ΔΦ hbar (Real.sqrt M.det⁻¹) M⁻¹) C2D H =
      Elasticity.applyMatrix
        (consistentReducedTangent (mooneyRivlinSecondDeriv2D c2) (c2 • 1)
          (c1 + c2 * C2D.trace) 0 ε ΔΦ hbar lam3 C2D⁻¹) H := by
  intro lam3
  rw [(hasFDerivAt_activeInPlaneStress_mooneyRivlin c1 c2 ε ΔΦ hbar hCsymm hCpos).fderiv,
    mooneyRivlinActiveTangentCLM_apply]
  have hlam2 : lam3 ^ 2 = C2D.det⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hCpos.le)
  have hlamNeg2 : lam3 ^ (-2 : ℤ) = C2D.det := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast, hlam2, inv_inv]
  have hCi : C2D⁻¹ 1 0 = C2D⁻¹ 0 1 := by
    have hsymm : (C2D⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hCsymm.eq]
    exact (hsymm.apply 1 0).symm
  have hHs : H 1 0 = H 0 1 := (hH.apply 1 0).symm
  ext α β
  simp only [Elasticity.applyMatrix_apply, consistentReducedTangent_apply,
    mooneyRivlinSecondDeriv2D_apply, planeStressPressure_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hlam2, hlamNeg2,
    Matrix.frobInner_fin_two, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  fin_cases α <;> fin_cases β <;>
    simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, hCi, hHs] <;> ring

theorem frobInner_two_smul_fderiv_activeInPlaneStress_mooneyRivlin (c1 c2 ε ΔΦ hbar : ℝ)
    {C2D H K : Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : C2D.IsSymm) (hCpos : 0 < C2D.det)
    (hH : H.IsSymm) :
    let lam3 := Real.sqrt C2D.det⁻¹
    let Chat := consistentReducedTangent (mooneyRivlinSecondDeriv2D c2) (c2 • 1)
      (c1 + c2 * C2D.trace) 0 ε ΔΦ hbar lam3 C2D⁻¹
    2 * Matrix.frobInner (fderiv ℝ
        (fun M ↦ activeInPlaneStress
          (c1 • 1 + c2 • ((M.trace + (Real.sqrt M.det⁻¹) ^ 2) • 1 - M))
          (c1 + c2 * M.trace) ε ΔΦ hbar (Real.sqrt M.det⁻¹) M⁻¹) C2D H) K =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2, Chat α β γ δ * H γ δ * K α β := by
  intro lam3 Chat; dsimp only [Chat, lam3]
  rw [← Matrix.frobInner_smul_left,
    two_smul_fderiv_activeInPlaneStress_mooneyRivlin c1 c2 ε ΔΦ hbar hCsymm hCpos hH,
    Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Elasticity.applyMatrix_apply, Finset.sum_mul, mul_assoc]

theorem neoHookean_fderiv_activeInPlaneStress_one_single_zero_zero :
    let H := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)
    ((2 : ℝ) • fderiv ℝ
      (fun M ↦ activeInPlaneStress
        ((1 : ℝ) • 1 + (0 : ℝ) • ((M.trace + (Real.sqrt M.det⁻¹) ^ 2) • 1 - M))
        ((1 : ℝ) + 0 * M.trace) 1 0 1 (Real.sqrt M.det⁻¹) M⁻¹) 1 H) 0 0 = 8 := by
  intro H
  have hH : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
    (two_smul_fderiv_activeInPlaneStress_mooneyRivlin 1 0 1 0 1 Matrix.isSymm_one
      (by simp : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).det) hH)
  simp only [Elasticity.applyMatrix_apply, consistentReducedTangent_apply,
    mooneyRivlinSecondDeriv2D_apply, planeStressPressure_apply, inv_one,
    Matrix.det_one, Real.sqrt_one, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, H, Matrix.single_apply, Fin.sum_univ_two] at h
  norm_num at h ⊢; exact h

end

end Papers.arxiv_2606_30674

end
