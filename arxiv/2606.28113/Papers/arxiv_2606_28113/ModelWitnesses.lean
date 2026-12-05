module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_28113.EnergyDissipation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Intended-Domain LLG Witnesses and Boundary Counterexamples (`arXiv:2606.28113` §2, §5)

Concrete smooth unit-sphere trajectories (`precessionField`, `dampedPrecessionField`),
strict energy-dissipation witnesses for `variationalFreeEnergy`, homogeneous Neumann cosine
initial conditions (`neumannCosWave`, `neumannCosProfile`, `initialConditionM0` from
`\eqref{eq-m0-1}`), and negative boundary-condition counterexamples (`badLinearOnIcc`) for
Yingxi Miao and Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method
for Micromagnetics Simulations* (`arXiv:2606.28113v1`).

## Main declarations

- **Precession & damped switching LLG solutions**:
  `Papers.arxiv_2606_28113.precessionField`,
  `Papers.arxiv_2606_28113.vec3Norm_precessionField`,
  `Papers.arxiv_2606_28113.hasUnitCubeNeumannBC_precessionField`,
  `Papers.arxiv_2606_28113.isLLGSolution_precessionField`,
  `Papers.arxiv_2606_28113.dampedPrecessionField`,
  `Papers.arxiv_2606_28113.dampedPrecession1D`,
  `Papers.arxiv_2606_28113.vec3Norm_dampedPrecessionField`,
  `Papers.arxiv_2606_28113.hasUnitCubeNeumannBC_dampedPrecessionField`,
  `Papers.arxiv_2606_28113.isLLGSolution_dampedPrecessionField`,
  `Papers.arxiv_2606_28113.dampedPrecession_variationalFreeEnergy_hasDerivAt`,
  `Papers.arxiv_2606_28113.dampedPrecession_variationalFreeEnergy_deriv_neg`,
  `Papers.arxiv_2606_28113.dampedPrecession_variationalFreeEnergy_antitone`,
  `Papers.arxiv_2606_28113.dampedPrecession_variationalFreeEnergy_strictAnti`.
- **Spatially non-constant Neumann profiles & `\eqref{eq-m0-1}`**:
  `Papers.arxiv_2606_28113.neumannCosWave`, `Papers.arxiv_2606_28113.neumannCosProfile`,
  `Papers.arxiv_2606_28113.initialConditionM0`,
  `Papers.arxiv_2606_28113.vec3Norm_neumannCosWave`,
  `Papers.arxiv_2606_28113.vec3Norm_neumannCosProfile`,
  `Papers.arxiv_2606_28113.vec3Norm_initialConditionM0`,
  `Papers.arxiv_2606_28113.hasUnitCubeNeumannBC_neumannCosWave`,
  `Papers.arxiv_2606_28113.hasUnitCubeNeumannBC_neumannCosProfile`,
  `Papers.arxiv_2606_28113.hasUnitCubeNeumannBC_initialConditionM0`.
- **Negative Neumann boundary-condition witness**:
  `Papers.arxiv_2606_28113.badLinearOnIcc`,
  `Papers.arxiv_2606_28113.not_hasUnitCubeNeumannBC_badLinearOnIcc`,
  `Papers.arxiv_2606_28113.not_hasHomogeneousNeumannBC_badLinearOnIcc`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`:
- Section 2 (, `\eqref{c1-large}`, `\eqref{boundary-large}`): non-vacuity
  witnesses for unit-sphere precession, damped switching energy decay, and boundary falsification.
- Sections 3.1–3.2 & Section 5.2 (`\eqref{eq-m0-1}`, `lines 423, 532, 943–945`):
  `initialConditionM0`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Exact precession and damped LLG switching trajectories -/

section PrecessionWitnesses

/-- Uniform-in-space unit-sphere precession trajectory `![cos t, sin t, 0]` around `e₃`. -/
noncomputable def precessionField {d : ℕ} (t : ℝ) (_ : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ![Real.cos t, Real.sin t, 0]

theorem precessionField_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    precessionField t x = ![Real.cos t, Real.sin t, 0] := rfl

/-- `precessionField` takes values on the unit sphere `|m| = 1`. -/
theorem vec3Norm_precessionField {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vec3Norm (precessionField t x) = 1 := by
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [precessionField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.cos_sq_add_sin_sq t]

/-- `precessionField` satisfies homogeneous Neumann boundary conditions on `[0, 1]^d`. -/
theorem hasUnitCubeNeumannBC_precessionField {d : ℕ} (t : ℝ) :
    HasUnitCubeNeumannBC (precessionField (d := d) t) := by
  rw [hasUnitCubeNeumannBC_iff]
  intro x _ i _
  rw [show precessionField (d := d) t = fun _ ↦ ![Real.cos t, Real.sin t, 0] from rfl]
  exact ⟨differentiableAt_const _, by simp [fderiv_const_apply]⟩

/-- `precessionField` is an unforced LLG solution (`α = 0`, `Q = 0`, `h_s = 0`, `h_e = ![0, 0, 1]`)
and is genuinely non-constant in time. -/
theorem isLLGSolution_precessionField (d : ℕ) (ε : ℝ) :
    IsLLGSolution Set.univ Set.univ 0
        (fun t ↦ effectiveField ε 0 0 (fun _ ↦ ![0, 0, 1]) (precessionField t))
        (precessionField (d := d)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), precessionField 0 x ≠ precessionField Real.pi x := by
  rw [isLLGSolution_iff]
  refine ⟨fun t _ x _ ↦ ?_, fun x h ↦ ?_⟩
  · have hlap : spatialLaplacian (precessionField (d := d) t) x = 0 := spatialLaplacian_const _ x
    have heff : effectiveField ε 0 0 (fun _ ↦ ![0, 0, 1]) (precessionField t) x = ![0, 0, 1] := by
      rw [effectiveField_def, hlap, smul_zero]; simp
    have hrhs : -(precessionField t x ⨯₃ ![0, 0, 1]) -
        (0 : ℝ) • (precessionField t x ⨯₃ (precessionField t x ⨯₃ ![0, 0, 1])) =
        ![-Real.sin t, Real.cos t, 0] := by
      simp only [zero_smul, sub_zero, precessionField, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ext i; fin_cases i <;> simp
    rw [heff, llgRhs_def, hrhs, hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [precessionField] using Real.hasDerivAt_cos t
    · simpa [precessionField] using Real.hasDerivAt_sin t
    · simpa [precessionField] using hasDerivAt_const t (0 : ℝ)
  · have h0 := congr_fun h 0; simp [precessionField] at h0; linarith

/-- Damped Landau–Lifshitz–Gilbert switching trajectory
`![cos t / cosh (α t), sin t / cosh (α t), tanh (α t)]`. -/
noncomputable def dampedPrecessionField {d : ℕ} (α t : ℝ)
    (_ : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ![Real.cos t / Real.cosh (α * t), Real.sin t / Real.cosh (α * t), Real.tanh (α * t)]

theorem dampedPrecessionField_def {d : ℕ} (α t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dampedPrecessionField α t x =
      ![Real.cos t / Real.cosh (α * t), Real.sin t / Real.cosh (α * t), Real.tanh (α * t)] := rfl

/-- 1D counterpart of `dampedPrecessionField`. -/
noncomputable def dampedPrecession1D (α t _ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos t / Real.cosh (α * t), Real.sin t / Real.cosh (α * t), Real.tanh (α * t)]

theorem dampedPrecession1D_def (α t x : ℝ) :
    dampedPrecession1D α t x =
      ![Real.cos t / Real.cosh (α * t), Real.sin t / Real.cosh (α * t), Real.tanh (α * t)] := rfl

/-- `dampedPrecessionField` lies on the unit sphere `|m| = 1`. -/
theorem vec3Norm_dampedPrecessionField {d : ℕ} (α t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vec3Norm (dampedPrecessionField α t x) = 1 := by
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [dampedPrecessionField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (α * t) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp; linear_combination Real.cos_sq_add_sin_sq t - Real.cosh_sq_sub_sinh_sq (α * t)

/-- `dampedPrecessionField` satisfies homogeneous Neumann boundary conditions on `[0, 1]^d`. -/
theorem hasUnitCubeNeumannBC_dampedPrecessionField {d : ℕ} (α t : ℝ) :
    HasUnitCubeNeumannBC (dampedPrecessionField (d := d) α t) := by
  rw [hasUnitCubeNeumannBC_iff]
  intro x _ i _
  rw [show dampedPrecessionField (d := d) α t = fun _ ↦ ![Real.cos t / Real.cosh (α * t),
    Real.sin t / Real.cosh (α * t), Real.tanh (α * t)] from rfl]
  exact ⟨differentiableAt_const _, by simp [fderiv_const_apply]⟩

private lemma hasDerivAt_tanh_mul (α t : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (α * s))
      (((Real.cosh (α * t) * α) * Real.cosh (α * t) -
        Real.sinh (α * t) * (Real.sinh (α * t) * α)) / Real.cosh (α * t) ^ 2) t := by
  have hc : Real.cosh (α * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hdiv := ((Real.hasDerivAt_sinh (α * t)).comp t hlin).div
    ((Real.hasDerivAt_cosh (α * t)).comp t hlin) hc
  have hfn : (Real.sinh ∘ HMul.hMul α) / (Real.cosh ∘ HMul.hMul α) =
      fun s ↦ Real.tanh (α * s) := funext fun s ↦ (Real.tanh_eq_sinh_div_cosh (α * s)).symm
  rwa [hfn] at hdiv

private lemma hasDerivAt_dampedPrecession_coords (α t : ℝ) :
    HasDerivAt (fun s ↦ dampedPrecession1D α s 0)
      (llgRhs α (dampedPrecession1D α t 0) ![0, 0, 1]) t := by
  have hc : Real.cosh (α * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hcosh := (Real.hasDerivAt_cosh (α * t)).comp t hlin
  have hrhs : llgRhs α (dampedPrecession1D α t 0) ![0, 0, 1] =
      ![(-Real.sin t * Real.cosh (α * t) - Real.cos t * (Real.sinh (α * t) * α)) /
          Real.cosh (α * t) ^ 2,
        (Real.cos t * Real.cosh (α * t) - Real.sin t * (Real.sinh (α * t) * α)) /
          Real.cosh (α * t) ^ 2,
        ((Real.cosh (α * t) * α) * Real.cosh (α * t) -
          Real.sinh (α * t) * (Real.sinh (α * t) * α)) / Real.cosh (α * t) ^ 2] := by
    simp only [llgRhs_def, dampedPrecession1D, cross_apply, Real.tanh_eq_sinh_div_cosh]
    ext i; fin_cases i <;> dsimp
    · field_simp; ring
    · field_simp; ring
    · field_simp
      linear_combination α * Real.cos_sq_add_sin_sq t - α * Real.cosh_sq_sub_sinh_sq (α * t)
  rw [hrhs, hasDerivAt_pi]; intro i; fin_cases i
  · exact (Real.hasDerivAt_cos t).div hcosh hc
  · exact (Real.hasDerivAt_sin t).div hcosh hc
  · exact hasDerivAt_tanh_mul α t

/-- `dampedPrecessionField` satisfies the damped LLG equation with `h_e = ![0, 0, 1]`. -/
theorem isLLGSolution_dampedPrecessionField (d : ℕ) (ε α : ℝ) :
    IsLLGSolution Set.univ Set.univ α
      (fun t ↦ effectiveField ε 0 0 (fun _ ↦ ![0, 0, 1]) (dampedPrecessionField α t))
      (dampedPrecessionField (d := d) α) := by
  rw [isLLGSolution_iff]
  intro t _ x _
  have hlap : spatialLaplacian (dampedPrecessionField (d := d) α t) x = 0 :=
    spatialLaplacian_const _ x
  have heff : effectiveField ε 0 0 (fun _ ↦ ![0, 0, 1]) (dampedPrecessionField α t) x =
      ![0, 0, 1] := by
    rw [effectiveField_def, hlap, smul_zero]; simp
  rw [heff]; exact hasDerivAt_dampedPrecession_coords α t

/-- Exact time derivative of the variational free energy along `dampedPrecession1D`:
`-α * cosh (α t₀)⁻²`. -/
theorem dampedPrecession_variationalFreeEnergy_hasDerivAt (ε α t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ variationalFreeEnergy (unitCube 1) ε 0 0
        (lift1D (fun _ ↦ ![0, 0, 1])) (lift1D (dampedPrecession1D α t)))
      (-α * (Real.cosh (α * t₀))⁻¹ ^ 2) t₀ := by
  have heq : (fun t ↦ variationalFreeEnergy (unitCube 1) ε 0 0
      (lift1D (fun _ ↦ ![0, 0, 1])) (lift1D (dampedPrecession1D α t))) =
      fun t ↦ -Real.tanh (α * t) := by
    ext t; rw [← lift1D_zero, variationalFreeEnergy_unitCube_one_eq]
    have hd : deriv (dampedPrecession1D α t) = fun _ ↦ 0 := by
      ext x i
      rw [show dampedPrecession1D α t = fun _ ↦ ![Real.cos t / Real.cosh (α * t),
        Real.sin t / Real.cosh (α * t), Real.tanh (α * t)] from rfl, deriv_const']
    have hdot : ∀ x : ℝ, (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ dampedPrecession1D α t x =
        Real.tanh (α * t) := fun _ ↦ by
      simp [dampedPrecession1D, dotProduct, Fin.sum_univ_three]
    simp [variationalFreeEnergy1D_def, hd, hdot]
  rw [heq]
  have hc : Real.cosh (α * t₀) ≠ 0 := (Real.cosh_pos _).ne'
  have hval : -(((Real.cosh (α * t₀) * α) * Real.cosh (α * t₀) -
      Real.sinh (α * t₀) * (Real.sinh (α * t₀) * α)) / Real.cosh (α * t₀) ^ 2) =
      -α * (Real.cosh (α * t₀))⁻¹ ^ 2 := by
    field_simp; linear_combination -α * Real.cosh_sq_sub_sinh_sq (α * t₀)
  exact hval ▸ (hasDerivAt_tanh_mul α t₀).neg

/-- Strict negativity of the variational free-energy derivative along `dampedPrecession1D`
when `0 < α`. -/
theorem dampedPrecession_variationalFreeEnergy_deriv_neg (ε : ℝ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) :
    deriv (fun t ↦ variationalFreeEnergy (unitCube 1) ε 0 0
      (lift1D (fun _ ↦ ![0, 0, 1])) (lift1D (dampedPrecession1D α t))) t₀ < 0 := by
  rw [(dampedPrecession_variationalFreeEnergy_hasDerivAt ε α t₀).deriv]
  have hc : 0 < (Real.cosh (α * t₀))⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  nlinarith

/-- Non-vacuity instantiation of `variationalFreeEnergy_unitCube_one_antitoneOn` on
`dampedPrecession1D`: for `0 ≤ α`, the 1D variational free energy is non-increasing on `ℝ`. -/
theorem dampedPrecession_variationalFreeEnergy_antitone (ε : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    AntitoneOn (fun t ↦ variationalFreeEnergy (unitCube 1) ε 0 0
      (lift1D (fun _ ↦ ![0, 0, 1])) (lift1D (dampedPrecession1D α t))) Set.univ := by
  have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cosh (α * p.1)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)
  have hs : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sinh (α * p.1)) :=
    Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)
  have hm : ContDiffOn ℝ 2 (Function.uncurry (dampedPrecession1D α)) (Set.univ ×ˢ Set.univ) := by
    rw [contDiffOn_pi]; intro i; fin_cases i <;> dsimp [Function.uncurry, dampedPrecession1D]
    · exact ((Real.contDiff_cos.comp contDiff_fst).div hc fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
    · exact ((Real.contDiff_sin.comp contDiff_fst).div hc fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
    · simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (hs.div hc fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  refine variationalFreeEnergy_unitCube_one_antitoneOn isOpen_univ convex_univ isOpen_univ
    (Set.subset_univ _) hα continuousOn_const hm
    (fun t _ ↦ hasUnitCubeNeumannBC_dampedPrecessionField α t) ?_
  rw [isLLGSolution_iff]
  intro t ht x _
  exact (isLLGSolution_iff _ _ _ _ _).mp
    (isLLGSolution_dampedPrecessionField 1 ε α) t ht x trivial

/-- Strictly decreasing variational free energy along `dampedPrecession1D` when `0 < α`. -/
theorem dampedPrecession_variationalFreeEnergy_strictAnti (ε : ℝ) {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun t ↦ variationalFreeEnergy (unitCube 1) ε 0 0
      (lift1D (fun _ ↦ ![0, 0, 1])) (lift1D (dampedPrecession1D α t))) Set.univ := by
  refine strictAntiOn_of_deriv_neg convex_univ ?_ fun t _ ↦ ?_
  · exact (fun t _ ↦
      (dampedPrecession_variationalFreeEnergy_hasDerivAt ε α t).continuousAt.continuousWithinAt)
  · exact dampedPrecession_variationalFreeEnergy_deriv_neg ε hα t

end PrecessionWitnesses

/-! ### 2. Homogeneous Neumann cosine profiles and negative BC witness -/

section NeumannProfiles

/-- Family of spatially non-constant unit-sphere Neumann cosine profiles
`![cos (cos (π x₀)) sin φ, sin (cos (π x₀)) sin φ, cos φ]`. -/
noncomputable def neumannCosWave {d : ℕ} [NeZero d] (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ![Real.cos (Real.cos (Real.pi * x 0)) * Real.sin φ,
    Real.sin (Real.cos (Real.pi * x 0)) * Real.sin φ, Real.cos φ]

theorem neumannCosWave_def {d : ℕ} [NeZero d] (φ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neumannCosWave φ x = ![Real.cos (Real.cos (Real.pi * x 0)) * Real.sin φ,
      Real.sin (Real.cos (Real.pi * x 0)) * Real.sin φ, Real.cos φ] := rfl

/-- Spatially non-constant equatorial Neumann profile
`![cos (cos (π x₀)), sin (cos (π x₀)), 0]`. -/
noncomputable def neumannCosProfile {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → ℝ :=
  ![Real.cos (Real.cos (Real.pi * x 0)), Real.sin (Real.cos (Real.pi * x 0)), 0]

theorem neumannCosProfile_def {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    neumannCosProfile x =
      ![Real.cos (Real.cos (Real.pi * x 0)), Real.sin (Real.cos (Real.pi * x 0)), 0] := rfl

/-- Smooth spatially varying unit-sphere initial magnetization
`![cos (cos (π x₀)) sin (0.01), sin (cos (π x₀)) sin (0.01), cos (0.01)]`. -/
noncomputable def initialConditionM0 {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → ℝ :=
  neumannCosWave (1 / 100) x

theorem initialConditionM0_def {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    initialConditionM0 x = neumannCosWave (1 / 100) x := rfl

/-- `neumannCosWave φ` has unit Euclidean norm everywhere. -/
theorem vec3Norm_neumannCosWave {d : ℕ} [NeZero d] (φ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vec3Norm (neumannCosWave φ x) = 1 := by
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [neumannCosWave, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.cos_sq_add_sin_sq (Real.cos (Real.pi * x 0))
  have h2 := Real.cos_sq_add_sin_sq φ
  nlinarith [sq_nonneg (Real.sin φ)]

/-- `neumannCosProfile` has unit Euclidean norm everywhere. -/
theorem vec3Norm_neumannCosProfile {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    vec3Norm (neumannCosProfile x) = 1 := by
  have heq : neumannCosProfile x = neumannCosWave (Real.pi / 2) x := by
    simp [neumannCosProfile, neumannCosWave]
  rw [heq, vec3Norm_neumannCosWave]

/-- `initialConditionM0` has unit Euclidean norm everywhere. -/
theorem vec3Norm_initialConditionM0 {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    vec3Norm (initialConditionM0 x) = 1 :=
  vec3Norm_neumannCosWave (1 / 100) x

private noncomputable def euclCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

/-- `neumannCosWave φ` satisfies `HasUnitCubeNeumannBC`, and is spatially non-constant whenever
`Real.sin φ ≠ 0`. -/
theorem hasUnitCubeNeumannBC_neumannCosWave {d : ℕ} [NeZero d] (φ : ℝ) :
    HasUnitCubeNeumannBC (neumannCosWave (d := d) φ) ∧
      (Real.sin φ ≠ 0 → neumannCosWave (d := d) φ 0 ≠
        neumannCosWave (d := d) φ (EuclideanSpace.single (0 : Fin d) 1)) := by
  rw [hasUnitCubeNeumannBC_iff]
  refine ⟨fun x _ i hi ↦ ?_, fun hsin_phi h ↦ ?_⟩
  · let θ : EuclideanSpace ℝ (Fin d) → ℝ := Real.cos ∘ fun y ↦ Real.pi * euclCoordCLM 0 y
    have hθ : HasFDerivAt θ
        ((-Real.sin (Real.pi * euclCoordCLM 0 x)) • (Real.pi • euclCoordCLM 0)) x :=
      (Real.hasDerivAt_cos (Real.pi * euclCoordCLM 0 x)).comp_hasFDerivAt x
        ((euclCoordCLM 0).hasFDerivAt.const_mul Real.pi)
    have hm_fd : HasFDerivAt (neumannCosWave (d := d) φ)
        (ContinuousLinearMap.pi ![
          (Real.sin φ * (-Real.sin (θ x))) •
            ((-Real.sin (Real.pi * x 0)) • (Real.pi • euclCoordCLM 0)),
          (Real.sin φ * Real.cos (θ x)) •
            ((-Real.sin (Real.pi * x 0)) • (Real.pi • euclCoordCLM 0)),
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)]) x := by
      rw [hasFDerivAt_pi]; intro j; fin_cases j <;> dsimp
      · have hc := ((Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hθ).mul_const (Real.sin φ)
        rwa [smul_smul] at hc
      · have hs := ((Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hθ).mul_const (Real.sin φ)
        rwa [smul_smul] at hs
      · exact hasFDerivAt_const (Real.cos φ) x
    refine ⟨hm_fd.differentiableAt, ?_⟩
    rw [hm_fd.fderiv]
    by_cases hi0 : i = 0
    · subst hi0
      have hsin : Real.sin (Real.pi * x 0) = 0 := by rcases hi with hx | hx <;> simp [hx]
      ext j; fin_cases j <;> simp [hsin]
    · ext j; fin_cases j <;> simp [euclCoordCLM, hi0]
  · have h1 := congr_fun h 1
    simp only [neumannCosWave, PiLp.zero_apply, mul_zero, Real.cos_zero, PiLp.single_apply,
      ↓reduceIte, mul_one, Real.cos_pi, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    rw [Real.sin_neg, neg_mul] at h1
    rcases mul_eq_zero.mp (show Real.sin 1 * Real.sin φ = 0 by linarith) with hs | hs
    · exact hsin.ne' hs
    · exact hsin_phi hs

/-- `neumannCosProfile` satisfies `HasUnitCubeNeumannBC` and is spatially non-constant. -/
theorem hasUnitCubeNeumannBC_neumannCosProfile {d : ℕ} [NeZero d] :
    HasUnitCubeNeumannBC (neumannCosProfile (d := d)) ∧
      neumannCosProfile (0 : EuclideanSpace ℝ (Fin d)) ≠
        neumannCosProfile (EuclideanSpace.single (0 : Fin d) 1) := by
  have heq : (neumannCosProfile (d := d)) = neumannCosWave (Real.pi / 2) := by
    ext x j; fin_cases j <;> simp [neumannCosProfile, neumannCosWave]
  rw [heq]
  have h := hasUnitCubeNeumannBC_neumannCosWave (d := d) (Real.pi / 2)
  exact ⟨h.1, h.2 (by simp)⟩

/-- `initialConditionM0` satisfies `HasUnitCubeNeumannBC` and is spatially non-constant. -/
theorem hasUnitCubeNeumannBC_initialConditionM0 {d : ℕ} [NeZero d] :
    HasUnitCubeNeumannBC (initialConditionM0 (d := d)) ∧
      initialConditionM0 (0 : EuclideanSpace ℝ (Fin d)) ≠
        initialConditionM0 (EuclideanSpace.single (0 : Fin d) 1) :=
  have h := hasUnitCubeNeumannBC_neumannCosWave (d := d) (1 / 100)
  ⟨h.1, h.2 (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne'⟩

/-- Affine ramp field `x ↦ ![x, 0, 0]` violating homogeneous Neumann boundary conditions on
`[0, 1]`. -/
def badLinearOnIcc (x : ℝ) : Fin 3 → ℝ := ![x, 0, 0]

theorem badLinearOnIcc_def (x : ℝ) : badLinearOnIcc x = ![x, 0, 0] := rfl

private lemma deriv_badLinearOnIcc (x : ℝ) : deriv badLinearOnIcc x = ![1, 0, 0] := by
  have hd : HasDerivAt badLinearOnIcc ![1, 0, 0] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [badLinearOnIcc]
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x (0 : ℝ)
    · exact hasDerivAt_const x (0 : ℝ)
  exact hd.deriv

/-- Negative boundary witness: `lift1D badLinearOnIcc` violates `HasUnitCubeNeumannBC`. -/
theorem not_hasUnitCubeNeumannBC_badLinearOnIcc :
    ¬ HasUnitCubeNeumannBC (lift1D badLinearOnIcc) := by
  rw [hasUnitCubeNeumannBC_lift1D_iff]
  rintro ⟨_, _, h0, _⟩
  rw [deriv_badLinearOnIcc] at h0
  have c0 := congrFun h0 0
  simp at c0

/-- Negative boundary witness: `lift1D badLinearOnIcc` violates `HasHomogeneousNeumannBC` on
`unitCube 1`. -/
theorem not_hasHomogeneousNeumannBC_badLinearOnIcc :
    ¬ HasHomogeneousNeumannBC (unitCube 1)
      (fun x ↦ if x 0 = 0 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1)
      (lift1D badLinearOnIcc) := by
  rw [hasHomogeneousNeumannBC_unitCube_one_iff]
  rintro ⟨_, _, h0, _⟩
  rw [deriv_badLinearOnIcc] at h0
  have c0 := congrFun h0 0
  simp at c0

end NeumannProfiles

end Papers.arxiv_2606_28113
