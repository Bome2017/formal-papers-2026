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

public import PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannLaplacian
public import Papers.arxiv_2606_28113.ManufacturedSolutions
public import Papers.arxiv_2606_28113.ModelWitnesses

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Initial Condition `\eqref{eq-m0-1}` and Grid Sampling (`arXiv:2606.28113` §5)

Formalization of the benchmark initial magnetization profile `\eqref{eq-m0-1}`
(`initialConditionM0`), its $C^\infty$ smoothness, closed-form spatial gradient norm, endpoint and
midpoint values, and cell-centered 1D and 3D grid sampling operators (`cellCenteredCoord`,
`sampleGrid1D`, `sampleGrid3D`) with discrete unit-sphere and positive-energy witnesses from
Section 5 of Yingxi Miao and Changjian Xie,
*Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics Simulations*
(`arXiv:2606.28113v1`).

## Main declarations

- **Benchmark initial condition `\eqref{eq-m0-1}`**:
  `Papers.arxiv_2606_28113.contDiff_initialConditionM0`,
  `Papers.arxiv_2606_28113.spatialGradNormSq_initialConditionM0`,
  `Papers.arxiv_2606_28113.initialConditionM0_values`.
- **Cell-centered 1D and 3D grid sampling & witnesses**:
  `Papers.arxiv_2606_28113.cellCenteredCoord`,
  `Papers.arxiv_2606_28113.cellCenteredCoord_pos`,
  `Papers.arxiv_2606_28113.cellCenteredCoord_lt_one`,
  `Papers.arxiv_2606_28113.cellCenteredCoord_mem_Icc`,
  `Papers.arxiv_2606_28113.sampleGrid1D`, `Papers.arxiv_2606_28113.sampleGrid3D`,
  `Papers.arxiv_2606_28113.vec3Norm_sampleGrid1D_initialConditionM0`,
  `Papers.arxiv_2606_28113.vec3Norm_sampleGrid3D_initialConditionM0`,
  `Papers.arxiv_2606_28113.sampleGrid1D_initialConditionM0_three_witness`,
  `Papers.arxiv_2606_28113.sampleGrid3D_initialConditionM0_two_witness`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`, Section 5
(, `\eqref{eq-m0-1}`, `lines 820–965`):
- Continuous initial profile `\eqref{eq-m0-1}`: `contDiff_initialConditionM0`,
  `spatialGradNormSq_initialConditionM0`, `initialConditionM0_values`.
- Cell-centered finite-difference grid sampling: `cellCenteredCoord`, `sampleGrid1D`,
  `sampleGrid3D`, `sampleGrid1D_initialConditionM0_three_witness`,
  `sampleGrid3D_initialConditionM0_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Smoothness, gradient norm, and values of `\eqref{eq-m0-1}` -/

section BenchmarkInitialCondition

private noncomputable def euclCoordCLM {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j

/-- Smoothness (`C^∞`) of the benchmark initial condition `initialConditionM0` in any positive
dimension `d ≥ 1` (covering 1D and 3D). -/
theorem contDiff_initialConditionM0 {d : ℕ} [NeZero d] :
    ContDiff ℝ ⊤ (initialConditionM0 (d := d)) := by
  have hfun : initialConditionM0 (d := d) = fun x : EuclideanSpace ℝ (Fin d) ↦
      ![Real.cos (Real.cos (Real.pi * x 0)) * Real.sin (1 / 100),
        Real.sin (Real.cos (Real.pi * x 0)) * Real.sin (1 / 100),
        Real.cos (1 / 100)] :=
    funext fun x ↦ (initialConditionM0_def x).trans (neumannCosWave_def _ x)
  rw [hfun, contDiff_pi]
  have hθ : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (Real.pi * x 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (euclCoordCLM (d := d) 0).contDiff)
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp hθ).mul contDiff_const
  · exact (Real.contDiff_sin.comp hθ).mul contDiff_const
  · exact contDiff_const

/-- Explicit squared spatial gradient norm of `initialConditionM0`:
`|∇ m₀(x)|² = (sin(0.01) π sin(π x₀))²`. -/
theorem spatialGradNormSq_initialConditionM0 {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradNormSq (initialConditionM0 (d := d)) x =
      (Real.sin (1 / 100) * Real.pi * Real.sin (Real.pi * x 0)) ^ 2 := by
  let θ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.cos (Real.pi * y 0)
  have hθ_diff : Differentiable ℝ θ :=
    Real.differentiable_cos.comp
      ((differentiable_const _).mul (euclCoordCLM (d := d) 0).differentiable)
  have hm : initialConditionM0 (d := d) = fun z ↦
      ![Real.cos (θ z) * Real.sin (1 / 100),
        Real.sin (θ z) * Real.sin (1 / 100),
        Real.cos (1 / 100)] :=
    funext fun z ↦ (initialConditionM0_def z).trans (neumannCosWave_def _ z)
  rw [hm, spatialGradNormSq_angleField hθ_diff (Real.sin (1 / 100)) (Real.cos (1 / 100)) x]
  have hD1 : ∀ i : Fin d,
      fderiv ℝ θ x (EuclideanSpace.single i 1) =
        if i = 0 then -Real.sin (Real.pi * x 0) * Real.pi else 0 := fun i ↦ by
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.pi * euclCoordCLM 0 y)
        (Real.pi • euclCoordCLM 0) x :=
      (euclCoordCLM 0).hasFDerivAt.const_mul Real.pi
    have hfd := (Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x harg
    change HasFDerivAt θ (-Real.sin (Real.pi * x 0) • Real.pi • euclCoordCLM 0) x at hfd
    rw [hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, euclCoordCLM, PiLp.proj_apply, PiLp.single_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  have hsum : (∑ i : Fin d, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) =
      (-Real.sin (Real.pi * x 0) * Real.pi) ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · simp [hD1 0]
    · intro i _ hi
      simp [hD1 i, hi]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [hsum]
  ring

/-- Endpoint (`x = 0`, `x = e₀`) and midpoint (`x = e₀ / 2`) values of `initialConditionM0`,
together with its closed-form gradient norm and strict positivity at `x = e₀ / 2`. -/
theorem initialConditionM0_values (d : ℕ) [NeZero d] :
    initialConditionM0 (0 : EuclideanSpace ℝ (Fin d)) =
        ![Real.cos 1 * Real.sin (1 / 100), Real.sin 1 * Real.sin (1 / 100), Real.cos (1 / 100)] ∧
      initialConditionM0 (EuclideanSpace.single (0 : Fin d) (1 / 2)) =
        ![Real.sin (1 / 100), 0, Real.cos (1 / 100)] ∧
      initialConditionM0 (EuclideanSpace.single (0 : Fin d) 1) =
        ![Real.cos 1 * Real.sin (1 / 100),
          -Real.sin 1 * Real.sin (1 / 100),
          Real.cos (1 / 100)] ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        spatialGradNormSq (initialConditionM0 (d := d)) x =
          (Real.sin (1 / 100) * Real.pi * Real.sin (Real.pi * x 0)) ^ 2) ∧
      0 < spatialGradNormSq (initialConditionM0 (d := d))
        (EuclideanSpace.single (0 : Fin d) (1 / 2)) := by
  refine ⟨?_, ?_, ?_, spatialGradNormSq_initialConditionM0, ?_⟩
  · rw [initialConditionM0_def, neumannCosWave_def]
    simp
  · rw [initialConditionM0_def, neumannCosWave_def]
    have harg : Real.pi * (EuclideanSpace.single (0 : Fin d) (1 / 2 : ℝ)) 0 = Real.pi / 2 := by
      simp
      ring
    rw [harg, Real.cos_pi_div_two]
    simp
  · rw [initialConditionM0_def, neumannCosWave_def]
    simp [Real.cos_pi, Real.sin_neg]
  · rw [spatialGradNormSq_initialConditionM0]
    simp only [PiLp.single_apply, ↓reduceIte]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    have hsin : 0 < Real.sin (1 / 100) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    exact sq_pos_of_pos (mul_pos hsin Real.pi_pos)

end BenchmarkInitialCondition

/-! ### 2. Discrete cell-centered grid sampling and 1D/3D benchmark witnesses -/

section CellCenteredSampling

/-- Cell-centered coordinate `((i + 1/2) / N) ∈ (0, 1)` on the unit interval `[0, 1]`. -/
noncomputable def cellCenteredCoord (N : ℕ) (i : Fin N) : ℝ :=
  ((i.1 : ℝ) + 1 / 2) / (N : ℝ)

theorem cellCenteredCoord_def (N : ℕ) (i : Fin N) :
    cellCenteredCoord N i = ((i.1 : ℝ) + 1 / 2) / (N : ℝ) :=
  rfl

/-- Every cell-centered coordinate on `Fin N` is strictly positive. -/
theorem cellCenteredCoord_pos (N : ℕ) (i : Fin N) : 0 < cellCenteredCoord N i := by
  rw [cellCenteredCoord_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  positivity

/-- Every cell-centered coordinate on `Fin N` is strictly less than `1`. -/
theorem cellCenteredCoord_lt_one (N : ℕ) (i : Fin N) : cellCenteredCoord N i < 1 := by
  rw [cellCenteredCoord_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
  rw [div_lt_one hN]
  linarith

/-- Every cell-centered coordinate on `Fin N` lies in `[0, 1]`. -/
theorem cellCenteredCoord_mem_Icc (N : ℕ) (i : Fin N) :
    cellCenteredCoord N i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cellCenteredCoord_pos N i).le, (cellCenteredCoord_lt_one N i).le⟩

/-- Cell-centered 1D grid sampling of `m : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ` on `Fin N`. -/
noncomputable def sampleGrid1D (N : ℕ)
    (m : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ) : Fin 3 → Fin N → ℝ :=
  fun c i ↦ m (WithLp.toLp 2 (fun _ : Fin 1 ↦ cellCenteredCoord N i)) c

theorem sampleGrid1D_def (N : ℕ) (m : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ) :
    sampleGrid1D N m =
      fun c i ↦ m (WithLp.toLp 2 (fun _ : Fin 1 ↦ cellCenteredCoord N i)) c :=
  rfl

@[simp, grind =]
theorem sampleGrid1D_apply (N : ℕ) (m : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
    (c : Fin 3) (i : Fin N) :
    sampleGrid1D N m c i = m (WithLp.toLp 2 (fun _ : Fin 1 ↦ cellCenteredCoord N i)) c :=
  rfl

/-- Cell-centered 3D grid sampling of `m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ` on
`Fin Nx × Fin Ny × Fin Nz`. -/
noncomputable def sampleGrid3D (Nx Ny Nz : ℕ)
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    Fin 3 → Fin Nx × Fin Ny × Fin Nz → ℝ :=
  fun c p ↦ m (WithLp.toLp 2
    ![cellCenteredCoord Nx p.1, cellCenteredCoord Ny p.2.1, cellCenteredCoord Nz p.2.2]) c

theorem sampleGrid3D_def (Nx Ny Nz : ℕ) (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    sampleGrid3D Nx Ny Nz m =
      fun c p ↦ m (WithLp.toLp 2
        ![cellCenteredCoord Nx p.1, cellCenteredCoord Ny p.2.1, cellCenteredCoord Nz p.2.2]) c :=
  rfl

@[simp, grind =]
theorem sampleGrid3D_apply (Nx Ny Nz : ℕ) (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
    (c : Fin 3) (p : Fin Nx × Fin Ny × Fin Nz) :
    sampleGrid3D Nx Ny Nz m c p = m (WithLp.toLp 2
      ![cellCenteredCoord Nx p.1, cellCenteredCoord Ny p.2.1, cellCenteredCoord Nz p.2.2]) c :=
  rfl

/-- Unit-sphere norm preservation for 1D cell-centered sampling of `initialConditionM0`. -/
theorem vec3Norm_sampleGrid1D_initialConditionM0 (N : ℕ) (i : Fin N) :
    vec3Norm (fun c ↦ sampleGrid1D N initialConditionM0 c i) = 1 := by
  simp only [sampleGrid1D_apply]
  exact vec3Norm_initialConditionM0 _

/-- Unit-sphere norm preservation for 3D cell-centered sampling of `initialConditionM0`. -/
theorem vec3Norm_sampleGrid3D_initialConditionM0 (Nx Ny Nz : ℕ)
    (p : Fin Nx × Fin Ny × Fin Nz) :
    vec3Norm (fun c ↦ sampleGrid3D Nx Ny Nz initialConditionM0 c p) = 1 := by
  simp only [sampleGrid3D_apply]
  exact vec3Norm_initialConditionM0 _

/-- **Concrete 1D `Fin 3` benchmark witness** (`N = 3`, `h = 1/2`): the cell-centered sample of
`initialConditionM0` is unit-norm at every node, spatially non-constant (`m_h 1 0 > 0 = m_h 1 1`),
and has strictly positive 1D discrete exchange energy
`∑ j : Fin 3, dotProduct (m_h j) (Matrix.neumannLaplacian1DScaled 3 (1/2) *ᵥ m_h j) > 0`. -/
theorem sampleGrid1D_initialConditionM0_three_witness :
    let m_h := sampleGrid1D 3 initialConditionM0
    (∀ i : Fin 3, vec3Norm (fun c ↦ m_h c i) = 1) ∧
      (¬ ∃ v : Fin 3 → ℝ, ∀ i : Fin 3, (fun c ↦ m_h c i) = v) ∧
      0 < ∑ j : Fin 3, dotProduct (m_h j) (Matrix.neumannLaplacian1DScaled 3 (1 / 2) *ᵥ m_h j) := by
  intro m_h
  have hm10_pos : 0 < m_h 1 0 := by
    simp only [m_h, sampleGrid1D_apply, initialConditionM0_def, neumannCosWave_def,
      cellCenteredCoord_def, Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have harg : Real.pi * ((1 / 2 : ℝ) / 3) = Real.pi / 6 := by ring
    rw [harg]
    have hcos_pos : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lt : Real.cos (Real.pi / 6) < Real.pi :=
      lt_of_le_of_lt (Real.cos_le_one _) (by linarith [Real.two_le_pi])
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hcos_pos hcos_lt)
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi]))
  have hm11_zero : m_h 1 1 = 0 := by
    simp only [m_h, sampleGrid1D_apply, initialConditionM0_def, neumannCosWave_def,
      cellCenteredCoord_def, Fin.val_one, Nat.cast_one, Nat.cast_ofNat,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have harg : Real.pi * ((1 + 1 / 2 : ℝ) / 3) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, Real.sin_zero, zero_mul]
  refine ⟨fun i ↦ vec3Norm_sampleGrid1D_initialConditionM0 3 i, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 := congr_fun (hv 0) 1
    have h1 := congr_fun (hv 1) 1
    linarith
  · have hterm_nn : ∀ j : Fin 3,
        0 ≤ dotProduct (m_h j) (Matrix.neumannLaplacian1DScaled 3 (1 / 2) *ᵥ m_h j) := fun j ↦ by
      rw [Matrix.dotProduct_neumannLaplacian1DScaled_mulVec]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1_pos : 0 < dotProduct (m_h 1)
        (Matrix.neumannLaplacian1DScaled 3 (1 / 2) *ᵥ m_h 1) := by
      rw [Matrix.dotProduct_neumannLaplacian1DScaled_mulVec]
      have hsingle : 0 < (m_h 1 ⟨0 + 1, by omega⟩ - m_h 1 ⟨0, by omega⟩) ^ 2 := by
        change 0 < (m_h 1 1 - m_h 1 0) ^ 2
        rw [hm11_zero, zero_sub, neg_sq]
        exact sq_pos_of_pos hm10_pos
      have hsum_pos : 0 < ∑ i : Fin (3 - 1),
          (m_h 1 ⟨i.1 + 1, by omega⟩ - m_h 1 ⟨i.1, by omega⟩) ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ _, hsingle⟩
      exact mul_pos (by positivity) hsum_pos
    rw [Fin.sum_univ_three]
    linarith [hterm_nn 0, hterm_nn 2]

/-- **Concrete 3D `Fin 2 × Fin 2 × Fin 2` benchmark witness** (`h = 1/2`): the cell-centered
sample of `initialConditionM0` is unit-norm at all 8 nodes, spatially non-constant along the
`x`-direction (`m_h 1 (0, 0, 0) > 0 > m_h 1 (1, 0, 0)`), and has strictly positive 3D discrete
exchange energy. -/
theorem sampleGrid3D_initialConditionM0_two_witness :
    let m_h := sampleGrid3D 2 2 2 initialConditionM0
    (∀ p : Fin 2 × Fin 2 × Fin 2, vec3Norm (fun c ↦ m_h c p) = 1) ∧
      (¬ ∃ v : Fin 3 → ℝ, ∀ p : Fin 2 × Fin 2 × Fin 2, (fun c ↦ m_h c p) = v) ∧
      0 < ∑ c : Fin 3,
        dotProduct (m_h c) (Matrix.neumannLaplacian3D 2 2 2 (1 / 2) (1 / 2) (1 / 2) *ᵥ m_h c) := by
  intro m_h
  have hm0_pos : 0 < m_h 1 (0, 0, 0) := by
    simp only [m_h, sampleGrid3D_apply, initialConditionM0_def, neumannCosWave_def,
      cellCenteredCoord_def, Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have harg : Real.pi * ((1 / 2 : ℝ) / 2) = Real.pi / 4 := by ring
    rw [harg]
    have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lt : Real.cos (Real.pi / 4) < Real.pi :=
      lt_of_le_of_lt (Real.cos_le_one _) (by linarith [Real.two_le_pi])
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hcos_pos hcos_lt)
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi]))
  have hm1_neg : m_h 1 (1, 0, 0) = -m_h 1 (0, 0, 0) := by
    simp only [m_h, sampleGrid3D_apply, initialConditionM0_def, neumannCosWave_def,
      cellCenteredCoord_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_add, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]
    have harg1 : Real.pi * ((1 + 1 / 2 : ℝ) / 2) = Real.pi - Real.pi / 4 := by ring
    have harg0 : Real.pi * ((1 / 2 : ℝ) / 2) = Real.pi / 4 := by ring
    rw [harg1, harg0, Real.cos_pi_sub, Real.sin_neg]
    ring
  refine ⟨fun p ↦ vec3Norm_sampleGrid3D_initialConditionM0 2 2 2 p, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 := congr_fun (hv (0, 0, 0)) 1
    have h1 := congr_fun (hv (1, 0, 0)) 1
    linarith
  · have hterm_nn : ∀ c : Fin 3,
        0 ≤ dotProduct (m_h c)
          (Matrix.neumannLaplacian3D 2 2 2 (1 / 2) (1 / 2) (1 / 2) *ᵥ m_h c) := fun c ↦ by
      rw [Matrix.dotProduct_neumannLaplacian3D_mulVec]
      positivity
    have h1_pos : 0 < dotProduct (m_h 1)
        (Matrix.neumannLaplacian3D 2 2 2 (1 / 2) (1 / 2) (1 / 2) *ᵥ m_h 1) := by
      rw [Matrix.dotProduct_neumannLaplacian3D_mulVec]
      have hx_term : 0 < (1 / (1 / 2 : ℝ) ^ 2) *
          ∑ p : Fin 1 × Fin 2 × Fin 2, (Matrix.neumannDiffX3D 2 2 2 *ᵥ m_h 1) p ^ 2 := by
        have hsingle : 0 < (Matrix.neumannDiffX3D 2 2 2 *ᵥ m_h 1) (0, 0, 0) ^ 2 := by
          rw [Matrix.neumannDiffX3D_mulVec]
          change 0 < (m_h 1 (1, 0, 0) - m_h 1 (0, 0, 0)) ^ 2
          rw [hm1_neg]
          have hne : -m_h 1 (0, 0, 0) - m_h 1 (0, 0, 0) ≠ 0 := by linarith
          exact sq_pos_of_ne_zero hne
        have hsum_pos : 0 < ∑ p : Fin 1 × Fin 2 × Fin 2,
            (Matrix.neumannDiffX3D 2 2 2 *ᵥ m_h 1) p ^ 2 :=
          Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨(0, 0, 0), Finset.mem_univ _, hsingle⟩
        exact mul_pos (by positivity) hsum_pos
      have hy_nn : 0 ≤ (1 / (1 / 2 : ℝ) ^ 2) *
          ∑ p : Fin 2 × Fin 1 × Fin 2, (Matrix.neumannDiffY3D 2 2 2 *ᵥ m_h 1) p ^ 2 := by
        positivity
      have hz_nn : 0 ≤ (1 / (1 / 2 : ℝ) ^ 2) *
          ∑ p : Fin 2 × Fin 2 × Fin 1, (Matrix.neumannDiffZ3D 2 2 2 *ᵥ m_h 1) p ^ 2 := by
        positivity
      linarith
    rw [Fin.sum_univ_three]
    linarith [hterm_nn 0, hterm_nn 2]

end CellCenteredSampling

end Papers.arxiv_2606_28113
