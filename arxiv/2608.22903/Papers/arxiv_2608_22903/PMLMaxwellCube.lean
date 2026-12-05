module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_22903.PMLMaxwell

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Open Unit Cube $(0, 1)^3$ Witnesses for PML Maxwell Variational Problem

This module provides non-trivial witnesses on the open unit cube $(0, 1)^3 \subset \mathbb{R}^3$
for the continuous PML Maxwell formulation defined in `Papers.arxiv_2608_22903.PMLMaxwell`:
non-Hermitianness of the active PML variational form (`exists_pmlWeakForm_im_ne_zero`),
high-frequency indefiniteness (`exists_pmlWeakForm_indefinite_unitCube`), and joint non-vacuity
of the strong and weak PML formulations (`exists_strong_and_weak_pml_solution_unitCube`).

## Main declarations

* `Papers.arxiv_2608_22903.unitCubeOpen`: the open unit cube $(0, 1)^3$.
* `Papers.arxiv_2608_22903.exists_pmlWeakForm_im_ne_zero`: active PML non-Hermitianness witness
  on $u \in H_0(\mathrm{curl}; (0, 1)^3)$ with $\mathrm{Im}\,a(u, u) \ne 0$.
* `Papers.arxiv_2608_22903.exists_pmlWeakForm_indefinite_unitCube`: high-frequency indefiniteness
  witness exhibiting $u_+, u_- \in H_0(\mathrm{curl}; (0, 1)^3)$ with opposite-sign real
  Rayleigh quotients.
* `Papers.arxiv_2608_22903.exists_strong_and_weak_pml_solution_unitCube`: smooth nonzero active
  PML solution satisfying both `SatisfiesStrongPMLMaxwell` and `IsWeakPMLSolution`.

## Source correspondence

Corresponds to `maxwell3g.tex` (`\label{sec:maxwell-discretization}`,
Subsections 2.2--2.3, `\label{eq:maxwell-pml-strong}` and `\label{eq:maxwell-pml-weak}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22903

open Matrix MeasureTheory
open scoped Matrix

/-- The open three-dimensional unit cube $(0, 1)^3 \subset \mathbb{R}^3$. -/
def unitCubeOpen : Set Electromagnetism.Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
lemma unitCubeOpen_def :
    unitCubeOpen = Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1 := rfl
@[simp, grind =] lemma mem_unitCubeOpen_iff {x : Electromagnetism.Vec3R} :
    x ∈ unitCubeOpen ↔ ∀ i : Fin 3, 0 < x i ∧ x i < 1 := by simp [unitCubeOpen]

private theorem mem_frontier_unitCubeOpen_coord_zero_or_one {x : Electromagnetism.Vec3R}
    (hx : x ∈ frontier unitCubeOpen) : ∃ i : Fin 3, x i = 0 ∨ x i = 1 := by
  have hopen : IsOpen unitCubeOpen := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hsub : closure unitCubeOpen ⊆ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 :=
    closure_minimal (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  rcases hx with ⟨hcl, hnotint⟩
  rw [hopen.interior_eq, mem_unitCubeOpen_iff] at hnotint
  push Not at hnotint
  rcases hnotint with ⟨i, hi⟩
  rcases hsub hcl i (Set.mem_univ i) with ⟨h0, h1⟩
  by_cases hx0 : x i = 0
  · exact ⟨i, Or.inl hx0⟩
  · exact ⟨i, Or.inr (le_antisymm h1 (hi (lt_of_le_of_ne h0 (Ne.symm hx0))))⟩

private theorem volume_unitCubeOpen : volume unitCubeOpen = 1 := by
  change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]; simp [Real.volume_Ioo]

private theorem integrableOn_unitCubeOpen_of_continuous {F : Electromagnetism.Vec3R → ℂ}
    (hF : Continuous F) : IntegrableOn F unitCubeOpen volume := by
  have hfin : IsFiniteMeasure (volume.restrict unitCubeOpen) := ⟨by simp [volume_unitCubeOpen]⟩
  have hK : IsCompact (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rcases hK.exists_bound_of_continuousOn hF.continuousOn with ⟨C, hC⟩
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet] with x hx
  exact hC x (Set.pi_mono (fun _ _ ↦ Set.Ioo_subset_Icc_self) hx)

private theorem memLp_unitCubeOpen_of_continuous
    {F : Electromagnetism.Vec3R → Electromagnetism.Vec3C} (hF : Continuous F) :
    MemLp F 2 (volume.restrict unitCubeOpen) := by
  have hfin : IsFiniteMeasure (volume.restrict unitCubeOpen) := ⟨by simp [volume_unitCubeOpen]⟩
  have hK : IsCompact (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rcases hK.exists_bound_of_continuousOn hF.continuousOn with ⟨C, hC⟩
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet] with x hx
  exact hC x (Set.pi_mono (fun _ _ ↦ Set.Ioo_subset_Icc_self) hx)

private theorem integral_unitCubeOpen_prod (g : Fin 3 → ℝ → ℂ) :
    ∫ x in unitCubeOpen, (∏ i : Fin 3, g i (x i)) =
      ∏ i : Fin 3, ∫ t in (0 : ℝ)..1, g i t := by
  change (∫ x, (∏ i : Fin 3, g i (x i))
    ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict unitCubeOpen) = _
  rw [unitCubeOpen_def, Measure.restrict_pi_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private theorem hasFDerivAt_prod3 {p₀ p₁ p₂ p₀' p₁' p₂' : ℝ → ℝ}
    (hp₀ : ∀ t, HasDerivAt p₀ (p₀' t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (p₁' t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₂' t) t) (x : Electromagnetism.Vec3R) :
    HasFDerivAt (fun y : Electromagnetism.Vec3R ↦ ((p₀ (y 0) * p₁ (y 1) * p₂ (y 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        ((p₁ (x 1) * p₂ (x 2) * p₀' (x 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
          (p₀ (x 0) * p₂ (x 2) * p₁' (x 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (p₀ (x 0) * p₁ (x 1) * p₂' (x 2)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)) x := by
  let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hd0 := (hp₀ (x 0)).comp_hasFDerivAt x (pr 0).hasFDerivAt
  have hd1 := (hp₁ (x 1)).comp_hasFDerivAt x (pr 1).hasFDerivAt
  have hd2 := (hp₂ (x 2)).comp_hasFDerivAt x (pr 2).hasFDerivAt
  refine Complex.ofRealCLM.hasFDerivAt.comp x ?_
  have hmul : HasFDerivAt (fun y : Electromagnetism.Vec3R ↦ p₀ (y 0) * p₁ (y 1) * p₂ (y 2))
      ((p₀ (x 0) * p₁ (x 1)) • (p₂' (x 2) • pr 2) +
        p₂ (x 2) • (p₀ (x 0) • (p₁' (x 1) • pr 1) + p₁ (x 1) • (p₀' (x 0) • pr 0))) x :=
    (hd0.mul hd1).mul hd2
  refine hmul.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, pr, smul_eq_mul]; ring

private def sepXField (p₀ p₁ p₂ : ℝ → ℝ) (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3C :=
  ![((p₀ (x 0) * p₁ (x 1) * p₂ (x 2) : ℝ) : ℂ), 0, 0]

private theorem curl3DC_sepXField {p₀ p₁ p₂ p₀' p₁' p₂' : ℝ → ℝ}
    (hp₀ : ∀ t, HasDerivAt p₀ (p₀' t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (p₁' t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₂' t) t) (x : Electromagnetism.Vec3R) :
    Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x =
      ![0,
        ((p₀ (x 0) * p₁ (x 1) * p₂' (x 2) : ℝ) : ℂ),
        (-(p₀ (x 0) * p₁' (x 1) * p₂ (x 2)) : ℝ)] := by
  have hfd := (hasFDerivAt_prod3 hp₀ hp₁ hp₂ x).fderiv
  have hc0 : (fun y ↦ sepXField p₀ p₁ p₂ y 0) =
      fun y : Electromagnetism.Vec3R ↦ ((p₀ (y 0) * p₁ (y 1) * p₂ (y 2) : ℝ) : ℂ) := rfl
  have hc1 : (fun y ↦ sepXField p₀ p₁ p₂ y 1) = fun _ ↦ (0 : ℂ) := rfl
  have hc2 : (fun y ↦ sepXField p₀ p₁ p₂ y 2) = fun _ ↦ (0 : ℂ) := rfl
  ext i; fin_cases i
  · simp [Electromagnetism.curl3DC_apply_zero, hc1, hc2]
  · simp only [Fin.mk_one, Electromagnetism.curl3DC_apply_one, hc0, hc2,
      Electromagnetism.partialDerivC_def, hfd, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Electromagnetism.stdBasisR_apply, Complex.ofRealCLM_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  · simp only [Fin.reduceFinMk, Electromagnetism.curl3DC_apply_two, hc0, hc1,
      Electromagnetism.partialDerivC_def, hfd, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Electromagnetism.stdBasisR_apply, Complex.ofRealCLM_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Complex.ofReal_neg]
    norm_num; ring

private theorem mem_h0CurlSubmodule_sepXField {p₀ p₁ p₂ p₀' p₁' p₂' : ℝ → ℝ}
    (hp₀ : ∀ t, HasDerivAt p₀ (p₀' t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (p₁' t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₂' t) t)
    (hp₁'c : Continuous p₁') (hp₂'c : Continuous p₂')
    (hb₀ : p₀ 0 = 0 ∧ p₀ 1 = 0) (hb₁ : p₁ 0 = 0 ∧ p₁ 1 = 0) (hb₂ : p₂ 0 = 0 ∧ p₂ 1 = 0)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    sepXField p₀ p₁ p₂ ∈ h0CurlSubmodule unitCubeOpen n := by
  have hc0 : Continuous p₀ := Differentiable.continuous fun t ↦ (hp₀ t).differentiableAt
  have hc1 : Continuous p₁ := Differentiable.continuous fun t ↦ (hp₁ t).differentiableAt
  have hc2 : Continuous p₂ := Differentiable.continuous fun t ↦ (hp₂ t).differentiableAt
  have hcont_u : Continuous (sepXField p₀ p₁ p₂) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Complex.continuous_ofReal.comp
        (((hc0.comp (continuous_apply 0)).mul (hc1.comp (continuous_apply 1))).mul
          (hc2.comp (continuous_apply 2)))
    · exact continuous_const
    · exact continuous_const
  have hcont_curl : Continuous (Electromagnetism.curl3DC (sepXField p₀ p₁ p₂)) := by
    rw [funext (curl3DC_sepXField hp₀ hp₁ hp₂)]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp
        (((hc0.comp (continuous_apply 0)).mul (hc1.comp (continuous_apply 1))).mul
          (hp₂'c.comp (continuous_apply 2)))
    · exact Complex.continuous_ofReal.comp
        ((((hc0.comp (continuous_apply 0)).mul (hp₁'c.comp (continuous_apply 1))).mul
          (hc2.comp (continuous_apply 2))).neg)
  have hdiff_u : ∀ x : Electromagnetism.Vec3R, DifferentiableAt ℝ (sepXField p₀ p₁ p₂) x :=
    fun x ↦ differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hasFDerivAt_prod3 hp₀ hp₁ hp₂ x).differentiableAt
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
  refine ⟨Filter.Eventually.of_forall hdiff_u,
    ⟨memLp_unitCubeOpen_of_continuous hcont_u, memLp_unitCubeOpen_of_continuous hcont_curl⟩,
    fun x hx ↦ ?_⟩
  rcases mem_frontier_unitCubeOpen_coord_zero_or_one hx with ⟨i, hi⟩
  have hzero_u : sepXField p₀ p₁ p₂ x = 0 := by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, sepXField, Matrix.cons_val_zero, Pi.zero_apply,
        Complex.ofReal_eq_zero]
      fin_cases i
      · rcases hi with h0 | h1
        · rw [show x 0 = 0 from h0, hb₀.1]; ring
        · rw [show x 0 = 1 from h1, hb₀.2]; ring
      · rcases hi with h0 | h1
        · rw [show x 1 = 0 from h0, hb₁.1]; ring
        · rw [show x 1 = 1 from h1, hb₁.2]; ring
      · rcases hi with h0 | h1
        · rw [show x 2 = 0 from h0, hb₂.1]; ring
        · rw [show x 2 = 1 from h1, hb₂.2]; ring
    · rfl
    · rfl
  simp [hzero_u]

private theorem pmlWeakForm_sepXField_const_pml {p₀ p₁ p₂ p₀' p₁' p₂' : ℝ → ℝ}
    (hp₀ : ∀ t, HasDerivAt p₀ (p₀' t) t)
    (hp₁ : ∀ t, HasDerivAt p₁ (p₁' t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₂' t) t)
    (hp₁'c : Continuous p₁') (hp₂'c : Continuous p₂')
    (ζc : Fin 3 → ℝ) (k₀ : ℝ) :
    let ζ : Fin 3 → ℝ → ℝ := fun j _ ↦ ζc j
    let s : Fin 3 → ℂ := fun j ↦ 1 + Complex.I * (ζc j : ℂ)
    let I₀ : ℂ := ((∫ t in (0 : ℝ)..1, p₀ t ^ 2 : ℝ) : ℂ)
    let I₁ : ℂ := ((∫ t in (0 : ℝ)..1, p₁ t ^ 2 : ℝ) : ℂ)
    let I₂ : ℂ := ((∫ t in (0 : ℝ)..1, p₂ t ^ 2 : ℝ) : ℂ)
    let D₁ : ℂ := ((∫ t in (0 : ℝ)..1, p₁' t ^ 2 : ℝ) : ℂ)
    let D₂ : ℂ := ((∫ t in (0 : ℝ)..1, p₂' t ^ 2 : ℝ) : ℂ)
    pmlWeakForm unitCubeOpen (fun _ ↦ 1) (fun _ ↦ 1) ζ k₀
      (sepXField p₀ p₁ p₂) (sepXField p₀ p₁ p₂) =
      (s 1 / (s 0 * s 2)) * (I₀ * I₁ * D₂) +
      (s 2 / (s 0 * s 1)) * (I₀ * D₁ * I₂) -
      (k₀ ^ 2 : ℂ) * ((s 1 * s 2 / s 0) * (I₀ * I₁ * I₂)) := by
  intro ζ s I₀ I₁ I₂ D₁ D₂
  have hc0 : Continuous p₀ := Differentiable.continuous fun t ↦ (hp₀ t).differentiableAt
  have hc1 : Continuous p₁ := Differentiable.continuous fun t ↦ (hp₁ t).differentiableAt
  have hc2 : Continuous p₂ := Differentiable.continuous fun t ↦ (hp₂ t).differentiableAt
  let g₁ : Fin 3 → ℝ → ℂ :=
    ![fun t ↦ ((p₀ t ^ 2 : ℝ) : ℂ), fun t ↦ ((p₁ t ^ 2 : ℝ) : ℂ),
      fun t ↦ ((p₂' t ^ 2 : ℝ) : ℂ)]
  let g₂ : Fin 3 → ℝ → ℂ :=
    ![fun t ↦ ((p₀ t ^ 2 : ℝ) : ℂ), fun t ↦ ((p₁' t ^ 2 : ℝ) : ℂ),
      fun t ↦ ((p₂ t ^ 2 : ℝ) : ℂ)]
  let gm : Fin 3 → ℝ → ℂ :=
    ![fun t ↦ ((p₀ t ^ 2 : ℝ) : ℂ), fun t ↦ ((p₁ t ^ 2 : ℝ) : ℂ),
      fun t ↦ ((p₂ t ^ 2 : ℝ) : ℂ)]
  have hcont_prod : ∀ (g : Fin 3 → ℝ → ℂ), (∀ i, Continuous (g i)) →
      Continuous (fun x : Electromagnetism.Vec3R ↦ ∏ i : Fin 3, g i (x i)) := fun g hg ↦ by
    rw [show (fun x : Electromagnetism.Vec3R ↦ ∏ i : Fin 3, g i (x i)) =
        fun x ↦ g 0 (x 0) * g 1 (x 1) * g 2 (x 2) from
      funext fun x ↦ by rw [Fin.prod_univ_three, mul_assoc]]
    exact (((hg 0).comp (continuous_apply 0)).mul ((hg 1).comp (continuous_apply 1))).mul
      ((hg 2).comp (continuous_apply 2))
  have hg1c : Continuous (fun x : Electromagnetism.Vec3R ↦ ∏ i : Fin 3, g₁ i (x i)) :=
    hcont_prod g₁ fun i ↦ by
      fin_cases i
      · exact Complex.continuous_ofReal.comp (hc0.pow 2)
      · exact Complex.continuous_ofReal.comp (hc1.pow 2)
      · exact Complex.continuous_ofReal.comp (hp₂'c.pow 2)
  have hg2c : Continuous (fun x : Electromagnetism.Vec3R ↦ ∏ i : Fin 3, g₂ i (x i)) :=
    hcont_prod g₂ fun i ↦ by
      fin_cases i
      · exact Complex.continuous_ofReal.comp (hc0.pow 2)
      · exact Complex.continuous_ofReal.comp (hp₁'c.pow 2)
      · exact Complex.continuous_ofReal.comp (hc2.pow 2)
  rw [pmlWeakForm_def, l2OmegaInner_def, l2OmegaInner_def]
  have hcurl_int :
      (∫ x in unitCubeOpen,
        physicsVecDot
          ((pmlPermeability (fun _ ↦ 1) ζ x)⁻¹ *ᵥ
            Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x)
          (Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x)) =
      (s 1 / (s 0 * s 2)) * (I₀ * I₁ * D₂) + (s 2 / (s 0 * s 1)) * (I₀ * D₁ * I₂) := by
    have hpt : ∀ x : Electromagnetism.Vec3R,
        physicsVecDot
          ((pmlPermeability (fun _ ↦ 1) ζ x)⁻¹ *ᵥ
            Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x)
          (Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x) =
        (s 1 / (s 0 * s 2)) * (∏ i : Fin 3, g₁ i (x i)) +
        (s 2 / (s 0 * s 1)) * (∏ i : Fin 3, g₂ i (x i)) := by
      intro x
      rw [pmlPermeability_inv, pmlTensor_inv, curl3DC_sepXField hp₀ hp₁ hp₂ x]
      simp only [g₁, g₂, Complex.ofReal_one, inv_one, one_smul, physicsVecDot_def,
        Matrix.mulVec_diagonal, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        pmlStretchFactor_def, ζ, s, Complex.star_def, Complex.ofReal_pow, Complex.ofReal_neg]
      have hc11 : (starRingEnd ℂ) (↑(p₀ (x 0) * p₁ (x 1) * p₂' (x 2))) =
          ↑(p₀ (x 0) * p₁ (x 1) * p₂' (x 2)) := Complex.conj_ofReal _
      have hc12 : (starRingEnd ℂ) (-↑(p₀ (x 0) * p₁' (x 1) * p₂ (x 2))) =
          -↑(p₀ (x 0) * p₁' (x 1) * p₂ (x 2)) := by
        rw [← Complex.ofReal_neg, Complex.conj_ofReal, Complex.ofReal_neg]
      rw [hc11, hc12]
      push_cast
      ring
    have heq_fn :
        (fun x : Electromagnetism.Vec3R ↦
          physicsVecDot
            ((pmlPermeability (fun _ ↦ 1) ζ x)⁻¹ *ᵥ
              Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x)
            (Electromagnetism.curl3DC (sepXField p₀ p₁ p₂) x)) =
        (fun x ↦ (s 1 / (s 0 * s 2)) * ∏ i : Fin 3, g₁ i (x i)) +
        (fun x ↦ (s 2 / (s 0 * s 1)) * ∏ i : Fin 3, g₂ i (x i)) := funext hpt
    rw [heq_fn]
    have hadd := integral_add
      (f := fun x ↦ (s 1 / (s 0 * s 2)) * ∏ i : Fin 3, g₁ i (x i))
      (g := fun x ↦ (s 2 / (s 0 * s 1)) * ∏ i : Fin 3, g₂ i (x i))
      (integrableOn_unitCubeOpen_of_continuous (continuous_const.mul hg1c))
      (integrableOn_unitCubeOpen_of_continuous (continuous_const.mul hg2c))
    erw [hadd]
    rw [integral_const_mul, integral_const_mul,
      integral_unitCubeOpen_prod g₁, integral_unitCubeOpen_prod g₂,
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [g₁, g₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, intervalIntegral.integral_ofReal, I₀, I₁, I₂, D₁, D₂,
      mul_assoc]
  have hmass_int :
      (∫ x in unitCubeOpen,
        physicsVecDot
          (pmlPermittivity (fun _ ↦ 1) ζ x *ᵥ sepXField p₀ p₁ p₂ x)
          (sepXField p₀ p₁ p₂ x)) =
      (s 1 * s 2 / s 0) * (I₀ * I₁ * I₂) := by
    have hpt : ∀ x : Electromagnetism.Vec3R,
        physicsVecDot
          (pmlPermittivity (fun _ ↦ 1) ζ x *ᵥ sepXField p₀ p₁ p₂ x)
          (sepXField p₀ p₁ p₂ x) =
        (s 1 * s 2 / s 0) * (∏ i : Fin 3, gm i (x i)) := by
      intro x
      rw [pmlPermittivity_def, pmlTensor_def]
      simp only [gm, sepXField, Complex.ofReal_one, one_smul, physicsVecDot_def,
        Matrix.mulVec_diagonal, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        pmlStretchFactor_def, ζ, s, Complex.star_def, Complex.ofReal_pow, Complex.ofReal_mul]
      have hc : (starRingEnd ℂ) (↑(p₀ (x 0)) * ↑(p₁ (x 1)) * ↑(p₂ (x 2))) =
          ↑(p₀ (x 0)) * ↑(p₁ (x 1)) * ↑(p₂ (x 2)) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.conj_ofReal]
      rw [hc]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_unitCubeOpen_prod gm, Fin.prod_univ_three]
    simp only [gm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, intervalIntegral.integral_ofReal, I₀, I₁, I₂, mul_assoc]
  rw [hcurl_int, hmass_int]

private def bubblePoly (t : ℝ) : ℝ := t - t ^ 2
private def bubblePolyDeriv (t : ℝ) : ℝ := 1 - 2 * t

private theorem hasDerivAt_bubblePoly (t : ℝ) : HasDerivAt bubblePoly (bubblePolyDeriv t) t := by
  have hd := (hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)
  exact hd.congr_deriv (by simp [bubblePolyDeriv])

private theorem integral_bubblePoly_sq : ∫ t in (0 : ℝ)..1, bubblePoly t ^ 2 = 1 / 30 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5) (bubblePoly t ^ 2) t := by
    intro t _
    have h := (((hasDerivAt_pow 3 t).div_const 3).fun_sub
      ((hasDerivAt_pow 4 t).div_const 2)).fun_add ((hasDerivAt_pow 5 t).div_const 5)
    exact h.congr_deriv (by simp only [bubblePoly]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub (continuous_pow 2)).pow 2).intervalIntegrable 0 1)]
  norm_num

private theorem integral_bubblePolyDeriv_sq :
    ∫ t in (0 : ℝ)..1, bubblePolyDeriv t ^ 2 = 1 / 3 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - 2 * s ^ 2 + 4 * s ^ 3 / 3) (bubblePolyDeriv t ^ 2) t := by
    intro t _
    have h := ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).const_mul 2)).fun_add
      (((hasDerivAt_pow 3 t).const_mul 4).div_const 3)
    exact h.congr_deriv (by simp only [bubblePolyDeriv]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1)]
  norm_num

private def highGradPoly (t : ℝ) : ℝ := t ^ 4 - t ^ 5
private def highGradPolyDeriv (t : ℝ) : ℝ := 4 * t ^ 3 - 5 * t ^ 4

private theorem hasDerivAt_highGradPoly (t : ℝ) :
    HasDerivAt highGradPoly (highGradPolyDeriv t) t := by
  have hd := (hasDerivAt_pow 4 t).fun_sub (hasDerivAt_pow 5 t)
  exact hd.congr_deriv (by simp [highGradPolyDeriv])

private theorem integral_highGradPoly_sq : ∫ t in (0 : ℝ)..1, highGradPoly t ^ 2 = 1 / 495 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 9 / 9 - s ^ 10 / 5 + s ^ 11 / 11) (highGradPoly t ^ 2) t := by
    intro t _
    have h := (((hasDerivAt_pow 9 t).div_const 9).fun_sub
      ((hasDerivAt_pow 10 t).div_const 5)).fun_add ((hasDerivAt_pow 11 t).div_const 11)
    exact h.congr_deriv (by simp only [highGradPoly]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_pow 4).sub (continuous_pow 5)).pow 2).intervalIntegrable 0 1)]
  norm_num

private theorem integral_highGradPolyDeriv_sq :
    ∫ t in (0 : ℝ)..1, highGradPolyDeriv t ^ 2 = 4 / 63 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ 16 * s ^ 7 / 7 - 5 * s ^ 8 + 25 * s ^ 9 / 9)
        (highGradPolyDeriv t ^ 2) t := by
    intro t _
    have h := ((((hasDerivAt_pow 7 t).const_mul 16).div_const 7).fun_sub
      ((hasDerivAt_pow 8 t).const_mul 5)).fun_add
      (((hasDerivAt_pow 9 t).const_mul 25).div_const 9)
    exact h.congr_deriv (by simp only [highGradPolyDeriv]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_const.mul (continuous_pow 3)).sub
      (continuous_const.mul (continuous_pow 4))).pow 2).intervalIntegrable 0 1)]
  norm_num

/-- Active PML non-Hermitianness witness on $(0, 1)^3$: in an active PML, there exists a field
$u \in H_0(\mathrm{curl}; (0, 1)^3)$ such that $\mathrm{Im}\,a(u, u) \ne 0$. -/
theorem exists_pmlWeakForm_im_ne_zero (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    ∃ (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ) (u : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      0 < k₀ ∧ u ∈ h0CurlSubmodule unitCubeOpen n ∧ MemH0Curl unitCubeOpen n u ∧
      (pmlWeakForm unitCubeOpen (fun _ ↦ 1) (fun _ ↦ 1) ζ k₀ u u).im ≠ 0 := by
  let ζc : Fin 3 → ℝ := ![1, 0, 0]
  let ζ : Fin 3 → ℝ → ℝ := fun j _ ↦ ζc j
  let u := sepXField bubblePoly bubblePoly bubblePoly
  have hbc : bubblePoly 0 = 0 ∧ bubblePoly 1 = 0 := by simp [bubblePoly]
  have hbc_cont : Continuous bubblePolyDeriv :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hu_mem : u ∈ h0CurlSubmodule unitCubeOpen n :=
    mem_h0CurlSubmodule_sepXField hasDerivAt_bubblePoly hasDerivAt_bubblePoly
      hasDerivAt_bubblePoly hbc_cont hbc_cont hbc hbc hbc n
  refine ⟨ζ, 1, u, one_pos, hu_mem, hu_mem.2, ?_⟩
  have hval := pmlWeakForm_sepXField_const_pml hasDerivAt_bubblePoly hasDerivAt_bubblePoly
    hasDerivAt_bubblePoly hbc_cont hbc_cont ζc 1
  simp only [ζc, integral_bubblePoly_sq, integral_bubblePolyDeriv_sq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hval
  have h1I : (1 : ℂ) / (1 + Complex.I) = (1 - Complex.I) / 2 := by
    have hne : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this
    rw [div_eq_iff hne]
    linear_combination (1 : ℂ) / 2 * Complex.I_sq
  have hval' : pmlWeakForm unitCubeOpen (fun _ ↦ 1) (fun _ ↦ 1) ζ 1 u u =
      (19 / 54000 : ℂ) * (1 - Complex.I) := by
    rw [hval]; push_cast; simp only [mul_zero, add_zero, mul_one, one_pow, h1I]; ring
  rw [hval']; norm_num

/-- High-frequency indefiniteness witness on $(0, 1)^3$: at high wavenumber $k_0 > 0$, there exist
two fields $u_+, u_- \in H_0(\mathrm{curl}; (0, 1)^3)$ with $\mathrm{Re}\,a(u_+, u_+) > 0$ and
$\mathrm{Re}\,a(u_-, u_-) < 0$. -/
theorem exists_pmlWeakForm_indefinite_unitCube
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    ∃ (k₀ : ℝ) (u_pos u_neg : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      0 < k₀ ∧
      u_pos ∈ h0CurlSubmodule unitCubeOpen n ∧ MemH0Curl unitCubeOpen n u_pos ∧
      u_neg ∈ h0CurlSubmodule unitCubeOpen n ∧ MemH0Curl unitCubeOpen n u_neg ∧
      0 < (pmlWeakForm unitCubeOpen (fun _ ↦ 1) (fun _ ↦ 1) 0 k₀ u_pos u_pos).re ∧
      (pmlWeakForm unitCubeOpen (fun _ ↦ 1) (fun _ ↦ 1) 0 k₀ u_neg u_neg).re < 0 := by
  let u_neg := sepXField bubblePoly bubblePoly bubblePoly
  let u_pos := sepXField bubblePoly highGradPoly bubblePoly
  have hbb : bubblePoly 0 = 0 ∧ bubblePoly 1 = 0 := by simp [bubblePoly]
  have hqb : highGradPoly 0 = 0 ∧ highGradPoly 1 = 0 := by simp [highGradPoly]
  have hbc_cont : Continuous bubblePolyDeriv :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hqc_cont : Continuous highGradPolyDeriv :=
    (continuous_const.mul (continuous_pow 3)).sub (continuous_const.mul (continuous_pow 4))
  have hneg_mem : u_neg ∈ h0CurlSubmodule unitCubeOpen n :=
    mem_h0CurlSubmodule_sepXField hasDerivAt_bubblePoly hasDerivAt_bubblePoly
      hasDerivAt_bubblePoly hbc_cont hbc_cont hbb hbb hbb n
  have hpos_mem : u_pos ∈ h0CurlSubmodule unitCubeOpen n :=
    mem_h0CurlSubmodule_sepXField hasDerivAt_bubblePoly hasDerivAt_highGradPoly
      hasDerivAt_bubblePoly hqc_cont hbc_cont hbb hqb hbb n
  refine ⟨5, u_pos, u_neg, by norm_num, hpos_mem, hpos_mem.2, hneg_mem, hneg_mem.2, ?_, ?_⟩
  · have hval := pmlWeakForm_sepXField_const_pml hasDerivAt_bubblePoly hasDerivAt_highGradPoly
      hasDerivAt_bubblePoly hqc_cont hbc_cont (fun _ ↦ 0) 5
    have hzero_ζ : (fun (_ : Fin 3) (_ : ℝ) ↦ (0 : ℝ)) = (0 : Fin 3 → ℝ → ℝ) := rfl
    rw [hzero_ζ] at hval
    simp only [integral_bubblePoly_sq, integral_bubblePolyDeriv_sq,
      integral_highGradPoly_sq, integral_highGradPolyDeriv_sq] at hval
    rw [hval]; norm_num
  · have hval := pmlWeakForm_sepXField_const_pml hasDerivAt_bubblePoly hasDerivAt_bubblePoly
      hasDerivAt_bubblePoly hbc_cont hbc_cont (fun _ ↦ 0) 5
    have hzero_ζ : (fun (_ : Fin 3) (_ : ℝ) ↦ (0 : ℝ)) = (0 : Fin 3 → ℝ → ℝ) := rfl
    rw [hzero_ζ] at hval
    simp only [integral_bubblePoly_sq, integral_bubblePolyDeriv_sq] at hval
    rw [hval]; norm_num

/-- Non-vacuity witness for both `SatisfiesStrongPMLMaxwell` and `IsWeakPMLSolution` on $(0, 1)^3$
with an active PML, positive wavenumber, and nonzero smooth electric field $E$ and source $f$. -/
theorem exists_strong_and_weak_pml_solution_unitCube
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    ∃ (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ) (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      0 < k₀ ∧ E ≠ 0 ∧ f ≠ 0 ∧
      SatisfiesStrongPMLMaxwell unitCubeOpen n k₀ (fun _ ↦ 1) (fun _ ↦ 1) ζ f E ∧
      IsWeakPMLSolution unitCubeOpen n (fun _ ↦ 1) (fun _ ↦ 1) ζ k₀ f E := by
  let ζ : Fin 3 → ℝ → ℝ := fun j _ ↦ if j = 0 then 1 else 0
  let bs : ℝ → ℝ := fun t ↦ bubblePoly t ^ 2
  let bs' : ℝ → ℝ := fun t ↦ 2 * bubblePoly t * bubblePolyDeriv t
  have hbs : ∀ t, HasDerivAt bs (bs' t) t := fun t ↦ by
    have hd := (hasDerivAt_bubblePoly t).fun_pow 2
    convert hd using 1; simp [bs']
  let ψ : Electromagnetism.Vec3R → ℂ := fun x ↦ ((bs (x 0) * bs (x 1) * bs (x 2) : ℝ) : ℂ)
  let E : Electromagnetism.Vec3R → Electromagnetism.Vec3C := Electromagnetism.grad3DC ψ
  let f : Electromagnetism.Vec3R → Electromagnetism.Vec3C := fun x ↦
    -(pmlPermittivity (fun _ ↦ 1) ζ x *ᵥ E x)
  have hcontDiff_bs : ContDiff ℝ ⊤ bs := (contDiff_id.sub (contDiff_id.pow 2)).pow 2
  have hcontDiff_ψ : ContDiff ℝ ⊤ ψ := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact ((hcontDiff_bs.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).mul
      (hcontDiff_bs.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))).mul
      (hcontDiff_bs.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))
  have hcurlE : ∀ x : Electromagnetism.Vec3R, Electromagnetism.curl3DC E x = 0 := fun x ↦
    Electromagnetism.curl3DC_grad3DC ((hcontDiff_ψ.of_le (by simp)).contDiffAt)
  have hE_explicit : ∀ x : Electromagnetism.Vec3R, E x =
      ![((bs' (x 0) * bs (x 1) * bs (x 2) : ℝ) : ℂ),
        ((bs (x 0) * bs' (x 1) * bs (x 2) : ℝ) : ℂ),
        ((bs (x 0) * bs (x 1) * bs' (x 2) : ℝ) : ℂ)] := by
    intro x
    have hfd := (hasFDerivAt_prod3 hbs hbs hbs x).fderiv
    ext i
    change fderiv ℝ ψ x (Electromagnetism.stdBasisR i) = _
    rw [hfd]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply, ContinuousLinearMap.proj_apply, Electromagnetism.stdBasisR_apply,
        Complex.ofRealCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;>
      norm_num <;>
      ring
  have hE_ne : E ![1 / 4, 1 / 2, 1 / 2] 0 ≠ 0 := by
    rw [hE_explicit]
    simp only [Matrix.cons_val_zero, bs, bs', bubblePoly, bubblePolyDeriv, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_ne_zero]
    norm_num
  have hE_nonzero : E ≠ 0 := fun h0 ↦ hE_ne (by simp [h0])
  have hf_nonzero : f ≠ 0 := fun hf0 ↦ by
    have hx := congr_fun (congr_fun hf0 ![1 / 4, 1 / 2, 1 / 2]) 0
    simp only [f, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, pmlPermittivity_def, pmlTensor_def,
      Complex.ofReal_one, one_smul, Matrix.mulVec_diagonal, Matrix.cons_val_zero] at hx
    rcases mul_eq_zero.mp hx with hdiag | hE0
    · exact div_ne_zero (mul_ne_zero (pmlStretchFactor_ne_zero _ _) (pmlStretchFactor_ne_zero _ _))
        (pmlStretchFactor_ne_zero _ _) hdiag
    · exact hE_ne hE0
  have hbs0 : bs 0 = 0 ∧ bs 1 = 0 ∧ bs' 0 = 0 ∧ bs' 1 = 0 := by simp [bs, bs', bubblePoly]
  have hbc : ∀ x ∈ frontier unitCubeOpen, Electromagnetism.tangentialTrace n E x = 0 := by
    intro x hx
    rcases mem_frontier_unitCubeOpen_coord_zero_or_one hx with ⟨i, hi⟩
    have hEx : E x = 0 := by
      rw [hE_explicit]
      ext j; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Pi.zero_apply, Complex.ofReal_eq_zero]
      · fin_cases i
        · rcases hi with h0 | h1
          · rw [show x 0 = 0 from h0, hbs0.2.2.1]; ring
          · rw [show x 0 = 1 from h1, hbs0.2.2.2]; ring
        · rcases hi with h0 | h1
          · rw [show x 1 = 0 from h0, hbs0.1]; ring
          · rw [show x 1 = 1 from h1, hbs0.2.1]; ring
        · rcases hi with h0 | h1
          · rw [show x 2 = 0 from h0, hbs0.1]; ring
          · rw [show x 2 = 1 from h1, hbs0.2.1]; ring
      · fin_cases i
        · rcases hi with h0 | h1
          · rw [show x 0 = 0 from h0, hbs0.1]; ring
          · rw [show x 0 = 1 from h1, hbs0.2.1]; ring
        · rcases hi with h0 | h1
          · rw [show x 1 = 0 from h0, hbs0.2.2.1]; ring
          · rw [show x 1 = 1 from h1, hbs0.2.2.2]; ring
        · rcases hi with h0 | h1
          · rw [show x 2 = 0 from h0, hbs0.1]; ring
          · rw [show x 2 = 1 from h1, hbs0.2.1]; ring
      · fin_cases i
        · rcases hi with h0 | h1
          · rw [show x 0 = 0 from h0, hbs0.1]; ring
          · rw [show x 0 = 1 from h1, hbs0.2.1]; ring
        · rcases hi with h0 | h1
          · rw [show x 1 = 0 from h0, hbs0.1]; ring
          · rw [show x 1 = 1 from h1, hbs0.2.1]; ring
        · rcases hi with h0 | h1
          · rw [show x 2 = 0 from h0, hbs0.2.2.1]; ring
          · rw [show x 2 = 1 from h1, hbs0.2.2.2]; ring
    simp [hEx]
  have hcontE : Continuous E := by
    have hc_bs : Continuous bs := Differentiable.continuous fun t ↦ (hbs t).differentiableAt
    have hc_bs' : Continuous bs' :=
      (continuous_const.mul (continuous_id.sub (continuous_pow 2))).mul
        (continuous_const.sub (continuous_const.mul continuous_id))
    rw [funext hE_explicit]
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact Complex.continuous_ofReal.comp
        (((hc_bs'.comp (continuous_apply 0)).mul (hc_bs.comp (continuous_apply 1))).mul
          (hc_bs.comp (continuous_apply 2)))
    · exact Complex.continuous_ofReal.comp
        (((hc_bs.comp (continuous_apply 0)).mul (hc_bs'.comp (continuous_apply 1))).mul
          (hc_bs.comp (continuous_apply 2)))
    · exact Complex.continuous_ofReal.comp
        (((hc_bs.comp (continuous_apply 0)).mul (hc_bs.comp (continuous_apply 1))).mul
          (hc_bs'.comp (continuous_apply 2)))
  have hMem : MemH0Curl unitCubeOpen n E :=
    ⟨⟨memLp_unitCubeOpen_of_continuous hcontE, by rw [funext hcurlE]; exact MemLp.zero⟩, hbc⟩
  refine ⟨ζ, 1, f, E, one_pos, hE_nonzero, hf_nonzero, ⟨?_, hbc⟩, ⟨hMem, ?_⟩⟩
  · intro x _
    have hfun0 :
        (fun y ↦ (pmlPermeability (fun _ ↦ 1) ζ y)⁻¹ *ᵥ Electromagnetism.curl3DC E y) = 0 := by
      ext y i; simp [hcurlE y]
    rw [hfun0, Electromagnetism.curl3DC_zero, zero_sub]; simp [f]
  · intro v _
    rw [pmlWeakForm_def]
    have hfun0 :
        (fun x ↦ (pmlPermeability (fun _ ↦ 1) ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC E x) = 0 := by
      ext x i; simp [hcurlE x]
    rw [hfun0, l2OmegaInner_zero_left, zero_sub, Complex.ofReal_one, one_pow, one_mul]
    have hneg : f = (-1 : ℂ) • fun x ↦ pmlPermittivity (fun _ ↦ 1) ζ x *ᵥ E x := by
      ext x i; simp [f]
    rw [hneg, l2OmegaInner_smul_left]; ring

end Papers.arxiv_2608_22903
