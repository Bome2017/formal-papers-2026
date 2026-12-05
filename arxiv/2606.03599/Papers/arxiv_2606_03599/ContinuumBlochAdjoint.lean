module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_03599.ContinuumElasticity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Elastic Operators, Bloch-Periodic Adjoint, and First/Second-Order Equivalence

Continuous divergence (`B`) and strain (`B^H`) operators with their Bloch-periodic `L²` adjoint
relation on the primitive unit cell, equivalence between the first-order velocity-stress block
eigenvalue system and the second-order linear elastic eigenvalue problem, and an unconditional 3D
anisotropic plane-wave non-vacuity witness.

## Main declarations

- `Papers.arxiv_2606_03599.tensorDiv`, `Papers.arxiv_2606_03599.contDivOp`,
  `Papers.arxiv_2606_03599.contStrainOp`,
  `Papers.arxiv_2606_03599.contDivOp_eq_neg_I_smul_tensorDiv`,
  `Papers.arxiv_2606_03599.contStrainOp_eq_neg_I_smul_voigtStrain`,
  `Papers.arxiv_2606_03599.blochPeriodic_contDivOp_adjoint_integral`.
- `Papers.arxiv_2606_03599.FirstOrderBlockEigenpair`,
  `Papers.arxiv_2606_03599.SecondOrderLEEP`,
  `Papers.arxiv_2606_03599.firstOrderBlock_iff_secondOrderLEEP`,
  `Papers.arxiv_2606_03599.exists_firstOrderBlock_iff_secondOrderLEEP`,
  `Papers.arxiv_2606_03599.exists_blochPeriodic_firstOrderBlock_iff_secondOrderLEEP`,
  `Papers.arxiv_2606_03599.momentum_of_displacement_velocity`,
  `Papers.arxiv_2606_03599.contElasticWave_nonvacuity`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 2 and Appendix A.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex MeasureTheory

private lemma contDiff_mulVec (A_lat : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦ A_lat *ᵥ y) := by
  let f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ⟨A_lat.mulVecLin, continuous_pi fun i ↦ by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)⟩
  exact (show (fun y ↦ A_lat *ᵥ y) = f from
    funext fun y ↦ (Matrix.mulVecLin_apply A_lat y).symm) ▸ f.contDiff

/-! ### 3. Continuous Divergence and Strain Operators and Bloch-Periodic Adjoint -/

section ContinuousElasticOperators

/-- Cartesian tensor divergence `(∇ · τ)(x)` of a Voigt stress field `τ`. -/
noncomputable def tensorDiv (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i ↦ ∑ j : Fin 3, partialDeriv (fun y ↦ voigtToTensor (τ y) i j) x j
lemma tensorDiv_def (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) :
    tensorDiv τ x = fun i ↦ ∑ j : Fin 3, partialDeriv (fun y ↦ voigtToTensor (τ y) i j) x j := by
  rfl
@[simp] lemma tensorDiv_apply (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) (i : Fin 3) :
    tensorDiv τ x i = ∑ j : Fin 3, partialDeriv (fun y ↦ voigtToTensor (τ y) i j) x j := by rfl

/-- Continuous divergence-type differential operator `B τ x` built from `voigtDivMatrix`. -/
noncomputable def contDivOp (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun u ↦ ∑ w : Fin 6,
    voigtDivMatrix (fun m ↦ (-Complex.I) • partialDeriv (fun y ↦ τ y w) x m) u w
lemma contDivOp_def (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) :
    contDivOp τ x = fun u ↦ ∑ w : Fin 6,
      voigtDivMatrix (fun m ↦ (-Complex.I) • partialDeriv (fun y ↦ τ y w) x m) u w := by rfl
@[simp] lemma contDivOp_apply (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) (u : Fin 3) :
    contDivOp τ x u = ∑ w : Fin 6,
      voigtDivMatrix (fun m ↦ (-Complex.I) • partialDeriv (fun y ↦ τ y w) x m) u w := by rfl

/-- Continuous formal-adjoint strain operator `B^H v x = (-I) • ε̃(v)(x)`. -/
noncomputable def contStrainOp (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) : Fin 6 → ℂ :=
  (-Complex.I) • voigtStrainField v x
lemma contStrainOp_def (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) :
    contStrainOp v x = (-Complex.I) • voigtStrainField v x := by rfl

/-- Componentwise identification `B τ x = (-I) • (∇ · τ)(x)`. -/
theorem contDivOp_eq_neg_I_smul_tensorDiv (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) :
    contDivOp τ x = (-Complex.I) • tensorDiv τ x := by
  ext u; fin_cases u <;>
    simp [contDivOp_apply, tensorDiv_apply, voigtDivMatrix_apply, voigtDivEntry_def,
      voigtToTensor_def, Fin.sum_univ_three, Fin.sum_univ_six] <;> ring

/-- Identification of `contStrainOp v x` with `(-I) • voigtStrainVec (cauchyStrain v x)`. -/
theorem contStrainOp_eq_neg_I_smul_voigtStrain (v : (Fin 3 → ℝ) → (Fin 3 → ℂ))
    (x : Fin 3 → ℝ) :
    contStrainOp v x = (-Complex.I) • voigtStrainVec (cauchyStrain v x) := by
  rw [contStrainOp_def, voigtStrainField_def]

private lemma contStrainOp_apply_eq_sum_voigtDiv (v : (Fin 3 → ℝ) → (Fin 3 → ℂ))
    (x : Fin 3 → ℝ) (w : Fin 6) :
    contStrainOp v x w = ∑ u : Fin 3,
      voigtDivMatrix (fun m ↦ (-Complex.I) • partialDeriv (fun y ↦ v y u) x m) u w := by
  rw [contStrainOp_def, voigtStrainField_def, voigtStrainVec_def]
  fin_cases w <;>
    simp [cauchyStrain_def, Fin.sum_univ_three, voigtDivMatrix_apply, voigtDivEntry_def] <;> ring

/-- Complex scalar homogeneity of `contDivOp`. -/
lemma contDivOp_const_smul (c : ℂ) (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) (x : Fin 3 → ℝ) :
    contDivOp (fun y ↦ c • τ y) x = c • contDivOp τ x := by
  ext u; fin_cases u <;>
    simp [contDivOp_apply, voigtDivEntry_def, Fin.sum_univ_six, partialDeriv_const_mul] <;> ring

/-- Complex scalar homogeneity of `voigtStrainField`. -/
lemma voigtStrainField_const_smul (c : ℂ) (u : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) :
    voigtStrainField (fun y ↦ c • u y) x = c • voigtStrainField u x := by
  ext w; simp only [voigtStrainField_def, voigtStrainVec_def, Pi.smul_apply, smul_eq_mul]
  fin_cases w <;> simp [cauchyStrain_def, partialDeriv_const_mul] <;> ring

/-- Complex scalar homogeneity of `contStrainOp`. -/
lemma contStrainOp_const_smul (c : ℂ) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) :
    contStrainOp (fun y ↦ c • v y) x = c • contStrainOp v x := by
  rw [contStrainOp_def, voigtStrainField_const_smul, smul_comm, ← contStrainOp_def]

private lemma contDiff_partialDeriv {f : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (s : Fin 3) :
    Continuous (fun r ↦ partialDeriv f r s) := by
  simp_rw [partialDeriv_def]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single s 1)).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma bloch_line_hasDerivAt {f : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (r₀ : Fin 3 → ℝ) (s : Fin 3) (t : ℝ) :
    HasDerivAt (fun τ ↦ f (r₀ + τ • Pi.single s (1 : ℝ)))
      (partialDeriv f (r₀ + t • Pi.single s 1) s) t := by
  rw [partialDeriv_def]
  exact ((hf.differentiable one_ne_zero).differentiableAt).hasFDerivAt.comp_hasDerivAt t (by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single s (1 : ℝ))).const_add r₀)

private lemma bloch_reduced_ibp (φ : Fin 3 → ℝ) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (s : Fin 3)
    (hf_bloch : ∀ r, f (r + Pi.single s 1) = Complex.exp (Complex.I * φ s) * f r)
    (hg_bloch : ∀ r, g (r + Pi.single s 1) = Complex.exp (Complex.I * φ s) * g r) :
    ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), star (partialDeriv f r s) * g r =
      - ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), star (f r) * partialDeriv g r s := by
  let cube : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  let cube2 : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) s
  have hpre : cube = e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ cube2) := by
    ext r; simp only [cube, cube2, e, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun hr ↦ ⟨hr s, fun j ↦ hr (s.succAbove j)⟩, fun ⟨hrs, hry⟩ i ↦ ?_⟩
    rcases eq_or_ne i s with rfl | his
    · exact hrs
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq his; exact hry j
  have hsymm_line : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      e.symm (t, y) = e.symm (0, y) + t • Pi.single s (1 : ℝ) := fun y t ↦ by
    ext i; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rcases eq_or_ne i s with rfl | his
    · simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq his; simp [Fin.insertNth_apply_succAbove]
  have hcont₁ : Continuous (fun r ↦ star (partialDeriv f r s) * g r) :=
    (continuous_star.comp (contDiff_partialDeriv hf s)).mul hg.continuous
  have hcont₂ : Continuous (fun r ↦ star (f r) * partialDeriv g r s) :=
    (continuous_star.comp hf.continuous).mul (contDiff_partialDeriv hg s)
  have hint_prod : ∀ (F : (Fin 3 → ℝ) → ℂ), Continuous F →
      ∫ r in cube, F r = ∫ y in cube2, ∫ t in Set.Icc (0 : ℝ) 1, F (e.symm (t, y)) := by
    intro F hF
    conv_lhs => rw [show F = fun r ↦ F (e.symm (e r)) from funext fun r ↦ by simp]
    rw [hpre, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ)
      s).setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ F (e.symm p))
      (Set.Icc (0 : ℝ) 1 ×ˢ cube2)]
    have hsymm_cont : Continuous e.symm := continuous_pi fun i ↦ by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      rcases eq_or_ne i s with rfl | his
      · simpa only [Fin.insertNth_apply_same] using continuous_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq his
        simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply j).comp continuous_snd
    have hcomp_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ F (e.symm p))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict cube2)) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hF.comp hsymm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    have hrestrict : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict cube2) =
        (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict (Set.Icc (0 : ℝ) 1 ×ˢ cube2) :=
      MeasureTheory.Measure.prod_restrict (Set.Icc (0 : ℝ) 1) cube2
    change ∫ p, F (e.symm p) ∂((volume : Measure (ℝ × (Fin 2 → ℝ))).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ cube2)) = _
    rw [← hrestrict]; exact MeasureTheory.integral_prod_symm (fun p ↦ F (e.symm p)) hcomp_int
  rw [hint_prod _ hcont₁, hint_prod _ hcont₂, ← integral_neg]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
  let r₀ : Fin 3 → ℝ := e.symm (0, y)
  let f₁ : ℝ → ℂ := fun t ↦ f (r₀ + t • Pi.single s 1)
  let g₁ : ℝ → ℂ := fun t ↦ g (r₀ + t • Pi.single s 1)
  have hderiv : ∀ t, HasDerivAt (fun τ ↦ star (f₁ τ) * g₁ τ)
      (star (partialDeriv f (e.symm (t, y)) s) * g (e.symm (t, y)) +
        star (f (e.symm (t, y))) * partialDeriv g (e.symm (t, y)) s) t := fun t ↦ by
    have hprod := ((bloch_line_hasDerivAt hf r₀ s t).star).mul (bloch_line_hasDerivAt hg r₀ s t)
    change HasDerivAt (fun τ ↦ star (f₁ τ) * g₁ τ) _ t at hprod
    rwa [← hsymm_line y t] at hprod
  have hline_cont : Continuous (fun t : ℝ ↦ e.symm (t, y)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).congr fun t ↦
      (hsymm_line y t).symm
  have hi1 : IntervalIntegrable
      (fun t ↦ star (partialDeriv f (e.symm (t, y)) s) * g (e.symm (t, y))) volume 0 1 :=
    (hcont₁.comp hline_cont).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun t ↦ star (f (e.symm (t, y))) * partialDeriv g (e.symm (t, y)) s) volume 0 1 :=
    (hcont₂.comp hline_cont).intervalIntegrable 0 1
  have hcongr_deriv : ∀ t, deriv (fun τ ↦ star (f₁ τ) * g₁ τ) t =
      star (partialDeriv f (e.symm (t, y)) s) * g (e.symm (t, y)) +
        star (f (e.symm (t, y))) * partialDeriv g (e.symm (t, y)) s := fun t ↦ (hderiv t).deriv
  have hint_deriv : IntervalIntegrable (deriv (fun t ↦ star (f₁ t) * g₁ t)) volume 0 1 :=
    (funext hcongr_deriv) ▸ hi1.add hi2
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ (hderiv t).differentiableAt) hint_deriv
  have hbd : star (f₁ 1) * g₁ 1 - star (f₁ 0) * g₁ 0 = 0 := by
    have hf1 : f₁ 1 = Complex.exp (Complex.I * φ s) * f₁ 0 := by simpa [f₁] using hf_bloch r₀
    have hg1 : g₁ 1 = Complex.exp (Complex.I * φ s) * g₁ 0 := by simpa [g₁] using hg_bloch r₀
    have hexp : star (Complex.exp (Complex.I * (φ s : ℂ))) *
        Complex.exp (Complex.I * (φ s : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]
    calc star (f₁ 1) * g₁ 1 - star (f₁ 0) * g₁ 0
        = (star (Complex.exp (Complex.I * (φ s : ℂ))) * Complex.exp (Complex.I * (φ s : ℂ))) *
            (star (f₁ 0) * g₁ 0) - star (f₁ 0) * g₁ 0 := by rw [hf1, hg1, star_mul]; ring
      _ = 0 := by rw [hexp, one_mul, sub_self]
  rw [hbd] at hftc; simp_rw [hcongr_deriv] at hftc
  rw [intervalIntegral.integral_add hi1 hi2, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at *
  exact eq_neg_of_add_eq_zero_left hftc

private lemma bloch_cartesian_ibp (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (φ : Fin 3 → ℝ) {f g : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_bloch : ∀ r s, f (A_lat *ᵥ (r + Pi.single s 1)) =
      Complex.exp (Complex.I * φ s) * f (A_lat *ᵥ r))
    (hg_bloch : ∀ r s, g (A_lat *ᵥ (r + Pi.single s 1)) =
      Complex.exp (Complex.I * φ s) * g (A_lat *ᵥ r)) (m : Fin 3) :
    ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        star ((-Complex.I) * partialDeriv f (A_lat *ᵥ r) m) * g (A_lat *ᵥ r) =
      ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        star (f (A_lat *ᵥ r)) * ((-Complex.I) * partialDeriv g (A_lat *ᵥ r) m) := by
  let cube : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hf_tilde : ContDiff ℝ 1 (fun y ↦ f (A_lat *ᵥ y)) := hf.comp (contDiff_mulVec A_lat)
  have hg_tilde : ContDiff ℝ 1 (fun y ↦ g (A_lat *ᵥ y)) := hg.comp (contDiff_mulVec A_lat)
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgrad_f : ∀ r, star ((-Complex.I) * partialDeriv f (A_lat *ᵥ r) m) * g (A_lat *ᵥ r) =
      ∑ s : Fin 3, (Complex.I * ((A_lat⁻¹ s m : ℝ) : ℂ)) *
        (star (partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s) * g (A_lat *ᵥ r)) := fun r ↦ by
    rw [grad_cartesian_eq_inv_transpose_grad_reduced A_lat hA
      (hf.differentiable one_ne_zero).differentiableAt m]
    simp only [star_mul, Complex.star_def, map_neg, Complex.conj_I, Finset.mul_sum, star_sum,
      Complex.conj_ofReal, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hgrad_g : ∀ r, star (f (A_lat *ᵥ r)) * ((-Complex.I) * partialDeriv g (A_lat *ᵥ r) m) =
      ∑ s : Fin 3, (-Complex.I * ((A_lat⁻¹ s m : ℝ) : ℂ)) *
        (star (f (A_lat *ᵥ r)) * partialDeriv (fun y ↦ g (A_lat *ᵥ y)) r s) := fun r ↦ by
    rw [grad_cartesian_eq_inv_transpose_grad_reduced A_lat hA
      (hg.differentiable one_ne_zero).differentiableAt m]
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hgrad_f, hgrad_g]
  have hint_f : ∀ s : Fin 3, IntegrableOn (fun r ↦ (Complex.I * ((A_lat⁻¹ s m : ℝ) : ℂ)) *
      (star (partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s) * g (A_lat *ᵥ r))) cube volume :=
    fun s ↦ (continuous_const.mul ((continuous_star.comp (contDiff_partialDeriv hf_tilde s)).mul
      hg_tilde.continuous)).continuousOn.integrableOn_compact hcube_compact
  have hint_g : ∀ s : Fin 3, IntegrableOn (fun r ↦ (-Complex.I * ((A_lat⁻¹ s m : ℝ) : ℂ)) *
      (star (f (A_lat *ᵥ r)) * partialDeriv (fun y ↦ g (A_lat *ᵥ y)) r s)) cube volume :=
    fun s ↦ (continuous_const.mul ((continuous_star.comp hf_tilde.continuous).mul
      (contDiff_partialDeriv hg_tilde s))).continuousOn.integrableOn_compact hcube_compact
  rw [integral_finsetSum _ fun s _ ↦ hint_f s, integral_finsetSum _ fun s _ ↦ hint_g s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    bloch_reduced_ibp φ hf_tilde hg_tilde s (fun r ↦ hf_bloch r s) (fun r ↦ hg_bloch r s)]
  ring

/-- Formal `L²` adjoint relation `⟨B τ, v⟩ = ⟨τ, B^H v⟩` on the primitive unit cell for
`ContDiff ℝ 1` Bloch-periodic stress and velocity fields. -/
theorem blochPeriodic_contDivOp_adjoint_integral (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A_lat) (φ : Fin 3 → ℝ)
    {τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)} {v : (Fin 3 → ℝ) → (Fin 3 → ℂ)}
    (hτ_smooth : ContDiff ℝ 1 τ) (hv_smooth : ContDiff ℝ 1 v)
    (hτ_bloch : ∀ (r : Fin 3 → ℝ) (s : Fin 3),
      τ (A_lat *ᵥ (r + Pi.single s 1)) = Complex.exp (Complex.I * φ s) • τ (A_lat *ᵥ r))
    (hv_bloch : ∀ (r : Fin 3 → ℝ) (s : Fin 3),
      v (A_lat *ᵥ (r + Pi.single s 1)) = Complex.exp (Complex.I * φ s) • v (A_lat *ᵥ r)) :
    ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        (star (contDivOp τ (A_lat *ᵥ r)) ⬝ᵥ v (A_lat *ᵥ r)) =
      ∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        (star (τ (A_lat *ᵥ r)) ⬝ᵥ contStrainOp v (A_lat *ᵥ r)) := by
  let cube : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hcomp_cont : ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦ A_lat *ᵥ y) := contDiff_mulVec A_lat
  have hτ_comp : ∀ w : Fin 6, ContDiff ℝ 1 (fun y ↦ τ y w) := contDiff_pi.mp hτ_smooth
  have hv_comp : ∀ u : Fin 3, ContDiff ℝ 1 (fun y ↦ v y u) := contDiff_pi.mp hv_smooth
  let termL : Fin 3 → Fin 6 → (Fin 3 → ℝ) → ℂ := fun u w r ↦ star (voigtDivMatrix
    (fun m ↦ (-Complex.I) * partialDeriv (fun y ↦ τ y w) (A_lat *ᵥ r) m) u w) * v (A_lat *ᵥ r) u
  let termR : Fin 3 → Fin 6 → (Fin 3 → ℝ) → ℂ := fun u w r ↦ star (τ (A_lat *ᵥ r) w) *
    voigtDivMatrix (fun m ↦ (-Complex.I) * partialDeriv (fun y ↦ v y u) (A_lat *ᵥ r) m) u w
  have hL_eq : ∀ r, star (contDivOp τ (A_lat *ᵥ r)) ⬝ᵥ v (A_lat *ᵥ r) =
      ∑ u : Fin 3, ∑ w : Fin 6, termL u w r := fun r ↦ by
    simp only [dotProduct, Pi.star_apply, contDivOp_apply, star_sum, Finset.sum_mul, termL,
      smul_eq_mul]
  have hR_eq : ∀ r, star (τ (A_lat *ᵥ r)) ⬝ᵥ contStrainOp v (A_lat *ᵥ r) =
      ∑ u : Fin 3, ∑ w : Fin 6, termR u w r := fun r ↦ by
    simp only [dotProduct, Pi.star_apply, contStrainOp_apply_eq_sum_voigtDiv, Finset.mul_sum,
      termR, smul_eq_mul]; exact Finset.sum_comm
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_L : ∀ u w, Continuous (termL u w) := fun u w ↦ by
    fin_cases u <;> fin_cases w <;>
      simp only [termL, voigtDivMatrix_apply, voigtDivEntry_def, Fin.reduceFinMk,
        Fin.reduceEq, ite_true, ite_false] <;>
      first
      | exact (continuous_star.comp (continuous_const.mul ((contDiff_partialDeriv
          (hτ_comp _) _).comp hcomp_cont.continuous))).mul
          ((hv_comp _).continuous.comp hcomp_cont.continuous)
      | simp only [star_zero, zero_mul]; exact continuous_const
  have hcont_R : ∀ u w, Continuous (termR u w) := fun u w ↦ by
    fin_cases u <;> fin_cases w <;>
      simp only [termR, voigtDivMatrix_apply, voigtDivEntry_def, Fin.reduceFinMk,
        Fin.reduceEq, ite_true, ite_false] <;>
      first
      | exact (continuous_star.comp ((hτ_comp _).continuous.comp hcomp_cont.continuous)).mul
          (continuous_const.mul ((contDiff_partialDeriv
            (hv_comp _) _).comp hcomp_cont.continuous))
      | simp only [mul_zero]; exact continuous_const
  simp_rw [hL_eq, hR_eq]
  have hint_L : ∀ u : Fin 3, IntegrableOn (fun r ↦ ∑ w : Fin 6, termL u w r) cube volume :=
    fun u ↦ (continuous_finsetSum _ fun w _ ↦
      hcont_L u w).continuousOn.integrableOn_compact hcube_compact
  have hint_R : ∀ u : Fin 3, IntegrableOn (fun r ↦ ∑ w : Fin 6, termR u w r) cube volume :=
    fun u ↦ (continuous_finsetSum _ fun w _ ↦
      hcont_R u w).continuousOn.integrableOn_compact hcube_compact
  rw [integral_finsetSum _ fun u _ ↦ hint_L u, integral_finsetSum _ fun u _ ↦ hint_R u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ fun w _ ↦ (hcont_L u w).continuousOn.integrableOn_compact hcube_compact,
      integral_finsetSum _ fun w _ ↦ (hcont_R u w).continuousOn.integrableOn_compact hcube_compact]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  fin_cases u <;> fin_cases w <;>
    simp only [termL, termR, voigtDivMatrix_apply, voigtDivEntry_def, Fin.reduceFinMk,
      Fin.reduceEq, ite_true, ite_false, star_zero, zero_mul, mul_zero] <;>
    exact bloch_cartesian_ibp A_lat hA φ (hτ_comp _) (hv_comp _)
      (fun r s ↦ by simpa [smul_eq_mul] using congrFun (hτ_bloch r s) _)
      (fun r s ↦ by simpa [smul_eq_mul] using congrFun (hv_bloch r s) _) _

end ContinuousElasticOperators

/-! ### 4. First-Order to Second-Order Equivalence and Non-Vacuity Witness -/

section BlockVerification

/-- First-order block eigenvalue system `[[0, ρ⁻¹ B], [C B^H, 0]] (v, τ)ᵀ = ω (v, τ)ᵀ`. -/
def FirstOrderBlockEigenpair (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ : (Fin 3 → ℝ) → ℂ) (ω : ℂ)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) : Prop :=
  (∀ x, (ρ x)⁻¹ • contDivOp τ x = ω • v x) ∧ (∀ x, C x *ᵥ contStrainOp v x = ω • τ x)

lemma firstOrderBlockEigenpair_def (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ : (Fin 3 → ℝ) → ℂ) (ω : ℂ) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ))
    (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) : FirstOrderBlockEigenpair C ρ ω v τ ↔
      (∀ x, (ρ x)⁻¹ • contDivOp τ x = ω • v x) ∧ (∀ x, C x *ᵥ contStrainOp v x = ω • τ x) := by
  rfl

/-- Second-order linear elastic eigenvalue problem `(B C(x) B^H) v(x) = ω² ρ(x) v(x)`. -/
def SecondOrderLEEP (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ : (Fin 3 → ℝ) → ℂ) (ω : ℂ) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) : Prop :=
  ∀ x, contDivOp (fun y ↦ C y *ᵥ contStrainOp v y) x = (ω ^ 2 * ρ x) • v x

lemma secondOrderLEEP_def (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ : (Fin 3 → ℝ) → ℂ) (ω : ℂ) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) :
    SecondOrderLEEP C ρ ω v ↔
      ∀ x, contDivOp (fun y ↦ C y *ᵥ contStrainOp v y) x = (ω ^ 2 * ρ x) • v x := by rfl

/-- Equivalence between the first-order velocity-stress block system and the second-order
LEEP together with `τ = ω⁻¹ C B^H v`, for `ω ≠ 0` and `∀ x, ρ x ≠ 0`. -/
theorem firstOrderBlock_iff_secondOrderLEEP
    (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ) (ρ : (Fin 3 → ℝ) → ℂ)
    {ω : ℂ} (hω : ω ≠ 0) (hρ : ∀ x, ρ x ≠ 0)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)) :
    FirstOrderBlockEigenpair C ρ ω v τ ↔
      SecondOrderLEEP C ρ ω v ∧ ∀ x, τ x = ω⁻¹ • (C x *ᵥ contStrainOp v x) := by
  rw [firstOrderBlockEigenpair_def, secondOrderLEEP_def]
  constructor
  · rintro ⟨hvel, hstress⟩
    have hτ : ∀ x, τ x = ω⁻¹ • (C x *ᵥ contStrainOp v x) := fun x ↦ by
      rw [hstress x, smul_smul, inv_mul_cancel₀ hω, one_smul]
    refine ⟨fun x ↦ ?_, hτ⟩
    have hdiv_tau : contDivOp τ x = (ω * ρ x) • v x := by
      have h1 := congrArg (fun z ↦ ρ x • z) (hvel x)
      rwa [smul_smul, mul_inv_cancel₀ (hρ x), one_smul, smul_smul, mul_comm (ρ x) ω] at h1
    have h2 : ω⁻¹ • contDivOp (fun y ↦ C y *ᵥ contStrainOp v y) x = (ω * ρ x) • v x := by
      have hsc := contDivOp_const_smul ω⁻¹ (fun y ↦ C y *ᵥ contStrainOp v y) x
      rw [← show τ = fun y ↦ ω⁻¹ • (C y *ᵥ contStrainOp v y) from funext hτ] at hsc; rwa [← hsc]
    have h3 := congrArg (fun z ↦ ω • z) h2
    rw [smul_smul, mul_inv_cancel₀ hω, one_smul, smul_smul] at h3; simpa [sq, mul_assoc] using h3
  · rintro ⟨hleep, hτ⟩
    refine ⟨fun x ↦ ?_, fun x ↦ by rw [hτ x, smul_smul, mul_inv_cancel₀ hω, one_smul]⟩
    have hsc := contDivOp_const_smul ω⁻¹ (fun y ↦ C y *ᵥ contStrainOp v y) x
    rw [← show τ = fun y ↦ ω⁻¹ • (C y *ᵥ contStrainOp v y) from funext hτ] at hsc
    rw [hsc, hleep x, smul_smul, smul_smul]; congr 1; field_simp [hω, hρ x]

/-- Existential equivalence: a velocity field admits a matching Voigt stress field solving the
first-order block system if and only if it solves the second-order LEEP. -/
theorem exists_firstOrderBlock_iff_secondOrderLEEP
    (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ) (ρ : (Fin 3 → ℝ) → ℂ)
    {ω : ℂ} (hω : ω ≠ 0) (hρ : ∀ x, ρ x ≠ 0) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) :
    (∃ τ, FirstOrderBlockEigenpair C ρ ω v τ) ↔ SecondOrderLEEP C ρ ω v :=
  ⟨fun ⟨τ, h⟩ ↦ ((firstOrderBlock_iff_secondOrderLEEP C ρ hω hρ v τ).mp h).1,
   fun h ↦ ⟨fun y ↦ ω⁻¹ • (C y *ᵥ contStrainOp v y),
     (firstOrderBlock_iff_secondOrderLEEP C ρ hω hρ v _).mpr ⟨h, fun _ ↦ rfl⟩⟩⟩

private lemma contStrainOp_isBlochPeriodic (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A_lat) (φ : Fin 3 → ℝ) {v : (Fin 3 → ℝ) → (Fin 3 → ℂ)}
    (hv_bloch : IsBlochPeriodic A_lat φ v) : IsBlochPeriodic A_lat φ (contStrainOp v) := by
  have hmul : A_lat * A_lat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A_lat ((Matrix.isUnit_iff_isUnit_det A_lat).mp hA)
  rw [isBlochPeriodic_def] at hv_bloch ⊢; intro r s
  have hshift_all : ∀ x : Fin 3 → ℝ,
      v (x + A_lat.col s) = Complex.exp (Complex.I * φ s) • v x := fun x ↦ by
    have hx : A_lat *ᵥ (A_lat⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have hadd : A_lat *ᵥ (A_lat⁻¹ *ᵥ x + Pi.single s 1) = x + A_lat.col s := by
      rw [Matrix.mulVec_add, hx, Matrix.mulVec_single_one]
    simpa [hx, hadd] using hv_bloch (A_lat⁻¹ *ᵥ x) s
  have hp : ∀ (i j : Fin 3) (x : Fin 3 → ℝ),
      partialDeriv (fun y ↦ v y i) (x + A_lat.col s) j =
        Complex.exp (Complex.I * φ s) * partialDeriv (fun y ↦ v y i) x j := fun i j x ↦ by
    have h1 : partialDeriv (fun y ↦ v y i) (x + A_lat.col s) j =
        partialDeriv (fun y ↦ v (y + A_lat.col s) i) x j := by
      simp only [partialDeriv_def]
      exact DFunLike.congr_fun (fderiv_comp_add_right (f := fun z ↦ v z i) (A_lat.col s)).symm _
    have h2 : (fun y ↦ v (y + A_lat.col s) i) = fun y ↦ Complex.exp (Complex.I * φ s) * v y i :=
      funext fun y ↦ by simpa [smul_eq_mul] using congrFun (hshift_all y) i
    rw [h1, h2, partialDeriv_const_mul]
  rw [Matrix.mulVec_add, Matrix.mulVec_single_one]
  ext w; fin_cases w <;>
    simp [contStrainOp_def, voigtStrainField_def, voigtStrainVec_def, cauchyStrain_def,
      hp, smul_eq_mul] <;> ring

/-- Bloch-periodic existential equivalence for lattice-periodic `C` and Bloch-periodic `v`. -/
theorem exists_blochPeriodic_firstOrderBlock_iff_secondOrderLEEP
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (φ : Fin 3 → ℝ)
    (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ)
    (hC_per : ∀ (r : Fin 3 → ℝ) (s : Fin 3),
      C (A_lat *ᵥ (r + Pi.single s 1)) = C (A_lat *ᵥ r))
    (ρ : (Fin 3 → ℝ) → ℂ) {ω : ℂ} (hω : ω ≠ 0) (hρ : ∀ x, ρ x ≠ 0)
    {v : (Fin 3 → ℝ) → (Fin 3 → ℂ)} (hv_bloch : IsBlochPeriodic A_lat φ v) :
    (∃ τ, IsBlochPeriodic A_lat φ τ ∧ FirstOrderBlockEigenpair C ρ ω v τ) ↔
      SecondOrderLEEP C ρ ω v := by
  refine ⟨fun ⟨τ, _, h⟩ ↦ ((firstOrderBlock_iff_secondOrderLEEP C ρ hω hρ v τ).mp h).1,
    fun h ↦ ⟨fun y ↦ ω⁻¹ • (C y *ᵥ contStrainOp v y), ?_,
      (firstOrderBlock_iff_secondOrderLEEP C ρ hω hρ v _).mpr ⟨h, fun _ ↦ rfl⟩⟩⟩
  rw [isBlochPeriodic_def]; intro r s
  rw [hC_per r s, (isBlochPeriodic_def _ _ _).mp
    (contStrainOp_isBlochPeriodic A_lat hA φ hv_bloch) r s, Matrix.mulVec_smul, smul_comm]

/-- Velocity transformation `v = (I * ω) • u` carries displacement wave equation to LEEP. -/
theorem momentum_of_displacement_velocity
    (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ) (ρ : (Fin 3 → ℝ) → ℂ) (ω : ℂ)
    {u : (Fin 3 → ℝ) → (Fin 3 → ℂ)} {τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)}
    (hmom : ∀ x, (-(ω ^ 2) * ρ x) • u x = tensorDiv τ x)
    (hconst : ∀ x, τ x = C x *ᵥ voigtStrainField u x) :
    let v : (Fin 3 → ℝ) → (Fin 3 → ℂ) := fun x ↦ (Complex.I * ω) • u x
    (∀ x, (Complex.I * ω * ρ x) • v x = tensorDiv τ x) ∧ SecondOrderLEEP C ρ ω v := by
  intro v
  have hv_mom : ∀ x, (Complex.I * ω * ρ x) • v x = tensorDiv τ x := fun x ↦ by
    rw [← hmom x]; dsimp only [v]; rw [smul_smul]; congr 1
    calc (Complex.I * ω * ρ x) * (Complex.I * ω)
        = (Complex.I * Complex.I) * (ω ^ 2) * ρ x := by ring
      _ = -(ω ^ 2) * ρ x := by rw [Complex.I_mul_I]; ring
  refine ⟨hv_mom, ?_⟩
  rw [secondOrderLEEP_def]; intro x
  have hstrain : ∀ y, contStrainOp v y = ω • voigtStrainField u y := fun y ↦ by
    rw [show v = fun z ↦ (Complex.I * ω) • u z from rfl, contStrainOp_const_smul, contStrainOp_def,
      smul_smul]; congr 1
    calc (Complex.I * ω) * (-Complex.I) = -(Complex.I * Complex.I) * ω := by ring
      _ = ω := by rw [Complex.I_mul_I]; ring
  have hmat : (fun y ↦ C y *ᵥ contStrainOp v y) = fun y ↦ ω • τ y := by
    ext y w; rw [hstrain y, Matrix.mulVec_smul, hconst y]
  rw [hmat, contDivOp_const_smul, contDivOp_eq_neg_I_smul_tensorDiv, ← hv_mom x,
    smul_smul, smul_smul]; congr 1; ring_nf; rw [Complex.I_sq]; ring

/-- Unconditional non-vacuity witness: a smooth 3D longitudinal plane wave in a constant
anisotropic crystal (`C₀`, `ρ = 1 > 0`, `ω = 2 > 0`) simultaneously satisfies `ContDiff ℝ ⊤`,
`IsBlochPeriodic`, `FirstOrderBlockEigenpair`, `SecondOrderLEEP`, and the adjoint identity. -/
theorem contElasticWave_nonvacuity :
    ∃ (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (q φ : Fin 3 → ℝ)
      (C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ) (ρ : (Fin 3 → ℝ) → ℂ)
      (ω : ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (τ : (Fin 3 → ℝ) → (Fin 6 → ℂ)),
      IsUnit A_lat ∧ φ = blochPhaseOfWaveVec A_lat q ∧ 0 < ω ∧ (∀ x, ρ x ≠ 0) ∧
      (∀ x, C x 0 0 ≠ C x 1 1 ∧ C x 0 1 ≠ 0) ∧ v 0 ≠ 0 ∧ τ 0 ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) v ∧ ContDiff ℝ (⊤ : ℕ∞) τ ∧
      IsBlochPeriodic A_lat φ v ∧ IsBlochPeriodic A_lat φ τ ∧
      FirstOrderBlockEigenpair C ρ (ω : ℂ) v τ ∧ SecondOrderLEEP C ρ (ω : ℂ) v ∧
      (∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        (star (contDivOp τ (A_lat *ᵥ r)) ⬝ᵥ v (A_lat *ᵥ r))) =
      (∫ r in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        (star (τ (A_lat *ᵥ r)) ⬝ᵥ contStrainOp v (A_lat *ᵥ r))) := by
  let A_lat : Matrix (Fin 3) (Fin 3) ℝ := 1
  let q : Fin 3 → ℝ := ![1, 0, 0]
  let φ : Fin 3 → ℝ := blochPhaseOfWaveVec A_lat q
  let C₀ : Matrix (Fin 6) (Fin 6) ℂ :=
    !![4, 1, 0, 0, 0, 0; 1, 9, 0, 0, 0, 0; 0, 0, 16, 0, 0, 0;
       0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
  let C : (Fin 3 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ := fun _ ↦ C₀
  let ρ : (Fin 3 → ℝ) → ℂ := fun _ ↦ 1
  let ω : ℝ := 2
  let e₁ : Fin 3 → ℂ := ![1, 0, 0]
  let v : (Fin 3 → ℝ) → (Fin 3 → ℂ) :=
    fun x ↦ Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)) • e₁
  let τ : (Fin 3 → ℝ) → (Fin 6 → ℂ) := fun x ↦ ((ω : ℂ)⁻¹) • (C x *ᵥ contStrainOp v x)
  have hA : IsUnit A_lat := isUnit_one
  have hdot_q : ∀ x : Fin 3 → ℝ, q ⬝ᵥ x = x 0 := fun _ ↦ by simp [q, dotProduct, Fin.sum_univ_three]
  have hexp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
      Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (by
      simp_rw [hdot_q]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp contDiff_id) 0)))
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_pi.mpr fun _ ↦ hexp_smooth.mul contDiff_const
  have hpd_exp : ∀ (x : Fin 3 → ℝ) (j : Fin 3),
      partialDeriv (fun y ↦ Complex.exp (Complex.I * ((q ⬝ᵥ y : ℝ) : ℂ))) x j =
        if j = 0 then Complex.I * Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)) else 0 := by
    intro x j
    have h2 : HasDerivAt (Complex.exp ∘ (fun z : ℂ ↦ Complex.I * z))
        (Complex.exp (Complex.I * ((x 0 : ℝ) : ℂ)) * Complex.I) ((x 0 : ℝ) : ℂ) :=
      (Complex.hasDerivAt_exp (Complex.I * ((x 0 : ℝ) : ℂ))).comp ((x 0 : ℝ) : ℂ)
        (by simpa using (hasDerivAt_id ((x 0 : ℝ) : ℂ)).const_mul Complex.I)
    have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) x :=
      hasFDerivAt_apply (0 : Fin 3) x
    have h3 := ((h2.hasFDerivAt.restrictScalars ℝ).comp (x 0) Complex.ofRealCLM.hasFDerivAt).comp x
      h0
    have h3' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Complex.exp (Complex.I * ((q ⬝ᵥ y : ℝ) : ℂ)))
        (((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.exp (Complex.I * ((x 0 : ℝ) : ℂ)) * Complex.I))).comp
            Complex.ofRealCLM).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)) x := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, hdot_q] using h3
    rw [partialDeriv_def, h3'.fderiv]; fin_cases j <;> simp [hdot_q, mul_comm]
  have hstrain : ∀ x : Fin 3 → ℝ, contStrainOp v x =
      ![Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)), 0, 0, 0, 0, 0] := fun x ↦ by
    ext w
    have hcomp : ∀ (i j : Fin 3), partialDeriv (fun y ↦ v y i) x j =
        if i = 0 then partialDeriv (fun y ↦ Complex.exp (Complex.I * ((q ⬝ᵥ y : ℝ) : ℂ))) x j
        else 0 := fun i j ↦ by
      fin_cases i
      · simp [v, e₁]
      · simp [partialDeriv_def, show (fun y : Fin 3 → ℝ ↦ v y 1) = fun _ ↦ 0 from
          funext fun _ ↦ by simp [v, e₁]]
      · simp [partialDeriv_def, show (fun y : Fin 3 → ℝ ↦ v y 2) = fun _ ↦ 0 from
          funext fun _ ↦ by simp [v, e₁]]
    fin_cases w <;>
      simp [contStrainOp_def, voigtStrainField_def, voigtStrainVec_def, cauchyStrain_def,
        hcomp, hpd_exp]; ring_nf; simp [Complex.I_sq]
  have hCstrain : ∀ x : Fin 3 → ℝ, C x *ᵥ contStrainOp v x =
      ![4 * Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)), 0, 0, 0, 0] := fun x ↦ by
    ext w; rw [hstrain x]; fin_cases w <;> simp [C, C₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hleep : SecondOrderLEEP C ρ (ω : ℂ) v := by
    rw [secondOrderLEEP_def]; intro x; ext u; rw [contDivOp_apply]
    have hfun : ∀ w, (fun y ↦ (C y *ᵥ contStrainOp v y) w) = fun y ↦
        ![4 * Complex.exp (Complex.I * ((q ⬝ᵥ y : ℝ) : ℂ)),
          Complex.exp (Complex.I * ((q ⬝ᵥ y : ℝ) : ℂ)), 0, 0, 0, 0] w :=
      fun w ↦ funext fun y ↦ congrFun (hCstrain y) w
    simp_rw [hfun]
    have hpd_zero : ∀ j : Fin 3, partialDeriv (fun _ : Fin 3 → ℝ ↦ (0 : ℂ)) x j = 0 :=
      fun _ ↦ by simp [partialDeriv_def]
    fin_cases u <;>
      simp [voigtDivMatrix_apply, voigtDivEntry_def, Fin.sum_univ_six,
        partialDeriv_const_mul, hpd_zero, hpd_exp, v, e₁, ω, ρ]; ring_nf; simp [Complex.I_sq]
  have hv_bloch : IsBlochPeriodic A_lat φ v := blochPlaneWave_isBlochPeriodic A_lat q e₁
  have hτ_bloch : IsBlochPeriodic A_lat φ τ := by
    rw [isBlochPeriodic_def]; intro r s; dsimp only [τ, C]
    rw [(isBlochPeriodic_def _ _ _).mp (contStrainOp_isBlochPeriodic A_lat hA φ hv_bloch) r s,
      Matrix.mulVec_smul, smul_comm]
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ := by
    rw [contDiff_pi]; intro w
    have hτw : (fun x ↦ τ x w) = fun x ↦ ((ω : ℂ)⁻¹) *
        (![4 * Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)),
          Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)), 0, 0, 0, 0] w) :=
      funext fun x ↦ by dsimp only [τ]; rw [hCstrain x]; rfl
    rw [hτw]
    fin_cases w <;> dsimp only <;>
      first
      | exact contDiff_const.mul (contDiff_const.mul hexp_smooth)
      | exact contDiff_const.mul hexp_smooth
      | exact contDiff_const.mul contDiff_const
  refine ⟨A_lat, q, φ, C, ρ, ω, v, τ, hA, rfl, by norm_num [ω], fun _ ↦ one_ne_zero,
    fun _ ↦ ⟨by norm_num [C, C₀], by norm_num [C, C₀]⟩,
    fun hv0 ↦ by simpa [v, e₁, dotProduct] using congrFun hv0 0,
    fun hτ0 ↦ by simpa [τ, hCstrain, ω, dotProduct] using congrFun hτ0 0,
    hv_smooth, hτ_smooth, hv_bloch, hτ_bloch,
    (firstOrderBlock_iff_secondOrderLEEP C ρ (by norm_num [ω]) (fun _ ↦ one_ne_zero) v τ).mpr
      ⟨hleep, fun _ ↦ rfl⟩,
    hleep,
    blochPeriodic_contDivOp_adjoint_integral A_lat hA φ
      (hτ_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
      (hv_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
      ((isBlochPeriodic_def _ _ _).mp hτ_bloch) ((isBlochPeriodic_def _ _ _).mp hv_bloch)⟩

end BlockVerification

end Papers.arxiv_2606_03599
