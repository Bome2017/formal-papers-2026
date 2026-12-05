module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.PathMeasureAction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variable-Coefficient Counterexample to Theorem 4.8(ii)

Refutation of the general variable-coefficient logarithmic-equivalence assertion in Theorem 4.8(ii)
(`CLDT-theory-2026-09-14-ver-2.4.tex:1055-1058, 1094-1111`, `arXiv:2609.19679v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

On the smooth, spatially 1-periodic, everywhere positive-definite `StandingAssumptions (Fin 2)`
system `variableCoeffDiffusionWitness` (`v = (1, 0)`, `ρ = 1`, `A(t, y) = diag(2 + cos(2π y₁), 1)`),
we prove `S_t(0, 0) = t / 6` for all `t > 0`, while a cosine Lyapunov contraction yields
`0 < W_t^{(N)}(0, 0) ≤ exp(-(23 / 108) * t)` for all `t ≥ 4` and `N ≥ 100 t`, producing a
permanent gap `≥ 5 / 108` in both `N → ∞` and `t → ∞`.

## Main declarations

- `varCoeffA`, `variableCoeffDiffusionWitness`, `variableCoeffDiffusionWitness_posDef`,
  `variableCoeffDiffusionWitness_zeroOrderPotential`, `variableCoeffDiffusionWitness_A_periodic`
- `twoPointAction_variableCoeffDiffusionWitness`
- `discreteTransitionWeight_variableCoeffDiffusionWitness_pos`,
  `discreteTransitionWeight_variableCoeffDiffusionWitness_le`
- `thm_contact_ldp_ii_variableCoeff_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix Interval

/-! ### Section 1: Explicit 2D Smooth Periodic Variable-Coefficient Witness -/

/-- Smooth 1-periodic variable diffusion coefficient $a(u) = 2 + \cos(2\pi u) \in [1, 3]$. -/
def varCoeffA (u : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * u)

@[simp] theorem varCoeffA_apply (u : ℝ) : varCoeffA u = 2 + Real.cos (2 * Real.pi * u) := by rfl

theorem one_le_varCoeffA (u : ℝ) : (1 : ℝ) ≤ varCoeffA u := by
  rw [varCoeffA_apply]; linarith [Real.neg_one_le_cos (2 * Real.pi * u)]

theorem varCoeffA_pos (u : ℝ) : 0 < varCoeffA u := lt_of_lt_of_le one_pos (one_le_varCoeffA u)

theorem varCoeffA_le_three (u : ℝ) : varCoeffA u ≤ 3 := by
  rw [varCoeffA_apply]; linarith [Real.cos_le_one (2 * Real.pi * u)]

theorem varCoeffA_zero : varCoeffA 0 = 3 := by rw [varCoeffA_apply]; norm_num

theorem varCoeffA_periodic (u : ℝ) : varCoeffA (u + 1) = varCoeffA u := by
  rw [varCoeffA_apply, varCoeffA_apply,
    show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring, Real.cos_add_two_pi]
private lemma contDiff_varCoeffA : ContDiff ℝ (⊤ : ℕ∞) varCoeffA := by
  unfold varCoeffA
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
private def varCoeffMatrix (y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![varCoeffA (y 1), 1]
private lemma varCoeffMatrix_posDef (y : EuclideanSpace ℝ (Fin 2)) : (varCoeffMatrix y).PosDef := by
  rw [varCoeffMatrix, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · simpa using varCoeffA_pos (y 1)
  · simp
private lemma varCoeffMatrix_rank (y : EuclideanSpace ℝ (Fin 2)) : (varCoeffMatrix y).rank = 2 := by
  have hpd := varCoeffMatrix_posDef y
  rw [hpd.isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ (hpd.eigenvalues_pos i).ne')]; simp
private lemma varCoeffMatrix_inv (y : EuclideanSpace ℝ (Fin 2)) :
    (varCoeffMatrix y)⁻¹ = Matrix.diagonal ![(varCoeffA (y 1))⁻¹, 1] := by
  refine Matrix.inv_eq_right_inv ?_; rw [varCoeffMatrix, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.diagonal_apply_eq, Fin.isValue, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (varCoeffA_pos (y 1)).ne'
  · simp
  · simp
  · simp
private lemma varCoeffMatrix_det (y : EuclideanSpace ℝ (Fin 2)) :
    (varCoeffMatrix y).det = varCoeffA (y 1) := by
  simp [varCoeffMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
private lemma varCoeffMatrix_inv_inner (y w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, (varCoeffMatrix y)⁻¹.toEuclideanLin w⟫_ℝ = (varCoeffA (y 1))⁻¹ * (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [varCoeffMatrix_inv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma single0_coord0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
  simp [EuclideanSpace.single]
private lemma single0_coord1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by
  simp [EuclideanSpace.single]
private lemma gradient_varCoeffA_coord1_inner_single0 (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ varCoeffA (z 1)) y⟫_ℝ = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hd_a : HasDerivAt varCoeffA (deriv varCoeffA (L y)) (L y) :=
    (contDiff_varCoeffA.differentiable (by simp) (L y)).hasDerivAt
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ varCoeffA (z 1))
      ((deriv varCoeffA (L y)) • L) y :=
    (hd_a.hasFDerivAt.comp y L.hasFDerivAt).congr_fderiv (by ext z; simp [mul_comm])
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ varCoeffA (z 1))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        ((deriv varCoeffA (L y)) • L)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]; simpa [LinearIsometryEquiv.apply_symm_apply] using hfd
  rw [hgrad.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]; simp [L]

/-- Explicit smooth, spatially 1-periodic, everywhere positive-definite 2D witness satisfying all
fields of `StandingAssumptions (Fin 2)`, with constant drift `v = (1, 0)`, constant density
`ρ = 1`, and variable diagonal diffusion `A(t, y) = diag(2 + cos(2π y₁), 1)`. -/
def variableCoeffDiffusionWitness : StandingAssumptions (Fin 2) where
  γ₀ := 1
  hγ₀ := one_pos
  ρ₀ := 1
  hρ₀ := one_pos
  v := fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  hv_smooth := contDiff_const
  flow := fun s t y ↦ y + (s - t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  hflow_id := fun _ _ ↦ by simp
  hflow_comp := fun r s t y ↦ by rw [add_assoc, ← add_smul]; congr 2; ring
  hflow_ode := fun s t y ↦ by
    simpa [one_smul] using (((hasDerivAt_id s).sub_const t).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add y
  hflow_smooth :=
    (contDiff_snd.comp contDiff_snd).add
      ((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).smul contDiff_const)
  ρ := fun _ ↦ 1
  hρ_smooth := contDiff_const
  hρ_pos := fun _ ↦ one_pos
  hliouville := fun _ _ ↦ by simp [spatialDivergence_def, one_smul]
  A := fun _ y ↦ varCoeffMatrix y
  hA_smooth := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ varCoeffA (p.2 1))
      exact contDiff_varCoeffA.comp
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
          contDiff_snd)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  hA_psd := fun _ y ↦ (varCoeffMatrix_posDef y).posSemidef
  rankA := 2
  hA_rank := fun _ y ↦ varCoeffMatrix_rank y
  hA_deg := fun t y ↦ by
    have h0 : zeroOrderPotential 1 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (fun τ z ↦ z + (0 - τ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [zeroOrderPotential_apply]
    rw [h0]; simp [gradient]
  hA_transport := fun t y ↦ by
    have hd : driftJacobian (fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t y = 0 := by
      ext a b; simp [driftJacobian_apply]
    have hmd : matrixMaterialDeriv (fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (fun _ z ↦ varCoeffMatrix z) t y = 0 := by
      ext i j
      rw [matrixMaterialDeriv_apply, materialDeriv_apply, Matrix.zero_apply,
        deriv_const t _, zero_add]
      fin_cases i <;> fin_cases j
      · exact gradient_varCoeffA_coord1_inner_single0 y
      · simp [varCoeffMatrix, gradient]
      · simp [varCoeffMatrix, gradient]
      · simp [varCoeffMatrix, gradient]
    dsimp only; simp [hmd, reducedJacobian_def, rotationalCompensator_def, hd]

theorem variableCoeffDiffusionWitness_posDef (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (variableCoeffDiffusionWitness.A s z).PosDef :=
  varCoeffMatrix_posDef z

@[simp]
theorem variableCoeffDiffusionWitness_zeroOrderPotential :
    zeroOrderPotential variableCoeffDiffusionWitness.γ₀ variableCoeffDiffusionWitness.ρ₀
      variableCoeffDiffusionWitness.ρ
      (fun τ w ↦ variableCoeffDiffusionWitness.flow 0 τ w) = fun _ _ ↦ 0 := by
  ext s z; simp [variableCoeffDiffusionWitness, zeroOrderPotential_apply]

theorem variableCoeffDiffusionWitness_A_periodic (s : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    variableCoeffDiffusionWitness.A s (y + EuclideanSpace.single i 1) =
      variableCoeffDiffusionWitness.A s y := by
  change varCoeffMatrix (y + EuclideanSpace.single i 1) = varCoeffMatrix y
  rw [varCoeffMatrix, varCoeffMatrix]
  fin_cases i
  · simp
  · have h1 : (y + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = y 1 + 1 := by simp
    change Matrix.diagonal ![varCoeffA ((y + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1), 1] = _
    rw [h1, varCoeffA_periodic]

/-! ### Section 2: Exact Two-Point Action `S_t(0, 0) = t / 6` -/

private lemma velocityConstraintDensity_witness (s : ℝ) (y yDot : EuclideanSpace ℝ (Fin 2)) :
    velocityConstraintDensity (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
      variableCoeffDiffusionWitness.A s y yDot =
      (1 / 2 : ℝ) * ((varCoeffA (y 1))⁻¹ * (yDot 0 - 1) ^ 2 + (yDot 1) ^ 2) := by
  rw [velocityConstraintDensity_apply, sub_zero]
  change (1 / 2 : ℝ) * ⟪yDot - EuclideanSpace.single 0 1,
    (varCoeffMatrix y).hermitianPseudoInverse.toEuclideanLin
      (yDot - EuclideanSpace.single 0 1)⟫_ℝ = _
  rw [Matrix.hermitianPseudoInverse_of_posDef (varCoeffMatrix_posDef y), varCoeffMatrix_inv_inner]
  simp
private lemma mem_range_varCoeffMatrix (y w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ LinearMap.range (varCoeffMatrix y).toEuclideanLin :=
  ⟨(varCoeffMatrix y)⁻¹.toEuclideanLin w, by
    simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (varCoeffMatrix_posDef y).det_pos.ne'.isUnit]⟩

/-- For every `t > 0`, the two-point action of `variableCoeffDiffusionWitness` from `0` to `0`
equals `t / 6`, achieved by the constant path at `0` where `varCoeffA 0 = 3` is maximal. -/
theorem twoPointAction_variableCoeffDiffusionWitness {t : ℝ} (ht : 0 < t) :
    let st := variableCoeffDiffusionWitness
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    twoPointAction H₀ st.v st.A t 0 0 = ((t / 6 : ℝ) : EReal) := by
  dsimp only
  rw [variableCoeffDiffusionWitness_zeroOrderPotential, twoPointAction_def]
  refine le_antisymm ?_ ?_
  · have hγ_adm : IsAdmissiblePathOn variableCoeffDiffusionWitness.v
        variableCoeffDiffusionWitness.A 0 t 0 0 (fun _ ↦ 0) :=
      isAdmissiblePathOn_iff.mpr ⟨contDiffOn_const, rfl, rfl,
        fun _ _ ↦ mem_range_varCoeffMatrix _ _⟩
    have hle : intervalTwoPointAction (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
        variableCoeffDiffusionWitness.A 0 t 0 0 ≤
        (pathAction (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
          variableCoeffDiffusionWitness.A 0 t (fun _ ↦ 0) : EReal) := by
      rw [intervalTwoPointAction_def]; exact sInf_le ⟨fun _ ↦ 0, hγ_adm, rfl⟩
    refine hle.trans_eq ?_; congr 1; rw [pathAction_def]
    have hconst : (fun s : ℝ ↦ velocityConstraintDensity (fun _ _ ↦ 0)
        variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A s 0
        (deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) s)) = fun _ ↦ (1 / 6 : ℝ) := by
      ext s; rw [deriv_const, velocityConstraintDensity_witness]; simp; ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [intervalTwoPointAction_def]; refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    change IsAdmissiblePathOn variableCoeffDiffusionWitness.v
      variableCoeffDiffusionWitness.A 0 t 0 0 γ at hγ
    rcases isAdmissiblePathOn_iff.mp hγ with ⟨hγ_cd, hγ0, hγt, _⟩
    rw [EReal.coe_le_coe_iff, pathAction_def]; rw [uIcc_of_le ht.le] at hγ_cd
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ fderivWithin ℝ γ (Icc 0 t) s 1
    have hd_cont : ContinuousOn d (Icc 0 t) :=
      (hγ_cd.continuousOn_fderivWithin (uniqueDiffOn_Icc ht) le_rfl).clm_apply continuousOn_const
    have hae_d : ∀ᵐ s ∂volume.restrict (Ι (0 : ℝ) t), d s = deriv γ s := by
      rw [uIoc_of_le ht.le]
      have hnull : ({t} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton t
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnull] with s hs hne
      dsimp only [d]
      rw [deriv, fderivWithin_of_mem_nhds
        (Icc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 (by simpa using hne)))]
    let f : ℝ → ℝ := fun s ↦ (deriv γ s) 0 - 1
    let f_d : ℝ → ℝ := fun s ↦ (d s) 0 - 1
    have hf_d_cont : ContinuousOn f_d (Icc 0 t) :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hd_cont).sub
        continuousOn_const
    have hvc_d_cont : ContinuousOn
        (fun s ↦ (1 / 2 : ℝ) * ((varCoeffA (γ s 1))⁻¹ * f_d s ^ 2 + (d s 1) ^ 2)) (Icc 0 t) :=
      continuousOn_const.mul ((((contDiff_varCoeffA.continuous.comp_continuousOn
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hγ_cd.continuousOn)).inv₀
        (fun _ _ ↦ (varCoeffA_pos _).ne')).mul (hf_d_cont.pow 2)).add
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hd_cont).pow 2))
    have hint_vc : IntervalIntegrable
        (fun s ↦ velocityConstraintDensity (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
          variableCoeffDiffusionWitness.A s (γ s) (deriv γ s)) volume 0 t :=
      (hvc_d_cont.intervalIntegrable_of_Icc ht.le).congr_ae
        (hae_d.mono fun s hs ↦ by dsimp only; rw [velocityConstraintDensity_witness]; simp [f_d,
          hs])
    have hf_int : IntervalIntegrable f volume 0 t :=
      (hf_d_cont.intervalIntegrable_of_Icc ht.le).congr_ae
        (hae_d.mono fun s hs ↦ by simp [f, f_d, hs])
    have hf2_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t :=
      ((hf_d_cont.pow 2).intervalIntegrable_of_Icc ht.le).congr_ae
        (hae_d.mono fun s hs ↦ by simp [f, f_d, hs])
    have hint_mono : (1 / 6 : ℝ) * ∫ s in (0 : ℝ)..t, f s ^ 2 ≤
        ∫ s in (0 : ℝ)..t, velocityConstraintDensity (fun _ _ ↦ 0)
          variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A s (γ s) (deriv γ s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.le (hf2_int.const_mul _) hint_vc fun s _ ↦ ?_
      rw [velocityConstraintDensity_witness]
      have hinv : (1 / 3 : ℝ) ≤ (varCoeffA (γ s 1))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (varCoeffA_pos _) (varCoeffA_le_three _)
      nlinarith [sq_nonneg (deriv γ s 0 - 1), sq_nonneg (deriv γ s 1)]
    have hftc : ∫ s in (0 : ℝ)..t, f s = -t := by
      have hF_cont : ContinuousOn (fun s : ℝ ↦ (γ s) 0 - s) (Icc 0 t) :=
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hγ_cd.continuousOn).sub
          continuousOn_id
      have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun τ : ℝ ↦ (γ τ) 0 - τ) (f s) s :=
        fun s hs ↦ by
        have hdiff : DifferentiableAt ℝ γ s :=
          (hγ_cd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
            (Icc_mem_nhds hs.1 hs.2)
        have h0 : HasDerivAt (fun τ : ℝ ↦ (γ τ) 0) ((deriv γ s) 0) s := by
          have hin := (hasDerivAt_const s (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).inner ℝ
            hdiff.hasDerivAt
          simpa [EuclideanSpace.inner_single_left, one_mul] using hin
        exact h0.sub (hasDerivAt_id s)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hF_cont hF_deriv hf_int,
        hγt, hγ0]; simp
    have hsq_ge : t ≤ ∫ s in (0 : ℝ)..t, f s ^ 2 := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s + 1) ^ 2 :=
        intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _
      have hexp : (fun s : ℝ ↦ (f s + 1) ^ 2) = fun s ↦ f s ^ 2 + 2 * f s + 1 :=
        funext fun s ↦ by ring
      rw [hexp, intervalIntegral.integral_add (hf2_int.add (hf_int.const_mul 2))
          intervalIntegrable_const,
        intervalIntegral.integral_add hf2_int (hf_int.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        hftc, sub_zero, smul_eq_mul] at hnn
      linarith
    linarith

/-! ### Section 3: 1D Gaussian Kernel, Convolution, and Chain Integration -/

private lemma continuous_prod_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∏ i ∈ s, f i x) := fun s ↦
    Finset.induction_on s (by simpa using continuous_const) fun a t ha ih ↦ by
      have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
        funext fun x ↦ Finset.prod_insert ha
      rw [heq]; exact (hf a).mul ih
  exact h Finset.univ
private def padPath {α : Type*} (a b : α) {m : ℕ} (x : Fin m → α) : Fin (m + 2) → α :=
  Fin.cons a (Fin.snoc x b)
private lemma continuous_padPath_apply {α : Type*} [TopologicalSpace α] (a b : α) {m : ℕ}
    (j : Fin (m + 2)) : Continuous (fun x : Fin m → α ↦ padPath a b x j) := by
  cases j using Fin.cases with
  | zero => simpa [padPath] using continuous_const
  | succ r =>
    simp only [padPath, Fin.cons_succ]
    refine Fin.lastCases (by simpa using continuous_const) (fun l ↦ ?_) r
    simpa using continuous_apply l
private def gauss1D (v x : ℝ) : ℝ :=
  (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / (2 * v))
private lemma gauss1D_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < gauss1D v x := by
  unfold gauss1D; positivity
private lemma gauss1D_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 ≤ gauss1D v x :=
  (gauss1D_pos hv x).le
private lemma continuous_gauss1D {v : ℝ} : Continuous (gauss1D v) := by unfold gauss1D; fun_prop
private lemma toNNReal_ne_zero_of_pos {v : ℝ} (hv : 0 < v) : v.toNNReal ≠ 0 := fun h ↦ by
  have := congrArg NNReal.toReal h; rw [Real.coe_toNNReal v hv.le, NNReal.coe_zero] at this
  exact hv.ne' this
private lemma gauss1D_eq_gaussianPDFReal {v : ℝ} (hv : 0 < v) (μ x : ℝ) :
    gauss1D v (x - μ) = ProbabilityTheory.gaussianPDFReal μ v.toNNReal x := by
  unfold gauss1D; rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  rw [Real.coe_toNNReal v hv.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 2; ring
private lemma integrable_gauss1D {v : ℝ} (hv : 0 < v) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ gauss1D v (x - μ)) := by
  simp_rw [gauss1D_eq_gaussianPDFReal hv μ]
  exact ProbabilityTheory.integrable_gaussianPDFReal μ v.toNNReal
private lemma integral_gauss1D {v : ℝ} (hv : 0 < v) (μ : ℝ) : ∫ x : ℝ, gauss1D v (x - μ) = 1 := by
  simp_rw [gauss1D_eq_gaussianPDFReal hv μ]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (toNNReal_ne_zero_of_pos hv)
private lemma gauss1D_conv {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (μ₁ μ₂ x y : ℝ) :
    ∫ z : ℝ, gauss1D v₁ (z - x - μ₁) * gauss1D v₂ (y - z - μ₂) =
      gauss1D (v₁ + v₂) (y - x - (μ₁ + μ₂)) := by
  let V := v₁ + v₂; have hV : 0 < V := add_pos hv₁ hv₂
  let σ := v₁ * v₂ / V; have hσ : 0 < σ := by positivity
  let w := y - x - (μ₁ + μ₂); let z₀ := x + μ₁ + (v₁ / V) * w
  have hfac : ∀ z : ℝ,
      gauss1D v₁ (z - x - μ₁) * gauss1D v₂ (y - z - μ₂) = gauss1D V w * gauss1D σ (z - z₀) :=
    fun z ↦ by
    unfold gauss1D
    have hpre : (2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi * V) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * σ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; dsimp only [σ]; field_simp [hV.ne']
    have hexp : -((z - x - μ₁) ^ 2) / (2 * v₁) + -((y - z - μ₂) ^ 2) / (2 * v₂) =
        -(w ^ 2) / (2 * V) + -((z - z₀) ^ 2) / (2 * σ) := by
      dsimp only [z₀, w, σ, V]; field_simp [hv₁.ne', hv₂.ne', hV.ne']; ring
    calc (2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-((z - x - μ₁) ^ 2) / (2 * v₁)) *
          ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-((y - z - μ₂) ^ 2) / (2 * v₂)))
        = ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-((z - x - μ₁) ^ 2) / (2 * v₁) + -((y - z - μ₂) ^ 2) / (2 * v₂)) := by
            rw [Real.exp_add]; ring
      _ = ((2 * Real.pi * V) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * σ) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(w ^ 2) / (2 * V) + -((z - z₀) ^ 2) / (2 * σ)) := by rw [hpre, hexp]
      _ = (2 * Real.pi * V) ^ (-(1 : ℝ) / 2) * Real.exp (-(w ^ 2) / (2 * V)) *
          ((2 * Real.pi * σ) ^ (-(1 : ℝ) / 2) * Real.exp (-((z - z₀) ^ 2) / (2 * σ))) := by
            rw [Real.exp_add]; ring
  simp_rw [hfac, integral_const_mul, integral_gauss1D hσ z₀, mul_one]; rfl
private lemma integrable_gauss1D_mul {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (μ₁ μ₂ x y : ℝ) :
    Integrable (fun z : ℝ ↦ gauss1D v₁ (z - x - μ₁) * gauss1D v₂ (y - z - μ₂)) := by
  have hbound : ∀ z : ℝ, gauss1D v₂ (y - z - μ₂) ≤ (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) :=
    fun z ↦ by
    unfold gauss1D
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))
  refine ((integrable_gauss1D hv₁ (x + μ₁)).const_mul
    ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2))).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_gauss1D.comp ((continuous_id.sub continuous_const).sub continuous_const)).mul
      (continuous_gauss1D.comp
        ((continuous_const.sub continuous_id).sub continuous_const))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg hv₁ _) (gauss1D_nonneg hv₂ _)),
      show z - (x + μ₁) = z - x - μ₁ by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound z) (gauss1D_nonneg hv₁ _)
private lemma lintegral_gauss1D_chain :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ) (_hv : ∀ k, 0 < v k) (μ : Fin (m + 1) → ℝ) (a b : ℝ),
      ∫⁻ x : Fin m → ℝ,
          ENNReal.ofReal (∏ k : Fin (m + 1),
            gauss1D (v k) (padPath a b x k.succ - padPath a b x k.castSucc - μ k)) =
        ENNReal.ofReal (gauss1D (∑ k : Fin (m + 1), v k) (b - a - ∑ k : Fin (m + 1), μ k)) := by
  intro m
  induction m with
  | zero =>
    intro v _ μ a b
    have hconst : (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (∏ k : Fin 1,
        gauss1D (v k) (padPath a b x k.succ - padPath a b x k.castSucc - μ k))) =
        fun _ ↦ ENNReal.ofReal (gauss1D (v 0) (b - a - μ 0)) := by
      ext x; rw [Fin.prod_univ_one]
      have hs : Fin.snoc (α := fun _ ↦ ℝ) x b (0 : Fin 1) = b := by
        simpa using Fin.snoc_last (α := fun _ ↦ ℝ) b x
      simp [padPath, hs]
    rw [hconst, lintegral_const,
      show volume (Set.univ : Set (Fin 0 → ℝ)) = 1 by simp [volume_pi], mul_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
  | succ m ih =>
    intro v hv μ a b
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding]
    have htail : ∀ (p : ℝ × (Fin m → ℝ)) (i : Fin (m + 2)),
        padPath a b (eqv p) i.succ = padPath p.1 b p.2 i := fun p i ↦ by
      simp only [padPath, Fin.cons_succ]
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      rw [Fin.snoc_castSucc]
      cases j using Fin.cases with | zero => simp [eqv] | succ r => simp [eqv]
    have hrew : (fun p : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (∏ k : Fin (m + 2),
        gauss1D (v k) (padPath a b (eqv p) k.succ - padPath a b (eqv p) k.castSucc - μ k))) =
        fun p ↦ ENNReal.ofReal (gauss1D (v 0) (p.1 - a - μ 0)) *
          ENNReal.ofReal (∏ k : Fin (m + 1),
            gauss1D (v k.succ) (padPath p.1 b p.2 k.succ - padPath p.1 b p.2 k.castSucc -
              μ k.succ)) := by
      ext p; rw [Fin.prod_univ_succ]
      have h0 : padPath a b (eqv p) (0 : Fin (m + 2)).succ = p.1 := by
        simpa [padPath] using htail p 0
      have h0' : padPath a b (eqv p) (0 : Fin (m + 2)).castSucc = a := by simp [padPath]
      rw [h0, h0', ENNReal.ofReal_mul (gauss1D_nonneg (hv 0) _)]
      congr 2; exact Finset.prod_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ, htail, htail]
    have hcont_inner : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        ∏ k : Fin (m + 1),
          gauss1D (v k.succ)
            (padPath p.1 b p.2 k.succ - padPath p.1 b p.2 k.castSucc - μ k.succ)) := by
      have hc : ∀ j : Fin (m + 2), Continuous (fun p : ℝ × (Fin m → ℝ) ↦ padPath p.1 b p.2 j) :=
        fun j ↦ by
        cases j using Fin.cases with
        | zero => simpa [padPath] using continuous_fst
        | succ r =>
          simp only [padPath, Fin.cons_succ]
          refine Fin.lastCases (by simpa using continuous_const) (fun l ↦ ?_) r
          have heq : (fun p : ℝ × (Fin m → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 b l.castSucc) =
              fun p ↦ p.2 l := funext fun p ↦ by simp
          rw [heq]; exact (continuous_apply l).comp continuous_snd
      exact continuous_prod_univ fun k ↦
        continuous_gauss1D.comp (((hc k.succ).sub (hc k.castSucc)).sub continuous_const)
    have hmeas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        ENNReal.ofReal (gauss1D (v 0) (p.1 - a - μ 0)) *
          ENNReal.ofReal (∏ k : Fin (m + 1),
            gauss1D (v k.succ) (padPath p.1 b p.2 k.succ - padPath p.1 b p.2 k.castSucc -
              μ k.succ))) :=
      ((continuous_gauss1D.comp ((continuous_fst.sub continuous_const).sub
        continuous_const)).measurable.ennreal_ofReal).mul hcont_inner.measurable.ennreal_ofReal
    rw [hrew, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ x₀ : ℝ,
        ∫⁻ x_tail : Fin m → ℝ,
            ENNReal.ofReal (gauss1D (v 0) (x₀ - a - μ 0)) *
              ENNReal.ofReal (∏ k : Fin (m + 1),
                gauss1D (v k.succ) (padPath x₀ b x_tail k.succ -
                  padPath x₀ b x_tail k.castSucc - μ k.succ)) =
          ENNReal.ofReal (gauss1D (v 0) (x₀ - a - μ 0) *
            gauss1D (∑ k : Fin (m + 1), v k.succ) (b - x₀ - ∑ k : Fin (m + 1), μ k.succ)) :=
      fun x₀ ↦ by
      have hm_x : Measurable (fun x_tail : Fin m → ℝ ↦ ENNReal.ofReal (∏ k : Fin (m + 1),
          gauss1D (v k.succ) (padPath x₀ b x_tail k.succ - padPath x₀ b x_tail k.castSucc -
            μ k.succ))) :=
        (hcont_inner.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hm_x,
        ih (fun k ↦ v k.succ) (fun k ↦ hv k.succ) (fun k ↦ μ k.succ) x₀ b,
        ← ENNReal.ofReal_mul (gauss1D_nonneg (hv 0) _)]
    simp_rw [hinner]
    have hv_sum : 0 < ∑ k : Fin (m + 1), v k.succ :=
      Finset.sum_pos (fun k _ ↦ hv k.succ) Finset.univ_nonempty
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_gauss1D_mul (hv 0) hv_sum (μ 0) (∑ k : Fin (m + 1), μ k.succ) a b)
        (.of_forall fun x₀ ↦ mul_nonneg (gauss1D_nonneg (hv 0) _) (gauss1D_nonneg hv_sum _)),
      gauss1D_conv (hv 0) hv_sum (μ 0) (∑ k : Fin (m + 1), μ k.succ) a b,
      show v 0 + ∑ k : Fin (m + 1), v k.succ = ∑ k : Fin (m + 2), v k from
        (Fin.sum_univ_succ v).symm,
      show μ 0 + ∑ k : Fin (m + 1), μ k.succ = ∑ k : Fin (m + 2), μ k from
        (Fin.sum_univ_succ μ).symm]
private lemma stepKernel_witness_eq {Δt : ℝ} (hΔt : 0 < Δt) (s : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    stepKernel Δt (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
        variableCoeffDiffusionWitness.A s p q =
      gauss1D (Δt * varCoeffA (p 1)) (q 0 - p 0 - Δt) * gauss1D Δt (q 1 - p 1) := by
  have hpd := varCoeffMatrix_posDef p
  have hrange := mem_range_varCoeffMatrix p (Δt⁻¹ • (q - p) - EuclideanSpace.single 0 1)
  rw [stepKernel_def]
  change Set.indicator (LinearMap.range (varCoeffMatrix p).toEuclideanLin : Set _)
      (fun z ↦ stepNormalization Δt (varCoeffMatrix p) *
        Real.exp (-Δt * ((1 / 2 : ℝ) *
          ⟪z, (varCoeffMatrix p).hermitianPseudoInverse.toEuclideanLin z⟫_ℝ - 0)))
      (Δt⁻¹ • (q - p) - EuclideanSpace.single 0 1) = _
  rw [Set.indicator_of_mem hrange, stepNormalization_of_posDef hΔt hpd,
    Matrix.hermitianPseudoInverse_of_posDef hpd, varCoeffMatrix_det, varCoeffMatrix_inv_inner,
    sub_zero]
  simp only [Fintype.card_fin, Nat.cast_ofNat, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    single0_coord0, single0_coord1, sub_zero]
  unfold gauss1D
  have hApos : 0 < varCoeffA (p 1) := varCoeffA_pos (p 1)
  have hpre : (2 * Real.pi * Δt) ^ (-(2 : ℝ) / 2) * (varCoeffA (p 1)) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * (Δt * varCoeffA (p 1))) ^ (-(1 : ℝ) / 2) *
        (2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2) := by
    have h1 : (2 * Real.pi * (Δt * varCoeffA (p 1))) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2) * (varCoeffA (p 1)) ^ (-(1 : ℝ) / 2) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) hApos.le]
    rw [h1, show (2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2) * (varCoeffA (p 1)) ^ (-(1 : ℝ) / 2) *
        (2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2) =
        ((2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * Δt) ^ (-(1 : ℝ) / 2)) *
          (varCoeffA (p 1)) ^ (-(1 : ℝ) / 2) by ring,
      ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hexp : -Δt * ((1 / 2 : ℝ) * ((varCoeffA (p 1))⁻¹ * (Δt⁻¹ * (q 0 - p 0) - 1) ^ 2 +
      (Δt⁻¹ * (q 1 - p 1)) ^ 2)) =
      -((q 0 - p 0 - Δt) ^ 2) / (2 * (Δt * varCoeffA (p 1))) +
        -((q 1 - p 1) ^ 2) / (2 * Δt) := by
    field_simp [hΔt.ne', hApos.ne']; ring
  rw [hpre, hexp, Real.exp_add]; ring
private def splitPathsEquiv (m : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin 2)) ≃ᵐ (Fin m → ℝ) × (Fin m → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin m ↦
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m))
private lemma volume_preserving_splitPathsEquiv (m : ℕ) :
    MeasurePreserving (splitPathsEquiv m) volume volume := by
  unfold splitPathsEquiv
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)
      volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  have h3 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m))
      volume volume := by
    simpa [Measure.volume_eq_prod, volume_pi] using
      MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
        (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ (volume : Measure ℝ))
  exact h3.comp (MeasureTheory.volume_preserving_pi fun _ : Fin m ↦ h1)
private lemma padPath_split_zero (m : ℕ) (x y : Fin m → ℝ) (k : Fin (m + 2)) :
    (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 ((splitPathsEquiv m).symm (x, y)) k) 0 =
      padPath (0 : ℝ) 0 x k := by
  cases k using Fin.cases with
  | zero => simp [padPath]
  | succ r => simp only [padPath,
    Fin.cons_succ]; refine Fin.lastCases (by simp) (fun _ ↦ by simp; rfl) r
private lemma padPath_split_one (m : ℕ) (x y : Fin m → ℝ) (k : Fin (m + 2)) :
    (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 ((splitPathsEquiv m).symm (x, y)) k) 1 =
      padPath (0 : ℝ) 0 y k := by
  cases k using Fin.cases with
  | zero => simp [padPath]
  | succ r => simp only [padPath,
    Fin.cons_succ]; refine Fin.lastCases (by simp) (fun _ ↦ by simp; rfl) r
private lemma continuous_witnessPathWeight (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : Fin m → EuclideanSpace ℝ (Fin 2) ↦
      discretePathWeight (m + 1) t (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
        variableCoeffDiffusionWitness.A (padPath 0 0 z)) := by
  let Δt : ℝ := t / ((m + 1 : ℕ) : ℝ)
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hfeq : (fun z : Fin m → EuclideanSpace ℝ (Fin 2) ↦
        discretePathWeight (m + 1) t (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
          variableCoeffDiffusionWitness.A (padPath 0 0 z)) =
      fun z ↦ ∏ k : Fin (m + 1),
        (gauss1D (Δt * varCoeffA ((padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.castSucc) 1))
          ((padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.succ) 0 -
            (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.castSucc) 0 - Δt) *
        gauss1D Δt ((padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.succ) 1 -
          (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.castSucc) 1)) := by
    ext z; rw [discretePathWeight_def]
    exact Finset.prod_congr rfl fun k _ ↦ stepKernel_witness_eq hΔt _ _ _
  rw [hfeq]
  refine continuous_prod_univ fun k ↦ Continuous.mul ?_ ?_
  · have hv_c : Continuous (fun z : Fin m → EuclideanSpace ℝ (Fin 2) ↦
        Δt * varCoeffA ((padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.castSucc) 1)) :=
      continuous_const.mul (contDiff_varCoeffA.continuous.comp
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
          (continuous_padPath_apply 0 0 k.castSucc)))
    have hx_c : Continuous (fun z : Fin m → EuclideanSpace ℝ (Fin 2) ↦
        (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.succ) 0 -
          (padPath (0 : EuclideanSpace ℝ (Fin 2)) 0 z k.castSucc) 0 - Δt) :=
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_padPath_apply 0 0 k.succ)).sub
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          (continuous_padPath_apply 0 0 k.castSucc))).sub continuous_const
    unfold gauss1D
    refine Continuous.mul ?_ (Real.continuous_exp.comp ?_)
    · exact Continuous.rpow (continuous_const.mul hv_c) continuous_const
        (fun _ ↦ Or.inl (mul_pos (by positivity) (mul_pos hΔt (varCoeffA_pos _))).ne')
    · exact (hx_c.pow 2).neg.div (continuous_const.mul hv_c)
        (fun _ ↦ (mul_pos two_pos (mul_pos hΔt (varCoeffA_pos _))).ne')
  · exact continuous_gauss1D.comp
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_padPath_apply 0 0 k.succ)).sub
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
          (continuous_padPath_apply 0 0 k.castSucc)))
private lemma discretePathWeight_witness_split (m : ℕ) {t : ℝ} (ht : 0 < t) (x y : Fin m → ℝ) :
    let Δt := t / ((m + 1 : ℕ) : ℝ)
    discretePathWeight (m + 1) t (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
        variableCoeffDiffusionWitness.A (padPath 0 0 ((splitPathsEquiv m).symm (x, y))) =
      (∏ k : Fin (m + 1),
        gauss1D (Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc))
          (padPath (0 : ℝ) 0 x k.succ - padPath (0 : ℝ) 0 x k.castSucc - Δt)) *
      (∏ k : Fin (m + 1),
        gauss1D Δt (padPath (0 : ℝ) 0 y k.succ - padPath (0 : ℝ) 0 y k.castSucc)) := by
  intro Δt
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  rw [discretePathWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [stepKernel_witness_eq hΔt]; simp_rw [padPath_split_zero, padPath_split_one]
private lemma measurable_gauss1D_chain (m : ℕ) (v μ : Fin (m + 1) → ℝ) (a b : ℝ) :
    Measurable (fun x : Fin m → ℝ ↦ ENNReal.ofReal (∏ k : Fin (m + 1),
      gauss1D (v k) (padPath a b x k.succ - padPath a b x k.castSucc - μ k))) := by
  have hc : Continuous (fun x : Fin m → ℝ ↦ ∏ k : Fin (m + 1),
      gauss1D (v k) (padPath a b x k.succ - padPath a b x k.castSucc - μ k)) :=
    continuous_prod_univ fun k ↦ by
      have hsub : Continuous (fun x : Fin m → ℝ ↦
          padPath a b x k.succ - padPath a b x k.castSucc - μ k) :=
        ((continuous_padPath_apply a b k.succ).sub
          (continuous_padPath_apply a b k.castSucc)).sub continuous_const
      exact continuous_gauss1D.comp hsub
  exact hc.measurable.ennreal_ofReal
private lemma lintegral_discretePathWeight_witness (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let Δt := t / ((m + 1 : ℕ) : ℝ)
    ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (discretePathWeight (m + 1) t (fun _ _ ↦ 0)
          variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A (padPath 0 0 z)) =
      ∫⁻ y : Fin m → ℝ,
        ENNReal.ofReal
          (gauss1D (∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) (-t) *
            ∏ k : Fin (m + 1),
              gauss1D Δt (padPath (0 : ℝ) 0 y k.succ - padPath (0 : ℝ) 0 y k.castSucc)) := by
  intro Δt
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hmp := (volume_preserving_splitPathsEquiv m).symm
  rw [← hmp.lintegral_comp_emb (splitPathsEquiv m).symm.measurableEmbedding]
  have hrew : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ENNReal.ofReal (discretePathWeight (m + 1) t (fun _ _ ↦ 0)
        variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A
        (padPath 0 0 ((splitPathsEquiv m).symm p)))) =
      fun p ↦
        ENNReal.ofReal (∏ k : Fin (m + 1),
          gauss1D (Δt * varCoeffA (padPath (0 : ℝ) 0 p.2 k.castSucc))
            (padPath (0 : ℝ) 0 p.1 k.succ - padPath (0 : ℝ) 0 p.1 k.castSucc - Δt)) *
        ENNReal.ofReal (∏ k : Fin (m + 1),
          gauss1D Δt (padPath (0 : ℝ) 0 p.2 k.succ - padPath (0 : ℝ) 0 p.2 k.castSucc)) := by
    ext ⟨x, y⟩
    rw [discretePathWeight_witness_split m ht x y,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
        gauss1D_nonneg (mul_pos hΔt (varCoeffA_pos _)) _)]
  have hmeas_lhs : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ENNReal.ofReal (discretePathWeight (m + 1) t (fun _ _ ↦ 0)
        variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A
        (padPath 0 0 ((splitPathsEquiv m).symm p)))) :=
    (continuous_witnessPathWeight m ht).measurable.ennreal_ofReal.comp
      (splitPathsEquiv m).symm.measurable
  rw [hrew, Measure.volume_eq_prod, lintegral_prod_symm _ (hrew ▸ hmeas_lhs).aemeasurable]
  refine lintegral_congr fun y ↦ ?_; dsimp only
  rw [lintegral_mul_const _ (measurable_gauss1D_chain m
      (fun k ↦ Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) (fun _ ↦ Δt) 0 0),
    lintegral_gauss1D_chain m (fun k ↦ Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc))
      (fun k ↦ mul_pos hΔt (varCoeffA_pos _)) (fun _ ↦ Δt) 0 0]
  have hsum_dt : (0 : ℝ) - 0 - ∑ _k : Fin (m + 1), Δt = -t := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, Δt]
    rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), zero_sub]
  have hV_pos : 0 < ∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc) :=
    Finset.sum_pos (fun k _ ↦ mul_pos hΔt (varCoeffA_pos _)) Finset.univ_nonempty
  rw [hsum_dt, ← ENNReal.ofReal_mul (gauss1D_nonneg hV_pos _)]

/-! ### Section 4: Lyapunov Contraction and Uniform Transition-Weight Upper Bound -/

private lemma sum_varCoeffA_ge (m : ℕ) {t : ℝ} (ht : 0 < t) (y : Fin m → ℝ) :
    let Δt := t / ((m + 1 : ℕ) : ℝ)
    t ≤ ∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc) := by
  intro Δt
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  calc t = ∑ _k : Fin (m + 1), Δt := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Δt]
        rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    _ ≤ ∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc) :=
        Finset.sum_le_sum fun k _ ↦ by
          nlinarith [one_le_varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)]
private lemma gauss1D_neg_le_exp_linear {t V : ℝ} (ht : 0 < t) (hV : t ≤ V) :
    gauss1D V (-t) ≤
      (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3)) * Real.exp ((1 / 18 : ℝ) * V) := by
  have hVpos : 0 < V := lt_of_lt_of_le ht hV
  unfold gauss1D
  have hpre : (2 * Real.pi * V) ^ (-(1 : ℝ) / 2) ≤ (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
  have hexp_le : -((-t) ^ 2) / (2 * V) ≤ -(t / 3) + (1 / 18 : ℝ) * V := by
    have hdiff : -(t / 3) + (1 / 18 : ℝ) * V - -((-t) ^ 2) / (2 * V) =
        (V - 3 * t) ^ 2 / (18 * V) := by field_simp [hVpos.ne']; ring
    linarith [div_nonneg (sq_nonneg (V - 3 * t)) (by linarith : (0 : ℝ) ≤ 18 * V)]
  have hexp : Real.exp (-((-t) ^ 2) / (2 * V)) ≤
      Real.exp (-(t / 3)) * Real.exp ((1 / 18 : ℝ) * V) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le
  calc (2 * Real.pi * V) ^ (-(1 : ℝ) / 2) * Real.exp (-((-t) ^ 2) / (2 * V))
      ≤ (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
          (Real.exp (-(t / 3)) * Real.exp ((1 / 18 : ℝ) * V)) :=
        mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3)) * Real.exp ((1 / 18 : ℝ) * V) := by
        ring
private lemma integral_gauss1D_mul_cos {Δt : ℝ} (hΔt : 0 < Δt) (u : ℝ) :
    ∫ z : ℝ, gauss1D Δt (z - u) * Real.cos (2 * Real.pi * z) =
      Real.exp (-2 * Real.pi ^ 2 * Δt) * Real.cos (2 * Real.pi * u) := by
  let v : ℝ≥0 := Δt.toNNReal
  have hv : v ≠ 0 := toNNReal_ne_zero_of_pos hΔt
  have hv_eq : (v : ℝ) = Δt := Real.coe_toNNReal Δt hΔt.le
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := u) (v := v) (2 * Real.pi)
  have hlhs : (charFun (ProbabilityTheory.gaussianReal u v) (2 * Real.pi)).re =
      ∫ z : ℝ, gauss1D Δt (z - u) * Real.cos (2 * Real.pi * z) := by
    rw [charFun_apply_real, ProbabilityTheory.gaussianReal_of_var_ne_zero u hv,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF u v)
        (.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
    have hint_c : Integrable (fun z : ℝ ↦
        (ProbabilityTheory.gaussianPDF u v z).toReal •
          Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (z : ℂ) * Complex.I)) := by
      refine (ProbabilityTheory.integrable_gaussianPDFReal u v).mono' ?_ (.of_forall fun z ↦ ?_)
      · exact (ProbabilityTheory.measurable_gaussianPDF u v).ennreal_toReal.aestronglyMeasurable
          |>.smul (by fun_prop)
      · rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          show ((2 * Real.pi : ℝ) : ℂ) * (z : ℂ) * Complex.I =
            (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, ProbabilityTheory.toReal_gaussianPDF]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    rw [show ((2 * Real.pi : ℝ) : ℂ) * (z : ℂ) * Complex.I =
      (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ProbabilityTheory.toReal_gaussianPDF,
      gauss1D_eq_gaussianPDFReal hΔt u z, Complex.exp_ofReal_mul_I_re, v]
  have hrhs : (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (u : ℂ) * Complex.I -
      (v : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ 2 / 2)).re =
      Real.exp (-2 * Real.pi ^ 2 * Δt) * Real.cos (2 * Real.pi * u) := by
    have hv_coe : (v : ℂ) = (Δt : ℂ) := by exact_mod_cast hv_eq
    have hsplit : ((2 * Real.pi : ℝ) : ℂ) * (u : ℂ) * Complex.I -
        (v : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ 2 / 2 =
        ((-2 * Real.pi ^ 2 * Δt : ℝ) : ℂ) + (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      rw [hv_coe]; push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [← hlhs, hcf]; simpa using hrhs
private def lyapPsi (u : ℝ) : ℝ :=
  1 + (1 / 324 : ℝ) * Real.cos (2 * Real.pi * u)
private lemma lyapPsi_lower (u : ℝ) : (323 / 324 : ℝ) ≤ lyapPsi u := by
  unfold lyapPsi; linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
private lemma lyapPsi_pos (u : ℝ) : 0 < lyapPsi u :=
  lt_of_lt_of_le (by norm_num) (lyapPsi_lower u)
private lemma lyapPsi_zero : lyapPsi 0 = 325 / 324 := by unfold lyapPsi; simp; norm_num
private lemma integrable_gauss1D_mul_lyapPsi {Δt : ℝ} (hΔt : 0 < Δt) (u : ℝ) :
    Integrable (fun z : ℝ ↦ gauss1D Δt (z - u) * lyapPsi z) := by
  refine ((integrable_gauss1D hΔt u).const_mul (325 / 324 : ℝ)).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((continuous_gauss1D.comp (continuous_id.sub continuous_const)).mul
      (continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg hΔt _) (lyapPsi_pos z).le)]
    have hle : lyapPsi z ≤ 325 / 324 := by
      unfold lyapPsi; linarith [Real.cos_le_one (2 * Real.pi * z)]
    nlinarith [gauss1D_nonneg hΔt (z - u)]
private lemma one_step_lyapunov_contraction {Δt : ℝ} (hΔt : 0 < Δt) (hΔt_le : Δt ≤ 1 / 100)
    (u : ℝ) :
    Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA u) *
        (∫ z : ℝ, gauss1D Δt (z - u) * lyapPsi z) ≤
      Real.exp ((13 / 108 : ℝ) * Δt) * lyapPsi u := by
  have hint_cos : Integrable (fun z : ℝ ↦ gauss1D Δt (z - u) * Real.cos (2 * Real.pi * z)) := by
    refine (integrable_gauss1D hΔt u).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((continuous_gauss1D.comp (continuous_id.sub continuous_const)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss1D_nonneg hΔt _)]
      nlinarith [Real.abs_cos_le_one (2 * Real.pi * z), gauss1D_nonneg hΔt (z - u)]
  have hint_val : ∫ z : ℝ, gauss1D Δt (z - u) * lyapPsi z =
      1 + (1 / 324 : ℝ) * Real.exp (-2 * Real.pi ^ 2 * Δt) * Real.cos (2 * Real.pi * u) := by
    have hsplit : (fun z : ℝ ↦ gauss1D Δt (z - u) * lyapPsi z) =
        fun z ↦ gauss1D Δt (z - u) +
          (1 / 324 : ℝ) * (gauss1D Δt (z - u) * Real.cos (2 * Real.pi * z)) := by
      ext z; unfold lyapPsi; ring
    rw [hsplit, integral_add (integrable_gauss1D hΔt u) (hint_cos.const_mul _),
      integral_const_mul, integral_gauss1D hΔt u, integral_gauss1D_mul_cos hΔt u]; ring
  rw [hint_val]
  let c : ℝ := Real.cos (2 * Real.pi * u)
  have hc_lo : -1 ≤ c := Real.neg_one_le_cos _
  have hc_hi : c ≤ 1 := Real.cos_le_one _
  let x : ℝ := 2 * Real.pi ^ 2 * Δt
  have hpi2_lo : (19.7 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hpi2_hi : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hx_lo : 19.7 * Δt ≤ x := by dsimp [x]; nlinarith
  have hx_hi : x ≤ 20 * Δt := by dsimp [x]; nlinarith
  let α : ℝ := 1 - Real.exp (-x)
  have hα_hi : α ≤ 20 * Δt := by linarith [Real.add_one_le_exp (-x)]
  have hα_lo : 16 * Δt ≤ α := by
    have h2 : (1 + x) * Real.exp (-x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x)
        (Real.exp_pos (-x)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    exact le_of_mul_le_mul_left (by dsimp [α]; nlinarith : (1 + x) * (16 * Δt) ≤ (1 + x) * α)
      (by linarith)
  let u_exp : ℝ := ((6 * c - 1) / 108) * Δt
  have hexp_diff : Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA u) =
      Real.exp ((13 / 108 : ℝ) * Δt) * Real.exp u_exp := by
    rw [← Real.exp_add]; congr 1; rw [varCoeffA_apply]; dsimp only [c, u_exp]; ring
  rw [hexp_diff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hexp_u : (1 - u_exp) * Real.exp u_exp ≤ 1 := by
    have := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-u_exp)] : 1 - u_exp ≤ Real.exp (-u_exp))
      (Real.exp_pos u_exp).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have hcore : 1 + (1 / 324 : ℝ) * Real.exp (-x) * c ≤ (1 - u_exp) * lyapPsi u := by
    rw [show Real.exp (-x) = 1 - α by dsimp [α]; ring,
      show lyapPsi u = 1 + (1 / 324 : ℝ) * c from rfl]
    by_cases hc0 : 0 ≤ c
    · have hpoly : (0 : ℝ) ≤ 324 - 215 * c - 6 * c ^ 2 := by nlinarith
      have hαc : 16 * Δt * c ≤ α * c := mul_le_mul_of_nonneg_right hα_lo hc0
      have hdiff : (1 - u_exp) * (1 + (1 / 324 : ℝ) * c) - (1 + (1 / 324 : ℝ) * (1 - α) * c) =
          (324 - 215 * c - 6 * c ^ 2) / 34992 * Δt + (α * c - 16 * Δt * c) / 324 := by
        dsimp only [u_exp]; ring
      nlinarith
    · push Not at hc0
      have hpoly : (0 : ℝ) ≤ 324 + 217 * c - 6 * c ^ 2 := by nlinarith
      have hαc : 20 * Δt * c ≤ α * c := mul_le_mul_of_nonpos_right hα_hi hc0.le
      have hdiff : (1 - u_exp) * (1 + (1 / 324 : ℝ) * c) - (1 + (1 / 324 : ℝ) * (1 - α) * c) =
          (324 + 217 * c - 6 * c ^ 2) / 34992 * Δt + (α * c - 20 * Δt * c) / 324 := by
        dsimp only [u_exp]; ring
      nlinarith
  have hmul := mul_le_mul_of_nonneg_left hcore (Real.exp_pos u_exp).le
  have hstep2 : Real.exp u_exp * ((1 - u_exp) * lyapPsi u) ≤ lyapPsi u := by
    rw [show Real.exp u_exp * ((1 - u_exp) * lyapPsi u) =
      ((1 - u_exp) * Real.exp u_exp) * lyapPsi u by ring]
    nlinarith [lyapPsi_pos u]
  rw [show -2 * Real.pi ^ 2 * Δt = -x by dsimp [x]; ring]
  exact hmul.trans hstep2
private def lyapChain (Δt : ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x₀, _ => lyapPsi x₀
  | n + 1, x₀, w =>
    Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) * gauss1D Δt (w 0 - x₀) *
      lyapChain Δt n (w 0) (Fin.tail w)
private lemma lyapChain_nonneg {Δt : ℝ} (hΔt : 0 < Δt) :
    ∀ (n : ℕ) (x₀ : ℝ) (w : Fin n → ℝ), 0 ≤ lyapChain Δt n x₀ w
  | 0, x₀, _ => (lyapPsi_pos x₀).le
  | n + 1, x₀, w =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hΔt (w 0 - x₀)))
      (lyapChain_nonneg hΔt n (w 0) (Fin.tail w))
private lemma continuous_lyapChain (Δt : ℝ) :
    ∀ n : ℕ, Continuous (fun p : ℝ × (Fin n → ℝ) ↦ lyapChain Δt n p.1 p.2)
  | 0 => by
    simp only [lyapChain, lyapPsi]
    exact continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
  | n + 1 => by
    simp only [lyapChain]
    have h1 : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA p.1)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (contDiff_varCoeffA.continuous.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ gauss1D Δt (p.2 0 - p.1)) :=
      continuous_gauss1D.comp (((continuous_apply 0).comp continuous_snd).sub continuous_fst)
    have htail : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ (p.2 0, Fin.tail p.2)) :=
      ((continuous_apply 0).comp continuous_snd).prodMk
        (continuous_pi fun j ↦ (continuous_apply j.succ).comp continuous_snd)
    exact (h1.mul h2).mul ((continuous_lyapChain Δt n).comp htail)
private lemma lyapChain_eq_prod (Δt : ℝ) :
    ∀ (n : ℕ) (x₀ : ℝ) (w : Fin n → ℝ),
      lyapChain Δt n x₀ w =
        (∏ k : Fin n,
          Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (Fin.cons (α := fun _ ↦ ℝ) x₀ w k.castSucc)) *
            gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) x₀ w k.succ -
              Fin.cons (α := fun _ ↦ ℝ) x₀ w k.castSucc)) *
        lyapPsi (Fin.cons (α := fun _ ↦ ℝ) x₀ w (Fin.last n))
  | 0, _, _ => by simp [lyapChain]
  | n + 1, x₀, w => by
    rw [lyapChain, lyapChain_eq_prod Δt n (w 0) (Fin.tail w), Fin.prod_univ_succ]
    have hcons : ∀ j : Fin (n + 1),
        Fin.cons (α := fun _ ↦ ℝ) x₀ w j.succ = Fin.cons (w 0) (Fin.tail w) j := fun j ↦ by
      rw [Fin.cons_succ]; cases j using Fin.cases with | zero => simp | succ r => simp [Fin.tail]
    have hlast : Fin.cons (α := fun _ ↦ ℝ) x₀ w (Fin.last (n + 1)) =
        Fin.cons (w 0) (Fin.tail w) (Fin.last n) := by simp
    have hprod : ∏ k : Fin n,
        (Real.exp ((1 / 18 : ℝ) * Δt *
            varCoeffA (Fin.cons (α := fun _ ↦ ℝ) x₀ w k.succ.castSucc)) *
          gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) x₀ w k.succ.succ -
            Fin.cons (α := fun _ ↦ ℝ) x₀ w k.succ.castSucc)) =
        ∏ k : Fin n,
          (Real.exp ((1 / 18 : ℝ) * Δt *
              varCoeffA (Fin.cons (α := fun _ ↦ ℝ) (w 0) (Fin.tail w) k.castSucc)) *
            gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) (w 0) (Fin.tail w) k.succ -
              Fin.cons (α := fun _ ↦ ℝ) (w 0) (Fin.tail w) k.castSucc)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ, hcons k.castSucc, hcons k.succ]
    rw [hlast, hprod, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]; ring
private lemma lintegral_lyapChain_le {Δt : ℝ} (hΔt : 0 < Δt) (hΔt_le : Δt ≤ 1 / 100) :
    ∀ (n : ℕ) (x₀ : ℝ),
      ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (lyapChain Δt n x₀ w) ≤
        ENNReal.ofReal (Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt) * lyapPsi x₀) := by
  intro n
  induction n with
  | zero =>
    intro x₀
    simp only [lyapChain, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul]
    rw [lintegral_const, show volume (Set.univ : Set (Fin 0 → ℝ)) = 1 by simp [volume_pi], mul_one]
  | succ n ih =>
    intro x₀
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding]
    have hrew : (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (lyapChain Δt (n + 1) x₀ (eqv p))) =
        fun p ↦ ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
          gauss1D Δt (p.1 - x₀)) * ENNReal.ofReal (lyapChain Δt n p.1 p.2) := by
      ext p
      simp only [lyapChain, eqv, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons]
      exact ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hΔt _))
    have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
          gauss1D Δt (p.1 - x₀)) * ENNReal.ofReal (lyapChain Δt n p.1 p.2)) :=
      ((continuous_const.mul (continuous_gauss1D.comp
        (continuous_fst.sub continuous_const))).measurable.ennreal_ofReal).mul
        (continuous_lyapChain Δt n).measurable.ennreal_ofReal
    rw [hrew, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    have hstep1 : ∫⁻ z : ℝ,
          ∫⁻ w_tail : Fin n → ℝ,
            ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
              gauss1D Δt (z - x₀)) * ENNReal.ofReal (lyapChain Δt n z w_tail) ≤
        ∫⁻ z : ℝ,
          ENNReal.ofReal (Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt)) *
            ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
              (gauss1D Δt (z - x₀) * lyapPsi z)) := by
      refine lintegral_mono fun z ↦ ?_
      have hm_z : Measurable (fun w_tail : Fin n → ℝ ↦ ENNReal.ofReal (lyapChain Δt n z w_tail)) :=
        ((continuous_lyapChain Δt n).comp
          (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hm_z]
      calc ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) * gauss1D Δt (z - x₀)) *
              ∫⁻ w_tail : Fin n → ℝ, ENNReal.ofReal (lyapChain Δt n z w_tail)
          ≤ ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) * gauss1D Δt (z - x₀)) *
              ENNReal.ofReal (Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt) * lyapPsi z) := by
            gcongr; exact ih z
        _ = ENNReal.ofReal (Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt)) *
              ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
                (gauss1D Δt (z - x₀) * lyapPsi z)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hΔt _)),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    refine hstep1.trans ?_
    have hm_outer : Measurable (fun z : ℝ ↦
        ENNReal.ofReal (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) *
          (gauss1D Δt (z - x₀) * lyapPsi z))) :=
      (continuous_const.mul ((continuous_gauss1D.comp (continuous_id.sub continuous_const)).mul
        (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))))).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ hm_outer,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_gauss1D_mul_lyapPsi hΔt x₀).const_mul _)
        (.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (gauss1D_nonneg hΔt _) (lyapPsi_pos z).le)),
      integral_const_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt) *
          (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA x₀) * ∫ z : ℝ, gauss1D Δt (z - x₀) * lyapPsi z)
        ≤ Real.exp ((13 / 108 : ℝ) * (n : ℝ) * Δt) *
          (Real.exp ((13 / 108 : ℝ) * Δt) * lyapPsi x₀) :=
            mul_le_mul_of_nonneg_left (one_step_lyapunov_contraction hΔt hΔt_le x₀)
              (Real.exp_pos _).le
      _ = Real.exp ((13 / 108 : ℝ) * ((n + 1 : ℕ) : ℝ) * Δt) * lyapPsi x₀ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
private lemma lintegral_fin_add_split :
    ∀ (K q : ℕ) (f : (Fin (K + q) → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ y : Fin (K + q) → ℝ, f y =
        ∫⁻ yL : Fin K → ℝ, ∫⁻ yR : Fin q → ℝ, f (Fin.append yL yR) := by
  intro K
  induction K with
  | zero =>
    intro q f _hf
    let e0 : (Fin (0 + q) → ℝ) ≃ᵐ (Fin q → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (Nat.zero_add q))
    have hmp := (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ ↦ ℝ) (finCongr (Nat.zero_add q))).symm
    rw [← hmp.lintegral_comp_emb e0.symm.measurableEmbedding]
    have hconst : (fun yL : Fin 0 → ℝ ↦ ∫⁻ yR : Fin q → ℝ, f (Fin.append yL yR)) =
        fun _ ↦ ∫⁻ yR : Fin q → ℝ, f (e0.symm yR) := by
      ext yL; refine lintegral_congr fun yR ↦ ?_
      congr 1; ext i
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add q) i) := by ext; simp
      rw [hi, Fin.append_right]; simp [e0, MeasurableEquiv.piCongrLeft, finCongr]
    rw [hconst, lintegral_const,
      show volume (Set.univ : Set (Fin 0 → ℝ)) = 1 by simp [volume_pi], mul_one]
  | succ K ih =>
    intro q f hf
    let eCast : (Fin ((K + 1) + q) → ℝ) ≃ᵐ (Fin ((K + q) + 1) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega))
    have hmp1 := (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ ↦ ℝ) (finCongr (by omega : (K + 1) + q = (K + q) + 1))).symm
    let eqv1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((K + q) + 1) ↦ ℝ) 0).symm
    have hmp2 := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin ((K + q) + 1) ↦ ℝ) 0).symm
    rw [← hmp1.lintegral_comp_emb eCast.symm.measurableEmbedding,
      ← hmp2.lintegral_comp_emb eqv1.measurableEmbedding, Measure.volume_eq_prod]
    have hmeas_a : Measurable (fun a : ℝ × (Fin (K + q) → ℝ) ↦ f (eCast.symm (eqv1 a))) :=
      hf.comp (eCast.symm.measurable.comp eqv1.measurable)
    rw [lintegral_prod _ hmeas_a.aemeasurable]
    have hstep : ∀ x₀ : ℝ,
        ∫⁻ rest : Fin (K + q) → ℝ, f (eCast.symm (eqv1 (x₀, rest))) =
          ∫⁻ yL' : Fin K → ℝ, ∫⁻ yR : Fin q → ℝ, f (Fin.append (Fin.cons x₀ yL') yR) := fun x₀ ↦ by
      rw [ih q (fun rest ↦ f (eCast.symm (eqv1 (x₀, rest))))
        (hmeas_a.comp (measurable_const.prodMk measurable_id))]
      refine lintegral_congr fun yL' ↦ lintegral_congr fun yR ↦ ?_
      congr 1; ext i
      have harg : eCast.symm (eqv1 (x₀, Fin.append yL' yR)) i =
          Fin.cons (α := fun _ ↦ ℝ) x₀ (Fin.append yL' yR)
            (Fin.cast (by omega : (K + 1) + q = (K + q) + 1) i) := by
        simp [eCast, eqv1, MeasurableEquiv.piCongrLeft, finCongr]
      rw [harg]; clear harg
      by_cases hi0 : i.val = 0
      · rw [show i = Fin.castAdd q (0 : Fin (K + 1)) by ext; exact hi0,
          show Fin.cast (by omega : (K + 1) + q = (K + q) + 1) (Fin.castAdd q (0 : Fin (K + 1))) =
            0 by ext; simp, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
      · by_cases hiK : i.val < K + 1
        · let a : Fin K := ⟨i.val - 1, by omega⟩
          rw [show i = Fin.castAdd q a.succ by ext; simp [a]; omega,
            show Fin.cast (by omega : (K + 1) + q = (K + q) + 1) (Fin.castAdd q a.succ) =
              (Fin.castAdd q a).succ by ext; simp [a],
            Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · let b : Fin q := ⟨i.val - (K + 1), by omega⟩
          rw [show i = Fin.natAdd (K + 1) b by ext; simp [b]; omega,
            show Fin.cast (by omega : (K + 1) + q = (K + q) + 1) (Fin.natAdd (K + 1) b) =
              (Fin.natAdd K b).succ by ext; simp [b]; omega,
            Fin.cons_succ, Fin.append_right, Fin.append_right]
    simp_rw [hstep]
    let eqvL := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0).symm
    have hmpL := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0).symm
    symm; rw [← hmpL.lintegral_comp_emb eqvL.measurableEmbedding, Measure.volume_eq_prod]
    have hmeas_outer : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
        ∫⁻ yR : Fin q → ℝ, f (Fin.append (eqvL p) yR)) := by
      have happ : Measurable (fun pq : (ℝ × (Fin K → ℝ)) × (Fin q → ℝ) ↦
          f (Fin.append (eqvL pq.1) pq.2)) := by
        refine hf.comp (measurable_pi_iff.mpr fun i ↦ ?_)
        by_cases hi : i.val < K + 1
        · rw [show i = Fin.castAdd q ⟨i.val, hi⟩ by ext; rfl]; simp only [Fin.append_left]
          exact ((measurable_pi_apply _).comp eqvL.measurable).comp measurable_fst
        · rw [show i = Fin.natAdd (K + 1) ⟨i.val - (K + 1), by omega⟩ by ext; simp; omega]
          simp only [Fin.append_right]; exact (measurable_pi_apply _).comp measurable_snd
      exact happ.lintegral_prod_right'
    rw [lintegral_prod _ hmeas_outer.aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun yL' ↦ lintegral_congr fun yR ↦ ?_
    have heqvL : eqvL (x₀, yL') = Fin.cons x₀ yL' := by ext j; simp [eqvL]
    rw [heqvL]
private def weightedTransverse (Δt : ℝ) {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  ∏ k : Fin (m + 1),
    (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) *
      gauss1D Δt (padPath (0 : ℝ) 0 y k.succ - padPath (0 : ℝ) 0 y k.castSucc))
private lemma measurable_weightedTransverse (Δt : ℝ) (m : ℕ) :
    Measurable (fun y : Fin m → ℝ ↦ ENNReal.ofReal (weightedTransverse Δt y)) := by
  have hc : Continuous (fun y : Fin m → ℝ ↦ weightedTransverse Δt y) :=
    continuous_prod_univ fun k ↦
      (Real.continuous_exp.comp (continuous_const.mul
        (contDiff_varCoeffA.continuous.comp (continuous_padPath_apply (0 : ℝ) 0 k.castSucc)))).mul
        (continuous_gauss1D.comp ((continuous_padPath_apply (0 : ℝ) 0 k.succ).sub
          (continuous_padPath_apply (0 : ℝ) 0 k.castSucc)))
  exact hc.measurable.ennreal_ofReal
private lemma lintegral_witness_lt_top (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (discretePathWeight (m + 1) t (fun _ _ ↦ 0)
        variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A (padPath 0 0 z)) < ⊤ := by
  let Δt : ℝ := t / ((m + 1 : ℕ) : ℝ)
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  rw [lintegral_discretePathWeight_witness m ht]
  have hle : ∫⁻ y : Fin m → ℝ, ENNReal.ofReal
        (gauss1D (∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) (-t) *
          ∏ k : Fin (m + 1),
            gauss1D Δt (padPath (0 : ℝ) 0 y k.succ - padPath (0 : ℝ) 0 y k.castSucc)) ≤
      ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (∏ k : Fin (m + 1),
          gauss1D Δt (padPath (0 : ℝ) 0 y k.succ - padPath (0 : ℝ) 0 y k.castSucc - 0)) := by
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; simp_rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ gauss1D_nonneg hΔt _)
    have hVt := sum_varCoeffA_ge m ht y
    have hVpos : 0 < ∑ k : Fin (m + 1), Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc) :=
      lt_of_lt_of_le ht hVt
    unfold gauss1D
    have h1 : (2 * Real.pi * ∑ k : Fin (m + 1),
          Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) ^ (-(1 : ℝ) / 2) ≤
        (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    have h2 : Real.exp (-((-t) ^ 2) / (2 * ∑ k : Fin (m + 1),
          Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith)))
    exact (mul_le_of_le_one_right (by positivity) h2).trans h1
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const_mul _ (measurable_gauss1D_chain m (fun _ ↦ Δt) (fun _ ↦ 0) 0 0),
    lintegral_gauss1D_chain m (fun _ ↦ Δt) (fun _ ↦ hΔt) (fun _ ↦ 0) 0 0,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_top

/-- Strict positivity of the discrete transition weight for every `m : ℕ` and `t > 0`. -/
theorem discreteTransitionWeight_variableCoeffDiffusionWitness_pos (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let st := variableCoeffDiffusionWitness
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    0 < discreteTransitionWeight (m + 1) t H₀ st.v st.A 0 0 := by
  dsimp only; rw [variableCoeffDiffusionWitness_zeroOrderPotential, discreteTransitionWeight_succ]
  let Δt := t / ((m + 1 : ℕ) : ℝ)
  have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  let F : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    discretePathWeight (m + 1) t (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
      variableCoeffDiffusionWitness.A (padPath 0 0 z)
  have hF_pos : ∀ z, 0 < F z := fun z ↦ by
    dsimp only [F]; rw [discretePathWeight_def]
    refine Finset.prod_pos fun k _ ↦ ?_; rw [stepKernel_witness_eq hΔt]
    exact mul_pos (gauss1D_pos (mul_pos hΔt (varCoeffA_pos _)) _) (gauss1D_pos hΔt _)
  have hF_cont : Continuous F := continuous_witnessPathWeight m ht
  have hF_int : Integrable F := ⟨hF_cont.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs,
      abs_of_pos (hF_pos _)] using lintegral_witness_lt_top m ht⟩
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hF_cont hF_int
    (fun z ↦ (hF_pos z).le) (hF_pos 0).ne'
private lemma transverse_product_split_le {Δt : ℝ} (hΔt : 0 < Δt) {K q : ℕ}
    (hq1_dt_le : ((q + 1 : ℕ) : ℝ) * Δt ≤ 2) (yL : Fin K → ℝ) (yR : Fin q → ℝ) :
    weightedTransverse Δt (Fin.append yL yR) ≤
      ((324 / 323 : ℝ) * Real.exp (1 / 3) * lyapChain Δt K 0 yL) *
        ∏ j : Fin (q + 1),
          gauss1D Δt (padPath (Fin.cons (α := fun _ ↦ ℝ) 0 yL (Fin.last K)) 0 yR j.succ -
            padPath (Fin.cons (α := fun _ ↦ ℝ) 0 yL (Fin.last K)) 0 yR j.castSucc - 0) := by
  let yExt : Fin (K + q + 2) → ℝ := padPath 0 0 (Fin.append yL yR)
  let uSplit : ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 yL (Fin.last K)
  have hleft : ∀ i : Fin (K + 1),
      yExt (Fin.castLE (by omega) i) = Fin.cons (α := fun _ ↦ ℝ) 0 yL i := by
    intro i; cases i using Fin.cases with
    | zero => simp [yExt, padPath]
    | succ r =>
      rw [show Fin.castLE (by omega : K + 1 ≤ K + q + 2) r.succ = (Fin.castAdd q r).castSucc.succ
        by ext; simp]
      simp only [yExt, padPath, Fin.cons_succ, Fin.snoc_castSucc, Fin.append_left]
  have hright : ∀ j : Fin (q + 2),
      yExt (Fin.cast (by omega) (Fin.natAdd K j)) = padPath uSplit 0 yR j := by
    intro j; cases j using Fin.cases with
    | zero =>
      rw [show Fin.cast (by omega : K + (q + 2) = K + q + 2) (Fin.natAdd K (0 : Fin (q + 2))) =
        Fin.castLE (by omega : K + 1 ≤ K + q + 2) (Fin.last K) by ext; simp, hleft (Fin.last K)]
      simp [uSplit, padPath]
    | succ r =>
      refine Fin.lastCases ?_ (fun l ↦ ?_) r
      · rw [show Fin.cast (by omega : K + (q + 2) = K + q + 2) (Fin.natAdd K (Fin.last q).succ) =
          Fin.last (K + q + 1) by ext; simp; omega]; simp [yExt, padPath]
      · rw [show Fin.cast (by omega : K + (q + 2) = K + q + 2) (Fin.natAdd K l.castSucc.succ) =
          (Fin.natAdd K l).castSucc.succ by ext; simp; omega]
        simp only [yExt, padPath, Fin.cons_succ, Fin.snoc_castSucc, Fin.append_right]
  have hprod_split : weightedTransverse Δt (Fin.append yL yR) =
      (∏ k : Fin K,
        (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc)) *
          gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.succ -
            Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc))) *
      ((∏ j : Fin (q + 1),
          Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (padPath uSplit 0 yR j.castSucc))) *
        (∏ j : Fin (q + 1),
          gauss1D Δt (padPath uSplit 0 yR j.succ - padPath uSplit 0 yR j.castSucc))) := by
    unfold weightedTransverse
    have hreindex : (∏ k : Fin (K + q + 1),
        (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (yExt k.castSucc)) *
          gauss1D Δt (yExt k.succ - yExt k.castSucc))) =
        ∏ k : Fin (K + (q + 1)),
          (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (yExt (Fin.cast (by omega) k).castSucc)) *
            gauss1D Δt (yExt (Fin.cast (by omega) k).succ -
              yExt (Fin.cast (by omega) k).castSucc)) :=
      Fintype.prod_equiv (finCongr (by omega)) _ _ fun k ↦ by simp [finCongr]
    change (∏ k : Fin (K + q + 1),
        (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (yExt k.castSucc)) *
          gauss1D Δt (yExt k.succ - yExt k.castSucc))) = _
    rw [hreindex, Fin.prod_univ_add, ← Finset.prod_mul_distrib]; congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show (Fin.cast (by omega : K + (q + 1) = K + q + 1) (Fin.castAdd (q + 1) k)).castSucc =
          Fin.castLE (by omega : K + 1 ≤ K + q + 2) k.castSucc by ext; simp,
        show (Fin.cast (by omega : K + (q + 1) = K + q + 1) (Fin.castAdd (q + 1) k)).succ =
          Fin.castLE (by omega : K + 1 ≤ K + q + 2) k.succ by ext; simp, hleft, hleft]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show (Fin.cast (by omega : K + (q + 1) = K + q + 1) (Fin.natAdd K j)).castSucc =
          Fin.cast (by omega : K + (q + 2) = K + q + 2) (Fin.natAdd K j.castSucc) by ext; simp,
        show (Fin.cast (by omega : K + (q + 1) = K + q + 1) (Fin.natAdd K j)).succ =
          Fin.cast (by omega : K + (q + 2) = K + q + 2) (Fin.natAdd K j.succ) by ext; simp; omega,
        hright, hright]
  rw [hprod_split]; simp_rw [sub_zero]
  have htail_exp : ∏ j : Fin (q + 1),
      Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (padPath uSplit 0 yR j.castSucc)) ≤
      Real.exp (1 / 3) := by
    rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    calc ∑ j : Fin (q + 1), (1 / 18 : ℝ) * Δt * varCoeffA (padPath uSplit 0 yR j.castSucc)
        ≤ ∑ _j : Fin (q + 1), (1 / 6 : ℝ) * Δt := Finset.sum_le_sum fun j _ ↦ by
            nlinarith [varCoeffA_le_three (padPath uSplit 0 yR j.castSucc)]
      _ = (1 / 6 : ℝ) * (((q + 1 : ℕ) : ℝ) * Δt) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 / 3 := by linarith
  have h1_le_psi : (1 : ℝ) ≤ (324 / 323 : ℝ) * lyapPsi uSplit := by linarith [lyapPsi_lower uSplit]
  have hL_nn : 0 ≤ ∏ k : Fin K,
      (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc)) *
        gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.succ -
          Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc)) :=
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hΔt _)
  have hR_nn : 0 ≤ ∏ j : Fin (q + 1),
      gauss1D Δt (padPath uSplit 0 yR j.succ - padPath uSplit 0 yR j.castSucc) :=
    Finset.prod_nonneg fun _ _ ↦ gauss1D_nonneg hΔt _
  have h1 : (∏ k : Fin K,
        (Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc)) *
          gauss1D Δt (Fin.cons (α := fun _ ↦ ℝ) 0 yL k.succ -
            Fin.cons (α := fun _ ↦ ℝ) 0 yL k.castSucc))) ≤
      (324 / 323 : ℝ) * lyapChain Δt K 0 yL := by
    rw [lyapChain_eq_prod]; dsimp only [uSplit] at h1_le_psi; nlinarith
  have h2 := mul_le_mul h1 htail_exp (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (mul_nonneg (by positivity) (lyapChain_nonneg hΔt K 0 yL))
  have h3 := mul_le_mul_of_nonneg_right h2 hR_nn
  change _ ≤ ((324 / 323 : ℝ) * Real.exp (1 / 3) * lyapChain Δt K 0 yL) *
    ∏ j : Fin (q + 1), gauss1D Δt (padPath uSplit 0 yR j.succ - padPath uSplit 0 yR j.castSucc)
  linarith
private lemma lintegral_witness_le_weightedTransverse (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let Δt := t / ((m + 1 : ℕ) : ℝ)
    ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (discretePathWeight (m + 1) t (fun _ _ ↦ 0)
          variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A (padPath 0 0 z)) ≤
      ENNReal.ofReal ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
        ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (weightedTransverse Δt y) := by
  intro Δt; have hΔt : 0 < Δt := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
  rw [lintegral_discretePathWeight_witness m ht,
    ← lintegral_const_mul _ (measurable_weightedTransverse Δt m)]
  refine lintegral_mono fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  unfold weightedTransverse
  have hexp_prod : Real.exp ((1 / 18 : ℝ) * ∑ k : Fin (m + 1),
        Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) =
      ∏ k : Fin (m +
        1), Real.exp ((1 / 18 : ℝ) * Δt * varCoeffA (padPath (0 : ℝ) 0 y k.castSucc)) := by
    rw [Finset.mul_sum, Real.exp_sum]; exact Finset.prod_congr rfl fun k _ ↦ by congr 1; ring
  rw [Finset.prod_mul_distrib, ← hexp_prod, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gauss1D_neg_le_exp_linear ht (sum_varCoeffA_ge m ht y))
    (Finset.prod_nonneg fun _ _ ↦ gauss1D_nonneg hΔt _)
private lemma lintegral_weightedTransverse_le {Δt : ℝ} (hΔt : 0 < Δt) (hΔt_le : Δt ≤ 1 / 100)
    {K q : ℕ} (hq1_ge : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * Δt) (hq1_le : ((q + 1 : ℕ) : ℝ) * Δt ≤ 2) :
    ∫⁻ y : Fin (K + q) → ℝ, ENNReal.ofReal (weightedTransverse Δt y) ≤
      ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (Real.exp ((13 / 108 : ℝ) * (K : ℝ) * Δt) * lyapPsi 0)) := by
  rw [lintegral_fin_add_split K q _ (measurable_weightedTransverse Δt (K + q))]
  have hm_lyap : Measurable (fun yL : Fin K → ℝ ↦ ENNReal.ofReal (lyapChain Δt K 0 yL)) :=
    ((continuous_lyapChain Δt K).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have h1 : ∫⁻ yL : Fin K → ℝ, ∫⁻ yR : Fin q → ℝ,
        ENNReal.ofReal (weightedTransverse Δt (Fin.append yL yR)) ≤
      ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ∫⁻ yL : Fin K → ℝ, ENNReal.ofReal (lyapChain Δt K 0 yL) := by
    rw [← lintegral_const_mul _ hm_lyap]; refine lintegral_mono fun yL ↦ ?_
    let uSplit : ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 yL (Fin.last K)
    calc ∫⁻ yR : Fin q → ℝ, ENNReal.ofReal (weightedTransverse Δt (Fin.append yL yR))
        ≤ ∫⁻ yR : Fin q →
          ℝ, ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * lyapChain Δt K 0 yL) *
            ENNReal.ofReal (∏ j : Fin (q + 1),
              gauss1D Δt (padPath uSplit 0 yR j.succ - padPath uSplit 0 yR j.castSucc - 0)) :=
          lintegral_mono fun yR ↦ by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lyapChain_nonneg hΔt K 0 yL))]
            exact ENNReal.ofReal_le_ofReal (transverse_product_split_le hΔt hq1_le yL yR)
      _ = ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * lyapChain Δt K 0 yL) *
            ENNReal.ofReal (gauss1D (∑ _j : Fin (q + 1), Δt)
              (0 - uSplit - ∑ _j : Fin (q + 1), (0 : ℝ))) := by
          rw [lintegral_const_mul _ (measurable_gauss1D_chain q (fun _ ↦ Δt) (fun _ ↦ 0) uSplit 0),
            lintegral_gauss1D_chain q (fun _ ↦ Δt) (fun _ ↦ hΔt) (fun _ ↦ 0) uSplit 0]
      _ ≤ ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal (lyapChain Δt K 0 yL) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lyapChain_nonneg hΔt K 0 yL)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hg_tail : gauss1D (∑ _j : Fin (q + 1), Δt)
              (0 - uSplit - ∑ _j : Fin (q + 1), (0 : ℝ)) ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
            have hsum_q : ∑ _j : Fin (q + 1), Δt = ((q + 1 : ℕ) : ℝ) * Δt := by
              simp [Finset.sum_const, nsmul_eq_mul]
            rw [hsum_q]; unfold gauss1D
            have hpre : (2 * Real.pi * (((q + 1 : ℕ) : ℝ) * Δt)) ^ (-(1 : ℝ) / 2) ≤
                (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
            have hexp : Real.exp (-((0 - uSplit - ∑ _j : Fin (q + 1), (0 : ℝ)) ^ 2) /
                  (2 * (((q + 1 : ℕ) : ℝ) * Δt))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
            exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
          have hmul := mul_le_mul_of_nonneg_left hg_tail
            (mul_nonneg (by positivity : (0 : ℝ) ≤ (324 / 323 : ℝ) * Real.exp (1 / 3))
              (lyapChain_nonneg hΔt K 0 yL))
          linarith
  calc _ ≤ ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          ∫⁻ yL : Fin K → ℝ, ENNReal.ofReal (lyapChain Δt K 0 yL) := h1
    _ ≤ ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp ((13 / 108 : ℝ) * (K : ℝ) * Δt) * lyapPsi 0) := by
        gcongr; exact lintegral_lyapChain_le hΔt hΔt_le K 0
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
private lemma lintegral_weightedTransverse_congr (Δt : ℝ) {m n : ℕ} (h : m = n) :
    ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (weightedTransverse Δt y) =
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (weightedTransverse Δt y) := by subst h; rfl
private lemma final_prefactor_mul_exp_le {t Kdt : ℝ} (ht : 4 ≤ t) (hKdt : Kdt ≤ t) :
    ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
        ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (Real.exp ((13 / 108 : ℝ) * Kdt) * lyapPsi 0)) ≤
      Real.exp (-(23 / 108 : ℝ) * t) := by
  have ht_pos : 0 < t := by linarith
  have h1 : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≤
    (4 * Real.pi)⁻¹ := by
    have h4 : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) ≤ (2 * Real.pi * 4) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show 2 * Real.pi * 4 * (2 * Real.pi) = (4 * Real.pi) ^ (2 : ℕ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; rw [Real.rpow_neg_one]; ring
  have hpi4 : (4 * Real.pi)⁻¹ ≤ 1 / 12 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three])
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(1 / 3 : ℝ))) (Real.exp_pos (1 / 3 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hpref : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
      ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * lyapPsi 0) ≤ 1 := by
    rw [lyapPsi_zero]; have hprod := h1.trans hpi4
    nlinarith [Real.exp_pos (1 / 3 : ℝ),
      show 0 ≤ (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) by positivity]
  have hexp_le : Real.exp (-(t / 3)) * Real.exp ((13 / 108 : ℝ) * Kdt) ≤
      Real.exp (-(23 / 108 : ℝ) * t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [show ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
      ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (Real.exp ((13 / 108 : ℝ) * Kdt) * lyapPsi 0)) =
      ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
        ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * lyapPsi 0)) *
      (Real.exp (-(t / 3)) * Real.exp ((13 / 108 : ℝ) * Kdt)) by ring]
  exact (mul_le_mul hpref hexp_le (by positivity) zero_le_one).trans_eq (one_mul _)

/-- Uniform exponential upper bound on the discrete `N`-step transition weight of
`variableCoeffDiffusionWitness`: for all `t ≥ 4` and `N ≥ 100 t`,
`discreteTransitionWeight N t H₀ st.v st.A 0 0 ≤ exp (-(23 / 108) * t)`. -/
theorem discreteTransitionWeight_variableCoeffDiffusionWitness_le {t : ℝ} (ht : 4 ≤ t)
    {N : ℕ} (hN : (100 : ℝ) * t ≤ (N : ℝ)) :
    let st := variableCoeffDiffusionWitness
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
    discreteTransitionWeight N t H₀ st.v st.A 0 0 ≤ Real.exp (-(23 / 108 : ℝ) * t) := by
  dsimp only; rw [variableCoeffDiffusionWitness_zeroOrderPotential]
  have ht_pos : 0 < t := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (N : ℝ))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  let Δt : ℝ := t / ((m + 1 : ℕ) : ℝ)
  have hΔt : 0 < Δt := div_pos ht_pos (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hΔt_le : Δt ≤ 1 / 100 := by rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))]; linarith
  let K : ℕ := Nat.floor ((t - 1) / Δt)
  have hK_dt_le : (K : ℝ) * Δt ≤ t - 1 :=
    (le_div_iff₀ hΔt).mp (Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ t - 1) hΔt.le))
  have hK_dt_gt : t - 1 < ((K : ℝ) + 1) * Δt :=
    (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one ((t - 1) / Δt))
  have hK_lt : K < m + 1 := by
    by_contra hge; push Not at hge
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) hΔt.le
    have h2 : ((m + 1 : ℕ) : ℝ) * Δt = t :=
      mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    linarith
  let q : ℕ := m - K
  have hKq : m = K + q := (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hK_lt)).symm
  have hsum_Kq : ((K : ℝ) + ((q + 1 : ℕ) : ℝ)) * Δt = t := by
    have : K + (q + 1) = m + 1 := by omega
    rw [← Nat.cast_add, this]; exact mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  let F : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    discretePathWeight (m + 1) t (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
      variableCoeffDiffusionWitness.A (padPath 0 0 z)
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦
    discretePathWeight_nonneg (m + 1) ht_pos (fun _ _ ↦ 0) variableCoeffDiffusionWitness.v
      variableCoeffDiffusionWitness.A (fun _ x ↦ (varCoeffMatrix_posDef x).posSemidef) _
  have hlint_le : ∫⁻ z, ENNReal.ofReal (F z) ≤ ENNReal.ofReal (Real.exp (-(23 / 108 : ℝ) * t)) := by
    calc ∫⁻ z, ENNReal.ofReal (F z)
        ≤ ENNReal.ofReal ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
            ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (weightedTransverse Δt y) :=
          lintegral_witness_le_weightedTransverse m ht_pos
      _ = ENNReal.ofReal ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
            ∫⁻ y : Fin (K + q) → ℝ, ENNReal.ofReal (weightedTransverse Δt y) := by
          rw [lintegral_weightedTransverse_congr Δt hKq]
      _ ≤ ENNReal.ofReal ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(t / 3))) *
            ENNReal.ofReal ((324 / 323 : ℝ) * Real.exp (1 / 3) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (Real.exp ((13 / 108 : ℝ) * (K : ℝ) * Δt) * lyapPsi 0)) := by
          gcongr; exact lintegral_weightedTransverse_le hΔt hΔt_le (by linarith) (by linarith)
      _ ≤ ENNReal.ofReal (Real.exp (-(23 / 108 : ℝ) * t)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc ((13 / 108 : ℝ))]
          exact ENNReal.ofReal_le_ofReal (final_prefactor_mul_exp_le ht (by linarith))
  have hF_int : Integrable F := ⟨(continuous_witnessPathWeight m ht_pos).aestronglyMeasurable, by
    have heq : (fun z ↦ ‖F z‖ₑ) = fun z ↦ ENNReal.ofReal (F z) :=
      funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn z)]
    rw [hasFiniteIntegral_iff_eNorm, heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  rw [discreteTransitionWeight_succ]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)
  rw [← hofReal] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint_le

/-! ### Section 5: Refutation of General Variable-Coefficient Theorem 4.8(ii) -/

/-- **Refutation of the general variable-coefficient logarithmic-equivalence claim in
Theorem 4.8(ii)** (`CLDT-theory-2026-09-14-ver-2.4.tex:1055-1058, 1094-1111`,
`arXiv:2609.19679v1`): on the smooth, spatially 1-periodic, everywhere positive-definite
`StandingAssumptions (Fin 2)` system `variableCoeffDiffusionWitness` at `y₀ = y = 0`, we have
`S_t(0, 0) = t / 6` for all `t > 0`, whereas `-(1/t) ln W_t^{(N)}(0, 0) - (1/t) S_t(0, 0) ≥ 5 / 108`
for every `t ≥ 4` and `N ≥ 100 t`. Consequently, no `N → ∞` limit `W(t) > 0` can satisfy
`-(1/t) ln W(t) - (1/t) S_t(0, 0) → 0` as `t → ∞`. -/
theorem thm_contact_ldp_ii_variableCoeff_counterexample :
    ∃ (st : StandingAssumptions (Fin 2)) (y₀ y : EuclideanSpace ℝ (Fin 2)),
      let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ w ↦ st.flow 0 τ w)
      (∀ s z, (st.A s z).PosDef) ∧
      (∀ t > 0, twoPointAction H₀ st.v st.A t y₀ y = ((t / 6 : ℝ) : EReal)) ∧
      (∀ t ≥ 4, ∀ N : ℕ, (100 : ℝ) * t ≤ (N : ℝ) →
        0 < discreteTransitionWeight N t H₀ st.v st.A y₀ y ∧
        (5 / 108 : ℝ) ≤
          -t⁻¹ * Real.log (discreteTransitionWeight N t H₀ st.v st.A y₀ y) -
          t⁻¹ * (twoPointAction H₀ st.v st.A t y₀ y).toReal) ∧
      (∀ W : ℝ → ℝ,
        (∀ t ≥ 4, 0 < W t ∧
          Tendsto (fun N ↦ discreteTransitionWeight N t H₀ st.v st.A y₀ y) atTop (𝓝 (W t))) →
        ¬ Tendsto (fun t ↦
            -t⁻¹ * Real.log (W t) - t⁻¹ * (twoPointAction H₀ st.v st.A t y₀ y).toReal)
          atTop (𝓝 0)) := by
  have hgap : ∀ {t w : ℝ}, 0 < t → 0 < w → w ≤ Real.exp (-(23 / 108 : ℝ) * t) →
      (5 / 108 : ℝ) ≤ -t⁻¹ * Real.log w - t⁻¹ * (twoPointAction
        (zeroOrderPotential variableCoeffDiffusionWitness.γ₀ variableCoeffDiffusionWitness.ρ₀
          variableCoeffDiffusionWitness.ρ
          (fun τ z ↦ variableCoeffDiffusionWitness.flow 0 τ z))
        variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A t 0 0).toReal := by
    intro t w ht hw hle
    rw [twoPointAction_variableCoeffDiffusionWitness ht, EReal.toReal_coe]
    have hlog := (Real.log_le_log hw hle).trans_eq (Real.log_exp _)
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr ht.le))
    have h1 : -t⁻¹ * (-(23 / 108 : ℝ) * t) = 23 / 108 := by field_simp [ht.ne']
    have h2 : t⁻¹ * (t / 6) = 1 / 6 := by field_simp [ht.ne']
    linarith
  refine ⟨variableCoeffDiffusionWitness, 0, 0, variableCoeffDiffusionWitness_posDef,
    fun t ht ↦ twoPointAction_variableCoeffDiffusionWitness ht, ?_, ?_⟩
  · intro t ht N hN
    have ht_pos : 0 < t := by linarith
    have hN_pos : 0 < N := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (N : ℝ))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    have hpos := discreteTransitionWeight_variableCoeffDiffusionWitness_pos m ht_pos
    exact ⟨hpos, hgap ht_pos hpos (discreteTransitionWeight_variableCoeffDiffusionWitness_le ht hN)⟩
  · intro W hW htend
    have hge : ∀ t ≥ (4 : ℝ), (5 / 108 : ℝ) ≤ -t⁻¹ * Real.log (W t) -
        t⁻¹ * (twoPointAction
          (zeroOrderPotential variableCoeffDiffusionWitness.γ₀ variableCoeffDiffusionWitness.ρ₀
            variableCoeffDiffusionWitness.ρ
            (fun τ z ↦ variableCoeffDiffusionWitness.flow 0 τ z))
          variableCoeffDiffusionWitness.v variableCoeffDiffusionWitness.A t 0 0).toReal := by
      intro t ht; obtain ⟨hW_pos, hW_lim⟩ := hW t ht
      have hW_le : W t ≤ Real.exp (-(23 / 108 : ℝ) * t) :=
        le_of_tendsto hW_lim (by
          filter_upwards [eventually_ge_atTop (Nat.ceil ((100 : ℝ) * t))] with N hN
          exact discreteTransitionWeight_variableCoeffDiffusionWitness_le ht
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))
      exact hgap (by linarith) hW_pos hW_le
    have hlim_ge : (5 / 108 : ℝ) ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨4, hge⟩)
    norm_num at hlim_ge

end Papers.arxiv_2609_19679
end
