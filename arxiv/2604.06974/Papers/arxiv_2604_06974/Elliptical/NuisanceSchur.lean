module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.Elliptical.ModelAndSlepianBangs

import PaperLib.Probability.Distributions.SphereFourthMoments
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2604_06974.Elliptical.Result3iAndii

/-!
# Elliptical Nuisance Parameters and Schur-Complement CRB Penalty

Formalizes the general `[Abeida2023]` Schur-complement nuisance-parameter theorem
(`paper4.tex:555–557`, Section IV-D) of Jean-Pierre Delmas and Habti Abeida,
*The Gaussian data assumption does not always lead to the largest Cramér-Rao bound*
(`arXiv:2604.06974v2`): polar factorization `ellipticalCrossFIM23_eq_vecMulVec`, Schur reduction
`ellipticalFIM22Schur_eq_ofCoeffs` with effective shift $a_{2,n}(g) + a_{3,n}(g)$, block inversion
`toBlocks₁₁_inv_fromBlocks_schur`, non-positivity and strict negativity `ellipticalA3_lt_zero_iff`,
and Loewner CRB enlargement `posSemidef_inv_ellipticalFIM22Schur_sub_inv` and
`inv_ellipticalFIM22Schur_ne_inv_of_ne`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal InnerProductSpace

/-! ### 1. General `[Abeida2023]` Schur-complement nuisance parameter theorem -/

section NuisanceSchur

/-- Scalar radial nuisance cross-coefficient
$w_r = \frac{1}{2n}\mathrm{E}[(\mathcal{Q}\varphi(\mathcal{Q}) - n) s_{3,r}(\mathcal{Q})]$. -/
def ellipticalCrossW {q₃ : Type*} (n : ℕ) (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) (r : q₃) : ℝ :=
  (2 * (n : ℝ))⁻¹ *
    ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi g q - (n : ℝ)) * s3 q r * radialPDF n g q

/-- Definitional expansion of `ellipticalCrossW`. -/
theorem ellipticalCrossW_def {q₃ : Type*} (n : ℕ) (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) (r : q₃) :
    ellipticalCrossW n g s3 r =
      (2 * (n : ℝ))⁻¹ *
        ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi g q - (n : ℝ)) * s3 q r * radialPDF n g q := by
  rfl

/-- Cross-Fisher information block $[\mathbf{I}(\boldsymbol{\theta})]_{(2,3)}$ between the
covariance score `ellipticalCovScore` and a radial nuisance score `s3 (‖y‖²)`. -/
def ellipticalCrossFIM23 {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) :
    Matrix q₂ q₃ ℝ :=
  Matrix.of fun k r ↦
    ∫ y : EuclideanSpace ℝ ι,
      ellipticalCovScore dS S g y k * s3 (‖y‖ ^ 2) r ∂(stdRadialMeasure ι g)

/-- Definitional expansion of `ellipticalCrossFIM23`. -/
theorem ellipticalCrossFIM23_def {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) :
    ellipticalCrossFIM23 dS S g s3 = Matrix.of fun k r ↦
      ∫ y : EuclideanSpace ℝ ι,
        ellipticalCovScore dS S g y k * s3 (‖y‖ ^ 2) r ∂(stdRadialMeasure ι g) := by
  rfl

/-- Nuisance Fisher information block $[\mathbf{I}(\boldsymbol{\theta})]_{(3,3)}$ of a radial
nuisance score `s3 (‖y‖²)`. -/
def ellipticalFIM33 {ι q₃ : Type*} [Fintype ι] (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) :
    Matrix q₃ q₃ ℝ :=
  Matrix.of fun r s ↦
    ∫ y : EuclideanSpace ℝ ι, s3 (‖y‖ ^ 2) r * s3 (‖y‖ ^ 2) s ∂(stdRadialMeasure ι g)

/-- Definitional expansion of `ellipticalFIM33`. -/
theorem ellipticalFIM33_def {ι q₃ : Type*} [Fintype ι] (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) :
    ellipticalFIM33 (ι := ι) g s3 = Matrix.of fun r s ↦
      ∫ y : EuclideanSpace ℝ ι, s3 (‖y‖ ^ 2) r * s3 (‖y‖ ^ 2) s ∂(stdRadialMeasure ι g) := by
  rfl

/-- Symmetry of `ellipticalFIM33`. -/
theorem ellipticalFIM33_isSymm {ι q₃ : Type*} [Fintype ι] (g : ℝ → ℝ) (s3 : ℝ → q₃ → ℝ) :
    (ellipticalFIM33 (ι := ι) g s3).IsSymm := by
  ext r s
  simp only [ellipticalFIM33_def, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

private lemma nonempty_unitSphere' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩⟩

private lemma trace_posDefInvSqrt_sandwich' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (M : Matrix ι ι ℝ) :
    (Matrix.posDefInvSqrt S * M * Matrix.posDefInvSqrt S).trace = (S⁻¹ * M).trace := by
  rw [Matrix.trace_mul_cycle, hS.posDefInvSqrt_mul_self, Matrix.trace_mul_comm]

private lemma dvecS_transpose_mulVec_inv_vec {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    {dS : q₂ → Matrix ι ι ℝ} {dvecS : Matrix (ι × ι) q₂ ℝ}
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij) {S : Matrix ι ι ℝ} (hS : S.PosDef) (k : q₂) :
    (dvecSᵀ *ᵥ S⁻¹.vec) k = (S⁻¹ * dS k).trace := by
  have hvec : (fun ij ↦ dvecS ij k) = (dS k).vec := funext fun ij ↦ hdvec ij k
  calc
    (dvecSᵀ *ᵥ S⁻¹.vec) k
      = ∑ ij : ι × ι, S⁻¹.vec ij * dvecS ij k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun ij _ ↦ mul_comm _ _
    _ = S⁻¹.vec ⬝ᵥ (dS k).vec := by rw [← hvec]; rfl
    _ = ((S⁻¹)ᵀ * dS k).trace := Matrix.vec_dotProduct_vec _ _
    _ = (S⁻¹ * dS k).trace := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]

/-- **Polar factorization of the cross-FIM block (`[Abeida2023]`, `paper4.tex:555–557`)**:
$[\mathbf{I}(\boldsymbol{\theta})]_{(2,3)} =
\left(\frac{d\,\mathrm{vec}(\mathbf{\Sigma})}{d\boldsymbol{\theta}_2}\right)^T
\mathrm{vec}(\mathbf{\Sigma}^{-1})\,\mathbf{w}^T$. -/
theorem ellipticalCrossFIM23_eq_vecMulVec {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (dS : q₂ → Matrix ι ι ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)] {s3 : ℝ → q₃ → ℝ}
    (hs3_meas : ∀ r, Measurable (fun q ↦ s3 q r))
    (hint_phi : ∀ r, IntegrableOn
      (fun q ↦ (q * ellipticalPhi g q) * s3 q r * radialPDF (Fintype.card ι) g q)
      (Set.Ioi (0 : ℝ)))
    (hint_s3 : ∀ r, IntegrableOn
      (fun q ↦ s3 q r * radialPDF (Fintype.card ι) g q) (Set.Ioi (0 : ℝ))) :
    ellipticalCrossFIM23 dS S g s3 =
      Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) (ellipticalCrossW (Fintype.card ι) g s3) := by
  obtain ⟨e⟩ := nonempty_unitSphere' (ι := ι)
  let A : q₂ → Matrix ι ι ℝ := fun k ↦ Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S
  let Q : q₂ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun k u ↦ ⟪(u : EuclideanSpace ℝ ι), (A k).toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ
  have hQcont (k : q₂) : Continuous (Q k) :=
    continuous_subtype_val.inner
      ((A k).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hQeval (k : q₂) (y : EuclideanSpace ℝ ι) :
      ⟪y, (A k).toEuclideanLin y⟫_ℝ = ‖y‖ ^ 2 * Q k (TauCeti.sphereDirection e y) := by
    conv_lhs => rw [(TauCeti.norm_smul_sphereDirection e y).symm]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    dsimp only [Q]
    ring
  ext k r
  let f1 : ℝ → ℝ := fun q ↦ q * ellipticalPhi g q * s3 q r
  let f2 : ℝ → ℝ := fun q ↦ s3 q r
  let h1 : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun u ↦ Q k u
  let h2 : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun _ ↦ (S⁻¹ * dS k).trace
  have hf1_meas : Measurable f1 :=
    (measurable_id.mul (measurable_ellipticalPhi hg_meas)).mul (hs3_meas r)
  have hf2_meas : Measurable f2 := hs3_meas r
  have hh2_cont : Continuous h2 := continuous_const
  have hi1 := integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn hf1_meas (hint_phi r)
    (hQcont k)
  have hi2 := integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn hf2_meas (hint_s3 r)
    hh2_cont
  have hpt : (fun y : EuclideanSpace ℝ ι ↦
      ellipticalCovScore dS S g y k * s3 (‖y‖ ^ 2) r) =
      fun y ↦ (2⁻¹ : ℝ) * (f1 (‖y‖ ^ 2) * h1 (TauCeti.sphereDirection e y) -
        f2 (‖y‖ ^ 2) * h2 (TauCeti.sphereDirection e y)) := by
    ext y
    rw [ellipticalCovScore_def]
    change (2⁻¹ : ℝ) * (ellipticalPhi g (‖y‖ ^ 2) * ⟪y, (A k).toEuclideanLin y⟫_ℝ -
        (S⁻¹ * dS k).trace) * s3 (‖y‖ ^ 2) r = _
    rw [hQeval k y]
    dsimp only [f1, f2, h1, h2]
    ring
  rw [ellipticalCrossFIM23_def, Matrix.of_apply, hpt, integral_const_mul, integral_sub hi1 hi2,
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn hf1_meas (hQcont k),
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn hf2_meas hh2_cont]
  have hI1 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h1 u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (S⁻¹ * dS k).trace / (Fintype.card ι : ℝ) := by
    dsimp only [h1, Q]
    rw [ProbabilityTheory.integral_quadratic_uniformSphereMeasure (A k),
      trace_posDefInvSqrt_sandwich' hS]
  have hI2 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h2 u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (S⁻¹ * dS k).trace := by
    dsimp only [h2]
    rw [integral_const, probReal_univ, one_smul]
  have hsub_int :
      (∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi g q) * s3 q r * radialPDF (Fintype.card ι) g q) -
        (Fintype.card ι : ℝ) * ∫ q in Set.Ioi (0 : ℝ), s3 q r * radialPDF (Fintype.card ι) g q =
      ∫ q in Set.Ioi (0 : ℝ),
        (q * ellipticalPhi g q - (Fintype.card ι : ℝ)) * s3 q r *
          radialPDF (Fintype.card ι) g q := by
    rw [← integral_const_mul, ← integral_sub (hint_phi r) ((hint_s3 r).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
    ring
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hI1, hI2, Matrix.vecMulVec_apply, dvecS_transpose_mulVec_inv_vec hdvec hS k,
    ellipticalCrossW_def]
  change (2⁻¹ : ℝ) *
      ((∫ q in Set.Ioi (0 : ℝ), f1 q * radialPDF (Fintype.card ι) g q) *
          ((S⁻¹ * dS k).trace / (Fintype.card ι : ℝ)) -
        (∫ q in Set.Ioi (0 : ℝ), f2 q * radialPDF (Fintype.card ι) g q) * (S⁻¹ * dS k).trace) = _
  dsimp only [f1, f2]
  have hcomb :
      (2⁻¹ : ℝ) *
        ((∫ q in Set.Ioi (0 : ℝ),
            q * ellipticalPhi g q * s3 q r * radialPDF (Fintype.card ι) g q) *
            ((S⁻¹ * dS k).trace / (Fintype.card ι : ℝ)) -
          (∫ q in Set.Ioi (0 : ℝ), s3 q r * radialPDF (Fintype.card ι) g q) *
            (S⁻¹ * dS k).trace) =
      (S⁻¹ * dS k).trace * ((2 * (Fintype.card ι : ℝ))⁻¹ *
        ((∫ q in Set.Ioi (0 : ℝ),
            (q * ellipticalPhi g q) * s3 q r * radialPDF (Fintype.card ι) g q) -
          (Fintype.card ι : ℝ) *
            ∫ q in Set.Ioi (0 : ℝ), s3 q r * radialPDF (Fintype.card ι) g q)) := by
    field_simp [hn0]
  rw [hcomb, hsub_int]

/-- Nuisance-parameter Slepian–Bangs shift
$a_{3,n}(g) = -\mathbf{w}^T \mathbf{I}_{33}^{-1} \mathbf{w}$ (`paper4.tex:555–557`). -/
def ellipticalA3 {q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (w : q₃ → ℝ) (I₃₃ : Matrix q₃ q₃ ℝ) : ℝ :=
  -(w ⬝ᵥ (I₃₃⁻¹ *ᵥ w))

/-- Definitional expansion of `ellipticalA3`. -/
theorem ellipticalA3_def {q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (w : q₃ → ℝ) (I₃₃ : Matrix q₃ q₃ ℝ) :
    ellipticalA3 w I₃₃ = -(w ⬝ᵥ (I₃₃⁻¹ *ᵥ w)) := by
  rfl

/-- Effective Schur-complement covariance FIM block
$\mathbf{I}_{22} - \mathbf{I}_{23} \mathbf{I}_{33}^{-1} \mathbf{I}_{23}^T$. -/
def ellipticalFIM22Schur {q₂ q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (I₂₂ : Matrix q₂ q₂ ℝ) (I₂₃ : Matrix q₂ q₃ ℝ) (I₃₃ : Matrix q₃ q₃ ℝ) : Matrix q₂ q₂ ℝ :=
  I₂₂ - I₂₃ * I₃₃⁻¹ * I₂₃ᵀ

private lemma covBasisM2_eq_vecMulVec {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    covBasisM2 dvecS S = Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) (dvecSᵀ *ᵥ S⁻¹.vec) := by
  ext k l
  simp only [covBasisM2_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ j : ι × ι, (∑ i : ι × ι, dvecS i k * (S⁻¹.vec i * S⁻¹.vec j)) * dvecS j l
      = ∑ j : ι × ι, ∑ i : ι × ι, (dvecS i k * S⁻¹.vec i) * (dvecS j l * S⁻¹.vec j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : ι × ι, ∑ j : ι × ι, (dvecS i k * S⁻¹.vec i) * (dvecS j l * S⁻¹.vec j) :=
        Finset.sum_comm
    _ = (∑ i : ι × ι, dvecS i k * S⁻¹.vec i) * ∑ j : ι × ι, dvecS j l * S⁻¹.vec j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm

private lemma vecMulVec_mul_inv_mul_transpose {q₂ q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (v : q₂ → ℝ) (w : q₃ → ℝ) (I₃₃ : Matrix q₃ q₃ ℝ) :
    Matrix.vecMulVec v w * I₃₃⁻¹ * (Matrix.vecMulVec v w)ᵀ =
      (-ellipticalA3 w I₃₃) • Matrix.vecMulVec v v := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, ellipticalA3_def, neg_neg, Matrix.mulVec, dotProduct]
  calc
    ∑ r : q₃, (∑ s : q₃, v k * w s * I₃₃⁻¹ s r) * (v l * w r)
      = ∑ r : q₃, ∑ s : q₃, (v k * v l) * (w s * (I₃₃⁻¹ s r * w r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s : q₃, ∑ r : q₃, (v k * v l) * (w s * (I₃₃⁻¹ s r * w r)) := Finset.sum_comm
    _ = (∑ s : q₃, w s * ∑ r : q₃, I₃₃⁻¹ s r * w r) * (v k * v l) := by
        simp_rw [← Finset.mul_sum]
        ring

/-- **`[Abeida2023]` Schur-complement coefficient shift (`paper4.tex:555–556`)**:
when $\mathbf{I}_{23} = (d\,\mathrm{vec}(\mathbf{\Sigma})/d\boldsymbol{\theta}_2)^T
\mathrm{vec}(\mathbf{\Sigma}^{-1})\,\mathbf{w}^T$, the Schur complement
$\mathbf{I}_{22} - \mathbf{I}_{23}\mathbf{I}_{33}^{-1}\mathbf{I}_{23}^T$ equals
`ellipticalFIM22OfCoeffs (ellipticalA1 n g) (ellipticalA2 n g + ellipticalA3 w I₃₃) dvecS S`. -/
theorem ellipticalFIM22Schur_eq_ofCoeffs {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype q₃] [DecidableEq q₃] (n : ℕ) (g : ℝ → ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (S : Matrix ι ι ℝ) {I₂₃ : Matrix q₂ q₃ ℝ} (I₃₃ : Matrix q₃ q₃ ℝ) (w : q₃ → ℝ)
    (hI23 : I₂₃ = Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) :
    ellipticalFIM22Schur (ellipticalFIM22 n g dvecS S) I₂₃ I₃₃ =
      ellipticalFIM22OfCoeffs (ellipticalA1 n g) (ellipticalA2 n g + ellipticalA3 w I₃₃)
        dvecS S := by
  rw [ellipticalFIM22Schur, hI23, vecMulVec_mul_inv_mul_transpose, ← covBasisM2_eq_vecMulVec,
    ellipticalFIM22_def, ellipticalFIM22OfCoeffs_def]
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Combined `[Abeida2023]` Schur-complement formula directly for `ellipticalCrossFIM23`. -/
theorem ellipticalFIM22Schur_ellipticalCrossFIM23 {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype q₃] [DecidableEq q₃] (dS : q₂ → Matrix ι ι ℝ)
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ q > 0, 0 ≤ g q) [IsFiniteMeasure (stdRadialMeasure ι g)] {s3 : ℝ → q₃ → ℝ}
    (hs3_meas : ∀ r, Measurable (fun q ↦ s3 q r))
    (hint_phi : ∀ r, IntegrableOn
      (fun q ↦ (q * ellipticalPhi g q) * s3 q r * radialPDF (Fintype.card ι) g q)
      (Set.Ioi (0 : ℝ)))
    (hint_s3 : ∀ r, IntegrableOn
      (fun q ↦ s3 q r * radialPDF (Fintype.card ι) g q) (Set.Ioi (0 : ℝ)))
    (I₃₃ : Matrix q₃ q₃ ℝ) :
    ellipticalFIM22Schur (ellipticalFIM22 (Fintype.card ι) g dvecS S)
        (ellipticalCrossFIM23 dS S g s3) I₃₃ =
      ellipticalFIM22OfCoeffs (ellipticalA1 (Fintype.card ι) g)
        (ellipticalA2 (Fintype.card ι) g +
          ellipticalA3 (ellipticalCrossW (Fintype.card ι) g s3) I₃₃) dvecS S :=
  ellipticalFIM22Schur_eq_ofCoeffs (Fintype.card ι) g dvecS S I₃₃
    (ellipticalCrossW (Fintype.card ι) g s3)
    (ellipticalCrossFIM23_eq_vecMulVec dS dvecS hS hdvec hg_meas hg_nn hs3_meas hint_phi hint_s3)

/-- **Block-matrix Schur complement inversion**: the `(1,1)` block of
`(Matrix.fromBlocks I₂₂ I₂₃ I₂₃ᵀ I₃₃)⁻¹` equals `(I₂₂ - I₂₃ * I₃₃⁻¹ * I₂₃ᵀ)⁻¹` whenever
`I₃₃` and the Schur complement are positive definite. -/
theorem toBlocks₁₁_inv_fromBlocks_schur {q₂ q₃ : Type*} [Fintype q₂] [Fintype q₃]
    [DecidableEq q₂] [DecidableEq q₃] {I₂₂ : Matrix q₂ q₂ ℝ} {I₂₃ : Matrix q₂ q₃ ℝ}
    {I₃₃ : Matrix q₃ q₃ ℝ} (h33 : I₃₃.PosDef)
    (hschur : (I₂₂ - I₂₃ * I₃₃⁻¹ * I₂₃ᵀ).PosDef) :
    ((Matrix.fromBlocks I₂₂ I₂₃ I₂₃ᵀ I₃₃)⁻¹).toBlocks₁₁ = (I₂₂ - I₂₃ * I₃₃⁻¹ * I₂₃ᵀ)⁻¹ := by
  let _ : Invertible I₃₃ := h33.isUnit.invertible
  have hinv33 : ⅟I₃₃ = I₃₃⁻¹ := Matrix.invOf_eq_nonsing_inv I₃₃
  have hschur' : (I₂₂ - I₂₃ * ⅟I₃₃ * I₂₃ᵀ).PosDef := by rwa [hinv33]
  let _ : Invertible (I₂₂ - I₂₃ * ⅟I₃₃ * I₂₃ᵀ) := hschur'.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks I₂₂ I₂₃ I₂₃ᵀ I₃₃) :=
    Matrix.fromBlocks₂₂Invertible I₂₂ I₂₃ I₂₃ᵀ I₃₃
  rw [← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks I₂₂ I₂₃ I₂₃ᵀ I₃₃),
    Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    hinv33]

/-- Nonpositivity $a_{3,n}(g) \le 0$ whenever $\mathbf{I}_{33}$ is positive definite. -/
theorem ellipticalA3_nonpos {q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (w : q₃ → ℝ) {I₃₃ : Matrix q₃ q₃ ℝ} (h33 : I₃₃.PosDef) :
    ellipticalA3 w I₃₃ ≤ 0 := by
  rw [ellipticalA3_def]
  have hnn : 0 ≤ star w ⬝ᵥ (I₃₃⁻¹ *ᵥ w) := h33.inv.posSemidef.dotProduct_mulVec_nonneg w
  simpa using neg_nonpos.mpr hnn

/-- Strict negativity $a_{3,n}(g) < 0 \iff \mathbf{w} \ne 0$ when $\mathbf{I}_{33}$ is
positive definite. -/
theorem ellipticalA3_lt_zero_iff {q₃ : Type*} [Fintype q₃] [DecidableEq q₃]
    (w : q₃ → ℝ) {I₃₃ : Matrix q₃ q₃ ℝ} (h33 : I₃₃.PosDef) :
    ellipticalA3 w I₃₃ < 0 ↔ w ≠ 0 := by
  constructor
  · intro hlt hw
    rw [hw, ellipticalA3_def, Matrix.mulVec_zero, dotProduct_zero, neg_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hw
    rw [ellipticalA3_def]
    have hpos : 0 < star w ⬝ᵥ (I₃₃⁻¹ *ᵥ w) := h33.inv.dotProduct_mulVec_pos hw
    simpa using neg_neg_of_pos hpos

/-- **Nuisance-parameter CRB Loewner enlargement (`paper4.tex:555–557`)**:
$\mathbf{I}_{22}^{-1} \le (\mathbf{I}_{22} -
\mathbf{I}_{23}\mathbf{I}_{33}^{-1}\mathbf{I}_{23}^T)^{-1}$
in the positive-semidefinite sense. -/
theorem posSemidef_inv_ellipticalFIM22Schur_sub_inv {q₂ q₃ : Type*} [Fintype q₂] [Fintype q₃]
    [DecidableEq q₂] [DecidableEq q₃] (I₂₂ : Matrix q₂ q₂ ℝ) (I₂₃ : Matrix q₂ q₃ ℝ)
    {I₃₃ : Matrix q₃ q₃ ℝ} (h33 : I₃₃.PosDef)
    (hschur : (ellipticalFIM22Schur I₂₂ I₂₃ I₃₃).PosDef) :
    ((ellipticalFIM22Schur I₂₂ I₂₃ I₃₃)⁻¹ - I₂₂⁻¹).PosSemidef := by
  refine posSemidef_inv_sub_inv hschur ?_
  have hsub : I₂₂ - ellipticalFIM22Schur I₂₂ I₂₃ I₃₃ = I₂₃ * I₃₃⁻¹ * I₂₃ᴴ := by
    rw [ellipticalFIM22Schur, Matrix.conjTranspose_eq_transpose_of_trivial]
    abel
  rw [hsub]
  exact h33.inv.posSemidef.mul_mul_conjTranspose_same I₂₃

/-- Loewner matrix-order version of `posSemidef_inv_ellipticalFIM22Schur_sub_inv`. -/
theorem inv_le_inv_ellipticalFIM22Schur {q₂ q₃ : Type*} [Fintype q₂] [Fintype q₃]
    [DecidableEq q₂] [DecidableEq q₃] (I₂₂ : Matrix q₂ q₂ ℝ) (I₂₃ : Matrix q₂ q₃ ℝ)
    {I₃₃ : Matrix q₃ q₃ ℝ} (h33 : I₃₃.PosDef)
    (hschur : (ellipticalFIM22Schur I₂₂ I₂₃ I₃₃).PosDef) :
    I₂₂⁻¹ ≤ (ellipticalFIM22Schur I₂₂ I₂₃ I₃₃)⁻¹ :=
  (Matrix.le_iff).mpr (posSemidef_inv_ellipticalFIM22Schur_sub_inv I₂₂ I₂₃ h33 hschur)

/-- **Strict nuisance-parameter CRB enlargement (`paper4.tex:557`)**:
when $\mathbf{I}_{33} > 0$, $\mathbf{I}_{22} > 0$, $\mathbf{I}_{\mathrm{schur}} > 0$,
$\mathbf{w} \ne 0$, and $(d\,\mathrm{vec}\,\mathbf{\Sigma}/d\boldsymbol{\theta}_2)^T
\mathrm{vec}\,\mathbf{\Sigma}^{-1} \ne 0$, the nuisance-parameter CRB strictly differs from
$\mathbf{I}_{22}^{-1}$. -/
theorem inv_ellipticalFIM22Schur_ne_inv_of_ne {ι q₂ q₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype q₂] [DecidableEq q₂] [Fintype q₃] [DecidableEq q₃]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) {I₂₂ : Matrix q₂ q₂ ℝ}
    {I₃₃ : Matrix q₃ q₃ ℝ} {w : q₃ → ℝ} (h33 : I₃₃.PosDef) (h22 : I₂₂.PosDef)
    (hschur : (ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃).PosDef)
    (hw : w ≠ 0) (hd : dvecSᵀ *ᵥ S⁻¹.vec ≠ 0) :
    (ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃)⁻¹ ≠ I₂₂⁻¹ := by
  intro heq
  have hinv_eq :
      ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃ = I₂₂ := by
    calc
      _ = ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃ *
          ((ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃)⁻¹ * I₂₂) := by
        rw [heq, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h22.isUnit),
          Matrix.mul_one]
      _ = I₂₂ := by
        rw [← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hschur.isUnit),
          Matrix.one_mul]
  have hsub : I₂₂ - ellipticalFIM22Schur I₂₂ (Matrix.vecMulVec (dvecSᵀ *ᵥ S⁻¹.vec) w) I₃₃ =
      0 := by
    rw [hinv_eq, sub_self]
  rw [ellipticalFIM22Schur, sub_sub_cancel, vecMulVec_mul_inv_mul_transpose] at hsub
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hd
  have hk_entry := congrFun (congrFun hsub k) k
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.zero_apply] at hk_entry
  have ha3 : ellipticalA3 w I₃₃ < 0 := (ellipticalA3_lt_zero_iff w h33).mpr hw
  have hpos : 0 < (-ellipticalA3 w I₃₃) * ((dvecSᵀ *ᵥ S⁻¹.vec) k * (dvecSᵀ *ᵥ S⁻¹.vec) k) :=
    mul_pos (neg_pos.mpr ha3) (mul_self_pos.mpr hk)
  linarith

end NuisanceSchur

end Papers.arxiv_2604_06974
