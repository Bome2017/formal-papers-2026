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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Two-Point Action, Dynamic Programming, and Corner Smoothing

Formalization of Definition 4.7, initial data, Legendre duality, dynamic programming,
piecewise `C¹` Steklov smoothing, and regularity/bound lemmas for Theorem 4.8(i) of
*Contact Large Deviations of Stochastic Vector Bundles* (`arXiv:2609.19679v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Analytic & spectral bounds**: `inner_hermitianPseudoInverse_range_ge`,
  `sq_integral_le_mul_integral_sq`, `velocityConstraintDensity_continuous`,
  `intervalIntegrable_velocityConstraintDensity_of_contDiffOn`,
  `intervalIntegrable_velocityConstraintDensity_of_posDef`,
  `continuous_hermitianPseudoInverse_of_posDef`, `deriv_time_and_gradient_of_contDiffAt`.
- **Singular initial data (Definition 4.7)**: `twoPointAction_zero`,
  `twoPointAction_ge_of_upper_bound`, `intervalPiecewiseTwoPointAction_ge_of_upper_bound`.
- **Legendre duality (Theorem 4.8(i), Step 2)**: `velocityConstraintDensity_legendre_le`,
  `velocityConstraintDensity_legendre_eq`.
- **Dynamic programming & corner smoothing**: `intervalTwoPointAction_dp_le`,
  `IsPiecewiseAdmissiblePathOn`, `intervalPiecewiseTwoPointAction`, `piecewiseTwoPointAction`,
  `piecewiseTwoPointAction_dp_eq`, `twoPointAction_eq_piecewiseTwoPointAction_of_posDef`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix Interval

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_symm_self_lin {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (u w : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin u, w⟫_ℝ = ⟪u, M.toEuclideanLin w⟫_ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) u w

private lemma pseudoInverse_range_inner {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin w, M.hermitianPseudoInverse.toEuclideanLin (M.toEuclideanLin w)⟫_ℝ =
      ⟪w, M.toEuclideanLin w⟫_ℝ := by
  rw [inner_symm_self_lin hM w _]
  congr 1
  calc M.toEuclideanLin (M.hermitianPseudoInverse.toEuclideanLin (M.toEuclideanLin w))
      = (M * M.hermitianPseudoInverse * M).toEuclideanLin w := by
        simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_assoc]
    _ = M.toEuclideanLin w := by rw [Matrix.mul_hermitianPseudoInverse_mul hM]

private lemma toEuclideanLin_eig_apply {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
  ext j; simpa [Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis i) j

/-- Spectral lower bound on the Moore–Penrose pseudoinverse quadratic form on `range M` when
`M ≤ c_max I`. -/
theorem inner_hermitianPseudoInverse_range_ge {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {c_max : ℝ}
    (hle : ∀ w : EuclideanSpace ℝ ι, ⟪w, M.toEuclideanLin w⟫_ℝ ≤ c_max * ‖w‖ ^ 2)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ LinearMap.range M.toEuclideanLin) :
    c_max⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, M.hermitianPseudoInverse.toEuclideanLin u⟫_ℝ := by
  have hH := hM.isHermitian
  rcases hu with ⟨w, rfl⟩
  have heig : ∀ i, M.hermitianPseudoInverse.toEuclideanLin (hH.eigenvectorBasis i) =
      (hH.eigenvalues i)⁻¹ • hH.eigenvectorBasis i := fun i ↦
    Matrix.hermitianPseudoInverse_def M ▸
      hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (toEuclideanLin_eig_apply hH i)
  have hquad : ∀ z : EuclideanSpace ℝ ι, ⟪z, M.hermitianPseudoInverse.toEuclideanLin z⟫_ℝ =
      ∑ i : ι, (hH.eigenvalues i)⁻¹ * ⟪hH.eigenvectorBasis i, z⟫_ℝ ^ 2 := fun z ↦ by
    conv_lhs => rhs; rw [← hH.eigenvectorBasis.sum_repr' z, map_sum]
    simp_rw [map_smul, heig, inner_sum, inner_smul_right, real_inner_comm z (hH.eigenvectorBasis _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad _, ← hH.eigenvectorBasis.sum_sq_inner_right _, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i = 0
  · have hz : ⟪hH.eigenvectorBasis i, M.toEuclideanLin w⟫_ℝ = 0 := by
      rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (hH.eigenvectorBasis i) w,
        toEuclideanLin_eig_apply hH i, hi, zero_smul, inner_zero_left]
    simp [hz]
  · have h1 := hle (hH.eigenvectorBasis i)
    rw [toEuclideanLin_eig_apply hH i, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.orthonormal.1 i] at h1
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm hi)) (by simpa using h1))
      (sq_nonneg _)

/-- Cauchy–Schwarz inequality on `[a, b]`: `(∫ f)^2 ≤ (b - a) ∫ f^2`. -/
theorem sq_integral_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, f s ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  let c : ℝ := (b - a)⁻¹ * ∫ s in a..b, f s
  have hint_c : IntervalIntegrable (fun s ↦ (c - f s) ^ 2) volume a b := by
    have heq2 : (fun s ↦ (c - f s) ^ 2) = fun s ↦ c ^ 2 - 2 * c * f s + f s ^ 2 :=
      funext fun s ↦ by ring
    rw [heq2]
    exact (intervalIntegrable_const.sub (hf.const_mul (2 * c))).add hf2
  have hnn : 0 ≤ ∫ s in a..b, (c - f s) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hsplit : ∫ s in a..b, (c - f s) ^ 2 =
      c ^ 2 * (b - a) - 2 * c * (∫ s in a..b, f s) + ∫ s in a..b, f s ^ 2 := by
    have heq2 : (fun s ↦ (c - f s) ^ 2) = fun s ↦ c ^ 2 - 2 * c * f s + f s ^ 2 :=
      funext fun s ↦ by ring
    rw [heq2, intervalIntegral.integral_add (intervalIntegrable_const.sub (hf.const_mul _)) hf2,
      intervalIntegral.integral_sub intervalIntegrable_const (hf.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [hsplit] at hnn
  have hc_id : c ^ 2 * (b - a) - 2 * c * (∫ s in a..b, f s) =
      -((b - a)⁻¹ * (∫ s in a..b, f s) ^ 2) := by
    dsimp only [c]; field_simp [(sub_pos.mpr hlt).ne']; ring
  rw [hc_id] at hnn
  have hle : (b - a)⁻¹ * (∫ s in a..b, f s) ^ 2 ≤ ∫ s in a..b, f s ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hle (sub_pos.mpr hlt).le
  rwa [mul_inv_cancel_left₀ (sub_pos.mpr hlt).ne'] at this

/-- Joint continuity of `velocityConstraintDensity` when `H₀`, `v`, and `A⁺` are continuous. -/
theorem velocityConstraintDensity_continuous {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse)) :
    Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      velocityConstraintDensity H₀ v A q.1.1 q.1.2 q.2) := by
  have hdiff : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      q.2 - v q.1.1 q.1.2) :=
    continuous_snd.sub (hv.comp continuous_fst)
  have hclm : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A q.1.1 q.1.2).hermitianPseudoInverse) :=
    Matrix.continuous_toEuclideanCLM.comp (hAinv.comp continuous_fst)
  have hlin : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      (A q.1.1 q.1.2).hermitianPseudoInverse.toEuclideanLin (q.2 - v q.1.1 q.1.2)) :=
    (hclm.clm_apply hdiff).congr fun q ↦ by simp [Matrix.toEuclideanCLM_apply]
  have hquad : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ⟪q.2 - v q.1.1 q.1.2,
        (A q.1.1 q.1.2).hermitianPseudoInverse.toEuclideanLin (q.2 - v q.1.1 q.1.2)⟫_ℝ -
        H₀ q.1.1 q.1.2) :=
    (continuous_const.mul (hdiff.inner hlin)).sub (hH₀.comp continuous_fst)
  exact hquad.congr fun q ↦ by simp [velocityConstraintDensity_apply]

/-- Interval integrability of `velocityConstraintDensity` along any `C¹` curve when `H₀`, `v`,
and `A⁺` are continuous. -/
theorem intervalIntegrable_velocityConstraintDensity_of_contDiffOn
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiffOn ℝ 1 γ (uIcc a b)) :
    IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
      volume a b := by
  by_cases heq : a = b
  · subst heq; exact IntervalIntegrable.refl
  wlog hab : a < b generalizing a b γ
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm heq)
    rw [uIcc_comm] at hγ
    exact (this hγ hba.ne hba).symm
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  rw [huIcc] at hγ
  let d : ℝ → EuclideanSpace ℝ ι := fun s ↦ fderivWithin ℝ γ (Icc a b) s 1
  have hd_cont : ContinuousOn d (Icc a b) :=
    ((hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply continuousOn_const)
  have hvc_cont : ContinuousOn (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (d s)) (Icc a b) :=
    (velocityConstraintDensity_continuous hH₀ hv hAinv).comp_continuousOn
      ((continuousOn_id.prodMk hγ.continuousOn).prodMk hd_cont)
  have hint : IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (d s))
      volume a b :=
    hvc_cont.intervalIntegrable_of_Icc hab.le
  refine hint.congr_ae ?_
  have hdiff : ∀ s ∈ Ioc a b, s ≠ b →
      velocityConstraintDensity H₀ v A s (γ s) (d s) =
        velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := fun s hs hsb ↦ by
    have hIoo : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hIoo.1 hIoo.2
    have hds : d s = deriv γ s := by dsimp only [d]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
    rw [hds]
  have hae : ∀ᵐ s ∂volume.restrict (Ι a b),
      velocityConstraintDensity H₀ v A s (γ s) (d s) =
        velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := by
    rw [uIoc_of_le hab.le]
    have hnull : ({b} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton b
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnull] with s hs hne
    exact hdiff s hs (by simpa using hne)
  exact hae

/-- Joint continuity of `(s, z) ↦ (A s z)⁺` when `A` is continuous and positive-definite. -/
theorem continuous_hermitianPseudoInverse_of_posDef
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef) :
    Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse) := by
  have heq : (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse) =
      fun p : ℝ × EuclideanSpace ℝ ι ↦ (A p.1 p.2)⁻¹ :=
    funext fun p ↦ Matrix.hermitianPseudoInverse_of_posDef (hApd p.1 p.2)
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  refine (continuousAt_matrix_inv (A p.1 p.2) ?_).comp (f := Function.uncurry A)
    (hA.continuousAt (x := p))
  simp only [Ring.inverse_eq_inv']
  exact continuousAt_id.inv₀ (hApd p.1 p.2).det_pos.ne'

/-- Interval integrability of `velocityConstraintDensity` along any `C¹` curve when `A` is
continuous and everywhere positive-definite. -/
theorem intervalIntegrable_velocityConstraintDensity_of_posDef
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiffOn ℝ 1 γ (uIcc a b)) :
    IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
      volume a b :=
  intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv
    (continuous_hermitianPseudoInverse_of_posDef hA hApd) hγ

/-- Joint continuity of `∂_t φ` and `∇_x φ` and chain-rule splitting near `(t₀, x₀)` when
`φ` is `C¹` at `(t₀, x₀)`. -/
theorem deriv_time_and_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContinuousAt (fun p : ℝ × E ↦ deriv (fun s ↦ φ s p.2) p.1) (t₀, x₀) ∧
      ContinuousAt (fun p : ℝ × E ↦ gradient (φ p.1) p.2) (t₀, x₀) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀),
        ContDiffAt ℝ 1 (Function.uncurry φ) p ∧
        (∀ w : E, fderiv ℝ (Function.uncurry φ) p (1, w) =
          deriv (fun s ↦ φ s p.2) p.1 + ⟪w, gradient (φ p.1) p.2⟫_ℝ) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hφ.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  have hopen : IsOpen (Metric.ball (t₀, x₀) r) := Metric.isOpen_ball
  have hdiff_on : ∀ p ∈ Metric.ball (t₀, x₀) r, DifferentiableAt ℝ (Function.uncurry φ) p :=
    fun p hp ↦ ((hU_cd.mono hball) p hp).differentiableWithinAt one_ne_zero |>.differentiableAt
      (hopen.mem_nhds hp)
  have hfderiv_cont : ContinuousAt (fun p ↦ fderiv ℝ (Function.uncurry φ) p) (t₀, x₀) := by
    have hcont_on : ContinuousOn (fderivWithin ℝ (Function.uncurry φ) (Metric.ball (t₀, x₀) r))
        (Metric.ball (t₀, x₀) r) :=
      (hU_cd.mono hball).continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
    have hca := hcont_on.continuousAt (hopen.mem_nhds (Metric.mem_ball_self hr))
    refine hca.congr ?_
    filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr)] with p hp
    rw [fderivWithin_of_mem_nhds (hopen.mem_nhds hp)]
  have hderiv_eq : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀),
      deriv (fun s ↦ φ s p.2) p.1 = fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr)] with p hp
    have hd : HasDerivAt (fun s ↦ φ s p.2) (fderiv ℝ (Function.uncurry φ) p (1, 0)) p.1 :=
      ((hdiff_on p hp).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
    exact hd.deriv
  have hgrad_eq : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀),
      gradient (φ p.1) p.2 =
        (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ (Function.uncurry φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr)] with p hp
    have hd : HasFDerivAt (φ p.1)
        ((fderiv ℝ (Function.uncurry φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      (HasFDerivAt.comp p.2 (hdiff_on p hp).hasFDerivAt
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
          (hasFDerivAt_id p.2))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    apply (InnerProductSpace.toDual ℝ E).injective
    ext w
    rw [toDual_apply_apply, inner_gradient_left, hd.fderiv]
    simp
  have hdt_cont : ContinuousAt (fun p : ℝ × E ↦ deriv (fun s ↦ φ s p.2) p.1) (t₀, x₀) :=
    (hfderiv_cont.clm_apply continuousAt_const).congr (hderiv_eq.mono fun _ h ↦ h.symm)
  have hgr_cont : ContinuousAt (fun p : ℝ × E ↦ gradient (φ p.1) p.2) (t₀, x₀) := by
    have hinr : Continuous (fun L : (ℝ × E) →L[ℝ] ℝ ↦ L.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E)).continuous
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      (hinr.continuousAt.comp hfderiv_cont)).congr (hgrad_eq.mono fun _ h ↦ h.symm)
  refine ⟨hdt_cont, hgr_cont, ?_⟩
  filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr), hderiv_eq, hgrad_eq]
    with p hp hdeq hgeq
  refine ⟨((hU_cd.mono hball) p hp).contDiffAt (hopen.mem_nhds hp), fun w ↦ ?_⟩
  have hsplit : ((1 : ℝ), w) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by ext <;> simp
  have hfd_w : fderiv ℝ (Function.uncurry φ) p ((0 : ℝ), w) = ⟪w, gradient (φ p.1) p.2⟫_ℝ := by
    rw [real_inner_comm, hgeq, toDual_symm_apply]
    simp
  rw [hsplit, map_add, hdeq, hfd_w]

end Helpers

section InitialAndLegendre

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Singular initial data of `twoPointAction` at `t = 0` (Definition 4.7,
Theorem 4.8(i)): `S₀(y₀, y₀) = 0` and `S₀(y₀, y) = ⊤` for `y ≠ y₀`. -/
theorem twoPointAction_zero (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    twoPointAction H₀ v A 0 y₀ y₀ = 0 ∧
      (y ≠ y₀ → twoPointAction H₀ v A 0 y₀ y = ⊤) := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · let γ₀ : ℝ → EuclideanSpace ℝ ι := fun s ↦ y₀ + s • v 0 y₀
    have hγ₀_cd : ContDiff ℝ 1 γ₀ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ₀_deriv : deriv γ₀ 0 = v 0 y₀ := by
      have hd : HasDerivAt (fun s : ℝ ↦ y₀ + s • v 0 y₀) (v 0 y₀) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (v 0 y₀)).const_add y₀).congr_deriv
          (one_smul ℝ (v 0 y₀))
      exact hd.deriv
    have hγ₀_adm : IsAdmissiblePathOn v A 0 0 y₀ y₀ γ₀ := by
      rw [isAdmissiblePathOn_iff]
      refine ⟨hγ₀_cd.contDiffOn, by simp [γ₀], by simp [γ₀], fun s hs ↦ ?_⟩
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simp only [γ₀, zero_smul, add_zero, hγ₀_deriv, sub_self, Submodule.zero_mem]
    have hset : ((fun γ ↦ (pathAction H₀ v A 0 0 γ : EReal)) ''
        {γ | IsAdmissiblePathOn v A 0 0 y₀ y₀ γ}) = {(0 : EReal)} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨γ, -, rfl⟩; simp [pathAction_def, intervalIntegral.integral_same]
      · rintro rfl; exact ⟨γ₀, hγ₀_adm, by simp [pathAction_def, intervalIntegral.integral_same]⟩
    rw [twoPointAction_def, intervalTwoPointAction_def, hset, csInf_singleton]
  · have hempty : {γ | IsAdmissiblePathOn v A 0 0 y₀ y γ} = ∅ := by
      ext γ
      simp only [Set.mem_ofPred_eq, isAdmissiblePathOn_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h0, ht, _⟩
      exact hne (ht.symm.trans h0)
    rw [twoPointAction_def, intervalTwoPointAction_def, hempty, Set.image_empty, _root_.sInf_empty]

/-- **Legendre duality inequality** (Theorem 4.8(i), Step 2): for every symmetric
positive-semidefinite tensor `A(t, y)` and every admissible velocity `yDot - v(t, y) ∈ im A(t, y)`,
`⟪yDot, p⟫ - ε(t, y, yDot) ≤ H(t, y, p)`. -/
theorem velocityConstraintDensity_legendre_le {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {t : ℝ} {y yDot p : EuclideanSpace ℝ ι} (hA : (A t y).PosSemidef)
    (hrange : yDot - v t y ∈ LinearMap.range (A t y).toEuclideanLin) :
    ⟪yDot, p⟫_ℝ - velocityConstraintDensity H₀ v A t y yDot ≤
      quadContactPotential H₀ v A t y p := by
  rcases hrange with ⟨w, hw⟩
  have hyDot : yDot = v t y + (A t y).toEuclideanLin w := by rw [hw]; abel
  have h1 : ⟪yDot - v t y,
      (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)⟫_ℝ =
      ⟪w, (A t y).toEuclideanLin w⟫_ℝ := by
    rw [← hw]
    exact pseudoInverse_range_inner hA.isHermitian w
  have h2 : ⟪(A t y).toEuclideanLin w, p⟫_ℝ = ⟪w, (A t y).toEuclideanLin p⟫_ℝ :=
    inner_symm_self_lin hA.isHermitian w p
  have hquad : ⟪p - w, (A t y).toEuclideanLin (p - w)⟫_ℝ =
      ⟪p, (A t y).toEuclideanLin p⟫_ℝ - 2 * ⟪w, (A t y).toEuclideanLin p⟫_ℝ +
        ⟪w, (A t y).toEuclideanLin w⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [← inner_symm_self_lin hA.isHermitian p w, real_inner_comm ((A t y).toEuclideanLin p) w]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪p - w, (A t y).toEuclideanLin (p - w)⟫_ℝ :=
    mul_nonneg (by positivity) (posSemidef_toEuclideanLin_nonneg hA (p - w))
  rw [velocityConstraintDensity_apply, h1, hyDot, inner_add_left, h2, quadContactPotential_apply]
  linarith [hquad]

/-- **Legendre duality equality** (Theorem 4.8(i), Step 2): along the characteristic
velocity `yDot* = charVelocity v A t y p = v + A p`, `yDot* - v ∈ im A` and equality holds in
`velocityConstraintDensity_legendre_le`. -/
theorem velocityConstraintDensity_legendre_eq (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y p : EuclideanSpace ℝ ι} (hA : (A t y).PosSemidef) :
    let yDot := charVelocity v A t y p
    yDot - v t y ∈ LinearMap.range (A t y).toEuclideanLin ∧
      ⟪yDot, p⟫_ℝ - velocityConstraintDensity H₀ v A t y yDot =
        quadContactPotential H₀ v A t y p := by
  intro yDot
  have hy : yDot - v t y = (A t y).toEuclideanLin p := by simp [yDot, charVelocity_apply]
  have hr : yDot - v t y ∈ LinearMap.range (A t y).toEuclideanLin := ⟨p, hy.symm⟩
  refine ⟨hr, ?_⟩
  have h1 : ⟪yDot - v t y,
      (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)⟫_ℝ =
      ⟪p, (A t y).toEuclideanLin p⟫_ℝ := by
    rw [hy]
    exact pseudoInverse_range_inner hA.isHermitian p
  have hy' : yDot = v t y + (A t y).toEuclideanLin p := by simp [yDot, charVelocity_apply]
  rw [velocityConstraintDensity_apply, h1, hy', inner_add_left, quadContactPotential_apply,
    show ⟪(A t y).toEuclideanLin p, p⟫_ℝ = ⟪p, (A t y).toEuclideanLin p⟫_ℝ from
      real_inner_comm _ _]
  ring

end InitialAndLegendre

section DynamicProgramming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting inequality for smooth `C¹` admissible paths (`intervalTwoPointAction`):
every smooth admissible path on `[t₁, t₃]` splits at intermediate time `t₂ ∈ [t₁, t₃]`. -/
theorem intervalTwoPointAction_dp_le {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (y₀ y : EuclideanSpace ℝ ι) :
    ⨅ z : EuclideanSpace ℝ ι,
        (intervalTwoPointAction H₀ v A t₁ t₂ y₀ z +
          intervalTwoPointAction H₀ v A t₂ t₃ z y) ≤
      intervalTwoPointAction H₀ v A t₁ t₃ y₀ y := by
  rw [intervalTwoPointAction_def]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only
  rw [Set.mem_ofPred_eq, isAdmissiblePathOn_iff] at hγ
  have hγ_L : IsAdmissiblePathOn v A t₁ t₂ y₀ (γ t₂) γ := by
    rw [isAdmissiblePathOn_iff]
    refine ⟨hγ.1.mono ?_, hγ.2.1, rfl, fun s hs ↦ hγ.2.2.2 s ⟨hs.1, hs.2.trans ht₂₃⟩⟩
    rw [uIcc_of_le ht₁₂, uIcc_of_le (ht₁₂.trans ht₂₃)]
    exact Set.Icc_subset_Icc_right ht₂₃
  have hγ_R : IsAdmissiblePathOn v A t₂ t₃ (γ t₂) y γ := by
    rw [isAdmissiblePathOn_iff]
    refine ⟨hγ.1.mono ?_, rfl, hγ.2.2.1, fun s hs ↦ hγ.2.2.2 s ⟨ht₁₂.trans hs.1, hs.2⟩⟩
    rw [uIcc_of_le ht₂₃, uIcc_of_le (ht₁₂.trans ht₂₃)]
    exact Set.Icc_subset_Icc_left ht₁₂
  have h_int1 := intervalIntegrable_velocityConstraintDensity_of_contDiffOn
    hH₀ hv hAinv (isAdmissiblePathOn_iff.mp hγ_L).1
  have h_int2 := intervalIntegrable_velocityConstraintDensity_of_contDiffOn
    hH₀ hv hAinv (isAdmissiblePathOn_iff.mp hγ_R).1
  have hadd : pathAction H₀ v A t₁ t₃ γ =
      pathAction H₀ v A t₁ t₂ γ + pathAction H₀ v A t₂ t₃ γ := by
    rw [pathAction_def, pathAction_def, pathAction_def]
    exact (intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2).symm
  have hL_le : intervalTwoPointAction H₀ v A t₁ t₂ y₀ (γ t₂) ≤
      (pathAction H₀ v A t₁ t₂ γ : EReal) := by
    rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, hγ_L, rfl⟩
  have hR_le : intervalTwoPointAction H₀ v A t₂ t₃ (γ t₂) y ≤
      (pathAction H₀ v A t₂ t₃ γ : EReal) := by
    rw [intervalTwoPointAction_def]; exact sInf_le ⟨γ, hγ_R, rfl⟩
  calc ⨅ z : EuclideanSpace ℝ ι,
        (intervalTwoPointAction H₀ v A t₁ t₂ y₀ z + intervalTwoPointAction H₀ v A t₂ t₃ z y)
      ≤ intervalTwoPointAction H₀ v A t₁ t₂ y₀ (γ t₂) +
          intervalTwoPointAction H₀ v A t₂ t₃ (γ t₂) y := iInf_le _ (γ t₂)
    _ ≤ (pathAction H₀ v A t₁ t₂ γ : EReal) + (pathAction H₀ v A t₂ t₃ γ : EReal) :=
        add_le_add hL_le hR_le
    _ = (pathAction H₀ v A t₁ t₃ γ : EReal) := by rw [← EReal.coe_add, hadd]

/-- A **piecewise `C¹` admissible path** on `[t₁, t₂]` from `y₀` to `y`: continuous on `[t₁, t₂]`
and `C¹` admissible on each subinterval `[τ k, τ (k+1)]` of a finite monotone partition `τ`. -/
def IsPiecewiseAdmissiblePathOn
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) (γ : ℝ → EuclideanSpace ℝ ι) : Prop :=
  t₁ ≤ t₂ ∧ ContinuousOn γ (Icc t₁ t₂) ∧ γ t₁ = y₀ ∧ γ t₂ = y ∧
    ∃ (K : ℕ) (τ : Fin (K + 2) → ℝ),
      τ 0 = t₁ ∧ τ (Fin.last (K + 1)) = t₂ ∧ Monotone τ ∧
        ∀ k : Fin (K + 1), τ k.castSucc < τ k.succ →
          ContDiffOn ℝ 1 γ (Icc (τ k.castSucc) (τ k.succ)) ∧
          ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
            deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin

theorem isPiecewiseAdmissiblePathOn_iff
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {t₁ t₂ : ℝ} {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι} :
    IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ ↔
      t₁ ≤ t₂ ∧ ContinuousOn γ (Icc t₁ t₂) ∧ γ t₁ = y₀ ∧ γ t₂ = y ∧
        ∃ (K : ℕ) (τ : Fin (K + 2) → ℝ),
          τ 0 = t₁ ∧ τ (Fin.last (K + 1)) = t₂ ∧ Monotone τ ∧
            ∀ k : Fin (K + 1), τ k.castSucc < τ k.succ →
              ContDiffOn ℝ 1 γ (Icc (τ k.castSucc) (τ k.succ)) ∧
              ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
                deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin := by
  rfl

/-- Piecewise `C¹` interval two-point action. -/
def intervalPiecewiseTwoPointAction
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) : EReal :=
  sInf ((fun γ ↦ (pathAction H₀ v A t₁ t₂ γ : EReal)) ''
    {γ | IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ})

theorem intervalPiecewiseTwoPointAction_def
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) :
    intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ y =
      sInf ((fun γ ↦ (pathAction H₀ v A t₁ t₂ γ : EReal)) ''
        {γ | IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ}) := by
  rfl

/-- Piecewise `C¹` two-point action starting at `0`. -/
def piecewiseTwoPointAction
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y₀ y : EuclideanSpace ℝ ι) : EReal :=
  intervalPiecewiseTwoPointAction H₀ v A 0 t y₀ y

theorem piecewiseTwoPointAction_def
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y₀ y : EuclideanSpace ℝ ι) :
    piecewiseTwoPointAction H₀ v A t y₀ y =
      intervalPiecewiseTwoPointAction H₀ v A 0 t y₀ y := by
  rfl

private lemma isPiecewiseAdmissiblePathOn_of_admissible
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsAdmissiblePathOn v A t₁ t₂ y₀ y γ) :
    IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ := by
  rw [isAdmissiblePathOn_iff] at hγ
  have hcd : ContDiffOn ℝ 1 γ (Icc t₁ t₂) := by simpa [uIcc_of_le ht] using hγ.1
  refine ⟨ht, hcd.continuousOn, hγ.2.1, hγ.2.2.1, 0, ![t₁, t₂], rfl, rfl, ?_, fun k hk ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases k
    exact ⟨hcd, fun s hs ↦ hγ.2.2.2 s ⟨hs.1.le, hs.2.le⟩⟩

private lemma intervalIntegrable_piecewise
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    {t₁ t₂ : ℝ} {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ y γ) :
    IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
      volume t₁ t₂ := by
  rcases hγ with ⟨ht, _, _, _, K, τ, hτ0, hτL, hτ_mono, hpieces⟩
  have hind : ∀ m : ℕ, (hm : m ≤ K + 1) →
      IntervalIntegrable (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
        volume t₁ (τ ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (K + 2)) = 0 from rfl, hτ0]
    | succ n ih =>
      intro hn
      have hn' : n ≤ K + 1 := Nat.le_of_succ_le hn
      let kn : Fin (K + 1) := ⟨n, hn⟩
      have hseg : IntervalIntegrable
          (fun s ↦ velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))
          volume (τ kn.castSucc) (τ kn.succ) := by
        by_cases hlt : τ kn.castSucc < τ kn.succ
        · have hcd : ContDiffOn ℝ 1 γ (uIcc (τ kn.castSucc) (τ kn.succ)) := by
            rw [uIcc_of_le hlt.le]; exact (hpieces kn hlt).1
          exact intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv hcd
        · have heq : τ kn.castSucc = τ kn.succ :=
            le_antisymm (hτ_mono (Fin.castSucc_le_succ kn)) (not_lt.mp hlt)
          rw [heq]
      exact (ih hn').trans hseg
  have hfl : (⟨K + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 2)) = Fin.last (K + 1) := rfl
  simpa only [hfl, hτL] using hind (K + 1) le_rfl

/-- Uniform lower bound on `intervalPiecewiseTwoPointAction` when `H₀ ≤ B_H` and `A.PosSemidef`. -/
theorem intervalPiecewiseTwoPointAction_ge_of_upper_bound
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef) {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (y₀ y : EuclideanSpace ℝ ι) :
    ((-(t₂ - t₁) * max B_H 0 : ℝ) : EReal) ≤
      intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ y := by
  rw [intervalPiecewiseTwoPointAction]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only
  rw [EReal.coe_le_coe_iff, pathAction_def]
  have hint := intervalIntegrable_piecewise hH₀ hv hAinv hγ
  have hlow : ∫ _ in t₁..t₂, (-max B_H 0) ≤
      ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := by
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const hint fun s _ ↦ ?_
    rw [velocityConstraintDensity_apply]
    have hnn := posSemidef_toEuclideanLin_nonneg (Matrix.posSemidef_hermitianPseudoInverse
      (hA_psd s (γ s))) (deriv γ s - v s (γ s))
    linarith [hH₀_ub s (γ s), le_max_left B_H 0]
  have hconst : ∫ _ in t₁..t₂, (-max B_H 0) = -(t₂ - t₁) * max B_H 0 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact hconst ▸ hlow

/-- Exact **dynamic programming identity** for `piecewiseTwoPointAction`. -/
theorem piecewiseTwoPointAction_dp_eq
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef) {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (y₀ y : EuclideanSpace ℝ ι) :
    intervalPiecewiseTwoPointAction H₀ v A t₁ t₃ y₀ y =
      ⨅ z : EuclideanSpace ℝ ι,
        (intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ z +
          intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ z y) := by
  have hconcat : ∀ z γ₁ γ₂,
      IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ z γ₁ →
      IsPiecewiseAdmissiblePathOn v A t₂ t₃ z y γ₂ →
      ∃ γ, IsPiecewiseAdmissiblePathOn v A t₁ t₃ y₀ y γ ∧
        pathAction H₀ v A t₁ t₃ γ =
          pathAction H₀ v A t₁ t₂ γ₁ + pathAction H₀ v A t₂ t₃ γ₂ := by
    intro z γ₁ γ₂ hγ₁ hγ₂
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ if s ≤ t₂ then γ₁ s else γ₂ s
    have hγ₁_eq : ∀ s ∈ Icc t₁ t₂, γ s = γ₁ s := fun s hs ↦ by
      dsimp only [γ]; exact ite_eq_left hs.2
    have hγ₂_eq : ∀ s ∈ Icc t₂ t₃, γ s = γ₂ s := fun s hs ↦ by
      by_cases hle : s ≤ t₂
      · have hs2 : s = t₂ := le_antisymm hle hs.1
        subst hs2; simp [γ, hγ₁.2.2.2.1, hγ₂.2.2.1]
      · dsimp only [γ]; exact ite_eq_right hle
    rcases hγ₁ with ⟨_, hcont₁, h₁0, h₁2, K₁, τ₁, hτ₁0, hτ₁L, hτ₁m, hp₁⟩
    rcases hγ₂ with ⟨_, hcont₂, h₂0, h₂3, K₂, τ₂, hτ₂0, hτ₂L, hτ₂m, hp₂⟩
    have hcont : ContinuousOn γ (Icc t₁ t₃) := by
      have h1 : ContinuousOn γ (Icc t₁ t₂) := hcont₁.congr hγ₁_eq
      have h2 : ContinuousOn γ (Icc t₂ t₃) := hcont₂.congr hγ₂_eq
      have hU : Icc t₁ t₂ ∪ Icc t₂ t₃ = Icc t₁ t₃ := Set.Icc_union_Icc_eq_Icc ht₁₂ ht₂₃
      rw [← hU]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    let K := K₁ + K₂ + 1
    let τ : Fin (K + 2) → ℝ := fun i ↦
      if h : (i : ℕ) ≤ K₁ + 1 then τ₁ ⟨i, Nat.lt_succ_of_le h⟩
      else τ₂ ⟨i - (K₁ + 1), by omega⟩
    have hτ_mono : Monotone τ := fun i j hij ↦ by
      dsimp only [τ]
      split_ifs with hi hj hj
      · exact hτ₁m (Fin.mk_le_mk.mpr hij)
      · calc τ₁ ⟨i, Nat.lt_succ_of_le hi⟩ ≤ τ₁ (Fin.last (K₁ + 1)) :=
              hτ₁m (Fin.le_last _)
          _ = t₂ := hτ₁L
          _ = τ₂ 0 := hτ₂0.symm
          _ ≤ τ₂ ⟨j - (K₁ + 1), _⟩ := hτ₂m (Fin.zero_le _)
      · omega
      · exact hτ₂m (Fin.mk_le_mk.mpr (by omega))
    have hγ_pw : IsPiecewiseAdmissiblePathOn v A t₁ t₃ y₀ y γ := by
      refine ⟨ht₁₂.trans ht₂₃, hcont, hγ₁_eq t₁ ⟨le_rfl, ht₁₂⟩ ▸ h₁0,
        hγ₂_eq t₃ ⟨ht₂₃, le_rfl⟩ ▸ h₂3, K, τ, ?_, ?_, hτ_mono, fun k hk ↦ ?_⟩
      · dsimp only [τ]; split_ifs with h
        · exact hτ₁0
        · simp at h
      · dsimp only [τ]; split_ifs with h
        · have hlt : (Fin.last (K + 1) : ℕ) = K + 1 := Fin.val_last _
          omega
        · rw [show (⟨(Fin.last (K + 1) : ℕ) - (K₁ + 1), by omega⟩ : Fin (K₂ + 2)) =
              Fin.last (K₂ + 1) from Fin.ext (by simp [K]; omega), hτ₂L]
      · by_cases hk1 : (k : ℕ) + 1 ≤ K₁ + 1
        · let k₁ : Fin (K₁ + 1) := ⟨k, by omega⟩
          have hI : τ k.castSucc = τ₁ k₁.castSucc ∧ τ k.succ = τ₁ k₁.succ := by
            simp only [τ, Fin.val_castSucc, Fin.val_succ, k₁]
            split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
          rw [hI.1, hI.2] at hk ⊢
          have hsub : Icc (τ₁ k₁.castSucc) (τ₁ k₁.succ) ⊆ Icc t₁ t₂ :=
            Set.Icc_subset_Icc (hτ₁0 ▸ hτ₁m (Fin.zero_le _)) (hτ₁L ▸ hτ₁m (Fin.le_last _))
          have hp := hp₁ k₁ hk
          refine ⟨hp.1.congr (fun s hs ↦ hγ₁_eq s (hsub hs)), fun s hs ↦ ?_⟩
          have hlt2 : s < t₂ := lt_of_lt_of_le hs.2 (hτ₁L ▸ hτ₁m (Fin.le_last _))
          have hev : γ =ᶠ[𝓝 s] γ₁ :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt2)
              (fun r hr ↦ by dsimp only [γ]; exact ite_eq_left hr.le)
          rw [hev.deriv_eq, hγ₁_eq s (hsub ⟨hs.1.le, hs.2.le⟩)]
          exact hp.2 s hs
        · have hk_lt : (k : ℕ) < K₁ + K₂ + 2 := by simp [K]
          let k₂ : Fin (K₂ + 1) := ⟨k - (K₁ + 1), by omega⟩
          have hI : τ k.castSucc = τ₂ k₂.castSucc ∧ τ k.succ = τ₂ k₂.succ := by
            by_cases hk0 : (k : ℕ) ≤ K₁ + 1
            · have hk_eq : (k : ℕ) = K₁ + 1 := by omega
              have h1 : (⟨(k : ℕ), Nat.lt_succ_of_le hk0⟩ : Fin (K₁ + 2)) =
                  Fin.last (K₁ + 1) := Fin.ext (by simp [hk_eq])
              have h2 : k₂.castSucc = 0 := Fin.ext (by simp [k₂, hk_eq])
              have h3 : τ k.castSucc = τ₂ k₂.castSucc := by
                simp only [τ, Fin.val_castSucc, dite_eq_left hk0, h1, hτ₁L, h2, hτ₂0]
              have h4 : τ k.succ = τ₂ k₂.succ := by
                have hk_succ_gt : ¬ ((k : ℕ) + 1 ≤ K₁ + 1) := by omega
                simp only [τ, Fin.val_succ, dite_eq_right hk_succ_gt]
                exact congrArg τ₂ (Fin.ext (by simp [k₂, hk_eq]))
              exact ⟨h3, h4⟩
            · have hk_succ_gt : ¬ ((k : ℕ) + 1 ≤ K₁ + 1) := by omega
              simp only [τ, Fin.val_castSucc, Fin.val_succ, dite_eq_right hk0,
                dite_eq_right hk_succ_gt]
              exact ⟨congrArg τ₂ (Fin.ext (by simp [k₂])),
                congrArg τ₂ (Fin.ext (by simp [k₂]; omega))⟩
          rw [hI.1, hI.2] at hk ⊢
          have hsub : Icc (τ₂ k₂.castSucc) (τ₂ k₂.succ) ⊆ Icc t₂ t₃ :=
            Set.Icc_subset_Icc (hτ₂0 ▸ hτ₂m (Fin.zero_le _)) (hτ₂L ▸ hτ₂m (Fin.le_last _))
          have hp := hp₂ k₂ hk
          refine ⟨hp.1.congr (fun s hs ↦ hγ₂_eq s (hsub hs)), fun s hs ↦ ?_⟩
          have hgt2 : t₂ < s := lt_of_le_of_lt (hτ₂0 ▸ hτ₂m (Fin.zero_le _)) hs.1
          have hev : γ =ᶠ[𝓝 s] γ₂ :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun r hr ↦ by
              dsimp only [γ]; exact ite_eq_right (not_le.mpr hr)
          rw [hev.deriv_eq, hγ₂_eq s (hsub ⟨hs.1.le, hs.2.le⟩)]
          exact hp.2 s hs
    have hi_γ := intervalIntegrable_piecewise hH₀ hv hAinv hγ_pw
    have hi_1 : IntervalIntegrable
        (fun s ↦ velocityConstraintDensity H₀ v A s (γ₁ s) (deriv γ₁ s)) volume t₁ t₂ :=
      intervalIntegrable_piecewise hH₀ hv hAinv ⟨ht₁₂, hcont₁, h₁0, h₁2, K₁, τ₁, hτ₁0, hτ₁L,
        hτ₁m, hp₁⟩
    have hi_2 : IntervalIntegrable
        (fun s ↦ velocityConstraintDensity H₀ v A s (γ₂ s) (deriv γ₂ s)) volume t₂ t₃ :=
      intervalIntegrable_piecewise hH₀ hv hAinv ⟨ht₂₃, hcont₂, h₂0, h₂3, K₂, τ₂, hτ₂0, hτ₂L,
        hτ₂m, hp₂⟩
    have hsplit : pathAction H₀ v A t₁ t₃ γ =
        pathAction H₀ v A t₁ t₂ γ₁ + pathAction H₀ v A t₂ t₃ γ₂ := by
      rw [pathAction_def, pathAction_def, pathAction_def]
      have h12 : ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) =
          ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ₁ s) (deriv γ₁ s) := by
        refine intervalIntegral.integral_congr_ae ?_
        by_cases hlt12 : t₁ = t₂
        · subst hlt12; simp
        have hnull : ({t₂} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton t₂
        rw [uIoc_of_le ht₁₂]
        filter_upwards [hnull] with s hne hs
        have hst2 : s < t₂ := lt_of_le_of_ne hs.2 (by simpa using hne)
        have hev : γ =ᶠ[𝓝 s] γ₁ :=
          Filter.eventually_of_mem (Iio_mem_nhds hst2)
            fun r hr ↦ by dsimp only [γ]; exact ite_eq_left hr.le
        rw [hγ₁_eq s ⟨hs.1.le, hs.2⟩, hev.deriv_eq]
      have h23 : ∫ s in t₂..t₃, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) =
          ∫ s in t₂..t₃, velocityConstraintDensity H₀ v A s (γ₂ s) (deriv γ₂ s) := by
        refine intervalIntegral.integral_congr_ae ?_
        by_cases hlt23 : t₂ = t₃
        · subst hlt23; simp
        rw [uIoc_of_le ht₂₃]
        filter_upwards with s hs
        have hev : γ =ᶠ[𝓝 s] γ₂ :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦ by
            dsimp only [γ]; exact ite_eq_right (not_le.mpr hr)
        rw [hγ₂_eq s ⟨hs.1.le, hs.2⟩, hev.deriv_eq]
      rw [← h12, ← h23]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi_γ.mono_set (by
          rw [Set.uIcc_of_le ht₁₂, Set.uIcc_of_le (ht₁₂.trans ht₂₃)]
          exact Set.Icc_subset_Icc_right ht₂₃))
        (hi_γ.mono_set (by
          rw [Set.uIcc_of_le ht₂₃, Set.uIcc_of_le (ht₁₂.trans ht₂₃)]
          exact Set.Icc_subset_Icc_left ht₁₂))).symm
    exact ⟨γ, hγ_pw, hsplit⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    let s₁ := intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ z
    let s₂ := intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ z y
    let L := intervalPiecewiseTwoPointAction H₀ v A t₁ t₃ y₀ y
    have hs₁_nb : s₁ ≠ ⊥ := fun hb ↦ by
      have hge := intervalPiecewiseTwoPointAction_ge_of_upper_bound hH₀ hv hAinv hA_psd
        hH₀_ub ht₁₂ y₀ z
      rw [← show s₁ = intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ z from rfl, hb] at hge
      exact not_lt_of_ge hge (EReal.bot_lt_coe _)
    have hs₂_nb : s₂ ≠ ⊥ := fun hb ↦ by
      have hge := intervalPiecewiseTwoPointAction_ge_of_upper_bound hH₀ hv hAinv hA_psd
        hH₀_ub ht₂₃ z y
      rw [← show s₂ = intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ z y from rfl, hb] at hge
      exact not_lt_of_ge hge (EReal.bot_lt_coe _)
    by_contra hlt
    have hlt' : s₁ + s₂ < L := not_le.mp hlt
    have hs_nt : s₁ + s₂ ≠ ⊤ := hlt'.ne_top
    have hs₁_nt : s₁ ≠ ⊤ := fun ht1 ↦ hs_nt (ht1 ▸ EReal.top_add_of_ne_bot hs₂_nb)
    have hs₂_nt : s₂ ≠ ⊤ := fun ht2 ↦ hs_nt (ht2 ▸ EReal.add_top_of_ne_bot hs₁_nb)
    have heq₁ : ((s₁.toReal : ℝ) : EReal) = s₁ := EReal.coe_toReal hs₁_nt hs₁_nb
    have heq₂ : ((s₂.toReal : ℝ) : EReal) = s₂ := EReal.coe_toReal hs₂_nt hs₂_nb
    have hlt_real : ((s₁.toReal + s₂.toReal : ℝ) : EReal) < L := by
      rw [EReal.coe_add, heq₁, heq₂]; exact hlt'
    have hL_nb : L ≠ ⊥ := fun hb ↦ by
      rw [hb] at hlt_real; exact not_lt_of_ge bot_le hlt_real
    obtain ⟨r, ε, hε_pos, hr_lt, hr_eq⟩ : ∃ r ε : ℝ,
        0 < ε ∧ (r : EReal) < L ∧ s₁.toReal + ε + (s₂.toReal + ε) = r := by
      by_cases hL : L = ⊤
      · refine ⟨s₁.toReal + s₂.toReal + 2, 1, one_pos, ?_, by ring⟩
        rw [hL]; exact EReal.coe_lt_top _
      · have heqL : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal hL hL_nb
        have hL_real : s₁.toReal + s₂.toReal < L.toReal := by
          rwa [← heqL, EReal.coe_lt_coe_iff] at hlt_real
        refine ⟨(s₁.toReal + s₂.toReal + L.toReal) / 2,
          (L.toReal - (s₁.toReal + s₂.toReal)) / 4, by linarith, ?_, by ring⟩
        have hmid : (s₁.toReal + s₂.toReal + L.toReal) / 2 < L.toReal := by linarith
        exact (EReal.coe_lt_coe_iff.mpr hmid).trans_eq heqL
    have hlt₁ : s₁ < ((s₁.toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← heq₁]
      rw [EReal.coe_lt_coe_iff]; linarith
    have hlt₂ : s₂ < ((s₂.toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← heq₂]
      rw [EReal.coe_lt_coe_iff]; linarith
    have hs₁_eq : s₁.toReal =
        (sInf ((fun γ ↦ (pathAction H₀ v A t₁ t₂ γ : EReal)) ''
          {γ | IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ z γ})).toReal := rfl
    have hs₂_eq : s₂.toReal =
        (sInf ((fun γ ↦ (pathAction H₀ v A t₂ t₃ γ : EReal)) ''
          {γ | IsPiecewiseAdmissiblePathOn v A t₂ t₃ z y γ})).toReal := rfl
    have hlt₁_rw := hlt₁; have hlt₂_rw := hlt₂
    rw [show s₁ = intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ z from rfl,
      intervalPiecewiseTwoPointAction, sInf_lt_iff] at hlt₁_rw
    rw [show s₂ = intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ z y from rfl,
      intervalPiecewiseTwoPointAction, sInf_lt_iff] at hlt₂_rw
    obtain ⟨_, ⟨γ₁, hγ₁, rfl⟩, hlt₁'⟩ := hlt₁_rw
    obtain ⟨_, ⟨γ₂, hγ₂, rfl⟩, hlt₂'⟩ := hlt₂_rw
    dsimp only at hlt₁' hlt₂'
    rw [EReal.coe_lt_coe_iff, ← hs₁_eq] at hlt₁'
    rw [EReal.coe_lt_coe_iff, ← hs₂_eq] at hlt₂'
    obtain ⟨γ, hγ_pw, hsplit⟩ := hconcat z γ₁ γ₂ hγ₁ hγ₂
    have hL_le : L ≤ (pathAction H₀ v A t₁ t₃ γ : EReal) := by
      dsimp only [L]; rw [intervalPiecewiseTwoPointAction]; exact sInf_le ⟨γ, hγ_pw, rfl⟩
    have hsum_le : (pathAction H₀ v A t₁ t₃ γ : EReal) ≤ (r : EReal) := by
      rw [EReal.coe_le_coe_iff, hsplit]; linarith [hr_eq]
    exact not_lt_of_ge (hL_le.trans hsum_le) hr_lt
  · refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    dsimp only
    rcases hγ with ⟨_, hcont, hy₀, hy, K, τ, hτ0, hτL, hτm, hp⟩
    have hγ_L : IsPiecewiseAdmissiblePathOn v A t₁ t₂ y₀ (γ t₂) γ := by
      refine ⟨ht₁₂, hcont.mono (Set.Icc_subset_Icc_right ht₂₃), hy₀, rfl,
        K, fun i ↦ min (τ i) t₂, by simp [hτ0, ht₁₂], by simp [hτL, ht₂₃],
        fun i j hij ↦ min_le_min (hτm hij) le_rfl, fun k hk ↦ ?_⟩
      have hlt_t₂ : τ k.castSucc < t₂ := by
        by_contra hle
        have h1 : min (τ k.castSucc) t₂ = t₂ := min_eq_right (not_lt.mp hle)
        have h2 : min (τ k.succ) t₂ = t₂ := min_eq_right ((not_lt.mp hle).trans
          (hτm (Fin.castSucc_le_succ k)))
        linarith
      have hleft : min (τ k.castSucc) t₂ = τ k.castSucc := min_eq_left hlt_t₂.le
      have hlt : τ k.castSucc < τ k.succ := by
        calc τ k.castSucc = min (τ k.castSucc) t₂ := hleft.symm
          _ < min (τ k.succ) t₂ := hk
          _ ≤ τ k.succ := min_le_left _ _
      have hsub : Icc (min (τ k.castSucc) t₂) (min (τ k.succ) t₂) ⊆
          Icc (τ k.castSucc) (τ k.succ) := by
        intro s hs; rw [hleft] at hs; exact ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
      have hsub_o : Ioo (min (τ k.castSucc) t₂) (min (τ k.succ) t₂) ⊆
          Ioo (τ k.castSucc) (τ k.succ) := by
        intro s hs; rw [hleft] at hs; exact ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      exact ⟨(hp k hlt).1.mono hsub, fun s hs ↦ (hp k hlt).2 s (hsub_o hs)⟩
    have hγ_R : IsPiecewiseAdmissiblePathOn v A t₂ t₃ (γ t₂) y γ := by
      refine ⟨ht₂₃, hcont.mono (Set.Icc_subset_Icc_left ht₁₂), rfl, hy,
        K, fun i ↦ max (τ i) t₂, by simp [hτ0, ht₁₂], by simp [hτL, ht₂₃],
        fun i j hij ↦ max_le_max (hτm hij) le_rfl, fun k hk ↦ ?_⟩
      have ht₂_lt : t₂ < τ k.succ := by
        by_contra hle
        have h1 : max (τ k.succ) t₂ = t₂ := max_eq_right (not_lt.mp hle)
        have h2 : max (τ k.castSucc) t₂ = t₂ := max_eq_right ((hτm
          (Fin.castSucc_le_succ k)).trans (not_lt.mp hle))
        linarith
      have hright : max (τ k.succ) t₂ = τ k.succ := max_eq_left ht₂_lt.le
      have hlt : τ k.castSucc < τ k.succ := by
        calc τ k.castSucc ≤ max (τ k.castSucc) t₂ := le_max_left _ _
          _ < max (τ k.succ) t₂ := hk
          _ = τ k.succ := hright
      have hsub : Icc (max (τ k.castSucc) t₂) (max (τ k.succ) t₂) ⊆
          Icc (τ k.castSucc) (τ k.succ) := by
        intro s hs; rw [hright] at hs; exact ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩
      have hsub_o : Ioo (max (τ k.castSucc) t₂) (max (τ k.succ) t₂) ⊆
          Ioo (τ k.castSucc) (τ k.succ) := by
        intro s hs; rw [hright] at hs; exact ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
      exact ⟨(hp k hlt).1.mono hsub, fun s hs ↦ (hp k hlt).2 s (hsub_o hs)⟩
    have hiL := intervalIntegrable_piecewise hH₀ hv hAinv hγ_L
    have hiR := intervalIntegrable_piecewise hH₀ hv hAinv hγ_R
    have hadd : pathAction H₀ v A t₁ t₃ γ =
        pathAction H₀ v A t₁ t₂ γ + pathAction H₀ v A t₂ t₃ γ := by
      rw [pathAction_def, pathAction_def, pathAction_def]
      exact (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    calc ⨅ z : EuclideanSpace ℝ ι,
          (intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ z +
            intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ z y)
        ≤ intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ (γ t₂) +
            intervalPiecewiseTwoPointAction H₀ v A t₂ t₃ (γ t₂) y := iInf_le _ (γ t₂)
      _ ≤ (pathAction H₀ v A t₁ t₂ γ : EReal) + (pathAction H₀ v A t₂ t₃ γ : EReal) :=
          add_le_add (sInf_le ⟨γ, hγ_L, rfl⟩) (sInf_le ⟨γ, hγ_R, rfl⟩)
      _ = (pathAction H₀ v A t₁ t₃ γ : EReal) := by rw [← EReal.coe_add, hadd]

/-- When `A(s, z)` is uniformly positive-definite, every piecewise `C¹` path can be smoothed via
Steklov averaging with fixed endpoints, so `intervalTwoPointAction =
intervalPiecewiseTwoPointAction` and hence `twoPointAction = piecewiseTwoPointAction`. -/
theorem twoPointAction_eq_piecewiseTwoPointAction_of_posDef
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hA : Continuous (Function.uncurry A)) (hApd : ∀ s z, (A s z).PosDef)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (y₀ y : EuclideanSpace ℝ ι) :
    intervalTwoPointAction H₀ v A t₁ t₂ y₀ y =
      intervalPiecewiseTwoPointAction H₀ v A t₁ t₂ y₀ y := by
  refine le_antisymm ?_ ?_
  · rw [intervalPiecewiseTwoPointAction]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    dsimp only
    by_cases heq : t₁ = t₂
    · subst heq
      rcases hγ with ⟨_, _, hy₀, hy, _⟩
      have hy_eq : y₀ = y := hy₀.symm.trans hy
      subst hy_eq
      rw [show pathAction H₀ v A t₁ t₁ γ = 0 from
        (by simp [pathAction_def, intervalIntegral.integral_same])]
      let γc : ℝ → EuclideanSpace ℝ ι := fun s ↦ y₀ + (s - t₁) • v t₁ y₀
      have hγc_cd : ContDiff ℝ 1 γc :=
        contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
      have hγc_deriv : deriv γc t₁ = v t₁ y₀ :=
        ((((hasDerivAt_id t₁).sub_const t₁).smul_const (v t₁ y₀)).const_add y₀).congr_deriv
          (one_smul _ _) |>.deriv
      have hγc_adm : IsAdmissiblePathOn v A t₁ t₁ y₀ y₀ γc := by
        rw [isAdmissiblePathOn_iff]
        refine ⟨hγc_cd.contDiffOn, by simp [γc], by simp [γc], fun s hs ↦ ?_⟩
        have hs1 : s = t₁ := le_antisymm hs.2 hs.1
        subst hs1; simp [γc, hγc_deriv]
      rw [intervalTwoPointAction_def]
      exact sInf_le ⟨γc, hγc_adm, by simp [pathAction_def, intervalIntegral.integral_same]⟩
    have hlt : t₁ < t₂ := lt_of_le_of_ne ht heq
    rcases hγ with ⟨_, hcont, hy₀, hy, K, τ, hτ0, hτL, hτm, hp⟩
    let u : ℝ → EuclideanSpace ℝ ι := fun s ↦
      if s ∈ Set.range τ then 0 else if s ∈ Ioo t₁ t₂ then deriv γ s else 0
    have hpiece_bound : ∀ k : Fin (K + 1), ∃ M : ℝ, 0 ≤ M ∧
        ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ), ‖deriv γ s‖ ≤ M := fun k ↦ by
      by_cases hlk : τ k.castSucc < τ k.succ
      · have hcd := (hp k hlk).1
        have hdc : ContinuousOn (fun s ↦ fderivWithin ℝ γ (Icc (τ k.castSucc) (τ k.succ)) s 1)
            (Icc (τ k.castSucc) (τ k.succ)) :=
          (hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc hlk) le_rfl).clm_apply continuousOn_const
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
        refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
        have hnhds : Icc (τ k.castSucc) (τ k.succ) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hdeq : deriv γ s = fderivWithin ℝ γ (Icc (τ k.castSucc) (τ k.succ)) s 1 := by
          rw [deriv, fderivWithin_of_mem_nhds hnhds]
        rw [hdeq]
        exact (hM s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)
      · refine ⟨0, le_rfl, fun s hs ↦ False.elim (hlk (hs.1.trans hs.2))⟩
    choose Mf hMf_nn hMf_bd using hpiece_bound
    let M : ℝ := ∑ k : Fin (K + 1), Mf k
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hMf_nn k
    have hs_piece : ∀ s ∈ Ioo t₁ t₂, s ∉ Set.range τ →
        ∃ k : Fin (K + 1), s ∈ Ioo (τ k.castSucc) (τ k.succ) := fun s hs hnr ↦ by
      let S : Finset (Fin (K + 2)) := Finset.univ.filter fun i ↦ τ i < s
      have h0S : (0 : Fin (K + 2)) ∈ S := by simp [S, hτ0, hs.1]
      let m : Fin (K + 2) := S.max' ⟨0, h0S⟩
      have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hm_lt : τ m < s := (Finset.mem_filter.mp hmS).2
      have hm_ne_last : m ≠ Fin.last (K + 1) := by
        intro h; rw [h, hτL] at hm_lt; linarith [hs.2]
      have hm_val : (m : ℕ) < K + 1 :=
        Nat.lt_of_le_of_ne (Fin.is_le m) fun h ↦ hm_ne_last (Fin.ext h)
      let k : Fin (K + 1) := ⟨m, hm_val⟩
      refine ⟨k, hm_lt, ?_⟩
      have hk_gt : ¬ τ k.succ < s := by
        intro hlt2
        have hle := Finset.le_max' S k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩)
        exact absurd hle (not_le.mpr (Fin.lt_def.mpr (by simp [k, m])))
      exact lt_of_le_of_ne (not_lt.mp hk_gt) fun heqs ↦ hnr ⟨k.succ, heqs.symm⟩
    have hu_bd : ∀ s, ‖u s‖ ≤ M := fun s ↦ by
      dsimp only [u]
      split_ifs with h1 h2
      · simpa using hM_nn
      · obtain ⟨k, hk⟩ := hs_piece s h2 h1
        exact (hMf_bd k s hk).trans (Finset.single_le_sum (fun j _ ↦ hMf_nn j) (Finset.mem_univ k))
      · simpa using hM_nn
    have hu_cont_ae : ∀ s ∈ Ioo t₁ t₂, s ∉ Set.range τ → ContinuousAt u s := fun s hs hnr ↦ by
      obtain ⟨k, hk⟩ := hs_piece s hs hnr
      have hopen_k : IsOpen (Ioo (τ k.castSucc) (τ k.succ) \ Set.range τ) :=
        isOpen_Ioo.sdiff (Set.finite_range τ).isClosed
      have hs_mem : s ∈ Ioo (τ k.castSucc) (τ k.succ) \ Set.range τ := ⟨hk, hnr⟩
      have hcd : ContDiffOn ℝ 1 γ (Icc (τ k.castSucc) (τ k.succ)) :=
        (hp k (hk.1.trans hk.2)).1
      have hdc : ContinuousAt (fun r ↦ fderivWithin ℝ γ (Icc (τ k.castSucc) (τ k.succ)) r 1) s :=
        ((hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc (hk.1.trans hk.2)) le_rfl).clm_apply
          continuousOn_const).continuousAt (Icc_mem_nhds hk.1 hk.2)
      refine hdc.congr ?_
      filter_upwards [hopen_k.mem_nhds hs_mem] with r hr
      have hr12 : r ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_lt (hτ0 ▸ hτm (Fin.zero_le _)) hr.1.1,
          lt_of_lt_of_le hr.1.2 (hτL ▸ hτm (Fin.le_last _))⟩
      have heq_r : u r = deriv γ r := by
        dsimp only [u]; rw [ite_eq_right hr.2, ite_eq_left hr12]
      rw [heq_r, deriv, fderivWithin_of_mem_nhds (Icc_mem_nhds hr.1.1 hr.1.2)]
    have hU_open : IsOpen (Ioo t₁ t₂ \ Set.range τ) :=
      isOpen_Ioo.sdiff (Set.finite_range τ).isClosed
    have hu_eq_ind : u = (Ioo t₁ t₂ \ Set.range τ).indicator u := funext fun s ↦ by
      by_cases h : s ∈ Ioo t₁ t₂ \ Set.range τ
      · simp [h]
      · simp only [Set.indicator_of_notMem h]
        dsimp only [u]
        split_ifs with hr h12
        · rfl
        · exact absurd ⟨h12, hr⟩ h
        · rfl
    have hu_meas : AEStronglyMeasurable u volume := by
      rw [hu_eq_ind, aestronglyMeasurable_indicator_iff hU_open.measurableSet]
      exact ContinuousOn.aestronglyMeasurable
        (fun s hs ↦ (hu_cont_ae s hs.1 hs.2).continuousWithinAt) hU_open.measurableSet
    have hint_u : ∀ a b, IntervalIntegrable u volume a b := fun a b ↦
      (intervalIntegrable_const (c := M)).mono_fun hu_meas.restrict
        (.of_forall fun s ↦ by simpa [Real.norm_of_nonneg hM_nn] using hu_bd s)
    have hftc_end : ∀ s ∈ Icc t₁ t₂, γ s = y₀ + ∫ r in t₁..s, u r := fun s hs ↦ by
      let τ' : Fin (K + 2) → ℝ := fun i ↦ min (τ i) s
      have hτ'_mono : Monotone τ' := fun i j hij ↦ min_le_min (hτm hij) le_rfl
      have hind : ∀ m : ℕ, (hm : m ≤ K + 1) →
          ∫ r in t₁..(τ' ⟨m, Nat.lt_succ_of_le hm⟩), u r =
            γ (τ' ⟨m, Nat.lt_succ_of_le hm⟩) - y₀ := by
        intro m; induction m with
        | zero =>
          intro _
          have h0 : τ' ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = t₁ := by
            simp [τ', hτ0, hs.1]
          rw [h0, intervalIntegral.integral_same, hy₀, sub_self]
        | succ n ih =>
          intro hn
          have hn' : n ≤ K + 1 := Nat.le_of_succ_le hn
          let kn : Fin (K + 1) := ⟨n, hn⟩
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hint_u t₁ (τ' kn.castSucc)) (hint_u (τ' kn.castSucc) (τ' kn.succ))
          have hseg : ∫ r in (τ' kn.castSucc)..(τ' kn.succ), u r =
              γ (τ' kn.succ) - γ (τ' kn.castSucc) := by
            by_cases hlt' : τ' kn.castSucc < τ' kn.succ
            · have hlt_s : τ kn.castSucc < s := by
                by_contra hle
                have h1 : τ' kn.castSucc = s := min_eq_right (not_lt.mp hle)
                have h2 : τ' kn.succ = s := min_eq_right ((not_lt.mp hle).trans
                  (hτm (Fin.castSucc_le_succ kn)))
                linarith
              have hleft' : τ' kn.castSucc = τ kn.castSucc := min_eq_left hlt_s.le
              have hlt_orig : τ kn.castSucc < τ kn.succ := by
                calc τ kn.castSucc = τ' kn.castSucc := hleft'.symm
                  _ < τ' kn.succ := hlt'
                  _ ≤ τ kn.succ := min_le_left _ _
              have hsub : Icc (τ' kn.castSucc) (τ' kn.succ) ⊆ Icc (τ kn.castSucc) (τ kn.succ) :=
                fun r hr ↦ by rw [hleft'] at hr; exact ⟨hr.1, le_trans hr.2 (min_le_left _ _)⟩
              have hcd : ContDiffOn ℝ 1 γ (Icc (τ' kn.castSucc) (τ' kn.succ)) :=
                (hp kn hlt_orig).1.mono hsub
              let dk : ℝ → EuclideanSpace ℝ ι :=
                fun r ↦ fderivWithin ℝ γ (Icc (τ' kn.castSucc) (τ' kn.succ)) r 1
              have hdk_cont : ContinuousOn dk (Icc (τ' kn.castSucc) (τ' kn.succ)) :=
                (hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt') le_rfl).clm_apply
                  continuousOn_const
              have hdk_deriv : ∀ r ∈ Ioo (τ' kn.castSucc) (τ' kn.succ), HasDerivAt γ (dk r) r :=
                fun r hr ↦ by
                have hnhds := Icc_mem_nhds hr.1 hr.2
                have hda := ((hcd r ⟨hr.1.le, hr.2.le⟩).differentiableWithinAt
                  one_ne_zero).differentiableAt hnhds
                have hdeq : dk r = deriv γ r := by
                  dsimp only [dk]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
                exact hdeq ▸ hda.hasDerivAt
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt'.le
                hcd.continuousOn hdk_deriv (hdk_cont.intervalIntegrable_of_Icc hlt'.le)
              have hae : ∫ r in (τ' kn.castSucc)..(τ' kn.succ), u r =
                  ∫ r in (τ' kn.castSucc)..(τ' kn.succ), dk r := by
                refine intervalIntegral.integral_congr_ae ?_
                rw [uIoc_of_le hlt'.le]
                have hnull : (insert (τ' kn.succ) (Set.range τ))ᶜ ∈ ae volume := by
                  rw [mem_ae_iff, compl_compl]
                  exact ((Set.finite_range τ).insert (τ' kn.succ)).measure_zero _
                filter_upwards [hnull] with r hne hr
                have hr_ioo : r ∈ Ioo (τ' kn.castSucc) (τ' kn.succ) :=
                  ⟨hr.1, lt_of_le_of_ne hr.2 fun heq ↦ hne (heq ▸ Set.mem_insert _ _)⟩
                have hr_t : r ∈ Ioo t₁ t₂ :=
                  ⟨lt_of_le_of_lt (le_min (hτ0 ▸ hτm (Fin.zero_le _)) hs.1) hr_ioo.1,
                    lt_of_lt_of_le hr_ioo.2 (le_trans (min_le_right _ _) hs.2)⟩
                have hr_nr : r ∉ Set.range τ := fun h ↦ hne (Set.mem_insert_of_mem _ h)
                have hnhds := Icc_mem_nhds hr_ioo.1 hr_ioo.2
                have hu_r : u r = deriv γ r := by
                  dsimp only [u]; rw [ite_eq_right hr_nr, ite_eq_left hr_t]
                have hdeq : dk r = deriv γ r := by
                  dsimp only [dk]; rw [deriv, fderivWithin_of_mem_nhds hnhds]
                rw [hu_r, hdeq]
              rw [hae, hftc]
            · have heq' : τ' kn.castSucc = τ' kn.succ :=
                le_antisymm (hτ'_mono (Fin.castSucc_le_succ kn)) (not_lt.mp hlt')
              rw [heq', intervalIntegral.integral_same, sub_self]
          have hih : ∫ r in t₁..(τ' kn.castSucc), u r = γ (τ' kn.castSucc) - y₀ := ih hn'
          change (∫ r in t₁..(τ' kn.succ), u r) = γ (τ' kn.succ) - y₀
          rw [← hadd, hih, hseg]; abel
      have hlast : τ' ⟨K + 1, Nat.lt_succ_of_le le_rfl⟩ = s := by
        have hfl : (⟨K + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 2)) = Fin.last (K + 1) := rfl
        rw [hfl]; simp [τ', hτL, hs.2]
      have hres := hind (K + 1) le_rfl
      rw [hlast] at hres
      rw [hres]; abel
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
    let uSeq : ℕ → ℝ → EuclideanSpace ℝ ι := fun n s ↦
      (2 * δ n)⁻¹ • ∫ r in (s - δ n)..(s + δ n), u r
    have huSeq_cont : ∀ n, Continuous (uSeq n) := fun n ↦ by
      let P : ℝ → EuclideanSpace ℝ ι := fun x ↦ ∫ r in (0 : ℝ)..x, u r
      have hP : Continuous P := intervalIntegral.continuous_primitive (fun a b ↦ hint_u a b) 0
      have heq : uSeq n = fun s ↦ (2 * δ n)⁻¹ • (P (s + δ n) - P (s - δ n)) := funext fun s ↦ by
        dsimp only [uSeq, P]
        rw [intervalIntegral.integral_interval_sub_left (hint_u 0 (s + δ n))
          (hint_u 0 (s - δ n))]
      rw [heq]
      exact (continuous_const (y := (2 * δ n)⁻¹)).smul
        ((hP.comp (continuous_id.add (continuous_const (y := δ n)))).sub
          (hP.comp (continuous_id.sub (continuous_const (y := δ n)))))
    have huSeq_bd : ∀ n s, ‖uSeq n s‖ ≤ M := fun n s ↦ by
      have hle : ‖∫ r in (s - δ n)..(s + δ n), u r‖ ≤ (2 * δ n) * M := by
        have hnorm : ‖∫ r in (s - δ n)..(s + δ n), u r‖ ≤ M * |(s + δ n) - (s - δ n)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hu_bd r
        have habs : |(s + δ n) - (s - δ n)| = 2 * δ n := by
          rw [abs_of_nonneg (by linarith [hδ_pos n])]; ring
        rw [habs] at hnorm
        linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (by positivity)).le]
      calc (2 * δ n)⁻¹ * ‖∫ r in (s - δ n)..(s + δ n), u r‖
          ≤ (2 * δ n)⁻¹ * ((2 * δ n) * M) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M := by field_simp [(hδ_pos n).ne']
    have huSeq_tendsto : ∀ s ∈ Ioo t₁ t₂, s ∉ Set.range τ →
        Tendsto (fun n ↦ uSeq n s) atTop (𝓝 (u s)) := fun s hs hnr ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr, hball⟩ :=
        Metric.continuousAt_iff.mp (hu_cont_ae s hs hnr) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ ?_⟩
      have hδ_lt : δ n < r := lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
        hN
      have hconst : ∫ _ in (s - δ n)..(s + δ n), u s = (2 * δ n) • u s := by
        rw [intervalIntegral.integral_const]
        congr 1; ring
      have hdiff : uSeq n s - u s =
          (2 * δ n)⁻¹ • ∫ x in (s - δ n)..(s + δ n), (u x - u s) := by
        dsimp only [uSeq]
        rw [intervalIntegral.integral_sub (hint_u _ _) intervalIntegrable_const, hconst,
          smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hint_d : ‖∫ x in (s - δ n)..(s + δ n), (u x - u s)‖ ≤ (2 * δ n) * (ε / 2) := by
        have hnorm : ‖∫ x in (s - δ n)..(s + δ n), (u x - u s)‖ ≤
            (ε / 2) * |(s + δ n) - (s - δ n)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
          rw [uIoc_of_le (by linarith [hδ_pos n])] at hx
          have hdist : dist x s < r := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_lt]
          exact (hball hdist).le
        have habs : |(s + δ n) - (s - δ n)| = 2 * δ n := by
          rw [abs_of_nonneg (by linarith [hδ_pos n])]; ring
        rw [habs] at hnorm
        linarith
      calc (2 * δ n)⁻¹ * ‖∫ x in (s - δ n)..(s + δ n), (u x - u s)‖
          ≤ (2 * δ n)⁻¹ * ((2 * δ n) * (ε / 2)) := mul_le_mul_of_nonneg_left hint_d (by positivity)
        _ = ε / 2 := by field_simp [(hδ_pos n).ne']
        _ < ε := half_lt_self hε
    let Δ : ℕ → EuclideanSpace ℝ ι := fun n ↦ (y - y₀) - ∫ r in t₁..t₂, uSeq n r
    have hΔ_eq : ∀ n, Δ n = ∫ r in t₁..t₂, (u r - uSeq n r) := fun n ↦ by
      have hftc_full := hftc_end t₂ ⟨hlt.le, le_rfl⟩
      have hy_sub : y - y₀ = ∫ r in t₁..t₂, u r := by rw [← hy, hftc_full]; abel
      rw [show Δ n = (y - y₀) - ∫ r in t₁..t₂, uSeq n r from rfl, hy_sub,
        ← intervalIntegral.integral_sub (hint_u t₁ t₂)
          ((huSeq_cont n).intervalIntegrable t₁ t₂)]
    have hnorm_diff_tendsto : Tendsto (fun n ↦ ∫ r in t₁..t₂, ‖u r - uSeq n r‖) atTop (𝓝 0) := by
      have hm : ∀ n, AEStronglyMeasurable (fun r ↦ ‖u r - uSeq n r‖) (volume.restrict (Ι t₁ t₂)) :=
        fun n ↦ (hu_meas.sub (huSeq_cont n).aestronglyMeasurable).norm.restrict
      have hbd : ∀ n, ∀ᵐ r ∂volume, r ∈ Ι t₁ t₂ → ‖‖u r - uSeq n r‖‖ ≤ 2 * M := fun n ↦
        .of_forall fun r _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hu_bd r, huSeq_bd n r])
      have hpt : ∀ᵐ r ∂volume, r ∈ Ι t₁ t₂ → Tendsto (fun n ↦ ‖u r - uSeq n r‖) atTop (𝓝 0) := by
        rw [uIoc_of_le hlt.le]
        have hnull : (insert t₂ (Set.range τ))ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact ((Set.finite_range τ).insert t₂).measure_zero _
        filter_upwards [hnull] with r hr hmem
        have hr_ioo : r ∈ Ioo t₁ t₂ :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hr (h ▸ Set.mem_insert _ _)⟩
        have hr_nr : r ∉ Set.range τ := fun h ↦ hr (Set.mem_insert_of_mem _ h)
        have hsub : Tendsto (fun n ↦ u r - uSeq n r) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := u r)).sub (huSeq_tendsto r hr_ioo hr_nr)
        simpa using hsub.norm
      simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * M) (Eventually.of_forall hm) (Eventually.of_forall hbd)
        intervalIntegrable_const hpt
    have hΔ_bd : ∀ n, ‖(t₂ - t₁)⁻¹ • Δ n‖ ≤ 2 * M := fun n ↦ by
      rw [hΔ_eq n, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (sub_pos.mpr hlt)).le]
      have h1 : ‖∫ r in t₁..t₂, (u r - uSeq n r)‖ ≤ (2 * M) * |t₂ - t₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦
          (norm_sub_le _ _).trans (by linarith [hu_bd r, huSeq_bd n r])
      rw [abs_of_nonneg (sub_pos.mpr hlt).le] at h1
      calc (t₂ - t₁)⁻¹ * ‖∫ r in t₁..t₂, (u r - uSeq n r)‖
          ≤ (t₂ - t₁)⁻¹ * ((2 * M) * (t₂ - t₁)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * M := by field_simp [(sub_pos.mpr hlt).ne']
    have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_diff_tendsto
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_)
      rw [hΔ_eq n]
      exact intervalIntegral.norm_integral_le_integral_norm hlt.le
    let wSeq : ℕ → ℝ → EuclideanSpace ℝ ι := fun n s ↦ uSeq n s + (t₂ - t₁)⁻¹ • Δ n
    have hw_cont : ∀ n, Continuous (wSeq n) := fun n ↦ (huSeq_cont n).add continuous_const
    have hw_bd : ∀ n s, ‖wSeq n s‖ ≤ 3 * M := fun n s ↦
      (norm_add_le _ _).trans (by linarith [huSeq_bd n s, hΔ_bd n])
    let γSeq : ℕ → ℝ → EuclideanSpace ℝ ι := fun n s ↦ y₀ + ∫ r in t₁..s, wSeq n r
    have hγSeq_deriv : ∀ n s, HasDerivAt (γSeq n) (wSeq n s) s := fun n s ↦ by
      have hi : IntervalIntegrable (wSeq n) volume t₁ s := (hw_cont n).intervalIntegrable t₁ s
      exact (intervalIntegral.integral_hasDerivAt_right hi
        (hw_cont n).stronglyMeasurable.stronglyMeasurableAtFilter
        (hw_cont n).continuousAt).const_add y₀
    have hγSeq_adm : ∀ n, IsAdmissiblePathOn v A t₁ t₂ y₀ y (γSeq n) := fun n ↦ by
      have hcd : ContDiff ℝ 1 (γSeq n) := contDiff_one_iff_fderiv.mpr
        ⟨fun s ↦ (hγSeq_deriv n s).differentiableAt, by
          have heq : fderiv ℝ (γSeq n) =
              fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wSeq n s) := funext fun s ↦
            ((hasDerivAt_iff_hasFDerivAt.mp (hγSeq_deriv n s)).fderiv.trans (by
              ext t; simp [ContinuousLinearMap.smulRight]))
          rw [heq]
          exact ((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ ι)
            (1 : ℝ →L[ℝ] ℝ)).continuous).comp (hw_cont n)⟩
      rw [isAdmissiblePathOn_iff]
      refine ⟨hcd.contDiffOn, by simp [γSeq], ?_, fun s _ ↦ ?_⟩
      · dsimp only [γSeq]
        rw [intervalIntegral.integral_add ((huSeq_cont n).intervalIntegrable t₁ t₂)
          intervalIntegrable_const, intervalIntegral.integral_const,
          smul_smul, mul_inv_cancel₀ (sub_pos.mpr hlt).ne', one_smul]
        dsimp only [Δ]; abel
      · exact ⟨(A s (γSeq n s))⁻¹.toEuclideanLin (deriv (γSeq n) s - v s (γSeq n s)), by
          simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_nonsing_inv _ (hApd s (γSeq n s)).det_pos.ne'.isUnit]⟩
    have hγSeq_tendsto : ∀ s ∈ Icc t₁ t₂, Tendsto (fun n ↦ γSeq n s) atTop (𝓝 (γ s)) :=
      fun s hs ↦ by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have hcomb : Tendsto (fun n ↦ (∫ r in t₁..t₂, ‖u r - uSeq n r‖) + ‖Δ n‖)
          atTop (𝓝 0) := by simpa using hnorm_diff_tendsto.add hΔ_tendsto.norm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcomb ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt_eps : (∫ r in t₁..t₂, ‖u r - uSeq n r‖) + ‖Δ n‖ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (add_nonneg
          (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ norm_nonneg _) (norm_nonneg _))]
          using hN n hn
      have hdiff_s : γSeq n s - γ s =
          (∫ r in t₁..s, (uSeq n r - u r)) + (s - t₁) • ((t₂ - t₁)⁻¹ • Δ n) := by
        rw [hftc_end s hs]
        dsimp only [γSeq]
        rw [add_sub_add_left_eq_sub, intervalIntegral.integral_add
          ((huSeq_cont n).intervalIntegrable t₁ s) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_smul, add_sub_right_comm,
          ← intervalIntegral.integral_sub ((huSeq_cont n).intervalIntegrable t₁ s)
            (hint_u t₁ s)]
      have hn1 : ‖∫ r in t₁..s, (uSeq n r - u r)‖ ≤ ∫ r in t₁..t₂, ‖u r - uSeq n r‖ := by
        have hle1 : ‖∫ r in t₁..s, (uSeq n r - u r)‖ ≤ ∫ r in t₁..s, ‖u r - uSeq n r‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans_eq ?_
          refine intervalIntegral.integral_congr_ae (.of_forall fun r _ ↦ norm_sub_rev _ _)
        have hint_norm : IntervalIntegrable (fun r ↦ ‖u r - uSeq n r‖) volume t₁ t₂ :=
          (intervalIntegrable_const (c := 2 * M)).mono_fun
            (hu_meas.sub (huSeq_cont n).aestronglyMeasurable).norm.restrict
            (.of_forall fun r ↦ by
              dsimp only
              rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
              exact (norm_sub_le _ _).trans (by linarith [hu_bd r, huSeq_bd n r]))
        refine hle1.trans (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (.of_forall fun r ↦ norm_nonneg _) hint_norm)
      have hn2 : ‖(s - t₁) • ((t₂ - t₁)⁻¹ • Δ n)‖ ≤ ‖Δ n‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.1),
          Real.norm_of_nonneg (inv_pos.mpr (sub_pos.mpr hlt)).le]
        have hr1 : (s - t₁) * (t₂ - t₁)⁻¹ ≤ 1 := by
          calc (s - t₁) * (t₂ - t₁)⁻¹
              ≤ (t₂ - t₁) * (t₂ - t₁)⁻¹ :=
                mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 _)
                  (inv_nonneg.mpr (sub_pos.mpr hlt).le)
            _ = 1 := mul_inv_cancel₀ (sub_pos.mpr hlt).ne'
        calc (s - t₁) * ((t₂ - t₁)⁻¹ * ‖Δ n‖) = ((s - t₁) * (t₂ - t₁)⁻¹) * ‖Δ n‖ := by ring
          _ ≤ 1 * ‖Δ n‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
          _ = ‖Δ n‖ := one_mul _
      rw [dist_eq_norm, hdiff_s]
      exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hlt_eps
    have hAinv_cont := continuous_hermitianPseudoInverse_of_posDef hA hApd
    have hvc_cont := velocityConstraintDensity_continuous hH₀ hv hAinv_cont
    let R_y : ℝ := ‖y₀‖ + (t₂ - t₁) * (3 * M)
    have hγSeq_bd : ∀ n, ∀ r ∈ Icc t₁ t₂, ‖γSeq n r‖ ≤ R_y := fun n r hr ↦ by
      dsimp only [γSeq, R_y]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have h1 : ‖∫ x in t₁..r, wSeq n x‖ ≤ (3 * M) * |r - t₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ hw_bd n x
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at h1
      calc ‖∫ x in t₁..r, wSeq n x‖ ≤ (3 * M) * (r - t₁) := h1
        _ = (r - t₁) * (3 * M) := by ring
        _ ≤ (t₂ - t₁) * (3 * M) := mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 _)
            (by linarith [hM_nn])
    obtain ⟨B_vc, hB_vc⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 R_y) |>.prod
      (isCompact_closedBall 0 (3 * M))).exists_bound_of_continuousOn hvc_cont.continuousOn
    have hact_tendsto : Tendsto (fun n ↦ pathAction H₀ v A t₁ t₂ (γSeq n)) atTop
        (𝓝 (pathAction H₀ v A t₁ t₂ γ)) := by
      have hm : ∀ n, AEStronglyMeasurable
          (fun s ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (deriv (γSeq n) s))
          (volume.restrict (Ι t₁ t₂)) := fun n ↦ by
        have heq_f : (fun s ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (deriv (γSeq n) s)) =
            fun s ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (wSeq n s) :=
          funext fun s ↦ by rw [(hγSeq_deriv n s).deriv]
        rw [heq_f]
        have hγ_cont : Continuous (γSeq n) :=
          continuous_iff_continuousAt.mpr fun s ↦ (hγSeq_deriv n s).continuousAt
        exact (hvc_cont.comp ((continuous_id.prodMk hγ_cont).prodMk
          (hw_cont n))).aestronglyMeasurable.restrict
      have hbd : ∀ n, ∀ᵐ s ∂volume, s ∈ Ι t₁ t₂ →
          ‖velocityConstraintDensity H₀ v A s (γSeq n s) (deriv (γSeq n) s)‖ ≤ B_vc := fun n ↦ by
        rw [uIoc_of_le hlt.le]
        filter_upwards with s hs
        rw [(hγSeq_deriv n s).deriv]
        exact hB_vc ((s, γSeq n s), wSeq n s)
          ⟨⟨⟨hs.1.le, hs.2⟩, mem_closedBall_zero_iff.mpr (hγSeq_bd n s ⟨hs.1.le, hs.2⟩)⟩,
            mem_closedBall_zero_iff.mpr (hw_bd n s)⟩
      have hpt : ∀ᵐ s ∂volume, s ∈ Ι t₁ t₂ →
          Tendsto (fun n ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (deriv (γSeq n) s))
            atTop (𝓝 (velocityConstraintDensity H₀ v A s (γ s) (deriv γ s))) := by
        rw [uIoc_of_le hlt.le]
        have hnull : (insert t₂ (Set.range τ))ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact ((Set.finite_range τ).insert t₂).measure_zero _
        filter_upwards [hnull] with s hs hmem
        have hs_ioo : s ∈ Ioo t₁ t₂ :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hs (h ▸ Set.mem_insert _ _)⟩
        have hs_nr : s ∉ Set.range τ := fun h ↦ hs (Set.mem_insert_of_mem _ h)
        have hu_eq : u s = deriv γ s := by
          dsimp only [u]; rw [ite_eq_right hs_nr, ite_eq_left hs_ioo]
        have hw_lim : Tendsto (fun n ↦ wSeq n s) atTop (𝓝 (deriv γ s)) := by
          simpa [wSeq, hu_eq] using
            (huSeq_tendsto s hs_ioo hs_nr).add ((tendsto_const_nhds (x := (t₂ - t₁)⁻¹)).smul
              hΔ_tendsto)
        have hcongr : (fun n ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (deriv (γSeq n) s)) =
            fun n ↦ velocityConstraintDensity H₀ v A s (γSeq n s) (wSeq n s) := funext fun n ↦ by
          rw [(hγSeq_deriv n s).deriv]
        rw [hcongr]
        exact (hvc_cont.tendsto ((s, γ s), deriv γ s)).comp (by
          simpa only [← nhds_prod_eq] using
            ((tendsto_const_nhds (x := s)).prodMk (hγSeq_tendsto s ⟨hmem.1.le, hmem.2⟩)).prodMk
              hw_lim)
      simp_rw [pathAction_def]
      exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_vc)
        (Eventually.of_forall hm) (Eventually.of_forall hbd) intervalIntegrable_const hpt
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        intervalTwoPointAction H₀ v A t₁ t₂ y₀ y ≤
          ((pathAction H₀ v A t₁ t₂ γ + ε : ℝ) : EReal) := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hact_tendsto ε hε
      have hlt_e : pathAction H₀ v A t₁ t₂ (γSeq N) < pathAction H₀ v A t₁ t₂ γ + ε := by
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)).2]
      have hsInf : intervalTwoPointAction H₀ v A t₁ t₂ y₀ y ≤
          (pathAction H₀ v A t₁ t₂ (γSeq N) : EReal) := by
        rw [intervalTwoPointAction_def]; exact sInf_le ⟨γSeq N, hγSeq_adm N, rfl⟩
      exact hsInf.trans (EReal.coe_le_coe_iff.mpr hlt_e.le)
    by_contra hlt_act
    have hlt_act' : (pathAction H₀ v A t₁ t₂ γ : EReal) <
        intervalTwoPointAction H₀ v A t₁ t₂ y₀ y := not_le.mp hlt_act
    by_cases htop : intervalTwoPointAction H₀ v A t₁ t₂ y₀ y = ⊤
    · have h1 := hbound_eps 1 one_pos
      rw [htop] at h1
      exact not_lt_of_ge h1 (EReal.coe_lt_top _)
    · have hnb : intervalTwoPointAction H₀ v A t₁ t₂ y₀ y ≠ ⊥ := fun hb ↦ by
        rw [hb] at hlt_act'; exact not_lt_of_ge bot_le hlt_act'
      have heq_r : ((intervalTwoPointAction H₀ v A t₁ t₂ y₀ y).toReal : EReal) =
          intervalTwoPointAction H₀ v A t₁ t₂ y₀ y := EReal.coe_toReal htop hnb
      have hreal_lt : pathAction H₀ v A t₁ t₂ γ <
          (intervalTwoPointAction H₀ v A t₁ t₂ y₀ y).toReal := by
        rwa [← heq_r, EReal.coe_lt_coe_iff] at hlt_act'
      set δ₀ := ((intervalTwoPointAction H₀ v A t₁ t₂ y₀ y).toReal -
        pathAction H₀ v A t₁ t₂ γ) / 2
      have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
      have hbd' := hbound_eps δ₀ hδ₀_pos
      rw [← heq_r, EReal.coe_le_coe_iff] at hbd'
      dsimp [δ₀] at hbd'; linarith
  · rw [intervalTwoPointAction_def, intervalPiecewiseTwoPointAction]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact sInf_le ⟨γ, isPiecewiseAdmissiblePathOn_of_admissible ht hγ, rfl⟩

/-- Uniform lower bound on `intervalTwoPointAction` when `H₀ ≤ B_H` and `A.PosSemidef`. -/
theorem twoPointAction_ge_of_upper_bound
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hH₀ : Continuous (Function.uncurry H₀)) (hv : Continuous (Function.uncurry v))
    (hAinv : Continuous (Function.uncurry fun s z ↦ (A s z).hermitianPseudoInverse))
    (hA_psd : ∀ s z, (A s z).PosSemidef) {B_H : ℝ} (hH₀_ub : ∀ s z, H₀ s z ≤ B_H)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (y₀ y : EuclideanSpace ℝ ι) :
    ((-(t₂ - t₁) * max B_H 0 : ℝ) : EReal) ≤ intervalTwoPointAction H₀ v A t₁ t₂ y₀ y := by
  rw [intervalTwoPointAction_def]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only
  rw [Set.mem_ofPred_eq, isAdmissiblePathOn_iff] at hγ
  rw [EReal.coe_le_coe_iff, pathAction_def]
  have hint := intervalIntegrable_velocityConstraintDensity_of_contDiffOn hH₀ hv hAinv hγ.1
  have hlow : ∫ _ in t₁..t₂, (-max B_H 0) ≤
      ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := by
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const hint fun s _ ↦ ?_
    rw [velocityConstraintDensity_apply]
    have hnn := posSemidef_toEuclideanLin_nonneg (Matrix.posSemidef_hermitianPseudoInverse
      (hA_psd s (γ s))) (deriv γ s - v s (γ s))
    linarith [hH₀_ub s (γ s), le_max_left B_H 0]
  have hconst : ∫ _ in t₁..t₂, (-max B_H 0) = -(t₂ - t₁) * max B_H 0 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact hconst ▸ hlow

end DynamicProgramming

end Papers.arxiv_2609_19679
end


