module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.DissipationPotential
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Differentiability of the Integral Dissipation Potential

Formalization of the differentiability hypothesis in Section 2.2 (`L228`, `L240-260`) of
arXiv:2610.07236v1 under standard Lean axioms:
- Pointwise Fréchet differentiability of $A \mapsto j(\alpha(A), \beta(A))$ on
  $\mathbb{R}^{2\times 2}$, including along the singular locus $\beta(A) = 0$ when
  $\partial_\beta j(\alpha(A), 0) = 0$ (`hasFDerivAt_localPotential`).
- Continuity of `potentialStress j` on $\mathbb{R}^{2\times 2}$ when $j \in C^1$ and
  $\partial_\beta j(\alpha, 0) = 0$ (`continuous_potentialStress`).
- Fréchet differentiability of the integral dissipation potential
  $\mathcal{J}(\mathbf{u}) = \int_\Omega j(\alpha(\mathbf{u}), \beta(\mathbf{u}))\,\mathrm{d}x$
  on `TauCeti.PDE.SobolevH1Vec Ω` under linear gradient growth
  (`hasFDerivAt_dissipationPotential`).

## Main declarations

- `Papers.arxiv_2610_07236.hasFDerivAt_localPotential`: pointwise Fréchet derivative of
  $A \mapsto j(\alpha(A), \beta(A))$.
- `Papers.arxiv_2610_07236.continuous_potentialStress`: global continuity of `potentialStress j`.
- `Papers.arxiv_2610_07236.dissipationPotentialDeriv`,
  `Papers.arxiv_2610_07236.hasFDerivAt_dissipationPotential`: Fréchet differentiability of
  $\mathcal{J}$ on `TauCeti.PDE.SobolevH1Vec Ω`.

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`): `L228` and
  `eq:first_variation_energy` (`L242-247`).

## Formalization notes

- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μΩ" => fun Ω : Opens R2 ↦ volume.restrict (Ω : Set R2)
local notation "H1V" => fun Ω : Opens R2 ↦ TauCeti.PDE.SobolevH1Vec Ω

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const b)).congr_deriv (by simp)

private abbrev Mat2L2 := PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦ ℝ))

private def matToL2 (A : M2) : Mat2L2 := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun k ↦ A i k

private lemma inner_matToL2 (A B : M2) : ⟪matToL2 A, matToL2 B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [matToL2]; ring

private lemma norm_matToL2 (A : M2) : ‖matToL2 A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToL2])

private lemma cont_to_matL2 : Continuous (fun f : Fin 2 → Fin 2 → ℝ ↦ matToL2 (Matrix.of f)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ (continuous_apply k).comp (continuous_apply i)))

private lemma aestronglyMeasurable_strainMatAt {Ω : Opens R2} (u : H1V Ω) :
    AEStronglyMeasurable (strainMatAt u) (μΩ Ω) := by
  rw [show strainMatAt u = fun x ↦ Matrix.of fun i k ↦ TauCeti.PDE.sobolevSymmStrainL u i k x from
    funext fun x ↦ strainMatAt_def u x]
  exact (continuous_matrix fun i k ↦ ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr (cont_to_matL2.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun k ↦
        (Lp.aestronglyMeasurable (TauCeti.PDE.sobolevSymmStrainL u i k)).aemeasurable)))

private lemma continuous_alphaInv : Continuous alphaInv := by
  rw [show alphaInv = fun A : M2 ↦ A 0 0 + A 1 1 by ext A; rw [alphaInv_def, trace_fin_two]]
  exact (continuous_id.matrix_elem 0 0).add (continuous_id.matrix_elem 1 1)

private lemma continuous_deviatoric2 : Continuous (deviatoric : M2 → M2) := by
  refine continuous_matrix fun i k ↦ ?_
  rw [show (fun A : M2 ↦ deviatoric A i k) = fun A ↦ A i k - (1 / 2 : ℝ) * (A 0 0 + A 1 1) *
      (1 : M2) i k by ext A; rw [deviatoric_apply, trace_fin_two]; norm_num]
  exact (continuous_id.matrix_elem i k).sub ((continuous_const.mul
    ((continuous_id.matrix_elem 0 0).add (continuous_id.matrix_elem 1 1))).mul continuous_const)

private lemma continuous_betaInv : Continuous betaInv := by
  rw [show betaInv = fun A : M2 ↦ Real.sqrt (1 / 2) * ‖deviatoric A‖ by
    ext A; rw [betaInv_def, matHalfFrobNorm_eq_inv_sqrt_two_mul]]
  exact continuous_const.mul (continuous_norm.comp continuous_deviatoric2)

private lemma alphaInv_sq_le (A : M2) : alphaInv A ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
  rw [alphaInv_def, trace_fin_two, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]; nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1),
    sq_nonneg (A 1 0)]

private lemma betaInv_sq_le (A : M2) : betaInv A ^ 2 ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
  rw [betaInv_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, deviatoric_apply, trace_fin_two]; norm_num
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

private lemma norm_sobolevSymmStrainL_le_norm {Ω : Opens R2} (v : H1V Ω) :
    ‖TauCeti.PDE.sobolevSymmStrainL v‖ ≤ ‖v‖ := by
  have hsq := TauCeti.PDE.norm_sobolevH1Vec_sq_eq v
  refine (TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL v).trans ?_
  nlinarith [norm_nonneg v, norm_nonneg (TauCeti.PDE.sobolevGradL v),
    sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL v‖]

/-- Pointwise Fréchet derivative of $A \mapsto j(\alpha(A), \beta(A))$, including at $\beta = 0$
when $\partial_\beta j(\alpha(A), 0) = 0$. -/
theorem hasFDerivAt_localPotential {j : ℝ × ℝ → ℝ} {A : M2}
    (hd : DifferentiableAt ℝ j (alphaInv A, betaInv A))
    (hβ0 : betaInv A = 0 → partialBeta j (alphaInv A, 0) = 0) :
    HasFDerivAt (fun B : M2 ↦ j (alphaInv B, betaInv B))
      (Matrix.frobeniusInnerCLM (potentialStress j A)) A := by
  by_cases hβ : betaInv A = 0
  · have hd0 : DifferentiableAt ℝ j (alphaInv A, 0) := by simpa [hβ] using hd
    have hdevA : deviatoric A = 0 := betaInv_eq_zero_iff.mp hβ
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd0.hasFDerivAt).bound (half_pos hε))
    filter_upwards [Metric.ball_mem_nhds (0 : M2) (half_pos hδ)] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    have hnq : ‖(alphaInv H, betaInv H)‖ ≤ 2 * ‖H‖ := max_le
      (by rw [Real.norm_eq_abs]; nlinarith [alphaInv_sq_le H, norm_nonneg H, sq_abs (alphaInv H)])
      (by rw [Real.norm_eq_abs, abs_of_nonneg (betaInv_nonneg H)]
          nlinarith [betaInv_sq_le H, norm_nonneg H])
    have hlin : (fderiv ℝ j (alphaInv A, 0)) (alphaInv H, betaInv H) =
        Matrix.frobeniusInnerCLM (potentialStress j A) H := by
      rw [fderiv_apply_eq_partialAlpha_partialBeta hd0, hβ0 hβ, zero_mul, add_zero,
        Matrix.frobeniusInnerCLM_apply, potentialStress_inner_right, hβ, hdevA, inner_zero_left,
        mul_zero, add_zero]
    have hrem : j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
          Matrix.frobeniusInnerCLM (potentialStress j A) H =
        j ((alphaInv A, 0) + (alphaInv H, betaInv H)) - j (alphaInv A, 0) -
          (fderiv ℝ j (alphaInv A, 0)) (alphaInv H, betaInv H) := by
      rw [alphaInv_add, show betaInv (A + H) = betaInv H by
        rw [betaInv_def, deviatoric_add, hdevA, zero_add, betaInv_def], hβ, ← hlin,
        Prod.mk_add_mk, zero_add]
    change ‖j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
      Matrix.frobeniusInnerCLM (potentialStress j A) H‖ ≤ ε * ‖H‖
    rw [hrem]; have := hball _ (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    nlinarith [hε.le, hnq]
  · have hdev_ne : matToL2 (deviatoric A) ≠ 0 := fun h0 ↦ mt betaInv_eq_zero_iff.mpr hβ (by
      ext i k; exact congrArg (fun M : Mat2L2 ↦ M i k) h0)
    let Ldev : M2 →L[ℝ] Mat2L2 := LinearMap.mkContinuous
      { toFun := fun B ↦ matToL2 (deviatoric B)
        map_add' := fun _ _ ↦ by ext i k; simp [matToL2, deviatoric_apply]; ring
        map_smul' := fun _ _ ↦ by ext i k; simp [matToL2, deviatoric_apply]; ring }
      1 fun B ↦ by change ‖matToL2 (deviatoric B)‖ ≤ 1 * ‖B‖; rw [one_mul, norm_matToL2]
                   nlinarith [betaInv_sq B, betaInv_sq_le B, norm_nonneg B,
                     norm_nonneg (deviatoric B)]
    let Lα := Matrix.frobeniusInnerCLM (1 : M2)
    have hLα (B : M2) : Lα B = alphaInv B := by
      rw [Matrix.frobeniusInnerCLM_apply, frobenius_real_inner_eq_sum_mul, alphaInv_def,
        trace_fin_two]
      simp [Fin.sum_univ_two]
    have hβ_fd : HasFDerivAt betaInv (Real.sqrt (1 / 2) •
        ((‖matToL2 (deviatoric A)‖⁻¹ • innerSL ℝ (matToL2 (deviatoric A))).comp Ldev)) A := by
      rw [show betaInv = fun B ↦ Real.sqrt (1 / 2) * ‖Ldev B‖ by
        ext B; rw [betaInv_def, matHalfFrobNorm_eq_inv_sqrt_two_mul]
        exact congrArg _ (norm_matToL2 _).symm]
      exact ((TauCeti.hasFDerivAt_norm_of_ne hdev_ne).comp A Ldev.hasFDerivAt).const_mul _
    refine (hd.hasFDerivAt.comp A ((show HasFDerivAt alphaInv Lα A by
      rw [show alphaInv = Lα from funext fun B ↦ (hLα B).symm]; exact Lα.hasFDerivAt).prodMk
      hβ_fd)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (fderiv ℝ j (alphaInv A, betaInv A))
      (Lα H, Real.sqrt (1 / 2) * (‖matToL2 (deviatoric A)‖⁻¹ *
        ⟪matToL2 (deviatoric A), matToL2 (deviatoric H)⟫_ℝ)) =
      Matrix.frobeniusInnerCLM (potentialStress j A) H
    rw [fderiv_apply_eq_partialAlpha_partialBeta hd, hLα, Matrix.frobeniusInnerCLM_apply,
      potentialStress_inner_right, inner_matToL2, norm_matToL2]
    have hnormA : ‖deviatoric A‖ = Real.sqrt 2 * betaInv A :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (betaInv_nonneg A))).mp (by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith [betaInv_sq A])
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hprod : Real.sqrt (1 / 2) * (‖deviatoric A‖⁻¹ * ⟪deviatoric A, deviatoric H⟫_ℝ) =
        ⟪deviatoric A, deviatoric H⟫_ℝ / (2 * betaInv A) := by
      rw [hnormA, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]; field_simp [hβ, hs2]
      rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hprod]; ring

private lemma norm_dev_term_le (j : ℝ × ℝ → ℝ) (A : M2) :
    ‖(partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) • deviatoric A‖ ≤
      |partialBeta j (alphaInv A, betaInv A)| := by
  by_cases hβ : betaInv A = 0
  · rw [betaInv_eq_zero_iff.mp hβ, smul_zero, norm_zero]; exact abs_nonneg _
  · have h2β : 0 < 2 * betaInv A :=
      mul_pos two_pos (lt_of_le_of_ne (betaInv_nonneg A) (Ne.symm hβ))
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h2β]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [betaInv_sq A, norm_nonneg (deviatoric A)])
      (by positivity)).trans_eq (div_mul_cancel₀ _ h2β.ne')

theorem continuous_potentialStress {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) : Continuous (potentialStress j) := by
  have hd := hj.differentiable one_ne_zero; have hcf := hj.continuous_fderiv one_ne_zero
  have hcα : Continuous (partialAlpha j) := by
    rw [show partialAlpha j = fun p ↦ (fderiv ℝ j p) (1, 0) from
      funext fun p ↦ partialAlpha_eq_fderiv (hd p)]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcf
  have hcβ : Continuous (partialBeta j) := by
    rw [show partialBeta j = fun p ↦ (fderiv ℝ j p) (0, 1) from
      funext fun p ↦ partialBeta_eq_fderiv (hd p)]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hcf
  have hcab := continuous_alphaInv.prodMk continuous_betaInv
  rw [show potentialStress j = fun A ↦ partialAlpha j (alphaInv A, betaInv A) • (1 : M2) +
      (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) • deviatoric A from
    funext (potentialStress_def j)]
  refine ((hcα.comp hcab).smul continuous_const).add (continuous_iff_continuousAt.mpr fun A₀ ↦ ?_)
  by_cases h0 : betaInv A₀ = 0
  · rw [ContinuousAt, show (partialBeta j (alphaInv A₀, betaInv A₀) / (2 * betaInv A₀)) •
        deviatoric A₀ = 0 by rw [betaInv_eq_zero_iff.mp h0, smul_zero]]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_dev_term_le j) ?_)
    rw [← show |partialBeta j (alphaInv A₀, betaInv A₀)| = 0 by rw [h0, hβ0, abs_zero]]
    exact (continuous_abs.comp (hcβ.comp hcab)).continuousAt
  · exact ((hcβ.comp hcab).continuousAt.div
      (continuous_const.mul continuous_betaInv).continuousAt (mul_ne_zero two_ne_zero h0)).smul
      continuous_deviatoric2.continuousAt

private lemma norm_potentialStress_le {j : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (A : M2) :
    ‖potentialStress j A‖ ≤ 12 * C * (1 + ‖A‖) := by
  have h1 : ‖(1 : M2)‖ ≤ 2 := by
    have hsq : ‖(1 : M2)‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (1 : M2)]
  have hα : |alphaInv A| ≤ 2 * ‖A‖ := by
    nlinarith [alphaInv_sq_le A, norm_nonneg A, sq_abs (alphaInv A)]
  have hβ : |betaInv A| ≤ ‖A‖ := by
    rw [abs_of_nonneg (betaInv_nonneg A)]; nlinarith [betaInv_sq_le A, norm_nonneg A]
  have hg := hgrowth (alphaInv A, betaInv A); rw [potentialStress_def]
  have htri := (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs] :
      ‖partialAlpha j (alphaInv A, betaInv A) • (1 : M2)‖ ≤
        |partialAlpha j (alphaInv A, betaInv A)| * ‖(1 : M2)‖) (norm_dev_term_le j A))
  nlinarith [hg.1, hg.2, abs_nonneg (partialAlpha j (alphaInv A, betaInv A)), norm_nonneg A]

private lemma quadratic_growth_of_grad_growth {j : ℝ × ℝ → ℝ} (hd : Differentiable ℝ j)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (p : ℝ × ℝ) :
    |j p| ≤ (|j 0| + 2 * C) + 6 * C * (p.1 ^ 2 + p.2 ^ 2) := by
  let M : ℝ := 2 * C * (1 + 2 * ‖p‖)
  have hseg : ∀ q ∈ closedBall (0 : ℝ × ℝ) ‖p‖, ‖fderiv ℝ j q‖ ≤ M := fun q hq ↦ by
    rw [mem_closedBall, dist_zero_right] at hq
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_apply_eq_partialAlpha_partialBeta (hd q), Real.norm_eq_abs]
    have hg := hgrowth q
    have hq1 : |q.1| ≤ ‖p‖ := (le_max_left |q.1| |q.2|).trans hq
    have hq2 : |q.2| ≤ ‖p‖ := (le_max_right |q.1| |q.2|).trans hq
    have hsum : |partialAlpha j q| + |partialBeta j q| ≤ M := by dsimp [M]; nlinarith [hg.1, hg.2]
    refine ((abs_add_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg v))
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ ↦ hd q) hseg
    (convex_closedBall 0 ‖p‖) (mem_closedBall_self (norm_nonneg p))
    (by rw [mem_closedBall, dist_zero_right])
  rw [sub_zero, Real.norm_eq_abs] at hsub
  have hp_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |p.1| |p.2| with ⟨h, _⟩ | ⟨h, _⟩ <;>
      (rw [h, sq_abs]; nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hjp : |j p| ≤ |j 0| + M * ‖p‖ := by linarith [abs_sub_abs_le_abs_sub (j p) (j 0)]
  dsimp only [M] at hjp; nlinarith [norm_nonneg p, sq_nonneg (‖p‖ - 1)]

private lemma integrable_and_integral_mul_strainMatAt {Ω : Opens R2} {f : R2 → ℝ}
    (hf_m : AEStronglyMeasurable f (μΩ Ω)) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) (μΩ Ω)) (h : H1V Ω) :
    Integrable (fun x ↦ f x * ‖strainMatAt h x‖) (μΩ Ω) ∧
      ∫ x, f x * ‖strainMatAt h x‖ ∂(μΩ Ω) ≤ Real.sqrt (∫ x, f x ^ 2 ∂(μΩ Ω)) * ‖h‖ := by
  have hm_h := (aestronglyMeasurable_strainMatAt h).norm
  refine ⟨((hf2.add (integrable_norm_strainMatAt_sq h)).const_mul (1 / 2 : ℝ)).mono'
    (hf_m.mul hm_h) (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hf0 x) (norm_nonneg _))]
      nlinarith [sq_nonneg (f x - ‖strainMatAt h x‖)]), ?_⟩
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hmf : MemLp f (ENNReal.ofReal 2) (μΩ Ω) := by
    rw [h2, memLp_two_iff_integrable_sq_norm hf_m]
    simpa only [Real.norm_eq_abs, sq_abs] using hf2
  have hmg : MemLp (fun x ↦ ‖strainMatAt h x‖) (ENNReal.ofReal 2) (μΩ Ω) := by
    rw [h2, memLp_two_iff_integrable_sq_norm hm_h]
    simpa only [Real.norm_eq_abs, abs_norm] using integrable_norm_strainMatAt_sq h
  have hcs : ∫ x, f x * ‖strainMatAt h x‖ ∂(μΩ Ω) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂(μΩ Ω)) * Real.sqrt (∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω)) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hmf hmg
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [show ∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω) = ‖TauCeti.PDE.sobolevSymmStrainL h‖ ^ 2 from
    integral_norm_strainMatAt_sq h, Real.sqrt_sq (norm_nonneg _)]
  exact norm_sobolevSymmStrainL_le_norm h

private lemma integrable_potentialStress_sq {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (u : H1V Ω) :
    Integrable (fun x ↦ ‖potentialStress j (strainMatAt u x)‖ ^ 2) (μΩ Ω) := by
  have hμ : IsFiniteMeasure (μΩ Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  have hm := ((continuous_potentialStress hj hβ0).comp_aestronglyMeasurable
    (aestronglyMeasurable_strainMatAt u)).norm.pow 2
  refine ((integrable_const (288 * C ^ 2)).add ((integrable_norm_strainMatAt_sq u).const_mul
    (288 * C ^ 2))).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_potentialStress_le hC hgrowth (strainMatAt u x),
    norm_nonneg (potentialStress j (strainMatAt u x)), sq_nonneg (1 - ‖strainMatAt u x‖)]

theorem integrable_inner_potentialStress {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (u v : H1V Ω) :
    Integrable (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) (μΩ Ω) := by
  have hσ_m := (continuous_potentialStress hj hβ0).comp_aestronglyMeasurable
    (aestronglyMeasurable_strainMatAt u)
  have hm : AEStronglyMeasurable
      (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) (μΩ Ω) := by
    rw [show (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) =
        fun x ↦ ⟪matToL2 (potentialStress j (strainMatAt u x)), matToL2 (strainMatAt v x)⟫_ℝ from
      funext fun x ↦ (inner_matToL2 _ _).symm]
    exact continuous_inner.comp_aestronglyMeasurable
      ((cont_to_matL2.comp_aestronglyMeasurable hσ_m).prodMk
        (cont_to_matL2.comp_aestronglyMeasurable (aestronglyMeasurable_strainMatAt v)))
  exact ((integrable_and_integral_mul_strainMatAt hσ_m.norm (fun _ ↦ norm_nonneg _)
    (integrable_potentialStress_sq hfin hj hβ0 hC hgrowth u) v).1).mono' hm
    (Filter.Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)

/-- Fréchet derivative operator of `dissipationPotential Ω j` at `u : SobolevH1Vec Ω`. -/
def dissipationPotentialDeriv {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤) {j : ℝ × ℝ → ℝ}
    (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (u : H1V Ω) : H1V Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ ∂(μΩ Ω)
      map_add' := fun v₁ v₂ ↦ by
        have hc : (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt (v₁ + v₂) x⟫_ℝ)
            =ᵐ[μΩ Ω] fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt v₁ x⟫_ℝ +
              ⟪potentialStress j (strainMatAt u x), strainMatAt v₂ x⟫_ℝ := by
          filter_upwards [strainMatAt_add_ae v₁ v₂] with x hx; rw [hx, inner_add_right]
        rw [integral_congr_ae hc, integral_add (integrable_inner_potentialStress hfin hj hβ0 hC
          hgrowth u v₁) (integrable_inner_potentialStress hfin hj hβ0 hC hgrowth u v₂)]
      map_smul' := fun c v ↦ by
        have hc : (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt (c • v) x⟫_ℝ)
            =ᵐ[μΩ Ω] fun x ↦ c * ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ := by
          filter_upwards [strainMatAt_smul_ae c v] with x hx
          rw [hx, real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
            real_inner_comm]
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae hc, integral_const_mul] }
    (Real.sqrt (∫ x, ‖potentialStress j (strainMatAt u x)‖ ^ 2 ∂(μΩ Ω)))
    fun v ↦ by
      have hp := integrable_and_integral_mul_strainMatAt
        ((continuous_potentialStress hj hβ0).comp_aestronglyMeasurable
          (aestronglyMeasurable_strainMatAt u)).norm (fun _ ↦ norm_nonneg _)
        (integrable_potentialStress_sq hfin hj hβ0 hC hgrowth u) v
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hp.1
        (Filter.Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _))).trans hp.2

@[simp, grind =]
theorem dissipationPotentialDeriv_apply {Ω : Opens R2}
    (hfin : volume (Ω : Set R2) < ⊤) {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧ |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|))
    (u v : H1V Ω) : dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u v =
      ∫ x in (Ω : Set R2), ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ := by rfl

private lemma localPotential_rem_le {j : ℝ × ℝ → ℝ} (hd : Differentiable ℝ j)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) (A H : M2) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖potentialStress j (A + t • H) - potentialStress j A‖ ≤ M) :
    |j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
      ⟪potentialStress j A, H⟫_ℝ| ≤ M * ‖H‖ := by
  let g : ℝ → ℝ := fun t ↦ j (alphaInv (A + t • H), betaInv (A + t • H)) -
    t * ⟪potentialStress j A, H⟫_ℝ
  have hg (t : ℝ) : HasDerivAt g (⟪potentialStress j (A + t • H) - potentialStress j A, H⟫_ℝ) t :=
    (((hasFDerivAt_localPotential (hd _) (fun _ ↦ hβ0 _)).comp_hasDerivAt t
      (hasDerivAt_seg A H t)).sub ((hasDerivAt_id t).mul_const _)).congr_deriv (by
        change Matrix.frobeniusInnerCLM (potentialStress j (A + t • H)) H -
          1 * ⟪potentialStress j A, H⟫_ℝ = _
        rw [Matrix.frobeniusInnerCLM_apply, one_mul, inner_sub_left])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ M * ‖H‖ := fun t ht ↦ by
    rw [(hg t).deriv, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg H))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg t).differentiableAt) hbd
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg10 : g 1 - g 0 = j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
      ⟪potentialStress j A, H⟫_ℝ := by
    dsimp only [g]; simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]; ring
  rwa [hg10, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt

private lemma localPotential_rem_split {j : ℝ × ℝ → ℝ} (hd : Differentiable ℝ j)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {K : ℝ} (hK : 0 < K)
    (hσ_le : ∀ A : M2, ‖potentialStress j A‖ ≤ K * (1 + ‖A‖)) {N : ℕ} {δ₀ r₀ η : ℝ}
    (hr₀ : r₀ = min 1 (δ₀ / 2)) (hr₀_pos : 0 < r₀) (hη_nn : 0 ≤ η) (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ A ∈ closedBall (0 : M2) ((N : ℝ) + 2), ∀ B ∈ closedBall (0 : M2) ((N : ℝ) + 2),
      dist A B < δ₀ → dist (potentialStress j A) (potentialStress j B) < η) (A H : M2) :
    |j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
        ⟪potentialStress j A, H⟫_ℝ| ≤ η * ‖H‖ + (2 * K) *
      (min 1 (max 0 (‖A‖ - (N : ℝ))) * (1 + ‖A‖)) * ‖H‖ +
      (K * (2 * ((N : ℝ) + 2) / r₀ + 1)) * ‖H‖ ^ 2 := by
  let R := (N : ℝ) + 2; let c_h := K * (2 * R / r₀ + 1); let cutA := min 1 (max 0 (‖A‖ - (N : ℝ)))
  have hcut_nn : 0 ≤ cutA := le_min zero_le_one (le_max_left _ _)
  have hcoarse : |j (alphaInv (A + H), betaInv (A + H)) - j (alphaInv A, betaInv A) -
      ⟪potentialStress j A, H⟫_ℝ| ≤ (2 * K * (1 + ‖A‖) + K * ‖H‖) * ‖H‖ :=
    localPotential_rem_le hd hβ0 A H fun t ht ↦ by
      have hAt : ‖A + t • H‖ ≤ ‖A‖ + ‖H‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg H])
      calc ‖potentialStress j (A + t • H) - potentialStress j A‖
          ≤ ‖potentialStress j (A + t • H)‖ + ‖potentialStress j A‖ := norm_sub_le _ _
        _ ≤ K * (1 + (‖A‖ + ‖H‖)) + K * (1 + ‖A‖) :=
            add_le_add ((hσ_le _).trans (by gcongr)) (hσ_le A)
        _ = 2 * K * (1 + ‖A‖) + K * ‖H‖ := by ring
  have hc_h_pos : 0 < c_h := by dsimp [c_h, R]; positivity
  by_cases hAs : ‖A‖ ≤ (N : ℝ) + 1
  · by_cases hHs : ‖H‖ < r₀
    · have hfine := localPotential_rem_le hd hβ0 A H fun t ht ↦ by
        have htH : ‖t • H‖ ≤ ‖H‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg H]
        have hA_R : A ∈ closedBall (0 : M2) R := by rw [mem_closedBall, dist_zero_right]; linarith
        have hAt_R : A + t • H ∈ closedBall (0 : M2) R := by
          rw [mem_closedBall, dist_zero_right]
          linarith [norm_add_le A (t • H), hHs.le.trans (hr₀ ▸ min_le_left _ _)]
        have hdist : dist (A + t • H) A < δ₀ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          linarith [htH.trans_lt (hHs.trans_le (hr₀ ▸ min_le_right _ _))]
        exact le_of_lt (by simpa only [dist_eq_norm] using hδ₀ _ hAt_R _ hA_R hdist)
      have h2 : 0 ≤ (2 * K) * (cutA * (1 + ‖A‖)) * ‖H‖ := by positivity
      have h3 : 0 ≤ c_h * ‖H‖ ^ 2 := by positivity
      linarith
    · push Not at hHs
      have h2KR : 2 * K * (1 + ‖A‖) ≤ K * (2 * R / r₀) * ‖H‖ :=
        calc 2 * K * (1 + ‖A‖) ≤ 2 * K * R := by dsimp [R]; nlinarith
          _ ≤ (2 * K * R) * (‖H‖ / r₀) :=
              le_mul_of_one_le_right (by positivity) ((one_le_div hr₀_pos).mpr hHs)
          _ = K * (2 * R / r₀) * ‖H‖ := by ring
      have hc_mul : (2 * K * (1 + ‖A‖) + K * ‖H‖) * ‖H‖ ≤ c_h * ‖H‖ ^ 2 := by
        have hsum : 2 * K * (1 + ‖A‖) + K * ‖H‖ ≤ c_h * ‖H‖ := by dsimp [c_h]; linarith
        calc (2 * K * (1 + ‖A‖) + K * ‖H‖) * ‖H‖ ≤ (c_h * ‖H‖) * ‖H‖ :=
              mul_le_mul_of_nonneg_right hsum (norm_nonneg H)
          _ = c_h * ‖H‖ ^ 2 := by dsimp [c_h]; ring
      have h1 : 0 ≤ η * ‖H‖ := mul_nonneg hη_nn (norm_nonneg H)
      have h2 : 0 ≤ (2 * K) * (cutA * (1 + ‖A‖)) * ‖H‖ := by positivity
      linarith
  · push Not at hAs
    have hc1 : cutA = 1 := by
      dsimp [cutA]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hK_le : K ≤ c_h := by
      have hR : 0 < R := by dsimp [R]; positivity
      dsimp [c_h]; nlinarith [div_pos (mul_pos two_pos hR) hr₀_pos]
    have h1 : 0 ≤ η * ‖H‖ := mul_nonneg hη_nn (norm_nonneg H)
    have h3 : (2 * K * (1 + ‖A‖) + K * ‖H‖) * ‖H‖ ≤
        (2 * K) * (cutA * (1 + ‖A‖)) * ‖H‖ + c_h * ‖H‖ ^ 2 := by
      rw [hc1, one_mul]; nlinarith [sq_nonneg ‖H‖]
    linarith

/-- Fréchet differentiability of $\mathcal{J}$ on $H^1(\Omega; \mathbb{R}^2)$ for $C^1$ local
potentials with $\partial_\beta j(\alpha, 0) = 0$ and linear gradient growth. -/
theorem hasFDerivAt_dissipationPotential {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧ |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|))
    (u : H1V Ω) : HasFDerivAt (dissipationPotential Ω j)
      (dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u) u := by
  have hμ : IsFiniteMeasure (μΩ Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  have hd := hj.differentiable one_ne_zero; let K : ℝ := 12 * C + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hσ_le (A : M2) : ‖potentialStress j A‖ ≤ K * (1 + ‖A‖) :=
    (norm_potentialStress_le hC hgrowth A).trans (by dsimp [K]; nlinarith [norm_nonneg A])
  have hintJ (w : H1V Ω) : Integrable (fun x ↦ j (alphaField w x, betaField w x)) (μΩ Ω) :=
    integrable_dissipation_of_quadratic_growth hfin hj.continuous.continuousOn
      (fun p _ ↦ quadratic_growth_of_grad_growth hd hC hgrowth p) w
  let cut : ℕ → ℝ → ℝ := fun n r ↦ min 1 (max 0 (r - (n : ℝ)))
  have hcut_nn (n : ℕ) (r : ℝ) : 0 ≤ cut n r := le_min zero_le_one (le_max_left _ _)
  have hcut_sq_le (n : ℕ) (r : ℝ) : (cut n r * (1 + r)) ^ 2 ≤ 2 + 2 * r ^ 2 := by
    have h1 : cut n r ^ 2 ≤ 1 := by nlinarith [hcut_nn n r, min_le_left (1 : ℝ) (max 0 (r - n))]
    calc (cut n r * (1 + r)) ^ 2 = cut n r ^ 2 * (1 + r) ^ 2 := mul_pow _ _ 2
      _ ≤ 1 * (1 + r) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have htail_m (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ cut n ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) (μΩ Ω) :=
    ((continuous_const.min (continuous_const.max (continuous_id.sub
      continuous_const))).comp_aestronglyMeasurable (aestronglyMeasurable_strainMatAt u).norm).mul
      (aestronglyMeasurable_const.add (aestronglyMeasurable_strainMatAt u).norm)
  have hdom_u : Integrable (fun x ↦ 2 + 2 * ‖strainMatAt u x‖ ^ 2) (μΩ Ω) :=
    (integrable_const 2).add ((integrable_norm_strainMatAt_sq u).const_mul 2)
  have htail_lim : Tendsto
      (fun n : ℕ ↦ ∫ x, (cut n ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) ^ 2 ∂(μΩ Ω))
      atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 + 2 * ‖strainMatAt u x‖ ^ 2)
      (F := fun n x ↦ (cut n ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) ^ 2)
      (fun n ↦ (htail_m n).pow 2) hdom_u
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcut_sq_le n _)
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, _⟩ := exists_nat_gt ‖strainMatAt u x‖
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          have hle : ‖strainMatAt u x‖ - (n : ℝ) ≤ 0 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have hz : cut n ‖strainMatAt u x‖ = 0 := by
            dsimp [cut]; rw [max_eq_left hle, min_eq_right zero_le_one]
          change (cut n ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) ^ 2 = 0
          rw [hz, zero_mul, zero_pow two_ne_zero])
    simpa only [integral_zero] using hlim
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let Vvol : ℝ := (μΩ Ω).real univ + 1; have hVvol_pos : 0 < Vvol := by dsimp [Vvol]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (by positivity :
    0 < (ε / (6 * K)) ^ 2)))
  have hIN := hN N le_rfl; let R : ℝ := (N : ℝ) + 2
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : M2) R).uniformContinuousOn_of_continuous
      (continuous_potentialStress hj hβ0).continuousOn) (ε / (3 * Real.sqrt Vvol)) (by positivity)
  let r₀ : ℝ := min 1 (δ₀ / 2); have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hδ₀_pos)
  let c_h : ℝ := K * (2 * R / r₀ + 1); have hc_h_pos : 0 < c_h := by dsimp [c_h, R]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : H1V Ω) (lt_min hr₀_pos (by positivity :
    0 < ε / (3 * c_h)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  let remPt : R2 → ℝ := fun x ↦ j (alphaInv (strainMatAt u x + strainMatAt h x),
      betaInv (strainMatAt u x + strainMatAt h x)) -
    j (alphaInv (strainMatAt u x), betaInv (strainMatAt u x)) -
    ⟪potentialStress j (strainMatAt u x), strainMatAt h x⟫_ℝ
  have hrem_ae : (fun x ↦ j (alphaField (u + h) x, betaField (u + h) x) -
      j (alphaField u x, betaField u x) -
      ⟪potentialStress j (strainMatAt u x), strainMatAt h x⟫_ℝ) =ᵐ[μΩ Ω] remPt := by
    filter_upwards [strainMatAt_add_ae u h] with x hx
    dsimp only [remPt]; rw [alphaField_def, betaField_def, alphaField_def, betaField_def, hx]
  have hint_rem : Integrable remPt (μΩ Ω) := (((hintJ (u + h)).sub (hintJ u)).sub
    (integrable_inner_potentialStress hfin hj hβ0 hC hgrowth u h)).congr hrem_ae
  have hp1 := integrable_and_integral_mul_strainMatAt (f := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (fun _ ↦ zero_le_one) (integrable_const ((1 : ℝ) ^ 2)) h
  have hp2 := integrable_and_integral_mul_strainMatAt (htail_m N)
    (fun x ↦ mul_nonneg (hcut_nn N _) (by positivity))
    (hdom_u.mono' ((htail_m N).pow 2) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcut_sq_le N _)) h
  simp only [one_pow, one_mul, integral_const, smul_eq_mul, mul_one] at hp1
  have h1 : (ε / (3 * Real.sqrt Vvol)) * ∫ x, ‖strainMatAt h x‖ ∂(μΩ Ω) ≤ (ε / 3) * ‖h‖ := by
    have hVne := Real.sqrt_ne_zero'.mpr hVvol_pos
    calc (ε / (3 * Real.sqrt Vvol)) * ∫ x, ‖strainMatAt h x‖ ∂(μΩ Ω)
        ≤ (ε / (3 * Real.sqrt Vvol)) * (Real.sqrt Vvol * ‖h‖) := by
          gcongr; exact hp1.2.trans (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by dsimp [Vvol]; linarith)) (norm_nonneg h))
      _ = (ε / 3) * ‖h‖ := by field_simp [hVne]
  have h2 : (2 * K) * ∫ x, (cut N ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) *
      ‖strainMatAt h x‖ ∂(μΩ Ω) ≤ (ε / 3) * ‖h‖ := by
    have hst : Real.sqrt (∫ x, (cut N ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) ^ 2 ∂(μΩ Ω)) ≤
        ε / (6 * K) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (6 * K))]; exact Real.sqrt_le_sqrt hIN.le
    calc (2 * K) * ∫ x, (cut N ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) *
          ‖strainMatAt h x‖ ∂(μΩ Ω)
        ≤ (2 * K) * ((ε / (6 * K)) * ‖h‖) := by
          gcongr; exact hp2.2.trans (mul_le_mul_of_nonneg_right hst (norm_nonneg h))
      _ = (ε / 3) * ‖h‖ := by field_simp [hK_pos.ne']; ring
  have h3 : c_h * ∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω) ≤ (ε / 3) * ‖h‖ := by
    have hIh : ∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω) ≤ ‖h‖ ^ 2 := by
      rw [show ∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω) = ‖TauCeti.PDE.sobolevSymmStrainL h‖ ^ 2 from
        integral_norm_strainMatAt_sq h]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevSymmStrainL_le_norm h) 2
    calc c_h * ∫ x, ‖strainMatAt h x‖ ^ 2 ∂(μΩ Ω) ≤ c_h * ‖h‖ ^ 2 := by gcongr
      _ ≤ (c_h * (ε / (3 * c_h))) * ‖h‖ := by
          rw [sq, ← mul_assoc]; gcongr; exact hh.le.trans (min_le_right _ _)
      _ = (ε / 3) * ‖h‖ := by field_simp [hc_h_pos.ne']
  have hgoal : dissipationPotential Ω j (u + h) - dissipationPotential Ω j u -
      dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u h = ∫ x, remPt x ∂(μΩ Ω) := by
    rw [dissipationPotential_def, dissipationPotential_def, dissipationPotentialDeriv_apply]
    let fA := fun x ↦ j (alphaField (u + h) x, betaField (u + h) x)
    let fB := fun x ↦ j (alphaField u x, betaField u x)
    let fC := fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt h x⟫_ℝ
    change (∫ x, fA x ∂(μΩ Ω)) - (∫ x, fB x ∂(μΩ Ω)) - (∫ x, fC x ∂(μΩ Ω)) = _
    have hs1 := (integral_sub (hintJ (u + h)) (hintJ u)).symm
    have hs2 := (integral_sub ((hintJ (u + h)).sub (hintJ u))
      (integrable_inner_potentialStress hfin hj hβ0 hC hgrowth u h)).symm
    change (∫ x, fA x ∂(μΩ Ω)) - (∫ x, fB x ∂(μΩ Ω)) = ∫ x, (fA x - fB x) ∂(μΩ Ω) at hs1
    change (∫ x, (fA x - fB x) ∂(μΩ Ω)) - (∫ x, fC x ∂(μΩ Ω)) =
      ∫ x, (fA x - fB x - fC x) ∂(μΩ Ω) at hs2
    rw [hs1, hs2]; exact integral_congr_ae hrem_ae
  let g1 := fun x ↦ (ε / (3 * Real.sqrt Vvol)) * ‖strainMatAt h x‖
  let g2 := fun x ↦ (2 * K) * (cut N ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) *
    ‖strainMatAt h x‖
  let g3 := fun x ↦ c_h * ‖strainMatAt h x‖ ^ 2
  have hi1 : Integrable g1 (μΩ Ω) := hp1.1.const_mul _
  have hi2 : Integrable g2 (μΩ Ω) := by simpa only [g2, mul_assoc] using hp2.1.const_mul (2 * K)
  have hi3 : Integrable g3 (μΩ Ω) := (integrable_norm_strainMatAt_sq h).const_mul c_h
  have hle := integral_mono hint_rem.norm ((hi1.add hi2).add hi3) fun x ↦ by
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    exact localPotential_rem_split hd hβ0 hK_pos hσ_le rfl hr₀_pos (by positivity) hδ₀_pos hδ₀
      (strainMatAt u x) (strainMatAt h x)
  have hadd1 := integral_add (hi1.add hi2) hi3; have hadd2 := integral_add hi1 hi2
  have hcm2 : ∫ x, g2 x ∂(μΩ Ω) = (2 * K) *
      ∫ x, (cut N ‖strainMatAt u x‖ * (1 + ‖strainMatAt u x‖)) * ‖strainMatAt h x‖ ∂(μΩ Ω) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  change ∫ x, |remPt x| ∂(μΩ Ω) ≤ ∫ x, ((g1 x + g2 x) + g3 x) ∂(μΩ Ω) at hle
  change ∫ x, ((g1 x + g2 x) + g3 x) ∂(μΩ Ω) =
    ∫ x, (g1 x + g2 x) ∂(μΩ Ω) + ∫ x, g3 x ∂(μΩ Ω) at hadd1
  change ∫ x, (g1 x + g2 x) ∂(μΩ Ω) = ∫ x, g1 x ∂(μΩ Ω) + ∫ x, g2 x ∂(μΩ Ω) at hadd2
  rw [hadd1, hadd2, integral_const_mul, hcm2, integral_const_mul] at hle
  rw [hgoal, Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans (hle.trans (by linarith))

end Papers.arxiv_2610_07236
