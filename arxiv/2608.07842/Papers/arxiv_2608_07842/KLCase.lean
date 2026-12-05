module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, "Resolution of a Conjecture
   on Shifted R'enyi Divergence", arXiv:2608.07842, https://arxiv.org/abs/2608.07842v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal,
"Resolution of a Conjecture on Shifted Rényi Divergence", arXiv:2608.07842 (v1),
https://arxiv.org/abs/2608.07842v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_07842/README.md.
-/

public import Papers.arxiv_2608_07842.OrliczWasserstein

import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Shifted Kullback–Leibler Divergence of Isotropic Gaussians

This module computes the exact Orlicz–Wasserstein distance and Rényi divergence of the
deterministic radial mean shrinkage between isotropic multivariate Gaussians, derives the
general-$q$ shifted Rényi divergence upper bound across all positive orders $q > 0$, and proves
that at order $q = 1$ (where Rényi divergence equals Kullback–Leibler divergence) the shifted
divergence is attained by the deterministic shift for every Orlicz function $\psi$. Specializing
to the sub-Gaussian profile $\psi_2(t) = e^{t^2} - 1$ resolves the isotropic Gaussian shifted
Rényi divergence identity positively at $q = 1$.

## Main declarations

* `InformationTheory.orliczWassersteinEDist_deterministicShift_eq`,
  `InformationTheory.orliczWassersteinEDist_deterministicShift_le`: exact Orlicz–Wasserstein
  distance $\min(w, \|x\| / \psi^{-1}(1))$ and budget feasibility $\le w$ for the deterministic
  shift carrying $\mathcal{N}(x, \sigma^2 I_d)$ to $\mathcal{N}(c^* x, \sigma^2 I_d)$.
* `InformationTheory.renyiDiv_deterministicShift`,
  `InformationTheory.shiftedRenyiDiv_isotropicGaussian_le`: closed-form Rényi cost
  $\frac{q (\|x\| - w \psi^{-1}(1))_+^2}{2 \sigma^2}$ of the deterministic shift and resulting
  shifted Rényi divergence upper bound for all $q > 0$ and $\sigma \ne 0$.
* `InformationTheory.shiftedRenyiDiv_one_isotropicGaussian`,
  `InformationTheory.shiftedRenyiDiv_one_isotropicGaussian_attained`: exact formula
  $R_{1,\psi}^{(w)}(\mathcal{N}(x, \sigma^2 I_d) \Vert \mathcal{N}(0, \sigma^2 I_d)) =
  \frac{(\|x\| - w \psi^{-1}(1))_+^2}{2 \sigma^2}$ and attainment at the deterministic shift
  $\mathcal{N}(c^* x, \sigma^2 I_d)$ for arbitrary Orlicz functions $\psi$.
* `InformationTheory.altschulerChewiConjectureAt_one`: truth of `AltschulerChewiConjectureAt 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.07842v1`):
* Section 1 deterministic-shift feasibility and upper bound (lines 90–97):
  `InformationTheory.orliczWassersteinEDist_deterministicShift_eq`,
  `InformationTheory.orliczWassersteinEDist_deterministicShift_le`,
  `InformationTheory.renyiDiv_deterministicShift`,
  `InformationTheory.shiftedRenyiDiv_isotropicGaussian_le`.
* `\label{thm:q1}` and `\label{eq:mean}` (lines 128–146):
  `InformationTheory.shiftedRenyiDiv_one_isotropicGaussian`,
  `InformationTheory.shiftedRenyiDiv_one_isotropicGaussian_attained`,
  `InformationTheory.altschulerChewiConjectureAt_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Deterministic shift feasibility and general-$q$ upper bound -/

section DeterministicShift

private lemma min_norm_div_invFun_one {E : Type*} [SeminormedAddCommGroup E] {ψ : ℝ → ℝ}
    (hψ : IsOrliczFunction ψ) (x : E) (w : ℝ) :
    min ‖x‖ (w * hψ.invFun 1) / hψ.invFun 1 = min w (‖x‖ / hψ.invFun 1) := by
  have hinv : 0 < hψ.invFun 1 := hψ.invFun_one_pos
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.2 hinv.le),
    mul_inv_cancel_right₀ hinv.ne', ← div_eq_mul_inv, min_comm]

/-- For any Orlicz function `ψ`, mean `x : EuclideanSpace ℝ (Fin d)`, scale `σ : ℝ`, and budget
`w ≥ 0`, the deterministic shift carrying $\mathcal{N}(x, \sigma^2 I_d)$ to
$\mathcal{N}(c^* x, \sigma^2 I_d)$ with $c^* = \max(0, 1 - w\psi^{-1}(1)/\|x\|)$ has
Orlicz–Wasserstein distance `ENNReal.ofReal (min w (‖x‖ / hψ.invFun 1))`. -/
theorem orliczWassersteinEDist_deterministicShift_eq {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsOrliczFunction ψ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    orliczWassersteinEDist ψ
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian (shiftedGaussianShrinkage (w * hψ.invFun 1) ‖x‖ • x)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal (min w (‖x‖ / hψ.invFun 1)) := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set s : ℝ := w * hψ.invFun 1
  have hs : 0 ≤ s := mul_nonneg hw (hψ.invFun_nonneg 1)
  set c : ℝ := shiftedGaussianShrinkage s ‖x‖
  set v : EuclideanSpace ℝ (Fin d) := x - c • x
  have hinv : 0 < hψ.invFun 1 := hψ.invFun_one_pos
  have hv_div : ‖v‖ / hψ.invFun 1 = min w (‖x‖ / hψ.invFun 1) := by
    rw [norm_sub_shiftedGaussianShrinkage_smul hs x, min_norm_div_invFun_one hψ x w]
  refine le_antisymm ?_ ?_
  · have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
    have hmap : (multivariateGaussian x S).map (fun y ↦ y - v) =
        multivariateGaussian (c • x) S := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian x hS (-v) 1
      have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ -v + (1 : ℝ) • z) = fun y ↦ y - v := by
        ext y; simp [sub_eq_add_neg, add_comm]
      have hmean : -v + (1 : ℝ) • x = c • x := by
        simp [v]
      rw [hfn, hmean, one_pow, one_smul] at h
      exact h
    rw [← hmap]
    refine (orliczWassersteinEDist_map_sub_le hψ (measurable_fst.sub measurable_snd)
      (multivariateGaussian x S) measurable_const).trans_eq ?_
    rw [hψ.eOrliczNorm_const, hv_div]
  · refine le_orliczWassersteinEDist fun ρ hρ ↦ ?_
    rcases eq_or_ne (eOrliczNorm ψ (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) ρ) ∞ with htop | hfin
    · simp [htop]
    · let _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
      set r : ℝ := (eOrliczNorm ψ (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) ρ).toReal
      have hr_eq : ENNReal.ofReal r = eOrliczNorm ψ
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - z.2) ρ :=
        ENNReal.ofReal_toReal hfin
      have hsub_meas : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - z.2) ρ :=
        (measurable_fst.sub measurable_snd).aestronglyMeasurable
      have hint_norm : ∫ z, ‖z.1 - z.2‖ ∂ρ ≤ r * hψ.invFun 1 :=
        hψ.integral_norm_le_of_eOrliczNorm_le hsub_meas ENNReal.toReal_nonneg hr_eq.symm.le
      have hint₁ : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          z.1) ρ := hρ.integrable_comp_fst IsGaussian.integrable_id
      have hint₂ : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          z.2) ρ := hρ.integrable_comp_snd IsGaussian.integrable_id
      have hmean_sub : ∫ z, (z.1 - z.2) ∂ρ = v := by
        rw [integral_sub hint₁ hint₂,
          TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
            hρ.measurePreserving_fst.hasLaw,
          TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
            hρ.measurePreserving_snd.hasLaw]
      have hv_le : ‖v‖ ≤ r * hψ.invFun 1 := by
        rw [← hmean_sub]
        exact (norm_integral_le_integral_norm _).trans hint_norm
      rw [← hr_eq, ← hv_div]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hinv).2 hv_le)

/-- Feasibility of the deterministic mean shrinkage: for any Orlicz function `ψ`, mean
`x : EuclideanSpace ℝ (Fin d)`, scale `σ : ℝ`, and budget `w ≥ 0`,
`orliczWassersteinEDist ψ (N(x, σ² I_d)) (N(c* x, σ² I_d)) ≤ ENNReal.ofReal w`. -/
theorem orliczWassersteinEDist_deterministicShift_le {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsOrliczFunction ψ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    orliczWassersteinEDist ψ
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian (shiftedGaussianShrinkage (w * hψ.invFun 1) ‖x‖ • x)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal w := by
  rw [orliczWassersteinEDist_deterministicShift_eq hψ x σ hw]
  exact ENNReal.ofReal_le_ofReal (min_le_left w _)

/-- Exact Rényi divergence of the deterministic mean shrinkage against the centered isotropic
Gaussian: for `σ ≠ 0`, `0 < q`, and `0 ≤ w`,
$D_q(\mathcal{N}(c^* x, \sigma^2 I_d) \Vert \mathcal{N}(0, \sigma^2 I_d)) =
\frac{q (\|x\| - w \psi^{-1}(1))_+^2}{2 \sigma^2}$. -/
theorem renyiDiv_deterministicShift {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ)
    (x : EuclideanSpace ℝ (Fin d)) {σ q w : ℝ} (hσ : σ ≠ 0) (hq : 0 < q) (hw : 0 ≤ w) :
    renyiDiv (ENNReal.ofReal q)
        (multivariateGaussian (shiftedGaussianShrinkage (w * hψ.invFun 1) ‖x‖ • x)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal (q * (max 0 (‖x‖ - w * hψ.invFun 1)) ^ 2 / (2 * σ ^ 2)) := by
  rw [renyiDiv_multivariateGaussian_smul_one _ 0 hσ hq, sub_zero,
    norm_shiftedGaussianShrinkage_smul (mul_nonneg hw (hψ.invFun_nonneg 1)) x]

/-- General-$q$ upper bound for the shifted Rényi divergence between isotropic Gaussians: for any
Orlicz function `ψ`, `σ ≠ 0`, `0 < q`, and `0 ≤ w`,
$R_{q,\psi}^{(w)}(\mathcal{N}(x, \sigma^2 I_d) \Vert \mathcal{N}(0, \sigma^2 I_d)) \le
\frac{q (\|x\| - w \psi^{-1}(1))_+^2}{2 \sigma^2}$. -/
theorem shiftedRenyiDiv_isotropicGaussian_le {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ)
    (x : EuclideanSpace ℝ (Fin d)) {σ q w : ℝ} (hσ : σ ≠ 0) (hq : 0 < q) (hw : 0 ≤ w) :
    shiftedRenyiDiv (ENNReal.ofReal q) ψ w
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal (q * (max 0 (‖x‖ - w * hψ.invFun 1)) ^ 2 / (2 * σ ^ 2)) :=
  (shiftedRenyiDiv_le (orliczWassersteinEDist_deterministicShift_le hψ x σ hw)).trans_eq
    (renyiDiv_deterministicShift hψ x hσ hq hw)

end DeterministicShift

/-! ### Exact shifted Kullback–Leibler divergence ($q = 1$) -/

section KLCase

private lemma hasLaw_inner_unit_multivariateGaussian_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (σ : ℝ) :
    HasLaw (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫)
      (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := InnerProductSpace.toDual ℝ _ u
  have hL_eq : (L : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ ⟪u, y⟫ := by
    ext y; exact InnerProductSpace.toDual_apply_apply
  refine ⟨by fun_prop, ?_⟩
  rw [← hL_eq, IsGaussian.map_eq_gaussianReal L]
  have hmean : ν[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hvar : Var[L; ν] = σ ^ 2 := by
    rw [hL_eq, ← covarianceBilin_self IsGaussian.memLp_two_id u,
      covarianceBilin_multivariateGaussian hS u u]
    have hmul : S.mulVec u.ofLp = (σ ^ 2) • u.ofLp := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdot : u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫ := by
      simpa using (EuclideanSpace.inner_eq_star_dotProduct u u).symm
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  rw [hmean, hvar]

private lemma integrable_and_log_integral_exp_inner_unit {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (σ θ : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (θ * ⟪u, y⟫))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      Real.log (∫ y, Real.exp (θ * ⟪u, y⟫)
        ∂multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        θ ^ 2 * σ ^ 2 / 2 := by
  have hL := hasLaw_inner_unit_multivariateGaussian_zero hu σ
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (θ * ⟪u, y⟫))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hmap_int : Integrable (fun r : ℝ ↦ Real.exp (θ * r))
        ((multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
          (fun y ↦ ⟪u, y⟫)) := by
      rw [hL.map_eq]
      exact integrable_exp_mul_gaussianReal θ
    exact (integrable_map_measure (by fun_prop) hL.aemeasurable).1 hmap_int
  refine ⟨hint, ?_⟩
  have hmgf : ∫ y, Real.exp (θ * ⟪u, y⟫)
      ∂multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      mgf (fun y ↦ ⟪u, y⟫)
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) θ := rfl
  rw [hmgf, mgf_gaussianReal hL θ, Real.log_exp, zero_mul, zero_add,
    Real.coe_toNNReal _ (sq_nonneg σ), mul_comm (σ ^ 2)]

private lemma integral_inner_ge_of_orliczWassersteinEDist_le {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsOrliczFunction ψ) {x u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (σ : ℝ)
    {μ' : Measure (EuclideanSpace ℝ (Fin d))} {w ε : ℝ}
    (hw : 0 ≤ w) (hε : 0 < ε)
    (hw' : orliczWassersteinEDist ψ
      (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) μ' ≤ ENNReal.ofReal w) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫) μ' ∧
      ⟪u, x⟫ - (w + ε) * hψ.invFun 1 ≤ ∫ y, ⟪u, y⟫ ∂μ' := by
  set μ := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hwε_pos : 0 < w + ε := by linarith
  have hlt : orliczWassersteinEDist ψ μ μ' < ENNReal.ofReal (w + ε) :=
    hw'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hwε_pos).2 (by linarith))
  obtain ⟨ρ, hρ, hρ_lt⟩ := orliczWassersteinEDist_lt_iff.1 hlt
  let _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  set D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ z.1 - z.2
  have hD_meas : AEStronglyMeasurable D ρ :=
    (measurable_fst.sub measurable_snd).aestronglyMeasurable
  have hD_norm_int : Integrable (fun z ↦ ‖D z‖) ρ :=
    hψ.integrable_norm_of_eOrliczNorm_le hD_meas hwε_pos.le hρ_lt.le
  have hD_int : Integrable D ρ := (integrable_norm_iff hD_meas).1 hD_norm_int
  have hD_le : ∫ z, ‖D z‖ ∂ρ ≤ (w + ε) * hψ.invFun 1 :=
    hψ.integral_norm_le_of_eOrliczNorm_le hD_meas hwε_pos.le hρ_lt.le
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ u
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin d), L y = ⟪u, y⟫ :=
    fun _ ↦ InnerProductSpace.toDual_apply_apply
  have hz₁_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      z.1) ρ := hρ.integrable_comp_fst IsGaussian.integrable_id
  have hz₂_eq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2) =
      fun z ↦ z.1 - D z := by
    funext z; exact (sub_sub_cancel z.1 z.2).symm
  have hz₂_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      z.2) ρ := hz₂_eq ▸ hz₁_int.sub hD_int
  have hLz₂_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪u, z.2⟫) ρ := by
    simpa only [Function.comp_def, hL_apply] using L.integrable_comp hz₂_int
  have hμ'_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫) μ' := by
    rw [← hρ.measurePreserving_snd.map_eq]
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).2 hLz₂_int
  refine ⟨hμ'_int, ?_⟩
  have hLz₁_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪u, z.1⟫) ρ := by
    simpa only [Function.comp_def, hL_apply] using L.integrable_comp hz₁_int
  have hLD_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪u, D z⟫) ρ := by
    simpa only [Function.comp_def, hL_apply] using L.integrable_comp hD_int
  have hint_z₁ : ∫ z, ⟪u, z.1⟫ ∂ρ = ⟪u, x⟫ := by
    calc
      ∫ z, ⟪u, z.1⟫ ∂ρ = ∫ z, L z.1 ∂ρ := by simp only [hL_apply]
      _ = L (∫ z, z.1 ∂ρ) := L.integral_comp_comm hz₁_int
      _ = L x := by
        rw [TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
          hρ.measurePreserving_fst.hasLaw]
      _ = ⟪u, x⟫ := hL_apply x
  have hint_D_le : ∫ z, ⟪u, D z⟫ ∂ρ ≤ (w + ε) * hψ.invFun 1 := by
    refine (integral_mono hLD_int hD_norm_int fun z ↦ ?_).trans hD_le
    calc
      ⟪u, D z⟫ ≤ ‖u‖ * ‖D z‖ := real_inner_le_norm u (D z)
      _ = ‖D z‖ := by rw [hu, one_mul]
  have hint_z₂ : ∫ y, ⟪u, y⟫ ∂μ' = ⟪u, x⟫ - ∫ z, ⟪u, D z⟫ ∂ρ := by
    rw [← hρ.integral_comp_snd hμ'_int.aestronglyMeasurable]
    have hsub_pt : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ⟪u, z.2⟫) =
        fun z ↦ ⟪u, z.1⟫ - ⟪u, D z⟫ := by
      ext z; rw [← inner_sub_right, sub_sub_cancel]
    rw [hsub_pt, integral_sub hLz₁_int hLD_int, hint_z₁]
  linarith

/-- **Shifted Kullback–Leibler divergence of isotropic Gaussians**: for any Orlicz function `ψ`,
mean `x : EuclideanSpace ℝ (Fin d)`, nonzero scale `σ ≠ 0`, and budget `w ≥ 0`,
$R_{1,\psi}^{(w)}(\mathcal{N}(x, \sigma^2 I_d) \Vert \mathcal{N}(0, \sigma^2 I_d)) =
\frac{(\|x\| - w \psi^{-1}(1))_+^2}{2 \sigma^2}$. -/
theorem shiftedRenyiDiv_one_isotropicGaussian {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ)
    (x : EuclideanSpace ℝ (Fin d)) {σ w : ℝ} (hσ : σ ≠ 0) (hw : 0 ≤ w) :
    shiftedRenyiDiv 1 ψ w
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal ((max 0 (‖x‖ - w * hψ.invFun 1)) ^ 2 / (2 * σ ^ 2)) := by
  refine le_antisymm ?_ ?_
  · have h1 := shiftedRenyiDiv_isotropicGaussian_le hψ x hσ zero_lt_one hw
    rwa [ENNReal.ofReal_one, one_mul] at h1
  · set s : ℝ := w * hψ.invFun 1
    set μ₀ : ℝ := ‖x‖ - s
    rcases le_or_gt μ₀ 0 with hμ₀_le | hμ₀
    · rw [max_eq_left hμ₀_le]
      simp
    · rw [max_eq_right hμ₀.le]
      have hs : 0 ≤ s := mul_nonneg hw (hψ.invFun_nonneg 1)
      have hm : 0 < ‖x‖ := by linarith
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      set u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm), inv_mul_cancel₀ hm.ne']
      have hux : ⟪u, x⟫ = ‖x‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hm.ne']
      set θ : ℝ := μ₀ / σ ^ 2
      have hθ : 0 < θ := div_pos hμ₀ hσ2
      have hinv : 0 < hψ.invFun 1 := hψ.invFun_one_pos
      obtain ⟨hef_ν, hlog_ν⟩ := integrable_and_log_integral_exp_inner_unit hu σ θ
      refine le_shiftedRenyiDiv fun μ' hprob hw' ↦ ?_
      rw [renyiDiv_one]
      have h_eps : ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal (μ₀ ^ 2 / (2 * σ ^ 2) - θ * hψ.invFun 1 * ε) ≤
            klDiv μ' (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
        intro ε hε
        obtain ⟨hf_μ', hmean_μ'⟩ :=
          integral_inner_ge_of_orliczWassersteinEDist_le hψ hu σ hw hε hw'
        have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
          (μ := μ') (hf_μ'.const_mul θ) hef_ν
        rw [integral_const_mul, hlog_ν] at hdv
        refine (ENNReal.ofReal_le_ofReal ?_).trans hdv
        have hux_sub : ⟪u, x⟫ - (w + ε) * hψ.invFun 1 = μ₀ - ε * hψ.invFun 1 := by
          rw [hux]
          dsimp only [μ₀, s]
          ring
        rw [hux_sub] at hmean_μ'
        have hθ_mul : θ * (μ₀ - ε * hψ.invFun 1) ≤ θ * ∫ y, ⟪u, y⟫ ∂μ' :=
          mul_le_mul_of_nonneg_left hmean_μ' hθ.le
        have hquad : θ * μ₀ - θ ^ 2 * σ ^ 2 / 2 = μ₀ ^ 2 / (2 * σ ^ 2) := by
          dsimp only [θ]
          field_simp [hσ2.ne']
          ring
        linarith
      rcases eq_or_ne
          (klDiv μ' (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))) ∞ with
        htop | hfin
      · simp [htop]
      · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
        by_contra! hlt
        set K : ℝ := (klDiv μ'
          (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal
        set δ : ℝ := μ₀ ^ 2 / (2 * σ ^ 2) - K
        have hδ : 0 < δ := sub_pos.2 hlt
        have hcoef : 0 < θ * hψ.invFun 1 := mul_pos hθ hinv
        set ε : ℝ := δ / (2 * (θ * hψ.invFun 1))
        have hε : 0 < ε := div_pos hδ (by positivity)
        have hle := (ENNReal.ofReal_le_iff_le_toReal hfin).1 (h_eps ε hε)
        have hcancel : θ * hψ.invFun 1 * ε = δ / 2 := by
          dsimp only [ε]
          field_simp [hcoef.ne']
        linarith

/-- Attainment of the shifted Kullback–Leibler divergence of isotropic Gaussians at the
deterministic radial mean shrinkage $\mathcal{N}(c^* x, \sigma^2 I_d)$ with
$c^* = \max(0, 1 - w\psi^{-1}(1)/\|x\|)$: for any Orlicz function `ψ`, `σ ≠ 0`, and `w ≥ 0`, the
deterministic shift satisfies the Orlicz–Wasserstein budget `≤ ENNReal.ofReal w` and achieves
`shiftedRenyiDiv 1 ψ w`. -/
theorem shiftedRenyiDiv_one_isotropicGaussian_attained {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsOrliczFunction ψ) (x : EuclideanSpace ℝ (Fin d)) {σ w : ℝ} (hσ : σ ≠ 0) (hw : 0 ≤ w) :
    orliczWassersteinEDist ψ
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian ((max 0 (1 - w * hψ.invFun 1 / ‖x‖)) • x)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ ENNReal.ofReal w ∧
      renyiDiv 1
        (multivariateGaussian ((max 0 (1 - w * hψ.invFun 1 / ‖x‖)) • x)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      shiftedRenyiDiv 1 ψ w
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [← shiftedGaussianShrinkage_smul_eq (w * hψ.invFun 1) x]
  refine ⟨orliczWassersteinEDist_deterministicShift_le hψ x σ hw, ?_⟩
  have hcost := renyiDiv_deterministicShift hψ x hσ zero_lt_one hw
  rw [ENNReal.ofReal_one, one_mul] at hcost
  rw [hcost, shiftedRenyiDiv_one_isotropicGaussian hψ x hσ hw]

/-- Resolution of the sub-Gaussian shifted Rényi divergence conjecture at order `q = 1`:
`AltschulerChewiConjectureAt 1` holds across all dimensions `d`, means `x`, standard deviations
`σ > 0`, and shift budgets `w ≥ 0`. -/
theorem altschulerChewiConjectureAt_one : AltschulerChewiConjectureAt 1 := by
  rw [altschulerChewiConjectureAt_iff]
  intro d x σ w hσ hw
  rw [ENNReal.ofReal_one, one_mul,
    shiftedRenyiDiv_one_isotropicGaussian isOrliczFunction_psiOrlicz_two x hσ.ne' hw,
    invFun_psiOrlicz_two_one]

end KLCase

end InformationTheory
