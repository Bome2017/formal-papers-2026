module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_05527.DriftingField

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Drifting Score Identity and Drifting Force Identity

Formalizes Section 3.1 of Pipi Hu, *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann
Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`) under standard Lean axioms.

## Main declarations

- `smul_gradient_log_eq_gradient`: the identity `p(y) • ∇ log p(y) = ∇ p(y)` for every
  differentiable nonnegative density `p`, including at boundary zeros `p(y) = 0`.
- `integral_mul_gradient_coord_eq_neg`, `integral_smul_gradient_eq_neg`: coordinate-wise and
  vector-valued multivariate integration by parts on `EuclideanSpace ℝ (Fin d)` for differentiable
  functions whose product decays along each coordinate line.
- `tendsto_coord_update_atBot_of_tendsto_cocompact`,
  `tendsto_coord_update_atTop_of_tendsto_cocompact`: radial decay at infinity (`cocompact`) implies
  the coordinate-line `atBot` and `atTop` boundary-decay hypotheses.
- `integral_gaussianKernel_mul_sub_eq_sq_smul_integral_score`: the unnormalized integration-by-parts
  score identity (`eq:ibp`).
- `driftingScoreIdentity`, `driftingScoreIdentity_of_tendsto_cocompact`: **Theorem 3.1 (Drifting
  Score Identity)** (`thm:main`, `eq:main-identity`), expressing the population Gaussian drifting
  attraction `V_p^+(x)` as `τ²` times the normalized Gaussian kernel average of the score
  `∇ log p`, under coordinate-line or radial (`cocompact`) boundary decay.
- `driftingForceIdentity`, `driftingForceIdentity_of_tendsto_cocompact`: **Corollary 3.2
  (Drifting Force Identity)** (`cor:decomposition`, `eq:force-attraction`), specializing
  Theorem 3.1 to the Boltzmann density `p_Boltz` and substituting the score–force identity
  `∇ log p_Boltz = F / kBT`, under coordinate-line or radial (`cocompact`) boundary decay.
- `integrable_normalizedWeight_sub_of_hint1`, `integrable_normalizedWeight_score_of_hint2`:
  Bochner integrability bridges for the weighted displacement and weighted score integrands from
  the coordinate-wise integrability hypotheses `hint1` and `hint2`.

## Source correspondence

- `sec:identity`, Theorem `thm:main` (`eq:main-identity`, `eq:ibp`) and Corollary
  `cor:decomposition` (`eq:force-attraction`).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05527

open Filter MeasureTheory
open scoped Topology

section CoordinateCalculus

/-- Coordinate expansion of a vector `v : EuclideanSpace ℝ (Fin d)` in the standard basis
`EuclideanSpace.single i 1`. -/
theorem eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
  ext j
  simp [Pi.single_apply]

/-- The `i`-th coordinate of `gradient f y` on `EuclideanSpace ℝ (Fin d)` equals the directional
derivative `fderiv ℝ f y (EuclideanSpace.single i 1)`. -/
theorem gradient_apply_eq_fderiv_single {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f y i = fderiv ℝ f y (EuclideanSpace.single i 1) := by
  rw [← RCLike.conj_to_real (x := gradient f y i), ← one_mul ((starRingEnd ℝ) _),
    ← EuclideanSpace.inner_single_right, gradient, InnerProductSpace.toDual_symm_apply]

/-- For every differentiable nonnegative function `p : E → ℝ` on a complete real inner product
space, `p y • gradient (fun z ↦ Real.log (p z)) y = gradient p y` holds everywhere, including
at points where `p y = 0` (where `y` is a global minimum of `p`, so `gradient p y = 0`). -/
theorem smul_gradient_log_eq_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E → ℝ} (hp : Differentiable ℝ p) (hp_nonneg : ∀ z, 0 ≤ p z) (y : E) :
    p y • gradient (fun z ↦ Real.log (p z)) y = gradient p y := by
  by_cases hy : p y = 0
  · have hmin : IsLocalMin p y := Filter.Eventually.of_forall fun z ↦ hy ▸ hp_nonneg z
    have hfd : fderiv ℝ p y = 0 := hmin.fderiv_eq_zero
    have hgrad : gradient p y = 0 := by
      rw [gradient, hfd, map_zero]
    rw [hy, zero_smul, hgrad]
  · have hlog : HasFDerivAt (fun z ↦ Real.log (p z)) ((p y)⁻¹ • fderiv ℝ p y) y :=
      (hp y).hasFDerivAt.log hy
    have hgrad_log : gradient (fun z ↦ Real.log (p z)) y = (p y)⁻¹ • gradient p y := by
      rw [gradient, hlog.fderiv, map_smul, ← gradient]
    rw [hgrad_log, smul_smul, mul_inv_cancel₀ hy, one_smul]

/-- Differentiability of the Boltzmann density `boltzmannDensity U kBT Z` for a differentiable
potential energy `U`. -/
theorem differentiable_boltzmannDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ} (hU : Differentiable ℝ U) (kBT Z : ℝ) :
    Differentiable ℝ (boltzmannDensity U kBT Z) := by
  intro x
  have h1 : DifferentiableAt ℝ (fun y ↦ -U y) x := DifferentiableAt.neg (f := U) (hU x)
  have h2 : DifferentiableAt ℝ (fun y ↦ -U y / kBT) x := by
    simpa only [div_eq_mul_inv] using h1.mul_const kBT⁻¹
  exact h2.exp.const_mul Z⁻¹

end CoordinateCalculus

section MultivariateIBP

private noncomputable def coordLineEquiv {d' : ℕ} (i : Fin (d' + 1)) :
    ℝ × (Fin d' → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d' + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ))

private noncomputable def lineVec {d' : ℕ} (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d' + 1)) :=
  WithLp.toLp 2 (i.insertNth t y')

private lemma volume_preserving_coordLineEquiv {d' : ℕ} (i : Fin (d' + 1)) :
    MeasurePreserving (coordLineEquiv i) (volume.prod volume) volume :=
  ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) i).symm).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 1))).symm

private lemma lineVec_eq_add_smul {d' : ℕ} (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    lineVec i y' t = lineVec i y' 0 + t • EuclideanSpace.single i 1 := by
  ext k
  simp only [lineVec, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, smul_eq_mul]
  by_cases hk : k = i
  · subst hk
    simp [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private lemma lineVec_eq_update {d' : ℕ} (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    lineVec i y' t = WithLp.toLp 2 (Function.update (WithLp.ofLp (lineVec i y' 0)) i t) := by
  ext k
  simp only [lineVec]
  by_cases hk : k = i
  · subst hk
    simp [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private lemma hasDerivAt_lineVec {d' : ℕ} (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    HasDerivAt (lineVec i y') (EuclideanSpace.single i 1) t := by
  have h : HasDerivAt (fun s : ℝ ↦ lineVec i y' 0 + s • EuclideanSpace.single i 1)
      ((1 : ℝ) • EuclideanSpace.single i 1) t :=
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add (lineVec i y' 0)
  rw [one_smul] at h
  have hfn : (fun s : ℝ ↦ lineVec i y' 0 + s • EuclideanSpace.single i 1) = lineVec i y' := by
    funext s
    exact (lineVec_eq_add_smul i y' s).symm
  rwa [hfn] at h

private lemma hasDerivAt_comp_lineVec {d' : ℕ} {f : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ}
    (hf : Differentiable ℝ f) (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ f (lineVec i y' s)) (gradient f (lineVec i y' t) i) t := by
  have h1 : HasDerivAt (fun s ↦ f (lineVec i y' s))
      (fderiv ℝ f (lineVec i y' t) (EuclideanSpace.single i 1)) t :=
    (hf (lineVec i y' t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lineVec i y' t)
  rwa [← gradient_apply_eq_fderiv_single] at h1

private lemma hasDerivAt_mul_comp_lineVec {d' : ℕ}
    {f g : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin (d' + 1)) (y' : Fin d' → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (f * g) (lineVec i y' s))
      (gradient f (lineVec i y' t) i * g (lineVec i y' t) +
        f (lineVec i y' t) * gradient g (lineVec i y' t) i) t :=
  (hasDerivAt_comp_lineVec hf i y' t).mul (hasDerivAt_comp_lineVec hg i y' t)

private lemma integral_eq_integral_lineVec {d' : ℕ} (i : Fin (d' + 1))
    {H : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ} (hH : Integrable H volume) :
    ∫ y, H y = ∫ y' : Fin d' → ℝ, ∫ t : ℝ, H (lineVec i y' t) := by
  have hΦ := volume_preserving_coordLineEquiv i
  have hprod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦ H (coordLineEquiv i p))
      (volume.prod volume) :=
    (hΦ.integrable_comp_emb (coordLineEquiv i).measurableEmbedding).mpr hH
  rw [← hΦ.integral_comp', MeasureTheory.integral_prod _ hprod,
    MeasureTheory.integral_integral_swap hprod]
  rfl

private lemma ae_integrable_lineVec {d' : ℕ} (i : Fin (d' + 1))
    {H : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ} (hH : Integrable H volume) :
    ∀ᵐ y' : Fin d' → ℝ ∂volume, Integrable (fun t : ℝ ↦ H (lineVec i y' t)) volume := by
  have hΦ := volume_preserving_coordLineEquiv i
  have hprod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦ H (coordLineEquiv i p))
      (volume.prod volume) :=
    (hΦ.integrable_comp_emb (coordLineEquiv i).measurableEmbedding).mpr hH
  exact hprod.prod_left_ae

/-- **Coordinate-wise integration by parts** on `EuclideanSpace ℝ (Fin d)`: for differentiable
`f, g : EuclideanSpace ℝ (Fin d) → ℝ` whose product `f * g` vanishes at `±∞` along coordinate
line `i` and whose coordinate derivative products are integrable,
`∫ y, f y * gradient g y i = -∫ y, g y * gradient f y i`. -/
theorem integral_mul_gradient_coord_eq_neg {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d)
    (hbot : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ (f * g) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ (f * g) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : Integrable (fun y ↦ f y * gradient g y i))
    (hint2 : Integrable (fun y ↦ g y * gradient f y i)) :
    ∫ y, f y * gradient g y i = -∫ y, g y * gradient f y i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d' =>
    rw [integral_eq_integral_lineVec i hint1, integral_eq_integral_lineVec i hint2, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_lineVec i hint1, ae_integrable_lineVec i hint2] with y' h1 h2
    have h2' : Integrable (fun t : ℝ ↦ gradient f (lineVec i y' t) i * g (lineVec i y' t))
        volume := by
      simpa only [mul_comm] using h2
    have hbot' : Tendsto (fun t : ℝ ↦ (f * g) (lineVec i y' t)) atBot (𝓝 0) := by
      have h0 := hbot (lineVec i y' 0)
      have hfn : (fun t : ℝ ↦ (f * g) (WithLp.toLp 2
          (Function.update (WithLp.ofLp (lineVec i y' 0)) i t))) =
          fun t : ℝ ↦ (f * g) (lineVec i y' t) := by
        funext t
        rw [← lineVec_eq_update]
      rwa [hfn] at h0
    have htop' : Tendsto (fun t : ℝ ↦ (f * g) (lineVec i y' t)) atTop (𝓝 0) := by
      have h0 := htop (lineVec i y' 0)
      have hfn : (fun t : ℝ ↦ (f * g) (WithLp.toLp 2
          (Function.update (WithLp.ofLp (lineVec i y' 0)) i t))) =
          fun t : ℝ ↦ (f * g) (lineVec i y' t) := by
        funext t
        rw [← lineVec_eq_update]
      rwa [hfn] at h0
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (hasDerivAt_mul_comp_lineVec hf hg i y') (h2'.add h1) hbot' htop'
    rw [sub_self, integral_add h2' h1] at hftc
    have hneg : ∫ t : ℝ, f (lineVec i y' t) * gradient g (lineVec i y' t) i =
        -∫ t : ℝ, gradient f (lineVec i y' t) i * g (lineVec i y' t) :=
      eq_neg_of_add_eq_zero_right hftc
    rw [hneg]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring

private lemma integrable_finset_sum_vec {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_vec {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_vec s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Multivariate integration by parts** on `EuclideanSpace ℝ (Fin d)`: for differentiable
`f, g : EuclideanSpace ℝ (Fin d) → ℝ` whose product `f * g` vanishes at `±∞` along every
coordinate axis and whose coordinate derivative products are integrable,
`∫ y, f y • gradient g y = -∫ y, g y • gradient f y`. -/
theorem integral_smul_gradient_eq_neg {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ (f * g) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ (f * g) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d, Integrable (fun y ↦ f y * gradient g y i))
    (hint2 : ∀ i : Fin d, Integrable (fun y ↦ g y * gradient f y i)) :
    ∫ y, f y • gradient g y = -∫ y, g y • gradient f y := by
  have hL : ∫ y, f y • gradient g y =
      ∑ i : Fin d, (∫ y, f y * gradient g y i) • EuclideanSpace.single i 1 := by
    have hfun : (fun y ↦ f y • gradient g y) =
        fun y ↦ ∑ i : Fin d, (f y * gradient g y i) • EuclideanSpace.single i 1 := by
      funext y
      conv_lhs => rw [eq_sum_single (gradient g y)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hfun, integral_finset_sum_vec _ fun i _ ↦ (hint1 i).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_smul_const (fun y ↦ f y * gradient g y i) (EuclideanSpace.single i 1)
  have hR : ∫ y, g y • gradient f y =
      ∑ i : Fin d, (∫ y, g y * gradient f y i) • EuclideanSpace.single i 1 := by
    have hfun : (fun y ↦ g y • gradient f y) =
        fun y ↦ ∑ i : Fin d, (g y * gradient f y i) • EuclideanSpace.single i 1 := by
      funext y
      conv_lhs => rw [eq_sum_single (gradient f y)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hfun, integral_finset_sum_vec _ fun i _ ↦ (hint2 i).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_smul_const (fun y ↦ g y * gradient f y i) (EuclideanSpace.single i 1)
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_gradient_coord_eq_neg hf hg i (hbot i) (htop i) (hint1 i) (hint2 i), neg_smul]

private lemma tendsto_coord_update_cocompact_atBot {d : ℕ} (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))
      atBot (cocompact (EuclideanSpace ℝ (Fin d))) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [Filter.eventually_lt_atBot (-R)] with t ht hmem
  have hle : ‖WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hcoord : ‖t‖ ≤ ‖WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)‖ := by
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)) i
  have hle_neg : -t ≤ R := (neg_le_abs t).trans ((Real.norm_eq_abs t ▸ hcoord).trans hle)
  linarith

private lemma tendsto_coord_update_cocompact_atTop {d : ℕ} (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))
      atTop (cocompact (EuclideanSpace ℝ (Fin d))) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [Filter.eventually_gt_atTop R] with t ht hmem
  have hle : ‖WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hcoord : ‖t‖ ≤ ‖WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)‖ := by
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)) i
  have hle_t : t ≤ R := (le_abs_self t).trans ((Real.norm_eq_abs t ▸ hcoord).trans hle)
  linarith

/-- Radial decay at infinity along the `cocompact` filter implies decay as `t → -∞` along every
coordinate line of `EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_coord_update_atBot_of_tendsto_cocompact {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Tendsto g (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0))
    (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ g (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atBot (𝓝 0) :=
  hg.comp (tendsto_coord_update_cocompact_atBot i y)

/-- Radial decay at infinity along the `cocompact` filter implies decay as `t → +∞` along every
coordinate line of `EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_coord_update_atTop_of_tendsto_cocompact {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Tendsto g (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0))
    (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ g (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atTop (𝓝 0) :=
  hg.comp (tendsto_coord_update_cocompact_atTop i y)

end MultivariateIBP

section DriftingScoreIdentity

/-- **Unnormalized Drifting Score Identity** (`eq:ibp`, Step 2 of Theorem 3.1): for a Gaussian
kernel with nonzero bandwidth `τ` and a differentiable nonnegative density `p` whose product with
`gaussianKernel τ x` decays along each coordinate axis,
`∫ y, (p y * gaussianKernel τ x y) • (y - x) = τ² • ∫ y, (p y * gaussianKernel τ x y) • ∇ log p(y)`.
-/
theorem integral_gaussianKernel_mul_sub_eq_sq_smul_integral_score
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Differentiable ℝ p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (x : EuclideanSpace ℝ (Fin d))
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p y i)) :
    ∫ y, (p y * gaussianKernel τ x y) • (y - x) =
      (τ ^ 2) • ∫ y, (p y * gaussianKernel τ x y) • gradient (fun z ↦ Real.log (p z)) y := by
  have hk_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel τ x z) :=
    fun z ↦ (hasGradientAt_gaussianKernel_right hτ x z).differentiableAt
  have hstep1 : ∫ y, (p y * gaussianKernel τ x y) • (y - x) =
      -(τ ^ 2) • ∫ y, p y • gradient (fun z ↦ gaussianKernel τ x z) y := by
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [mul_smul, gaussianKernel_mul_sub_eq_neg_sq_smul_gradient hτ x y, smul_smul,
      mul_comm (p y), ← smul_smul]
  have hibp : ∫ y, p y • gradient (fun z ↦ gaussianKernel τ x z) y =
      -∫ y, gaussianKernel τ x y • gradient p y :=
    integral_smul_gradient_eq_neg hp hk_diff hbot htop hint1 hint2
  rw [hstep1, hibp, smul_neg, neg_smul, neg_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← smul_gradient_log_eq_gradient hp hp_nonneg y, smul_smul, mul_comm (gaussianKernel τ x y)]

/-- **Drifting Score Identity** (`thm:main`, `eq:main-identity`, Theorem 3.1): for a Gaussian
kernel `k(x, y) = exp(-‖x - y‖² / (2τ²))` (`τ ≠ 0`) and a differentiable nonnegative density `p`
with nonzero partition normalizer `Z_p(x) = ∫ y, p(y) k(x, y) ≠ 0`, boundary decay along every
coordinate axis, and integrable coordinate derivative products, the population attraction field
equals `τ²` times the normalized Gaussian kernel average of the score function `∇ log p`:
`V_p^+(x) = τ² • ∫ y, (p(y) * k̄_p(x, y)) • ∇ log p(y)`. -/
theorem driftingScoreIdentity
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Differentiable ℝ p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (x : EuclideanSpace ℝ (Fin d))
    (hZ : kernelPartition (gaussianKernel τ) p x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p y i)) :
    populationAttraction (gaussianKernel τ) p x =
      (τ ^ 2) • ∫ y, (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
        gradient (fun z ↦ Real.log (p z)) y := by
  set Z := kernelPartition (gaussianKernel τ) p x
  have hLHS : Z • populationAttraction (gaussianKernel τ) p x =
      ∫ y, (p y * gaussianKernel τ x y) • (y - x) := by
    rw [populationAttraction_eq_inv_smul_integral, smul_inv_smul₀ hZ]
  have hRHS : Z • ((τ ^ 2) • ∫ y, (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
      gradient (fun z ↦ Real.log (p z)) y) =
      (τ ^ 2) • ∫ y, (p y * gaussianKernel τ x y) • gradient (fun z ↦ Real.log (p z)) y := by
    rw [smul_comm, ← integral_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [normalizedKernelWeight_def, smul_smul]
    congr 1
    calc Z * (p y * (gaussianKernel τ x y / Z))
        = p y * (gaussianKernel τ x y / Z * Z) := by ring
      _ = p y * gaussianKernel τ x y := by rw [div_mul_cancel₀ _ hZ]
  have hscaled : Z • populationAttraction (gaussianKernel τ) p x =
      Z • ((τ ^ 2) • ∫ y, (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
        gradient (fun z ↦ Real.log (p z)) y) := by
    rw [hLHS, hRHS]
    exact integral_gaussianKernel_mul_sub_eq_sq_smul_integral_score
      hτ hp hp_nonneg x hbot htop hint1 hint2
  have hres := congr_arg (Z⁻¹ • ·) hscaled
  simpa only [inv_smul_smul₀ hZ] using hres

/-- **Drifting Force Identity** (`cor:decomposition`, `eq:force-attraction`, Corollary 3.2):
specializing Theorem 3.1 to the Boltzmann equilibrium density `p_Boltz(y) = Z⁻¹ exp(-U(y) / kBT)`
(`0 < Z`, `Differentiable ℝ U`) and substituting `∇ log p_Boltz(y) = kBT⁻¹ • F(y)` expresses the
Boltzmann population attraction field directly in terms of molecular force labels `F(y) = -∇ U(y)`:
`V_{p_Boltz}^+(x) = τ² • ∫ y, (p_Boltz(y) * k̄_{p_Boltz}(x, y)) • (kBT⁻¹ • F(y))`. -/
theorem driftingForceIdentity
    {d : ℕ} {τ kBT Z : ℝ} (hτ : τ ≠ 0) (hZ : 0 < Z)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Differentiable ℝ U)
    (x : EuclideanSpace ℝ (Fin d))
    (hKp : kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z) x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity U kBT Z * gaussianKernel τ x)
          (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity U kBT Z * gaussianKernel τ x)
          (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦
        boltzmannDensity U kBT Z y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦
        gaussianKernel τ x y * gradient (boltzmannDensity U kBT Z) y i)) :
    populationAttraction (gaussianKernel τ) (boltzmannDensity U kBT Z) x =
      (τ ^ 2) • ∫ y,
        (boltzmannDensity U kBT Z y *
          normalizedKernelWeight (gaussianKernel τ) (boltzmannDensity U kBT Z) x y) •
        (kBT⁻¹ • molecularForce U y) := by
  have hp_diff : Differentiable ℝ (boltzmannDensity U kBT Z) :=
    differentiable_boltzmannDensity hU kBT Z
  have hp_nonneg : ∀ y, 0 ≤ boltzmannDensity U kBT Z y :=
    fun y ↦ (boltzmannDensity_pos hZ y).le
  rw [driftingScoreIdentity hτ hp_diff hp_nonneg x hKp hbot htop hint1 hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [gradient_log_boltzmannDensity (hU y) hZ]

/-- **Drifting Score Identity** under radial boundary decay at infinity (`cocompact`): if
`y ↦ p y * gaussianKernel τ x y` tends to `0` along `cocompact (EuclideanSpace ℝ (Fin d))`,
then the population attraction field equals `τ²` times the normalized Gaussian kernel average
of the score function `∇ log p`. -/
theorem driftingScoreIdentity_of_tendsto_cocompact
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Differentiable ℝ p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (x : EuclideanSpace ℝ (Fin d))
    (hZ : kernelPartition (gaussianKernel τ) p x ≠ 0)
    (hdecay : Tendsto (fun y ↦ p y * gaussianKernel τ x y)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p y i)) :
    populationAttraction (gaussianKernel τ) p x =
      (τ ^ 2) • ∫ y, (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
        gradient (fun z ↦ Real.log (p z)) y :=
  driftingScoreIdentity hτ hp hp_nonneg x hZ
    (tendsto_coord_update_atBot_of_tendsto_cocompact hdecay)
    (tendsto_coord_update_atTop_of_tendsto_cocompact hdecay)
    hint1 hint2

/-- **Drifting Force Identity** (`cor:decomposition`, `eq:force-attraction`, Corollary 3.2) under
radial boundary decay at infinity (`cocompact`): specializing
`driftingScoreIdentity_of_tendsto_cocompact` to `boltzmannDensity U kBT Z`. -/
theorem driftingForceIdentity_of_tendsto_cocompact
    {d : ℕ} {τ kBT Z : ℝ} (hτ : τ ≠ 0) (hZ : 0 < Z)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : Differentiable ℝ U)
    (x : EuclideanSpace ℝ (Fin d))
    (hKp : kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z) x ≠ 0)
    (hdecay : Tendsto (fun y ↦ boltzmannDensity U kBT Z y * gaussianKernel τ x y)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦
        boltzmannDensity U kBT Z y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦
        gaussianKernel τ x y * gradient (boltzmannDensity U kBT Z) y i)) :
    populationAttraction (gaussianKernel τ) (boltzmannDensity U kBT Z) x =
      (τ ^ 2) • ∫ y,
        (boltzmannDensity U kBT Z y *
          normalizedKernelWeight (gaussianKernel τ) (boltzmannDensity U kBT Z) x y) •
        (kBT⁻¹ • molecularForce U y) :=
  driftingForceIdentity hτ hZ hU x hKp
    (tendsto_coord_update_atBot_of_tendsto_cocompact hdecay)
    (tendsto_coord_update_atTop_of_tendsto_cocompact hdecay)
    hint1 hint2

/-- Coordinate-wise integrability of `y ↦ p y * (∇_y k(x, y))_i` for a Gaussian kernel with
nonzero bandwidth `τ` implies Bochner integrability of the weighted displacement integrand
`y ↦ (p y * k̄_p(x, y)) • (y - x)`. -/
theorem integrable_normalizedWeight_sub_of_hint1
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p y * gradient (fun z ↦ gaussianKernel τ x z) y i)) :
    Integrable
      (fun y ↦ (p y * normalizedKernelWeight (gaussianKernel τ) p x y) • (y - x)) := by
  have hvec : Integrable (fun y ↦ p y • gradient (fun z ↦ gaussianKernel τ x z) y) := by
    have hfun : (fun y ↦ p y • gradient (fun z ↦ gaussianKernel τ x z) y) =
        fun y ↦ ∑ i : Fin d,
          (p y * gradient (fun z ↦ gaussianKernel τ x z) y i) • EuclideanSpace.single i 1 := by
      funext y
      conv_lhs => rw [eq_sum_single (gradient (fun z ↦ gaussianKernel τ x z) y)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hfun]
    exact integrable_finset_sum_vec _ fun i _ ↦ (hint1 i).smul_const _
  have hscaled : Integrable
      (fun y ↦ ((kernelPartition (gaussianKernel τ) p x)⁻¹ * -(τ ^ 2)) •
        (p y • gradient (fun z ↦ gaussianKernel τ x z) y)) :=
    hvec.smul ((kernelPartition (gaussianKernel τ) p x)⁻¹ * -(τ ^ 2))
  have hfun : (fun y ↦ (p y * normalizedKernelWeight (gaussianKernel τ) p x y) • (y - x)) =
      fun y ↦ ((kernelPartition (gaussianKernel τ) p x)⁻¹ * -(τ ^ 2)) •
        (p y • gradient (fun z ↦ gaussianKernel τ x z) y) := by
    funext y
    rw [normalizedKernelWeight_def, div_eq_inv_mul,
      show p y * ((kernelPartition (gaussianKernel τ) p x)⁻¹ * gaussianKernel τ x y) =
        (kernelPartition (gaussianKernel τ) p x)⁻¹ * (p y * gaussianKernel τ x y) by ring,
      mul_smul, mul_smul, gaussianKernel_mul_sub_eq_neg_sq_smul_gradient hτ x y,
      smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rwa [hfun]

/-- Coordinate-wise integrability of `y ↦ k(x, y) * (∇ p(y))_i` for a differentiable nonnegative
density `p` implies Bochner integrability of the weighted score integrand
`y ↦ (p y * k̄_p(x, y)) • ∇ log p(y)`. -/
theorem integrable_normalizedWeight_score_of_hint2
    {d : ℕ} {τ : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Differentiable ℝ p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (x : EuclideanSpace ℝ (Fin d))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p y i)) :
    Integrable
      (fun y ↦ (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
        gradient (fun z ↦ Real.log (p z)) y) := by
  have hvec : Integrable (fun y ↦ gaussianKernel τ x y • gradient p y) := by
    have hfun : (fun y ↦ gaussianKernel τ x y • gradient p y) =
        fun y ↦ ∑ i : Fin d,
          (gaussianKernel τ x y * gradient p y i) • EuclideanSpace.single i 1 := by
      funext y
      conv_lhs => rw [eq_sum_single (gradient p y)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hfun]
    exact integrable_finset_sum_vec _ fun i _ ↦ (hint2 i).smul_const _
  have hscaled : Integrable
      (fun y ↦ (kernelPartition (gaussianKernel τ) p x)⁻¹ •
        (gaussianKernel τ x y • gradient p y)) :=
    hvec.smul (kernelPartition (gaussianKernel τ) p x)⁻¹
  have hfun : (fun y ↦ (p y * normalizedKernelWeight (gaussianKernel τ) p x y) •
        gradient (fun z ↦ Real.log (p z)) y) =
      fun y ↦ (kernelPartition (gaussianKernel τ) p x)⁻¹ •
        (gaussianKernel τ x y • gradient p y) := by
    funext y
    rw [normalizedKernelWeight_def, div_eq_inv_mul,
      show p y * ((kernelPartition (gaussianKernel τ) p x)⁻¹ * gaussianKernel τ x y) =
        (kernelPartition (gaussianKernel τ) p x)⁻¹ * (gaussianKernel τ x y * p y) by ring,
      mul_smul, mul_smul, smul_gradient_log_eq_gradient hp hp_nonneg y]
  rwa [hfun]

end DriftingScoreIdentity

end Papers.arxiv_2603_05527
