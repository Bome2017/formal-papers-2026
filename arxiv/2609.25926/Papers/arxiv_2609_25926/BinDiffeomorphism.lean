module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jeschke, Dirk Lorenz, "Enhanced
   attenuation modelling for multispectral computed tomography", arXiv:2609.25926,
   https://arxiv.org/abs/2609.25926, DOI: https://doi.org/10.1007/s11220-026-00873-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2609_25926.ForwardModel

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Global Diffeomorphism of the Ideal Bin-Reading Map

This module formalizes Theorem 3.1 (`theo:diffeomorph_ideal`) of the paper: under the ideal-bin
assumption where each detector bin $b$ has nonzero sensitivity on $I_i$ if and only if $b = i$,
the bin-reading map $\Psi : \mathbb{R}^n \to \mathbb{R}_{>0}^n$ is a global $C^1$-diffeomorphism.

The proof passes to $\ln \circ \Psi : \mathbb{R}^n \to \mathbb{R}^n$, computes its diagonal
Fréchet derivative and Jacobian determinant bound, establishes $C^1$ regularity and properness,
applies the finite-dimensional Hadamard global inverse function theorem, and composes with the
coordinatewise exponential diffeomorphism $\mathbb{R}^n \simeq_{C^k} \mathbb{R}_{>0}^n$.
All results are proved under standard Lean axioms.

## Main declarations

- `positiveOrthant`, `expPositiveOrthantDiffeomorph`: the open positive orthant
  $\mathbb{R}_{>0}^n \subset \mathbb{R}^n$ and its $C^k$ exponential diffeomorphism from
  $\mathbb{R}^n$.
- `logBinReading`: componentwise logarithm $\ln \circ \Psi$ of `binReading`.
- `binReading_eq_diag_of_diag`, `hasFDerivAt_logBinReading_of_diag`,
  `fderiv_logBinReading_matrix_eq_diagonal`, `logBinReading_diag_deriv_le`,
  `abs_det_fderiv_logBinReading_ge`, `contDiff_one_logBinReading_of_diag`,
  `isInvertible_fderiv_logBinReading_of_diag`, `isProperMap_logBinReading_of_diag`,
  `isContDiffDiffeomorph_logBinReading_of_diag`: ideal-bin $C^1$ derivative, determinant bound,
  properness, and global diffeomorphism of $\ln \circ \Psi$.
- `binReadingDiffeomorph`, `theo_diffeomorph_ideal`: bundled $C^1$ diffeomorphism
  $\mathbb{R}^n \simeq_{C^1} \mathbb{R}_{>0}^n$ realizing `binReading`, and Theorem 3.1.

## Source correspondence

- `article_revised.tex`:
  - `sec:bin-sino-decomp`, `theo:diffeomorph_ideal` (lines 454-472).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25926

open MeasureTheory Set Filter Matrix TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### Positive Orthant and Coordinatewise Exponential Diffeomorphism -/

section PositiveOrthant

/-- The positive orthant $\mathbb{R}_{>0}^n \subset \mathbb{R}^n$ as an open subset. -/
def positiveOrthant (n : ℕ) : Opens (Fin n → ℝ) where
  carrier := {y : Fin n → ℝ | ∀ i : Fin n, 0 < y i}
  is_open' := by
    have hcarrier : {y : Fin n → ℝ | ∀ i : Fin n, 0 < y i} =
        ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioi 0 := by
      ext y; simp
    rw [hcarrier]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Underlying set of `positiveOrthant`. -/
lemma positiveOrthant_def (n : ℕ) :
    (positiveOrthant n : Set (Fin n → ℝ)) = {y : Fin n → ℝ | ∀ i : Fin n, 0 < y i} := by
  unfold positiveOrthant; rfl

/-- Membership characterization for `positiveOrthant`. -/
@[simp] lemma mem_positiveOrthant {n : ℕ} {y : Fin n → ℝ} :
    y ∈ positiveOrthant n ↔ ∀ i : Fin n, 0 < y i := by
  unfold positiveOrthant; rfl

/-- Coordinatewise exponential diffeomorphism $\mathbb{R}^n \simeq_{C^k} \mathbb{R}_{>0}^n$
for arbitrary smoothness order $k : \mathbb{N}\infty\omega$. -/
def expPositiveOrthantDiffeomorph (n : ℕ) (k : ℕ∞ω) :
    (Fin n → ℝ) ≃ₘ^k⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ positiveOrthant n where
  toFun x := ⟨fun i ↦ Real.exp (x i), mem_positiveOrthant.2 fun i ↦ Real.exp_pos (x i)⟩
  invFun y := fun i ↦ Real.log (y.1 i)
  left_inv x := by
    ext i
    exact Real.log_exp (x i)
  right_inv y := by
    ext i
    exact Real.exp_log ((mem_positiveOrthant.1 y.2) i)
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (positiveOrthant n) _]
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi' fun i ↦ ?_
    exact Real.contDiff_exp.comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff
  contMDiff_invFun y := by
    refine (contMDiffAt_subtype_iff
      (f := fun z : Fin n → ℝ ↦ fun i ↦ Real.log (z i))).mpr ?_
    rw [contMDiffAt_iff_contDiffAt]
    refine contDiffAt_pi' fun i ↦ ?_
    have hlog : ContDiffAt ℝ k Real.log (y.1 i) :=
      Real.contDiffAt_log.mpr ((mem_positiveOrthant.1 y.2) i).ne'
    exact hlog.comp y.1
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff.contDiffAt

/-- Function-level unfolding of `expPositiveOrthantDiffeomorph`. -/
lemma expPositiveOrthantDiffeomorph_def (n : ℕ) (k : ℕ∞ω) :
    ⇑(expPositiveOrthantDiffeomorph n k) = fun x ↦
      ⟨fun i ↦ Real.exp (x i), mem_positiveOrthant.2 fun i ↦ Real.exp_pos (x i)⟩ := by
  unfold expPositiveOrthantDiffeomorph; rfl

/-- Pointwise evaluation of the ambient coercion of `expPositiveOrthantDiffeomorph`. -/
@[simp] lemma coe_expPositiveOrthantDiffeomorph_apply (n : ℕ) (k : ℕ∞ω) (x : Fin n → ℝ) :
    (expPositiveOrthantDiffeomorph n k x : Fin n → ℝ) = fun i ↦ Real.exp (x i) := by
  unfold expPositiveOrthantDiffeomorph; rfl

/-- Pointwise evaluation of the inverse of `expPositiveOrthantDiffeomorph`. -/
@[simp] lemma expPositiveOrthantDiffeomorph_symm_apply (n : ℕ) (k : ℕ∞ω)
    (y : positiveOrthant n) :
    (expPositiveOrthantDiffeomorph n k).symm y = fun i ↦ Real.log (y.1 i) := by
  unfold expPositiveOrthantDiffeomorph; rfl

end PositiveOrthant

/-! ### Componentwise Logarithm of `binReading` and Ideal-Bin Analysis -/

section LogBinReadingDefs

/-- Componentwise logarithm $\ln \circ \Psi$ of the bin-reading map. -/
def logBinReading {n : ℕ} (c : ℝ) (E : Fin (n + 1) → ℝ) (s : Fin n → ℝ → ℝ)
    (v : Fin n → ℝ) (b : Fin n) : ℝ :=
  Real.log (binReading c E s v b)

/-- Function-level unfolding of `logBinReading`. -/
lemma logBinReading_def {n : ℕ} (c : ℝ) (E : Fin (n + 1) → ℝ) (s : Fin n → ℝ → ℝ) :
    logBinReading c E s = fun v b ↦ Real.log (binReading c E s v b) := by
  unfold logBinReading; rfl

/-- Pointwise evaluation of `logBinReading`. -/
@[simp] lemma logBinReading_apply {n : ℕ} (c : ℝ) (E : Fin (n + 1) → ℝ) (s : Fin n → ℝ → ℝ)
    (v : Fin n → ℝ) (b : Fin n) :
    logBinReading c E s v b = Real.log (binReading c E s v b) := by
  unfold logBinReading; rfl

end LogBinReadingDefs

section IdealBinPrivateHelpers

private lemma spectralInterval_pos_of_mem {n : ℕ} {E : Fin (n + 1) → ℝ} (hE : StrictMono E)
    (hE_pos : 0 < E 0) (i : Fin n) {x : ℝ} (hx : x ∈ spectralInterval E i) : 0 < x := by
  rw [mem_spectralInterval] at hx
  exact lt_of_lt_of_le (lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))) hx.1

private lemma exists_bound_rpow_on_spectralInterval {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (b : Fin n) :
    ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ x ∈ spectralInterval E b, ‖x ^ (-c)‖ ≤ Mp := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-c)) (Set.Icc (E b.castSucc) (E b.succ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (lt_of_lt_of_le hE_pos ((hE.monotone (Fin.zero_le _)).trans hx.1)).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rw [mem_spectralInterval] at hx
  exact (hM₀ x ⟨hx.1, hx.2.le⟩).trans (le_max_left _ _)

private lemma rpow_mul_exp_le_of_mem_ball {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ} (b : Fin n)
    {Mp : ℝ} (hMp_nn : 0 ≤ Mp) (hMp : ∀ x ∈ spectralInterval E b, ‖x ^ (-c)‖ ≤ Mp)
    {t₀ t : ℝ} (ht : t ∈ Metric.ball t₀ 1) {x : ℝ} (hx : x ∈ spectralInterval E b) :
    |x ^ (-c)| * Real.exp (-x ^ (-c) * t) ≤ Mp * Real.exp (Mp * (|t₀| + 1)) := by
  have ht_abs : |t| ≤ |t₀| + 1 := by
    have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht
    calc
      |t| = |(t - t₀) + t₀| := by ring_nf
      _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
      _ ≤ |t₀| + 1 := by linarith
  have hpow_abs : |x ^ (-c)| ≤ Mp := by simpa [Real.norm_eq_abs] using hMp x hx
  have hexp_le : Real.exp (-x ^ (-c) * t) ≤ Real.exp (Mp * (|t₀| + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      -x ^ (-c) * t ≤ |-x ^ (-c) * t| := le_abs_self _
      _ = |x ^ (-c)| * |t| := by rw [abs_mul, abs_neg]
      _ ≤ Mp * (|t₀| + 1) := mul_le_mul hpow_abs ht_abs (abs_nonneg _) hMp_nn
  exact mul_le_mul hpow_abs hexp_le (Real.exp_pos _).le hMp_nn

private lemma hasDerivAt_spectralInterval_exp {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (b : Fin n) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (spectralInterval E b)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t))
      (-(∫ x in spectralInterval E b, g x * x ^ (-c) * Real.exp (-x ^ (-c) * t₀))) t₀ := by
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_rpow_on_spectralInterval c hE hE_pos b
  let K : ℝ := Mp * (|t₀| + 1)
  let bound : ℝ → ℝ := fun x ↦ |g x| * (Mp * Real.exp K)
  let F : ℝ → ℝ → ℝ := fun t x ↦ g x * Real.exp (-x ^ (-c) * t)
  let F' : ℝ → ℝ := fun x ↦ -(g x * x ^ (-c) * Real.exp (-x ^ (-c) * t₀))
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (F t) (volume.restrict (spectralInterval E b)) :=
    Eventually.of_forall fun t ↦
      (integrableOn_spectralInterval_mul_exp c t hE hE_pos b hg_int).aestronglyMeasurable
  have hF_int : Integrable (F t₀) (volume.restrict (spectralInterval E b)) :=
    integrableOn_spectralInterval_mul_exp c t₀ hE hE_pos b hg_int
  have hF'_int : Integrable F' (volume.restrict (spectralInterval E b)) :=
    (integrableOn_spectralInterval_mul_rpow_mul_exp c (-c) t₀ hE hE_pos b hg_int).neg
  have hderiv_pt : ∀ x t : ℝ,
      HasDerivAt (fun u ↦ F u x) (-(g x * x ^ (-c) * Real.exp (-x ^ (-c) * t))) t := by
    intro x t
    have hlin : HasDerivAt (fun u : ℝ ↦ -x ^ (-c) * u) (-x ^ (-c)) t := by
      simpa using (hasDerivAt_id t).const_mul (-x ^ (-c))
    exact (((Real.hasDerivAt_exp (-x ^ (-c) * t)).comp t hlin).const_mul (g x)).congr_deriv
      (by ring)
  have hlip : ∀ᵐ x ∂(volume.restrict (spectralInterval E b)),
      LipschitzOnWith (Real.nnabs (bound x)) (fun t ↦ F t x) (Metric.ball t₀ 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_spectralInterval E b)] with x hx
    rw [lipschitzOnWith_iff_norm_sub_le]
    have hbound_nn : 0 ≤ bound x := by dsimp only [bound]; positivity
    rw [Real.coe_nnabs, abs_of_nonneg hbound_nn]
    intro t₁ ht₁ t₂ ht₂
    have hsub := (convex_ball t₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ F t x) (fun t _ ↦ (hderiv_pt x t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (rpow_mul_exp_le_of_mem_ball c b hMp_nn hMp ht hx) (abs_nonneg _))
      ht₂ ht₁
    simpa only [norm_sub_rev, Real.norm_eq_abs] using hsub
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds t₀ one_pos) hF_meas hF_int hF'_int.aestronglyMeasurable
    hlip (hg_int.norm.mul_const (Mp * Real.exp K))
    (Eventually.of_forall fun x ↦ hderiv_pt x t₀)).2
  rw [integral_neg] at hmain
  exact hmain

private lemma continuous_spectralInterval_rpow_mul_exp {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (b : Fin n) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (spectralInterval E b)) :
    Continuous
      (fun t : ℝ ↦ ∫ x in spectralInterval E b, g x * x ^ (-c) * Real.exp (-x ^ (-c) * t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_rpow_on_spectralInterval c hE hE_pos b
  let bound : ℝ → ℝ := fun x ↦ |g x| * (Mp * Real.exp (Mp * (|t₀| + 1)))
  refine MeasureTheory.continuousAt_of_dominated (μ := volume.restrict (spectralInterval E b))
    (bound := bound) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t ↦
      (integrableOn_spectralInterval_mul_rpow_mul_exp c (-c) t hE hE_pos b
        hg_int).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    filter_upwards [ae_restrict_mem (measurableSet_spectralInterval E b)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_exp_le_of_mem_ball c b hMp_nn hMp ht hx) (abs_nonneg _)
  · exact hg_int.norm.mul_const _
  · exact Eventually.of_forall fun x ↦ by fun_prop

private lemma rpow_mul_abs_le_abs_log_spectralInterval {n : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (b : Fin n) {g : ℝ → ℝ}
    (hg_nonneg : ∀ x ∈ spectralInterval E b, 0 ≤ g x)
    (hg_int : IntegrableOn g (spectralInterval E b))
    (hg_ne : (∫ x in spectralInterval E b, g x) ≠ 0) (t : ℝ) :
    E b.succ ^ (-c) * |t| ≤
      |Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t))| +
        |Real.log (∫ x in spectralInterval E b, g x)| := by
  have hI0_pos : 0 < ∫ x in spectralInterval E b, g x := by
    have h := integral_spectralInterval_mul_exp_pos c 0 hE hE_pos hg_nonneg hg_int hg_ne
    simpa using h
  have hIt_pos : 0 < ∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t) :=
    integral_spectralInterval_mul_exp_pos c t hE hE_pos hg_nonneg hg_int hg_ne
  have hIt_int : IntegrableOn (fun x ↦ g x * Real.exp (-x ^ (-c) * t)) (spectralInterval E b) :=
    integrableOn_spectralInterval_mul_exp c t hE hE_pos b hg_int
  rcases le_total 0 t with ht_nn | ht_np
  · have hmono : (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)) ≤
        Real.exp (-E b.succ ^ (-c) * t) * ∫ x in spectralInterval E b, g x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hIt_int (hg_int.const_mul _)
        (measurableSet_spectralInterval E b) fun x hx ↦ ?_
      have hpow := (exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos b hx).2.1
      have hexp : Real.exp (-x ^ (-c) * t) ≤ Real.exp (-E b.succ ^ (-c) * t) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      calc
        g x * Real.exp (-x ^ (-c) * t) ≤ g x * Real.exp (-E b.succ ^ (-c) * t) :=
          mul_le_mul_of_nonneg_left hexp (hg_nonneg x hx)
        _ = Real.exp (-E b.succ ^ (-c) * t) * g x := mul_comm _ _
    have hlog_le : Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)) ≤
        -E b.succ ^ (-c) * t + Real.log (∫ x in spectralInterval E b, g x) := by
      have hle := Real.log_le_log hIt_pos hmono
      rwa [Real.log_mul (Real.exp_pos _).ne' hI0_pos.ne', Real.log_exp] at hle
    rw [abs_of_nonneg ht_nn]
    calc
      E b.succ ^ (-c) * t ≤
          Real.log (∫ x in spectralInterval E b, g x) -
            Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)) := by
        linarith
      _ ≤ |Real.log (∫ x in spectralInterval E b, g x)| +
            |Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t))| := by
        linarith [le_abs_self (Real.log (∫ x in spectralInterval E b, g x)),
          neg_le_abs (Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)))]
      _ = |Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t))| +
            |Real.log (∫ x in spectralInterval E b, g x)| := add_comm _ _
  · have hmono : Real.exp (-E b.succ ^ (-c) * t) * (∫ x in spectralInterval E b, g x) ≤
        ∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg_int.const_mul _) hIt_int
        (measurableSet_spectralInterval E b) fun x hx ↦ ?_
      have hpow := (exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos b hx).2.1
      have hexp : Real.exp (-E b.succ ^ (-c) * t) ≤ Real.exp (-x ^ (-c) * t) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      calc
        Real.exp (-E b.succ ^ (-c) * t) * g x = g x * Real.exp (-E b.succ ^ (-c) * t) :=
          mul_comm _ _
        _ ≤ g x * Real.exp (-x ^ (-c) * t) := mul_le_mul_of_nonneg_left hexp (hg_nonneg x hx)
    have hlog_le : -E b.succ ^ (-c) * t + Real.log (∫ x in spectralInterval E b, g x) ≤
        Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)) := by
      have hpos_lhs : 0 < Real.exp (-E b.succ ^ (-c) * t) * ∫ x in spectralInterval E b, g x :=
        mul_pos (Real.exp_pos _) hI0_pos
      have hle := Real.log_le_log hpos_lhs hmono
      rwa [Real.log_mul (Real.exp_pos _).ne' hI0_pos.ne', Real.log_exp] at hle
    rw [abs_of_nonpos ht_np]
    calc
      E b.succ ^ (-c) * (-t) = -E b.succ ^ (-c) * t := by ring
      _ ≤ Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)) -
            Real.log (∫ x in spectralInterval E b, g x) := by linarith
      _ ≤ |Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t))| +
            |Real.log (∫ x in spectralInterval E b, g x)| := by
        have h1 := le_abs_self
          (Real.log (∫ x in spectralInterval E b, g x * Real.exp (-x ^ (-c) * t)))
        have h2 := neg_le_abs (Real.log (∫ x in spectralInterval E b, g x))
        linarith

end IdealBinPrivateHelpers

/-! ### Diagonal Reduction, Derivative, Jacobian Bound, Properness, and Theorem 3.1 -/

section IdealBinDiffeomorphism

/-- Under the ideal-bin condition $\int_{I_i} s_b(E)\,dE \neq 0 \iff b = i$, each component
`binReading c E s v b` reduces to the single integral over `spectralInterval E b`. -/
theorem binReading_eq_diag_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ) (b : Fin n)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    binReading c E s v b =
      ∫ x in spectralInterval E b, s b x * Real.exp (-x ^ (-c) * v b) := by
  rw [binReading_apply, Finset.sum_eq_single b]
  · intro i _ hib
    have hzero : (∫ x in spectralInterval E i, s b x) = 0 := by
      by_contra hne
      exact hib ((hs_diag b i).1 hne).symm
    exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg b i) (hs_int b i) hzero
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- Positivity of every component `binReading c E s v b` under the ideal-bin assumption. -/
theorem binReading_pos_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ} (hE : StrictMono E)
    (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ) (b : Fin n)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    0 < binReading c E s v b :=
  binReading_pos c hE hE_pos v (hs_nonneg b) (hs_int b) ⟨b, (hs_diag b b).2 rfl⟩

/-- Fréchet differentiability of the $b$-th coordinate $w \mapsto \ln \Psi_b(w)$ under the
ideal-bin assumption. -/
theorem hasFDerivAt_logBinReading_coord_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ) (b : Fin n)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    HasFDerivAt (fun w ↦ logBinReading c E s w b)
      ((-(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b)) /
          binReading c E s v b) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b)
      v := by
  let φ : ℝ → ℝ := fun t ↦ ∫ x in spectralInterval E b, s b x * Real.exp (-x ^ (-c) * t)
  have hφ_deriv : HasDerivAt φ
      (-(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b))) (v b) :=
    hasDerivAt_spectralInterval_exp c hE hE_pos b (hs_int b b) (v b)
  have hφ_pos : 0 < φ (v b) := by
    dsimp only [φ]
    rw [← binReading_eq_diag_of_diag c v b hs_nonneg hs_int hs_diag]
    exact binReading_pos_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag
  have hlog : HasDerivAt (fun t ↦ Real.log (φ t))
      ((φ (v b))⁻¹ *
        (-(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b))))
      (v b) :=
    (Real.hasDerivAt_log hφ_pos.ne').comp (v b) hφ_deriv
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b).hasFDerivAt
    (x := v)
  have hcomp := hlog.comp_hasFDerivAt v hproj
  have heq : (fun t ↦ Real.log (φ t)) ∘
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b) =
      fun w ↦ logBinReading c E s w b := by
    ext w
    change Real.log (φ (w b)) = logBinReading c E s w b
    rw [logBinReading_apply, binReading_eq_diag_of_diag c w b hs_nonneg hs_int hs_diag]
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [binReading_eq_diag_of_diag c v b hs_nonneg hs_int hs_diag]
  ring

/-- Fréchet derivative of `logBinReading c E s` at `v` under the ideal-bin assumption. -/
theorem hasFDerivAt_logBinReading_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    HasFDerivAt (logBinReading c E s)
      (ContinuousLinearMap.pi fun b ↦
        (-(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b)) /
            binReading c E s v b) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b)
      v :=
  hasFDerivAt_pi.2 fun b ↦
    hasFDerivAt_logBinReading_coord_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag

/-- The Jacobian matrix of `logBinReading c E s` at `v` is diagonal under the ideal-bin
condition. -/
theorem fderiv_logBinReading_matrix_eq_diagonal {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    (Matrix.of fun b i ↦ fderiv ℝ (fun w ↦ logBinReading c E s w b) v (Pi.single i 1)) =
      Matrix.diagonal fun b ↦
        -(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b)) /
          binReading c E s v b := by
  ext b i
  have hf := (hasFDerivAt_logBinReading_coord_of_diag c hE hE_pos v b
    hs_nonneg hs_int hs_diag).fderiv
  rw [Matrix.of_apply, hf]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hbi : b = i
  · subst hbi; simp
  · simp [hbi]

/-- Upper bound $J(\ln \Psi)_{b,b} \le -E_{b+1}^{-c}$ on each diagonal Jacobian entry. -/
theorem logBinReading_diag_deriv_le {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ) (b : Fin n)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    fderiv ℝ (fun w ↦ logBinReading c E s w b) v (Pi.single b 1) ≤ -(E b.succ ^ (-c)) := by
  have hf := (hasFDerivAt_logBinReading_coord_of_diag c hE hE_pos v b
    hs_nonneg hs_int hs_diag).fderiv
  rw [hf]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  have hΨ_pos : 0 < binReading c E s v b :=
    binReading_pos_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag
  have hΨ_eq : binReading c E s v b =
      ∫ x in spectralInterval E b, s b x * Real.exp (-x ^ (-c) * v b) :=
    binReading_eq_diag_of_diag c v b hs_nonneg hs_int hs_diag
  have hmono : E b.succ ^ (-c) * binReading c E s v b ≤
      ∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b) := by
    rw [hΨ_eq, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_spectralInterval_mul_exp c (v b) hE hE_pos b (hs_int b b)).const_mul _)
      (integrableOn_spectralInterval_mul_rpow_mul_exp c (-c) (v b) hE hE_pos b (hs_int b b))
      (measurableSet_spectralInterval E b) fun x hx ↦ ?_
    have hpow := (exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos b hx).2.1
    calc
      E b.succ ^ (-c) * (s b x * Real.exp (-x ^ (-c) * v b)) =
          s b x * E b.succ ^ (-c) * Real.exp (-x ^ (-c) * v b) := by ring
      _ ≤ s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b) := by
          gcongr
          exact hs_nonneg b b x hx
  rw [div_le_iff₀ hΨ_pos]
  linarith

/-- Uniform lower bound $|\det J(\ln \Psi)(v)| \ge \prod_{i} E_{i+1}^{-c}$ on the Jacobian
determinant. -/
theorem abs_det_fderiv_logBinReading_ge {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    ∏ i : Fin n, E i.succ ^ (-c) ≤
      |(Matrix.of fun b i ↦
          fderiv ℝ (fun w ↦ logBinReading c E s w b) v (Pi.single i 1)).det| := by
  have hmat := fderiv_logBinReading_matrix_eq_diagonal c hE hE_pos v hs_nonneg hs_int hs_diag
  rw [hmat, Matrix.det_diagonal, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun b _ ↦ ?_) (fun b _ ↦ ?_)
  · have hEb_pos : 0 < E b.succ :=
      lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))
    exact (Real.rpow_pos_of_pos hEb_pos (-c)).le
  · have hle := logBinReading_diag_deriv_le hc hE hE_pos v b hs_nonneg hs_int hs_diag
    have hf := (hasFDerivAt_logBinReading_coord_of_diag c hE hE_pos v b
      hs_nonneg hs_int hs_diag).fderiv
    rw [hf] at hle
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] at hle
    exact le_trans (by linarith) (neg_le_abs _)

/-- Continuous differentiability ($C^1$) of `logBinReading c E s` under the ideal-bin
assumption. -/
theorem contDiff_one_logBinReading_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    ContDiff ℝ (1 : ℕ∞ω) (logBinReading c E s) := by
  refine contDiff_pi' fun b ↦ ?_
  let φ : ℝ → ℝ := fun t ↦ ∫ x in spectralInterval E b, s b x * Real.exp (-x ^ (-c) * t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (-(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * t))) t :=
    fun t ↦ hasDerivAt_spectralInterval_exp c hE hE_pos b (hs_int b b) t
  have hφ_c1 : ContDiff ℝ (1 : ℕ∞ω) φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv φ =
        fun t ↦ -(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * t)) :=
      funext fun t ↦ (hφ_deriv t).deriv
    rw [hderiv_eq]
    exact (continuous_spectralInterval_rpow_mul_exp c hE hE_pos b (hs_int b b)).neg
  have hlogφ : ContDiff ℝ (1 : ℕ∞ω) (fun t ↦ Real.log (φ t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hφ_pos : 0 < φ t :=
      integral_spectralInterval_mul_exp_pos c t hE hE_pos (hs_nonneg b b) (hs_int b b)
        ((hs_diag b b).2 rfl)
    exact (Real.contDiffAt_log.mpr hφ_pos.ne').comp t hφ_c1.contDiffAt
  have heq : (fun v : Fin n → ℝ ↦ logBinReading c E s v b) =
      (fun t ↦ Real.log (φ t)) ∘
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b) := by
    ext v
    exact (congrArg Real.log (binReading_eq_diag_of_diag c v b hs_nonneg hs_int hs_diag))
  rw [heq]
  exact hlogφ.comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b).contDiff

/-- Invertibility of the Fréchet derivative of `logBinReading c E s` at every point `v`. -/
theorem isInvertible_fderiv_logBinReading_of_diag {n : ℕ} (c : ℝ) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ} (v : Fin n → ℝ)
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    (fderiv ℝ (logBinReading c E s) v).IsInvertible := by
  let d : Fin n → ℝ := fun b ↦
    -(∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b)) /
      binReading c E s v b
  have hd_ne : ∀ b : Fin n, d b ≠ 0 := fun b ↦ by
    have hnum_pos : 0 < ∫ x in spectralInterval E b,
        s b x * (x ^ (-c) * Real.exp (-x ^ (-c) * v b)) := by
      refine integral_spectralInterval_mul_pos (hs_nonneg b b) ((hs_diag b b).2 rfl)
        (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos
          (spectralInterval_pos_of_mem hE hE_pos b hx) (-c)) (Real.exp_pos _)) ?_
      refine (integrableOn_spectralInterval_mul_rpow_mul_exp c (-c) (v b) hE hE_pos b
        (hs_int b b)).congr_fun ?_ (measurableSet_spectralInterval E b)
      intro x _; dsimp only; ring
    have hnum_eq : (∫ x in spectralInterval E b, s b x * x ^ (-c) * Real.exp (-x ^ (-c) * v b)) =
        ∫ x in spectralInterval E b, s b x * (x ^ (-c) * Real.exp (-x ^ (-c) * v b)) := by
      refine setIntegral_congr_fun (measurableSet_spectralInterval E b) fun x _ ↦ ?_
      ring
    have hden_pos : 0 < binReading c E s v b :=
      binReading_pos_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag
    have hd_neg : d b < 0 := by
      dsimp only [d]
      rw [hnum_eq]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) hden_pos
    exact hd_neg.ne
  have hf : fderiv ℝ (logBinReading c E s) v =
      ContinuousLinearMap.pi fun b ↦
        d b • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b :=
    (hasFDerivAt_logBinReading_of_diag c hE hE_pos v hs_nonneg hs_int hs_diag).fderiv
  let inv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun b ↦
      (d b)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) b
  rw [hf]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := inv) ?_ ?_
  · ext w b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, inv]
    exact mul_inv_cancel_left₀ (hd_ne b) (w b)
  · ext w b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, inv]
    exact inv_mul_cancel_left₀ (hd_ne b) (w b)

/-- Properness of `logBinReading c E s` under the ideal-bin assumption. -/
theorem isProperMap_logBinReading_of_diag {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    IsProperMap (logBinReading c E s) := by
  have hcont : Continuous (logBinReading c E s) :=
    (contDiff_one_logBinReading_of_diag c hE hE_pos hs_nonneg hs_int hs_diag).continuous
  rw [isProperMap_iff_preimage_isBounded_of_finiteDimensional ℝ hcont]
  intro B hB
  obtain ⟨R, hR_pos, hR⟩ := hB.exists_pos_norm_le
  let C : ℝ := ∑ b : Fin n,
    (E b.succ ^ (-c))⁻¹ * (R + |Real.log (∫ x in spectralInterval E b, s b x)|)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun b _ ↦ by
    have hEb_pos : 0 < E b.succ := lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))
    have hpow_pos : 0 < E b.succ ^ (-c) := Real.rpow_pos_of_pos hEb_pos (-c)
    positivity
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, fun v hv ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hC_nn]
  intro b
  have hEb_pos : 0 < E b.succ := lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))
  have hpow_pos : 0 < E b.succ ^ (-c) := Real.rpow_pos_of_pos hEb_pos (-c)
  have hlog_le : |logBinReading c E s v b| ≤ R := by
    have h := (norm_le_pi_norm (logBinReading c E s v) b).trans (hR _ hv)
    simpa [Real.norm_eq_abs] using h
  have hbound := rpow_mul_abs_le_abs_log_spectralInterval hc hE hE_pos b
    (hs_nonneg b b) (hs_int b b) ((hs_diag b b).2 rfl) (v b)
  rw [← binReading_eq_diag_of_diag c v b hs_nonneg hs_int hs_diag,
    ← logBinReading_apply] at hbound
  have hvb_le : |v b| ≤
      (E b.succ ^ (-c))⁻¹ * (R + |Real.log (∫ x in spectralInterval E b, s b x)|) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hpow_pos, mul_comm]
    linarith
  have hterm_le : (E b.succ ^ (-c))⁻¹ * (R + |Real.log (∫ x in spectralInterval E b, s b x)|) ≤
      C :=
    Finset.single_le_sum (f := fun i : Fin n ↦
      (E i.succ ^ (-c))⁻¹ * (R + |Real.log (∫ x in spectralInterval E i, s i x)|))
      (fun i _ ↦ by
        have hEi_pos : 0 < E i.succ := lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))
        have hpi_pos : 0 < E i.succ ^ (-c) := Real.rpow_pos_of_pos hEi_pos (-c)
        positivity)
      (Finset.mem_univ b)
  simpa [Real.norm_eq_abs] using hvb_le.trans hterm_le

/-- Under the ideal-bin assumption, `logBinReading c E s` is a global $C^1$ diffeomorphism
$\mathbb{R}^n \to \mathbb{R}^n$. -/
theorem isContDiffDiffeomorph_logBinReading_of_diag {n : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    IsContDiffDiffeomorph ℝ (1 : ℕ∞ω) (logBinReading c E s) :=
  (isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional (𝕜 := ℝ) (n := (1 : ℕ∞ω)) le_rfl
    (contDiff_one_logBinReading_of_diag c hE hE_pos hs_nonneg hs_int hs_diag)
    fun v ↦ isInvertible_fderiv_logBinReading_of_diag c hE hE_pos v hs_nonneg hs_int hs_diag).mpr
    (isProperMap_logBinReading_of_diag hc hE hE_pos hs_nonneg hs_int hs_diag)

/-- Bundled $C^1$ diffeomorphism $\mathbb{R}^n \simeq_{C^1} \mathbb{R}_{>0}^n$ realizing
`binReading c E s` under the ideal-bin assumption. -/
def binReadingDiffeomorph {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    (Fin n → ℝ) ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ positiveOrthant n :=
  let e := (isContDiffDiffeomorph_logBinReading_of_diag hc hE hE_pos
    hs_nonneg hs_int hs_diag).toContDiffDiffeomorph
  let eDiffeo : (Fin n → ℝ) ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ) :=
    { toEquiv := e.toHomeomorph.toEquiv
      contMDiff_toFun := e.contDiff.contMDiff
      contMDiff_invFun := e.contDiff_symm.contMDiff }
  eDiffeo.trans (expPositiveOrthantDiffeomorph n (1 : ℕ∞ω))

/-- Pointwise evaluation of the ambient coercion of `binReadingDiffeomorph` recovers
`binReading`. -/
@[simp] lemma coe_binReadingDiffeomorph_apply {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i)
    (v : Fin n → ℝ) :
    (binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag v : Fin n → ℝ) =
      binReading c E s v := by
  unfold binReadingDiffeomorph
  ext b
  rw [Diffeomorph.coe_trans, Function.comp_apply, coe_expPositiveOrthantDiffeomorph_apply]
  change Real.exp (((isContDiffDiffeomorph_logBinReading_of_diag hc hE hE_pos
    hs_nonneg hs_int hs_diag).toContDiffDiffeomorph v) b) = binReading c E s v b
  rw [IsContDiffDiffeomorph.coe_toContDiffDiffeomorph, logBinReading_apply]
  exact Real.exp_log (binReading_pos_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag)

/-- Function-level unfolding of `binReadingDiffeomorph`. -/
lemma binReadingDiffeomorph_def {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    ⇑(binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag) = fun v ↦
      ⟨binReading c E s v, mem_positiveOrthant.2 fun b ↦
        binReading_pos_of_diag c hE hE_pos v b hs_nonneg hs_int hs_diag⟩ := by
  ext v b
  exact congrFun (coe_binReadingDiffeomorph_apply hc hE hE_pos hs_nonneg hs_int hs_diag v) b

/-- Applying `binReading` to `(binReadingDiffeomorph ...).symm y` recovers `y.1`. -/
@[simp] lemma binReading_binReadingDiffeomorph_symm {n : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i)
    (y : positiveOrthant n) :
    binReading c E s ((binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag).symm y) =
      y.1 := by
  rw [← coe_binReadingDiffeomorph_apply hc hE hE_pos hs_nonneg hs_int hs_diag,
    Diffeomorph.apply_symm_apply]

/-- Under $0 < c$, a strictly increasing positive spectral grid $E$, nonnegative integrable
sensitivity functions $s_b$, and the ideal-bin condition
$\int_{I_i} s_b(E)\,dE \neq 0 \iff b = i$, the bin-reading map $\Psi$ restricts to a global $C^1$
diffeomorphism $\mathbb{R}^n \simeq_{C^1} \mathbb{R}_{>0}^n$. -/
theorem theo_diffeomorph_ideal {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b = i) :
    ∃ Φ : (Fin n → ℝ) ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ positiveOrthant n,
      ∀ v, (Φ v : Fin n → ℝ) = binReading c E s v :=
  ⟨binReadingDiffeomorph hc hE hE_pos hs_nonneg hs_int hs_diag,
    coe_binReadingDiffeomorph_apply hc hE hE_pos hs_nonneg hs_int hs_diag⟩

end IdealBinDiffeomorphism

end Papers.arxiv_2609_25926

end
