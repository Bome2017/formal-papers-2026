module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2608_10612.FourierTransforms

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Arzelà–Ascoli Compactness of Microscopic Fourier Transforms and Conjecture 2

Formalization of Theorem 4.1 (`\label{thm:5.3}`) and Conjecture 2 (`\label{conj:pi}`) from Section 4
of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».fourier_compactness_subsequence`: Theorem 4.1 (`\label{thm:5.3}`),
  extracting a subsequence with uniform convergence on bounded sets in `(t, y)`, local Lipschitz
  regularity for `ψ^{1..4}`, and joint `C¹` regularity plus `(3.7)_1` for `ψ^1`.
* `Papers.«arxiv-2608.10612».prefixPhaseEuc`,
  `Papers.«arxiv-2608.10612».constrainedMarginalDensity`,
  `Papers.«arxiv-2608.10612».constrainedRescaledDensity`,
  `Papers.«arxiv-2608.10612».ConstrainedMarginalBalanceConjecture`: constrained marginals `(3.4)`
  and Open Conjecture 2 (`\label{conj:pi}`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `\label{thm:5.3}` (lines 990–1016): `fourier_compactness_subsequence`.
  - `\label{conj:pi}` (lines 1023–1040): `ConstrainedMarginalBalanceConjecture`.

## Formalization notes

* Theorem 4.1 (`\label{thm:5.3}`, line 995) claims `C¹` and `(3.7)_2` for all `ψ^{1..4}`;
  Arzelà–Ascoli on `F(D_N^{1..4})` and `∇_y F(D_N^1)` gives local Lipschitz `ψ^{1..4}` and joint
  `C¹` + `(3.7)_1` for `ψ^1`, while `ψ^{2..4}` do not close without higher-moment limits.
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_10612

open Bornology Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma inner_eq_sum_fin3 (v w : Space3) : ⟪v, w⟫_ℝ = ∑ α : Fin 3, v α * w α := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma hasDerivAt_exp_I_inner {f : ℝ → Space3} {f' : Space3} {t : ℝ}
    (hf : HasDerivAt f f' t) (y : Space3) :
    HasDerivAt (fun τ ↦ Complex.exp (Complex.I * ((⟪f τ, y⟫_ℝ : ℝ) : ℂ)))
      (Complex.I * ((⟪f', y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪f t, y⟫_ℝ : ℝ) : ℂ))) t := by
  simpa [mul_comm, mul_assoc, mul_left_comm] using
    (((by simpa using hf.inner ℝ (hasDerivAt_const t y) :
      HasDerivAt (fun τ ↦ ⟪f τ, y⟫_ℝ) ⟪f', y⟫_ℝ t).ofReal_comp).const_mul Complex.I).cexp

private lemma hasDerivAt_coord {f : ℝ → Space3} {f' : Space3} {t : ℝ}
    (hf : HasDerivAt f f' t) (α : Fin 3) : HasDerivAt (fun τ ↦ f τ α) (f' α) t := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp_hasDerivAt t hf

private lemma sum_mul_inner_exp {N : ℕ} (w : Fin N → ℂ) (v x : Config3 N) (y : Space3) :
    ∑ j : Fin N, w j * (Complex.I * ((⟪v j, y⟫_ℝ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * ∑ j : Fin N, w j * (v j β : ℂ) *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) := by
  symm; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eq_sum_fin3 (v j) y, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by push_cast; ring

private lemma hasFDerivAt_exp_I_inner (v y : Space3) :
    HasFDerivAt (fun y' : Space3 ↦ Complex.exp (Complex.I * ((⟪v, y'⟫_ℝ : ℝ) : ℂ)))
      ((Complex.I * Complex.exp (Complex.I * ((⟪v, y⟫_ℝ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ v))) y := by
  let L : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  refine ((L.hasFDerivAt.const_smul Complex.I).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ smul_eq_mul Complex.I (L y'))).cexp.congr_fderiv ?_
  ext w; simp [L, smul_smul, mul_comm]

private lemma mul_sum_norm_le {N : ℕ} {mN A B : ℝ} (hm : 0 ≤ mN) (hAnn : 0 ≤ A)
    {a b : Fin N → ℝ} (ha : mN * ∑ j : Fin N, (a j) ^ 2 ≤ A)
    (hb : mN * ∑ j : Fin N, (b j) ^ 2 ≤ B) :
    mN * ∑ j : Fin N, |a j| * |b j| ≤ Real.sqrt (A * B) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |a j|) (fun j ↦ |b j|)
  simp_rw [sq_abs] at hcs
  have hsqrt := Real.sqrt_le_sqrt (show (mN * ∑ j : Fin N, |a j| * |b j|) ^ 2 ≤
    (mN * ∑ j : Fin N, (a j) ^ 2) * (mN * ∑ j : Fin N, (b j) ^ 2) by
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg mN)])
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hsqrt
  rw [Real.sqrt_mul hAnn B]
  exact hsqrt.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (by positivity) (by positivity))

private lemma coord_abs_le_norm (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v α)

private lemma opNorm_smul_sum_inner_le {N : ℕ} {mN A B : ℝ} (hm : 0 ≤ mN) (hAnn : 0 ≤ A)
    {c : Fin N → ℂ} {a : Fin N → ℝ} (hc : ∀ j, ‖c j‖ ≤ a j)
    (ha : mN * ∑ j : Fin N, (a j) ^ 2 ≤ A) {x : Config3 N}
    (hb : mN * ∑ j : Fin N, ‖x j‖ ^ 2 ≤ B) :
    ‖(mN : ℂ) • ∑ j : Fin N, c j • (Complex.ofRealCLM.comp (innerSL ℝ (x j)))‖ ≤
      Real.sqrt (A * B) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  have hsum : ‖∑ j : Fin N, c j * ((⟪x j, w⟫_ℝ : ℝ) : ℂ)‖ ≤
      (∑ j : Fin N, |a j| * |‖x j‖|) * ‖w‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have ha_nn : 0 ≤ a j := (norm_nonneg _).trans (hc j)
    calc ‖c j‖ * |⟪x j, w⟫_ℝ| ≤ a j * (‖x j‖ * ‖w‖) :=
          mul_le_mul (hc j) (abs_real_inner_le_norm (x j) w) (abs_nonneg _) ha_nn
      _ = |a j| * ‖x j‖ * ‖w‖ := by rw [abs_of_nonneg ha_nn, mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hsum hm).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (mul_sum_norm_le hm hAnn ha hb) (norm_nonneg w))

private lemma lipschitzOnWith_of_t_y_bounds {f : ℝ → Space3 → ℂ}
    {f_t : ℝ → Space3 → ℂ} {f_y : ℝ → Space3 → Space3 →L[ℝ] ℂ}
    {s_t : Set ℝ} {s_y : Set Space3} (hs_t : Convex ℝ s_t) (hs_y : Convex ℝ s_y)
    {L_t L_y : ℝ} (hLt : 0 ≤ L_t) (hLy : 0 ≤ L_y)
    (ht_deriv : ∀ t ∈ s_t, ∀ y ∈ s_y, HasDerivAt (fun τ ↦ f τ y) (f_t t y) t)
    (hy_deriv : ∀ t ∈ s_t, ∀ y ∈ s_y, HasFDerivAt (fun y' ↦ f t y') (f_y t y) y)
    (ht_bd : ∀ t ∈ s_t, ∀ y ∈ s_y, ‖f_t t y‖ ≤ L_t)
    (hy_bd : ∀ t ∈ s_t, ∀ y ∈ s_y, ‖f_y t y‖ ≤ L_y) :
    LipschitzOnWith ⟨L_t + L_y, add_nonneg hLt hLy⟩
      (fun p : ℝ × Space3 ↦ f p.1 p.2) (s_t ×ˢ s_y) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have h1 := hs_t.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (ht_deriv τ hτ p.2 hp.2).hasDerivWithinAt) (fun τ hτ ↦ ht_bd τ hτ p.2 hp.2)
    hq.1 hp.1
  have h2 := hs_y.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y' hy' ↦ (hy_deriv q.1 hq.1 y' hy').hasFDerivWithinAt)
    (fun y' hy' ↦ hy_bd q.1 hq.1 y' hy') hq.2 hp.2
  rw [dist_eq_norm, Prod.dist_eq]
  have hn1 : ‖p.1 - q.1‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) :=
    dist_eq_norm p.1 q.1 ▸ le_max_left _ _
  have hn2 : ‖p.2 - q.2‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) :=
    dist_eq_norm p.2 q.2 ▸ le_max_right _ _
  calc ‖f p.1 p.2 - f q.1 q.2‖
      ≤ ‖f p.1 p.2 - f q.1 p.2‖ + ‖f q.1 p.2 - f q.1 q.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L_t * ‖p.1 - q.1‖ + L_y * ‖p.2 - q.2‖ := add_le_add h1 h2
    _ ≤ (L_t + L_y) * max (dist p.1 q.1) (dist p.2 q.2) := by
        nlinarith [mul_le_mul_of_nonneg_left hn1 hLt, mul_le_mul_of_nonneg_left hn2 hLy]

/-! ### 5. Arzelà–Ascoli Compactness Theorem 4.1 (`\label{thm:5.3}`) -/

private lemma fourierMassYDeriv_partial_lipschitz {N : ℕ} {mN M A B R_y : ℝ}
    (hm : 0 ≤ mN) (hM : (N : ℝ) * mN ≤ M) (hB : 0 ≤ B)
    {I : Set ℝ} {K ε : ℝ} {Φ' : ℝ → ℝ} {x u : ℝ → Config3 N}
    (hsol : IsNewtonFlowSolution I K ε Φ' x u)
    {s_t : Set ℝ} (hs_t : Convex ℝ s_t) (hs_tI : s_t ⊆ I)
    (hkin : ∀ τ ∈ s_t, mN * ∑ j : Fin N, ‖u τ j‖ ^ 2 ≤ A)
    (hpos : ∀ τ ∈ s_t, mN * ∑ j : Fin N, ‖x τ j‖ ^ 2 ≤ B) (hRy : 0 ≤ R_y) (β : Fin 3) :
    LipschitzOnWith ⟨(Real.sqrt (M * A) + Real.sqrt (A * B) * R_y) + B, by positivity⟩
      (fun p : ℝ × Space3 ↦ fourierMassYDeriv mN (x p.1) p.2 (EuclideanSpace.single β 1))
      (s_t ×ˢ Metric.closedBall 0 R_y) := by
  let f : ℝ → Space3 → ℂ := fun t y ↦ fourierMassYDeriv mN (x t) y (EuclideanSpace.single β 1)
  let f_t : ℝ → Space3 → ℂ := fun t y ↦ (mN : ℂ) * ∑ j : Fin N,
    (Complex.I * (u t j β : ℂ) - (x t j β : ℂ) * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ))
  let f_y : ℝ → Space3 → Space3 →L[ℝ] ℂ := fun t y ↦ (mN : ℂ) • ∑ j : Fin N,
    (-((x t j β : ℂ) * Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)))) •
      (Complex.ofRealCLM.comp (innerSL ℝ (x t j)))
  have hfeq (t : ℝ) (y : Space3) : f t y = (mN : ℂ) * ∑ j : Fin N, Complex.I * (x t j β : ℂ) *
      Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) := by
    dsimp only [f]; rw [fourierMassYDeriv_def]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ht_deriv : ∀ t ∈ s_t, ∀ y ∈ Metric.closedBall (0 : Space3) R_y,
      HasDerivAt (fun τ ↦ f τ y) (f_t t y) t := fun t ht y _ ↦ by
    have hx := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol |>.2.1 t (hs_tI ht)
    have hterm (j : Fin N) : HasDerivAt
        (fun τ ↦ Complex.I * (x τ j β : ℂ) * Complex.exp (Complex.I * ((⟪x τ j, y⟫_ℝ : ℝ) : ℂ)))
        ((Complex.I * (u t j β : ℂ) - (x t j β : ℂ) * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ))) t := by
      convert (((hasDerivAt_coord (hx j) β).ofReal_comp).const_mul Complex.I).mul
        (hasDerivAt_exp_I_inner (hx j) y) using 1
      linear_combination -(x t j β : ℂ) * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * Complex.I_mul_I
    exact ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul
      (mN : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hfeq τ y)
  have hy_deriv : ∀ t ∈ s_t, ∀ y ∈ Metric.closedBall (0 : Space3) R_y,
      HasFDerivAt (fun y' ↦ f t y') (f_y t y) y := fun t _ y _ ↦ by
    have hterm (j : Fin N) : HasFDerivAt
        (fun y' ↦ Complex.I * (x t j β : ℂ) * Complex.exp (Complex.I * ((⟪x t j, y'⟫_ℝ : ℝ) : ℂ)))
        ((-((x t j β : ℂ) * Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)))) •
          (Complex.ofRealCLM.comp (innerSL ℝ (x t j)))) y := by
      refine ((hasFDerivAt_exp_I_inner (x t j) y).const_smul
        (Complex.I * (x t j β : ℂ))).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply, smul_eq_mul]
      linear_combination (x t j β : ℂ) * Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) *
        ((⟪x t j, w⟫_ℝ : ℝ) : ℂ) * Complex.I_mul_I
    exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_smul
      (mN : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; exact hfeq t y')
  have ht_bd : ∀ t ∈ s_t, ∀ y ∈ Metric.closedBall (0 : Space3) R_y,
      ‖f_t t y‖ ≤ Real.sqrt (M * A) + Real.sqrt (A * B) * R_y := fun t ht y hy ↦ by
    dsimp only [f_t]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
    have hy_le : ‖y‖ ≤ R_y := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hsum : ‖∑ j : Fin N,
        (Complex.I * (u t j β : ℂ) - (x t j β : ℂ) * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ))‖ ≤
        (∑ j : Fin N, |(1 : ℝ)| * |‖u t j‖|) + (∑ j : Fin N, |‖u t j‖| * |‖x t j‖|) * R_y := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      refine (norm_sub_le _ _).trans (add_le_add
        (by simpa [Complex.norm_I, Complex.norm_real] using coord_abs_le_norm (u t j) β) ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc |x t j β| * |⟪u t j, y⟫_ℝ| ≤ ‖x t j‖ * (‖u t j‖ * ‖y‖) :=
            mul_le_mul (coord_abs_le_norm (x t j) β) (abs_real_inner_le_norm (u t j) y)
              (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖x t j‖ * (‖u t j‖ * R_y) := by gcongr
        _ = _ := by ring
    have hM_nn : 0 ≤ M := (mul_nonneg (Nat.cast_nonneg N) hm).trans hM
    have hA_nn : 0 ≤ A :=
      (mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hkin t ht)
    exact ((mul_le_mul_of_nonneg_left hsum hm).trans_eq (by rw [mul_add, mul_assoc])).trans
      (add_le_add (mul_sum_norm_le hm hM_nn (by simpa [mul_comm] using hM) (hkin t ht))
        (mul_le_mul_of_nonneg_right (mul_sum_norm_le hm hA_nn (hkin t ht) (hpos t ht)) hRy))
  have hy_bd : ∀ t ∈ s_t, ∀ y ∈ Metric.closedBall (0 : Space3) R_y, ‖f_y t y‖ ≤ B :=
    fun t ht y _ ↦ (opNorm_smul_sum_inner_le hm hB (fun j ↦ by
      simpa [Complex.norm_exp_I_mul_ofReal] using coord_abs_le_norm (x t j) β)
      (hpos t ht) (hpos t ht)).trans_eq (Real.sqrt_mul_self hB)
  exact lipschitzOnWith_of_t_y_bounds hs_t (convex_closedBall 0 R_y) (by positivity) hB
    ht_deriv hy_deriv ht_bd hy_bd

private lemma equicontinuous_real_prod_space3_complex (t₀ : ℝ) (F : ℕ → (ℝ × Space3) → ℂ)
    (hLip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, ∀ N : ℕ,
      LipschitzOnWith L (F N) (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) :
    Equicontinuous F := by
  intro p; let R : ℝ := max |p.1 - t₀| ‖p.2‖ + 1; obtain ⟨L, hL⟩ := hLip R (by positivity)
  rw [Metric.equicontinuousAt_iff_right]; intro ε hε
  let δ : ℝ := min 1 (ε / ((L : ℝ) + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine eventually_of_mem ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
    ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩) fun q hq N ↦ ?_
  have hq1 : |q.1 - p.1| < δ := by simpa [Real.dist_eq] using hq.1
  have hq2 : ‖q.2 - p.2‖ < δ := by simpa [dist_eq_norm] using hq.2
  have hp_box : p ∈ Icc (t₀ - R) (t₀ + R) ×ˢ closedBall (0 : Space3) R :=
    ⟨⟨by linarith [abs_sub_le_iff.mp (le_max_left |p.1 - t₀| ‖p.2‖)],
        by linarith [abs_sub_le_iff.mp (le_max_left |p.1 - t₀| ‖p.2‖)]⟩,
      by rw [mem_closedBall, dist_zero_right]; linarith [le_max_right |p.1 - t₀| ‖p.2‖]⟩
  have hq_box : q ∈ Icc (t₀ - R) (t₀ + R) ×ˢ closedBall (0 : Space3) R := by
    have h1 : |q.1 - t₀| ≤ R := by
      linarith [hq1.trans_le (min_le_left _ _), abs_sub_le q.1 p.1 t₀, le_max_left |p.1 - t₀| ‖p.2‖]
    have h2 : ‖q.2‖ ≤ R := by
      linarith [hq2.trans_le (min_le_left _ _), norm_le_norm_sub_add q.2 p.2,
        le_max_right |p.1 - t₀| ‖p.2‖]
    exact ⟨⟨by linarith [abs_sub_le_iff.mp h1], by linarith [abs_sub_le_iff.mp h1]⟩,
      by rwa [mem_closedBall, dist_zero_right]⟩
  have hdist : dist p q < ε / ((L : ℝ) + 1) := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev]
    exact max_lt (hq1.trans_le (min_le_right _ _)) (hq2.trans_le (min_le_right _ _))
  calc dist (F N p) (F N q) ≤ (L : ℝ) * dist p q := (hL N).dist_le_mul p hp_box q hq_box
    _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdist.le L.coe_nonneg
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [L.coe_nonneg]

private lemma lipschitzOnWith_of_tendsto {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {g : X → Y}
    {s : Set X} {L : ℝ≥0} (hf : ∀ n, LipschitzOnWith L (f n) s)
    (htend : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : LipschitzOnWith L g s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ le_of_tendsto ((htend x hx).dist (htend y hy))
    (Eventually.of_forall fun n ↦ (hf n).dist_le_mul x hx y hy)

private lemma tendsto_pointwise_of_tendstoUniformlyOn {X Y : Type*} [PseudoMetricSpace Y]
    {f : ℕ → X → Y} {g : X → Y} {s : Set X} (h : TendstoUniformlyOn f g atTop s)
    {x : X} (hx : x ∈ s) : Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
    ⟨N₀, fun k hk ↦ by rw [dist_comm]; exact hN₀ k hk x hx⟩

private def totalDerivCLM (a : ℂ) (b : Fin 3 → ℂ) : (ℝ × Space3) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight a).comp (ContinuousLinearMap.fst ℝ ℝ Space3) +
    ∑ β : Fin 3, ((EuclideanSpace.proj β).smulRight (b β)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)

private lemma totalDerivCLM_apply (a : ℂ) (b : Fin 3 → ℂ) (v : ℝ × Space3) :
    totalDerivCLM a b v = v.1 • a + ∑ β : Fin 3, v.2 β • b β := by
  simp [totalDerivCLM, ContinuousLinearMap.smulRight_apply]

private lemma opNorm_totalDerivCLM_sub_le (a₁ a₂ : ℂ) (b₁ b₂ : Fin 3 → ℂ) :
    ‖totalDerivCLM a₁ b₁ - totalDerivCLM a₂ b₂‖ ≤ ‖a₁ - a₂‖ + ∑ β : Fin 3, ‖b₁ β - b₂ β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, totalDerivCLM_apply, totalDerivCLM_apply, show
    (v.1 • a₁ + ∑ β : Fin 3, v.2 β • b₁ β) - (v.1 • a₂ + ∑ β : Fin 3, v.2 β • b₂ β) =
      v.1 • (a₁ - a₂) + ∑ β : Fin 3, v.2 β • (b₁ β - b₂ β) by
    rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [smul_sub]]
  calc ‖v.1 • (a₁ - a₂) + ∑ β : Fin 3, v.2 β • (b₁ β - b₂ β)‖
      ≤ ‖v.1‖ * ‖a₁ - a₂‖ + ∑ β : Fin 3, ‖v.2 β‖ * ‖b₁ β - b₂ β‖ :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_smul])
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by rw [norm_smul])))
    _ ≤ ‖v‖ * ‖a₁ - a₂‖ + ∑ β : Fin 3, ‖v‖ * ‖b₁ β - b₂ β‖ :=
        add_le_add (by gcongr; exact norm_fst_le v)
          (Finset.sum_le_sum fun β _ ↦ by
            gcongr; exact (coord_abs_le_norm v.2 β).trans (norm_snd_le v))
    _ = (‖a₁ - a₂‖ + ∑ β : Fin 3, ‖b₁ β - b₂ β‖) * ‖v‖ := by rw [← Finset.mul_sum]; ring

private lemma continuous_totalDerivCLM {a : ℝ × Space3 → ℂ} {b : ℝ × Space3 → Fin 3 → ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun p ↦ totalDerivCLM (a p) (b p)) := by
  unfold totalDerivCLM
  refine ((((ContinuousLinearMap.smulRightL ℝ ℝ ℂ
    (ContinuousLinearMap.id ℝ ℝ)).continuous).comp ha).clm_comp_const _).add
    (continuous_finsetSum Finset.univ fun β _ ↦ (((ContinuousLinearMap.smulRightL ℝ Space3 ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) β)).continuous).comp
      ((continuous_apply β).comp hb)).clm_comp_const _)

private lemma hasFDerivAt_exp_I_inner_joint {x : ℝ → Space3} {u : Space3} {t : ℝ} (y : Space3)
    (hx : HasDerivAt x u t) :
    HasFDerivAt (fun q : ℝ × Space3 ↦ Complex.exp (Complex.I * ((⟪x q.1, q.2⟫_ℝ : ℝ) : ℂ)))
      (totalDerivCLM (Complex.I * ((⟪u, y⟫_ℝ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((⟪x t, y⟫_ℝ : ℝ) : ℂ)))
        (fun β ↦ Complex.I * (x t β : ℂ) * Complex.exp (Complex.I * ((⟪x t, y⟫_ℝ : ℝ) : ℂ))))
      (t, y) := by
  have hxp := hx.hasFDerivAt.comp (t, y) (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt
  have hyp := (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := (t, y))
  have hmul := ((Complex.ofRealCLM.hasFDerivAt.comp (t, y) (hxp.inner ℝ hyp)).const_smul
    Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ smul_eq_mul _ _)
  refine hmul.cexp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dy⟩ ↦ ?_)
  rw [totalDerivCLM_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    smul_eq_mul, real_inner_smul_left, Complex.real_smul]
  rw [inner_eq_sum_fin3 (x t) dy, add_comm, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun β _ ↦ by push_cast; ring)

private lemma fourierMassDiscrete_hasFDerivAt_joint {N : ℕ} {mN K ε : ℝ} {Φ' : ℝ → ℝ}
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution Set.univ K ε Φ' x u) (p : ℝ × Space3) :
    HasFDerivAt (fun q : ℝ × Space3 ↦ fourierMassDiscrete mN (x q.1) q.2)
      (totalDerivCLM (fourierMassDiscreteDeriv mN (x p.1) (u p.1) p.2)
        (fun β ↦ fourierMassYDeriv mN (x p.1) p.2 (EuclideanSpace.single β 1))) p := by
  have hx := (isNewtonFlowSolution_iff Set.univ K ε Φ' x u).mp hsol |>.2.1 p.1 (mem_univ p.1)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasFDerivAt_exp_I_inner_joint (x := fun τ ↦ x τ j) p.2 (hx j)).const_smul (mN : ℂ)
  refine (hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (fourierMassDiscrete_def _ _ _).symm)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dt, dy⟩ ↦ ?_)
  simp only [smul_apply, sum_apply, totalDerivCLM_apply, smul_eq_mul, Complex.real_smul,
    Finset.sum_add_distrib, mul_add]
  have hs := sum_mul_inner_exp (fun _ ↦ (1 : ℂ)) (u p.1) (x p.1) p.2
  simp only [one_mul] at hs
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.mul_sum, mul_left_comm, hs, fourierMassDiscreteDeriv_def]
    simp only [fourierMomentumDiscrete_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [fourierMassYDeriv_def]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendstoUniformlyOn_comp_strictMono {X Y : Type*} [PseudoMetricSpace Y]
    {f : ℕ → X → Y} {g : X → Y} {s : Set X} (h : TendstoUniformlyOn f g atTop s)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : TendstoUniformlyOn (fun k x ↦ f (ψ k) x) g atTop s :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    let ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
    eventually_atTop.mpr ⟨N₀, fun k hk x hx ↦ hN₀ (ψ k) (hk.trans (hψ.id_le k)) x hx⟩

private lemma fourier_psiMass_c1_pde {K : ℝ} {ε mN : ℕ → ℝ} {Φ' : ℝ → ℝ}
    {x u : ∀ N : ℕ, ℝ → Config3 N}
    (hsol : ∀ N : ℕ, IsNewtonFlowSolution Set.univ K (ε N) Φ' (x N) (u N))
    (φ : ℕ → ℕ) (ψMass : ℝ → Space3 → ℂ) (ψMom : Fin 3 → ℝ → Space3 → ℂ)
    (gY : ℝ → Space3 → (Fin 3 → ℂ))
    (hψMom_cont : ∀ α : Fin 3, Continuous fun p : ℝ × Space3 ↦ ψMom α p.1 p.2)
    (hgY_cont : Continuous fun p : ℝ × Space3 ↦ gY p.1 p.2)
    (h1_unif : ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
        fourierMassDiscrete (mN (φ k)) (x (φ k) p.1) p.2) (fun p ↦ ψMass p.1 p.2) atTop Kset)
    (h2_unif : ∀ α : Fin 3, ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
        fourierMomentumDiscrete (mN (φ k)) (x (φ k) p.1) (u (φ k) p.1) α p.2)
        (fun p ↦ ψMom α p.1 p.2) atTop Kset)
    (h3_unif : ∀ β : Fin 3, ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
        fourierMassYDeriv (mN (φ k)) (x (φ k) p.1) p.2 (EuclideanSpace.single β 1))
        (fun p ↦ gY p.1 p.2 β) atTop Kset) :
    ContDiff ℝ 1 (fun p : ℝ × Space3 ↦ ψMass p.1 p.2) ∧
    (∀ t : ℝ, ∀ y : Space3, HasDerivAt (fun τ ↦ ψMass τ y)
      (∑ α : Fin 3, Complex.I * (y α : ℂ) * ψMom α t y) t) := by
  let dtPsi : (ℝ × Space3) → ℂ := fun p ↦ ∑ α : Fin 3, Complex.I * (p.2 α : ℂ) * ψMom α p.1 p.2
  let Dg : (ℝ × Space3) → (ℝ × Space3) →L[ℝ] ℂ := fun p ↦ totalDerivCLM (dtPsi p) (gY p.1 p.2)
  have hDg_unif : TendstoLocallyUniformlyOn (fun k (p : ℝ × Space3) ↦ totalDerivCLM
      (fourierMassDiscreteDeriv (mN (φ k)) (x (φ k) p.1) (u (φ k) p.1) p.2)
      (fun β ↦ fourierMassYDeriv (mN (φ k)) (x (φ k) p.1) p.2 (EuclideanSpace.single β 1)))
      Dg atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro Kset _ hKcomp; obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ × Space3)
    let R₀ : ℝ := max 0 R + 1; have hR₀ : 0 < R₀ := by positivity
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have h2_ev : ∀ᶠ k in atTop, ∀ α : Fin 3, ∀ p ∈ Kset, dist (ψMom α p.1 p.2)
        (fourierMomentumDiscrete (mN (φ k)) (x (φ k) p.1) (u (φ k) p.1) α p.2) < ε / (12 * R₀) :=
      Filter.eventually_all.mpr fun α ↦
        (Metric.tendstoUniformlyOn_iff.mp (h2_unif α Kset hKcomp.isBounded)) _ (by positivity)
    have h3_ev : ∀ᶠ k in atTop, ∀ β : Fin 3, ∀ p ∈ Kset, dist (gY p.1 p.2 β)
        (fourierMassYDeriv (mN (φ k)) (x (φ k) p.1) p.2 (EuclideanSpace.single β 1)) < ε / 4 :=
      Filter.eventually_all.mpr fun β ↦
        (Metric.tendstoUniformlyOn_iff.mp (h3_unif β Kset hKcomp.isBounded)) _ (by positivity)
    filter_upwards [h2_ev, h3_ev] with k hk2 hk3 p hp
    have hyR : ‖p.2‖ ≤ R₀ := by
      have hp0 : dist p (0 : ℝ × Space3) ≤ R := Metric.mem_closedBall.mp (hR hp)
      rw [Prod.dist_eq, Prod.snd_zero, dist_zero_right] at hp0
      exact ((le_max_right _ _).trans hp0).trans ((le_max_right 0 R).trans (by linarith))
    have hdt : ‖dtPsi p - fourierMassDiscreteDeriv (mN (φ k)) (x (φ k) p.1)
        (u (φ k) p.1) p.2‖ < ε / 4 := by
      rw [fourierMassDiscreteDeriv_def]; dsimp only [dtPsi]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans_lt ((Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε / 12)
          Finset.univ_nonempty fun α _ ↦ ?_).trans_eq (by simp; ring))
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, ← dist_eq_norm]
      calc |p.2 α| * dist (ψMom α p.1 p.2) _ ≤ R₀ * dist (ψMom α p.1 p.2) _ :=
            mul_le_mul_of_nonneg_right ((coord_abs_le_norm p.2 α).trans hyR) dist_nonneg
        _ < R₀ * (ε / (12 * R₀)) := mul_lt_mul_of_pos_left (hk2 α p hp) hR₀
        _ = ε / 12 := by field_simp [hR₀.ne']
    have hdy_sum : ∑ β : Fin 3, ‖gY p.1 p.2 β -
        fourierMassYDeriv (mN (φ k)) (x (φ k) p.1) p.2 (EuclideanSpace.single β 1)‖ <
        3 * (ε / 4) :=
      (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε / 4) Finset.univ_nonempty fun β _ ↦ by
        rw [← dist_eq_norm]; exact hk3 β p hp).trans_eq (by simp)
    rw [dist_eq_norm]; exact (opNorm_totalDerivCLM_sub_le _ _ _ _).trans_lt (by linarith)
  have hψ_fderiv (p : ℝ × Space3) : HasFDerivAt (fun q : ℝ × Space3 ↦ ψMass q.1 q.2) (Dg p) p :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hDg_unif
      (fun k q _ ↦ fourierMassDiscrete_hasFDerivAt_joint (hsol (φ k)) q)
      (fun q _ ↦ tendsto_pointwise_of_tendstoUniformlyOn
        (h1_unif {q} isBounded_singleton) (mem_singleton q)) (mem_univ p)
  refine ⟨?_, fun t y ↦ ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hψ_fderiv p).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun p : ℝ × Space3 ↦ ψMass p.1 p.2) = Dg from
      funext fun p ↦ (hψ_fderiv p).fderiv]
    exact continuous_totalDerivCLM (continuous_finsetSum Finset.univ fun α _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp continuous_snd))).mul
        (hψMom_cont α)) hgY_cont
  · have hc := (hψ_fderiv (t, y)).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    change HasDerivAt (fun τ ↦ ψMass τ y) (Dg (t, y) (1, 0)) t at hc
    rwa [show Dg (t, y) (1, 0) = ∑ α : Fin 3, Complex.I * (y α : ℂ) * ψMom α t y by
      simp [Dg, totalDerivCLM_apply, dtPsi]] at hc

private lemma fourier_box_lipschitz {N : ℕ} {mN K ε M A B_R R D_mom : ℝ}
    (hm : 0 ≤ mN) (hM : (N : ℝ) * mN ≤ M) (hR : 0 ≤ R) (hB : 0 ≤ B_R) (hD_mom : 0 ≤ D_mom)
    {Φ' : ℝ → ℝ} {x u : ℝ → Config3 N}
    (hsol : IsNewtonFlowSolution Set.univ K ε Φ' x u) {t₀ : ℝ}
    (hkin : ∀ τ ∈ Icc (t₀ - R) (t₀ + R), mN * ∑ j : Fin N, ‖u τ j‖ ^ 2 ≤ A)
    (hpos : ∀ τ ∈ Icc (t₀ - R) (t₀ + R), mN * ∑ j : Fin N, ‖x τ j‖ ^ 2 ≤ B_R)
    (hmom_deriv : ∀ τ ∈ Icc (t₀ - R) (t₀ + R), ∀ (α : Fin 3) (y : Space3),
      ‖fourierMomentumDiscreteDeriv mN K ε Φ' (x τ) (u τ) α y‖ ≤ 3 * ‖y‖ * D_mom) :
    LipschitzOnWith ⟨3 * R * Real.sqrt (M * A) + Real.sqrt (M * B_R), by positivity⟩
      (fun p : ℝ × Space3 ↦ fourierMassDiscrete mN (x p.1) p.2)
      (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R) ∧
    (∀ α : Fin 3, LipschitzOnWith ⟨3 * R * D_mom + Real.sqrt (A * B_R), by positivity⟩
      (fun p : ℝ × Space3 ↦ fourierMomentumDiscrete mN (x p.1) (u p.1) α p.2)
      (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) ∧
    (∀ β : Fin 3, LipschitzOnWith
      ⟨(Real.sqrt (M * A) + Real.sqrt (A * B_R) * R) + B_R, by positivity⟩
      (fun p : ℝ × Space3 ↦ fourierMassYDeriv mN (x p.1) p.2 (EuclideanSpace.single β 1))
      (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) := by
  have hy_bd {y : Space3} (hy : y ∈ closedBall (0 : Space3) R) : ‖y‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hy
  refine ⟨lipschitzOnWith_of_t_y_bounds (convex_Icc _ _) (convex_closedBall 0 R) (by positivity)
      (Real.sqrt_nonneg _) (fun t _ y _ ↦ fourierMassDiscrete_hasDerivAt hsol (mem_univ t) y)
      (fun t _ y _ ↦ fourierMassDiscrete_hasFDerivAt_y mN (x t) y)
      (fun t ht y hy ↦ (norm_fourierMassDiscreteDeriv_le hm hM (hkin t ht) y).trans
        (by gcongr; exact hy_bd hy))
      (fun t ht y _ ↦ norm_fourierMassYDeriv_le hm hM (hpos t ht) y),
    fun α ↦ lipschitzOnWith_of_t_y_bounds (convex_Icc _ _) (convex_closedBall 0 R) (by positivity)
      (Real.sqrt_nonneg _) (fun t _ y _ ↦ fourierMomentumDiscrete_hasDerivAt hsol (mem_univ t) α y)
      (fun t _ y _ ↦ fourierMomentumDiscrete_hasFDerivAt_y mN (x t) (u t) α y)
      (fun t ht y hy ↦ (hmom_deriv t ht α y).trans (by gcongr; exact hy_bd hy))
      (fun t ht y _ ↦ norm_fourierMomentumYDeriv_le hm (hkin t ht) (hpos t ht) α y),
    fun β ↦ fourierMassYDeriv_partial_lipschitz hm hM hB hsol (convex_Icc _ _) (subset_univ _)
      hkin hpos hR β⟩

private lemma exists_subseq_tendstoUniformlyOn_complex (t₀ : ℝ) (F : ℕ → (ℝ × Space3) → ℂ)
    (hLip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, ∀ N : ℕ,
      LipschitzOnWith L (F N) (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R))
    (hPt : ∀ p : ℝ × Space3, ∃ C : ℝ, ∀ N : ℕ, ‖F N p‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g : C(ℝ × Space3, ℂ)),
      ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        TendstoUniformlyOn (fun k p ↦ F (φ k) p) g atTop Kset := by
  have hF_equi : Equicontinuous F := equicontinuous_real_prod_space3_complex t₀ F hLip
  let G : ℕ → C(ℝ × Space3, ℂ) :=
    fun N ↦ ⟨F N, continuous_iff_continuousAt.mpr fun p ↦ (hF_equi p).continuousAt N⟩
  have hG_pt (p : ℝ × Space3) : ∃ Q, IsCompact Q ∧ ∀ N : ℕ, G N p ∈ Q :=
    let ⟨C, hC⟩ := hPt p; ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, fun N ↦ by
      simpa [G, Metric.mem_closedBall, dist_zero_right] using hC N⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi hG_pt).tendsto_subseq
      (fun N ↦ subset_closure (Set.mem_range_self N))
  exact ⟨φ, hφ_mono, g, fun Kset hKset ↦
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφ_lim)
      (closure Kset) hKset.isCompact_closure).mono subset_closure⟩

private lemma exists_subseq_fin_tendstoUniformlyOn_complex (t₀ : ℝ) :
    ∀ (m : ℕ) (F : Fin m → ℕ → (ℝ × Space3) → ℂ),
    (∀ i : Fin m, ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, ∀ N : ℕ,
      LipschitzOnWith L (F i N) (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) →
    (∀ i : Fin m, ∀ p : ℝ × Space3, ∃ C : ℝ, ∀ N : ℕ, ‖F i N p‖ ≤ C) →
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g : Fin m → C(ℝ × Space3, ℂ)),
      ∀ i : Fin m, ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        TendstoUniformlyOn (fun k p ↦ F i (φ k) p) (g i) atTop Kset
  | 0, _, _, _ => ⟨id, strictMono_id, Fin.elim0, fun i ↦ i.elim0⟩
  | m + 1, F, hLip, hPt => by
    obtain ⟨φ₁, hφ₁, g_tail, ht_tail⟩ := exists_subseq_fin_tendstoUniformlyOn_complex t₀ m
      (fun i ↦ F i.succ) (fun i ↦ hLip i.succ) (fun i ↦ hPt i.succ)
    obtain ⟨φ₂, hφ₂, g₀, ht₀⟩ := exists_subseq_tendstoUniformlyOn_complex t₀
      (fun k ↦ F 0 (φ₁ k)) (fun R hR ↦ let ⟨L, hL⟩ := hLip 0 R hR; ⟨L, fun k ↦ hL (φ₁ k)⟩)
      (fun p ↦ let ⟨C, hC⟩ := hPt 0 p; ⟨C, fun k ↦ hC (φ₁ k)⟩)
    exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, Fin.cons g₀ g_tail, fun i Kset hK ↦
      Fin.cases (fun K hK' ↦ ht₀ K hK')
        (fun j K hK' ↦ tendstoUniformlyOn_comp_strictMono (ht_tail j K hK') hφ₂) i Kset hK⟩

private lemma lipschitz_on_bounded_of_box_limit {t₀ : ℝ} {f : ℕ → (ℝ × Space3) → ℂ}
    {g : ℝ × Space3 → ℂ} {φ : ℕ → ℕ}
    (hLip : ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ N,
      LipschitzOnWith L (f N) (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R))
    (hunif : ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      TendstoUniformlyOn (fun k p ↦ f (φ k) p) g atTop Kset)
    (Kset : Set (ℝ × Space3)) (hKset : IsBounded Kset) :
    ∃ L : ℝ≥0, LipschitzOnWith L g Kset := by
  obtain ⟨R, hR⟩ := hKset.subset_closedBall (t₀, (0 : Space3))
  have hsub : Kset ⊆ Icc (t₀ - max 0 R) (t₀ + max 0 R) ×ˢ closedBall 0 (max 0 R) := fun p hp ↦ by
    have hp' : dist p (t₀, (0 : Space3)) ≤ max 0 R := (hR hp).trans (le_max_right 0 R)
    rw [Prod.dist_eq, Real.dist_eq, dist_zero_right] at hp'
    have ht := abs_sub_le_iff.mp ((le_max_left _ _).trans hp')
    exact ⟨⟨by linarith, by linarith⟩, by
      rw [mem_closedBall, dist_zero_right]; exact (le_max_right _ _).trans hp'⟩
  obtain ⟨L, hL⟩ := hLip (max 0 R) (le_max_left _ _)
  exact ⟨L, (lipschitzOnWith_of_tendsto (fun k ↦ hL (φ k)) fun p hp ↦
    tendsto_pointwise_of_tendstoUniformlyOn
      (hunif _ ((isBounded_Icc _ _).prod isBounded_closedBall)) hp).mono hsub⟩

/-- Theorem 4.1 (`\label{thm:5.3}`): under Morrey scaling `(1.1)`, pair-potential Assumption 1, and
uniform bounds on the total energy `E_N` and initial second moment `C_N`, there exists a subsequence
along which `F(D_N^1)` and `F(D_N^{1+α})` (`α = 1, 2, 3`) converge uniformly on every bounded subset
of `(t, y)`-space to locally Lipschitz limits `ψMass` and `ψMom α`. Moreover `ψMass` is jointly
`C¹` on `ℝ × Space3` and satisfies `(3.7)_1` in the limit. -/
theorem fourier_compactness_subsequence
    {D K : ℝ} {ε mN : ℕ → ℝ} {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hscal : HasMorreyScaling D ε mN) (hK : 0 ≤ K) (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {x u : ∀ N : ℕ, ℝ → Config3 N}
    (hsol : ∀ N : ℕ, IsNewtonFlowSolution Set.univ K (ε N) Φ' (x N) (u N))
    (t₀ E_max C_max : ℝ)
    (hE_bdd : ∀ N : ℕ, totalEnergy (mN N) K (ε N) Φ (x N t₀) (u N t₀) ≤ E_max)
    (hC_bdd : ∀ N : ℕ, mN N * ∑ i : Fin N, ‖x N t₀ i‖ ^ 2 ≤ C_max) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
      (ψMass : ℝ → Space3 → ℂ) (ψMom : Fin 3 → ℝ → Space3 → ℂ),
      (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
          fourierMassDiscrete (mN (φ k)) (x (φ k) p.1) p.2)
          (fun p ↦ ψMass p.1 p.2) atTop Kset) ∧
      (∀ α : Fin 3, ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
          fourierMomentumDiscrete (mN (φ k)) (x (φ k) p.1) (u (φ k) p.1) α p.2)
          (fun p ↦ ψMom α p.1 p.2) atTop Kset) ∧
      (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × Space3 ↦ ψMass p.1 p.2) Kset) ∧
      (∀ α : Fin 3, ∀ Kset : Set (ℝ × Space3), IsBounded Kset →
        ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × Space3 ↦ ψMom α p.1 p.2) Kset) ∧
      ContDiff ℝ 1 (fun p : ℝ × Space3 ↦ ψMass p.1 p.2) ∧
      (∀ t : ℝ, ∀ y : Space3,
        HasDerivAt (fun τ ↦ ψMass τ y)
          (∑ α : Fin 3, Complex.I * (y α : ℂ) * ψMom α t y) t) := by
  obtain ⟨hD, hε_pos, _, hm_eq, M, _, hM_bd⟩ := (hasMorreyScaling_iff D ε mN).mp hscal
  have hm_pos (N : ℕ) : 0 < mN N := by rw [hm_eq N]; exact mul_pos hD (pow_pos (hε_pos N) 3)
  obtain ⟨L_pot, hL_pot, hkin_all⟩ := kineticEnergy_le_of_totalEnergy hΦ
  obtain ⟨L_pos, hL_pos, hpos_all⟩ := positionSecondMoment_le_of_totalEnergy hΦ
  obtain ⟨L₁, hL₁, hmom_deriv_all⟩ := norm_fourierMomentumDiscreteDeriv_le hΦ
  let A : ℝ := max 0 (2 * E_max + K * L_pot * M)
  let A_pos : ℝ := max 0 (2 * E_max + K * L_pos * M)
  let C₀ : ℝ := max 0 C_max
  let B : ℝ → ℝ := fun R ↦ (Real.sqrt C₀ + Real.sqrt A_pos * R) ^ 2
  have hkin_unif (N : ℕ) (τ : ℝ) : mN N * ∑ i : Fin N, ‖u N τ i‖ ^ 2 ≤ A := by
    have h1 := hkin_all convex_univ (hm_pos N) hK (hε_pos N) (hsol N) (mem_univ t₀) (mem_univ τ)
    have h2 := hE_bdd N; have h3 := mul_le_mul_of_nonneg_left (hM_bd N) (mul_nonneg hK hL_pot)
    exact le_trans (by linarith) (le_max_right 0 _)
  have hpos_unif (N : ℕ) {R : ℝ} (_ : 0 ≤ R) (τ : ℝ) (hτ : |τ - t₀| ≤ R) :
      mN N * ∑ i : Fin N, ‖x N τ i‖ ^ 2 ≤ B R := by
    have h1 := hpos_all convex_univ (hm_pos N) hK (hε_pos N) (hsol N) (mem_univ t₀) (mem_univ τ)
    have hC_le : mN N * ∑ i : Fin N, ‖x N t₀ i‖ ^ 2 ≤ C₀ := (hC_bdd N).trans (le_max_right _ _)
    have h2 := hE_bdd N; have h3 := mul_le_mul_of_nonneg_left (hM_bd N) (mul_nonneg hK hL_pos)
    have hE_le : 2 * totalEnergy (mN N) K (ε N) Φ (x N t₀) (u N t₀) +
        K * L_pos * (N : ℝ) * mN N ≤ A_pos := le_trans (by linarith) (le_max_right 0 _)
    exact h1.trans (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt hC_le)
      (mul_le_mul (Real.sqrt_le_sqrt hE_le) hτ (abs_nonneg _) (Real.sqrt_nonneg _))) 2)
  have hE_nn : 0 ≤ E_max := by simpa [totalEnergy_def, interactionEnergy_def] using hE_bdd 0
  have hM_nn : 0 ≤ M := (mul_nonneg (Nat.cast_nonneg 0) (hm_pos 0).le).trans (hM_bd 0)
  have hδ_nn : 0 ≤ δ + 1 := by linarith [((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.1]
  let D_mom : ℝ := A + (δ + 1) * E_max + (K / 2) * L₁ * M
  have hD_mom_nn : 0 ≤ D_mom := by have : 0 ≤ A := le_max_left _ _; positivity
  have hLip (R : ℝ) (hR : 0 ≤ R) : ∃ L₁' L₂' L₃' : ℝ≥0, ∀ N : ℕ,
      LipschitzOnWith L₁' (fun p : ℝ × Space3 ↦ fourierMassDiscrete (mN N) (x N p.1) p.2)
        (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R) ∧
      (∀ α : Fin 3, LipschitzOnWith L₂'
        (fun p : ℝ × Space3 ↦ fourierMomentumDiscrete (mN N) (x N p.1) (u N p.1) α p.2)
        (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) ∧
      (∀ β : Fin 3, LipschitzOnWith L₃'
        (fun p : ℝ × Space3 ↦ fourierMassYDeriv (mN N) (x N p.1) p.2 (EuclideanSpace.single β 1))
        (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R)) := by
    refine ⟨_, _, _, fun N ↦ fourier_box_lipschitz (hm_pos N).le (hM_bd N) hR (sq_nonneg _)
      hD_mom_nn (hsol N) (fun τ _ ↦ hkin_unif N τ) (fun τ hτ ↦ hpos_unif N hR τ
        (abs_sub_le_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)) (fun τ _ α y ↦ ?_)⟩
    exact hmom_deriv_all (hm_pos N).le hK (hε_pos N) (hM_bd N)
      (fun i j hij ↦ by_contra fun hne ↦ ((isNewtonFlowSolution_iff Set.univ K (ε N) Φ'
        (x N) (u N)).mp (hsol N)).1 τ (mem_univ τ) i j hne hij)
      ((totalEnergy_eq_of_isNewtonFlowSolution convex_univ (hε_pos N)
        (((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.2.1) (hsol N)
        (mem_univ τ) (mem_univ t₀)).le.trans (hE_bdd N)) (hkin_unif N τ) α y
  let F : Fin 7 → ℕ → (ℝ × Space3) → ℂ := fun i N p ↦ match i with
    | 0 => fourierMassDiscrete (mN N) (x N p.1) p.2
    | 1 => fourierMomentumDiscrete (mN N) (x N p.1) (u N p.1) 0 p.2
    | 2 => fourierMomentumDiscrete (mN N) (x N p.1) (u N p.1) 1 p.2
    | 3 => fourierMomentumDiscrete (mN N) (x N p.1) (u N p.1) 2 p.2
    | 4 => fourierMassYDeriv (mN N) (x N p.1) p.2 (EuclideanSpace.single 0 1)
    | 5 => fourierMassYDeriv (mN N) (x N p.1) p.2 (EuclideanSpace.single 1 1)
    | 6 => fourierMassYDeriv (mN N) (x N p.1) p.2 (EuclideanSpace.single 2 1)
  have hLip_F (i : Fin 7) (R : ℝ) (hR : 0 ≤ R) : ∃ L : ℝ≥0, ∀ N : ℕ,
      LipschitzOnWith L (F i N) (Icc (t₀ - R) (t₀ + R) ×ˢ closedBall 0 R) := by
    obtain ⟨L₁', L₂', L₃', hL⟩ := hLip R hR
    fin_cases i <;> [exact ⟨L₁', fun N ↦ (hL N).1⟩; exact ⟨L₂', fun N ↦ (hL N).2.1 0⟩;
      exact ⟨L₂', fun N ↦ (hL N).2.1 1⟩; exact ⟨L₂', fun N ↦ (hL N).2.1 2⟩;
      exact ⟨L₃', fun N ↦ (hL N).2.2 0⟩; exact ⟨L₃', fun N ↦ (hL N).2.2 1⟩;
      exact ⟨L₃', fun N ↦ (hL N).2.2 2⟩]
  have hPt_F (i : Fin 7) (p : ℝ × Space3) : ∃ C : ℝ, ∀ N : ℕ, ‖F i N p‖ ≤ C := by
    let C := max M (max (Real.sqrt (M * A)) (Real.sqrt (M * B |p.1 - t₀|)))
    refine ⟨C, fun N ↦ ?_⟩
    have hMom (α : Fin 3) :
        ‖fourierMomentumDiscrete (mN N) (x N p.1) (u N p.1) α p.2‖ ≤ C :=
      (norm_fourierMomentumDiscrete_le (hm_pos N).le (hM_bd N) (hkin_unif N p.1) α p.2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hY (β : Fin 3) :
        ‖fourierMassYDeriv (mN N) (x N p.1) p.2 (EuclideanSpace.single β 1)‖ ≤ C := by
      have hbd := (fourierMassYDeriv (mN N) (x N p.1) p.2).le_opNorm (EuclideanSpace.single β 1)
      rw [show ‖(EuclideanSpace.single β (1 : ℝ) : Space3)‖ = 1 by simp [PiLp.norm_single],
        mul_one] at hbd
      exact (hbd.trans (norm_fourierMassYDeriv_le (hm_pos N).le (hM_bd N)
        (hpos_unif N (abs_nonneg _) p.1 le_rfl) p.2)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases i <;> [
      exact (norm_fourierMassDiscrete_le (hm_pos N).le (hM_bd N) (x N p.1) p.2).trans
        (le_max_left _ _);
      exact hMom 0; exact hMom 1; exact hMom 2; exact hY 0; exact hY 1; exact hY 2]
  obtain ⟨φ, hφ_mono, g, hg_unif⟩ :=
    exists_subseq_fin_tendstoUniformlyOn_complex t₀ 7 F hLip_F hPt_F
  let ψMass : ℝ → Space3 → ℂ := fun t y ↦ g 0 (t, y)
  let ψMom : Fin 3 → ℝ → Space3 → ℂ := fun α t y ↦ g ⟨α.1 + 1, by omega⟩ (t, y)
  let gY : ℝ → Space3 → (Fin 3 → ℂ) := fun t y β ↦ g ⟨β.1 + 4, by omega⟩ (t, y)
  have h1_unif : ∀ Kset : Set (ℝ × Space3), IsBounded Kset → TendstoUniformlyOn
      (fun k (p : ℝ × Space3) ↦ fourierMassDiscrete (mN (φ k)) (x (φ k) p.1) p.2)
      (fun p ↦ ψMass p.1 p.2) atTop Kset := hg_unif 0
  have h2_unif (α : Fin 3) : ∀ Kset : Set (ℝ × Space3), IsBounded Kset → TendstoUniformlyOn
      (fun k (p : ℝ × Space3) ↦ fourierMomentumDiscrete (mN (φ k)) (x (φ k) p.1)
        (u (φ k) p.1) α p.2) (fun p ↦ ψMom α p.1 p.2) atTop Kset := by
    fin_cases α <;> [exact hg_unif 1; exact hg_unif 2; exact hg_unif 3]
  have h3_unif (β : Fin 3) : ∀ Kset : Set (ℝ × Space3), IsBounded Kset → TendstoUniformlyOn
      (fun k (p : ℝ × Space3) ↦ fourierMassYDeriv (mN (φ k)) (x (φ k) p.1) p.2
        (EuclideanSpace.single β 1)) (fun p ↦ gY p.1 p.2 β) atTop Kset := by
    fin_cases β <;> [exact hg_unif 4; exact hg_unif 5; exact hg_unif 6]
  have h1_lip := lipschitz_on_bounded_of_box_limit
    (fun R hR ↦ let ⟨L₁', _, _, hL⟩ := hLip R hR; ⟨L₁', fun N ↦ (hL N).1⟩) h1_unif
  have h2_lip (α : Fin 3) := lipschitz_on_bounded_of_box_limit
    (fun R hR ↦ let ⟨_, L₂', _, hL⟩ := hLip R hR; ⟨L₂', fun N ↦ (hL N).2.1 α⟩) (h2_unif α)
  obtain ⟨hψ_c1, hψ_pde⟩ := fourier_psiMass_c1_pde hsol φ ψMass ψMom gY
    (fun α ↦ (g ⟨α.1 + 1, by omega⟩).continuous)
    (continuous_pi fun β ↦ (g ⟨β.1 + 4, by omega⟩).continuous) h1_unif h2_unif h3_unif
  exact ⟨φ, hφ_mono, ψMass, ψMom, h1_unif, h2_unif, h1_lip, h2_lip, hψ_c1, hψ_pde⟩

/-! ### 6. Conjecture 2 (`\label{conj:pi}`): Weak Balance Laws for Constrained Marginals -/

/-- Projection of `PhaseEuc N` onto the first `l ≤ N` particles in `PhaseEuc l`. -/
def prefixPhaseEuc (N l : ℕ) (hl : l ≤ N) (p : PhaseEuc N) : PhaseEuc l :=
  WithLp.toLp 2 fun ⟨b, j, α⟩ ↦ p (b, ⟨j.1, Nat.lt_of_lt_of_le j.2 hl⟩, α)

theorem prefixPhaseEuc_def (N l : ℕ) (hl : l ≤ N) (p : PhaseEuc N) :
    prefixPhaseEuc N l hl p =
      WithLp.toLp 2 fun ⟨b, j, α⟩ ↦ p (b, ⟨j.1, Nat.lt_of_lt_of_le j.2 hl⟩, α) := rfl

/-- Normalized `l`-particle marginal density `π_{Nl}` (`(3.4)`) induced by `constrainedPhaseMeasure`
`μ_{M_N}` via Radon–Nikodym differentiation against Lebesgue measure on `PhaseEuc l`. -/
def constrainedMarginalDensity (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) (N l : ℕ) (hl : l ≤ N) (t : ℝ) (x v : Config3 l) : ℝ :=
  let μ := constrainedPhaseMeasure N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)
  let μ_marg : Measure (PhaseEuc l) := Measure.map (prefixPhaseEuc N l hl) ((μ Set.univ)⁻¹ • μ)
  (μ_marg.rnDeriv volume (phase3ToPhaseEuc l (x, v))).toReal

theorem constrainedMarginalDensity_def (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) (N l : ℕ) (hl : l ≤ N) (t : ℝ) (x v : Config3 l) :
    constrainedMarginalDensity ν R mN ε K Φ ρ u e N l hl t x v =
      let μ := constrainedPhaseMeasure N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)
      let μ_marg : Measure (PhaseEuc l) := Measure.map (prefixPhaseEuc N l hl) ((μ Set.univ)⁻¹ • μ)
      (μ_marg.rnDeriv volume (phase3ToPhaseEuc l (x, v))).toReal := rfl

/-- Local rescaled `l`-particle marginal density `ϕ_{Nl}` (`(2.1)` and `(2.4)`) for `1 ≤ l ≤ N`
evaluated at `(t; x, u₀; ξ₁, v₁; ...; ξ_{l-1}, v_{l-1})`. -/
def constrainedRescaledDensity (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) (N l : ℕ) (hl1 : 1 ≤ l) (hlN : l ≤ N) (t : ℝ) (x u₀ : Space3)
    (ξ v : Fin (l - 1) → Space3) : ℝ :=
  let X : Config3 l := fun i ↦ if h0 : i.1 = 0 then x else x + ε N • ξ ⟨i.1 - 1, by omega⟩
  let V : Config3 l := fun i ↦ if h0 : i.1 = 0 then u₀ else u₀ + v ⟨i.1 - 1, by omega⟩
  ((mN N) ^ l * (Nat.factorial N : ℝ) / (Nat.factorial (N - l) : ℝ)) *
    constrainedMarginalDensity ν R mN ε K Φ ρ u e N l hlN t X V

theorem constrainedRescaledDensity_def (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) (N l : ℕ) (hl1 : 1 ≤ l) (hlN : l ≤ N) (t : ℝ) (x u₀ : Space3)
    (ξ v : Fin (l - 1) → Space3) :
    constrainedRescaledDensity ν R mN ε K Φ ρ u e N l hl1 hlN t x u₀ ξ v =
      let X : Config3 l := fun i ↦ if h0 : i.1 = 0 then x else x + ε N • ξ ⟨i.1 - 1, by omega⟩
      let V : Config3 l := fun i ↦ if h0 : i.1 = 0 then u₀ else u₀ + v ⟨i.1 - 1, by omega⟩
      ((mN N) ^ l * (Nat.factorial N : ℝ) / (Nat.factorial (N - l) : ℝ)) *
        constrainedMarginalDensity ν R mN ε K Φ ρ u e N l hlN t X V := rfl

/-- Local relative-coordinate configuration `(t, x, u₀, ξ, v)` for `(2.5)`. -/
abbrev LocalBBGKYSpace (l : ℕ) : Type :=
  ℝ × Space3 × Space3 × (Fin (l - 1) → Space3) × (Fin (l - 1) → Space3)

/-- Conjecture 2 (`\label{conj:pi}`): for the marginals `π_{Nl}` and `ϕ_{Nl}` induced by
`constrainedPhaseMeasure`, the local BBGKY hierarchy `(2.5)` (with relative transport `v_i`,
repaired acceleration `B_{li}^α - B_{l0}^α`, and `-(K/D)` collision integral in `q.1 - ξ_i`) and
macroscopic balance laws `(2.9)`, `(2.10)`, and `(2.18)` hold weakly modulo `r_N → 0`. -/
def ConstrainedMarginalBalanceConjecture (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (D K : ℝ) (Φ Φ' : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) : Prop :=
  let φ₁ (N : ℕ) (h1 : 1 ≤ N) (t : ℝ) (x u₀ : Space3) : ℝ := constrainedRescaledDensity
    ν R mN ε K Φ ρ u e N 1 le_rfl h1 t x u₀ (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  let φ₂ (N : ℕ) (h2 : 2 ≤ N) (t : ℝ) (x u₀ ξ₁ v₁ : Space3) : ℝ :=
    constrainedRescaledDensity ν R mN ε K Φ ρ u e N 2 (by norm_num) h2 t x u₀
      (fun _ ↦ ξ₁) (fun _ ↦ v₁)
  (∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto (fun N ↦
    if h1 : 1 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * (∫ u₀ : Space3, φ₁ N h1 p.1
      p.2 u₀) + ∑ α : Fin 3, fderiv ℝ η p (0, EuclideanSpace.single α 1) *
      (∫ u₀ : Space3, u₀ α * φ₁ N h1 p.1 p.2 u₀)) else 0) atTop (𝓝 0)) ∧
  (∀ β : Fin 3, ∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto
    (fun N ↦ if h2 : 2 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * (∫ u₀ : Space3, u₀ β *
      φ₁ N (by omega) p.1 p.2 u₀) + ∑ α : Fin 3, fderiv ℝ η p (0, EuclideanSpace.single α 1) *
      (∫ u₀ : Space3, u₀ α * u₀ β * φ₁ N (by omega) p.1 p.2 u₀)) - ∫ p : ℝ × Space3, η p *
      ((K / (D * ε N)) * ∫ q : Space3 × Space3 × Space3, Φ' ‖q.2.1‖ * (q.2.1 β / ‖q.2.1‖) *
      φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2) else 0) atTop (𝓝 0)) ∧
  (∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto (fun N ↦
    if h2 : 2 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * ((1 / 2) * (∫ u₀ : Space3,
      ‖u₀‖ ^ 2 * φ₁ N (by omega) p.1 p.2 u₀) + (K / (2 * D)) * ∫ q : Space3 × Space3 × Space3,
      Φ ‖q.2.1‖ * φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2) + ∑ β : Fin 3, fderiv ℝ η p (0,
      EuclideanSpace.single β 1) * ((1 / 2) * ∫ u₀ : Space3, u₀ β * (‖u₀‖ ^ 2 * φ₁ N (by omega)
      p.1 p.2 u₀ + (K / D) * ∫ q : Space3 × Space3, Φ ‖q.1‖ * φ₂ N h2 p.1 p.2 u₀ q.1 q.2))) -
      ∫ p : ℝ × Space3, η p * ((K / (D * ε N)) * ∑ β : Fin 3, ∫ q : Space3 × Space3 × Space3,
      Φ' ‖q.2.1‖ * (q.2.1 β / ‖q.2.1‖) * (q.1 β + (1 / 2) * q.2.2 β) *
      φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2) else 0) atTop (𝓝 0)) ∧
  (∀ (l : ℕ) (hl1 : 1 ≤ l) (η : LocalBBGKYSpace l → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
    HasCompactSupport η → Tendsto (fun N ↦ if hl : l + 1 ≤ N then -(∫ p : LocalBBGKYSpace l,
      let ξ := p.2.2.2.1; let v := p.2.2.2.2
      let B₀ (α : Fin 3) : ℝ := K * ∑ j : Fin (l - 1), Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖)
      let B (i : Fin (l - 1)) (α : Fin 3) : ℝ := -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
        ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖))
      let φl := constrainedRescaledDensity ν R mN ε K Φ ρ u e N l hl1 (by omega)
        p.1 p.2.1 p.2.2.1 ξ v
      (ε N * (fderiv ℝ η p (1, 0, 0, 0, 0) + ∑ α : Fin 3, p.2.2.1 α *
        fderiv ℝ η p (0, EuclideanSpace.single α 1, 0, 0, 0)) + ∑ α : Fin 3, B₀ α *
        fderiv ℝ η p (0, 0, EuclideanSpace.single α 1, 0, 0) + ∑ i : Fin (l - 1), ∑ α : Fin 3,
        (v i α * fderiv ℝ η p (0, 0, 0, Pi.single i (EuclideanSpace.single α 1), 0) +
        (B i α - B₀ α) * fderiv ℝ η p (0, 0, 0, 0, Pi.single i (EuclideanSpace.single α 1)))) *
        φl) - (K / D) * ∫ p : LocalBBGKYSpace l, ∫ q : Space3 × Space3,
      let ξ' : Fin l → Space3 := fun j ↦ if hj : j.1 < l - 1 then p.2.2.2.1 ⟨j.1, hj⟩ else q.1
      let v' : Fin l → Space3 := fun j ↦ if hj : j.1 < l - 1 then p.2.2.2.2 ⟨j.1, hj⟩ else q.2
      let φl1 := constrainedRescaledDensity ν R mN ε K Φ ρ u e N (l + 1) (by omega) hl
        p.1 p.2.1 p.2.2.1 ξ' v'
      (∑ α : Fin 3, Φ' ‖q.1‖ * (q.1 α / ‖q.1‖) * fderiv ℝ η p (0, 0, EuclideanSpace.single α 1,
        0, 0) + ∑ i : Fin (l - 1), ∑ α : Fin 3, (Φ' ‖p.2.2.2.1 i - q.1‖ *
        ((q.1 α - p.2.2.2.1 i α) / ‖p.2.2.2.1 i - q.1‖) - Φ' ‖q.1‖ * (q.1 α / ‖q.1‖)) *
        fderiv ℝ η p (0, 0, 0, 0, Pi.single i (EuclideanSpace.single α 1))) * φl1
      else 0) atTop (𝓝 0))

@[simp, grind =]
theorem constrainedMarginalBalanceConjecture_iff (ν : ℕ → ℕ)
    (R : (N : ℕ) → Fin (ν N) → Set Space3) (mN ε : ℕ → ℝ) (D K : ℝ) (Φ Φ' : ℝ → ℝ)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) :
    ConstrainedMarginalBalanceConjecture ν R mN ε D K Φ Φ' ρ u e ↔
      let φ₁ (N : ℕ) (h1 : 1 ≤ N) (t : ℝ) (x u₀ : Space3) : ℝ := constrainedRescaledDensity
        ν R mN ε K Φ ρ u e N 1 le_rfl h1 t x u₀ (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      let φ₂ (N : ℕ) (h2 : 2 ≤ N) (t : ℝ) (x u₀ ξ₁ v₁ : Space3) : ℝ :=
        constrainedRescaledDensity ν R mN ε K Φ ρ u e N 2 (by norm_num) h2 t x u₀
          (fun _ ↦ ξ₁) (fun _ ↦ v₁)
      (∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto (fun N ↦
        if h1 : 1 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * (∫ u₀ : Space3, φ₁ N h1 p.1
          p.2 u₀) + ∑ α : Fin 3, fderiv ℝ η p (0, EuclideanSpace.single α 1) *
          (∫ u₀ : Space3, u₀ α * φ₁ N h1 p.1 p.2 u₀)) else 0) atTop (𝓝 0)) ∧
      (∀ β : Fin 3, ∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto
        (fun N ↦ if h2 : 2 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * (∫ u₀ : Space3,
          u₀ β * φ₁ N (by omega) p.1 p.2 u₀) + ∑ α : Fin 3, fderiv ℝ η p
          (0, EuclideanSpace.single α 1) * (∫ u₀ : Space3, u₀ α * u₀ β * φ₁ N (by omega) p.1 p.2
          u₀)) - ∫ p : ℝ × Space3, η p * ((K / (D * ε N)) * ∫ q : Space3 × Space3 × Space3,
          Φ' ‖q.2.1‖ * (q.2.1 β / ‖q.2.1‖) * φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2)
        else 0) atTop (𝓝 0)) ∧
      (∀ η : ℝ × Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → Tendsto (fun N ↦
        if h2 : 2 ≤ N then -(∫ p : ℝ × Space3, fderiv ℝ η p (1, 0) * ((1 / 2) * (∫ u₀ : Space3,
          ‖u₀‖ ^ 2 * φ₁ N (by omega) p.1 p.2 u₀) + (K / (2 * D)) * ∫ q : Space3 × Space3 × Space3,
          Φ ‖q.2.1‖ * φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2) + ∑ β : Fin 3, fderiv ℝ η p (0,
          EuclideanSpace.single β 1) * ((1 / 2) * ∫ u₀ : Space3, u₀ β * (‖u₀‖ ^ 2 * φ₁ N
          (by omega) p.1 p.2 u₀ + (K / D) * ∫ q : Space3 × Space3, Φ ‖q.1‖ * φ₂ N h2 p.1 p.2 u₀
          q.1 q.2))) - ∫ p : ℝ × Space3, η p * ((K / (D * ε N)) * ∑ β : Fin 3,
          ∫ q : Space3 × Space3 × Space3, Φ' ‖q.2.1‖ * (q.2.1 β / ‖q.2.1‖) *
          (q.1 β + (1 / 2) * q.2.2 β) * φ₂ N h2 p.1 p.2 q.1 q.2.1 q.2.2)
        else 0) atTop (𝓝 0)) ∧
      (∀ (l : ℕ) (hl1 : 1 ≤ l) (η : LocalBBGKYSpace l → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
        HasCompactSupport η → Tendsto (fun N ↦ if hl : l + 1 ≤ N then -(∫ p : LocalBBGKYSpace l,
          let ξ := p.2.2.2.1; let v := p.2.2.2.2
          let B₀ (α : Fin 3) : ℝ := K * ∑ j : Fin (l - 1), Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖)
          let B (i : Fin (l - 1)) (α : Fin 3) : ℝ := -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
            ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖))
          let φl := constrainedRescaledDensity ν R mN ε K Φ ρ u e N l hl1 (by omega)
            p.1 p.2.1 p.2.2.1 ξ v
          (ε N * (fderiv ℝ η p (1, 0, 0, 0, 0) + ∑ α : Fin 3, p.2.2.1 α *
            fderiv ℝ η p (0, EuclideanSpace.single α 1, 0, 0, 0)) + ∑ α : Fin 3, B₀ α *
            fderiv ℝ η p (0, 0, EuclideanSpace.single α 1, 0, 0) + ∑ i : Fin (l - 1), ∑ α : Fin 3,
            (v i α * fderiv ℝ η p (0, 0, 0, Pi.single i (EuclideanSpace.single α 1), 0) +
            (B i α - B₀ α) * fderiv ℝ η p (0, 0, 0, 0, Pi.single i (EuclideanSpace.single α 1)))) *
            φl) - (K / D) * ∫ p : LocalBBGKYSpace l, ∫ q : Space3 × Space3,
          let ξ' : Fin l → Space3 := fun j ↦ if hj : j.1 < l - 1 then p.2.2.2.1 ⟨j.1, hj⟩ else q.1
          let v' : Fin l → Space3 := fun j ↦ if hj : j.1 < l - 1 then p.2.2.2.2 ⟨j.1, hj⟩ else q.2
          let φl1 := constrainedRescaledDensity ν R mN ε K Φ ρ u e N (l + 1) (by omega) hl
            p.1 p.2.1 p.2.2.1 ξ' v'
          (∑ α : Fin 3, Φ' ‖q.1‖ * (q.1 α / ‖q.1‖) * fderiv ℝ η p (0, 0,
            EuclideanSpace.single α 1, 0, 0) + ∑ i : Fin (l - 1), ∑ α : Fin 3,
            (Φ' ‖p.2.2.2.1 i - q.1‖ * ((q.1 α - p.2.2.2.1 i α) / ‖p.2.2.2.1 i - q.1‖) -
            Φ' ‖q.1‖ * (q.1 α / ‖q.1‖)) *
            fderiv ℝ η p (0, 0, 0, 0, Pi.single i (EuclideanSpace.single α 1))) * φl1
          else 0) atTop (𝓝 0)) := Iff.rfl

end Papers.arxiv_2608_10612
