module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Analyticity, Derivatives, and Hadamard Factorization for Coulomb Potentials

This module establishes real-analyticity and explicit Taylor factorizations for inverse square
roots and Coulomb potentials, multivariate Hadamard zero-extraction, analyticity and homogeneity
of the harmonic polynomials `H₂, H₃, H₄`, and uniform `C^k(K)` bounds for parameter-dependent
real-analytic families.

## Main declarations

* `Papers.arxiv_2607_27197.analyticAt_inv_sqrt`: real-analyticity of `x ↦ (Real.sqrt x)⁻¹` on
  `(0, ∞)`.
* `Papers.arxiv_2607_27197.exists_analyticOnNhd_inv_sqrt_one_add_order4` and
  `Papers.arxiv_2607_27197.exists_analyticOnNhd_inv_sqrt_one_add_order5`: order-4 and order-5
  analytic Taylor factorizations of `u ↦ (Real.sqrt (1 + u))⁻¹` on `(-1, ∞)`.
* `Papers.arxiv_2607_27197.analyticAt_coulombPotential`,
  `Papers.arxiv_2607_27197.contDiffAt_coulombPotential`,
  `Papers.arxiv_2607_27197.contDiffAt_coulombPotential_prod`,
  `Papers.arxiv_2607_27197.gradient_coulombPotential`,
  `Papers.arxiv_2607_27197.fderiv_coulombPotential`, and
  `Papers.arxiv_2607_27197.electricField_eq_sum`: analyticity, smoothness, gradient, Fréchet
  derivative, and electric field formulas for Coulomb potentials away from the point charges.
* `Papers.arxiv_2607_27197.exists_analyticOnNhd_pow_mul_eq`: multivariate Hadamard
  factorization extracting a factor `t^k` from a real-analytic function vanishing to order `≥ k`
  along `t = 0`.
* `Papers.arxiv_2607_27197.analyticOnNhd_prod_cK_bound`: uniform `C^k(K)` bound on compact sets
  for real-analytic parameter families.

## Source correspondence

* `counterexample.tex` (Section 2, L147–170, Lemma 1
  `\label{lem:convergence}` at L186–229, electric field at L316–320).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open Filter Function InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace Gradient

/-! ### Section 1: Real-Analyticity and Taylor Factorization of Inverse Square Roots -/

/-- The square root function `Real.sqrt` is real-analytic at every positive real number. -/
theorem analyticAt_sqrt {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ Real.sqrt u := by
  have hcp : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) (u : ℂ) :=
    analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.2 hu)
  refine hcp.re_ofReal.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hcoe : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hcoe, ← Complex.ofReal_cpow hx0, Complex.ofReal_re, Real.sqrt_eq_rpow]

/-- `Real.sqrt` is real-analytic on `(0, ∞)`. -/
theorem analyticOnNhd_sqrt : AnalyticOnNhd ℝ Real.sqrt (Set.Ioi 0) :=
  fun _ hu ↦ analyticAt_sqrt hu

/-- The inverse square root `(Real.sqrt ·)⁻¹` is real-analytic at every positive real number. -/
theorem analyticAt_inv_sqrt {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (fun x : ℝ ↦ (Real.sqrt x)⁻¹) u := by
  have hcp : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) (u : ℂ) :=
    analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.2 hu)
  refine hcp.re_ofReal.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hcoe : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  rw [hcoe, ← Complex.ofReal_cpow hx0, Complex.ofReal_re, Real.rpow_neg hx0, Real.sqrt_eq_rpow]

/-- `x ↦ 1 / Real.sqrt x` is real-analytic at every positive real number. -/
private theorem analyticAt_one_div_sqrt {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (fun x : ℝ ↦ 1 / Real.sqrt x) u := by
  simpa only [one_div] using analyticAt_inv_sqrt hu

/-- `(Real.sqrt ·)⁻¹` is real-analytic on `(0, ∞)`. -/
theorem analyticOnNhd_inv_sqrt : AnalyticOnNhd ℝ (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Set.Ioi 0) :=
  fun _ hu ↦ analyticAt_inv_sqrt hu

/-- `x ↦ 1 / Real.sqrt x` is real-analytic on `(0, ∞)`. -/
private theorem analyticOnNhd_one_div_sqrt :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ 1 / Real.sqrt x) (Set.Ioi 0) :=
  fun _ hu ↦ analyticAt_one_div_sqrt hu

/-- Degree-4 Taylor polynomial of `u ↦ (Real.sqrt (1 + u))⁻¹` at `u = 0`. -/
noncomputable def invSqrtTaylorPoly4 (u : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 - (5 / 16 : ℝ) * u ^ 3 + (35 / 128 : ℝ) * u ^ 4

lemma invSqrtTaylorPoly4_def (u : ℝ) :
    invSqrtTaylorPoly4 u =
      1 - (1 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 - (5 / 16 : ℝ) * u ^ 3 +
        (35 / 128 : ℝ) * u ^ 4 := by
  unfold invSqrtTaylorPoly4; rfl

/-- Degree-5 Taylor polynomial of `u ↦ (Real.sqrt (1 + u))⁻¹` at `u = 0`. -/
noncomputable def invSqrtTaylorPoly5 (u : ℝ) : ℝ :=
  invSqrtTaylorPoly4 u - (63 / 256 : ℝ) * u ^ 5

lemma invSqrtTaylorPoly5_def (u : ℝ) :
    invSqrtTaylorPoly5 u =
      1 - (1 / 2 : ℝ) * u + (3 / 8 : ℝ) * u ^ 2 - (5 / 16 : ℝ) * u ^ 3 +
        (35 / 128 : ℝ) * u ^ 4 - (63 / 256 : ℝ) * u ^ 5 := by
  unfold invSqrtTaylorPoly5 invSqrtTaylorPoly4; rfl

private lemma one_sub_one_add_mul_invSqrtTaylorPoly5_sq (u : ℝ) :
    1 - (1 + u) * invSqrtTaylorPoly5 u ^ 2 =
      u ^ 6 * ((231 / 512 : ℝ) - (99 / 512 : ℝ) * u + (2079 / 16384 : ℝ) * u ^ 2 -
        (385 / 4096 : ℝ) * u ^ 3 + (4851 / 65536 : ℝ) * u ^ 4 -
        (3969 / 65536 : ℝ) * u ^ 5) := by
  rw [invSqrtTaylorPoly5_def]
  ring

private lemma analyticAt_invSqrtTaylorPoly5 (u : ℝ) :
    AnalyticAt ℝ invSqrtTaylorPoly5 u := by
  have heq : invSqrtTaylorPoly5 = fun x : ℝ ↦
      1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2 - (5 / 16 : ℝ) * x ^ 3 +
        (35 / 128 : ℝ) * x ^ 4 - (63 / 256 : ℝ) * x ^ 5 :=
    funext invSqrtTaylorPoly5_def
  rw [heq]
  fun_prop

/-- Order-5 analytic Taylor factorization of `u ↦ (Real.sqrt (1 + u))⁻¹` on `(-1, ∞)`. -/
theorem exists_analyticOnNhd_inv_sqrt_one_add_order5 :
    ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Set.Ioi (-1)) ∧
      ∀ u : ℝ, (Real.sqrt (1 + u))⁻¹ = invSqrtTaylorPoly5 u + u ^ 6 * R u := by
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt (1 + u))⁻¹ - invSqrtTaylorPoly5 u
  have hf_an : AnalyticOnNhd ℝ f (Set.Ioi (-1)) := by
    intro u hu
    have hinv : AnalyticAt ℝ (fun x : ℝ ↦ (Real.sqrt (1 + x))⁻¹) u :=
      (analyticAt_inv_sqrt (u := 1 + u) (by linarith [mem_Ioi.1 hu])).comp_of_eq
        (f := fun x : ℝ ↦ 1 + x) (analyticAt_const.add analyticAt_id) rfl
    exact hinv.sub (analyticAt_invSqrtTaylorPoly5 u)
  let denom : ℝ → ℝ := fun u ↦ (1 + u) * ((Real.sqrt (1 + u))⁻¹ + invSqrtTaylorPoly5 u)
  have hdenom0 : denom 0 = 2 := by
    dsimp only [denom]
    rw [add_zero, Real.sqrt_one, inv_one, invSqrtTaylorPoly5_def]
    norm_num
  have hdenom_an : AnalyticAt ℝ denom 0 := by
    have hinv0 : AnalyticAt ℝ (fun x : ℝ ↦ (Real.sqrt (1 + x))⁻¹) 0 :=
      (analyticAt_inv_sqrt (u := 1 + 0) (by norm_num)).comp_of_eq
        (f := fun x : ℝ ↦ 1 + x) (analyticAt_const.add analyticAt_id) rfl
    exact (analyticAt_const.add analyticAt_id).mul (hinv0.add (analyticAt_invSqrtTaylorPoly5 0))
  let qPoly : ℝ → ℝ := fun u ↦
    (231 / 512 : ℝ) - (99 / 512 : ℝ) * u + (2079 / 16384 : ℝ) * u ^ 2 -
      (385 / 4096 : ℝ) * u ^ 3 + (4851 / 65536 : ℝ) * u ^ 4 -
      (3969 / 65536 : ℝ) * u ^ 5
  have hq_an : AnalyticAt ℝ (fun u ↦ qPoly u / denom u) 0 :=
    (by fun_prop : AnalyticAt ℝ qPoly 0).div hdenom_an (by rw [hdenom0]; norm_num)
  have hord : (6 : ℕ∞) ≤ analyticOrderAt f 0 := by
    refine (natCast_le_analyticOrderAt (hf_an 0 (by norm_num))).2
      ⟨fun u ↦ qPoly u / denom u, hq_an, ?_⟩
    have hev_pos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < 1 + u :=
      (continuousAt_const (y := (0 : ℝ))).eventually_lt
        (continuousAt_const.add continuousAt_id) (by norm_num)
    have hev_ne : ∀ᶠ u in 𝓝 (0 : ℝ), denom u ≠ 0 :=
      hdenom_an.continuousAt.eventually_ne (by rw [hdenom0]; norm_num)
    filter_upwards [hev_pos, hev_ne] with u hu hdu
    have hsq : ((Real.sqrt (1 + u))⁻¹) ^ 2 = (1 + u)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hu.le]
    have hmul : f u * denom u = u ^ 6 * qPoly u := by
      calc f u * denom u
          = (1 + u) * (((Real.sqrt (1 + u))⁻¹) ^ 2 - invSqrtTaylorPoly5 u ^ 2) := by
              simp only [f, denom]; ring
        _ = (1 + u) * ((1 + u)⁻¹ - invSqrtTaylorPoly5 u ^ 2) := by rw [hsq]
        _ = 1 - (1 + u) * invSqrtTaylorPoly5 u ^ 2 := by
              rw [mul_sub, mul_inv_cancel₀ hu.ne']
        _ = u ^ 6 * qPoly u := one_sub_one_add_mul_invSqrtTaylorPoly5_sq u
    simp only [sub_zero, smul_eq_mul]
    rw [← mul_div_assoc, eq_div_iff hdu, hmul]
  obtain ⟨R, hR_an, hR_eq⟩ := hf_an.exists_eq_prod_pow_smul {0} (fun _ ↦ 6) (fun x hx ↦ by
    rcases Finset.mem_singleton.1 hx with rfl
    exact hord)
  refine ⟨R, hR_an, fun u ↦ ?_⟩
  have h := hR_eq u
  simp only [Finset.prod_singleton, sub_zero, smul_eq_mul, f] at h
  linarith

/-- Order-4 analytic Taylor factorization of `u ↦ (Real.sqrt (1 + u))⁻¹` on `(-1, ∞)`. -/
theorem exists_analyticOnNhd_inv_sqrt_one_add_order4 :
    ∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Set.Ioi (-1)) ∧
      ∀ u : ℝ, (Real.sqrt (1 + u))⁻¹ = invSqrtTaylorPoly4 u + u ^ 5 * R u := by
  obtain ⟨R5, hR5_an, hR5_eq⟩ := exists_analyticOnNhd_inv_sqrt_one_add_order5
  refine ⟨fun u ↦ -(63 / 256 : ℝ) + u * R5 u, ?_, fun u ↦ ?_⟩
  · exact analyticOnNhd_const.add (analyticOnNhd_id.mul hR5_an)
  · rw [hR5_eq u, invSqrtTaylorPoly5_def, invSqrtTaylorPoly4_def]
    ring

/-! ### Section 2: Analyticity, Smoothness, Gradient, and Derivative of `coulombPotential` -/

/-- Squared Euclidean distance `x ↦ ‖x - c‖ ^ 2` on `R3` is globally real-analytic. -/
theorem analyticAt_norm_sq_sub (c y : R3) :
    AnalyticAt ℝ (fun x : R3 ↦ ‖x - c‖ ^ 2) y := by
  have hcoord (i : Fin 3) : AnalyticAt ℝ (fun x : R3 ↦ x i) y := by
    let proj : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    exact proj.analyticAt y
  have hsum : AnalyticAt ℝ (fun x : R3 ↦ ∑ i : Fin 3, (x i - c i) ^ 2) y :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ((hcoord i).sub analyticAt_const).pow 2
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

/-- The inverse distance `y ↦ ‖y - c‖⁻¹` on `R3` is real-analytic away from `c`. -/
theorem analyticAt_inv_norm_sub {c x : R3} (hx : x ≠ c) :
    AnalyticAt ℝ (fun y : R3 ↦ ‖y - c‖⁻¹) x := by
  have hpos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx))
  have han : AnalyticAt ℝ (fun y : R3 ↦ (Real.sqrt (‖y - c‖ ^ 2))⁻¹) x :=
    (analyticAt_inv_sqrt hpos).comp (f := fun y : R3 ↦ ‖y - c‖ ^ 2)
      (analyticAt_norm_sq_sub c x)
  exact han.congr (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [Real.sqrt_sq (norm_nonneg _)])

/-- `coulombPotential a q` is real-analytic at every point away from the charge locations `a`. -/
theorem analyticAt_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) : AnalyticAt ℝ (coulombPotential a q) x := by
  have hsum : AnalyticAt ℝ (fun y : R3 ↦ ∑ i : Fin n, q i * ‖y - a i‖⁻¹) x :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      analyticAt_const.mul (analyticAt_inv_norm_sub (hx i))
  exact hsum.congr (Filter.Eventually.of_forall fun y ↦ by
    simp only [coulombPotential_def, div_eq_mul_inv])

/-- `coulombPotential a q` is real-analytic on `{x : R3 | ∀ i, x ≠ a i}`. -/
theorem analyticOnNhd_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) :
    AnalyticOnNhd ℝ (coulombPotential a q) {x : R3 | ∀ i, x ≠ a i} :=
  fun _ hx ↦ analyticAt_coulombPotential a q hx

/-- `coulombPotential a q` is `C^m` at every point away from the charge locations `a`. -/
theorem contDiffAt_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) {m : WithTop ℕ∞} : ContDiffAt ℝ m (coulombPotential a q) x :=
  (analyticAt_coulombPotential a q hx).contDiffAt.of_le le_top

/-- Jointly in `(q, x)`, the Coulomb potential `(q, x) ↦ coulombPotential a q x` is real-analytic
whenever `x` avoids all charge locations `a i`. -/
theorem analyticAt_coulombPotential_prod {n : ℕ} (a : Fin n → R3) {q : Fin n → ℝ} {x : R3}
    (hx : ∀ i, x ≠ a i) :
    AnalyticAt ℝ (fun p : (Fin n → ℝ) × R3 ↦ coulombPotential a p.1 p.2) (q, x) := by
  have hsum : AnalyticAt ℝ
      (fun p : (Fin n → ℝ) × R3 ↦ ∑ i : Fin n, p.1 i * ‖p.2 - a i‖⁻¹) (q, x) := by
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    have hq : AnalyticAt ℝ (fun p : (Fin n → ℝ) × R3 ↦ p.1 i) (q, x) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) R3)).analyticAt (q, x)
    have hinv : AnalyticAt ℝ (fun p : (Fin n → ℝ) × R3 ↦ ‖p.2 - a i‖⁻¹) (q, x) :=
      (analyticAt_inv_norm_sub (hx i)).comp_of_eq analyticAt_snd rfl
    exact hq.mul hinv
  exact hsum.congr (Filter.Eventually.of_forall fun p ↦ by
    simp only [coulombPotential_def, div_eq_mul_inv])

/-- Jointly in `(q, x)`, the Coulomb potential is `C^m` wherever `x` avoids `a i`. -/
theorem contDiffAt_coulombPotential_prod {n : ℕ} (a : Fin n → R3) {q : Fin n → ℝ} {x : R3}
    (hx : ∀ i, x ≠ a i) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun p : (Fin n → ℝ) × R3 ↦ coulombPotential a p.1 p.2) (q, x) :=
  (analyticAt_coulombPotential_prod a hx).contDiffAt.of_le le_top

/-- Exact gradient of `y ↦ ‖y - c‖⁻¹` away from `c`. -/
theorem hasGradientAt_inv_norm_sub {c x : R3} (hx : x ≠ c) :
    HasGradientAt (fun y : R3 ↦ ‖y - c‖⁻¹) (-(‖x - c‖ ^ 3)⁻¹ • (x - c)) x := by
  have hpos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx))
  have hne : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hsq_rt : Real.sqrt (‖x - c‖ ^ 2) = ‖x - c‖ := Real.sqrt_sq (norm_nonneg _)
  have h1d : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹)
      (-(1 / (2 * ‖x - c‖)) / ‖x - c‖ ^ 2) (‖x - c‖ ^ 2) := by
    have hs : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹)
        (-(1 / (2 * Real.sqrt (‖x - c‖ ^ 2))) / Real.sqrt (‖x - c‖ ^ 2) ^ 2) (‖x - c‖ ^ 2) :=
      (Real.hasDerivAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
    simpa only [hsq_rt] using hs
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : R3 ↦ ‖y - c‖ ^ 2) h1d
    (TauCeti.hasGradientAt_norm_sq_sub c x)
  have hfun : (fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘ (fun y : R3 ↦ ‖y - c‖ ^ 2) =
      fun y : R3 ↦ ‖y - c‖⁻¹ := by
    ext y
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun] at hcomp
  have hsmul : (-(1 / (2 * ‖x - c‖)) / ‖x - c‖ ^ 2) • ((2 : ℝ) • (x - c)) =
      -(‖x - c‖ ^ 3)⁻¹ • (x - c) := by
    rw [smul_smul]
    congr 1
    field_simp
  rwa [hsmul] at hcomp

/-- Exact gradient witness for `coulombPotential a q` away from the charge locations `a`. -/
theorem hasGradientAt_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) :
    HasGradientAt (coulombPotential a q) (-∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
  have hterm (i : Fin n) :
      HasFDerivAt (fun y : R3 ↦ q i / ‖y - a i‖)
        (toDual ℝ R3 (-(q i / ‖x - a i‖ ^ 3) • (x - a i))) x := by
    have hfd := (hasGradientAt_inv_norm_sub (hx i)).hasFDerivAt.const_mul (q i)
    have heq : (fun y : R3 ↦ q i * ‖y - a i‖⁻¹) = fun y : R3 ↦ q i / ‖y - a i‖ := by
      ext y; rw [div_eq_mul_inv]
    rw [heq] at hfd
    refine hfd.congr_fderiv ?_
    rw [← map_smul, smul_smul]
    congr 2
    ring_nf
  have hsum : HasFDerivAt (fun y : R3 ↦ ∑ i : Fin n, q i / ‖y - a i‖)
      (toDual ℝ R3 (-∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) • (x - a i))) x := by
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv (by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_smul, map_neg])
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [coulombPotential_def])

/-- Closed-form gradient formula for `coulombPotential a q` away from the charge locations `a`. -/
theorem gradient_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) :
    ∇ (coulombPotential a q) x = -∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) • (x - a i) :=
  (hasGradientAt_coulombPotential a q hx).gradient

/-- Closed-form Fréchet derivative of `coulombPotential a q` away from the charge locations `a`. -/
theorem fderiv_coulombPotential {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) :
    fderiv ℝ (coulombPotential a q) x =
      -∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) • innerSL ℝ (x - a i) := by
  have h := (hasGradientAt_coulombPotential a q hx).hasFDerivAt.fderiv
  rw [h, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  ext v
  simp [toDual_apply_apply, innerSL_apply_apply]

/-- Closed-form electric field `-∇ (coulombPotential a q) x` away from the charge locations `a`. -/
theorem electricField_eq_sum {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ) {x : R3}
    (hx : ∀ i, x ≠ a i) :
    electricField a q x = ∑ i : Fin n, (q i / ‖x - a i‖ ^ 3) • (x - a i) := by
  rw [electricField_def, gradient_coulombPotential a q hx, neg_neg]

/-! ### Section 3: Multivariate Hadamard Factorization and Uniform `C^k(K)` Bounds -/

/-- Multivariable Hadamard factorization on an open neighborhood `W` of `{0} ×ˢ univ`: if `G` is
real-analytic on `W` and vanishes to order at least `k` in the first variable along `{0} ×ˢ univ`,
then `G (t, X) = t ^ k * R (t, X)` globally for a function `R` real-analytic on `W`. -/
theorem exists_analyticOnNhd_pow_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (ℝ × E)} (hW : IsOpen W) (hW0 : ∀ X : E, (0, X) ∈ W) {G : ℝ × E → ℝ}
    (hG : AnalyticOnNhd ℝ G W) (k : ℕ)
    (hk : ∀ X : E, (k : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ ↦ G (τ, X)) 0) :
    ∃ R : ℝ × E → ℝ, AnalyticOnNhd ℝ R W ∧ ∀ p : ℝ × E, G p = p.1 ^ k * R p := by
  let R : ℝ × E → ℝ := fun p ↦ (swap dslope (0 : ℝ))^[k] (fun τ ↦ G (τ, p.2)) p.1
  have hfac (p : ℝ × E) : G p = p.1 ^ k * R p := by
    have hz : ∀ j < k, (swap dslope (0 : ℝ))^[j] (fun τ ↦ G (τ, p.2)) 0 = 0 := fun j hj ↦
      TauCeti.iterate_dslope_apply_eq_zero_of_lt (hk p.2) hj
    simpa only [sub_zero, smul_eq_mul, R] using (pow_sub_smul_iterate_dslope_of_zero k hz p.1).symm
  refine ⟨R, fun ⟨t₀, X₀⟩ hp ↦ ?_, hfac⟩
  rcases ne_or_eq t₀ 0 with ht₀ | rfl
  · have hopen : IsOpen (W ∩ {p : ℝ × E | p.1 ≠ 0}) := hW.inter (isOpen_ne.preimage continuous_fst)
    have hdiv : AnalyticAt ℝ (fun p : ℝ × E ↦ G p / p.1 ^ k) (t₀, X₀) :=
      (hG (t₀, X₀) hp).div (analyticAt_fst.pow k) (pow_ne_zero k ht₀)
    refine hdiv.congr ?_
    filter_upwards [hopen.mem_nhds ⟨hp, ht₀⟩] with p ⟨_, hp1⟩
    rw [hfac p, mul_div_cancel_left₀ _ (pow_ne_zero k hp1)]
  · let G' : E × ℝ → ℝ := fun q ↦ G (q.2, q.1)
    have hG' : AnalyticAt ℝ G' (X₀, 0) :=
      (hG (0, X₀) (hW0 X₀)).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    have hord' : ∀ᶠ X in 𝓝 X₀, (k : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ ↦ G' (X, τ)) 0 :=
      Filter.Eventually.of_forall hk
    obtain ⟨u, hu_an, hGu⟩ := hG'.eventually_natCast_le_analyticOrderAt_iff.1 hord'
    let v : ℝ × E → ℝ := fun p ↦ u (p.2, p.1)
    have hv_an : AnalyticAt ℝ v (0, X₀) :=
      hu_an.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    have hGu' : ∀ᶠ p : ℝ × E in 𝓝 (0, X₀), G p = p.1 ^ k * v p := by
      have hswap : Tendsto (Prod.swap : ℝ × E → E × ℝ) (𝓝 (0, X₀)) (𝓝 (X₀, 0)) :=
        continuous_swap.continuousAt.tendsto
      filter_upwards [hswap.eventually hGu] with p hp
      simpa [G', v, Prod.swap] using hp
    have hW_nhds : ∀ᶠ p : ℝ × E in 𝓝 (0, X₀), p ∈ W := hW.mem_nhds hp
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hGu'.and (hW_nhds.and hv_an.eventually_analyticAt))
    refine hv_an.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0, X₀) hr] with ⟨t, X⟩ hmem
    rcases ne_or_eq t 0 with ht | rfl
    · have hEq : t ^ k * R (t, X) = t ^ k * v (t, X) := by
        rw [← hfac (t, X), (hball (t, X) hmem).1]
      exact (mul_left_cancel₀ (pow_ne_zero k ht) hEq).symm
    · have hSliceG : AnalyticAt ℝ (fun τ : ℝ ↦ G (τ, X)) 0 :=
        (hG (0, X) (hW0 X)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hSliceR : ContinuousAt (fun τ : ℝ ↦ R (τ, X)) 0 :=
        (hSliceG.iterate_dslope k).continuousAt
      have hSliceV : ContinuousAt (fun τ : ℝ ↦ v (τ, X)) 0 :=
        ((hball (0, X) hmem).2.2.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).continuousAt
      have hdistX : dist X X₀ < r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem
        exact hmem.2
      refine tendsto_nhds_unique_of_eventuallyEq (hSliceV.continuousWithinAt (s := ({(0 : ℝ)}ᶜ)))
        (hSliceR.continuousWithinAt (s := ({(0 : ℝ)}ᶜ))) ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr),
        self_mem_nhdsWithin] with τ hτ hτ_ne
      have hτX : (τ, X) ∈ Metric.ball (0, X₀) r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa only [Metric.mem_ball] using hτ, hdistX⟩
      have hEq : τ ^ k * R (τ, X) = τ ^ k * v (τ, X) := by
        rw [← hfac (τ, X), (hball (τ, X) hτX).1]
      exact (mul_left_cancel₀ (pow_ne_zero k hτ_ne) hEq).symm

/-! ### Section 4: Coordinate Analyticity, Harmonic Polynomials, and Uniform `C^k(K)` Bounds -/

/-- Coordinate expression for the squared Euclidean norm in `R3`. -/
lemma r3_norm_sq (X : R3) : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
  simpa only [vec3_eta] using norm_sq_vec3 (X 0) (X 1) (X 2)

/-- Each Cartesian coordinate projection on `R3` is real-analytic everywhere. -/
lemma analyticAt_r3_coord (i : Fin 3) (y : R3) : AnalyticAt ℝ (fun x : R3 ↦ x i) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt y

/-- Each Cartesian coordinate projection on `R3` is real-analytic on `Set.univ`. -/
lemma analyticOnNhd_r3_coord (i : Fin 3) :
    AnalyticOnNhd ℝ (fun x : R3 ↦ x i) Set.univ :=
  fun y _ ↦ analyticAt_r3_coord i y

/-- The first projection `ℝ × R3 → ℝ` is real-analytic on `Set.univ`. -/
lemma analyticOnNhd_prod_fst_real : AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ p.1) Set.univ :=
  fun _ _ ↦ analyticAt_fst

/-- Coordinate projections of the `R3` factor on `ℝ × R3` are real-analytic on `Set.univ`. -/
lemma analyticOnNhd_prod_coord (i : Fin 3) :
    AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ p.2 i) Set.univ :=
  fun p _ ↦ (analyticAt_r3_coord i p.2).comp_of_eq analyticAt_snd rfl

/-- The squared Euclidean norm on `R3` is real-analytic on `Set.univ`. -/
lemma analyticOnNhd_norm_sq_r3 : AnalyticOnNhd ℝ (fun x : R3 ↦ ‖x‖ ^ 2) Set.univ := by
  intro y _
  simpa only [sub_zero] using analyticAt_norm_sq_sub (0 : R3) y

/-- The squared Euclidean norm of the `R3` factor on `ℝ × R3` is real-analytic on `Set.univ`. -/
lemma analyticOnNhd_prod_norm_sq :
    AnalyticOnNhd ℝ (fun p : ℝ × R3 ↦ ‖p.2‖ ^ 2) Set.univ :=
  fun p _ ↦ (analyticOnNhd_norm_sq_r3 p.2 trivial).comp_of_eq analyticAt_snd rfl

/-- `harmonicH2` is globally real-analytic on `R3`. -/
theorem analyticOnNhd_harmonicH2 : AnalyticOnNhd ℝ harmonicH2 Set.univ := by
  have heq : harmonicH2 = fun x : R3 ↦ x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2 :=
    funext harmonicH2_def
  rw [heq]
  exact (((analyticOnNhd_r3_coord 0).pow 2).add ((analyticOnNhd_r3_coord 1).pow 2)).sub
    (analyticOnNhd_const.mul ((analyticOnNhd_r3_coord 2).pow 2))

/-- `harmonicH3` is globally real-analytic on `R3`. -/
theorem analyticOnNhd_harmonicH3 : AnalyticOnNhd ℝ harmonicH3 Set.univ := by
  have heq : harmonicH3 = fun x : R3 ↦ x 0 ^ 3 - 3 * x 0 * x 1 ^ 2 :=
    funext harmonicH3_def
  rw [heq]
  exact ((analyticOnNhd_r3_coord 0).pow 3).sub
    ((analyticOnNhd_const.mul (analyticOnNhd_r3_coord 0)).mul ((analyticOnNhd_r3_coord 1).pow 2))

/-- `harmonicH4` is globally real-analytic on `R3`. -/
theorem analyticOnNhd_harmonicH4 : AnalyticOnNhd ℝ harmonicH4 Set.univ := by
  have heq : harmonicH4 = fun x : R3 ↦
      3 * (x 0 ^ 2 + x 1 ^ 2) ^ 2 - 24 * (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 + 8 * x 2 ^ 4 :=
    funext harmonicH4_def
  rw [heq]
  have hr2 : AnalyticOnNhd ℝ (fun x : R3 ↦ x 0 ^ 2 + x 1 ^ 2) Set.univ :=
    ((analyticOnNhd_r3_coord 0).pow 2).add ((analyticOnNhd_r3_coord 1).pow 2)
  exact ((analyticOnNhd_const.mul (hr2.pow 2)).sub
    ((analyticOnNhd_const.mul hr2).mul ((analyticOnNhd_r3_coord 2).pow 2))).add
    (analyticOnNhd_const.mul ((analyticOnNhd_r3_coord 2).pow 4))

/-- Degree-2 homogeneity of `harmonicH2`. -/
lemma harmonicH2_smul (c : ℝ) (X : R3) : harmonicH2 (c • X) = c ^ 2 * harmonicH2 X := by
  simp only [harmonicH2_def, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Degree-3 homogeneity of `harmonicH3`. -/
lemma harmonicH3_smul (c : ℝ) (X : R3) : harmonicH3 (c • X) = c ^ 3 * harmonicH3 X := by
  simp only [harmonicH3_def, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Degree-4 homogeneity of `harmonicH4`. -/
lemma harmonicH4_smul (c : ℝ) (X : R3) : harmonicH4 (c • X) = c ^ 4 * harmonicH4 X := by
  simp only [harmonicH4_def, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma exists_tube_of_isCompact {U : Set (ℝ × R3)} (hU : IsOpen U) {K : Set R3}
    (hK : IsCompact K) (hUK : ∀ X ∈ K, (0, X) ∈ U) :
    ∃ δ > 0, ∃ V : Set R3, IsOpen V ∧ K ⊆ V ∧ Metric.ball (0 : ℝ) δ ×ˢ V ⊆ U := by
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t, X⟩ ⟨ht, hXK⟩
    rcases mem_singleton_iff.1 ht with rfl
    exact hUK X hXK
  obtain ⟨u, V, hu, hV, h0u, hKV, huV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (h0u rfl))
  exact ⟨δ, hδ, V, hV, hKV, (Set.prod_mono_left hball).trans huV⟩

/-- Uniform `C^k(K)` bound on the `R3` partial derivatives of a real-analytic family
`Ψ : ℝ × R3 → ℝ` near `{0} × K` for compact `K`. -/
theorem analyticOnNhd_prod_cK_bound {U : Set (ℝ × R3)} (hU : IsOpen U)
    {Ψ : ℝ × R3 → ℝ} (hΨ : AnalyticOnNhd ℝ Ψ U) {K : Set R3} (hK : IsCompact K)
    (hUK : ∀ X ∈ K, (0, X) ∈ U) (k : ℕ) :
    ∃ A ≥ 0, ∃ δ > 0, ∃ V : Set R3, IsOpen V ∧ K ⊆ V ∧ Metric.ball (0 : ℝ) δ ×ˢ V ⊆ U ∧
      ∀ t ∈ Metric.closedBall (0 : ℝ) (δ / 2), ∀ j ≤ k, ∀ X ∈ K,
        ‖iteratedFDeriv ℝ j (fun Y ↦ Ψ (t, Y)) X‖ ≤ A := by
  obtain ⟨δ, hδ, V, hV, hKV, hsub⟩ := exists_tube_of_isCompact hU hK hUK
  let P : Set (ℝ × R3) := Metric.ball (0 : ℝ) δ ×ˢ V
  have hP_open : IsOpen P := Metric.isOpen_ball.prod hV
  have hΨ_cd : ContDiffOn ℝ k Ψ P :=
    (hΨ.mono hsub).contDiffOn hP_open.uniqueDiffOn
  have hK' : IsCompact (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
    (isCompact_closedBall (0 : ℝ) (δ / 2)).prod hK
  have hK'_sub : Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K ⊆ P :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) hKV
  obtain ⟨A, hA0, hA⟩ :=
    hΨ_cd.exists_nonneg_bound_iteratedFDeriv_of_isOpen hP_open hK' hK'_sub
  refine ⟨A, hA0, δ, hδ, V, hV, hKV, hsub, fun t ht j hj X hX ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ :=
    Metric.closedBall_subset_ball (by linarith) ht
  have hXV : X ∈ V := hKV hX
  have hprod := hΨ_cd.iteratedFDerivWithin_prod_right hP_open.uniqueDiffOn j
    (by exact_mod_cast hj) ht_ball hXV
  rw [iteratedFDerivWithin_of_isOpen j hV hXV,
    iteratedFDerivWithin_of_isOpen j hP_open ⟨ht_ball, hXV⟩] at hprod
  rw [hprod]
  have hnorm := (iteratedFDeriv ℝ j Ψ (t, X)).norm_compContinuous_linearIsometry_le
    (fun _ : Fin j ↦ LinearIsometry.inr ℝ ℝ R3)
  exact hnorm.trans (hA j hj (t, X) ⟨ht, hX⟩)


end Papers.arxiv_2607_27197
