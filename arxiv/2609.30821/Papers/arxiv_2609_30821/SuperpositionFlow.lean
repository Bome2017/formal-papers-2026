module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2609_30821.OccupationMeasures
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Lipschitz
import PaperLib.Analysis.Convolution.SupNormMollifier
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Mollified ODE Flows, Backward-Transport Estimates, and Radon Uniqueness for Superposition

This module develops the Lipschitz extension, smooth mollified ODE flow approximations, backward
transport test-function estimates, resolvent PDE uniqueness, and Radon measure comparison and
uniqueness lemmas used to prove the infinite-horizon Superposition Principle in Sehnalová and
Korda, *Bounding extreme events in dynamical systems over an infinite time horizon*
(`arXiv:2609.30821v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.exists_lipschitzWith_extension_euclid`,
  `Papers.arxiv_2609_30821.liouvilleOp_eq_of_eqOn`,
  `Papers.arxiv_2609_30821.IsLiouvilleSolution.extend_univ`: global Lipschitz extension of a
  vector field from `X ⊆ ℝⁿ` to `ℝⁿ` and extension of standard weak Liouville solutions to ambient
  state space.
- `Papers.arxiv_2609_30821.exists_smooth_lipschitz_approx`,
  `Papers.arxiv_2609_30821.contDiff_two_globalSolution`,
  `Papers.arxiv_2609_30821.contDiff_top_globalSolution`,
  `Papers.arxiv_2609_30821.norm_fderiv_globalSolution_le`,
  `Papers.arxiv_2609_30821.norm_globalSolution_zero_le`,
  `Papers.arxiv_2609_30821.norm_le_exp_mul_globalSolution`,
  `Papers.arxiv_2609_30821.norm_globalSolution_sub_le`: uniform `C^∞` Lipschitz mollification on
  `ℝⁿ` together with spatial Fréchet derivative, coercivity, and Grönwall trajectory approximation
  bounds for `ODE.globalSolution`.
- `Papers.arxiv_2609_30821.timeCutoff`,
  `Papers.arxiv_2609_30821.integral_timeCutoff_backwardFlow_le`,
  `Papers.arxiv_2609_30821.integrable_backwardFlow`,
  `Papers.arxiv_2609_30821.integral_backwardFlow_le`,
  `Papers.arxiv_2609_30821.integral_eq_of_isLiouvilleSolution_univ`: smooth monotone time cutoffs,
  backward-flow terminal-to-initial test-function inequalities, and mollified resolvent test
  uniqueness for solutions of the weak Liouville equation.
- `Papers.arxiv_2609_30821.le_of_forall_compactC1_spatial_integral_le`,
  `Papers.arxiv_2609_30821.eq_of_forall_isCompactC1Test_integral_eq`,
  `Papers.arxiv_2609_30821.isFiniteMeasure_terminal_of_isLiouvilleSolution`,
  `Papers.arxiv_2609_30821.backwardFlow_pushforward_le`,
  `Papers.arxiv_2609_30821.eq_of_isLiouvilleSolution_univ`: Radon measure order characterization
  on `{0} × ℝⁿ`, Radon uniqueness on `[0, ∞) × ℝⁿ` from `IsCompactC1Test` integrals, terminal mass
  finiteness, backward-flow pushforward domination `B_# μ_T ≤ μ_0`, and uniqueness of the
  occupation measure `μ`.

## Source correspondence

- Appendix A, proof of `\label{thm:superposition}`, ambient Lipschitz extension and mollification
  reduction (`main_submitted.tex`, lines 1738–1744): `exists_lipschitzWith_extension_euclid`,
  `IsLiouvilleSolution.extend_univ`, `exists_smooth_lipschitz_approx`,
  `norm_fderiv_globalSolution_le`, `norm_le_exp_mul_globalSolution`, `norm_globalSolution_sub_le`.
- Appendix A, *Relation between `\mu_0` and `\mu_{\mathrm{T}}`* (`main_submitted.tex`,
  lines 1745–1799): `timeCutoff`, `integral_timeCutoff_backwardFlow_le`, `integrable_backwardFlow`,
  `integral_backwardFlow_le`, `le_of_forall_compactC1_spatial_integral_le`,
  `isFiniteMeasure_terminal_of_isLiouvilleSolution`, `backwardFlow_pushforward_le`.
- Appendix A, *Uniqueness* (`main_submitted.tex`, lines 1875–1905):
  `integral_eq_of_isLiouvilleSolution_univ`, `eq_of_forall_isCompactC1Test_integral_eq`,
  `eq_of_isLiouvilleSolution_univ`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Global Lipschitz Extension and Ambient Liouville Equation -/

private theorem norm_toLp_le_sqrt_mul {n : ℕ} (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt (n : ℝ) * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n, ‖z i‖ ^ 2) ≤ (n : ℝ) * ‖z‖ ^ 2 := by
    calc
      (∑ i : Fin n, ‖z i‖ ^ 2) ≤ ∑ _i : Fin n, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (z i), norm_le_pi_norm z i]) (norm_le_pi_norm z i)
      _ = (n : ℝ) * ‖z‖ ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin n, ‖z i‖ ^ 2) ≤ Real.sqrt ((n : ℝ) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * ‖z‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg z)]

/-- Any `L`-Lipschitz map defined on a subset `X ⊆ ℝⁿ` admits a globally Lipschitz extension to
all of `ℝⁿ` agreeing with `f` on `X`. -/
theorem exists_lipschitzWith_extension_euclid {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      LipschitzWith K v ∧ Set.EqOn v f X := by
  have hcoord : ∀ i : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzWith L g ∧ Set.EqOn (fun x ↦ (f x).ofLp i) g X := fun i ↦ by
    have hfi : LipschitzOnWith L (fun x ↦ (f x).ofLp i) X :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.dist_eq, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (f x - f y) i).trans
          (by simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy)
    exact hfi.extend_real
  choose g hg_lip hg_eq using hcoord
  let sN : ℝ≥0 := Real.toNNReal (Real.sqrt (n : ℝ))
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)
  refine ⟨v, sN * L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · have hpi : ‖(fun i ↦ g i x - g i y)‖ ≤ (L : ℝ) * dist x y :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).mpr fun i ↦ by
        simpa [Real.dist_eq, Real.norm_eq_abs] using (hg_lip i).dist_le_mul x y
    have hsub : v x - v y = WithLp.toLp 2 (fun i ↦ g i x - g i y) := rfl
    rw [dist_eq_norm, hsub]
    calc
      ‖(WithLp.toLp 2 (fun i ↦ g i x - g i y) : EuclideanSpace ℝ (Fin n))‖
          ≤ Real.sqrt (n : ℝ) * ‖(fun i ↦ g i x - g i y)‖ := norm_toLp_le_sqrt_mul _
      _ ≤ Real.sqrt (n : ℝ) * ((L : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _)
      _ = ((sN * L : ℝ≥0) : ℝ) * dist x y := by
            simp [sN, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_assoc]
  · ext i
    exact (hg_eq i hx).symm

/-- Two vector fields agreeing on `X` induce the same weak Liouville operator at every point of
`[0, ∞) × X`. -/
theorem liouvilleOp_eq_of_eqOn {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {v f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hvf : Set.EqOn v f X)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Set.Ici (0 : ℝ) ×ˢ X) :
    liouvilleOp v φ p = liouvilleOp f φ p := by
  simp [liouvilleOp_def, hvf hp.2]

/-- Extending a vector field `f` outside `X` preserves standard weak Liouville solutions supported
on `[0, ∞) × X`. -/
theorem IsLiouvilleSolution.extend_univ {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution X X₀ f μ₀ μ μT) (hvf : Set.EqOn v f X) :
    IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT := by
  rw [isLiouvilleSolution_iff] at hsol ⊢
  rcases hsol with ⟨hμ₀, hμ, hμT, heq⟩
  refine ⟨hμ₀, hμ.mono (Set.prod_mono_right (Set.subset_univ X)),
    hμT.mono (Set.prod_mono_right (Set.subset_univ X)), fun φ hφ ↦ ?_⟩
  have hcongr : ∫ p, liouvilleOp v φ p ∂μ = ∫ p, liouvilleOp f φ p ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_mem] with p hp using liouvilleOp_eq_of_eqOn hvf φ hp
  rw [hcongr]
  exact heq φ hφ

/-! ### Part 2: Smooth Mollified Lipschitz Approximations and ODE Flow Estimates -/

/-- Any globally `K`-Lipschitz vector field `v` on `ℝⁿ` admits a family `vApprox ε` of smooth
(`C^∞`) vector fields that are uniformly `K'`-Lipschitz for a constant `K'` independent of `ε` and
approximate `v` uniformly within `C * ε` for all `ε > 0`. -/
theorem exists_smooth_lipschitz_approx {n : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v) :
    ∃ (vApprox : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (K' : ℝ≥0) (C : ℝ),
      0 ≤ C ∧
      (∀ ε : ℝ, ContDiff ℝ (⊤ : ℕ∞) (vApprox ε)) ∧
      (∀ ε : ℝ, LipschitzWith K' (vApprox ε)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ x, ‖vApprox ε x - v x‖ ≤ C * ε) := by
  let sN : ℝ≥0 := Real.toNNReal (Real.sqrt (n : ℝ))
  have hsN : (sN : ℝ) = Real.sqrt (n : ℝ) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  let K₀ : ℝ≥0 := K * sN
  let w : Fin n → (Fin n → ℝ) → ℝ := fun i z ↦ (v (WithLp.toLp 2 z)).ofLp i
  have hw_lip : ∀ i : Fin n, LipschitzWith K₀ (w i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      have h1 := PiLp.norm_apply_le (v (WithLp.toLp 2 z₁) - v (WithLp.toLp 2 z₂)) i
      have h2 : ‖v (WithLp.toLp 2 z₁) - v (WithLp.toLp 2 z₂)‖ ≤
          (K : ℝ) * ‖(WithLp.toLp 2 (z₁ - z₂) : EuclideanSpace ℝ (Fin n))‖ := by
        simpa [dist_eq_norm] using hv.dist_le_mul (WithLp.toLp 2 z₁) (WithLp.toLp 2 z₂)
      have h3 := norm_toLp_le_sqrt_mul (z₁ - z₂)
      calc
        ‖w i z₁ - w i z₂‖ ≤ (K : ℝ) * (Real.sqrt (n : ℝ) * ‖z₁ - z₂‖) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg))
        _ = (K₀ : ℝ) * dist z₁ z₂ := by simp [K₀, hsN, dist_eq_norm, mul_assoc]
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let vApprox : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun ε x ↦ WithLp.toLp 2 (fun i ↦ MeasureTheory.supNormMollify ε (w i) x.ofLp)
  refine ⟨vApprox, sN * K₀, (sN : ℝ) * (K₀ : ℝ), by positivity, ?_, ?_, ?_⟩
  · intro ε
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Fin n → ℝ ↦ fun i : Fin n ↦ MeasureTheory.supNormMollify ε (w i) z) :=
      contDiff_pi.mpr fun i ↦
        MeasureTheory.contDiff_supNormMollify_of_lipschitzWith ε (hw_lip i)
    exact e.symm.contDiff.comp (hpi.comp e.contDiff)
  · intro ε
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hpi : ‖(fun i ↦ MeasureTheory.supNormMollify ε (w i) x₁.ofLp -
        MeasureTheory.supNormMollify ε (w i) x₂.ofLp)‖ ≤ (K₀ : ℝ) * ‖x₁ - x₂‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        have hlip := ((hw_lip i).supNormMollify ε).dist_le_mul x₁.ofLp x₂.ofLp
        rw [Real.dist_eq, dist_eq_norm] at hlip
        have hle : ‖x₁.ofLp - x₂.ofLp‖ ≤ ‖x₁ - x₂‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ PiLp.norm_apply_le (x₁ - x₂) j
        simpa [Real.norm_eq_abs] using
          hlip.trans (mul_le_mul_of_nonneg_left hle K₀.coe_nonneg)
    have hsub : vApprox ε x₁ - vApprox ε x₂ = WithLp.toLp 2 (fun i ↦
        MeasureTheory.supNormMollify ε (w i) x₁.ofLp -
          MeasureTheory.supNormMollify ε (w i) x₂.ofLp) := rfl
    rw [dist_eq_norm, dist_eq_norm, hsub]
    calc
      ‖(WithLp.toLp 2 _ : EuclideanSpace ℝ (Fin n))‖
          ≤ Real.sqrt (n : ℝ) * ((K₀ : ℝ) * ‖x₁ - x₂‖) :=
            (norm_toLp_le_sqrt_mul _).trans
              (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))
      _ = ((sN * K₀ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by simp [hsN, mul_assoc]
  · intro ε hε x
    let diffPi : Fin n → ℝ := fun i ↦ MeasureTheory.supNormMollify ε (w i) x.ofLp - w i x.ofLp
    have hpi_le : ‖diffPi‖ ≤ (K₀ : ℝ) * ε :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simpa [diffPi, Real.norm_eq_abs] using
          MeasureTheory.abs_supNormMollify_sub_self_le hε (hw_lip i) x.ofLp
    have hsub : vApprox ε x - v x = WithLp.toLp 2 diffPi := rfl
    rw [hsub]
    calc
      ‖(WithLp.toLp 2 diffPi : EuclideanSpace ℝ (Fin n))‖
          ≤ Real.sqrt (n : ℝ) * ((K₀ : ℝ) * ε) :=
            (norm_toLp_le_sqrt_mul diffPi).trans
              (mul_le_mul_of_nonneg_left hpi_le (Real.sqrt_nonneg _))
      _ = (sN : ℝ) * (K₀ : ℝ) * ε := by rw [← hsN, mul_assoc]

/-- Joint `C²` regularity of `ODE.globalSolution` for a `C²` globally Lipschitz vector field. -/
theorem contDiff_two_globalSolution {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : LipschitzWith K₀ w) (hws : ContDiff ℝ 2 w) :
    ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ODE.globalSolution w hw q.1 q.2) :=
  ODE.contDiff_globalSolution (n := 1) w hw hws

/-- Joint `C^∞` regularity of `ODE.globalSolution` for a `C^∞` globally Lipschitz vector field. -/
theorem contDiff_top_globalSolution {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : LipschitzWith K₀ w) (hws : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ODE.globalSolution w hw q.1 q.2) :=
  ODE.contDiff_globalSolution (n := ⊤) w hw (by simpa using hws)

/-- Spatial Fréchet derivative bound for the global ODE flow of a `K₀`-Lipschitz vector field. -/
theorem norm_fderiv_globalSolution_le {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : LipschitzWith K₀ w)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y ↦ ODE.globalSolution w hw y t) x‖ ≤ Real.exp ((K₀ : ℝ) * |t|) := by
  let L : ℝ≥0 := ⟨Real.exp ((K₀ : ℝ) * |t|), (Real.exp_pos _).le⟩
  have hlip : LipschitzWith L (fun y ↦ ODE.globalSolution w hw y t) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have hd := ODE.dist_globalSolution_le w hw y₁ y₂ t
      rwa [mul_comm (dist y₁ y₂)] at hd
  exact norm_fderiv_le_of_lipschitz ℝ hlip

private theorem gronwallBound_zero_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (t : ℝ) :
    gronwallBound 0 K ε t ≤ ε * t * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    simp only [zero_mul, zero_add]
    have hexp : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
      have h1 : 1 - Real.exp (-(K * t)) ≤ K * t := by
        linarith [Real.add_one_le_exp (-(K * t))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * t)).le
      have hprod : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show (1 - Real.exp (-(K * t))) * Real.exp (K * t) = Real.exp (K * t) - 1 by
        ring_nf; linarith [hprod]]
    calc
      ε / K * (Real.exp (K * t) - 1)
          ≤ ε / K * (K * t * Real.exp (K * t)) :=
            mul_le_mul_of_nonneg_left hexp (div_nonneg hε hK)
      _ = ε * t * Real.exp (K * t) := by field_simp [hK0]

private theorem norm_globalSolution_sub_le_of_nonneg {n : ℕ} {K K₀ : ℝ≥0}
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (hw : LipschitzWith K₀ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hvw : ∀ z, ‖w z - v z‖ ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ODE.globalSolution w hw x t - ODE.globalSolution v hv x t‖ ≤
      δ * t * Real.exp ((K : ℝ) * t) := by
  let fw := ODE.globalSolution w hw x
  let fv := ODE.globalSolution v hv x
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ v z) (K := K)
    (a := 0) (b := t) (f := fw) (f' := fun s ↦ w (fw s)) (εf := δ)
    (g := fv) (g' := fun s ↦ v (fv s)) (εg := 0) (δ := 0)
    (fun _ ↦ hv)
    (ODE.continuous_globalSolution_apply w hw x).continuousOn
    (fun s _ ↦ (ODE.hasDerivAt_globalSolution w hw x s).hasDerivWithinAt)
    (fun s _ ↦ by simpa [dist_eq_norm] using hvw (fw s))
    (ODE.continuous_globalSolution_apply v hv x).continuousOn
    (fun s _ ↦ (ODE.hasDerivAt_globalSolution v hv x s).hasDerivWithinAt)
    (fun s _ ↦ by simp)
    (by simp [fw, fv])
    t ⟨ht, le_rfl⟩
  rw [dist_eq_norm, add_zero, sub_zero] at h
  exact h.trans (gronwallBound_zero_le K.coe_nonneg hδ t)

/-- Quantitative Grönwall trajectory approximation bound between the global flows of two Lipschitz
vector fields uniformly `δ`-close on `ℝⁿ`. -/
theorem norm_globalSolution_sub_le {n : ℕ} {K K₀ : ℝ≥0}
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LipschitzWith K v) (hw : LipschitzWith K₀ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hvw : ∀ z, ‖w z - v z‖ ≤ δ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ODE.globalSolution w hw x t - ODE.globalSolution v hv x t‖ ≤
      δ * |t| * Real.exp ((K : ℝ) * |t|) := by
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using norm_globalSolution_sub_le_of_nonneg hv hw hδ hvw ht x
  · have h := norm_globalSolution_sub_le_of_nonneg (v := fun z ↦ -v z) (w := fun z ↦ -w z)
      hv.neg hw.neg hδ
      (fun z ↦ by rw [show -w z - -v z = -(w z - v z) by abel, norm_neg]; exact hvw z)
      (t := -t) (by linarith) x
    rw [← ODE.globalSolution_neg w hw x (-t), ← ODE.globalSolution_neg v hv x (-t), neg_neg] at h
    simpa [abs_of_nonpos ht] using h

private theorem norm_globalSolution_zero_le_of_nonneg {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : LipschitzWith K₀ w)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ODE.globalSolution w hw 0 t‖ ≤ t * ‖w 0‖ * Real.exp ((K₀ : ℝ) * t) := by
  let fw := ODE.globalSolution w hw 0
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ w z) (K := K₀)
    (a := 0) (b := t) (f := fw) (f' := fun s ↦ w (fw s)) (εf := 0)
    (g := fun _ ↦ 0) (g' := fun _ ↦ 0) (εg := ‖w 0‖) (δ := 0)
    (fun _ ↦ hw)
    (ODE.continuous_globalSolution_apply w hw 0).continuousOn
    (fun s _ ↦ (ODE.hasDerivAt_globalSolution w hw 0 s).hasDerivWithinAt)
    (fun _ _ ↦ by simp)
    continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s 0).hasDerivWithinAt)
    (fun _ _ ↦ by simp)
    (by simp [fw])
    t ⟨ht, le_rfl⟩
  rw [dist_zero_right, zero_add, sub_zero] at h
  have hg := gronwallBound_zero_le K₀.coe_nonneg (norm_nonneg (w 0)) t
  linarith [show ‖w 0‖ * t * Real.exp ((K₀ : ℝ) * t) = t * ‖w 0‖ * Real.exp ((K₀ : ℝ) * t) by ring]

/-- Exponential bound on the global trajectory starting from the origin. -/
theorem norm_globalSolution_zero_le {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : LipschitzWith K₀ w)
    (t : ℝ) :
    ‖ODE.globalSolution w hw 0 t‖ ≤ |t| * ‖w 0‖ * Real.exp ((K₀ : ℝ) * |t|) := by
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using norm_globalSolution_zero_le_of_nonneg hw ht
  · have h := norm_globalSolution_zero_le_of_nonneg (w := fun z ↦ -w z) hw.neg
      (t := -t) (by linarith)
    rw [← ODE.globalSolution_neg w hw 0 (-t), neg_neg] at h
    simpa [abs_of_nonpos ht] using h

/-- Coercivity bound for the global ODE flow: the norm of an initial state `x` is controlled
exponentially in `|t|` by the norm of its time-`t` image `Φ x t`. -/
theorem norm_le_exp_mul_globalSolution {n : ℕ} {K₀ : ℝ≥0}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : LipschitzWith K₀ w)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.exp ((K₀ : ℝ) * |t|) * (‖ODE.globalSolution w hw x t‖ + |t| * ‖w 0‖) := by
  let y := ODE.globalSolution w hw x t
  have hx : x = ODE.globalSolution w hw y (-t) := by
    have hadd := ODE.globalSolution_add w hw x t (-t)
    simpa [y] using hadd
  have h1 : ‖ODE.globalSolution w hw y (-t) - ODE.globalSolution w hw 0 (-t)‖ ≤
      ‖y‖ * Real.exp ((K₀ : ℝ) * |t|) := by
    simpa [dist_eq_norm, abs_neg] using ODE.dist_globalSolution_le w hw y 0 (-t)
  have h2 : ‖ODE.globalSolution w hw 0 (-t)‖ ≤ |t| * ‖w 0‖ * Real.exp ((K₀ : ℝ) * |t|) := by
    simpa [abs_neg] using norm_globalSolution_zero_le hw (-t)
  have htri : ‖ODE.globalSolution w hw y (-t)‖ ≤
      ‖ODE.globalSolution w hw y (-t) - ODE.globalSolution w hw 0 (-t)‖ +
        ‖ODE.globalSolution w hw 0 (-t)‖ := by
    simpa using norm_add_le
      (ODE.globalSolution w hw y (-t) - ODE.globalSolution w hw 0 (-t))
      (ODE.globalSolution w hw 0 (-t))
  calc
    ‖x‖ = ‖ODE.globalSolution w hw y (-t)‖ := congrArg norm hx
    _ ≤ ‖ODE.globalSolution w hw y (-t) - ODE.globalSolution w hw 0 (-t)‖ +
          ‖ODE.globalSolution w hw 0 (-t)‖ := htri
    _ ≤ ‖y‖ * Real.exp ((K₀ : ℝ) * |t|) + |t| * ‖w 0‖ * Real.exp ((K₀ : ℝ) * |t|) :=
          add_le_add h1 h2
    _ = Real.exp ((K₀ : ℝ) * |t|) * (‖y‖ + |t| * ‖w 0‖) := by ring

/-! ### Part 3: Smooth Time Cutoffs, Backward-Transport Test Bounds, and Resolvent Uniqueness -/

/-- Smooth nonincreasing time cutoff equal to `1` on `(-∞, R]` and `0` on `[R + 1, ∞)`. -/
noncomputable def timeCutoff (R t : ℝ) : ℝ :=
  Real.smoothTransition (R + 1 - t)

theorem timeCutoff_def (R t : ℝ) :
    timeCutoff R t = Real.smoothTransition (R + 1 - t) := by rfl

theorem contDiff_timeCutoff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (timeCutoff R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem timeCutoff_nonneg (R t : ℝ) : 0 ≤ timeCutoff R t :=
  Real.smoothTransition.nonneg _

theorem timeCutoff_le_one (R t : ℝ) : timeCutoff R t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem timeCutoff_mem_Icc (R t : ℝ) : 0 ≤ timeCutoff R t ∧ timeCutoff R t ≤ 1 :=
  ⟨timeCutoff_nonneg R t, timeCutoff_le_one R t⟩

theorem timeCutoff_eq_one_of_le {R t : ℝ} (ht : t ≤ R) : timeCutoff R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem timeCutoff_eq_zero_of_ge {R t : ℝ} (ht : R + 1 ≤ t) : timeCutoff R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

@[simp, grind =] theorem timeCutoff_self (R : ℝ) : timeCutoff R R = 1 :=
  timeCutoff_eq_one_of_le le_rfl

@[simp, grind =] theorem timeCutoff_add_one (R : ℝ) : timeCutoff R (R + 1) = 0 :=
  timeCutoff_eq_zero_of_ge le_rfl

theorem antitone_timeCutoff (R : ℝ) : Antitone (timeCutoff R) := fun _ _ h ↦
  Real.smoothTransition.monotone (by linarith)

theorem deriv_timeCutoff_nonpos (R t : ℝ) : deriv (timeCutoff R) t ≤ 0 :=
  (antitone_timeCutoff R).deriv_nonpos

theorem timeCutoff_mono_left {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (t : ℝ) :
    timeCutoff R₁ t ≤ timeCutoff R₂ t :=
  Real.smoothTransition.monotone (by linarith)

theorem timeCutoff_le_succ (R t : ℝ) : timeCutoff R t ≤ timeCutoff (R + 1) t :=
  timeCutoff_mono_left (by linarith) t

theorem tendsto_timeCutoff_nat (t : ℝ) :
    Tendsto (fun k : ℕ ↦ timeCutoff ((k : ℝ) + 1) t) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop N] with k hk
  have htk : t ≤ (k : ℝ) + 1 := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  exact (timeCutoff_eq_one_of_le htk).symm

/-- Difference of two weak Liouville operators at a point `p = (t, x)` with `t ≥ 0` equals the
spatial Fréchet derivative of `y ↦ φ (t, y)` applied to `v x - w x`. -/
private theorem liouvilleOp_sub_liouvilleOp {n : ℕ}
    (v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1) :
    liouvilleOp v φ p - liouvilleOp w φ p =
      fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (v p.2 - w p.2) := by
  rcases p with ⟨t, x⟩
  have hdφ := (hφ.differentiableOn one_ne_zero (t, x) ⟨hp, trivial⟩).hasFDerivWithinAt
  have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (t, y))
      ((fderivWithin ℝ φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    hasFDerivWithinAt_univ.mp (hdφ.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun _ _ ↦ ⟨hp, trivial⟩)
  rw [hslice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    liouvilleOp_def, liouvilleOp_def, ← map_sub]
  congr 1; ext <;> simp

/-- If a test function vanishes on `[0, ∞) × ℝⁿ` whenever `R ≤ t ∨ R ≤ ‖x‖`, then its weak
Liouville operator vanishes outside `[0, R + 1] × closedBall 0 (R + 1)`. -/
private theorem liouvilleOp_eq_zero_outside_box {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ}
    (hφ_zero : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), (R ≤ t ∨ R ≤ ‖x‖) → φ (t, x) = 0)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1)
    (hpK : p ∉ Set.Icc (0 : ℝ) (R + 1) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :
    liouvilleOp v φ p = 0 := by
  have hout : R + 1 < p.1 ∨ R + 1 < ‖p.2‖ := by
    by_contra! hle
    refine hpK ⟨⟨hp, hle.1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hle.2
  let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {q | R < q.1 ∨ R < ‖q.2‖}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_const continuous_snd.norm)
  have hpU : p ∈ U := hout.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
  have hzero_q : ∀ q ∈ U, 0 ≤ q.1 → φ q = 0 := fun q hqU hq0 ↦
    hqU.elim (fun h1 ↦ hφ_zero q.1 hq0 q.2 (Or.inl h1.le))
      (fun h2 ↦ hφ_zero q.1 hq0 q.2 (Or.inr h2.le))
  have heq : φ =ᶠ[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hpU), self_mem_nhdsWithin]
      with q hqU hqS using hzero_q q hqU hqS.1
  have hf0 := ((hasFDerivWithinAt_const (0 : ℝ) p _).congr_of_eventuallyEq heq
    (hzero_q p hpU hp)).fderivWithin (uniqueDiffOn_Ici_prod_univ n p ⟨hp, trivial⟩)
  simp [liouvilleOp_def, hf0]

/-- Time-cutoff backward-flow inequality between the terminal measure `μT` and initial measure
`μ₀` of a standard weak Liouville solution on ambient state space. -/
theorem integral_timeCutoff_backwardFlow_le {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    {R : ℝ} (hR : 1 ≤ R) {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_c1 : ContDiff ℝ 1 a) (ha_nn : ∀ x, 0 ≤ a x)
    (ha_supp : ∃ Ra : ℝ, ∀ x, Ra ≤ ‖x‖ → a x = 0) :
    ∫ p, timeCutoff R p.1 * a (ODE.globalSolution v hv p.2 (-p.1)) ∂μT ≤
      ∫ p, a p.2 ∂μ₀ := by
  obtain ⟨hμ₀, hμ, hμT, hliouv⟩ := isLiouvilleSolution_iff.mp hsol
  have := hμ₀.isLocallyFiniteMeasure
  have := hμ.isLocallyFiniteMeasure
  have := hμT.isLocallyFiniteMeasure
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  rcases ha_supp with ⟨Ra, hRa⟩
  let Ra' : ℝ := max Ra 0
  have hRa'_nn : 0 ≤ Ra' := le_max_right Ra 0
  have ha_zero : ∀ x, Ra' ≤ ‖x‖ → a x = 0 := fun x hx ↦ hRa x ((le_max_left Ra 0).trans hx)
  obtain ⟨Ma0, hMa0_raw⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Ra')
    |>.exists_bound_of_continuousOn ha_c1.continuous.continuousOn
  let Ma : ℝ := max Ma0 0
  have ha_le_Ma : ∀ x, |a x| ≤ Ma := fun x ↦ by
    by_cases hx : ‖x‖ ≤ Ra'
    · exact (hMa0_raw x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · push Not at hx; rw [ha_zero x hx.le, abs_zero]; exact le_max_right _ _
  obtain ⟨Da0, hDa0_raw⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Ra' + 1))
    |>.exists_bound_of_continuousOn (ha_c1.continuous_fderiv one_ne_zero).continuousOn
  let Da : ℝ := max Da0 0
  have hDa_nn : 0 ≤ Da := le_max_right _ _
  have hDa_le : ∀ x, ‖fderiv ℝ a x‖ ≤ Da := fun x ↦ by
    by_cases hx : ‖x‖ ≤ Ra' + 1
    · exact (hDa0_raw x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · push Not at hx
      have heq : a =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (by linarith : Ra' < ‖x‖)] with y hy using ha_zero y hy.le
      rw [heq.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]; exact hDa_nn
  obtain ⟨vApprox, K', C, hC_nn, hv_smooth, hv_lip, hv_err⟩ := exists_smooth_lipschitz_approx hv
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun ε ↦ ODE.globalSolution (vApprox ε) (hv_lip ε)
  let Φ₀ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    ODE.globalSolution v hv
  let M_R : ℝ :=
    max (R + 1) (Real.exp ((K' : ℝ) * (R + 1)) * (Ra' + (R + 1) * (‖v 0‖ + C)) + 1)
  let K_R : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc 0 (M_R + 1) ×ˢ Metric.closedBall 0 (M_R + 1)
  have hKR_comp : IsCompact K_R := isCompact_Icc.prod (isCompact_closedBall 0 (M_R + 1))
  let φ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ε p ↦ timeCutoff R p.1 * a (Φ ε p.2 (-p.1))
  have hφ_c1 : ∀ ε : ℝ, ContDiff ℝ 1 (φ ε) := fun ε ↦ by
    have hflow := (contDiff_top_globalSolution (hv_lip ε) (hv_smooth ε)).of_le h1top
    exact ((contDiff_timeCutoff R).of_le h1top).comp contDiff_fst |>.mul
      (ha_c1.comp (hflow.comp (contDiff_snd.prodMk contDiff_fst.neg)))
  have hφ_zero : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), (M_R ≤ t ∨ M_R ≤ ‖x‖) → φ ε (t, x) = 0 := by
    intro ε hε0 hε1 t ht0 x htx
    rcases le_or_gt (R + 1) t with htR | htR
    · simp [φ, timeCutoff_eq_zero_of_ge htR]
    · rcases htx with h1 | h2
      · exfalso; linarith [le_max_left (R + 1)
          (Real.exp ((K' : ℝ) * (R + 1)) * (Ra' + (R + 1) * (‖v 0‖ + C)) + 1)]
      · suffices ha0 : a (Φ ε x (-t)) = 0 by simp [φ, ha0]
        apply ha_zero
        by_contra! hlt
        have hv0 : ‖vApprox ε 0‖ ≤ ‖v 0‖ + C := by
          have htri : ‖vApprox ε 0‖ ≤ ‖vApprox ε 0 - v 0‖ + ‖v 0‖ := by
            simpa using norm_add_le (vApprox ε 0 - v 0) (v 0)
          linarith [hv_err hε0 0, mul_le_of_le_one_right hC_nn hε1]
        have hcoer := norm_le_exp_mul_globalSolution (hv_lip ε) (-t) x
        rw [abs_neg, abs_of_nonneg ht0] at hcoer
        have hexp_le : Real.exp ((K' : ℝ) * t) ≤ Real.exp ((K' : ℝ) * (R + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htR.le K'.coe_nonneg)
        have hbound : ‖x‖ ≤ Real.exp ((K' : ℝ) * (R + 1)) * (Ra' + (R + 1) * (‖v 0‖ + C)) :=
          hcoer.trans (mul_le_mul hexp_le
            (add_le_add hlt.le (mul_le_mul htR.le hv0 (norm_nonneg _) (by linarith)))
            (by positivity) (Real.exp_pos _).le)
        linarith [le_max_right (R + 1)
          (Real.exp ((K' : ℝ) * (R + 1)) * (Ra' + (R + 1) * (‖v 0‖ + C)) + 1)]
  have hφ_test : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → IsCompactC1Test (φ ε) := fun hε0 hε1 ↦
    isCompactC1Test_iff.mpr ⟨(hφ_c1 _).contDiffOn, M_R, hφ_zero hε0 hε1⟩
  have hliouv_approx : ∀ (ε : ℝ) {p : ℝ × EuclideanSpace ℝ (Fin n)}, 0 ≤ p.1 →
      liouvilleOp (vApprox ε) (φ ε) p ≤ 0 := fun ε {p} hp0 ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ φ ε (p.1 + s, Φ ε p.2 s))
        (liouvilleOp (vApprox ε) (φ ε) p) 0 := by
      rw [liouvilleOp_eq_fderiv (vApprox ε) hp0 ((hφ_c1 ε).differentiable one_ne_zero p)]
      have hcurve : HasDerivAt (fun s : ℝ ↦ (p.1 + s, Φ ε p.2 s))
          ((1 : ℝ), vApprox ε p.2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
        have h2 : HasDerivAt (Φ ε p.2) (vApprox ε p.2) 0 := by
          simpa [Φ] using ODE.hasDerivAt_globalSolution (vApprox ε) (hv_lip ε) p.2 0
        exact h1.prodMk h2
      have hp0_eq : (p.1 + (0 : ℝ), Φ ε p.2 0) = p :=
        Prod.ext (add_zero p.1) (ODE.globalSolution_zero (vApprox ε) (hv_lip ε) p.2)
      have hdφ : HasFDerivAt (φ ε) (fderiv ℝ (φ ε) p) (p.1 + 0, Φ ε p.2 0) :=
        hp0_eq.symm ▸ ((hφ_c1 ε).differentiable one_ne_zero p).hasFDerivAt
      exact hdφ.comp_hasDerivAt (0 : ℝ) hcurve
    have hconst_flow : ∀ s : ℝ, Φ ε (Φ ε p.2 s) (-(p.1 + s)) = Φ ε p.2 (-p.1) := fun s ↦ by
      dsimp only [Φ]; rw [← ODE.globalSolution_add]; congr 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ φ ε (p.1 + s, Φ ε p.2 s))
        (deriv (timeCutoff R) p.1 * a (Φ ε p.2 (-p.1))) 0 := by
      have heq : (fun s : ℝ ↦ φ ε (p.1 + s, Φ ε p.2 s)) =
          fun s : ℝ ↦ timeCutoff R (p.1 + s) * a (Φ ε p.2 (-p.1)) :=
        funext fun s ↦ by dsimp only [φ]; rw [hconst_flow s]
      rw [heq]
      have htc : HasDerivAt (fun s : ℝ ↦ timeCutoff R (p.1 + s))
          (deriv (timeCutoff R) p.1) 0 := by
        have hd : HasDerivAt (timeCutoff R) (deriv (timeCutoff R) p.1) (p.1 + (0 : ℝ)) :=
          (add_zero p.1).symm ▸ (((contDiff_timeCutoff R).of_le h1top).differentiable
            one_ne_zero p.1).hasDerivAt
        have hadd : HasDerivAt (fun s : ℝ ↦ p.1 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
        simpa [Function.comp_def] using hd.comp (0 : ℝ) hadd
      simpa using htc.mul_const (a (Φ ε p.2 (-p.1)))
    rw [hd1.unique hd2]
    exact mul_nonpos_of_nonpos_of_nonneg (deriv_timeCutoff_nonpos R p.1) (ha_nn _)
  let Merr : ℝ := Da * Real.exp ((K' : ℝ) * (M_R + 1)) * C
  have hliouv_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ p : ℝ × EuclideanSpace ℝ (Fin n), 0 ≤ p.1 →
        liouvilleOp v (φ ε) p ≤ K_R.indicator (fun _ ↦ Merr * ε) p := by
    intro ε hε0 hε1 p hp0
    by_cases hpK : p ∈ K_R
    · simp only [hpK, indicator_of_mem]
      have hsub := liouvilleOp_sub_liouvilleOp v (vApprox ε) (hφ_c1 ε).contDiffOn hp0
      have hbase := hliouv_approx ε hp0
      have hflow_diff : Differentiable ℝ (fun y ↦ Φ ε y (-p.1)) :=
        (((contDiff_top_globalSolution (hv_lip ε) (hv_smooth ε)).of_le h1top).comp
          (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
      have hfderiv_y : fderiv ℝ (fun y ↦ φ ε (p.1, y)) p.2 =
          timeCutoff R p.1 • ((fderiv ℝ a (Φ ε p.2 (-p.1))).comp
            (fderiv ℝ (fun y ↦ Φ ε y (-p.1)) p.2)) := by
        change fderiv ℝ (fun y ↦ timeCutoff R p.1 * (a ∘ fun z ↦ Φ ε z (-p.1)) y) p.2 = _
        rw [fderiv_const_mul ((ha_c1.differentiable one_ne_zero _).comp p.2 (hflow_diff p.2)),
          fderiv_comp p.2 (ha_c1.differentiable one_ne_zero _) (hflow_diff p.2)]
      have hnorm_diff : ‖fderiv ℝ (fun y ↦ φ ε (p.1, y)) p.2 (v p.2 - vApprox ε p.2)‖ ≤
          Merr * ε := by
        rw [hfderiv_y]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul,
          Real.norm_eq_abs]
        have htc_abs : |timeCutoff R p.1| ≤ 1 := by
          rw [abs_of_nonneg (timeCutoff_nonneg R p.1)]; exact timeCutoff_le_one R p.1
        have h1 := (fderiv ℝ a (Φ ε p.2 (-p.1))).le_opNorm
          (fderiv ℝ (fun y ↦ Φ ε y (-p.1)) p.2 (v p.2 - vApprox ε p.2))
        have h2 := (fderiv ℝ (fun y ↦ Φ ε y (-p.1)) p.2).le_opNorm (v p.2 - vApprox ε p.2)
        have h3 := norm_fderiv_globalSolution_le (hv_lip ε) (-p.1) p.2
        rw [abs_neg, abs_of_nonneg hp0] at h3
        have hexp_le : Real.exp ((K' : ℝ) * p.1) ≤ Real.exp ((K' : ℝ) * (M_R + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpK.1.2 K'.coe_nonneg)
        have herr : ‖v p.2 - vApprox ε p.2‖ ≤ C * ε := by
          rw [norm_sub_rev]; exact hv_err hε0 p.2
        calc
          |timeCutoff R p.1| *
              ‖fderiv ℝ a (Φ ε p.2 (-p.1))
                (fderiv ℝ (fun y ↦ Φ ε y (-p.1)) p.2 (v p.2 - vApprox ε p.2))‖
              ≤ 1 * (Da * (Real.exp ((K' : ℝ) * (M_R + 1)) * (C * ε))) := by
                refine mul_le_mul htc_abs ?_ (norm_nonneg _) zero_le_one
                refine h1.trans (mul_le_mul (hDa_le _) ?_ (norm_nonneg _) hDa_nn)
                exact (mul_le_mul_of_nonneg_right (h3.trans hexp_le) (norm_nonneg _)).trans' h2
                  |>.trans (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le)
          _ = Merr * ε := by simp [Merr]; ring
      linarith [le_abs_self (fderiv ℝ (fun y ↦ φ ε (p.1, y)) p.2 (v p.2 - vApprox ε p.2)),
        Real.norm_eq_abs _ ▸ hnorm_diff, hsub]
    · simp only [hpK, not_false_eq_true, indicator_of_notMem]
      rw [liouvilleOp_eq_zero_outside_box v (hφ_zero hε0 hε1) hp0 hpK]
  have hint_init : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∫ p, φ ε p ∂μ₀ = ∫ p, a p.2 ∂μ₀ := by
    intro ε _ _
    refine integral_congr_ae ?_
    filter_upwards [hμ₀.ae_mem] with p hp
    rcases hp with ⟨hp1, _⟩
    have hp1' : p.1 = 0 := hp1
    simp [φ, Φ, hp1', timeCutoff_eq_one_of_le (by linarith : (0 : ℝ) ≤ R)]
  let εSeq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < εSeq m := fun m ↦ inv_pos.mpr (by positivity)
  have hε_le : ∀ m, εSeq m ≤ 1 := fun m ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hineq_m : ∀ m : ℕ,
      ∫ p, φ (εSeq m) p ∂μT ≤ (∫ p, a p.2 ∂μ₀) + μ.real K_R * (Merr * εSeq m) := by
    intro m
    have htest := hφ_test (hε_pos m) (hε_le m)
    have hliouv_eq := hliouv (φ (εSeq m)) htest
    have hint_op : Integrable (liouvilleOp v (φ (εSeq m))) μ :=
      htest.integrable_liouvilleOp isClosed_univ hv.continuous.continuousOn hμ
    have hdom_int : Integrable (K_R.indicator (fun _ ↦ Merr * εSeq m)) μ :=
      (integrableOn_const (hs := hKR_comp.measure_lt_top.ne)).integrable_indicator
        hKR_comp.isClosed.measurableSet
    have hop_le : ∫ p, liouvilleOp v (φ (εSeq m)) p ∂μ ≤
        ∫ p, K_R.indicator (fun _ ↦ Merr * εSeq m) p ∂μ := by
      refine integral_mono_ae hint_op hdom_int ?_
      filter_upwards [hμ.ae_mem] with p hp using hliouv_le (hε_pos m) (hε_le m) p hp.1
    rw [integral_indicator_const _ hKR_comp.isClosed.measurableSet, smul_eq_mul] at hop_le
    rw [hint_init (hε_pos m) (hε_le m)] at hliouv_eq
    linarith
  let φ₀ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ timeCutoff R p.1 * a (Φ₀ p.2 (-p.1))
  have hbound_m : ∀ m : ℕ, ∀ᵐ p ∂μT, ‖φ (εSeq m) p‖ ≤ K_R.indicator (fun _ ↦ Ma) p := by
    intro m
    filter_upwards [hμT.ae_mem] with p hp
    by_cases hpK : p ∈ K_R
    · simp only [hpK, indicator_of_mem, φ, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (timeCutoff_nonneg R p.1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (timeCutoff_le_one R p.1)).trans (ha_le_Ma _)
    · simp only [hpK, not_false_eq_true, indicator_of_notMem]
      have hout : M_R ≤ p.1 ∨ M_R ≤ ‖p.2‖ := by
        by_contra! hlt
        refine hpK ⟨⟨hp.1, by linarith⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simp [hφ_zero (hε_pos m) (hε_le m) p.1 hp.1 p.2 hout]
  have htend_ε : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_pt : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      Tendsto (fun m ↦ φ (εSeq m) p) atTop (𝓝 (φ₀ p)) := by
    intro p
    have hflow_lim : Tendsto (fun m ↦ Φ (εSeq m) p.2 (-p.1)) atTop (𝓝 (Φ₀ p.2 (-p.1))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_globalSolution_sub_le hv (hv_lip (εSeq m))
          (mul_nonneg hC_nn (hε_pos m).le) (hv_err (hε_pos m)) (-p.1) p.2) ?_
      simpa using ((htend_ε.const_mul C).mul_const |-p.1|).mul_const
        (Real.exp ((K : ℝ) * |-p.1|))
    exact (ha_c1.continuous.continuousAt.tendsto.comp hflow_lim).const_mul (timeCutoff R p.1)
  have hdom_T : Integrable (K_R.indicator (fun _ ↦ Ma)) μT :=
    (integrableOn_const (hs := hKR_comp.measure_lt_top.ne)).integrable_indicator
      hKR_comp.isClosed.measurableSet
  have htend_lhs : Tendsto (fun m ↦ ∫ p, φ (εSeq m) p ∂μT) atTop (𝓝 (∫ p, φ₀ p ∂μT)) :=
    tendsto_integral_of_dominated_convergence (K_R.indicator (fun _ ↦ Ma))
      (fun m ↦ ((hφ_c1 (εSeq m)).continuous).aestronglyMeasurable) hdom_T hbound_m
      (Eventually.of_forall htend_pt)
  have htend_rhs : Tendsto (fun m ↦ (∫ p, a p.2 ∂μ₀) + μ.real K_R * (Merr * εSeq m)) atTop
      (𝓝 (∫ p, a p.2 ∂μ₀)) := by
    simpa using tendsto_const_nhds.add ((htend_ε.const_mul Merr).const_mul (μ.real K_R))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hineq_m)

/-- Integrability of `p ↦ a (Φ₀ p.2 (-p.1))` against the terminal measure `μT` of a standard
weak Liouville solution for any nonnegative compactly supported `C¹` test function `a`. -/
theorem integrable_backwardFlow {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_c1 : ContDiff ℝ 1 a) (ha_nn : ∀ x, 0 ≤ a x)
    (ha_supp : ∃ Ra : ℝ, ∀ x, Ra ≤ ‖x‖ → a x = 0) :
    Integrable (fun p ↦ a (ODE.globalSolution v hv p.2 (-p.1))) μT := by
  obtain ⟨_, _, hμT, _⟩ := isLiouvilleSolution_iff.mp hsol
  have := hμT.isLocallyFiniteMeasure
  rcases ha_supp with ⟨Ra, hRa⟩
  let Ra' : ℝ := max Ra 0
  have hRa'_nn : 0 ≤ Ra' := le_max_right Ra 0
  have ha_zero : ∀ x, Ra' ≤ ‖x‖ → a x = 0 := fun x hx ↦ hRa x ((le_max_left Ra 0).trans hx)
  let Φ₀ := ODE.globalSolution v hv
  let gSeq : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k p ↦ timeCutoff ((k : ℝ) + 1) p.1 * a (Φ₀ p.2 (-p.1))
  let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ a (Φ₀ p.2 (-p.1))
  have hg_cont : Continuous g :=
    ha_c1.continuous.comp ((ODE.continuous_globalSolution v hv).comp
      (continuous_fst.neg.prodMk continuous_snd))
  have hgSeq_int : ∀ k : ℕ, Integrable (gSeq k) μT := by
    intro k
    let Rk : ℝ := (k : ℝ) + 1
    have hRk_pos : 0 < Rk := by positivity
    let Mk : ℝ := max (Rk + 1)
      (Real.exp ((K : ℝ) * (Rk + 1)) * (Ra' + (Rk + 1) * ‖v 0‖) + 1)
    let B : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Icc 0 Mk ×ˢ Metric.closedBall 0 Mk
    have hB_comp : IsCompact B := isCompact_Icc.prod (isCompact_closedBall 0 Mk)
    have hgSeq_cont : Continuous (gSeq k) :=
      (((contDiff_timeCutoff Rk).continuous).comp continuous_fst).mul hg_cont
    have hB_int : IntegrableOn (gSeq k) B μT := hgSeq_cont.continuousOn.integrableOn_compact hB_comp
    rw [← integrable_indicator_iff hB_comp.isClosed.measurableSet] at hB_int
    refine hB_int.congr ?_
    filter_upwards [hμT.ae_mem] with p hp
    by_cases hpB : p ∈ B
    · simp [hpB]
    · simp only [hpB, not_false_eq_true, indicator_of_notMem]
      rcases le_or_gt (Rk + 1) p.1 with htR | htR
      · simp [gSeq, Rk, timeCutoff_eq_zero_of_ge htR]
      · have hnorm_gt : Mk < ‖p.2‖ := by
          by_contra! hle
          refine hpB ⟨⟨hp.1, htR.le.trans (le_max_left _ _)⟩, ?_⟩
          rwa [Metric.mem_closedBall, dist_zero_right]
        have ha0 : a (Φ₀ p.2 (-p.1)) = 0 := by
          apply ha_zero
          by_contra! hlt
          have hcoer := norm_le_exp_mul_globalSolution hv (-p.1) p.2
          rw [abs_neg, abs_of_nonneg hp.1] at hcoer
          have hexp_le : Real.exp ((K : ℝ) * p.1) ≤ Real.exp ((K : ℝ) * (Rk + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htR.le K.coe_nonneg)
          have hbnd : ‖p.2‖ ≤ Real.exp ((K : ℝ) * (Rk + 1)) * (Ra' + (Rk + 1) * ‖v 0‖) :=
            hcoer.trans (mul_le_mul hexp_le
              (add_le_add hlt.le (mul_le_mul_of_nonneg_right htR.le (norm_nonneg _)))
              (add_nonneg (norm_nonneg _) (mul_nonneg hp.1 (norm_nonneg _)))
              (Real.exp_pos _).le)
          linarith [le_max_right (Rk + 1)
            (Real.exp ((K : ℝ) * (Rk + 1)) * (Ra' + (Rk + 1) * ‖v 0‖) + 1)]
        simp [gSeq, ha0]
  have hmono : Monotone (fun k p ↦ ENNReal.ofReal (gSeq k p)) := fun k₁ k₂ hk p ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (timeCutoff_mono_left (by linarith [Nat.cast_le (α := ℝ).mpr hk]) p.1) (ha_nn _))
  have hsup : ∀ p, (⨆ k : ℕ, ENNReal.ofReal (gSeq k p)) = ENNReal.ofReal (g p) := fun p ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hij ↦ hmono hij p)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [gSeq, g, one_mul] using
          (tendsto_timeCutoff_nat p.1).mul_const (a (Φ₀ p.2 (-p.1)))))
  have hlint : ∫⁻ p, ENNReal.ofReal (g p) ∂μT ≤ ENNReal.ofReal (∫ p, a p.2 ∂μ₀) := by
    simp_rw [← hsup]
    rw [lintegral_iSup (f := fun k p ↦ ENNReal.ofReal (gSeq k p))
      (fun k ↦ (ENNReal.continuous_ofReal.comp
        ((((contDiff_timeCutoff _).continuous).comp continuous_fst).mul hg_cont)).measurable)
      hmono]
    refine iSup_le fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgSeq_int k)
      (Eventually.of_forall fun _ ↦ mul_nonneg (timeCutoff_nonneg _ _) (ha_nn _))]
    exact ENNReal.ofReal_le_ofReal
      (integral_timeCutoff_backwardFlow_le hsol hv
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
        ha_c1 ha_nn ⟨Ra, hRa⟩)
  refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ha_nn _)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

/-- Monotone-limit backward-flow inequality `∫ a(Φ_{-τ}(x)) dμT(τ, x) ≤ ∫ a(x) dμ₀(t, x)` for
every nonnegative compactly supported `C¹` function `a` on `ℝⁿ`. -/
theorem integral_backwardFlow_le {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_c1 : ContDiff ℝ 1 a) (ha_nn : ∀ x, 0 ≤ a x)
    (ha_supp : ∃ Ra : ℝ, ∀ x, Ra ≤ ‖x‖ → a x = 0) :
    ∫ p, a (ODE.globalSolution v hv p.2 (-p.1)) ∂μT ≤ ∫ p, a p.2 ∂μ₀ := by
  let Φ₀ := ODE.globalSolution v hv
  let gSeq : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k p ↦ timeCutoff ((k : ℝ) + 1) p.1 * a (Φ₀ p.2 (-p.1))
  let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ a (Φ₀ p.2 (-p.1))
  have hg_int : Integrable g μT := integrable_backwardFlow hsol hv ha_c1 ha_nn ha_supp
  have hbound : ∀ k : ℕ, ∀ᵐ p ∂μT, ‖gSeq k p‖ ≤ g p := fun _ ↦
    Eventually.of_forall fun _ ↦ by
      simp only [gSeq, g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeCutoff_nonneg _ _),
        abs_of_nonneg (ha_nn _)]
      exact mul_le_of_le_one_left (ha_nn _) (timeCutoff_le_one _ _)
  have htend_pt : ∀ p, Tendsto (fun k ↦ gSeq k p) atTop (𝓝 (g p)) := fun p ↦ by
    simpa [gSeq, g, one_mul] using (tendsto_timeCutoff_nat p.1).mul_const (a (Φ₀ p.2 (-p.1)))
  have hg_cont : Continuous g :=
    ha_c1.continuous.comp ((ODE.continuous_globalSolution v hv).comp
      (continuous_fst.neg.prodMk continuous_snd))
  have htend_int : Tendsto (fun k ↦ ∫ p, gSeq k p ∂μT) atTop (𝓝 (∫ p, g p ∂μT)) :=
    tendsto_integral_of_dominated_convergence g
      (fun _ ↦ ((((contDiff_timeCutoff _).continuous).comp continuous_fst).mul
        hg_cont).aestronglyMeasurable) hg_int hbound (Eventually.of_forall htend_pt)
  exact le_of_tendsto htend_int (Eventually.of_forall fun k ↦
    integral_timeCutoff_backwardFlow_le hsol hv
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
      ha_c1 ha_nn ha_supp)

/-- Resolvent PDE uniqueness on `IsCompactC1Test` test functions: any two occupation measures `μ₁`
and `μ₂` solving the standard weak Liouville equation on `ℝⁿ` with the same initial measure `μ₀`
and terminal measure `μT` have equal integrals against every `IsCompactC1Test` function. -/
theorem integral_eq_of_isLiouvilleSolution_univ {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v)
    {μ₀ μ₁ μ₂ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol₁ : IsLiouvilleSolution Set.univ X₀ v μ₀ μ₁ μT)
    (hsol₂ : IsLiouvilleSolution Set.univ X₀ v μ₀ μ₂ μT)
    {h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsCompactC1Test h) :
    ∫ p, h p ∂μ₁ = ∫ p, h p ∂μ₂ := by
  obtain ⟨_, hμ₁, _, hliouv₁⟩ := isLiouvilleSolution_iff.mp hsol₁
  obtain ⟨_, hμ₂, _, hliouv₂⟩ := isLiouvilleSolution_iff.mp hsol₂
  have := hμ₁.isLocallyFiniteMeasure
  have := hμ₂.isLocallyFiniteMeasure
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  obtain ⟨hh_c1, R₀, hR₀⟩ := isCompactC1Test_iff.mp hh
  let T : ℝ := max R₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hT1_pos : 0 < T + 1 := by linarith
  have hh_zero : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), (T ≤ t ∨ T ≤ ‖x‖) → h (t, x) = 0 :=
    fun t ht0 x htx ↦ hR₀ t ht0 x (htx.imp ((le_max_left R₀ 1).trans) ((le_max_left R₀ 1).trans))
  let DxH : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun p ↦ (fderivWithin ℝ h (Set.Ici (0 : ℝ) ×ˢ Set.univ) p).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hDxH_cont : ContinuousOn DxH (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ _)).continuous.comp_continuousOn
      (hh_c1.continuousOn_fderivWithin (uniqueDiffOn_Ici_prod_univ n) le_rfl)).congr
      fun _ _ ↦ rfl
  let B_h : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc 0 (T + 1) ×ˢ Metric.closedBall 0 (T + 1)
  have hBh_comp : IsCompact B_h := isCompact_Icc.prod (isCompact_closedBall 0 (T + 1))
  obtain ⟨Mh0, hMh0_raw⟩ := hBh_comp.exists_bound_of_continuousOn
    (hDxH_cont.mono fun p hp ↦ ⟨hp.1.1, trivial⟩)
  let Mh : ℝ := max Mh0 0
  have hMh_nn : 0 ≤ Mh := le_max_right _ _
  have hfderiv_h_le : ∀ {s : ℝ}, 0 ≤ s → ∀ z : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fun y ↦ h (s, y)) z‖ ≤ Mh := by
    intro s hs0 z
    by_cases hpB : (s, z) ∈ B_h
    · have hd := (hh_c1.differentiableOn one_ne_zero (s, z) ⟨hs0, trivial⟩).hasFDerivWithinAt
      have hslice : HasFDerivAt (fun y ↦ h (s, y)) (DxH (s, z)) z :=
        hasFDerivWithinAt_univ.mp (hd.comp z
          (hasFDerivAt_prodMk_right s z).hasFDerivWithinAt fun _ _ ↦ ⟨hs0, trivial⟩)
      rw [hslice.fderiv]
      exact (hMh0_raw (s, z) hpB).trans (le_max_left _ _)
    · have hout : T + 1 < s ∨ T + 1 < ‖z‖ := by
        by_contra! hle
        refine hpB ⟨⟨hs0, hle.1⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle.2
      rcases hout with hsT | hzT
      · have heq : (fun y ↦ h (s, y)) = fun _ ↦ 0 :=
          funext fun y ↦ hh_zero s hs0 y (Or.inl (by linarith))
        rw [heq, fderiv_const_apply (0 : ℝ), norm_zero]; exact hMh_nn
      · have heq : (fun y ↦ h (s, y)) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (by linarith : T < ‖z‖)] with y hy using hh_zero s hs0 y (Or.inr hy.le)
        rw [heq.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]; exact hMh_nn
  obtain ⟨vApprox, K', C, hC_nn, hv_smooth, hv_lip, hv_err⟩ := exists_smooth_lipschitz_approx hv
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun ε ↦ ODE.globalSolution (vApprox ε) (hv_lip ε)
  let φ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ε p ↦ -∫ u in (0 : ℝ)..(T + 1), h (p.1 + u, Φ ε p.2 u)
  have hφ_unit : ∀ (ε : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)),
      φ ε p = -(T + 1) * ∫ θ : I,
        (1 : ℝ) • h (p.1 + (T + 1) * (θ : ℝ), Φ ε p.2 ((T + 1) * (θ : ℝ))) := by
    intro ε p
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u ↦ h (p.1 + u, Φ ε p.2 u)) hT1_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hunit := TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun θ : ℝ ↦ h (p.1 + (T + 1) * θ, Φ ε p.2 ((T + 1) * θ)))
    simp only [one_smul]
    rw [← hunit, hcomp]
    dsimp only [φ]
    field_simp [hT1_pos.ne']
  have hφ_c1 : ∀ ε : ℝ, ContDiffOn ℝ 1 (φ ε) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    intro ε
    let sDom : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Ici (0 : ℝ) ×ˢ Set.univ
    let W : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × ℝ) := sDom ×ˢ Set.Icc (0 : ℝ) 1
    have hs_conv : Convex ℝ sDom := (convex_Ici 0).prod convex_univ
    have hs_ud : UniqueDiffOn ℝ sDom := uniqueDiffOn_Ici_prod_univ n
    have hW_ud : UniqueDiffOn ℝ W := hs_ud.prod (uniqueDiffOn_Icc zero_lt_one)
    have hflow := (contDiff_top_globalSolution (hv_lip ε) (hv_smooth ε)).of_le h1top
    have hmap : ContDiff ℝ 1
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          (q.1.1 + (T + 1) * q.2, Φ ε q.1.2 ((T + 1) * q.2))) :=
      ((contDiff_fst.comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk
        (hflow.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
    have hF_c1 : ContDiffOn ℝ 1
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          h (q.1.1 + (T + 1) * q.2, Φ ε q.1.2 ((T + 1) * q.2))) W :=
      hh_c1.comp hmap.contDiffOn fun q hq ↦
        ⟨add_nonneg hq.1.1 (mul_nonneg hT1_pos.le hq.2.1), trivial⟩
    have hint_c1 := hs_conv.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
      (integrable_const (1 : ℝ)) continuous_subtype_val hs_ud hW_ud hF_c1
      fun _ hp θ ↦ ⟨hp, θ.2⟩
    exact (contDiffOn_const.mul hint_c1).congr fun p _ ↦ hφ_unit ε p
  let R_T : ℝ :=
    max (T + 1) (Real.exp ((K' : ℝ) * (T + 1)) * (T + (T + 1) * (‖v 0‖ + C)) + 1)
  let K_T : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc 0 (R_T + 1) ×ˢ Metric.closedBall 0 (R_T + 1)
  have hKT_comp : IsCompact K_T := isCompact_Icc.prod (isCompact_closedBall 0 (R_T + 1))
  have hφ_zero : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), (R_T ≤ t ∨ R_T ≤ ‖x‖) → φ ε (t, x) = 0 := by
    intro ε hε0 hε1 t _ x htx
    suffices hzero_int : Set.EqOn (fun u ↦ h (t + u, Φ ε x u)) (fun _ ↦ (0 : ℝ))
        (Set.uIcc (0 : ℝ) (T + 1)) by
      simp only [φ, neg_eq_zero]
      exact (intervalIntegral.integral_congr hzero_int).trans intervalIntegral.integral_zero
    intro u hu
    rw [Set.uIcc_of_le hT1_pos.le] at hu
    rcases le_or_gt (T + 1) t with htT | htT
    · exact hh_zero (t + u) (by linarith [hu.1]) _ (Or.inl (by linarith [hu.1]))
    · rcases htx with h1 | h2
      · exfalso; linarith [le_max_left (T + 1)
          (Real.exp ((K' : ℝ) * (T + 1)) * (T + (T + 1) * (‖v 0‖ + C)) + 1)]
      · apply hh_zero (t + u) (by linarith [hu.1])
        refine Or.inr ?_
        by_contra! hlt
        have hv0 : ‖vApprox ε 0‖ ≤ ‖v 0‖ + C := by
          have htri : ‖vApprox ε 0‖ ≤ ‖vApprox ε 0 - v 0‖ + ‖v 0‖ := by
            simpa using norm_add_le (vApprox ε 0 - v 0) (v 0)
          linarith [hv_err hε0 0, mul_le_of_le_one_right hC_nn hε1]
        have hcoer := norm_le_exp_mul_globalSolution (hv_lip ε) u x
        rw [abs_of_nonneg hu.1] at hcoer
        have hexp_le : Real.exp ((K' : ℝ) * u) ≤ Real.exp ((K' : ℝ) * (T + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 K'.coe_nonneg)
        have hbnd : ‖x‖ ≤ Real.exp ((K' : ℝ) * (T + 1)) * (T + (T + 1) * (‖v 0‖ + C)) :=
          hcoer.trans (mul_le_mul hexp_le
            (add_le_add hlt.le (mul_le_mul hu.2 hv0 (norm_nonneg _) hT1_pos.le))
            (add_nonneg (norm_nonneg _) (mul_nonneg hu.1 (norm_nonneg _)))
            (Real.exp_pos _).le)
        linarith [le_max_right (T + 1)
          (Real.exp ((K' : ℝ) * (T + 1)) * (T + (T + 1) * (‖v 0‖ + C)) + 1)]
  have hφ_test : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → IsCompactC1Test (φ ε) := fun hε0 hε1 ↦
    isCompactC1Test_iff.mpr ⟨hφ_c1 _, R_T, hφ_zero hε0 hε1⟩
  have hliouv_approx : ∀ (ε : ℝ) {p : ℝ × EuclideanSpace ℝ (Fin n)}, 0 ≤ p.1 →
      liouvilleOp (vApprox ε) (φ ε) p = h p := by
    intro ε p hp0
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun r ↦ (p.1 + r, Φ ε p.2 r)
    have hd1 : HasDerivWithinAt (fun r ↦ φ ε (γ r)) (liouvilleOp (vApprox ε) (φ ε) p)
        (Set.Ici 0) 0 := by
      have hγ0 : γ 0 = p :=
        Prod.ext (add_zero p.1) (ODE.globalSolution_zero (vApprox ε) (hv_lip ε) p.2)
      have hdφ : HasFDerivWithinAt (φ ε)
          (fderivWithin ℝ (φ ε) (Set.Ici (0 : ℝ) ×ˢ Set.univ) p)
          (Set.Ici (0 : ℝ) ×ˢ Set.univ) (γ 0) :=
        hγ0.symm ▸ ((hφ_c1 ε).differentiableOn one_ne_zero p ⟨hp0, trivial⟩).hasFDerivWithinAt
      have hdγ : HasDerivWithinAt γ ((1 : ℝ), vApprox ε p.2) (Set.Ici 0) 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ p.1 + r) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
        have h2 : HasDerivAt (Φ ε p.2) (vApprox ε p.2) 0 := by
          simpa [Φ] using ODE.hasDerivAt_globalSolution (vApprox ε) (hv_lip ε) p.2 0
        exact (h1.prodMk h2).hasDerivWithinAt
      rw [liouvilleOp_def]
      exact hdφ.comp_hasDerivWithinAt (0 : ℝ) hdγ fun r (hr : 0 ≤ r) ↦ ⟨add_nonneg hp0 hr, trivial⟩
    let G : ℝ → ℝ := fun s ↦ h (p.1 + max s 0, Φ ε p.2 s)
    have hG_cont : Continuous G :=
      hh_c1.continuousOn.comp_continuous
        ((continuous_const.add (continuous_id.max continuous_const)).prodMk
          (ODE.continuous_globalSolution_apply (vApprox ε) (hv_lip ε) p.2))
        fun s ↦ ⟨add_nonneg hp0 (le_max_right s 0), trivial⟩
    have hγ_eq : ∀ r ∈ Set.Ici (0 : ℝ),
        φ ε (γ r) = (∫ s in (0 : ℝ)..r, G s) - ∫ s in (0 : ℝ)..(T + 1), G s := by
      intro r (hr : 0 ≤ r)
      have hshift : ∫ u in (0 : ℝ)..(T + 1), h (p.1 + r + u, Φ ε (Φ ε p.2 r) u) =
          ∫ s in r..(r + (T + 1)), G s := by
        have hcongr : Set.EqOn (fun u : ℝ ↦ h (p.1 + r + u, Φ ε (Φ ε p.2 r) u))
            (fun u : ℝ ↦ G (r + u)) (Set.uIcc 0 (T + 1)) := fun u hu ↦ by
          rw [Set.uIcc_of_le hT1_pos.le] at hu
          dsimp only [G, Φ]
          rw [max_eq_left (add_nonneg hr hu.1), ← ODE.globalSolution_add, add_assoc]
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_comp_add_left G r, add_zero]
      have htail : ∫ s in (T + 1)..(r + (T + 1)), G s = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by linarith : T + 1 ≤ r + (T + 1))] at hs
        have hs0 : 0 ≤ s := hT1_pos.le.trans hs.1
        simp only [G, max_eq_left hs0]
        exact hh_zero (p.1 + s) (add_nonneg hp0 hs0) _ (Or.inl (by linarith [hs.1]))
      have hG0 : ∫ u in (0 : ℝ)..(T + 1), h (p.1 + u, Φ ε p.2 u) = ∫ s in (0 : ℝ)..(T + 1), G s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT1_pos.le] at hs
          simp [G, max_eq_left hs.1]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (a := r) (b := T + 1) (c := r + (T + 1))
        (hG_cont.intervalIntegrable (μ := volume) _ _)
        (hG_cont.intervalIntegrable (μ := volume) _ _)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := r) (c := T + 1)
        (hG_cont.intervalIntegrable (μ := volume) _ _)
        (hG_cont.intervalIntegrable (μ := volume) _ _)
      dsimp only [φ, γ]
      rw [hshift, ← hadj1, htail, add_zero]
      linarith [hadj2, hG0]
    have hd2_full : HasDerivAt (fun r ↦ (∫ s in (0 : ℝ)..r, G s) - ∫ s in (0 : ℝ)..(T + 1), G s)
        (h p) 0 := by
      have hprim : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, G s) (G 0) 0 :=
        intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable _ _)
          (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
      have hG0_val : G 0 = h p := by simp [G, Φ]
      rw [← hG0_val]; exact hprim.sub_const _
    have hd2 : HasDerivWithinAt (fun r ↦ φ ε (γ r)) (h p) (Set.Ici 0) 0 :=
      hd2_full.hasDerivWithinAt.congr hγ_eq (hγ_eq 0 le_rfl)
    rw [← hd1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl),
      hd2.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
  let Mgrad : ℝ := (T + 1) * (Mh * Real.exp ((K' : ℝ) * (T + 1)))
  have hMgrad_nn : 0 ≤ Mgrad := by positivity
  have hfderiv_φ_le : ∀ (ε : ℝ) {t : ℝ}, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fun y ↦ φ ε (t, y)) x‖ ≤ Mgrad := by
    intro ε t ht0 x
    let Wx : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) 1
    have hWx_ud : UniqueDiffOn ℝ Wx := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
    have hflow := (contDiff_top_globalSolution (hv_lip ε) (hv_smooth ε)).of_le h1top
    have hmap : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (t + (T + 1) * q.2, Φ ε q.1 ((T + 1) * q.2))) :=
      (contDiff_const.add (contDiff_const.mul contDiff_snd)).prodMk
        (hflow.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    have hFt_c1 : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        h (t + (T + 1) * q.2, Φ ε q.1 ((T + 1) * q.2))) Wx :=
      hh_c1.comp hmap.contDiffOn fun q hq ↦
        ⟨add_nonneg ht0 (mul_nonneg hT1_pos.le hq.2.1), trivial⟩
    have hd_int := convex_univ.hasFDerivWithinAt_integral_smul_of_contDiffOn
      (μ := (volume : Measure I)) (integrable_const (1 : ℝ)) continuous_subtype_val hWx_ud hFt_c1
      (fun _ _ θ ↦ ⟨trivial, θ.2⟩) (Set.mem_univ x) (uniqueDiffOn_univ x trivial)
    rw [hasFDerivWithinAt_univ] at hd_int
    have hd_φ : HasFDerivAt (fun y ↦ φ ε (t, y))
        (-(T + 1) • ∫ θ : I, (1 : ℝ) • fderiv ℝ
          (fun y ↦ h (t + (T + 1) * (θ : ℝ), Φ ε y ((T + 1) * (θ : ℝ)))) x) x := by
      have hd_mul := hd_int.const_mul (-(T + 1))
      have heq_f : (fun y ↦ -(T + 1) * ∫ θ : I,
          (1 : ℝ) • h (t + (T + 1) * (θ : ℝ), Φ ε y ((T + 1) * (θ : ℝ)))) =
          fun y ↦ φ ε (t, y) := funext fun y ↦ (hφ_unit ε (t, y)).symm
      rw [heq_f] at hd_mul
      simpa only [fderivWithin_univ] using hd_mul
    rw [hd_φ.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hT1_pos]
    have hpt_le : ∀ θ : I,
        ‖(1 : ℝ) • fderiv ℝ
          (fun y ↦ h (t + (T + 1) * (θ : ℝ), Φ ε y ((T + 1) * (θ : ℝ)))) x‖ ≤
          Mh * Real.exp ((K' : ℝ) * (T + 1)) := by
      intro θ
      let u : ℝ := (T + 1) * (θ : ℝ)
      have hu0 : 0 ≤ u := mul_nonneg hT1_pos.le θ.2.1
      have huT : u ≤ T + 1 := mul_le_of_le_one_right hT1_pos.le θ.2.2
      have htu0 : 0 ≤ t + u := add_nonneg ht0 hu0
      have hh_slice_diff : Differentiable ℝ (fun z ↦ h (t + u, z)) :=
        (hh_c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
          fun _ ↦ ⟨htu0, trivial⟩).differentiable one_ne_zero
      have hflow_u_diff : Differentiable ℝ (fun y ↦ Φ ε y u) :=
        (hflow.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
      change ‖(1 : ℝ) • fderiv ℝ ((fun z ↦ h (t + u, z)) ∘ fun y ↦ Φ ε y u) x‖ ≤ _
      rw [one_smul, fderiv_comp x (hh_slice_diff _) (hflow_u_diff x)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hfderiv_h_le htu0 (Φ ε x u)
      have h2 := norm_fderiv_globalSolution_le (hv_lip ε) u x
      rw [abs_of_nonneg hu0] at h2
      have hexp_le : Real.exp ((K' : ℝ) * u) ≤ Real.exp ((K' : ℝ) * (T + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huT K'.coe_nonneg)
      exact mul_le_mul h1 (h2.trans hexp_le) (norm_nonneg _) hMh_nn
    have hint_bound : ‖∫ θ : I, (1 : ℝ) • fderiv ℝ
        (fun y ↦ h (t + (T + 1) * (θ : ℝ), Φ ε y ((T + 1) * (θ : ℝ)))) x‖ ≤
          Mh * Real.exp ((K' : ℝ) * (T + 1)) := by
      refine (norm_integral_le_of_norm_le (integrable_const _)
        (Eventually.of_forall hpt_le)).trans_eq ?_
      have hvol : (volume : Measure I).real Set.univ = 1 := by simp
      rw [integral_const, hvol, one_smul]
    exact mul_le_mul_of_nonneg_left hint_bound hT1_pos.le
  let Merr : ℝ := Mgrad * C
  have hdiff_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ p : ℝ × EuclideanSpace ℝ (Fin n), 0 ≤ p.1 →
        ‖liouvilleOp v (φ ε) p - h p‖ ≤ K_T.indicator (fun _ ↦ Merr * ε) p := by
    intro ε hε0 hε1 p hp0
    by_cases hpK : p ∈ K_T
    · simp only [hpK, indicator_of_mem]
      rw [← hliouv_approx ε hp0, liouvilleOp_sub_liouvilleOp v (vApprox ε) (hφ_c1 ε) hp0]
      have h1 := (fderiv ℝ (fun y ↦ φ ε (p.1, y)) p.2).le_opNorm (v p.2 - vApprox ε p.2)
      have h2 := hfderiv_φ_le ε hp0 p.2
      have h3 : ‖v p.2 - vApprox ε p.2‖ ≤ C * ε := by
        rw [norm_sub_rev]; exact hv_err hε0 p.2
      calc
        ‖fderiv ℝ (fun y ↦ φ ε (p.1, y)) p.2 (v p.2 - vApprox ε p.2)‖
            ≤ Mgrad * (C * ε) := h1.trans (mul_le_mul h2 h3 (norm_nonneg _) hMgrad_nn)
        _ = Merr * ε := by simp [Merr]; ring
    · simp only [hpK, not_false_eq_true, indicator_of_notMem]
      have hout : R_T + 1 < p.1 ∨ R_T + 1 < ‖p.2‖ := by
        by_contra! hle
        refine hpK ⟨⟨hp0, hle.1⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle.2
      have hTR : T ≤ R_T + 1 := by
        have hle_max : T + 1 ≤ R_T := le_max_left _ _
        linarith
      have hh0 : h p = 0 := hout.elim
        (fun h1 ↦ hh_zero p.1 hp0 p.2 (Or.inl (by linarith)))
        (fun h2 ↦ hh_zero p.1 hp0 p.2 (Or.inr (by linarith)))
      rw [liouvilleOp_eq_zero_outside_box v (hφ_zero hε0 hε1) hp0 hpK, hh0, sub_self, norm_zero]
  have herr_measure : ∀ {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))},
      IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ Set.univ) μ →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        |(∫ p, liouvilleOp v (φ ε) p ∂μ) - (∫ p, h p ∂μ)| ≤ μ.real K_T * (Merr * ε) := by
    intro μ hμ ε hε0 hε1
    have := hμ.isLocallyFiniteMeasure
    have hint1 : Integrable (liouvilleOp v (φ ε)) μ :=
      (hφ_test hε0 hε1).integrable_liouvilleOp isClosed_univ hv.continuous.continuousOn hμ
    have hint2 : Integrable h μ := hh.integrable hμ subset_rfl
    have hdom : Integrable (K_T.indicator (fun _ ↦ Merr * ε)) μ :=
      (integrableOn_const (hs := hKT_comp.measure_lt_top.ne)).integrable_indicator
        hKT_comp.isClosed.measurableSet
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
    · filter_upwards [hμ.ae_mem] with p hp using hdiff_le hε0 hε1 p hp.1
    · rw [integral_indicator_const _ hKT_comp.isClosed.measurableSet, smul_eq_mul]
  let D : ℝ := (μ₁.real K_T + μ₂.real K_T) * Merr
  have hD_nn : 0 ≤ D := by positivity
  have habs_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      |(∫ p, h p ∂μ₁) - (∫ p, h p ∂μ₂)| ≤ D * ε := by
    intro ε hε0 hε1
    have heq_op : ∫ p, liouvilleOp v (φ ε) p ∂μ₁ = ∫ p, liouvilleOp v (φ ε) p ∂μ₂ := by
      linarith [hliouv₁ (φ ε) (hφ_test hε0 hε1), hliouv₂ (φ ε) (hφ_test hε0 hε1)]
    have b1 := herr_measure hμ₁ hε0 hε1
    have b2 := herr_measure hμ₂ hε0 hε1
    rw [abs_sub_comm] at b1
    calc
      |(∫ p, h p ∂μ₁) - (∫ p, h p ∂μ₂)|
          ≤ |(∫ p, h p ∂μ₁) - (∫ p, liouvilleOp v (φ ε) p ∂μ₁)| +
              |(∫ p, liouvilleOp v (φ ε) p ∂μ₂) - (∫ p, h p ∂μ₂)| := by
                simpa [heq_op] using abs_sub_le (∫ p, h p ∂μ₁)
                  (∫ p, liouvilleOp v (φ ε) p ∂μ₁) (∫ p, h p ∂μ₂)
      _ ≤ μ₁.real K_T * (Merr * ε) + μ₂.real K_T * (Merr * ε) := add_le_add b1 b2
      _ = D * ε := by simp [D]; ring
  have hzero : |(∫ p, h p ∂μ₁) - (∫ p, h p ∂μ₂)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let ε : ℝ := min 1 (δ / (D + 1))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hεD : D * ε ≤ δ := by
      calc
        D * ε ≤ D * (δ / (D + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD_nn
        _ ≤ (D + 1) * (δ / (D + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_pos hδ (by linarith)).le
        _ = δ := mul_div_cancel₀ δ (by linarith)
    exact (habs_le hε0 (min_le_left _ _)).trans hεD
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-! ### Part 4: Radon Measure Order and Uniqueness from Smooth Test Functions -/

private theorem exists_forall_eq_zero_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {a : E → ℝ} (hcpt : HasCompactSupport a) :
    ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → a x = 0 := by
  obtain ⟨R, hR⟩ := hcpt.isCompact.isBounded.subset_ball (0 : E)
  refine ⟨R, fun x hx ↦ ?_⟩
  by_contra hne
  have hm := hR (subset_tsupport a (Function.mem_support.mpr hne))
  rw [Metric.mem_ball, dist_zero_right] at hm
  linarith

private theorem isCompactC1Test_of_contDiff_hasCompactSupport {n : ℕ}
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) :
    IsCompactC1Test ψ := by
  rw [isCompactC1Test_iff]
  refine ⟨(hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn, ?_⟩
  obtain ⟨R, hR⟩ := exists_forall_eq_zero_of_hasCompactSupport hcpt
  refine ⟨R, fun t ht0 x htx ↦ hR (t, x) ?_⟩
  rw [Prod.norm_mk, Real.norm_eq_abs, abs_of_nonneg ht0, le_max_iff]
  exact htx

private theorem measure_le_lintegral_of_eq_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {S : Set α} (hS : MeasurableSet S) {f : α → ℝ}
    (hf : ∀ x ∈ S, f x = 1) :
    ν S ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [← lintegral_indicator_one hS]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, hf]

private theorem lintegral_le_measure_of_tsupport_subset {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α) {U : Set α} (hU : IsOpen U)
    {f : α → ℝ} (hf1 : ∀ x, f x ≤ 1) (hsupp : tsupport f ⊆ U) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ν U := by
  rw [← lintegral_indicator_one hU.measurableSet]
  refine lintegral_mono fun x ↦ ?_
  by_cases hxU : x ∈ U
  · simp [hxU, ENNReal.ofReal_le_one.mpr (hf1 x)]
  · have hx0 : f x = 0 := by
      by_contra hne
      exact hxU (hsupp (subset_tsupport f (Function.mem_support.mpr hne)))
    simp [hxU, hx0]

/-- Order characterization of finite Radon measures supported on `{0} × ℝⁿ` by nonnegative
compactly supported `C¹` spatial test functions. -/
theorem le_of_forall_compactC1_spatial_integral_le {n : ℕ}
    {μ₁ μ₂ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRadonSupported ({(0 : ℝ)} ×ˢ Set.univ) μ₁)
    (hμ₂ : IsRadonSupported ({(0 : ℝ)} ×ˢ Set.univ) μ₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hle : ∀ a : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 a → (∀ x, 0 ≤ a x) →
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → a x = 0) → ∫ p, a p.2 ∂μ₁ ≤ ∫ p, a p.2 ∂μ₂) :
    μ₁ ≤ μ₂ := by
  let ν₁ : Measure (EuclideanSpace ℝ (Fin n)) := μ₁.map Prod.snd
  let ν₂ : Measure (EuclideanSpace ℝ (Fin n)) := μ₂.map Prod.snd
  have hopen : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ν₁ U ≤ ν₂ U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact ν₁]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨a, ha_smooth, ha_range, ha_one, ha_cpt, ha_tsupp⟩ :=
      hK.exists_contDiff_cutoff hU hKU
    have ha_mem : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ ha_range (Set.mem_range_self x)
    have ha_supp := exists_forall_eq_zero_of_hasCompactSupport ha_cpt
    have ha_c1 : ContDiff ℝ 1 a :=
      ha_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have ha_int₁ : Integrable a ν₁ := ha_c1.continuous.integrable_of_hasCompactSupport ha_cpt
    have ha_int₂ : Integrable a ν₂ := ha_c1.continuous.integrable_of_hasCompactSupport ha_cpt
    have hint_eq₁ : ∫ x, a x ∂ν₁ = ∫ p, a p.2 ∂μ₁ :=
      integral_map measurable_snd.aemeasurable ha_c1.continuous.aestronglyMeasurable
    have hint_eq₂ : ∫ x, a x ∂ν₂ = ∫ p, a p.2 ∂μ₂ :=
      integral_map measurable_snd.aemeasurable ha_c1.continuous.aestronglyMeasurable
    calc
      ν₁ K ≤ ∫⁻ x, ENNReal.ofReal (a x) ∂ν₁ :=
            measure_le_lintegral_of_eq_one ν₁ hK.isClosed.measurableSet
              fun x hx ↦ interior_subset (ha_one hx)
      _ = ENNReal.ofReal (∫ x, a x ∂ν₁) :=
            (ofReal_integral_eq_lintegral_ofReal ha_int₁
              (Eventually.of_forall fun x ↦ (ha_mem x).1)).symm
      _ ≤ ENNReal.ofReal (∫ x, a x ∂ν₂) := by
            rw [hint_eq₁, hint_eq₂]
            exact ENNReal.ofReal_le_ofReal (hle a ha_c1 (fun x ↦ (ha_mem x).1) ha_supp)
      _ = ∫⁻ x, ENNReal.ofReal (a x) ∂ν₂ :=
            ofReal_integral_eq_lintegral_ofReal ha_int₂
              (Eventually.of_forall fun x ↦ (ha_mem x).1)
      _ ≤ ν₂ U := lintegral_le_measure_of_tsupport_subset ν₂ hU (fun x ↦ (ha_mem x).2) ha_tsupp
  have hν_le : ∀ S : Set (EuclideanSpace ℝ (Fin n)), ν₁ S ≤ ν₂ S := fun S ↦ by
    rw [S.measure_eq_iInf_isOpen ν₁, S.measure_eq_iInf_isOpen ν₂]
    exact iInf₂_mono fun U _ ↦ iInf_mono fun hU ↦ hopen U hU
  rw [Measure.le_iff]
  intro A hA
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {(0 : ℝ)} ×ˢ Set.univ
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ ((0 : ℝ), x)) ⁻¹' A
  have hS_meas : MeasurableSet S := hA.preimage (continuous_const.prodMk continuous_id).measurable
  have hslice_eq : A ∩ Ω = (Prod.snd ⁻¹' S) ∩ Ω := by
    ext ⟨t, x⟩
    simp only [Ω, S, mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage]
    exact ⟨fun ⟨hxA, ht⟩ ↦ ⟨ht ▸ hxA, ht⟩, fun ⟨hxA, ht⟩ ↦ ⟨ht.symm ▸ hxA, ht⟩⟩
  have hsupp_eq : ∀ {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))},
      μ Ωᶜ = 0 → ∀ B, μ B = μ (B ∩ Ω) := by
    intro μ h0 B
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hcov : B ⊆ (B ∩ Ω) ∪ Ωᶜ := fun p hp ↦
      by_cases (fun hpΩ : p ∈ Ω ↦ Or.inl ⟨hp, hpΩ⟩) (fun hpΩ ↦ Or.inr hpΩ)
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
  calc
    μ₁ A = μ₁ (A ∩ Ω) := hsupp_eq hμ₁.compl_eq_zero A
    _ = μ₁ ((Prod.snd ⁻¹' S) ∩ Ω) := by rw [hslice_eq]
    _ = μ₁ (Prod.snd ⁻¹' S) := (hsupp_eq hμ₁.compl_eq_zero (Prod.snd ⁻¹' S)).symm
    _ = ν₁ S := (Measure.map_apply measurable_snd hS_meas).symm
    _ ≤ ν₂ S := hν_le S
    _ = μ₂ (Prod.snd ⁻¹' S) := Measure.map_apply measurable_snd hS_meas
    _ = μ₂ ((Prod.snd ⁻¹' S) ∩ Ω) := hsupp_eq hμ₂.compl_eq_zero (Prod.snd ⁻¹' S)
    _ = μ₂ (A ∩ Ω) := by rw [← hslice_eq]
    _ = μ₂ A := (hsupp_eq hμ₂.compl_eq_zero A).symm

/-- Uniqueness of Radon measures on `[0, ∞) × ℝⁿ` from equality of integrals against all
`IsCompactC1Test` test functions. -/
theorem eq_of_forall_isCompactC1Test_integral_eq {n : ℕ}
    {μ₁ μ₂ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ Set.univ) μ₁)
    (hμ₂ : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ Set.univ) μ₂)
    (heq : ∀ h, IsCompactC1Test h → ∫ p, h p ∂μ₁ = ∫ p, h p ∂μ₂) :
    μ₁ = μ₂ := by
  have := hμ₁.isLocallyFiniteMeasure
  have := hμ₂.isLocallyFiniteMeasure
  have hopen_le : ∀ {ν₁ ν₂ : Measure (ℝ × EuclideanSpace ℝ (Fin n))},
      [IsLocallyFiniteMeasure ν₁] → [IsLocallyFiniteMeasure ν₂] →
      (∀ h, IsCompactC1Test h → ∫ p, h p ∂ν₁ = ∫ p, h p ∂ν₂) →
      ∀ U : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsOpen U → ν₁ U ≤ ν₂ U := by
    intro ν₁ ν₂ _ _ h_eq U hU
    rw [hU.measure_eq_iSup_isCompact ν₁]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
      hK.exists_contDiff_cutoff hU hKU
    have hψ_mem : ∀ p, ψ p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ hψ_range (Set.mem_range_self p)
    have hψ_test : IsCompactC1Test ψ :=
      isCompactC1Test_of_contDiff_hasCompactSupport hψ_smooth hψ_cpt
    have hψ_int₁ : Integrable ψ ν₁ :=
      hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_cpt
    have hψ_int₂ : Integrable ψ ν₂ :=
      hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_cpt
    calc
      ν₁ K ≤ ∫⁻ p, ENNReal.ofReal (ψ p) ∂ν₁ :=
            measure_le_lintegral_of_eq_one ν₁ hK.isClosed.measurableSet
              fun p hp ↦ interior_subset (hψ_one hp)
      _ = ENNReal.ofReal (∫ p, ψ p ∂ν₁) :=
            (ofReal_integral_eq_lintegral_ofReal hψ_int₁
              (Eventually.of_forall fun p ↦ (hψ_mem p).1)).symm
      _ = ENNReal.ofReal (∫ p, ψ p ∂ν₂) := by rw [h_eq ψ hψ_test]
      _ = ∫⁻ p, ENNReal.ofReal (ψ p) ∂ν₂ :=
            ofReal_integral_eq_lintegral_ofReal hψ_int₂
              (Eventually.of_forall fun p ↦ (hψ_mem p).1)
      _ ≤ ν₂ U := lintegral_le_measure_of_tsupport_subset ν₂ hU (fun p ↦ (hψ_mem p).2) hψ_tsupp
  refine Measure.OuterRegular.ext_isOpen fun U hU ↦ le_antisymm
    (hopen_le heq U hU) (hopen_le (fun h hh ↦ (heq h hh).symm) U hU)

/-- For any weak Liouville solution on `ℝⁿ` with finite initial measure `μ₀`, the terminal measure
`μT` has total mass at most `μ₀ Set.univ`, and in particular is finite. -/
theorem isFiniteMeasure_terminal_of_isLiouvilleSolution {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    [IsFiniteMeasure μ₀] :
    IsFiniteMeasure μT ∧ μT Set.univ ≤ μ₀ Set.univ := by
  let Φ₀ := ODE.globalSolution v hv
  let S : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ {p | Φ₀ p.2 (-p.1) ∈ Metric.closedBall 0 (m : ℝ)}
  have hS_mono : Monotone S := fun _ _ hm _ hp ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm) hp
  have hS_union : (⋃ m : ℕ, S m) = Set.univ := by
    ext p
    simp only [S, mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      mem_univ, iff_true]
    exact exists_nat_ge ‖Φ₀ p.2 (-p.1)‖
  have hS_le : ∀ m : ℕ, μT (S m) ≤ μ₀ Set.univ := by
    intro m
    obtain ⟨a, ha_smooth, ha_range, ha_one, ha_cpt, _⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).exists_contDiff_cutoff
        Metric.isOpen_ball (Metric.closedBall_subset_ball (lt_add_one (m : ℝ)))
    have ha_mem : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ ha_range (Set.mem_range_self x)
    have ha_supp := exists_forall_eq_zero_of_hasCompactSupport ha_cpt
    have ha_c1 : ContDiff ℝ 1 a :=
      ha_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hg_int := integrable_backwardFlow hsol hv ha_c1 (fun x ↦ (ha_mem x).1) ha_supp
    have hg_le := integral_backwardFlow_le hsol hv ha_c1 (fun x ↦ (ha_mem x).1) ha_supp
    have hS_meas : MeasurableSet (S m) :=
      Metric.isClosed_closedBall.measurableSet.preimage
        ((ODE.continuous_globalSolution v hv).comp
          (continuous_fst.neg.prodMk continuous_snd)).measurable
    have h2 : ∫ p, a p.2 ∂μ₀ ≤ μ₀.real Set.univ := by
      have ha0_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ a p.2) μ₀ :=
        Integrable.of_bound (ha_c1.continuous.comp continuous_snd).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (ha_mem p.2).1]; exact (ha_mem p.2).2)
      have hmono_a : ∫ p, a p.2 ∂μ₀ ≤ ∫ _, (1 : ℝ) ∂μ₀ :=
        integral_mono ha0_int (integrable_const 1) fun p ↦ (ha_mem p.2).2
      simpa using hmono_a
    calc
      μT (S m) ≤ ∫⁻ p, ENNReal.ofReal (a (Φ₀ p.2 (-p.1))) ∂μT :=
            measure_le_lintegral_of_eq_one μT hS_meas fun p hp ↦ interior_subset (ha_one hp)
      _ = ENNReal.ofReal (∫ p, a (Φ₀ p.2 (-p.1)) ∂μT) :=
            (ofReal_integral_eq_lintegral_ofReal hg_int
              (Eventually.of_forall fun _ ↦ (ha_mem _).1)).symm
      _ ≤ ENNReal.ofReal (μ₀.real Set.univ) := ENNReal.ofReal_le_ofReal (hg_le.trans h2)
      _ = μ₀ Set.univ := ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ)
  have huniv_le : μT Set.univ ≤ μ₀ Set.univ := by
    conv_lhs => rw [← hS_union]
    rw [hS_mono.measure_iUnion]
    exact iSup_le hS_le
  exact ⟨⟨huniv_le.trans_lt (measure_lt_top μ₀ Set.univ)⟩, huniv_le⟩

/-- Backward-flow pushforward inequality `B_# μT ≤ μ₀` for the backward map
`B(τ, x) = (0, Φ_{-τ}(x))` of any standard weak Liouville solution on `ℝⁿ` with finite initial
measure `μ₀`. -/
theorem backwardFlow_pushforward_le {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution Set.univ X₀ v μ₀ μ μT) (hv : LipschitzWith K v)
    [IsFiniteMeasure μ₀] :
    Measure.map (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))) μT ≤ μ₀ := by
  have ⟨_, _⟩ := isFiniteMeasure_terminal_of_isLiouvilleSolution hsol hv
  let B : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ((0 : ℝ), ODE.globalSolution v hv p.2 (-p.1))
  have hB_meas : Measurable B :=
    (continuous_const.prodMk ((ODE.continuous_globalSolution v hv).comp
      (continuous_fst.neg.prodMk continuous_snd))).measurable
  have hrad_B : IsRadonSupported ({(0 : ℝ)} ×ˢ Set.univ) (μT.map B) := by
    rw [isRadonSupported_iff]
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_apply hB_meas (isClosed_singleton.prod isClosed_univ).measurableSet.compl]
    have hempty : B ⁻¹' (({(0 : ℝ)} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))ᶜ) = ∅ := by
      ext p; simp [B]
    rw [hempty, measure_empty]
  have hrad_0 : IsRadonSupported ({(0 : ℝ)} ×ˢ Set.univ) μ₀ :=
    (isLiouvilleSolution_iff.mp hsol).1.mono (Set.prod_mono_right (Set.subset_univ X₀))
  refine le_of_forall_compactC1_spatial_integral_le hrad_B hrad_0 fun a ha_c1 ha_nn ha_supp ↦ ?_
  rw [integral_map (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ a p.2)
    hB_meas.aemeasurable (ha_c1.continuous.comp continuous_snd).aestronglyMeasurable]
  exact integral_backwardFlow_le hsol hv ha_c1 ha_nn ha_supp

/-- Uniqueness of the occupation measure `μ` for standard weak Liouville solutions on `ℝⁿ` sharing
the same initial measure `μ₀` and terminal measure `μT`. -/
theorem eq_of_isLiouvilleSolution_univ {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : LipschitzWith K v)
    {μ₀ μ₁ μ₂ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol₁ : IsLiouvilleSolution Set.univ X₀ v μ₀ μ₁ μT)
    (hsol₂ : IsLiouvilleSolution Set.univ X₀ v μ₀ μ₂ μT) :
    μ₁ = μ₂ :=
  eq_of_forall_isCompactC1Test_integral_eq
    (isLiouvilleSolution_iff.mp hsol₁).2.1 (isLiouvilleSolution_iff.mp hsol₂).2.1
    fun _ hh ↦ integral_eq_of_isLiouvilleSolution_univ hv hsol₁ hsol₂ hh

end Papers.arxiv_2609_30821
